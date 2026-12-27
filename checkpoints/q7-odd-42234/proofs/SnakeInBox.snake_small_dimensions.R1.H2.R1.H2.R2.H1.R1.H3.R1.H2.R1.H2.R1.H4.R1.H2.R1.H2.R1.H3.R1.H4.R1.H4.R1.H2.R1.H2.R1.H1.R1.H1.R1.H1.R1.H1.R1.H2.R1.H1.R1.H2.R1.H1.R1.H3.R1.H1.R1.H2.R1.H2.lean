import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2113963 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 131953878499386) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7822338331541218279556) (lf 1044961022799544484)) (node (node (lf 1433745) (lf 3539287) (lf 1433745) (lf 1433745)) (lf 837765199746654370) (lf 13893198019) (lf 62129722662957)) (node (node (lf 5838675991) (lf 3506559) (lf 5838675991) (lf 5838675991)) (lf 12550840499) (lf 1531270608053633044) (lf 141303419347153)) (node (node (lf 10805813403) (lf 10201735192) (lf 10805813403) (lf 10805813403)) (lf 4094124085) (lf 6376054863) (lf 3350935))) (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 136353669906516) (lf 3154452519) (lf 3154452519)) (lf 98531217785703672605851654) (lf 1071984270166999238)) (node (node (lf 1450129) (lf 3424613) (lf 1450129) (lf 1450129)) (lf 12685025453) (lf 1695823) (lf 16175177901)) (node (node (lf 1261021641035644936) (lf 13422362629) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101716973740181) (lf 12617996332616565440534) (lf 2039929)) (node (node (lf 12819112095) (lf 15302008932) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 140202699579599) (lf 3260685))) (node (node (node (lf 1122313) (lf 3490115) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 139653278580836) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 136905372803301)) (node (node (lf 801725406134829203) (lf 3285391) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040468655) (lf 14966972615) (lf 16175194319)) (node (node (lf 7969822190145161576584) (lf 17046683653) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 170427658059798) (lf 119311307448473) (lf 2097388)) (node (node (lf 88521290514576) (lf 125354526933016) (lf 88521290514576) (lf 88521290514576)) (lf 6644342851) (lf 6913024067) (lf 3408153))) (node (node (node (lf 1286289) (lf 3342667) (lf 1286289) (lf 1286289)) (lf 128105521225897) (lf 119311039013061) (lf 16040960227)) (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 1080978823225868432) (lf 62129856946257)) (node (node (lf 120409073901723) (lf 14228185172) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559987) (lf 14899962010) (lf 140754602934462)) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (lf 46734412161093) (lf 59930162274341) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 117661166649416) (lf 99517413499043) (lf 99517413499043)) (lf 8412670172896167501956) (lf 61029808365607)) (node (node (lf 1695879) (lf 3342685) (lf 1695879) (lf 1695879)) (lf 4094009387) (lf 1679437) (lf 1974509)) (node (node (lf 84023517438318590189256710) (lf 1106053) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824083) (lf 14497259668) (lf 9445818464107210014928)) (node (node (lf 12684894365) (lf 12080783412) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 8523603999) (lf 3514795))) (node (node (node (lf 1220741) (lf 3195197) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 126458199326806) (lf 56628003266595) (lf 56628003266595)) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 5302214727) (lf 69826572574823)) (node (node (lf 119307280507029) (lf 14362001413) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447573) (lf 122060287959238) (lf 3080313)) (node (node (lf 14966579355) (lf 16107315312) (lf 14966579355) (lf 14966579355)) (lf 139650796044446) (lf 1144036915530088606) (lf 3211535))) (node (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 136355548954736) (lf 26940786647049) (lf 26940786647049)) (lf 12101424440460528091144) (lf 136904835899561)) (node (node (lf 29139004465171) (lf 3408241) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 1712209) (lf 132507192058031)) (node (node (lf 50031738740763) (lf 1187975) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 977398781112287384) (lf 17181802684)) (node (node (lf 2617548835) (lf 139648178307096) (lf 2617548835) (lf 2617548835)) (lf 97322144410151951708749891) (lf 1876195) (lf 3522841))) (node (node (node (lf 1417349) (lf 3342675) (lf 1417349) (lf 1417349)) (lf 8560118005452542083208) (lf 8560262142083443769540) (lf 15906660523)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (lf 1080961229026328720) (lf 5704933395) (lf 1657386792662171728)) (node (node (lf 981886983818403986) (lf 14630838362) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399648923) (lf 745557) (lf 141304358969585)) (node (node (lf 15235113123) (lf 119858847760436) (lf 15235113123) (lf 15235113123)) (lf 97926090784102505085681668) (lf 13134568224772871192612) (lf 3375401)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 131954818023496) (lf 125906229469349) (lf 125906229469349)) (lf 47834058006599) (lf 1612349146651181094)) (node (node (lf 927837191354318982) (lf 3440993) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094009381) (lf 893005) (lf 15906676941)) (node (node (lf 711652314142883974) (lf 10200743941) (lf 711652314142883974) (lf 711652314142883974)) (lf 33538661720085) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 2214846491) (lf 13422960712) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 69825364418639) (lf 3211529))) (node (node (node (lf 73735) (lf 3408193) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 125358956118106) (lf 96218610196643) (lf 96218610196643)) (lf 118211393151171) (lf 128108608659657)) (node (node (lf 5570224147) (lf 3506535) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 7449862223) (lf 69826572574767)) (node (node (lf 101715094446217) (lf 15301640197) (lf 101715094446217) (lf 101715094446217)) (lf 828761849185206420) (lf 122060220711062) (lf 141303956054201)) (node (node (lf 8191210140627843104918) (lf 17046839422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 21475328048) (lf 778273) (lf 3326223))) (node (node (node (lf 7379454313395251101828) (lf 3342663) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1333091880732491784) (lf 119310502125765) (lf 132506789159081)) (node (node (lf 46732801155093) (lf 3506545) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 62127843418185) (lf 16040911055)) (node (node (lf 87421711769747) (lf 11275395112) (lf 87421711769747) (lf 87421711769747)) (lf 136351858360472) (lf 1794139) (lf 25636626526)) (node (node (lf 2886000675) (lf 116559507521576) (lf 2886000675) (lf 2886000675)) (lf 13624729795) (lf 15504007363) (lf 3277083))) (node (node (node (lf 1679533) (lf 3473749) (lf 1679533) (lf 1679533)) (lf 1342097980676988962) (lf 8560262142083443769480) (lf 15235375275)) (node (node (lf 7822230218758660702340) (lf 3187075) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959857203) (lf 6107586627) (lf 1657386792527724592)) (node (node (lf 1946378261) (lf 15436144742) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 696397) (lf 3187075)) (node (node (lf 55528088969251) (lf 136351522422836) (lf 55528088969251) (lf 55528088969251)) (lf 125907571876035) (lf 130307497681093) (lf 3506473)))) (node (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 119860995244116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56630151012419) (lf 131407277777095)) (node (node (lf 401425) (lf 3539297) (lf 401425) (lf 401425)) (lf 11611234469) (lf 14027432133) (lf 16175177957)) (node (node (lf 1253401) (lf 12080021509) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 12617996332616565440534) (lf 679987)) (node (node (lf 6375596059) (lf 14362484822) (lf 6375596059) (lf 6375596059)) (lf 12685107357) (lf 140202699612375) (lf 3326217))) (node (node (node (lf 1122439) (lf 3522881) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 139652607492186) (lf 783718705347707014) (lf 783718705347707014)) (lf 7896134315035445444742) (lf 132506789404841)) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 16040730831) (lf 13503584177088541343790)) (node (node (lf 6789122479188201341064) (lf 16107044869) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 20804157478) (lf 136903762043081) (lf 140754200232120)) (node (node (lf 270367) (lf 109961363914776) (lf 270367) (lf 270367)) (lf 175925887369248) (lf 1859683) (lf 3277077))) (node (node (node (lf 368669) (lf 3457353) (lf 368669) (lf 368669)) (lf 128105521160359) (lf 128107132035271) (lf 8855486620552901755048)) (node (node (lf 83418980840616371454885892) (lf 3424627) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288703017) (lf 132505178579145) (lf 140203773452495)) (node (node (lf 120407060603027) (lf 12483354682) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001626) (lf 6107586587) (lf 141304358887615)) (node (node (lf 11208532131) (lf 126455112319016) (lf 11208532131) (lf 11208532131)) (lf 46734143692867) (lf 1876069) (lf 3227941))) (node (node (node (lf 647185) (lf 3408215) (lf 647185) (lf 647185)) (lf 12550774955) (lf 1486237360290627659) (lf 129757540335786)) (node (node (lf 1677910035) (lf 3383707) (lf 1677910035) (lf 1677910035)) (lf 417827) (lf 5704933445) (lf 132507192074449)) (node (node (lf 270365) (lf 16644104312) (lf 270365) (lf 270365)) (lf 855787295844155546) (lf 6376087639) (lf 3260675)) (node (node (lf 55528357437477) (lf 117660227125306) (lf 55528357437477) (lf 55528357437477)) (lf 117111747322053) (lf 128108474179749) (lf 3244331))))) (node (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 136351925076026) (lf 95119098552483) (lf 95119098552483)) (lf 8412634141899923931268) (lf 1062975421309026468)) (node (node (lf 1695889) (lf 3391835) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 14698537163) (lf 1639371844329504812)) (node (node (lf 2080563219) (lf 3539327) (lf 2080563219) (lf 2080563219)) (lf 12148170915) (lf 119311307415701) (lf 141303419347121)) (node (node (lf 10537361557) (lf 11274616849) (lf 10537361557) (lf 10537361557)) (lf 4094124077) (lf 8523604055) (lf 3416479))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 98531217821735768159698950) (lf 1071984270166999206)) (node (node (lf 1712273) (lf 3457381) (lf 1712273) (lf 1712273)) (lf 15906250925) (lf 5436465223) (lf 15906676941)) (node (node (lf 1261025489527685128) (lf 13422862408) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103915996995749) (lf 122610110881991) (lf 3080313)) (node (node (lf 14966595743) (lf 15435874321) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 140202699579551) (lf 3293453))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 131956831289446) (lf 26940786663461) (lf 26940786663461)) (lf 1646665) (lf 132506789388489)) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 16040714439) (lf 16175194287)) (node (node (lf 7969822190145161560200) (lf 17046741118) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 136903762026649) (lf 17181802684)) (node (node (lf 88521290481808) (lf 126454038577176) (lf 88521290481808) (lf 88521290481808)) (lf 5570617411) (lf 6913024035) (lf 3424537))) (node (node (node (lf 1417361) (lf 3211601) (lf 1417361) (lf 1417361)) (lf 6789194545579406164104) (lf 128107668906181) (lf 16040960203)) (node (node (lf 117110136283283) (lf 3375481) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 5839167571) (lf 62129856946225)) (node (node (lf 120409073868947) (lf 14362001415) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559979) (lf 122060489179290) (lf 140203706269886)) (node (node (lf 12013854883) (lf 109963242962996) (lf 12013854883) (lf 12013854883)) (lf 55530505183301) (lf 1603340847750594628) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 119860189937736) (lf 125905692565667) (lf 125905692565667)) (lf 1630279) (lf 56631493189671)) (node (node (lf 1433759) (lf 3277151) (lf 1433759) (lf 1433759)) (lf 3288703013) (lf 663629) (lf 16175177933)) (node (node (lf 118207768879251) (lf 1187845) (lf 118207768879251) (lf 118207768879251)) (lf 837768498751226002) (lf 118761551593620) (lf 9445818464107210014896)) (node (node (lf 12684861589) (lf 12482723857) (lf 12684861589) (lf 12684861589)) (lf 4094074925) (lf 52232909938767) (lf 3547567))) (node (node (node (lf 1351813) (lf 3277117) (lf 1351813) (lf 1351813)) (node (lf 6912532515) (lf 131955757547606) (lf 6912532515) (lf 6912532515)) (lf 118211393167559) (lf 1071983720075411622)) (node (node (lf 3422724115) (lf 3408231) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488486564) (lf 7449731147) (lf 62129856897103)) (node (node (lf 101715094462601) (lf 14362386518) (lf 101715094462601) (lf 101715094462601)) (lf 103915996881045) (lf 122060287959190) (lf 3080313)) (node (node (lf 12819095703) (lf 16643981329) (lf 12819095703) (lf 12819095703)) (lf 1144019321196232862) (lf 1144036915530023070) (lf 3244303))) (node (node (node (lf 110512261243017) (lf 3162439) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333091880732508196) (lf 139654083887216) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1477220814650114056) (lf 128108474212521)) (node (node (lf 46732801122323) (lf 3441009) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 5436465225) (lf 140203907735759)) (node (node (lf 50031738707987) (lf 10200743943) (lf 50031738707987) (lf 50031738707987)) (lf 101716906541208) (lf 1117012018962530456) (lf 2089087)) (node (node (lf 2885984291) (lf 98967321215016) (lf 2885984291) (lf 2885984291)) (lf 13356277955) (lf 15369789635) (lf 3162395))) (node (node (node (lf 1679493) (lf 3375445) (lf 1679493) (lf 1679493)) (lf 8560118009301034123400) (lf 7969930299079227113608) (lf 15906463915)) (node (node (lf 117110136348821) (lf 3473785) (lf 117110136348821) (lf 117110136348821)) (lf 1080961228892078224) (lf 6107619411) (lf 1657386792662171696)) (node (node (lf 981886983952621714) (lf 15301640199) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399583387) (lf 745549) (lf 17249018097)) (node (node (lf 8338730055520019054755) (lf 125356405981236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 97926681079912863791333380) (lf 1603340847750348836) (lf 3408169)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 136352864600136) (lf 125906229502117) (lf 125906229502117)) (lf 56630151028807) (lf 1612345298024710182)) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (lf 7315234853) (lf 14027432139) (lf 15906676909)) (node (node (lf 963853893275631750) (lf 10201636888) (lf 963853893275631750) (lf 963853893275631750)) (lf 1387141674136125476) (lf 52232641470487) (lf 9445818463007429755056)) (node (node (lf 2214846487) (lf 14227767313) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 69825364418591) (lf 3227913))) (node (node (node (lf 188423) (lf 3440961) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 126458467762266) (lf 127004935774371) (lf 127004935774371)) (lf 127007486173379) (lf 128108608659625)) (node (node (lf 5570256915) (lf 3539303) (lf 5570256915) (lf 5570256915)) (lf 7449485359) (lf 14027448523) (lf 69826438291535)) (node (node (lf 119307280490633) (lf 15301910628) (lf 119307280490633) (lf 119307280490633)) (lf 846776247694688404) (lf 119311441764553) (lf 136904835801273)) (node (node (lf 1318945) (lf 92369177608216) (lf 1318945) (lf 1318945)) (lf 21475328032) (lf 6376005665) (lf 3178773))) (node (node (node (lf 237585) (lf 3375433) (lf 237585) (lf 237585)) (lf 101716168335525) (lf 128106595147973) (lf 136904835670185)) (node (node (lf 46732801187861) (lf 3539313) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 7583965261) (lf 16040911023)) (node (node (lf 102815008792731) (lf 12080021511) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 6376087635) (lf 210015244632158)) (node (node (lf 3422871587) (lf 117659019165736) (lf 3422871587) (lf 3422871587)) (lf 15235342531) (lf 15504007331) (lf 3522851))) (node (node (node (lf 918828892453732484) (lf 3490133) (lf 918828892453732484) (lf 918828892453732484)) (lf 1342104577880981547) (lf 8560262142083443753096) (lf 130857723248842)) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187619) (lf 6107586579) (lf 132507192107241)) (node (node (lf 4093878299) (lf 16107044871) (lf 4093878299) (lf 4093878299)) (lf 102816351084699) (lf 696349) (lf 3195139)) (node (node (lf 55528357404707) (lf 139650057355316) (lf 55528357404707) (lf 55528357404707)) (lf 117111747289283) (lf 125909316706469) (lf 3522857)))) (node (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (lf 56630687883331) (lf 131407277777063)) (node (node (lf 663569) (lf 3309923) (lf 663569) (lf 663569)) (lf 12684992683) (lf 15906513101) (lf 132507057823949)) (node (node (lf 18143619768341) (lf 12080685108) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136010772) (lf 1540282755446358038) (lf 203416228479026)) (node (node (lf 6375596055) (lf 14630469649) (lf 6375596055) (lf 6375596055)) (lf 12685058221) (lf 122610245099679) (lf 3178765))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 126459138850916) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8486430125394151096454) (lf 136904835915977)) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 13893198023) (lf 13503584176538181550126)) (node (node (lf 7969714099905612644488) (lf 16107217008) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 20804157462) (lf 119311441666201) (lf 136904768684216)) (node (node (lf 2214830105) (lf 116558433779736) (lf 2214830105) (lf 2214830105)) (lf 1597507) (lf 6913040483) (lf 3211543))) (node (node (node (lf 630813) (lf 3490121) (lf 630813) (lf 630813)) (lf 101716705222821) (lf 128107668906183) (lf 9150634525732254580904)) (node (node (lf 99516071190675) (lf 3473779) (lf 99516071190675) (lf 99516071190675)) (lf 7583703085) (lf 941365585509941392) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 13422362631) (lf 120409073885339) (lf 120409073885339)) (lf 1414163272302936090) (lf 12765570287405265141786) (lf 141304358756543)) (node (node (lf 11476967587) (lf 131952670539816) (lf 11476967587) (lf 11476967587)) (lf 55530236715075) (lf 59930162520133) (lf 3309861))) (node (node (node (lf 647215) (lf 3424599) (lf 647215) (lf 647215)) (lf 11745452195) (lf 13758980291) (lf 130857051963562)) (node (node (lf 47830433718291) (lf 3408255) (lf 47830433718291) (lf 47830433718291)) (lf 417811) (lf 5704933397) (lf 141303419363505)) (node (node (lf 4093878293) (lf 17046683655) (lf 4093878293) (lf 4093878293)) (lf 846779546229620890) (lf 6376087631) (lf 3285391)) (node (node (lf 55528894308389) (lf 119859250413626) (lf 55528894308389) (lf 55528894308389)) (lf 125907840344261) (lf 130307497435301) (lf 3260715))))) (node (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 139650460008506) (lf 99517145063587) (lf 99517145063587)) (lf 8412670170696942895236) (lf 1062977070777794724)) (node (node (lf 1302663) (lf 3178845) (lf 1302663) (lf 1302663)) (lf 3288703019) (lf 14698504387) (lf 1639370194458083372)) (node (node (lf 5838659603) (lf 1105925) (lf 5838659603) (lf 5838659603)) (lf 12148170899) (lf 14497259716) (lf 141303419314385)) (node (node (lf 12684861595) (lf 11275477032) (lf 12684861595) (lf 12684861595)) (lf 4094124061) (lf 6376054815) (lf 3449251))) (node (node (node (lf 565253) (lf 3522875) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 119861129461846) (lf 6912548903) (lf 6912548903)) (lf 113812943986883) (lf 8781695141208057757862)) (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 6376005711) (lf 15906676909)) (node (node (lf 1261025489527668744) (lf 14227767301) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103915996995733) (lf 122610110881943) (lf 3080313)) (node (node (lf 10671579287) (lf 15436226662) (lf 10671579287) (lf 10671579287)) (lf 105015844126878) (lf 1144036915530088654) (lf 3326221))) (node (node (node (lf 79790579942186610048679940) (lf 3195205) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 136354877866086) (lf 22542605918217) (lf 22542605918217)) (lf 40136939708425) (lf 132506789388457)) (node (node (lf 29138736029715) (lf 3342703) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 16040845519) (lf 140203907735783)) (node (node (lf 1269787) (lf 1187847) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 136903761928345) (lf 2097340)) (node (node (lf 88521156264080) (lf 131951596797976) (lf 88521156264080) (lf 88521156264080)) (lf 6644359235) (lf 13060754226330580041762) (lf 3473689))) (node (node (node (lf 1679505) (lf 3342673) (lf 1679505) (lf 1679505)) (lf 8560118009301034123428) (lf 119310502109321) (lf 16040960171)) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 6107603027) (lf 62129856716849)) (node (node (lf 837756402579759250) (lf 14362402902) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559963) (lf 14698496154) (lf 17249067257)) (node (node (lf 15235080355) (lf 116560312827956) (lf 15235080355) (lf 15235080355)) (lf 55531042054213) (lf 1603340847750594596) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 125357748158536) (lf 125906229436579) (lf 125906229436579)) (lf 47833655337027) (lf 61029808136231)) (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (lf 4094042157) (lf 630853) (lf 16175177901)) (node (node (lf 118208171548823) (lf 1089553) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 14295793812) (lf 8892402629997261095088)) (node (node (lf 846764701413228692) (lf 12483436602) (lf 846764701413228692) (lf 846764701413228692)) (lf 4094074909) (lf 69825364451415) (lf 3383707))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 6912598055) (lf 136353804124246) (lf 6912598055) (lf 6912598055)) (lf 127007486189767) (lf 132506789404901)) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 6375989319) (lf 62129856897071)) (node (node (lf 119307280507017) (lf 14630469637) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163571364) (lf 118761685827734) (lf 141303956185305)) (node (node (lf 14966579351) (lf 16644186232) (lf 14966579351) (lf 14966579351)) (lf 139650795946142) (lf 1144036915261587614) (lf 3260687))) (node (node (node (lf 6198790635083801870468) (lf 3211591) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333088032240467976) (lf 139654620758136) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1477224663142154248) (lf 136905372803273)) (node (node (lf 29139004497941) (lf 3457393) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 7583965263) (lf 140203907735727)) (node (node (lf 10404224882845128286226) (lf 10201653272) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136351858458792) (lf 1117012018962432152) (lf 210015244632158)) (node (node (lf 3422855203) (lf 102265856147496) (lf 3422855203) (lf 3422855203)) (lf 13624713411) (lf 15369789603) (lf 3195163))) (node (node (node (lf 1417373) (lf 3391829) (lf 1417373) (lf 1417373)) (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 16040878283)) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466419) (lf 5839151171) (lf 13577312605488510795824)) (node (node (lf 1286173) (lf 15301927012) (lf 1286173) (lf 1286173)) (lf 105015911276715) (lf 745501) (lf 141304291852528)) (node (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (lf 97926681115943859833552900) (lf 130307766132963) (lf 3424553)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 139651399532616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56630687899719) (lf 1612349146650951718)) (node (node (lf 139273) (lf 3490145) (lf 139273) (lf 139273)) (lf 7315365933) (lf 13758980293) (lf 1941709)) (node (node (lf 963857191877664902) (lf 11274616837) (lf 963857191877664902) (lf 963857191877664902)) (lf 1387141674136125460) (lf 52232641372183) (lf 811091)) (node (node (lf 6375612447) (lf 14228267092) (lf 6375612447) (lf 6375612447)) (lf 12685107381) (lf 105785658223678075989245982) (lf 3260681))) (node (node (node (lf 319495) (lf 3473729) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 131956025983066) (lf 127005338443943) (lf 127005338443943)) (lf 127008023044291) (lf 136905372803303)) (node (node (lf 10134659219) (lf 3178861) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 14027448519) (lf 69826438291503)) (node (node (lf 119309428007061) (lf 15435874309) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 136903762043093) (lf 140754200363224)) (node (node (lf 2214846489) (lf 98966247473176) (lf 2214846489) (lf 2214846489)) (lf 175925887369248) (lf 663585) (lf 3195157))) (node (node (node (lf 368657) (lf 3408201) (lf 368657) (lf 368657)) (lf 92919941079177) (lf 110514274869385) (lf 9150666052579048063176)) (node (node (lf 83417800140907063963435012) (lf 3359091) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62125695688745) (lf 7583965257) (lf 17114718415)) (node (node (lf 120407194837147) (lf 12080701492) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 6376087579) (lf 210015244632158)) (node (node (lf 6644129827) (lf 119858042454056) (lf 6644129827) (lf 6644129827)) (lf 1017924579749298371) (lf 1859779) (lf 3178789))) (node (node (node (lf 253969) (lf 3539285) (lf 253969) (lf 253969)) (lf 11745468587) (lf 1663051) (lf 130857723248810)) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187603) (lf 102157552558725185994768402) (lf 132507192107217)) (node (node (lf 2214830101) (lf 16107233392) (lf 2214830101) (lf 2214830101)) (lf 855787295844221098) (lf 1567302153985949724) (lf 3219847)) (node (node (lf 55528894275619) (lf 109963645616186) (lf 55528894275619) (lf 55528894275619)) (lf 125907840311491) (lf 130307766132933) (lf 3162411)))) (node (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 126458065109076) (lf 2751782947) (lf 2751782947)) (lf 56630687948871) (lf 128108608413863)) (node (node (lf 1187977) (lf 3375461) (lf 1187977) (lf 1187977)) (lf 15906218155) (lf 15906480325) (lf 132507057823917)) (node (node (lf 13745439023113) (lf 12482723845) (lf 13745439023113) (lf 13745439023113)) (lf 103916265447603) (lf 1540278906820018198) (lf 1859763)) (node (node (lf 10805829787) (lf 14630920282) (lf 10805829787) (lf 10805829787)) (lf 12685058205) (lf 140202699612367) (lf 3195149))) (node (node (node (lf 1368199) (lf 3391811) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 131956697071716) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8486466154191170060422) (lf 136904835915945)) (node (node (lf 12013723795) (lf 3211631) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 14966972619) (lf 16175194343)) (node (node (lf 7969822190145161576596) (lf 16643981317) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 170427658059798) (lf 136903762043033) (lf 1153058409375531192)) (node (node (lf 270365) (lf 117657945423896) (lf 270365) (lf 270365)) (lf 4765294659) (lf 6778806339) (lf 3227927))) (node (node (node (lf 630829) (lf 3539273) (lf 630829) (lf 630829)) (lf 101716168319113) (lf 119310502125705) (lf 9150666052579047833768)) (node (node (lf 117108257235091) (lf 3506547) (lf 117108257235091) (lf 117108257235091)) (lf 7583703081) (lf 1080978823360118928) (lf 9372026984762097385646)) (node (node (lf 102815008776339) (lf 13422878792) (lf 102815008776339) (lf 102815008776339)) (lf 11584825526706189451290) (lf 122610245001371) (lf 140754603065566)) (node (node (lf 12013838499) (lf 136350717116456) (lf 12013838499) (lf 12013838499)) (lf 55530505150531) (lf 59930162520101) (lf 3326245))) (node (node (node (lf 9961593105864873607174) (lf 3473751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550791339) (lf 14698520779) (lf 1941613)) (node (node (lf 2080579607) (lf 3441023) (lf 2080579607) (lf 2080579607)) (lf 3959840803) (lf 46734814781461) (lf 141303419347177)) (node (node (lf 237589) (lf 17046757502) (lf 237589) (lf 237589)) (lf 855786745484361882) (lf 8523604059) (lf 3293443)) (node (node (lf 55528894341157) (lf 125356808634426) (lf 55528894341157) (lf 55528894341157)) (lf 125908377215173) (lf 1062977070778040516) (lf 3309867))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375413) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 116561655005256) (lf 125905424130211) (lf 125905424130211)) (lf 8412670172895966150788) (lf 1892455)) (node (node (lf 1433735) (lf 3277149) (lf 1433735) (lf 1433735)) (lf 3020251173) (lf 981897982156300482) (lf 16175177957)) (node (node (lf 5838725143) (lf 1089543) (lf 5838725143) (lf 5838725143)) (lf 12550824099) (lf 118761551593620) (lf 141303419117745)) (node (node (lf 10805813397) (lf 12080021521) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 8523604047) (lf 3482023))) (node (node (node (lf 1122437) (lf 3178813) (lf 1122437) (lf 1122437)) (node (lf 3154436131) (lf 125358687682646) (lf 3154436131) (lf 3154436131)) (lf 118210990497987) (lf 1044962122311188646)) (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 7449747535) (lf 1957999)) (node (node (lf 101715094462613) (lf 14228168788) (lf 101715094462613) (lf 101715094462613)) (lf 99517816152213) (lf 122609976533143) (lf 3080313)) (node (node (lf 12819095707) (lf 16107044881) (lf 12819095707) (lf 12819095707)) (lf 139650796044462) (lf 1004422578034032798) (lf 3162383))) (node (node (node (lf 79791760533807327459983364) (lf 3227973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 139653412798566) (lf 26940786663433) (lf 26940786663433)) (lf 1477224663142154308) (lf 136904835899593)) (node (node (lf 46730922074131) (lf 3375473) (lf 46730922074131) (lf 46730922074131)) (lf 16040452267) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 50031738724379) (lf 1105937) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280857) (lf 1117012018962530504) (lf 1933500)) (node (node (lf 1335331) (lf 136349643374616) (lf 1335331) (lf 1335331)) (lf 6644392003) (lf 15504023779) (lf 3490073))) (node (node (node (lf 1286277) (lf 3195219) (lf 1286277) (lf 1286277)) (lf 8560081976655523119240) (lf 128106595131529) (lf 15906660555)) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 5704933443) (lf 62129722499121)) (node (node (lf 981871590655615122) (lf 14630469639) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399648939) (lf 122060489179290) (lf 17249067249)) (node (node (lf 12013887651) (lf 117659824472116) (lf 12013887651) (lf 12013887651)) (lf 55531042086981) (lf 1603336999258325028) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 126457259802696) (lf 125905692598437) (lf 125905692598437)) (lf 56629748359235) (lf 1612349146651181126)) (node (node (lf 1695919) (lf 3375457) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 7315497029) (lf 1941733)) (node (node (lf 118208171532435) (lf 1187973) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834789) (lf 118761551593620) (lf 9445818464107209818288)) (node (node (lf 1302559) (lf 13422362641) (lf 1302559) (lf 1302559)) (lf 11658617006051033448476) (lf 69825364451359) (lf 3178761))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 139652339056726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127008023060679) (lf 136904835916005)) (node (node (lf 3422740499) (lf 3457383) (lf 3422740499) (lf 3422740499)) (lf 3288719403) (lf 7449731143) (lf 69826572574799)) (node (node (lf 119309428007063) (lf 14630821978) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163571348) (lf 999917878962077846) (lf 141303956185273)) (node (node (lf 14966841503) (lf 17046683665) (lf 14966841503) (lf 14966841503)) (lf 4094042145) (lf 778321) (lf 3293455))) (node (node (node (lf 7379382255801213173892) (lf 3227975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1333091880732508168) (lf 1477224663142137864) (lf 136905372803241)) (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 5436448841) (lf 17114718439)) (node (node (lf 10404368998033204142098) (lf 11274616839) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136351858458776) (lf 1117012018828214424) (lf 25636626542)) (node (node (lf 6644080675) (lf 109962437656616) (lf 6644080675) (lf 6644080675)) (lf 15235326147) (lf 1892579) (lf 3244315))) (node (node (node (lf 1679517) (lf 3424597) (lf 1679517) (lf 1679517)) (lf 1400875) (lf 8560262138234951729288) (lf 16040878251)) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 434227) (lf 5839151123) (lf 1657386792661942320)) (node (node (lf 2214830107) (lf 15435874311) (lf 2214830107) (lf 2214830107)) (lf 105015911276699) (lf 6107603021) (lf 3162371)) (node (node (lf 29139809902627) (lf 131953475846196) (lf 29139809902627) (lf 29139809902627)) (lf 117111478853827) (lf 128108474425541) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 117661971955796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 47834057990211) (lf 128108608643271)) (node (node (lf 270353) (lf 3514795) (lf 270353) (lf 270353)) (lf 11879686315) (lf 15906480331) (lf 1941677)) (node (node (lf 963857191810515078) (lf 11275378728) (lf 963857191810515078) (lf 963857191810515078)) (lf 1387137825643986964) (lf 1540282755446358086) (lf 811059)) (node (node (lf 2080595991) (lf 14362001425) (lf 2080595991) (lf 2080595991)) (lf 12685107373) (lf 122610245099727) (lf 3293449))) (node (node (node (lf 581639) (lf 3506497) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (lf 127008023109831) (lf 132506789404873)) (node (node (lf 10403094675) (lf 3195245) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 14966989007) (lf 13503521126143398363182)) (node (node (lf 119309428007049) (lf 15436128358) (lf 119309428007049) (lf 119309428007049)) (lf 3422871575) (lf 119311441764505) (lf 140754200363192)) (node (node (lf 2214846489) (lf 102264782405656) (lf 2214846489) (lf 2214846489)) (lf 21475229728) (lf 193520355377184) (lf 3227925))) (node (node (node (lf 630801) (lf 3424585) (lf 630801) (lf 630801)) (lf 101716168335497) (lf 119311039013063) (lf 9150666052579048063144)) (node (node (lf 83418980732527781374738436) (lf 3391859) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703087) (lf 101553901283135817486237712) (lf 17114718383)) (node (node (lf 102814874558611) (lf 12482723847) (lf 102814874558611) (lf 102814874558611)) (lf 1414163272303001642) (lf 6107586635) (lf 141304358887647)) (node (node (lf 87650737709102135901454371) (lf 125355600674856) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1613893) (lf 1859747) (lf 3195173))) (node (node (node (lf 385041) (lf 3359063) (lf 385041) (lf 385041)) (lf 11611234467) (lf 1486230763086635074) (lf 130857723052202)) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (lf 483379) (lf 1744981) (lf 141303419363561)) (node (node (lf 4093911069) (lf 16643981319) (lf 4093911069) (lf 4093911069)) (lf 855787295844221082) (lf 1826911) (lf 3227907)) (node (node (lf 29140078370853) (lf 116560715481146) (lf 29140078370853) (lf 29140078370853)) (lf 125908377182403) (lf 130307766132901) (lf 3195179)))) (node (node (node (node (lf 73733) (lf 3359035) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 131955623329876) (lf 56627600613411) (lf 56627600613411)) (lf 98530627489893313900199942) (lf 127008828350631)) (node (node (lf 1319057) (lf 3391845) (lf 1319057) (lf 1319057)) (lf 11879686309) (lf 1062963875027697860) (lf 16175177933)) (node (node (lf 1261025489527685140) (lf 12483338298) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101716973740197) (lf 1540282755446259734) (lf 1851570)) (node (node (lf 10805829783) (lf 15301640209) (lf 10805829783) (lf 10805829783)) (lf 851282596235411612) (lf 140202699612319) (lf 3244301))) (node (node (node (lf 1630343) (lf 3424579) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 136354743648356) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8486466157489772093574) (lf 128108608430249)) (node (node (lf 12013756563) (lf 3244399) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 16040714443) (lf 17114734831)) (node (node (lf 7969822186296669536392) (lf 16644087928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 20804059158) (lf 136903762026697) (lf 17248919741)) (node (node (lf 270361) (lf 119856968712216) (lf 270361) (lf 270361)) (lf 5570601027) (lf 6778806307) (lf 3375385))) (node (node (node (lf 9887797121271134814212) (lf 3162443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128104447385737) (lf 128106595147913) (lf 9150666052578913616040)) (node (node (lf 99516339626131) (lf 3539315) (lf 99516339626131) (lf 99516339626131)) (lf 91882494582086001678942224) (lf 1080978823360086160) (lf 1974385)) (node (node (lf 120407194820755) (lf 14227767303) (lf 120407194820755) (lf 120407194820755)) (lf 1414162721943142426) (lf 14899962058) (lf 140754603065534)) (node (node (lf 15235063971) (lf 139649252048936) (lf 15235063971) (lf 15235063971)) (lf 55531042021443) (lf 55531981545509) (lf 3162407))) (node (node (node (lf 1302673) (lf 3490135) (lf 1302673) (lf 1302673)) (lf 12550758563) (lf 120410416439491) (lf 62129722662989)) (node (node (lf 47830836387863) (lf 3473791) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 5704818709) (lf 132507057856721)) (node (node (lf 499741) (lf 10200743953) (lf 499741) (lf 499741)) (lf 1548349) (lf 6376087583) (lf 3326211)) (node (node (lf 88253503491431971867082756) (lf 126456320278586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125908377247941) (lf 1062977070778040484) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p2113963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec448883470e76150c4928b6114fe2ed25b8cb7104991fb649487b112220d1c29e87390fda2f625fec2dd04a11fb649487b112220d1c29e87390e76008c00f876b12722fd448a82dd04a21fa43f6878d0f0a23dc419875117f716c41db4bcf958222725a9c6470c762f3c5a94bf98c6a19045ee4bf781d214225fac6490c7a24c449a8bc30d52228e451874f0f0e23fa5e7c935179e24c25f9c5e9126120a6479882897d3242c00e87450e820e741cd8be897e310543074bef8b921c7a5f6c02300420bbc5934beb881611225f4c69f00e51f1e012801f16111f161128b3e8f631f1449e8021003e1c9c47687890f8e2f4a3c0c07d0f021ec23e2c1010f892f9e3aa83b70dcb1b942db4be589aa16da5f1c8a911f2214a5f0c71d0ce92f7649a8bc312612c6e012801f16351f163e28bdc97331c642804b7f90aa1fac0128023003e2dfc1268b9897bf16d42274bdd8042007c0df81250f861e144198b7507652f6e1e5843a8c3f187c38f4bd585de0c5a3e2c92901ee0094010801f17aa14e449081bf024a1f0c3e287850f0e224442c876b127213542db84490aee102c2984bd597aa2f663b2894097ab24a407b8bd497af15dc2db4bd58042007c0df81250f7e1e3447b8b490a552f4e0df812497a30e543a34bcf97662f0a5e6c16306f92f2e34d80728fe71e2c3f94bc98d661d325e3c8e90fd92f16585889c978700940118af697830ff42fe46a18d3e1a825dfc6a9177b16ec3074bbb8b76184a5dccb6112492ede2dd86a90c212ed62c1875097672e5c3f54bb18b422ebe36c875c975b10bc3104bab8e9a2ea6585888e96631d7c5988760974f0b240484a7f94fe23da5d2c6350e692e8e5ce883097431f1c5cfc78911da1c9a5ccc915089e193c5cc4b538046007c3298b52973b23d44044b9b96521d325bfc025003e2dfc2278b9989aa24e25cbc8f5113d1a863508072972b29943f44b93912e1f1a5c8cac1111d2e3e5c08724971b193439a4b8b87f214125c4c813170f23e44174b858f0a239a3e5c8f10f952e0e1bf83b29703239c474883296ff18d43278935044a24525bec22512692dee3298b1896f306bc1d64b778ea212c43a74b7586fe1d125b9c30106ed1ea603e814f0f521f3647987cc96e3008c00f822504a224d416e863512711dd603e87a90eea1f342be814e96df2d944034b6d8b062da25b5c4850ac92da63938b0d961a1d425b3c6af0e992d963c688f70ea12d8e1ca837696c300940108b5c96bf23ac457861096bb138c2804b5b8f0e1fba5acc5970906159a5abc3f30a092d56352807296a7093448a4b518f1a23dc3a64b4f8a6a1cea5a6c5350e712b36012802115992d2e317873a969315dc3a84b478a721cd25a2ca65100d2d0e2be8750968315dc2954b3f8046007c59ecad104992cee2cd853096730ce459bcaf110252cd6353862296672a6c18948118f162042598c5a30d9a0242597c86d165b1e0c595c8e50e4d2ca65868726964f1ca447288f510120c5a592c78910e52c8e2808b219146233c4384b1f90e6225c4074b1d91ea21b258dc4d50d52113c3a78b0b10a52c661a2873a962f0c5c2f38b1595122032589c6a916231cac587c74f161b238c585c8f911ed2c2626a844e960f183c582cac111c52c0e01280231603179c54eca9d0e512bfe47388e911952bf62cc853095f71dec0a74af98826183a57bc5bb0bcd2bd642c88cf11d52bce3b887f504e11f8e47087e2903f1e3440f4af18f1a2bbe471872895db0bc4575c02300420c5a574c42f15952b9e1288ad195a21fba572c3fd08e52b8e317873495c31abc3a74adf8f12216a568c78711d61ca2564c02500460084568842f11ca2b2c3c1892510da227c28087150bce2b2256ec53f0e692b6e20e85170962183a56cc87b11d223f256bc42f0c4d2b563d5884f91c2213a568cac715a12b3e03e8acf0f512b4e20a844a8b1713ac2c5841d0a2d2b46394893c959f1dd43fb8270959b13942804acb8a6614b2564c9310b8e18c43134a9b8e521fee54d88088ef71f443bd87fb04e12b1e21785390a592b161778225062e184c561c807158323e44544abf87ca179a55ec5bb0bc92aee29a852a95730bbc47b88fd0f1a1e14403882f102e0c541d9811b06752ade30085ff093a1a740394ab58c0217fc24e8400955b130c5564ab38db6130c0484ab184fe19ea557c2330c7a189a556c2cd01212aae3b4875c9553184412588a911f21fa2553c4970e812a961b4856095470e8c1d0809095431b2c54fc7670eb92a7644f8a9b91ea239254cc107020a296a54bc819115f233c4574a95862607b43014a93817a1c7a548c3a30b461d8a547c0c3062d2a361bb81af0ac12a2e0b1856095131e1c4514a8782020cea542c22506712a0e3c1880906292a062e7871e94ff1e344354a7d8c0617f4324821494f7201c3c688770a2d29ae00381fd14d529e61cc8a6094ef19d433d82a9092e01ca53ac7a90f3b017c3ba879c94e71dc40658a718ede001a537c5d5090a19e2536c00714d7017c3b788f10f3529a619c8a6791c6299647c881294c722a43074a618d2e1a540394a5f890616742af4a5d885e14a223fc47f07a9296e115822d14b3001c03e877311e61ea252bc7a900f9295638d872511aa23e44714a53879e0f343394a5181d2142a527c029016e060c0b2807f00e5) (q (ReplayFast.packedGroup 6 0x26944d48225190b0b741274c8394fe238a640c1010a3531fe1778314973f2e7c43f4c7398e60c5263ec395074931ee05180a10d7e31e6344870e98ef0b743754c75968a0cea639ca7f100d31c61bf874698df0d1439b4c6d836e16da635ca9d0bc931a60df8be498cf1d9c3a14c658ece1d0241cc90307661e2e3c5883898c70dfc061832906362622630c5830e99317e29c853d132226040df87c498bb06fc08f4c5b87ca2c2262cc2f70675315e26a86e898ab13543784c53882a184a628c33904860ec2627c3e30bc531361ed840d0895312e27687709893027c04e807f129203a41988139060a045a623c67d0e8d3116112861298871404620c573187f139c2748a6c987b299c19d4c3b86060c1400d4c398676048c409c81311f21efa61bc7650e8130d629c853513220f944ca4c338376033408f4c31800e1f843b9c8f30ee530be0df83b8985b06f453aca7500f930ae205851c9853040428e4c2785220a2c1dc4c2582020cf2531c41509aa1ba446388f914c5308e177833a984306e41db4c1f89c6266260bc0cd06292d760688b5c982706fc2db4c0f87020eca604c9451216024c07c80fd14b5301e17883810625301631f86208f371e6c02f4c0383f62afa5ffc26713092fce1f285e294e30bd43b8c77114e12fa620a8516967f034418a4b3d80fa1adc3d7888d1185217e478885e96070f3424a840695cf16ec35e8a44959b02f4088489f893612642fe486d846e188a42ccaa7090d202621b8c0e8fdf00ec01f853112c91f1e2e386008f8b010c092478d945e14d45114787885a18823c1c7b112220074482890b0f8e1f1402880f70f122454490886d1252304c4928b03101224640748783027206cc011801f0e5223ac3c387ef04a20b7449c802510b2112c2058ad3126a093410d88e70f0a20cc471878d11ee300c1d9862b06fe1c7419747838f122c0c3e389150f8a2484436892910122464011801f0e5223ac3c387ef04a20b7449c802510b2112c205844f09922b4c49a82d1049a086c4728783113e238c3c688f70f62244460186290e1e2cfc610486d8f121f1449087b1122203dc012801f0e56238c47288eb0f1a1e0c3c388f710da2164225840b15922494566892d180e14c2564c5370a591f163e389150f122c0c3e289191013009401180210e4e2b9c47289390f06202444f831b062e0dfc38b87430cfa1a645f947c58f121f1c48a87b11222008c00f87c51252304c492854101d21ca447188e511d61e343c1878711ee227c3f7824d04a2089416e8935127218dc6018bfe8f8b1e243e3891501ee008c00f87290f8a23ac49a878715921fbc10d824c8f8b1e243e387c512292cb61128b3c8f8f1e2460b8b2d12422c0c60288eb0f0e21643e38be9127130163938788965b2cb46028918965b1e243d88911165a24a460f85411811308633e85eb1261307e3c48b2d12521ec44888343009603dc09f80e91813304c4924b2d8f62244407b853b0a5a1ec448880f700960d0c29d813f01d224943c480db165a10bc49a886d113e30245e1808b1262192c4858905003a10ac21380910036081460ec23104d12cbe597850098372e143914c19919e2162581c7891606305e5f68918981f1b1c3104c0597da1e225f5c67d0bf92cfe011801f06862454128824d05ba089449c862d12692c0e60787890f622444012801f180a1cac47288eb0f061e1c436885917d62d84492854112422b4c22587c7126a102c49c862d0dee18e4498891516062cfc2dc8c15843618aa5f5cbeb1809304e5978b609823102c3154c0f980a1e243d8891117d61c9c47188e511d61e343c18787102623dc436885916c224942a089210f8e24e4569893515020bb438e8bb512821b143118c0d84360ce2569c025003e2b4a5f5c7b1122224a429d8beb1241302e15983b697d71e2407b8025003e1c9c47188eb0f1a1e1c47b88590f8e24e43b389410ea215dc2d78beb0a6130264858905159a24b4296852b0b3613040484c058f121ec4488872711c623943c6878311ee21b46028b6117ee2492602c0f7125230144928acd125a14ac603c5990aee1d444a04c058f622fdc4884c038d4e1b143a7894097ff00940118bb91262179c59f8bd98b72086c3114bb987fa142a573c023003e0b745734b71868e1ce25a9c3470e6d21ce2e786208fdb14f439d4789927a2f643d889110fda24645ff892916a6008c0108349122a0bbc18b8809101e1e0c3c487eb10e62dc439a85431771300635f8aaa97ff1ec4488853d0e721ec4488853d0fda2464011802106922454177831710121e0c3f5873516e3008c00f8b708ddb19f43764bd9927a2ffc3f68919004600841778317100e1e3447b8bb517b12ffe49e89290f62244429e87ed123203dc011802105de0c5c403878d11ee14ac2bb875117b12fe62c18bf5976a2dfe56c851696fb23a443d4a7f91f221da3f6c7ed0f6224441a38a7f16a71cdc39c85430a8a24944908b6110da1e0c5bf4a7f8fda29fc3968bf512821da449c87b112220d1c07b890b120a008c00f801d17f2245416e82510fd61e0c4368b61124a03a409f80510c762df45a94bf98c9218f45bd8931126a24845e18b9716fd2fd63f68a7f0e5a1ec4488834701ee242c482801d176a23dc3c6886b113a2d845fc8925127203a45fa813f0a1e119c0284a7f97b2) (ReplayFast.packedGroup 6 0xeca709c4830abd239e47388e91c2323f45da4e0f8b2e157a706c8f70e9d382e34487429c131c2c25c87129c0f120c2e786d10ce538161e586269c072ea42db4e0184aa11b26ffc21b0816189a6fec8ef0e4d37ee3358564901723a44054df98d2219cc24a85fc9bef06a41bb4df584f20dd23d3c7a700f937ce20a8d9a87db113422783bd07d937c615c83389bdf16243a84ded8b9e18aa6f5c17d06291e8e02f888d0f4537a62c68de789d6145a6f2cc1b119522b645688e91bc723f46304de185a209b2467c5b7119b233446788929bbf0bbc080833d1922147a6eec6490e75376e2dd8a1a9bb31e443b9c773000d2f865f08374908f23844234dd78d4e1aa450e842f10e5375615883389ba709f41ba4dd18d5231826e7c37f1b9b030c18a4dcb8e323202422c8f310891cf632985450e79372605b818301e5371e0ed82189b8b012c09c4dc383c607841ba4dc18d4e102c3104dbf8b6a1bc26dec04b0a8a05026ddc101137536e656c8c809b6f151439d4db58d9e1d8a6d9c22b0b8618426d8c6530a721cf26d7c27f06e936b618083749b570f5c2f34da9884e14a26d3c5990ec5366e6cd860e9b4b192439b4da38ca632b26d0c6530e75367e24083d49b3b13ac50c4d9b8e2a14726ccc3fb0bf9365e1be8375030a29da6cac07d0f4e1e3a6c9c67d0de12f2e33e86748d3b1a745e5484b91e2212a6c8c6cf1439363e2f285eb0b7a0fa26c6c8e9115a18426c5c2f706b136263a28b878ac2157c1548185154e01ca1d4c1ab035e2aea1d3c3a901160e9a43bc1bf19020ecc5c388769b0f10543918c830a3d3346668874e9b0b1854696cd2d1159360e2c085b70946145a6c0c06f00e20e7a582c725160a184a6b9c331065a062c0774ab5956a1fbe01686008dff1fbc37f8085010e25546b98c7d1af71a246334d738ed21afc3af4c7b85ee0ce2598c2ed0e3d2a8e3278c6e8dff35ec63d876916621da463d8b8d1af62a8c36682bf1ae61bfc63c4d71873a1d1246bc8d70e35349610385fe954735ec63d80910b46300242cc1a70ac11fbe6b88d7b0ed22e3463d8511061a21642cc87610eba1fbc55186cd012206ac6924d7f8d321d026b8cd7b18f61da43628d2b174a18d43af85a30a4618a45d3c03d174d21666bd8c7b0ed21a2435f8c670ebe35c41b18aa30cee004c42c4d7d8d9a0e843af4d7b8b422a826bcc029005a142a5c6c539171935de2b48a329aeb0a841cf4d7198f61da43ae875f0b42168c6b887350a720e9415f8d738e161c4434f84da9ae31da43af875d0b461bfc1d282bf18f135be64c8a0e9adb14d428446ff8dfe1d0263dc76918f535960fd8d65197535ae4bc80909ad306ac2984d259a4a14c2691c0170032348a6b3c1850ac92ece5d9824c8f4f23c43d34d65962a0c4a6b1ca370a7e282a6b0c60f179e178a6afc02903161a82646c71b191a145a6aec029005a14326adc2f1062535663b2875c9aaf1da439a4d558cfa354e16e86f099bb028c04e840b082a33726a8c2250c2930ee487894918752b9629f8ae490df23a443748a191d222826a1c8fd0f8723a43e14c8f9a8623fa42dcc8f10b5353e0fd8ac49a9b0d2c39d4d4b87662e2419d4d498ce2159a42bc8e910ad351e2998a5c9a8b205c19d481d90762072583c5bb160d350e457860e9a8319c41be4d3f8d5234f62e789a49a7701fc0308d39817e059257acaf5088d34de00b8435022214c269ac6cf0eb934ce35386749a631a9c3744d2f921e252461d871e9a5b23a447e874e9a571d9c362875c9a53145c3078af1915e21f2454caf11151349e2be8b689a4b10ec00b801907a6348e185871e995332a447488cb18ed32a64568ca89a43344441a4ced814602846764d1f930a194c2384d1d977e32743a84c978d4e325a68dc2330c4534661808bee9a2f18bc311487b91d221ec28b4ae58c8e028c04e8ae49a2b102c28b4d1391fe1bbc688c8cf1199343e20a8d0d89aa111a685c3010e3d3426182871e9a0f190c5e04d058d32028c050876b0c821c4a681c5c7042218cc3004d01882a2ef267fc8f504de20841ab4cfd8d52105467dcb7f0e9933e60808c8119220cea67bc6330bf933d638b833899e70cec54c83388f571eac03e4cf1960e1c8a677c62d0bf933b63538c7899d71a9c5cd4ce98d7a32d2673c89111d221ec6404ce589d615e46404ce38d4e1c3a670cb370675225644b889499bf01fc4a480e901c6044266ec46b13211e163c280c310160c5266dc0f70675333604f809d068e150c6664cd981ee146a66bca7f111d3356354874c99a701fc4a48127016a0442668c6e911ef23dc47c88c6999f1b743394ccd81d2050a665c6a91735332631e89849563175c5584cc785de0c4a65ec0c319793316071833299870d441984cc18ece31ea65fc34d01d20d4265ec3d70a1532ee0fd8abc997319bc1be4cb78a7a2dc265ac0a301421dac659c6350e2132c633e85e295ab2b5403e4caf81460274217863b0a7211c2656c5390e7532ae06883169953191c32989a1130a329e2dd8ca5844a1842651c75119430ce464fc8fd102f23a440b4c9d91fa326e47488ac993307ec1898b15157d325e35489a5192b173c3394c9380c6243c0ee8214992321fc647c8971035323643c88f511ad322e051809d01062524032890f0882101c2364c8983f60c6a643c62f0c82))) (q (ReplayFast.packedGroup 6 0x279c0fd84e51d25396672c84e30ad23a5649689671336275451b81fb1d271c9c73688e49d230e04742c2dd125d17a62f48e799d0a286a2f4c5e913a2286450b89e509d60bc46ac8e791b2316ec6c845e99d12138c2b489d513d207ec1788d591d1e20ec44e88070bd13a3e2dd86cf14653a3617b88688bd31d043a2867d06fe17a427f83189d170bc44344e898ad22892738ce711cc53a1e3bb87ce9ce339c472d4e778b7616fc73b4e719ca639c45118a1b1cba2742738ce711d0b15a45184e8396ca223a740c7bd0f5539c62b48e709cff1d4473ec86911f539ee1788e798e3620444aa4e77806e12a42108e75800e2142738ce53147227547388a249ce719f43a04e7189c607ec4cd8967125a39b4737c8fb0ea139b61788b9d10d20c5c6ad85bd0b7e034c06583871cd71dc4734c5710f35399e2dd88689ccb27a42bc89e69cc727dc2b489fa9cc3288c72fc569147139765b789549cb7279472cc56913d1395e275851a92ab0e044aa4e539ca639562be85831449394e51785791471394613a86769c9f16842d18012896f12dc26084709b2f09fc6cb4e4d89a6133453a4e4b8202147a724c1a902cd391e041807f0b55391634e807307fe180a721c2370c55390613f86a10ce938fe35086729c7b023c25e8e3b8cf60a741404e39807e00ec2964115835a045271bc4b709bd38d60d481648fdf00ac3f74e3389aa010c2264e318b4a13142d5808b035a1b7430c852c9c5f131436e8e2d811616b2715c5d70b530c0c38f45a58b5202342d24e29811202142d64e278dee1bf43394e258baa1c7a711cc91067938860d681169c3f17443104e1d865e0cd4181821680a302740284e1b8b920fdc242850d0ce60a742b28691149d3866004800b0615385e08089be9b8f00640f384870cf525f62ea85d7003525a600a830512d125e6037816492eb00ac014833492e300fc01e862a92db180c4a3c1db128d25a6071896586620cbc152821692c3121423e895d880614124acc63b0e75255617881fb0625254624283d4929b14fc4a4c6470e750a76339829d0cf5251e14c8214925f0bdc112833912132e241d84905844a093c640804691f307e455e48f585de386200dc93b003523a649588e891c3249c47048df927e237a46ec94311b9236e49188da91b3246c46c48d79226235a46ac93711a9230649988c0916f245c45b489b923e226a44bc92f112d02464878090911b243c4464883921a220a01cc027007100be483802e905b007441648f38056371a478c2bb1c2d01460138050809b009c026404f804e013a023c095008d011604a80448093025402440478062011a022c03100890126018804881232424048401380260242008c0110121003e0078090803725d400d48e992ca006a470c9610035237e4bc801a91bb25f400d48db92ba006a46cc9550035235e4a6801a91ab25c400d48c192da006a45bc9510035226e4ac801a912f25a400d488d9292006a441c9470035021e043801a810b021400d403f807e006a01ec03d003500e601c801a805f00bc00d482d920a006a044c089003500ee01d801a80bf20b402f4007905a001a3eec82d0fb91e66416879880fb223403e477d911a1df23cbc88d0f2d1e8646087a08eff23043bf477991821de23f2c8c10fc91e5646087948eef23843bb47d991c21f623dec8e10f791ede47087b68f2723843c944f591e613d243fc8f3116d1fde47987f68faf23cc3eb47b591e61ed23fac8f10fe91f7e47887de907f23a441f47ad91d21eb2434c8f511ad0f2647a83c8907b23d4441482191ea208241dc8f91079075e41d81d6904b20ec41247c990761f223d2c8970f49219e44b887e8e37237c38d484191ba1c6a41fc8d90e3520f646a871a8fa7236c38d45c59136171227ac86709e91ebe43484f4879320f41e447ad907e0f223d2c8410791075e3e981d680fb1ebc03e47a18f5a01f202fc7a500bd1e7e3cf805e8eff1e8402f40078efe001a3bec77d000d1de63bc80068eef1ddc0034d618b76358254cc0331531296e01a8a5a9a6f004c69b476f80461dba582c5bb160937e62e48df88e7b0d2439e4dbd869236f25b1c30116c52ace01f8ab2821300cc08442df81320b7a06bc02101ad036601080d883ff008c0ff420180460802117c035045d107e01b841e884700dc2114421806e10821f5c02507d50fa601283e8955f174c5574047803e011a022c01f0089135e04d84d68093007c02440d580420352656c6471959371e14c8dc69c2f028470b4bdb807e2f6a566c03b1599137e05184de888300fc2204439807e10e221ec03f087910fe01f843e887700fc21d4405805a1012028c03900a1138605184e089b7028c26d44dd81461372076c02901d903c601480f081df00a407740f3805203ca173c0a105cd0bae05082ea8387027c0e1404d807201320e2c09f0389013e01c804e955b00fc55641118076044208ac03b0229044e01d8112847b00f411e4239807a08e208bc03b022d1006016840081eb00a407a42e981420ba20e0c09f038108ee01e823a847f00f411f4407805a101a201c02d080510260168408843300ac10c42178056085a10ac02b042937260148dc8960700b45814c2b867e0cec10d8719185618a23b7c5bb0b82170c00382010ede23c43ea4e198e2e0be40ff85e49c2f0a5c1744e15837e) (q (ReplayFast.packedGroup 6 0x16c41d94f5b8b9e19d27accf431e9a3d4447e87509eaf0f942f54f558a7239c27a6cf4503f60d4c3a885771eaa3d343a04f5580c2018c1cf87449e9b3d2c5c34f459e9a15447a24f538c8e1cd27a8c80b180d3d3e3de810906753d36481878b1e713d2e34789329e8b23f447d882112061e2c7a24f498a8a39c27a3c53908e53d164058f2b05e20e041d88d5b062a0d641ab82d305b207bc0658afa9e87261448b8f15070d3d060688e151e7f2e8c18a4f3d94c23cce2eb82770ce90e1e3a889030f1623ec41088fd10160e0448a89830aa2356c79c83871e653cee271851a9e730e0479bc1b907650e1e1c382f1050e0d5a79ac10113653cce47e880b1e5623ec41082f107020d6418a80a91e63053c797c7d10ae21dfa796c4e3107d3cae17883891b13034c18a4d678bd2359c6c44f298026003c01e4f278f9a1fdc138835d0152053a791c5c70d0e3c8a349c5c90d26180a792c043089d3c8e31685fe9b1336244ef8a4d0e8a1d041bf8f1d1d7b1a3c5204d899b123af45104f218cfe134c3744ef783f616ec65d86b51ded3af64e8895f13263af42c485871e2f1c9c789c8e511de2e74410878b05e20e047894d899e2e1d143a0837f1aba3c643a885771b1226b478e8f1f8d1e268278ec1fb1536356a78dc1fb0bd53c662a88eba9e2f27745948d5d130a2d245c34d679ace17a26a2cd4511f93aee481878b11f6208447e880b05e20e0475d4d6786a6359c4d88c751445359e6b38995124e3af478ac577170d1ea615b87a89e270c541ac83b11c2a0ecc054816f05a63c1e06b87b70f552e1e3a28b870e813af6178855107023af43a84d6786a6359c63ac7410d1e31d26b3c7450e820aa41a98061073d31d63a28741055235746c48c75031601cc5538565016e38d263ac2a91aba1424286853f093a100c03983cd1acd17a663a85e91cb53bfe35e8620904b209448145e998ea17a47304e958a7a1cd43178641148e3a445254b17948e0b7431a8a4a8bd331d42f48eff162e2da42be8a191d2a3c1a788c5730ae21e7276ec2f11db93a5639388e5173a2e5c39082f103f63a54781c31709fb1c5427e85e6962f3c0c3a8857d14322c5c7834f0f8d521d3a736c1ef03ee30fa58bcb1703f615f44cd8967125a16c47368831181d2c5e1788b16968b2d144aa4b178e2a07ec27d84f9162d3c2e58a83169e073c0c5108f098ad228da781c8ff1a2223f4781857d14323c245188f0b0c5e19043238a33146a282c3548f0d89aa3b4a785c7c30e6a14f429c89bf141603442d887c49e1323f440589549e073c0c72e8f079d8a28c2782c4e709d21dc2781c9030f1623ec41088fd10160bc41c083591ab60ecc1ab83b115d6051c0f781f7012e0b4c13887fd0ad61e8a780c56913a93bfe4ea8efd8ad2274277dc5771d4f03dc55d4c758bd23a9c63a89cb13d215f43a888fd11fe240c40b8d110f163bec5b489f09df714d463d822513da39c45d289e313de0b741d88ef986fe1d0c33e8c549de713cc3bb4c759d4e3b142f48ef318ea3a946938a309def179c52b848f0f393a6e341805f117531d663a8a310afa3a6a63ace5d05e215dc2be8a37157603dc63a89549deb0ef42114ef385e23a9c76284f713ae27542be83810ea223f447d89031016205c410878b06b20d5c70a814702960e0417883b11ab60c541458dd503ea2bca778c5350e693bbe4d1896f14e93bb60fd8cbc9d4f3b1475385e89dd706fc0914ea793e60bc44ef8a411d4e293429a895507022e7441883b105ba292c5d28a471ce6359265ecb97173a179c65e83169d4f3a9c5204ee989e221a2773c223043e2962772c38106293b8e29b85049dc318042fe82a704293b7e44f84da9dbb0e1c76dc1f706253b6616e8c2e9daf135447f8d111da53b5627984f102922962769c2dd0ddd3b4642f879a9d133a2450b4ecf8032076455a4ecd89c633f2765cad90e9917a676285e89d932ae45da4ec78f16240a761c751044a3b0a762c68f0e813b0e64f8c7a9d8319042ff4ebf85ba0ec275ec8fd11f6240c40588210f163aee18a83591c2a0ecc0b780a90322053c06b87b70f9d3ae647d874c9d6f1ecc06b4eb5898610e2759c5c70c5e1882758c2dd18a93abe3938a3695e7035c57987b29d5b039c2874eab87ee0f52754c5c70bf917a672985e913ae27ac5208e9b85e21d4447e89031016205c3c5838118a2356a2f4c5a506a63a6c2f44ea793be3a9654d89549d37394c74d8a2f13a639744f34e9b9d3628e44ea8e5d13d13a8e06b87790f713a7631a87369b7f1d143a0837f0cfa1a244f782dd1b7e0ed274dc4eb1d3627cc4e58e9d176a3a8647e82f7107d3a7627587170b7a16fc5da88fd11f623fc5be88211a223a7428b4e9f829629b274ec98712a624643a2874106fe19f4344835906ae27bc0a4814b18ee1ddc25782b70f553a6e27582f11d36277c73f894f122a0bc427b85bd0b7e0e045da88fd11f6240c40588210f160d6470a814702961dc43d980d706293a6e74d895507022e743a088310d120ec416e8a4a9d3707ec5da88fd10161d141bf8d5a9d331edc3cf4e9789221e6a749c4d5089939c631d87349cb3026c04b85b68bd339c42f48e62933b2674009800f0022225a2f4c5e91cf2396450c8a1713ca288427582f10e4e23944348d910eb9396672c8a2d13a624a44cb8963144a) (ReplayFast.packedGroup 6 0x375c3a8858907020b743a783b10d6220cc418880b10423b7418a8d5b06b20d5c054817103de2bea6ebc55105e2287c4b989a7138a0e043a88bb50e9e2ddc515853d1e5e2e744108f2b0681293e5278ebb1bad3cf626a86ee9baf375c5da874f0d4e1aa479e880b07023a544aa8d5b142e287450d81ed0c5e3d8a79ec8331fc90f66792844d07b2108a6ebcbb50e9e1aa474a8a17143a18ec6eb4a5d8a722972527ce95143d1ec63d884f7149e3cf447e88fb1206202c3c58fd09fd30e0475f4d15907e16e468a86269fa32084178838107660ec418a8d5b06b20d5c76e81bd05a602a47f44f3d8bd207dc3b582f11e7a0e0416e8751076215dc72988331576205c66d4f3d968628d2527c5e903ee293c75dc9030f163f9260bc4b509b9293e3b582f10ea21d3c5bb857d0b12259c4cd8a3507023f947e886b110661e8440587d1182e0c54062814e8f63154427b87b11d761d3a3d8c1f70aa213dc1a986a71fe23aec6ae8751176a15dc3d8855f0ac214242828495079a3f1407380dd149e05940318f3d01093fce71a85649fe3154427b8ebb1fa21d440a285770ac13fbe29f8f889faf3f5c2af4fed8d0e17f27f5c7b701ad3f8e3018f45928e19e2784c9470bfd07de7f181f71652288478481f71fc62ca44ee8f4514413f9e0c9833a9fc707dc27b8fe30afa3aea7f1c1f71fc627747f38ec314893fa60f78af29fcf277447e880b1fce0e0472e8d5b147e07b47914fe78eda17a27f2c3811c293f8e59481f69fc313547efc1790b6d3f762eb871e9fb70dfc6234ef5889a3bd479241f783ee1d427eccfc50ac93f5e0d485649fab122c2db4fc5830602dc0764f13895e111a0fbc1f705e20d4c2bb857d1e2628dc2b081451fa23f127e9c1830a193f4617883811c2a0d647e6c82110613f162be8a370b0628b42bb89c70a6e3f147e4cb9d1e5d3c4e39388e5104215f42bb82f11e263f244ea4f138e4e23942c385890afa07dc27b8fcd12ce266c7894fcf8086113477a844e9f9b20842bb8fcb85e23f262b081451f8f0e041ac4e93806e00c4749895a94cf1c945338c7a9f8b357428485610186060c05b8165062a01fc1bf8a610e8d3f0e3188bac8f5316fc2de849114d90d06178831506b20d5c06581990f5107de1a087510afa259c4cd89d5143207dc51b434186821d4278bc68f0e8d0d061788577068227744e88561028a253c48a89830b0e16243a78acf1e2b306c4114acf86be0d6414482b71eb10d062c3858906823a544c9895f1e2e28821a0c5870b1215dc17883411326257c5108f150e4e23944718561104229940a2874f18f637c41af821d159d0d062d785830aee15441788341012a26ac4bf89970e4e23ac4718c1914ca0cec63d80f7044a268c7b085311f83263c7a6c40b08990d062c185870b120d043a783811e990d06178872711c629940fb8033006a0d027dfc68f0c05305e1788389182d3a561788e949f733ee41ab4fbd848e18527ddc04508993ee613786749f6f3eb46c54fb585661ad415c89ed049e351c02189e29673089459c4fb38926136a7d8c989001e004c00888d89f5f171c5e04fad832e02b40a74fab882a35427d4c4cb082211327d3c4cb08221122443c77f110d3e9654d83149f47150c39c4fa1802222da7cfc01111bd3e7641083589f371c9c4bb4e999d32035a7ccc1cb050e09c27cbc0a709de146a7cac5c90c053e4e26585b69f23030c6b647b18a6a150c4de41218042007c3d881209f1f0ff43024f279e4e295a7c6c44f131d3e2e4078b9302413e261fe85049f0f13bc056851a9f0b0fdc2824f1595363b723bdcf1503de1dea78ac2f11e560c54065814e9b7f16ec64c4b7f895e145a58bc59116fe2f222f4c5e9162e27cc4e58f150ea223fc68889030f1636fa7c1c6890e813e064f786a913d93dfe06781249e2b262448d8f149efb18dc5d64f7b8a7614ac7bcc0f718b13dde053833a9eeb07e47ac4f738b7e16f43b94f718b063cea7b7c4e709d21dca7b6c80f1726203460c80d100860f945ef87c49ed7160c2718f699b722ed27b3c5c90bfd3d8e2e38eb3086a2ad27a1c1e105013cbe40a88fb06761d445a0c0f71681359e3f5824a83ef1c9c4728b9d03ee301a58bcd670bd23d0c1788b1713923a561c08f40962f277c7b18a4d135e2504178855107022c5c51784e31d2a3cac76e8d5b062a07b40658f2f1ece25545204f678b723d4c34785fe9ea719043178a4b1d0a291a798c5451ea53cbe1c082f1107e208c4198f2e9d2b0e041788807173a299440f883106760d6479c83b3076204140b782d91e612c5e1c082f11d2a14f439a8a4112aa201c5ce8a6510620ce41d88225162d3d962718a2e9ec726bc4a082f10aa21c9c47288ef173a20843c58f2b1dba0e0418a80cb1e5f3cbc79c814f06b13d8629d842f0a59171604a809904a10f0615982b9049507de39388e316161d442c385890e9e23945ce8f2b10422c740fb81ef03f6008c17885711e2239b43d18a5710d21ad415b85c507820d5c18885009ebf0f044344f5d86fe05141ac4f599e22295a7a8cb8510453d36178897713563d344038a65103e0cec74080ad06b13d361788f2b062a032c7a64c5191c623bc532878b18a13d364bb89ab1d023d3440a4e81867637c474081089e9b20841ac87a906ad3d0e7a18f4d1eb23d44419874506fe)))) (q (q (ReplayFast.packedGroup 6 0x15141a487ef124622dc49981fb07ca0c4c58a85ea9a97019c006800b0012386418e90871a96235a84cc7650e8a003400580090aee15e46ac8761112e0d8416690978ac2069c1d2509585da207419d509392360c0444d508f801a002c0048599112e423c848c5351af1352e3b282ed001a002c00487391a9615dc487909111d1243e487800d00160024080833b1036219c6408f3b09d6238463a8896a123003400580090b3214d444b908f8ad2249a6a5ce1912ea0dfc3b287370e720bb4006800b001235643b082cd074a02340d58d4b11d214e429886190875352e0df81011a9542360d08760a10f1d9439c8029004e0024843853d1c42422e09c908983460702843cd590ec20b341d281ab034204e2842c2250b820cf40828776a1070d1c074832ea1030dfc199507f8a3a2bc6578861297c72f8c226507d844a040420a8c2920f7220440e833ea0f3106c20e8a58a0ef0e6c1ce8072a0eb41ac19d507398ea1d143a0839707321274039507182b61592837c3cb088141b62c08e4aa0d721a440a4a8386762a0c40a506986ee0a6c1be50679bca1ba2832c2110bfd40de2dc90370bc5418e38f80b9060e00fa830cc7720bf2e5c464505d9142202c82dc5e520b31c5c18950578ea623dc63b505587ca139480fd01f0bc5414e2df82f3107d29ae0fa8a6a9dff173c77f50518b7e0bcc434504f8b5e1ba2826c5350a51412e532883b06760ce42e080f901fa296a824c1a50221411e276840d0a39411606282f50629410e325804b08dd38ee38e8e3aa0830fe47fd503f8022004c01d503d8d7a188a81dc52d09822f6a81cc4c317b540de1eb8504a06b0c5c58a8af699df0ffc6774f8d813602547c6503387ae3ff2818cf9906ad40be0688fa48ff71fec18a502d8d5e104467d4f8b8042007c3c48aeb1f162442815c7c9110140a616b83b0a04f138c4e8502588a60f2c201502387a212ec21c502199362df46284b1f963e140278acf1506ad407e54487d2a03b3444374501b8136026437750198d621d3a5aac6a316a9405e2e281fb133d0f861f08446a02b2efc50e4fc3806e00cc28e4a7394e61e6a784c3e70cfe3c6a77ac5c71f85314620a85e98c1e1c5428b40d998a227cc4e585e906a603643b589ef05ba3c242bb857d0b12161c2c189e913ce40544f184d51dea344c3a74ef58ed627bc26a89cb13ce0b744c3895313e61a9c35886a90f0227b442885cf0abe1c7c24184851dea26d429e83a70a5602f408688d91f62079c0f182cf0cea0a8c1754ef5a012010c41988571de9405629c8529081610bc4f68d518d521d3c47e8c9b1aa13c263a889030f1623fc68889cb05ba261c4a9891907620edc1c2838303723c2426a8c550dde19f435386b10d521abc4f68a570b9e19d43ce89470cfe27ac31785fe9e131d44481878b13960b741db81b907620e0c1c2900911fe344447e8bc7130e254c48c89e31e121bbc2698e4d0f3a1e440238221049d3c264c3895312321ac43578f0914ae1dec4f5879d202719fc3785009837e0eda06ccc5113e6261c4a98919139627c406c89e50e46239447188ef10422994585878b16d22ddc3a78bb50b124024567c2f706763a040568acea01306fc70a83b707064022808c22518f540261698f589ef71a04375421f8b86087c3084f098d4e1aa44f685cf0d1e18c4784867481b331444f889cb20123dec39188ef0f1623b45c988e3161623ac5ad844313e62da45bb874f176a15dc2be858913ce27a42af80d9136a14dc807c505201b0f347dac4950805036627b898712a6010c0df8e151f6a0494091838514ae029c3da80d89ef731444f889e318a227cc5b487250aee15f42c188e313d2279c53285610a6614247bd8fc4a01331444f885e90e4e2394410876d13e62da42bb857d13d21584804814506fe362a805c5611f8a1432804c6990e8d3ebe3188faea0070c547a9c0c30a1131460fb89df0bd231443b58a4b07020b7480489df0ed6292c16e83812006277c1c08d5b03da1a3c2e48f530bfd4026520900312a9401e33f8681200b1e4c3cf5003973a20c41d85001850e111a247c4d3091e1ba2628c1f713be293417883810e4e23945ce8c51180d3ffe2068af29ffb030c2864ffb8a6614127fcc0a702112a3e0f68a8e9fef14dc2844ff59ee617924a4c54512913fc624886e89fa301cc78cc4950ac93c062ff86030c8e1002647c6b30826323c5e44af389da145a3d8c4cf088d14865be85208ef7026c72643878a3e0a1e53f885283ef07dc178877b1306253c1c0828713a20e1c2bb857d0b0e160c4e98e95136614f429580f71e5e0cec5ce8821103a3cac1a089030e9d0e1e1c38f00850f07dc3bd8353050e15dc2be858313aa274c29a8abb0ac214240d280bb1f8a039c0b2428789ee1dec3a888fd11f6240c405878b1fca1ec44ea82f1070220841ac814b028e0d5c6518d5b062a0ad40e8828715e51ec627b8f188ef707dc2f487b10ef53c9e271851687b3010c1ec4edd8c762eb23bdc2f10ed61dec6eb838105ba0ec44198831105e202c4108b0b062a356c76e83590ea21d3c5bb817103de06642be86b112ce266c7934dd7943e293e2b48a348ef715445278dd711fa23ec48188210f163fa43bd49598a8a25627b1c21b18f51dee40582f1143e0e0479c83b11ab60d641ab8edd05a61dea6ebc55105e2) (q (ReplayFast.packedGroup 6 0x29943c5833b0766149607b81b3027105be1808975123e0dfc2928943206a3574493800d001600241ec88df05da2434483801d0e4e239447188ef10422c2c532878b1b160d5c3a78b7706760ecc1d88199056e05bc1428a570f3a1f342b78faca06b0034005800907b21fbe5b488de8a4b25d41bf80670052009c3f78b412112352c48981390a4a3d2a6a5c00d001600241ec88df19c306fc5c6cb8f07651fbe3f78b418d7e1d723f7c92b00ce00a401380091c421fbc84589128d971b3436580908fdf0034005800907b2237c176810119c10f661ec876b07b21fbc5a0891b0602247c8439091124e003400580090e6e1ce45c68aa30c8218d429e8923116e24cc46a903511ad0f665a0891b0fde25d41808d4b1286003400580090036421c848892705da241c00e83d9122e42e431e86490ca6235449989230b761aa41f284d50e9e334447e86811142326c41f85e71b66305e78288098faa07fa1eccb4112361fbc4ba83011a96250c48f837f210e4244493851105da243448382dd076224bc4198831105e24dc40b885710422c2c19d83590e9e2ddc6f7901901ee02b474087ab158e213c49184d507b11fbe5a0891b210e4244493871d001a002c0048347068a235c45b8c170a721ccc49187ef12660f94404801b1e170b7426a90091e4a338e56f88369013421c60b853912464244493871d0e661fbc49983e5001a002c0048b4112360d1445b834711ae010c3988301123e01a40358ce3126e202426d8f0b0816112c4298b0b211e1c4431182bd05cd423e35386c50e9e250a785c71d0c42189c3648238982f2d0448d8301123e00340058009068a22dc1a388d7210e42444938c170e5e3c2c49d8b8d0c8218d4491893311aa40d602183e519c716ec1128c7b102a20645cb8b5b183222bc2f1824f089e184433e82d10992338a785c00d0012002c5a0891b068e235c8439091124e06fc60b872f068a22dc16e8f0b076e24dc4198ae30c76215c499892309aa0f947924f0b9682246c006800b00120d1445b82dd182e1cbc1a388d7210e0bb4112833910322d6c457824f0086236c32389330b762edc30889430d4e423c3ae4c17a10e4244493871d0fde24cc39a8b41123600340058009068a22dc1a388d70ed6003400580090036305c16e89232012135402183e510663be642b844e9683421c77c876b1682244c29e8f4b0e5e305c78589229e97019c0148027028604fc08681c09e17421c84889270012002c0068ef90ed6006c26a84431682244c29e876512861444176871d121a241c3f7873b12660d2445b81fb05ba3c2c06580d31e960c4c1c59035113a229c5cb8a650f16232419d83b70dde064c3578e80a06b07ec4868907003a3c248598abe9f9316f42df87709e970bb47e44f0b83f60bb478590c696833be48439091124e1c745a08f4b0a721cb449187ef07ca24ca7a5c0090016003477c876b1e96236c60b90872122249c06880090016003477c876b00360bb432386530c7624cc45b88d503f60b7418b880d16b642da7a5cb41001a421c84889270e3a01ac01583e51e952d06006908721221c74035802b1e960bb48439091124e0024005800d1df21dac068903512462d04398872d217222dc7b6c1fb1eda0c5a85cc069004e00ac134826d057a0ba25a0d0872122249c004800b001a3be406881bf0ed6006c1769035124613542b885730eca250c4868907003a2d0445290b903ea07f43cd8f050a022c747974b419726225408f8b410b6d40d6006800b001214e460b86470ca618ec49988b711aa07ec81a4ef9a10e3be439a800d0012002c29e88d72122249c17690c98e8a0dfc7a050c792460bb4861c1fb21713be6006908721221c74035802b1df23d2a85cc3e5157e0c5c38a8b1e9df3421c848892705da3be449d8dbf1c170dfc7054ef9a172248c8439091124e0f94004800b001a3be431e88d50b7642fc46b80d12186431673985e2a1870bb4453881121832dd418a50bf8a7a42f61a487389df342e449190872122249c004800b001a0bb445b81fb05ba42f44538b971022232477c8312a17b0f947398f1aa1730024005800d05da191c329863b0c9a24cc45b88d5003607ec85c88a7197619f43a1837f062620341128b5b21770b7412550b98fe60b7485bc225049542d638a8500a16716f42df8a6ca163344462a4dbf8c8236fc49950af8b7610544208867185131ce27180d118e63202856c1fb05ba417682e8833076142ae2c687509e973d2c49950a9828604fc0cf81c0a14f1a243394c17805a009c035846f182e11ca7a5c5d91e963c02852c6cf0ebd428e36b80909b7f003400580090c6a193c32688d5116e36fc49150a187ce0f7c536509585ba22da843d095128624ac006800b0012428484388d8a143357449384e30b060bb467c891300ce00a4013800d001600241a3875111fa2df479d80f70272427484fc569112d421e84a89431256357449384e30b060bb467c891300ce00a4013800d001600242b48897213a427c09c813b0e621d043a2867d06fe421a84fce21022e06942b0509d838206748448560a1371b4471d5099897a159284ac7650e8a0dfc3a0867d1256357449384e300ce003400580092132352c180836111b21d847109089210e235c0808c81212a2202843c2ed0e3a00a4013800d0016002409d81390e66) (ReplayFast.packedGroup 6 0x237c1868119069e0bbc013802b037e1c9c47188ed11de29945c9878b06720edc10d82d104c622dc123812501a21ada5d4c5811f251f16004800d001643e44748ba90a72248c848892701a206fc1778f4106fe1d14006800b00121dac3968731003642e445b82dd0f8a0edc5c9883697530024006800b21f223a4848892705de43247a0838d07161d944a1876b003606fc84580f701fa2434483800d0016007400485691e22225c296852b098215dc2cd8091055a393452b85b717522b82864c009001a002c87c88e92122249c17790c8a1170024006800b21f223a4848908b124d43ee3b28744a1f30034005800921ea1ada87bc6650e8143d6080908b837e0bbc068811f21161efa7b6c0d11ed943ce11284151bbd43c611c862aa1df0cec0cd8750a1db03f419d47b187c61ec2641c72719061472875c687005a00ac322860490571dfc4154acf921a241c00e872711ca238c4108b0b14ca2ed46f7874f16ee2b3a874c5bb1919243e48f82f70b06243a873c93315c624da872c81d0679438e3148936a1c32fa446a50df820e146a86ec5310a6610ea86cc5c11531435e41d88e2a1970034005800909ca138c86e4b5f96be1c920bbc3b702ee0ec2705c2d71be21bba1ecc17f063b05e41d9416fa1ae0bb4006800b0012432c4718a65067603dc19c831d02de006c483801d07b2135446d86fb1c161dec08380fd11d2244c849c53b0a55382e006800b0012432c477878b037a0ecc1c2838d21251bee10d8069004e00ac1568221045a0ba448b89370c7e099a1ecc00d0016002486588ef0f1623ac688816f00360f643788fdb07610f660338009001a002c86c8897213a0f6486588ed112a3574493890d003a435c78887bb11c62994176833904360cec07b8a7f0df605bc00d89070052009c01582d11baa0b7448b826721be16dc0dc81bf14ae244c084813b0a22382c28b8547083a18fc49b50df801a002c00483d911be432c6ae8927121a007486b8f1105da238c532833b11de1e2c0b7801b120e066c2d88a57076612c41bf8c4720cd435e006800b0012432c477878b02de006c16d90df076140d60fa8f6e863b0c744a1857720690c7686b867d063a1d026a5c36705010c763a3837f001a002c004871d00ce00a4013806b0eae422433a867306ce12f4243830b0b3e166418e81171a9604e448950d7801a002c00490d70ae61ada86bc00d001600240b7801b219623ac68888ef0f16435c16d86f121be16d41dc50df801a002c00483830716424a86bc00d0016002486c8d5d112e249c2cc90d709c624aa86ec8e90b32225a86dc2d71be21baa86cc00d001600242b486b6a1af0034005800907b2237c86588e314fe15dc0b7801b121a241c00e859f0b3a1664048892b055a146c28b81071c9a419c2578a571aba3c44493502d8b2240b2847c6db01211bee006800b0012423c08280f911d2244c37d90d391c2434629b8d788df7423c07c8913014e03dc37d800d0016002486588e5173a0bb40338029004e15a444b874506fe0c5484e891b063a04e237dc00d0016002484780f91226041447480a7016203dc38e802d00561bec865894311ca2c742808569112e1664295853b12460f947df8932a11f0bb461e90caa117299419d4d7d8f3a066c52b46fb8e9605bc1ec876c82df0034005800907b2237c17680670052009c39388e511c62c745328d5d124e422c499833b01ee423c0b78d7d09d2041405380f911d2140448983e50ad2236c44b853b213a04ea0b7c16f0012002c00683d911be1c9c4718a6505da0ce410d871d004e00ac10e822b122e24dc31c82670df6188a847d08b12663574493800d001600241ec88df0e4e238c17684e70b7a20ea6becd7d12860024005800d07b2237c39388e314ca2c2c176890d120e00743b98def0e9e2ddc6f88a56a1171c74016802b211542360fe838b0625412e15c829314e938666f8874e9afb1d9c0b74b0f84fa19d235bcd5d11c105be86588e302de2c3c35b89430ebe1d740d7904b0b4202446be8e19063a1d12825cb0f0d6e250c1768a650672086c19d8a7f0eba15dc006800b00121c744868907003a24ac08281071c16145c205862b11aa08b411590789c1700b4014800d00160024271908e8d6f1c74016802b211a05bc006800b0012432c4718a65161623ac60c88e5172e0bb44868907005a00a4705833b067243443a8874f16ee066c6f88a570f0223148478a651be20ce436f800d0016002482586b7116d412e4868907001a002c00e80090c720d0c46a88d704563dbc82550d1961e05bc006800b00120f641a68d5d04c2194431c8927124623541f285bb0bc619f438784c9088e18348684e0b801a00240058b0f0e3a432c4718a6521a6188c46a88ef0f160bb4013802b0672089448b826705a2382c1d850d5837e235a869c2ed18192c3e86586bf12861a9c58750d188162994585800d00160024176833b0eaa03dc2bb85150a6223a2867cf051076177c28046b7844a1ada866c4ff062d3df635e8f7ca1970034005800907b2431e39388de82df00b40148009001a002c0b7908f8a1a2382846c93321171a1c301416f9c1605ba843c1fb18d515be0d781a906f105be0058009001a05bc2b788d892eb422484681c08adf0f6446f82ed205e244c006800b00120f6446f82ed0052009c39388e311de))) (q (q (ReplayFast.packedGroup 6 0x1b2c3ae857709822fa487146cb801a002c00486a70d963c3400d4edb8df61adc48985431af138868478009001a002c372889b0df625d435b89130052009c710813b1db604e2710cc99103a23bc00484fd1c42432c3b04edb8e621d7c76d8760a11f326440d88670012003400586fb12ea13f449586b7122600a40138117027604e42a185450e62249c491875f0ec2138c847857721c1326637d89750d6e244c014802721fe04ec09c87310e8a0024006800b0dca226c37d897500521adc489802721fe04e409d8545069222dc4918543124e1ccc39884fd1256440c177890d120e00b400e802b06fe428c1d083a306760ce40488105044a0884250893714ae1f1c4998f731931428e3af8761098a428c76dc16f035243dc1be497580ce1d944ba46fb8012003400588df0e4e238c53288ef0f161bec567c6b712260bbc0338029004e0cec07b8acf02751bee27e892b001a002c00488df0e4e23b444a88e314fe299435b891305de0c346ae89270df609041a68edb2192088419c50c985de13f4495872711ca2e746f588e314ca440c4868907003a3d6276dc4e30052009c2c08d830a4a3cea6f5c38b1db51bee27e8d5d0a8e249c495800d0016002446f872711c629fc53286e511360bbc48b90c90672086c11686fb126e37ac2bb8d2aa193245c17784fd12560034005800911be1c9c4728b9d1aba249c2a388e314ca440c477878b14fe1b9444d816f00d2009c015833b0672041410d909f219207241158313126e0dfc31f82671bd615dc69588f105d20e841ba4deb8c7e138c28b840b1bd618a41d1908ea193138c39388e314fe2434483801d1eb2160428b90791863105c618822ea13f0e2c189909585160ec26f5c02d004e0034005806b001218fc2368569112e37ac2cf859d211e02447a5c2350c5137ae3b18d2b0db213726dfc38d1bd52b3e0d981c1034224be0ce90888e870e340de8b8c8dcb13f449586b712260bbc4868907001a002c00483810dca23843a185430a82237c4918727171a239447588e311de06f40dc8b9d183229943c58d5b062a31ec19d83b1014e090c6ea80d70f661ee43d38795008a3ea23a1c009001a002c3728d7911c11b96006800b00121adc48984fd0dca4324567893f069222dc186806900ce0d4c1cf838105de1d943a187350cfa36fc00d82dd125e42b48734acf87021adc4898029004e1c9c5c688e30366299487f813a8dcb0c34034806706a60e7c372872722151b96372830d00d2019c1a9839f21f51b961c088e5173a356c27e892b11c6299463d821b22060bbc477878b14fe138c27b890d120e009c006800b003a0024015854707620b441458dd504863d6448b858104ce145c31f841d11a913f635b8913001a002c00490d1124e3d2c29e88df0e4e23bc3c584fd123e0e045678c0f128606cc84a44fd801a002c00486b7122613f486889270dca058484f46e58d6e244c27e90d1124e003400580091e9614f446f872721a60e8c3728942a1a705bc1bb837f0d6e244c27e90d1124e0bbc006800b00123d2c29e88df0e4e23945ce831501960c4c477878b11c629940c78511121a007419d83b102120a2c88750cb801a002c0048765218d42260b7800d001600241d98c0f06fe43f27a5c6b7122613f40868067004e00a409d90890a552b1629b850a89fb1adc489800d0016002427e90d28dcb238c58585111bde1d3c5bb88e314ca0bbc6f888e5173a1adc4868907003a3a0452b80cb1e220e2c18a44fd8dca250c35b891305de2434483800d0016007400484fd0a7a237c39388e311de2c2c532878b1bde1d443a78b770b6237c41d98a5707163c4227ec00900160034372894300ce070435b891305de00a4013813b01ee0cec40a8817103a23f447787510aee431c5cb86b712263d2c177816f001a002c00483490e3e14a445b85b9081621a45f785cf126623540fd84fd15891b9635b89130dca0024006800b05de05bc38f85b9221a14f429b88df124e1c9c86590d6a21b05bc35b891300ce070438f802d0052009c09d850b01ee249c37290cb0b720bbc83a46e580ce0704886837f0dca442e87d893e8dcb0e341c586b71226434449382ef061a00a4013802b0e42442c39382d1075e238c532833b067203dc10d813b027214ec1a686e504cd2a8680280448dcb03dc177872711c629946ea88ed112a23ac457816f121a241c006800b003a002438f85310b72185c205843b11aa1284550860f1eb2006c0cd86e4a2171c8428886b712260bbc186890d0052009c00e872711ca238c4778b1d173a29943c5833b076e03dc0dc813b027214ec1a689230482442c00184e90196140418b857107ca1e7c3ec8200a217243400e910aa21f3c443dd510d80ce070484ac5110d6e244c177890d0052009c006800b003a002484a833b01ee04ec29e853711be249c39388e511de2e743c58313062a0ecc1d8828b014e06e4885cf110f76042284ac00d0016002440b881d106623bc1d890c7001a002c004853d0dfe3d2c00d83492129423e36c908ea2131e2c6075107859a0eb2882c27d07420df2881c2ef020e0cea6c4c38d1b1144062c884110a2d43fe1778cdaa1fb0ddc44d47a9921a241c00e85eb0f52179a87cc5770eb943260148027001204fc0a190b9833e045a845c5bb11a91f1631e873a8d6f003400580090f8a) (ReplayFast.packedGroup 6 0x1a439388ef0f161dd41d882d111ca2e5c35b893b048e086c12488b7048608942f289370b7218dc35e862508ae05be344870c8053033c0348067123605bc014802b0a82330a124c027005619441334193801a002c00480cf11be1c9c477878b0eea0ec44728b970d6e064c12382b10a8e09241f185eb0bc6072412185bb045e0b7c3f188028a8f00340058009019e237c3ba8193048e086c39388ef0f160ec416888e5172e1adc49d802700560a2c16c8abd122e24dc31c8266849300340058009019e237c39388ef0f161dd41d88193048e0ac41d988eb183223945cb86b7121a00740bc879d1002243c16f892704863d5a123c00d0016002406788df0e4e238c5328067123631ec2a34193801a002c00480cf11be1c9c477878b0eea0ecc1d888e314ca23ac60c88e5172e019c4868907003a0a3c0bc84910f3e1e6c3ec8247067e0ce40c9871705f60be43bb83db0bce07fc12482d3089e112c25187a6848f2434248801d001a002c00480cf11be1c9c477878b0eea0ec414783b302f21e7440088eb18321adc158890f05be249c12383e517bd243e0de82b1037205bc014802b00ce246c19886b7019e2434483801d0f361e743d3880105be0904123835121a23ea4495477580ce246c0b780290056420237dc3e5216a2fca35bc00d0016002406788df00ce246c014802700561c9c47188ef14ca1e2c35b837f07620ecc16882dd036606fc48b8913068604e413180f704360cfa372c6e70771033e006800b0012033c00d8067123605bc014802b06620d1c46b8345116e0ccc1bf80690dca23a48488539124e248c0df804309aa0ecc41987c310ae049427f844e8dcb0034005800900ce246c0b7802900560cc41a288b7019e006c16e834711ae0ccc1bf81010dca242419d40cf801a00240058067123605bc014802b06620d1c46b80690e620ccc37d8943072a033c487892a819f019c48d816f005200ac1998009001600341ca891f05ee0cc41a388d7068a22dc1bf8069121a241c8488539124e248c0df80431c2a20cc418882f0f86205c4108b0b0246049463d90ef06b22ddc3a880f9019e08843ba46fb801a002400586fb0dfe23a237dc00d0012002c37d88d500ce246c0b7802900560cc41a288b7044a0d1c46b8101067e205c49746e5801a002400580670dca246a37dc06902de00a4015806712360cc439986c50dfe24ac006800900160d1c46b81010df624be41983330f530dfc70a46fb902e2df461540698012002c0068067123601a4372c2f70a8f151c44d46b780ce246c0b7802900560cca2a3c16f005200ac27ec3950665024646b8101067d01a6033891b02de00a4006800b001200ac0348817103a20cc4778727012101a6006800b001201a44198b85218e01a419c833b01ee019c48d816f00520034005800900560cc41a28347116e235c1128101126e23a45638d791246249c021883310ae1f0c006800b001206fc09284fd0036135427f8f2489fb1dac5d24091927e0cc4199834706fe385446b4069867603dc033891b02de00a4013800d00160024015833306fe0ecc0d9813b21a9019e03380690df6240c3c58ace80d313f4495809100d6250a033c4fd125602444a185830d6e244c177890d120e00a4013801d0a8e1b94393893f0a861514493892309c6019c40a881b102e2e74433883311fa0f6479d91010ae2427c3aa80f7020e1e7409c8a570366302a033c2ef0d6e244c2a3806900ce00a4013833b01ee04e40d981c1033a1bec481878b21111bee27e892b01222ed44a146e580d21adc48982ef00ce00a401388e311de29943c5833b01ee04e40d9892f0381151e27e892b0122250c006800b0012151c5b688de8a8f151c27e892b0122250c2c186b712260bbc016800d0016002401585430a8a0d243998927124622dc27186e506760ce40828225126e1f1c49983e503f61bec353875511fa240c450880b0f160f646f587a88df7173c31146e59036205c43388fd17d2145c3aa893708161a9c314454789fa24ac048894305de098610d833900d7205c70840698d6e244c1778029004e003400580090df6022c0d581a1027201a410d823906720d2440e8dfd11bd01a637d81a10d6e244c0138029035604ec09c808b09fa24ac04889430b060bbc034800d0016002403582e70692098446f85470e4e150447189271616299453f84e30eaa0ce428b86a70c1a102c871406b8df6068435b8913004e00a40d5813b0272063c04684fd125602444a1858305de2434483800d0016007400486e51246151c2a183490e62249c45b806b09c61a9c3aa88fd1016205c5be8deb1b120ce48808571044229d237dc4fd01221adc48980670052009c00481c1022e0eb4883813b0272023c15f82c90dca151c398806b8dca01ac491454789fa151a372c4fd125602444a185830d6e244c177830d004e00340058009005615142a088df069a249c393826709c6238c31f8b0b14ca29fc46a87550672183428b406b89fa1adc489800d00d6110c21c84db0dca245c1a485479aba151a372c091128613f4495830d001a002c0048241069a1ccc314871111aa006c365c4151aa1024627e892b0d6e244c0148027001a002c00486e511361bec4ba8c991032206c68888671db6249c71084e307420e8c0488117027604e42a283490e621ccc49188b70472)) (q (ReplayFast.packedGroup 6 0x6c76d88a715121e2c475872311be194c45b8f1d85ba402276dc5e31e3616ec45b863f11a93a5e004875301121c0426e4e218d1e1d4a493c009007600fc29888e90ea619f444685d9124e13ac44b85610abe125c53081830a1a14242018a9d1ab9249e00485d90ea622344938a610d2a100c2868505001200ec01f85310e42039c2a64d798b1a1d32493c009007e1d4c33e871d007a250c46c89270a0a0f5c39388e5172e178c78d85bb116e235431f8626924f0024446875314c205b44a188d90d2a00ec01f853111d21b7c33e82ed007202240178883105a150439188d709ba239447588e311da2e5c5ce8d1114fe2e4c6ae850d08da030c0c18927122e0c5c2b081fb03fa225c45b857900d218fc28b80fb11aa106c83c87710d5a3c843cd4d5d80121c7401e803f07ae118c2f186272115354600485d90dbe1d4c01e8087007222343a2837f0552250c5308a7911b208646e7818b113635e42868f1d08c6099c45b4cc3864a03b264cc5410275302e0048cc28ea70024605801b0e3a00ec01f87410e8e326444b8d5d0eca23746a88b230a6215f43a988e911fa24042758b7d112a3a5c46d8e210a2d3a5e00488dd010a00ec446853f0a1214140c5832507f201cc0e088d901da0e5c6de81f711353886004871d007a00ec01f8039082a135446a85b70c4e06cc0df872d0e5e050446b4d5d8012021c3a38d4b19321c7404488df1aba143433c8dfd892a121a6a5c29b1a95373e15082e89af314246aeca9b1ab9326600480850e8e32643a08c0b111a35443b288df0e4623945ce8d5d0a1a35e41859077073a12547f94d7980120e5c1b483991fa135761bf82ed01860c9418a88d89aa3002404280890eda16b4661c5351c71302e0048085007600fc04487410e8e31943b5837f11be302c64c85ad1592338446b4c998ac22a94615c18502c9302e46e8d27112d2cce14c8280964700245914a6b85de2cca4a1c94314d6237a5efc5cf159f1b3c3154a6b8e5600244718a6511d634444728b970d1e2304344801b1286237c4468a6102da19f4441882d159e1bac63b8f2105ae0b6c3d18a6b0fb623d419d4acf80122b3c4a188df0d12006c34788c1111a298433e80090e4a23bc3c588ed172623945cb86a7073a00f401f802f110620b46f688d5157a1aac0f683330186039407588d711c206fc61386ad023e03f47ac4acf8012250c46f888d14c21a2400d868f11821a5433e871d159e237439288e316161d3c591c6a70d5225c446a4acf80120c04176871d010a021c044802f110620b41d2872511ca23ac4718b971a22299453f90db06720cec53586a71c7625c43b1848711aa15dc2cc85bb0d56183447485e30a2e0efc6794a6b80121c944758d1102da00ec01c802f105a419c3758c7709aa0b6c45b88db0ef603f408388d711d20d0c072853b027d250e004888d14c20e7487d894292eb0cbc1998345042d250e004803d111a29841ce868900361a5434b868f0cfa021c01c88dd05d2250c4ba832d042e09ac31e865311aa236c35484d519a125d6004839d003600fc01c8089068e0d1446b88b7042e0b7419980eb080e1d1439884dd08d6402446d90b11069250e004888d14c223741ce82ed12860c841a388d70e8a00243988e390a1223a4470858309c633e24a1c00911ba0bb401e868900361a5c04382e9111a29841ce868f118219f401c802f110620b46b889430186039419388d704c606fc45b82dd201220cc41a882f11421f0c40b8d111616047c09290db21da0ce45bb80f914ae09147fa4943801200ec01e88c100723874135872d0c7a194c71c8509027e235446d88e911c2235c27190ae927f164c3aa493b87ce0f7c53549378e8e373c286493395b6106c23c87a4925f16ec491891f125624ba48fcabd11f2247a497cee714ae092c147879c9257088c1e08610924f03fc28d8195023d248e0fc891f83e229b248dc4e30a0207ec48b83df062e0c6c38b82f502fe17943bb82950f3d245e0fa82f3062d244e080811e8a8f03442a3490f8b9e1b4c587454787ca2c8c2a3490d871607f418d4907882a200e27585790a2d20062cd852a8eeb10ec29846b785b207e4125409180860242067c4eb019d151e0fd90c30e2e2afa124c3db0b7a179a123c5791f2d064e16883b0819f163428d4091881e112a034c4eb0af2146a033c4e30a3900b62af802b898a19ca014c6d50b3a1d8a013c1950ea100760e981c90625003615883b0801717247df40098d6e24ec00e8933001243ac48b4009801a0024005802711aa08941234027803a24cc35b893b005a00ac31687c6803b00340058009019e237c35b893b00ce246c013802b0e4e238c4778a650f161dd41d883b305a2064c46d806912560074328824904da086c1a18090803b00340058009019e237c39388ef0f161dd41d983b10a8e0a3c486801d037a00a4248879e805300340058009019e237c39388e5163a238c5328a7f11de1e2c3ba83b30a8e0ec4147819311b62004034892b116e0b4c0148927037a200c27188eb16b6019c483801d0f261edc02380d50a0217841ef824d043a1dda401c4e3121a241c00e8101036a320428e84ad0f4e3a5a034c069001a002c004853b21a92006006800b001201a417d833b01f20414489853b11d1189617d84e910d1151e00680090016064c46d80cf11be) (ReplayFast.packedGroup 6 0x20403f8083134a175c44680e31f621d944d88c89195223f4450880b1936444c5df81fb0816347a895c76b0bd944a62eb888c99bb16ac29548398bda20e43b589a8907317244d085ed107233744c88d3d20bf16e437f86a920bd337603284f70b9240dc4d085ed19ba417e3b289b099bb322466e88af11fe32a281bc3cf080d3376051809d08e611ac30b840b177e2692654cd3f0e993226040807f010615dc2c189990a5214ac2be83d3133a15842eb80bb111920e62e489a109ee17b4032867d0eca1d1c2e785d70baa26c41bf89a5111a101c69f88391a5a2efa41cc40b19ba2664294852d0aee042c4c081bf10721d525e7c1630ac917b62e485ed13621ce439a808100fe020c03289a11f0626a469f87450e820dfc33e85cf0baa32a47d88bcf132a141428490370806030c4538653102232244c24bcf9342020c040807f0e6a1ce47c189a90e8219f42f689b11a7e01942e78ca91f6226942ea85b90146027427b84070dfe2644329846b130a102c65d8bcf177d1bfe26a83e50dd2417c2f145ed8e6a16e403285ed13522e94320864d134a26844c891270a0a26541f287410dfe19f437989990bc61d74271889d0aee29fc5f45127879e100a654c9a50dbe0d144c28ca90cb1448e2e489a08bdb020403f87450e8219843af8c7d0e8a1ce43a087350bda268433e837f010201fc0418fb1215a0bbc4c283490ca626048928f41224544961e78fd0a24714144ca512190d220545434e7d89d639f48555119813e027403f9118a23f102c77f511d8d621d525b3cb0b16cd446e1b58746a23305040a180b5022d445e39188e3161642aa88ac55f1339444e2f38717062d36b61ca8dac9f6b294c7da511184fe19e287fc331065a062c87f510f86020cb4886c391072601ca885c3030b9a0cc419685ff0c02062c24e90ff855201ca87ec781118943de2c1874d0a2e12bc21050eb8dae1d8a874c63d163117a65608a7f0bd1439e1a283470099438e16e872515fe1baa870c15f0ac1435e29a85049de713c477950d585fa21a2869c7450e820e643504d719ae22982868c8a1101641642f350cb8c72432611a8622a18f351c57490c3835a044285ac5b11719009e3a78b77004e0acc52b4025804a008c2f550b18c4a0be43bb50af8bba4162851c74f06721a9c60a5099a132158246bc9810022004c00788d6a1230bbc874508f831603b2845d08106720cec1128101138542264e589ed13de3a144f05081945240444fc473381420274133873304c541de0df872511de1e2c839cc710765418e16d8a749f530f5c28681bf0e4e23b45c98fa895e70ef4579503f87ae13dc7fe83bd0e5623b45c981bf128a242c08f812501f6111424683e9108621243b8879903e2012280ec3d70a1a030c0928ffb088a26427fac67d0dc63b6e3a3837f077134c639588ed172623945ce824108862e444c0853b1a6226625e5c5d9061a028404e80631db63fd44d285bb0e462c1447288eb04362e5c45782670c1e07b410c88f30d4e2af40ef8bca9feb1c944718a650b9e1b3c3118ff384363efe17783389db7102c76d89a50b9e3ca636786209db70274051840b08da0f5c2ec80a100ca16ec39188e511d623bc5cb88af0f16178c2f3867d03da099c660821b1352184435386e314a6101c3a3854106fe30bc4c04009801241ca74bc00920ed3916004903e96ab00245aa4e418012418a5c3c009170d38fe0048f289c7300247224e29801239026cbc0091b2d021e00480869c4300247144d73801238fa042c009010900ee004803a81130024044403d801200f26aec0091c7100fe004803e92e300244b8469d80121a726a8c0091ae51a8600486a0956f002455b4a7d801229f2039c00900e529de0048a7694c300245304a79801229e2698c72711c60bbc271863f134a330e2dd883a9723024c485892781a206fc48681251e221e4402447538c7e26921b4c3d100fe020c38e84350b4e159469d836906e61d143ab867a8e071c745674701801200fc01c888d0ea619f471088c11db6249c381853f11be2e4400d872311ca2e5c6ae850d08da357c38087449723002471088c1007e249c76d87030a7e237c3a9867d0072354439188e5172e3574236849b1d2d1c0e004803d007e1c74493862711aa3b6c71088c111b6330c3a2870311be302c2a1876b0eca23a446b801b11ba105426a81bf0b062efc5c885b68e07002466187450ea638847e8850d007a00fc38e89270c4e2354460867d010e00e439188e5172e2af40f68d3100da03ac46c8cbb116e099c38182e89a6300243a9888d14c1330e00487531c423f44286888d1f7d249e76d8e210ea6249c29f85430e5a3f446618744924f002476d8753111a249c3a28d3108c614347dfc18b14c134c649387451c421d4c33e888d1f7e34c2661c50d0316330a7e8c49d08053efe34f8d5f08061432698c00911b6237c38e803d007e006c32a84d50c561c8c353901d11d5249e00488df1c421d4c33e871d007a00ec01f86fd0e46006c4758d11124e23a456588db0caa1354698862a924f002476d88df1c4223043a986fd0036249c39188ed17261c742888e290eae25c432a854108c6235c28681bf1f53030c4894edb80121d4c4468a6100121d4c282849d1c42100c1eb8509118219f401f803901ce03ac0c588d711b21d1474b84710dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c477878b11d622bc2bb81e50b7216546044c898b92268407a89ad0e4623bc3c588eb115e15dc0f285b918d63224604c613081630242944c898b9216e407a89ad134231ac33e8839132a2c041ef84430e4623bc3c588eb115e079428889450126165430784ad083e213c0ca822d0f5506563a3837f032a0eca2cac2b90b2a065464485891361322633e874706fe31944d4888b8dc60ed22cac4b10a2220e44ca894501261e844458c09191215a42ca4c098cfa1d1c1bf853b1c2a2602499c6811e21066e2e489a101ea26b441c89950e4623ac457857703ca181c2dc808301ee066c295853108160f4c21d845b0c1e184c29d84b1057226044998b0107be3022499c21b107226542e489a1128a028404e8093121607b41338f75130907962e489a101ea26b441c89950b722514049890b1332138c39188e511d6238c5cb8b1d183222bc53f8adb03ca264455f8bf307ca10545f482930a02183c309851d0f6205f415c8d7c83cb020c30389330b9220e40329037014602740f2846a991702ec2b0493387a611020f2c5c9134203d44d689990e4623bc3c588eb115e16e4049890b03ca322c33e874706fe24cc4c483d907620a3c69f8b0109221e7c02f87d911761a0c61a82dd0c2207240ff4d3f9916172433e874706fe268407a89ad107226544cc872311de1e2c1ca898d07620a3c1ec85b911d622bc27188e314fe2b6c53289450126242c1ef8d3f05fe33ca69fc839132a17244d083df07ce19f43a38395131a03d44d689990e46239427185b9128a024c485879f21aa1dda499c67d0e8e0dfc07a89ad126629aa68fc28f076124ce2e489a101ea26b441c89950e46238c53f88eb115e239458e88ed09c616e44a280931216178414981f50a02124406980cb0f3e1e6c3bb885f0ad224ca645c5c9134203d44d68839132a1c8c4728b9d172e16e44a28093010201fc48580830bc62af41f383df0bae175444680a51916347c7d84c8b8b9226842eb85d5111a02940f680f5135a1c8c477878b128a024c4858c8b130a0f644914c8b8142027464582629a3f24ec27f817f18fd322e41c80f50686152a0f2c6070102079411f4c358cfa1b8c3a3837f076120e607a89ad0b9226842dc808100fe020c61a83d7079e20e428480c30bae22340718fb10e4a23945cb8b9d0bc619f43a3837f18fd20e607a89ad00ca172461a91270a66266423183d7134216e405180a1010201fc041872311ca238c5cb8b0b0bc619f464589b10b5a160c65491171352267441c870c991717244d080f5135a173c4d28c3507ae16e439188e5172e178c33e874706fe179c0f688ef0f1623ac4578065224e15044c084630142027466089a9037e3fd41dc861105ba086c5ff4c358146027404185cf0baa347c61a846d1ff6110261acc8b0a1a14142eb85d5111a03744c080f5135a020c39188ed112a02d44c8854d186a15dc7238cc118d226a268fc07f0102020c645899d0a1a14142eb85d5111a03744c080f5135a1c8c4718a7f016a347c61a8ce51331347e64585c90b9e03d403f80831c8e169c6608ffb0ca9322e28685d70baa223406e898101ea26b439188ef0f1602dc2b286670f521d1a63cc16306f5317e29d810b0ee930d62ea85cf21b9307e4a2809312161e7c3cd87770fea0bcc13981d697af08fc13148638aee2da2379c7231359198643184d681eb03d489145ed8aee15e488a416f94fe200a07ac0f5135205bc2f6872d0146028463c80f5135205bc2f6872d0de61d020b7c0f51352028c050816f01ea26a405180a10cc21dac38948398cda157a07ac0f51312020403f8bd70e821d143308395107226c41d2875e907303d44c48bd70e8219f441c89990b9e2694050809d1a7e1d3c47e88ff193634445df8bb718ee105410d89851322194c1a2826a97af20e44cc85cf134a17642f680a3013a01943968765136234fc2c18ca911fa2df464d8bbf18a2102c4c8853f206e11b241ccd3d0bda14e44c884d50a6a265429e89810b7220e444e88a51616225460f905f0dfe1a9c35489b10eba06fc5eb4c1f8cfa1d043b289b11a7e1d3a41cc5ed186a03d44c4871d0b72028404e85e30bce19f40f687410e621cb43b2833104da26c406189851a7e1d3c6a18c5e81eb17642f685b901420274031830d01ea173c2eb8839043230d42f185e70cfa07ec4c287410e621cb413648399332269407a85d51072264420a8c1f0e821d944d88d3f115a2efa60fc9a50bae018c18685d9043217b4040867d1976307c4c24839934a17642f6853f1916194c39689851ce632ea07ac5d90bda2514049890b00ca22944538b25102203d441c89951a3e264429c85451332260427180d10ae614042e785d70baa223464580a50e5a24ec3a2912b86fe0c6a68fc0650bda176407a8839132a229456f83e51a3e260429e899909aa111c20a8d3c9a3f01942f685d901ea20e44ca83e5114a2b7c18684d51e4a26142e785d90bda020403185d70432307e11f8732907314fc893850c81eb229456f8b25113a2b0418685d90bda16e403180610b9e175c4d282191072264407a85350a8626644c0841509aa184c226821b00861ccc4c240f580c20c3441c89910186265407a83e50a7a307c28048398a8a14fc07a45ed8b9e019441c89950a0a0f3c2e48403134244ac4d4850901860f5c2f680a3013a) (q (ReplayFast.packedGroup 6 0x86c133826b03da0d24655898097cf09044a28093121639cc4d6872511ca238c47688ef172e2c2c53288950f162b847a681bf17ce0ecc1db828d05ae1e9c3d58a570faa1f8c3a786a90dc623d419d833901f208bc7b981c918d53d364d6872511c62c2c4758c191ed226543a7898115c209044a280930d622ed44cc853721ba26446f7875109aa1e9c2bb878f0a5201147a64f69935a3da45b689989ed31c944718b0b048214447b489910e9e437607a86a70d52269431f8bac97cf16240dc8be69ed31c944718b0b15c223ac60c88e5172e13541f2844f088e01143c7879110963da458984229ed3024c48585bd04922fcc1498f109ce71b7c3a585d901ea028404f809d0102018c04190dd132a3da47398981069214f40a18f7516322dec31e8991134a1b7435485bb0dfe19f433a874706560e547a182629ce73da42ec90dd132a2514049808100fe242c04181bf1ce615dc2c385890afa267488c883307660edc14682d71eb1446608c807f10ae446426a83e5088e102c2988c8b0221446640587c3048226445c886530a722c644c44e73837e0904049890b0ea223f448089031142205c44a878b0ae616dc1d983b709a6133414686e71ce61e7c87687d911e9445e4408b7d0f16224447e8be69ed3176486e89951332160c27191171ed22602708cb7d1c21445e2ec90dd132a2664271824102320d2488c854513220f948919116a2533c443c851238b0603d45858a7f0eaa2fa428b86a7134a102c31e8620a22f13542c189450126223c463882f10a60f642db8571089e111c0dc804508221e3c73987a70d621bba86ed0dd132213546698999222e26042a183492231445e2c19115837e2d9466fc88f0b6d334e050809d0102018c03290d70a6a35b42018019079614b46698cdf0e7608645ebc63d17ad437607a80a3013a020403f8061010614fc5bd86531f6211c439d82ef08160d244c090dd133235b407680b90e3d43762c18a871922392a86ac0c3062a03a44c450638572295a82fc6dd0ce93dd604f809d00c2050c0a080b501e53366271809f013a0d1c66c81409ce72514049890b1c8f0b5c8314ddf94b6184a6bec67d0ce5350e34389a09967028c05086c51965325e07a80650d4e325c33a8485128e3c02013c0270765164e07f85930a352dfe2588b7e9a7f1ad43a74bfd80862ff25f5c3d717d534ee07a85610e3e0c0469d4d3d817e34ec654c3071119129625284b10dd1317e242855e97330a0433d491f8092049241ccc7d21491b9607a808100fe020c31e87330c4231f410d840b1bbe3ec212cc62b0c42096432f459581a226020f2c395188d03d607a8d3c832b0f9458040f581ea26b40ca872311da23bc44a878b173226c448f867d0e8e31941bf89a903ca2604194c1bf0dc907961948839132a2e644d885d70baa22340f28607010201fc041859518bd1b9637285b6923f17244d080f5135a20e44ca83290e4623bc3c588ed172623945cb81e50b722514049890b0bc62fcc55e83e707be264429d85d70baa260444680a50ae606fc48f8c2709fe1e7c092879300912e662e489a101ea26b441c899506521c8c4718b0b032a32a4477878b11da2e4c4728b9703ca16e44a28093121615cc5cc89910a7626040df85711a7e178c55e83df09fe309c09285d70baa1e7c4468793014a247c0244d3f81ea26b419481e51072265439188e31616065465485731732264429d8981037e23bc3c58c898cfa41ca5ccc5c9134203d44d68839132a1c8c4728b970b72024c4858abf17e615c41498e9a865307942e489a101ea26b43038839132a16e4040807f01061c8c47288e3172e29941948991095a2fcc296867d01ee1d1c5cc8c231f61318e63289b097330e5462c898c8b2b15a42cc899c87a740bc0688b98865303d44d688390b921c8c477878b11ca2e7458e859503ca019481b80a3013a11ac29383d30e8e0ca43d4898086530dfc41c89950b9226844a2809f013a024c040807f00c2242c04181410276030c63183291f6203cc2b98315014a1c6449d850087a716e42e489a101ea26b441c89950e4623ac4578065206e028c04e846b0816184c307859503ca149c1e9847311ca2e745cb8607128a027c049808100fe242c041867d0bc62af41ef81c91912260409d85d7111a1a2405280db0cae1dc47d882410faa07f449d88f51b11322622185d70b92268407a89ad1072265439188e5172e19f455e81c90b72178c1ef82b911da2e4c30389450126242c4468689014a26a432b87730d5609043c88a57009203f40db81228b2b0794295859503ca14a41e9852b021644a22cac59500fe04422cac839132a020403f8083017615840cdc569133906562bb81e50c0e020c0ca84ad033614a2256c3d30875066e0f28607107203d4041854f0bae175462f888c832b066c2e489a101ea26b441c89950e46238c53288e5172e16e464485950bc60f7c0ca81c9039a0cf20cac8eb115e110c25684b111de1e2c2bb81e50a2216e44a28093010201fc48580830bae175444680a50ee61ddc426841f0c260ae43d5857f032a2674604c6670abd12b60f285110b722514485860f0c2212b420f81c9109a1dcc2eb85d5014a22322cacc8901ea26b441c89950e4623bc3c588eb115e16e44a28093121619f414985950c1e18442568195045a3d622cac0f5135a) (ReplayFast.packedGroup 6 0xa2c12181ff08d61f542a5884b0a22107a2f6c99501ea020403f80830bda2624715871f18760c0471d848503351b9607a808100c61d1c33a83951c560a022f6c9950c36269439188e5173a2c742dd89450126242c06889170bda26445f983e50cfe1a0462145ed8c36269439188e5173a26542f688ed1726110c3728cbb17211b9622189950c361c8c4768b9311ca2e7439085d90dbe03d4051809d0cfa19cc581846d0cae09045c845ed932a186c4d2872311c629fc47588af151e26c42dd80f5010201fc04180650816184c30782b90d5617b44148443084e1b947d881b70cfa19d489f8672836f186c4d2872301a223b45c989450126242c65d8abd03fa3c447ac8791036e247a414c9a50b7603d404189911ce635f45f945ed9332138c2f646e581ea109c69745ed8816020403f80831332110428b83d10bd9186e08c86e5132220a460f898920f626b4889863f0e4a238c53f861b159e10bc45e89990e3204048a048bda0f626b437289910e4a238c53288bd085e30944cc4acf81ea18ac0408351047200540f181d91aa1186e30d8619159d444e83d88290dca264454789b1023217643679138a0f72a3c4d886cf10521b944c888bd0c7603d43108995195e2664271810120f6450260fc829132a1b944c888bd151e26c407a86cf183e26b4657863b13321884271810105de0cf46489140983f2a3c4d886cf1052265406886e5132222f408c85d90e4244e431f8637130a26a40fd872511ca23ac4778b97173a2d6c7849113063632ac12583df051a1c5c17882f505aa15cc60f513981ea028c04e80650c422eb4214854b080e11ca659c2ef067920a641489ad0dca264445e8a8105da44e459b833c90531b944c88a8f136218ec29f87118eca1cd2372c829135a22f438889a91966261431e8a8f136203d43b287450e6a1cdc36790a50eba188c31085770a46094c37289989967010c16e824f16b620d48044829837e1cac477878b19121c444d484d5037e1cac47688950b6e23bc3c588e314ca23ac68888bd128a024c37884a505ae0b6c1d9817f18f60cfc7df838f01fa20a2388ca8f13621d9c54789b1196626b436280f50146028404087110c72261489d862b0472078c540513b8816010c45e872911d6238c4768b5b183229fc5c9824d089a07ec8a18989133210d461d8a8099671da465948bda276264410d80f5227a18ac311840b117a18e431a8985135a087411080430e5223ac4768c191726113422584cb07b63bac8a2c9450126242c07e80f914b1450e0808e4b0b66048a45ed13b043603d454789b1227a18ac0418065117a19f4339867507a210e489fc4870b323a9c2b050fd8b7e07242f24cc9928a024c69648bd951e44ec4c889a909aa332444888cb227e26b410d80f5227a18ac205872511d6306483382b91066111c1f188bc9a5b43f435d48bd8de2181c049890b037e0b6c2db84a50d7622f469683b2a27f26a466488cb227644f489f8a8f136219f461b513f843603d4311863d130a3ac44c84cc9a276264426a821b01ea44f4315840b0c46215c5c2844d0e4a010c66489aca27b2a3c36789b0959f03d45478acf136144ee07a8a8f1362086c89f913b103a23bc392913ca27f2a3c4d880f50436040489f513b951e26c407a821b06761c6489d89ad0e4a238c53f8acf2283102c217851d133144fe4cc842f159d44ee07a8a8f227626c289ec9ad227718ec3678622a27303dc0808ae9133144de2b9879aa26b13343579066a2672394898c5bb172e178a897c2ef150d257600b895ca25b005c0765123993a1d5288fc0f50e3d3e4e02181bf05ba13542db889111262f1c42b8d1104a23c942f08c549ed30a3c14a83b89e270a3416f4d8f89963c4a69ec5871f2534b60bf879c99b31e440234cd38b76184265ac1d9042d2a3e5478985196a33a44d28cd919a533b6340879a99d316ec1128d2d0c21336667489a9196a2a3c4c282dd19b220d44178d1116161bbc3aa84d50b062644657899899b32a3c4c282dd196a0ec41bf87470cfa3da2414c82914ad32d669e88fd170a1c944d68cd9196a269266cc6a913521dac6764cb5951e261469e88fd170a1c944d689030f1623fc6888b7d11421a9c4a28093121632d44d482dd0d5e1ac461a900902ee0edc1d88d5318aa26040dc84d30b661dec4c887a705220e2c65785451086363c4c48cd9133134f6040807f01ea020c5a1899d0ea215dc2af8561090a34f438f51198d121d1a86ec5b5076d3da67068c769e9b08946c64be781ea34ba547c0a301422f9c4d48a8f0d4e3d344d6864f0ed61c427a6cbe713522a3c353872711c62c2c03f808101062d0c4ce80f50d1219cc33a84851d4e2d242b04ea780fe0184753801504fe0592753c08100c622340b182809ce70f4421d4a8f951e334e58889ac951f2a3c3a74aa38ed63e0a547cbe71352193c050809d010223f440b8b7d1d4e2a3c4c4834504da09ac102823f154626647a68cd313292a3e40b880b014202741778fbf1ce63da410d89951332099c5478d6c9d4f205c327808100fe020c2bb85830afa26644ce8d3b1f620bbc739833b1d4e26527b4c0a1013a0bbc7df8a87043626041a4826a9e9b33344c08dcb9b962a1a669cb7d0c9e138c88f85169547193c2ec8caf19a6265473989890ed62a8a739c8171016028404e82ef1f7e))) (q (q (ReplayFast.packedGroup 6 0x16ec4d286cf0e060f4471d4753836e260412286f3068e0c1404f809d00fe04e40a1853d022d1bce1228a8f13621d943a2837f0e8219f4041808100fe3ec417685d900c601841cf830706c2086405089851aca42944d240a1848a06dc4c080a1013a02041a48bd704d90da60ed8216848b2a3c4d88245135a1c8c477878b0ece26a41b4898505ba0ec41bf83b711d634443a3867d0b6a354a1b4c9ad06d21c8c4718a6511ca2e5c3a9898d0de6086c19c8fbf05da1d644c481ed072a0cb2379c753131a0da44d6872311ca2e5c050809d04c607b437987598e2e0bbc2f281e513111bce04e80a106d2098c0f6826b0ea626344d6872311c629944728b9d163a2e5c0db8981013e0cec07b813901860c5c4c4839501d21bca3a9c9ad06d21c8c4718a6511ca2e7458e8b97036e2604050809f013a0bdc19c833b043603dc1358263027207b40618c07131203a419586f38e8e265433e86fb157a1d4c4c84369935a2a3c4d882450e4623bc3c588e314ca23945ce8767135206dc4c080a1013e0274040807f01060da44c682f706720cec10d80f7105626141a18fb1180e0e0460781ed03ea0c5400681bd04ce030c053813b0fbe1d6437989908fbf091454789b10ece06dc4c085d9132a035c2a087b30caa1f7c303822e905723bc3c588eb1a222514049890b1d7e0b74110837f07060e1461087471c9a35521b4c353135a2a3c4d882450e4623bc3c588eb16b634443b389a9036e26044a2809306d226241a18395130a1d1c16e867d0de21bac62a84a709a630844158cc90f4e08943c78047049d20ae54789b1048a1d9c4d482dd11de1e2c4758b5b0126242c11083b102ee1adc27fc82b071d0da61b4899509fe0bbc4d6872311ca2e744718a65163a06dc4c0809f013a20e406188bd99b604ea414c4190c1d1bce4758c1911ca2c745cb8245151e26c43b389a9036e024c48583e509aa113c3799007008913fe1778a8f136209144d6872311ca2e746c4830d069a09044758c19163a238c3b389a9036e024c485883909fe19fc340879d0f2201143ac8c5b13211d6654789b1135a34c45e54369951e26c4122830d069a090417789ad0e46238c53288eb183234444728b9d0ece26a40db8981128a024c1b4837f14d6435428485370a8226644c8910309aa382c3ac85e1088e113c2088d9500890da654789b1048a0bbc4d6872311c629944758d1111ca2e5c3b389a90e8e19f486d87591fe60da23acc8e314ca23ac60c8d1111ca2e5c54789b1048a1d9c4d481b7130214dc2a081351332264488184d50dd214341eb85e31b1e16ec6644369848a2a3c4d881b7130203d41b487590a0a142438f80dd060e0db438083cd0cf50da63a38a8f136219f407a85050a120f5c2f185bb134a1b3c540862b1c820da43b147a981d214323a4c27f0ce91cce0748332848b26b439989910106020403f87a91f6206dc4c082ef0e4a23945ce8829048a26542eec5410a110916041808100fe3ec412289a90e4a23945ce82ef128a024c4858d89117a1d241bf8a6b062a07f40fa84ff0cfe17743cd8f0510d122f6177872511ca2e746c48b1d11c619f441c84ff972e032c4a28093121615c427f85eb0bc607f40fa85bd14d920e66c489450126242c48b890d062e15c4867879a9053020c040807f1f62030c86047a9848a26a43a2837f072a1ea44c281b713020d0c4c680a1013a1c944718a6510520cac7b182629053027c0db898106863de46e247a98e4623bc3c58ebe8e6726b412289a909aa1d0433e8733130a37946a94733935a1d141bf87410cfa06dc4c0808100fe020c39989950f523ec439288e5172e2e7441489a50b76178c1eb82ef21aa1432414ca8f13621d140318061214a0e7c1b08a808f531ccc4ca8a8f13621d0433e81b71302027c04e834301d2050c09c853701ee266462481ed0e4631ac47187150b7629fc28d89a50d9e43e2399ca9d048a26a454789b10e8219f439989890e8a020403f8bf30b7620e44d2473387ca135439288e511d62e5c58e8c19089e1bce1f281b7128a242c5f98f1b0df616fc2de861b808a032c6ec41b78c3606dc453878b0f521d1230dc1b7151223ac54789b10eca1bca2f6c41d20d906de0db89a9048b2a3c66089b0836f2a3c4d881b7135a1d943a082450cfa186c4d285bb0232020403f80831f6232ec55e85e3130a07b42f685d901420274030806504ce1ccc329899107ca2654284895d01d917b630d80f5010208fc235c1e30e3d09160df8a8f13621d943a0874506fe19f4040807f072a263463e82f70ebe0ecc3538833106a205c6888a8718ee1ba44cc898509aa0d146d88990836f186c4d2872311de1e2c4768b9311d622bc2dd81b7037e09143078c890c3626942dd8abd08d6178a122c1b70c36269439188ef0f1623b45c988eb115e1c842ec86df0b76028404e81bf1fea2af42f181ed07ae11ac309821b0a1a14147d480c31332049429982450caa2ffa235c1bf207e40744cc41b7810201fc04189950bda1a9c2358fb1036e19f441441b78c36269439188eb115e334c68885bb17e61ba437584cd056206da414c72311ca2e7458e8c7101a20f4c2f0831a88d717b4353830d08d619f483b446b8c36269439188eb115e16ec307840b19a6265468887210232028c04e8abd17e6178c37486eb21fa26441eb83df099a) (ReplayFast.packedGroup 6 0x1844c880a1134203d403186470c96190c31889ad130a26a44d282dd0e4a23ac5ad8989044a092c0f6860307ae0ff4231809280cb085430140638106020403f80651f6202844d080f505de02744d6872711ca2e742fb8b2d0106020403f80651f6202844d081ed0bf6018a049c083010201fc0328fb1135a265439388e5130a0d340498f750b29027605089a101ea02740f68b2c813b02844d08083010201fc0328fb100c22644572899505de03d4051809d013e20cc2b4899d117a260406881bf1956303c407898d1726047c08089990a721c7c2398309060e0fc444648bd813e23f405089a11a0a26a4030899115ca01942a28f75069226144a289a5195e2b8c4cc87651362160c3aa8989192d027e041808100fe01947d880a1134201844c88ae5132a0bbc04f809d1016205c18b8cab018626042a288bc928b02844d08d0513520b74041808100fe01947d882ef044a092c3f4890b94ca0ce245fcb9d1ab50c9e1fe850c81272e7458e8083010201fc0328fb1128a024c48585010e3215c42b98e6d062d07be0df81011742047a032c1ef0142268407a8327014226840308065132107be0f789ad0142268403089910c96190c3958985135223bc3c589890e8e0dfc75f41ef81422684030899103de26645e58949117d2f2e4cc8347117f260405089a100c22644572899509c6020403f8d05135222fc4d887650e8a0dfc63e87610aee21da45fc101037e160c88b8f7083df02844d080611322191c051809d0a7211cc032c3f117cd01860308bcb18c602844d080611a0a26b45e581ef01ea020403f80830e46238c58587510e9e15dc2be86a7133a157c2b083cd1d4e19d2031cc710625018605089a103de01941fb88bf131203d403180610e8e1d043b68bff0c5e17fc38f8d2f03ba0e7c184888c97ff26a445f89b1134a1aa4041844303de2f6c05089a1131201943a0876d0e8e0fdc26a83d7183e266429a8bff1ad9307e2c18415088e17a44294bff81ea018c030852d0e3e34bc05a8ca9073d2f26183871e917f262445f8c37135922fe05089a103de01941fb88bf01ea018c030871f1a5e2f24183839e80cb262445f81ef088603d40408065080200641e686791a961c7a5e4c1ef0142268407a83f70e3e22340528989179226944d48083088607bc5ed84d507ae03d44a28093010201fc031890b00ca0bb461d8309017a3ec44c682810e4619e433a88eb11c623bc24386a71a2230644578a650f162bf470584471b663ce483c8998979307bc07a808100c61b3c529867517922a025ebc1b918592f260f3888d06120a02596c9890bfd20e6062831683df07bc2fbc0a1134203d4193c9890bf907be05089a101ea07bc4cc8327135a1904324862f135226144d28415165a2624301820d179217dc28b84e3132a20e428645f781422684040806310fa29fc4578bd70bed2f26040807f010615dc2bc8d3b13392cb619389ad0142268407a8b2d014226843248c93223d17de20a84d510a6113446380f50cea1a9c7de86ee864f07bc4cc80a113420c9c3198bc90bee2ffc5b689b097ff02844d080f50102018c3678675128e076c5ebcd1905012f2605089a101ea2cb2193c0a1134203d41938b2d8c0626260508f1e864f0c9c05089a10e42110c32e821103da020c040807f1f6229ac1bf88bf81423c5c4d0432783de26644d284150142268407a86df0c8a2f2c4c28b6d0c0607b43958225128a242c47588e316b622bc5328a7f0c26185438a87170b862dfc1e086b9210a22fa18fce110a3d07be0f789a90142268432089ad0c5a2694322898517922624596822501ea0c7c07b872911c62994598833c863f02844d080f51796180c04f809d0e3e0c9c18f8138965b02844d080f51796180c0f689ad1302010c5964bc983de2f225e5c0a11a852f2605089a1135219044d6862d134a1ca44718a650c8a2614372c2251f7d07be05089a101ea018c26a86e5135a1924317898503de20cc4658bc905ba354c377867d0d4e29f430181db0ce92f264d2898521ae265426a8bc913022514049890b05ba06fc6a986ef18423da435586ad1eb12f2605089a101ea027c04e83470a7a050c6a9867d0c0620e6193871e83df1b944d680a11342192431790d703de326c40b8bc710de435c4ca80a1134219244c288391302010c64348398142268432489850c5e2694112809f013a0d1c29e81430282030c07b833d0e2e1c643098501088a321a0f7c817134a2614221809f013a020403f806101063ec4177822503de0cf44c080f70a7a04ec079852d002e10ea372cc1b0dca19f405089a101ea1d1c30181ed06fe03d4040807f01061c7c19188388dcb232c26a86e90142268435380f500c6018434786751e2e1b941cf8b9186ce1c7a59ac649123d2b3e2c38bc8951f0d0c198495d9ada02d455d491f8a8624361a4873a90e30c2438f483994d63ec2415c1e304711f7e23582388eb3076411c475384362cd2381c0c31726049216ad0e5116507be11282ef09aa010c5e3881710ae093c126833d1e4a113416a81ef077a104c8a246f39aa6091646981b78f160eda050d11f0de61d4c1928c470de62a3c4d88245036e2604050876516e10286379830301021d4c19380a10472030c0db8981048a33344ca8c3b06022a3c4d8853d0a8a26644c884e307ca14044388a890bc6)) (q (ReplayFast.packedGroup 6 0xe928d3c9d913fe3fa44f651a5827e05040c380f2a3473a544f851a193fe27b47f289c2a33f28044f78e951389467650f84e31455466e4fc84e313ed466623184530a51465e1a2832c92170bbc48551958b06289a8c9c5831451464652585831455463e5218415142108f611e81eaa31b17345e4416782ce46228c5c58314594626047808d0759461e3b6874082cf167400a909902b6059c2af51858ba61c7a8c1c2ef1671460640a88e50e46271c8978a2ca2ff0e640394b2396461aa42e788d4a2fb0c047e2517b94b60ce28bcc07308fa35ca657ce73195d45de16483aca2eb069405d8116a2e71054271844715be2102454c8a919a53dfe0088f7e89fb0c0427e5171a21a0cca387c50d01863e9214bc70f0e120aec14b864505cd45be0b08560a2db0bfc41d516b8e3e0c0c182803ea2d31c7419851678b8e18843158633047145960878530a2c7173c3678baca2c3171c31982071569457e16e915697d7344460c86e917d6111a8aec1bd037e2a828adc7910089456629b8bf6a2af379462a4e9f8b8e18cc3114147828e3a7a88fc42f223d4556581846ca2a7351c57485a30b422ffa45dc7670d3d1a1602f88bb0d094546073873f031932a62998ca8a29f004c2189110a29b3a544e1514b886a00fa8a4c8950b6d451e21a862a9eff003c00988dc85b3407416c8250837706ec7bf5145818e248a8a1c6d30da22ffa8a0c7d90f3d44fe2428d7ca27b10d421b800f007d44ee009800f002223a289ccf430102185c2984b8f971e3c72892c26b04d20a7c17451238ba6174401d511f8c7e18a288bc6d90db62ffa889c05102814446727853085c71b0c171870ca21f078c0ee8266a21b0c1418188dca21704045d050ff89c632320f4c6770ce607a414043e189160f82641c4e31905059e046848302cd43e66b690d70316127403950e78ac2157c0ad847d00e5439640b883f0b8233ca86ac3b117460c4a6fac3971be9434e29f864d1aad433e610877aa197081c300469f8e8a1d0434f8e969d6b188c75a8626a18309ec00850b18c7e10e2851ca9b180d425631586230c6210e2842cb550e8d41ee1bd81a702cd41e61bf8cc6a0ef1d1c836c39920930e5c039503f8e8a1d041cc8b549a3f1d9c7d04cbf865a32fc1994b3d8e9e2ddc59e4295852a347a80ec2912129401e17c821d067105a62a0850507f214244ca82831f7a0fbc46c8f8913d6039c1eb814513c205a471a8b870bae298413b87470cea0dfc353901d13e21d9480389f2a03b1a9c0e389871232401c4f986bf0d9e27bc4f685bb0e462c0474288eb03fe2e3468887db037a3c843d150078e9e23ec800c8211b15350e1b88d429feb1b04361800e9f7b03742ee406180c2439a7d9c06121fd3ea6030910e9f4301848694f9f80c2442a004c06100113a5e0308e9696ab01845aa4b8780c22e1a63ac06118e938e60308e389c5301847144d9780c2365a6b9c0611ae500460308010801f0184007401380c2004a727c0611c9d1a76030869c9abf01846af46a180c21a82559c06115652ade0308ab6809b0184026404f80c2013a556c061155901ce030807294ef018453b4a6180c2298253cc06114f13dee2718a549ef3139c2748a5a9eeb07f455e829506253d0e0308063001e004c008803f0c513c7e34486769ddf0bc452a4ee7854a0862755c2a706653a9e03080131f3d35ae030859d0b3e35aa73bc7730f3a0bcc6f54e7380c24432736c06114c219d2726c5290a6214ec0884e4580c20e641cb836500e611f42b14e4380c2004c7d04e3f816a044271ec3a106ea0b1c3b14df7835e37da5d9cbb315ed38ee20984cb0899242e11285bb03f6179c485889c9c171c743138e1f1bb30b2c11c4dd1a00214726e3c755193b32746694dc58d52448c5db4db18b0633e26c7c061001e004c4a14d7d8cf219cc16382809ae30b6c7bd4d6580c2004400780131135352e3398d4b0ced35463da87ba9a97175c6a1c2c5050134ee0308d710e8134c645788ff1ba134be38a858319f934362fe860508e6173402582149a0b12ec1e8848695af18fc56b4cef8db61d8a61dc1a5187533360d78858999318b43114cc18c62188a657c15b06f532a62158528992f15a44f24c93899a1ba2644c225045607fa1f1c4d107c6111a47ac79b0f3e1e9c3ec88f521b5321e025854a98fb043c0424c7389663eca631c101136931764348eb898b7121421c4c4985ee2782621c9fd03f6273261dc0bb02c930b61f28d0c97ff01840078e4497cf16ec2f144938966124c26e4bcb9606157a5d3c1b31b792e860688c5c966707040e18187009604fa596c2ef0b76138c646871b083a106c40e8cf295cb138c20a83e509aa40045f449b188de11c424c8406935b0afc13549a9809609aa4d2c2cb00c7018403149a185ee428a4c6c241131907de18681f693330bbc639499580c2060c03949918e2e42c24c6c74b01b1248e01189229277008c49d4989806e41e24c2c30d01b107de3a581f6930300d477349458e3a371a45ec9351ddd223634d8cee878f0f1c73b4787898a38f2364c6c9219517de2e98e428be3175c88845958b963aaa0edc2c31e8503d625d8e72814717c489240a183ce352a04fc1db1665027605d904881270184008800f00262352041c787010301840078013002225c203fc061174d018e0088e3e80c3) (ReplayFast.packedGroup 6 0x3ffc20a871509de1acc4c08612a39f190c3b651c9940207dc4f751bda31629327b2cf6514453c5629b8e0f81ce1422016c48300592c262418e0e8057120c01547958b0627e2233ca0313ba29147428a48833b0d6c3a3837f0e8231942fc85ef02ce0f5c52f819d0b3e16643ab91c90e3e482c339867524220bb424a826f11e20a6c0508e9700e6076c043816d0316062405280bd08ce100432e84f70482476c08c879514023c5452447958f2a280c5098a45145a135420a844724420d5a3cac72b11d630643ca80d71f4a489c4f3479591d6306447288210f721e540228357161146e679c8a5688cf118c23383fd0c9604ec84491cf237a0d5a0ceca5f06b61d1c1bf8c650bde059c1eb85611b6a157c0a28185092a30ec0398e9704ea0a6c8fd8e6d031e0674353871f05da46e421d8afd2452284c5228a2d1492135420a844710aa20848ea52298e5623944109229245b28047e389eea4531cac4718a6511d63064688901b245228244948a2913ce135419d922b9f4a111c19c80a70826103c52d522991d6306491489f51a1e27fa914cf9d11c9489e4f18d0f13d9476e027834f04c546e60a2846308ce0ff432591991b92422409d91db237148964ee8e851489488e5148c811385488640f8852a43f1bbc14786e8a43b003c0ac827500e52bd600d88e911be236c46a872309aa105457a4b09961227d2575caeb123148564578c44a413287450b8be9140d48060688b2ea39f46e44f051859602178c3409141a28207fa71ac17d165d0d7604085f712e10d6e1ad87410eda0d747eb8b03201a118c28480c308fa1d1c1bf8e97204a063c0b3859f242247cc2b0920102be3f14353866d010a05a438f81c705da3e9449e89ab147e291451685bb062a203440388af14ca1844307833b18c708b44bcc10513110d761ad8167230a1954231846708a60d743a383f90a121d046a5837f1d2e030c8d7818b0eda0e7c84c85990eae0a8414d920b189225e44f888df1f7a0c545ce918092f325e47de800f059e1cac10d88e511c62e745328315067a318c4f349799f4a2362203c0b500750d762038b0300de157c2b29205187615dc71a81450b3a16644bc86d70cee1d1c137837f038204ec1ae8a2d1442271c271887686bb1c8c4718a7f11ca20848e782f706b946161ad81671c0e461490a865f1a96118c2299209242216b290dc673058e19e271ac407160601bc03885651fae30ec71a80150a5a38bc2d68677011e0a0290cc6d71ca1485e04586dc84eb1b5c13a8674a42b18fc70385cf201a100c8fe86730aca01bc36981a923f548469088db4a4273ccc03952118b9e381c852859f0eae2f7c33a82c3010148262e78e070a522ba42cd8bff228619d4315827503b546162e78e07080e2c0c03886791fae43046be4ff58db608d43154f51860646121adcc65241247dc328806f00e2125420291fd0aca48147eb87470aee051471a850906fe3fd40f48677011e09bc2d685371ea20d6c5018ce1136d0d6e3a8882506b53d465028a4d0e460bdc7a85209a40618dc229846318ca3e0c3a386f724120fe42848e9703160e7c799920d11cd48262038b0300de01c42af85651fae4822907c82506ad483629680b51ab9482e2eb90c10ce9482633986771c6a02ec2eb82810a5a023c2d652078bae09dc33c51ff82aa057c8ff8072a40b157c85c8564a407403432d86bd192948062b08d4b132a02dc8ffcf33010931261778c48a17306a48d749698836145a09fc14312d242e409f51fda01a157a8fdc00f02c93d467a8835ca3f309e433c51f78c8a194420151f58e3e0c241838d5ca36b27cc17791b4a3571c742eb91aaa3e716642944f1986023c628f8c76d0e89474e8e98a2ea3df03646b251ed97123c728f5c5ef1c0e18cc54086cf239220ac31551e98e3e38ac1828084a3cf0c0c1828d5ca3cb27e408089b6a3c70b343ae51db86b246f6410918091cf03648ed91bd11ce27e28d5c0c1010940de8088a449f6b15841b78bee9e3339cc199416782ce1d1c1cb839906ca3c6403943ab8c9a18ec36e416782ce17bc8db8ccd07563ed23f7c00f0fdd3ed68db85611f6a05940c2874687570eac3a04fb59c26003a1d5c75b0755059e66681670749352e2af8561201a46bc8d5416782ce352c666808f059a47845298fb5010e118c2298509235e02d42b08acb206e16b23fdca0513e61c9417887faa06f1d6c3a04d4b960646c48f089790abe1e1c262903700e2352a4bccb0312f215928f0c2cd1ca2352a3f7c8dd0aee1fba8efc00f097a2f3a662c3051989477629885290a7a02728edca0505ee46d28ecc4e1098d475e24a83cd0801420684089d2a3ab280c4f882f106b1474e4fc81f713cd47460908910a39f466c4fc8c81136d3f1e1788fc6a39b036450251cb95da2472621cc4313c1472622991c7879610e28e2c343065d43c631e90f0a387003c00d51c1902e308a4bcc013001e25e420351af816e46ba0b3c167199a470400850f39486276c50889c521e628aa291c523087147062eb91b6a37f0e841d18010a37b03643938a02a3771d443a791910d52464a8dcca0313ee40bc4db51b7859a0b1433a51b593be291c59c8a4ca3671e2c78e51b1835e069c2b151af830605928d6c20503d5314e5178a4718a628528d5c4630a1111ae235862a82cf059c8d4c08f011a)))) (q (q (ReplayFast.packedGroup 6 0x12442f1526981320254112824ea4cf09e40395265806e00d430952638aee00ac51d89d70e46238c5329261202227f2930c68921ce09e41cb8a6f072623042eb830715ea494c587837b034e004292fc47d093d32c61eb8cb102cd0da614c8368a4bb0a5447c525b8b123d6292cc0d3071a0c6a92bc50d0a823f1277bc6b31ded493e071850ca47348e478b402b8d1e00ac8c35239854a1a3c2e4820d1d2e11f46be47ef85ee3f1c19d8197015a296a015cf950d3200ac3f785c90c06084c1068d7d1e2e11f474b47ef9f2a1a642e486030fde1d028efc5c10c1d46d600387ae88b714c422d852a9f771e4c7dd518381d614328bcc1590ac134ce41188fd06ae1d3c1378d329f571f347d64f958bea059a665c3a30742003c6654ea7a3be2a2a665c3a10746024c7538e4318f3460c7d84981854a3c5a3f7c5c90c8a1bdc4a3867487270c2463c402b8b920e4c7ca802b1302121466591b7035e00443f74ccb80562604242855d08fa480c66592389f2b059c1c98f950b922a2c7d5820b21cd3eae0b38b9b0112021c36e867504f2439a5cdc48507aa19cc261898096e70b2c36e496d884e0f5237cc1670c050e4e32283931a3246d21c9c5c9161e494c32281671f561be48b78161035e480c4b6830116e641a41c9496d835e180c4a3924f04291be67d585c90c8a059c4b683010c06084c1068b9b1bee0e4e1c98e7322f211f437c849e97371724587925300261fba4b6c5c912da19d4353857717353eae32281671f5634642e49253161e45bc3018161128e29bc87382a504160dec18488dea2df003c7534fab9a32172458792530c8619140b392570b921c8c30188eb115e251c53786750d4e45bc0498011001e44ec45b8fab11b52c3e3618b0ea4af190c32281670b92180c92989470cea1b0c8b78774a4ab03d4298477580262ffc3ba525389061b0433952518a0a1434074854ca49f0a941bc524d802605842b3524b942a3cf4525524991422242485ca4513ba242c51f52478b022a62922c4d5140d490e8c890f2a48308944e84d459e320c0414c8d44a4771afc5295227807e00ec29751fb8c5e18ec20451f793ea273c8088a0ea3d70b1c161862aa0bf06e452b50498a862fda703ca1f145626644e24c25984a26ea6e1c9e503f627421e7c74707e641220b3c167079a0f3c0164daf9fea197a6a2ce7306e917e62718be8833b08e491e402d9fae00b490d801282cf49043a385f9033a059c6e18399072e1d0403987650e5a12545e791fa87571b741d5862f201933ae1b986788bf3381c0ce81672482370c2fc874719d635045e78565010e02241b586770dba1d5c3a045f982ce06749208dc30aee1d1c2fc91f7092a2f3c2b288df06d619dc35386bf244d17e63a38167033a49046e185f91a8a36ba6e1c5f10aba480a6d7c37f19d635045e788df11b248ec45b4d418e3a15746a04ceba48e12548364af5860e36ba2fcd2411c0e06740b383d70bde17e40168ceb0c8a192c6e19247092a491c2ae920315ea332e923855d240600b42bb905f06fa09e413e80730316332c8f591de9997237c46a801b1996237282fc30906ce021c82f4dc39b8648e457ac599231a2bd291cc5771302157492183769b870c1c13f8dc303d533ae78b85ef248206740b39239248a491c2ae92030aee2fbc184836711be23746758674a48f15941b58678a48b17bc016819d0d7e167c8c686752416021c0508beea473381c0ce865d07f641b2901c307247147ae0d680c0a31b167c1848163220a477a703c19d02ce381c487918d240647ac183827f002248460b0837ca40718dc31c9202a3d747ac2e7819d242249060ce90e7247f0e5c3a352118aee21c492051eb9c0e059c90886cf08a6369c21c518d833a46340ce890f23d618b491f857717de490e184924191be006c46e8b23173548fe0ce890f0b9e47ac54590e7007e237c01d88dd04f21c9c33a88e30d4e2c2c2988c6111d147ae0b386cf1b4e47aa91ec4c1098a18aa5e4c5d3179148ee46081fb14d548e613f837ca44f2e6c46e51fb9aba38826a2cbd103392606339921b0db906761eb819d244e35143a087470ed60dfc4c08d810806194c31d908901b245a64fe89cd121627fa4c0c19d0e821cb43a38e97092a42746a2819d0e8e0e7474b849513021d0439784050ca61c7c90291fb22d138b60478e2ca13b48142844e398d5233a26a2d227033a17bc320862f0c92191c0288e391d8a1d1c1ff871f0e5a1cbc1bf8e9705da14240c580b900e6427438080ed02823ccc07b92350d4e351291bcc9f1f7d35166a2874ea46b28145238a4b1d0a277a919c2250d52474e650874e8d9747348e980d913ea27344ff86cb140148c665289caa45f0894651522993da40444e54ccfa43600b46675227986e0672910ca3b13b225544f651fb83be2592879d0f313dd473e74289d29c73067432385ef23ae17e4780806f13021c7a69cc333065a0d1c07749818aca3f5c69c435ba02227420cec98106b618b40ce918693030d6c0ce8741130219143b649818e821d1c8e7837f0bf217bc1eb865d0dee389c33a84950906475c137829b1d2e38e40c2818b0ac214242bb8981140629344f882f1241e1d424c0c72711d6238c4778c19115e29fc3c58f8d01b227d44e689ff130214dc70a89b69303281448e85770b5a27e40c78be918a2) (q (ReplayFast.packedGroup 6 0x2e5c68888af0dd63c845db828b21fa4502940c2f11bde4064570902fa05e32ac1488f589cd7269c49c897313de271450f8a010e4e034417888e514aa22e47d284e709d207d40fe83891cd549fe2b0845b017630aa25cc49309ba12e4339527d84f20e4a93dc2c303c208fa93cca99176d49de5cb8abd127604147658f70a4eb23f43aa4eb99d163ae2939c41b153149be0b180889627150428240279e0601640138a45056b2924937837f0eda0ad453c8740856b1aa42dd89f112ee24f450182f10e9e23f447d880b193620fc4108bb7177e0f0c8ea83570166074415a877d0ffa3e6466340279e0600ac02c86550aa249bc1bf8027230e298453c818b0bba2c4c939518780b2461a939c9a312de27b450e89ff05e21c947d288e511c6034c5ce882116161d3c3a88b770681009e9378f0300b2290c2dd872511ca2e5c658876d0e82298453c818b0a1a009a938c47d20d949be02c91f09edf16ec635402793de009c1c08a009bf729843a34027934e24e44b98a4313de287c50085bb0e460bc447288e311de22e44348b0b0f1607d47b78027161d0b8634b88f105c239b433c84bf0db934ce1c082f11a65242e0ad8dfb1215499e3a391c5231703945304f0380b236a63b68d3a995f0a7487347058c4a296a341c18703120cba32dcda923cd194678789c480b3016452686511e060dfc7c186fd0e0a059c8c589f30e1e0bc4502925f20d9194601580591482291c2dd865b0ca228545268a230e4623945cb8bf30dbe15c40ca8293128226bc341465b80b200ac526865b1482291c2dd872511ca2e5c6588caf1e0614141bf854124c333844e44caf80b232bc8c591cc995f01640158a4d0e4a288c65789f31482277c0fd8a470b76239417788b897ef15045fb516d9e0a45b43b84f038e8a1bf43a34caf97a21bf47d04c1b98362932620c8b50bcd2c562f38b15198d2fee1628376926f30ec29848b9972e2e747818868916b0bc40fa8c4110d1080e14988b880b3016432886df00561a240b38203195e291451f8a130b762fec501875111fa202c8c589f105e222d449b8a20916b22841f28abf116a178a8c5c68902ce088c69d870524bd22d61498977127a0bc40fa88b5107d2fee344816717f611f424f87050e8140d61cb827923f21c741bd4caf96d2080e101918b040615dc34480590ca2317c2b0855f08fa03d47c186f723fe32bc46f80bb0a613f2e5cb8869206a179a101c02b00b2080c39188e5104215dc93089fd0d12157c23e82231f9627aa587c3810761080e2bb82030d12059c2b0855f0e8e317c3a0850d08fa1bdc4ca91ff072e46ba101c6510d12059c58791930ca2080a931c58314112c3e2bb8689161e15842af85050a1a11f429b82231f892c3e10185890e46238c58586890dbe1d3c4b789a30aee1a9c59e82ad18be15842af847d090647fc04942038e46238c585874f0aee157c23e868904461c8c58785bb040623ac457926511ca2e5c5e18c19104212c435a858924c60f940ca8bf31f1a0a4c7ac52638ac205144fb8fc713c92c3e2bb85bb04062394410868913ea157c23e82231f96278a147c1451f8d080e3448b0f21ce0e5c172827904060a3c1c988e0a4bb1c5454c8612a2ff026c04a8997082a1132725c4151c9522e62b886838d0622e42b987a2a27f08b46694ffda01a143245acf05092222d43414caf8bae494c65780109cbb00642ea913e995f1b0c9054b07960e1c9a101c20304ee0aaa2f8c47d0be12c3e2ea848524a62c3c926490b860232bc039428f85560e4c0f68203032a236a02cc68902ce01644ee802b147e291432d828f1ffa242c3a382230a1a27c40c58e5d00e60e5c501490b80b200ac32d8167051e088c4f889dd147e07ec5108a45121608941778fbf102a2e748664ffd82ce46f47fd8a3f144215dc8de816709b216242c3858313ba26ac4bb84431ffa280c2dd8225202233a417b881510321ad443488af0f56139c5dd884f083d3ff6873839704f20e4c46f8af5060e3ccc1bd8161220d365e177883e98db166c13e800e90cb175c1838d9689af017c3ce886509ad25b6359841d0c1d135e52b84d718d9239e40a901089b31754242896c80b300ac32d805909b21a240b3874704463fec286818b00e60e5c4734ef79ffa0c6a345c04704a11366345847d09b20fe424f4e43812e02641db405980b22da25fdd06d223124be06c89fc90ff003c72144a38946183a147c68908fa136424f405d80b637d48bf405b86ee0dd40ad926680b300ac32d86df24c601644ec872311c623bc585878b12de268c2c48b3d05a62fea02cc059122a253c4c189d10e46238c585874f0d6a1c8c477878b11ca2e5c2dd926d203a0a542f240598e4a01644c9868908861b7c92e805d00b612242c489930b7623ac457926511ca2e5c5e188e316161d3c77b89e504473a5c3a3405d8b1223ac45782230b7649942c38a5710fe21144728b97178623bc3c586830f3a2f9c55e81bd07d20ef43098243076d0166477878b0d12016404b80991db5016647588af044616ec93288e5172e2f0c4768b9316b6110c937805900ba23e40fc828f15ee09441ef85870b1224bc3d384e90f1e011c06385b110d202bc08f49518baa2542937c8eb115e088c2dd926511ca2e5c5e1926d8b0e496a111c2230d6a334a92ec8ef0f1623945cb925ca4d7) (ReplayFast.packedGroup 6 0x42ce06590b2921324247df52c983ea064295ac4151a622efa800c14520014a6e00788c0a42f472452551c3947a1aa45205199811a485a628c5cd0b512f8e0b38504973700448e1445b97c6183a1d3c5c90c062e6c109820d1afa120c1d38d09010d0e9e36e929a85d7326c5be8a170b063142167ca2b233a2fe4508423b87ca2852087c659046214e429484270856196c22d91991c561c7c2af810f0476101c3368671074e0b3c175829f05420cca949c00f2525239e4ed8e8d11cd4aa65c49010827f03a41a38543027d4a9e64f833ea4ff219c4204bf9882a2fe2813d02713a530ee61d91dd0ac122b64568bf0a4ab005c0884d618a5230ee07a855e8d27281c95389d0855f1a8c3a04231855e3e541188a0323e2292452285c90d1e180c91c89f107021a4c74289dc855f08c461d80270dae1b548b792b5255208c461d80270dae1b548b78a45147e47c432a8a031492495451689f107020bc436b86d522de063c35385bb135625dc49e85610abe43840aa847d0cc6071c039816705060abc93f8a21150626246b0860f07be0f9c4558777173a3cac3cf52a9846230ec01386d70daa45bc95492b59c56438662f90e0a55319f40b382311876009c36b86d522de291451f85bb23e2195450189f105e249542b08145055e288496488231f8d49fe16b822d0762334c560882ea4ab47c49548654a05f034c7814a83820a032c5414c3b804e157c23e856114be317c8f8865704622e1c93f902f14c21cfc0ac88df1876060c1818205066530ee118802714be158450191f105ee051462f92b51442291451f85bb0caa26ac4bb89f107023a544e38c3b259940be8ff921d22dd30ee2dd925508b640bc90580f7187619f419d816d102a2e5c5ce85e3157a3c0c18a527f8462280c01391f105ee051495a8a21148a28fc2dd86550cce1d8c42c874706fe49fc966d2c92597208c1ac52c99e5a28b2963c6a50416180a962ca43258740444ed52c193f24a1c4db5255a4aa369a92bcf170ac20a94914c18500e508c68f882310cae17243478f950c0607b491c872711d62d6c85b88e314ca23945ce8c07245142de4ff8a01139a0b7485b423184623e54349c68f0b921a4c30182111e2e0e7c0c28560985711f42af4afb81520642118c23123e219542b0855f028a19b423e86630e3e059c3a3822305da02fc1bf8c2b25521c944728821055e0d6495e42afa4ae1412087c45b2582043c5ff419187620ecc157819115f54b0626c803b08b54afe11192bb88fa19ca935c48d24d546b64f585bb13d908c6013823123e2195439188e314ca239441092b5189246b495e8561028a3f1c4f589ed13ca4aec4f352bd93fa27fc4fb89f9257716ec7bd51ad98924aea118c56118be297c2af847d04462984333866b02aa05644a18011046246b295dccdb08b54ae633e8ad4a56f0e044f752b58ac2352c62f855f02aa11f453091fea16f42dc4e652b3853229ba870d0e101091a4e1078692a537172494d521da416487404352b189060a72957c41d08364aaa956c41d24e54aae17b8cf2a55315840d2845aa35b0c0c8d64e8da33a3a32953c415254b404454b8c44a5472a2c04252538b92494a950c69918c90d6e1ad89f6a53f158428681a7235d4a762e491b7253719d404f8602995f120c65752998ece3e0a5a0c76716814a5e277858514b54a564d1917f131d4a4e008801311814a46177870ea51b4a34506528f8c260cdc41d528d9476286c2fc8a26a51727fc4fc89f523362fa2944ca1d142e340450352558b3206ac0d392550acd4a1e0df8912a50b0e04178870ea4ab116c92a52818742219404351f18d1247c26a5cd4b244f15848d7850ca3e33194013402d8baa12140164d4982c635241c94321864238928c3ca65067d097e1a1814304be0cd289ac5990eb944761d191bf0026003c47050f7821600ea6a1c75b1a86159a817c5990a76489c085845a8ff7039c2ee4059915e34443568cd305621baa015c67f0f36245c18b8f050bc21402013c02700560164526876d1482291c2dd897b135e34ec4f9872711ca2e5c65887410cfa29847358c6b17ce05b450283810ff6030c781850d14453c0e065893a9d731d143a083951d2e127424b82b5a40a1432013c02b00b2009c51d8a3d0d522c4451f4027804e291402c8f0305692b562dd8ad49cd729e43a24ad5957a24ec2f1459389c63ae2013cf031cd627b401389c30e4a238c5328b0b11ca2e7402c8a43005619548c3867d226a40bc50e85930e9a15dc8c985610a6649da2c9ce6b00b2461c015865508863c0c01389ed13861c944728b9d11c62c2c5328a430cfa44d48178a1d14c205b453f896f13461ac488e87150b7a164c51485330a12062c8f84593a1ee164c56a511d93da44d439288e5172e31ac65885e303fa3fec2868fc50ac242642d6818f091a22f2817c697148624d44b789a3250227fc873857705de4474876902ea5071e6442452779f8a1422735c02b00b2195c32a84431e06461c33e824114c205b49418e6b0e461aa42dd88e511d62e5c68888af17862af45f3901b0dd61ba42479265177e2edc0fe82b1099a017c1de877b109221442c483e924ee107a735c059005619547818027230e16ec39388e511c62e5c5858cb11cd63fec8dd4e6b9cd629e48f852838b7627bc7c0898712321c8c63588e511d6))) (q (q (ReplayFast.packedGroup 6 0x36e687f89ee8973172434785fd260617fa17fc23109724bc411884b92642110c82582cd170e1c8417f8c3f13fe27e48cd89b70d52160c6dc8754987f19848dd8a1d1452464c47e84e316fa488a330c6a90e9e23f447f8903102e326c688878b26361984494899712c6289c98e82f71b663c842dd8383070a30fc41f46618d521d3c480889511fa2df42718c9b102e1aa42c18f711cb2145c3c4841d25de4c6217fca01127225cc5218a1f233a28ac4e29191147a16ec0df875111fa24045be883f112a15c428b82fd05fe16dc6c1841b0ee6198225cd04b059a2e1c11893070b921a3c2fe85ff07f607b425c912b25fa151490b89470cea19e435384bf20de11c402080d913f227342c182dd0eaa2c2c3f48250a257172434785fd0bfe07b41eb928922564c8c97d8f810d524532895c9f713f226dc4f080d116ba21d4408912b1e2d4c8e34785c90bfe07b497d874f11fa4b744058b7d180e4c7a983d04b059a2e1c118930725fa4ab6956892ea60f412c1668b87221344246984f2d85e23cb2884cc491b624bec8dd92dd11fa240c271883f0f1616ec8d0504b859a2e1c1188a2f1446291c4a0897b135e292c8849321148216ec9838a150ae615c420a8ae507ca30b42c0858510aa214c5cb8ac1157e178c629904b1a014c1e118910908864bc498353218b921a3c91c85fea60f0b344e48b871496288c5179005837e26bc4a08a0525de040440d8817172620cc2b8812307b20ecc78e9004a2130b3411891cd262e4bf488485c90d1e4c1a884c2cd170e08c48e6931725fa291c1209108904b1d3c4128fc692930d1c4a44ba7902e31244f2835b05d60cec6078a0701ee2e9a98fc9b502023dc298ece1513794c6e50b92ef13754c664e189c124e6334a98bca2325c6281298aca290b26289a87fca0105e243fa796c74f1e5a4b72761cec313ad4c4e51e89ef138a28447b689daa4c7498c52053118ed635fa5c3c76b170d36c64fc919b140a36c44db52dda5ba279a987ca1713ca26ec986cfe5171244ba6f0c7cb029d36ee6dd8a16876b37841da4c4b89de312a7cfc20d1f3d25261758949140d0bae35482eaa61719f43745309a206295a983c5fd0bfe475c10782071af94c166a982db22b94c0e8eb9301a436027c33c52ff86921cda978c54525e14bf62a2890ca5f7285c51189e525f326ec7f28ec717694bde1a38948a5eb46a43b1485990b21d8a979c34912914bc61a3873aa5df0bdc54352ed8816132423452eb8bc20c62954d2a91e394016024838320094ba617b906b20213cb679688fca5cf1d4474588fa978b2f1455f4ea19d421d42077c0b7030603ba972c53d12194b8e4e48e9513e508c6118810f18ea1cb428485610a0a060c96fca6102cd4b764fc8a171d2a26f2087c231021e0b366ac87650ec20b341d281a70eca35643a086630ac5469e8d392db97464882561cac3198d4b664ed8a01148628f44f78b452585043e118810f0c8e1b2c6b0872d170d1b2e32086490c8e1b2c32088f59f2a1a3c1d342af8e8a0abc74b410f846223d496e810ea59f27dc4f289bb1d761d3a944d19f143d043e118810f2512193449791cd255b03644e692e11c72485a944c231187623d2931c9f3142a277c7b689c891eb043c624823124c60904329864f21fe44244ff893512de268c50e8a47147627b45148a0f09c62ed481688fd11fe240c450880b102e20fc688878b070215c41ec909f220642bc47a5109989243fc8848a0d1482286c96c8a26a2134ab42c98a05145e28545118ae5082a30b442e85b1221143fe5218a1f147a16ec87f5263821e08c496d864d24c64b3c9705263a5be290a698c9fd13d6286c620ce951381307e4f18e9513711496437885716fa22542808525089d164e2dd86a91a624a2493185930d0219fc1f284d5183e27e4494899712c61d3c47e88fb11423102944c9e725ae278a931cd310b761bfc2c9c9f51412498c2c94d31942e34c494452e181b227fa87fca2b2322463c87f52df821e08c496d864d140228f44f789db233a39ee2dd8e7aa5b708c45518658821f08c496d810f0ca60d1496f88e7143a291c51d8a0f1452464c1f284d509c62ed447e890110de215c5be88950a02113c91185259ee216dc06180410a49239e12092d2821f4b6c11892cd0cb2239c22189ff143a28ec4ec82f7021e291c4d1896f126a28a48c991bb09c623f45e38b7d107e15c47b88c810b7a16fc08287730f220b742b980471246094296dc231259a28045218a3d11ce16ec32992df25b62842969d2e1061a4ab45068a41232a286c7668a26a55b16ec9568a2f142a288c1f28415185a2154429885d172e2b043c585e3186a183a956c6a9255a27e496989f4a55b1aa42dd874f11fa228442b8b7d19364a5493292890c1e18445e192e324c628249568f3aa5c722841f28abf0bc60a4c0e482f7182e20fa970d2cd140228f450885bb25b54b7e11892dd8ca630ea96dd2cd143e3a345158879232217e296cc4e317f14b5e2c18ae4a5ab497c11152d39a623402473c231259a043c47392cfa59e28144fe8e3913994b3e8138ec3259e38e4968c2dd128225ec91a901107060e1440c88171a22016441990cf1aa5415e354858320ad409e4ef89d7204e1aa43a785bb1d413b0e52091951d854b3e33e8c711d09239e5008a3d0b76239a966c76b0d3d) (ReplayFast.packedGroup 6 0x4c52703c4e325ce292c50a8ae514822e9e36584b8834715140258653096e16b40d681a31b7929ee18692e325121aa4796461b859a2a8c34985770b3a167c703861b14561d941c08a7b2376473a53dca2707021d9489d8e8513a60d2439e8a0909aa0f9458a81ed0dae1d7c03f82bf04c6010422791ab10a9186e2a8861b0702138c3b28f31237629ec5d384151a521a9c3af868f074a17248db4ba79d0a273a53dc9db231e4a9246dc5f916fa224443e8c191a22105457284d5133e15c43a0844d0b6e19f45b38c54916b003c009801111b5186e3b2915d116a15cc1c084e305e23a145418983122a253c43f89d7055a2e9c53d861a916b090439e82f1116a4a34506887910fa22045be841509aa2e7460c878b112211342db91b98ae2427c7b348b587020bc4541857309c62b94490898f12b622d28aec38105e20c344b989a7147a4b6454185730e7a28442fc8879172e4ae43a04e07859a167c2ce8aa30d2615dc7038e918eca3b12703c30d1c0e4b724cccb751331381e1c08e0705e23e2c8ae8e91138145761c089989d23138c4bf894b11ae0ab45d38d290a2e1aac43c8881172e207489c9308974f0bc420e841b2096205440b8b97106644e48dc46938aee0c3450f869314461d4497d88fd12061e2c5d34693942e1d948ae8e911e621a4c8ddc3491b493a462bb915d02321d9450d8e910e8219f4530816d2375494e00888e0a377285c503841512be24944c982f123764824694887911021aac5cb881d0bc60f6c82551bb87020bc427684ef1d46203440388af14ca207c2f486130d561fba751ccc7062a07d47514e918e7a3a444e851ab972e43128c9c38105e22cfc4aa89b2a31b1da47c1517b8ed6193c97f51618c9a15146ab515d861a4c3a8a6c01700320c2a24dc49b09b944d6276841b191926361498cc6859b04ac522898d0b76280c087830d059a44d289ccf1122131a040fe8abc931b04ac5228a2d14060c341668a13082a154451084e312ee26ac49e810f2212292489a83e5185a215458e8501019605f44c65135897228fa884c5510256280c5a08524a1ff1d2c8dd4f67812e3d9a81ac697206943e62ea91aa97631b3c89a85cf214a2ec43ae85a301020b1433d91b7092e01fc682862aa0970cec083810522f500ae340802a92372d8448d44d79cb2135a5b3c01f260924165f489049217242c039416997ee05a22c8c59116cd2c5e20e8b16982f008c60b43ab897e0eaa7b3c01f22b911ae2e9846a9e8f2ffc89c42298b8608a26a2c0711a893c0e00c91609c1700647054d8f8022363a780c5990abd3b3636b92809c5346345454dfd855243e2660c5c7198136e62eb8e289a67173496345238982148a446c5c71119329e1e68dfc970f1e743cd8a5704521dc2145c28b0526309c2d986f096db06e45c6485f8e4623945ce8c0703da23bc3c58f3911d622bc5cb82f107023e9406980cb12c6265c494885f1052203c51348299eea2b540fa867f1eb21e6c35588290ee12c6e04b80990771203e3478f66859b0b3409582310aa224f44bb8a45144228b44f884e305e20e042b98b1b0b7216ec2e085c3147e1a3c2ff85fd03da0f5c1898807101e2e7440f8b251062140479c80cb0ef21f440a791d484531ab411486109637154402c85c90d1e17fc576c5fd07f6495a02cca4907020bc45108a2d09c629144d58977127a28fc4c680cb062a2034403880f173a2a244578a7f164a20c456d85011e72016455e868110be3d6202cc1fd0bc201647ac498d8702138c45ac61b101a201c5ce8a89115e29fc4188ad515b615c479c86810f361e9c42fc6ad001a184230dc38105e2138c18a8d5b03fa07d4781857107021e6c3ce885f0ee2106c30d88331e721e9445886130c1e00343d6c6ab14ad1e9643387a50a2e160423c461b88362df464d87ad15b611e2166c12b16820b3450189f916da28121a0c6b50ea90b360958b410d121b7c11885510a4a186c16689e716da27ca166c55105e20e0439388e511c623bc5c28b97173a2084585878b180e2bb418a8f2b03da032c45a8f6706820b3452343419e560e0417887510e9e3dec5bb8e4312c60d02166c97b135e0b3452048b58b7234cc52385bb0bfe290230dca1716da288a292c93d12ee29145108a2d13e229348de84e305e20e043a888fd11f62df441f88211ee217042e191d50ae63eb47c38e8685ff1a1c92942cd8ae23dd474d8ad4825708c45c382cd02564c8461d85390e76157c0308493160611ca167c6a90b761bfc34084d50e9e2c6c16788ff1202254c4c389b51a2222540df86ef0b6e34f416b925a859f1aa42dd86ff0cfe1a041f2874f163623f447d88a110ae2afc7c68e93116904ae5c38231059a30ec29c852b0a521cec2af8427092611f41678b031e8e04ac04e8560859f17243478f010e3e02f40ee830a859b0b345c3823120960bfc25c861b059e26344ff8a1d1452464c5078a3b1b72135427191bb07ca0d1c47e8525120126365c382cd20960bfc11884b90c360b3c4c686a90e9e23f464d88e725a6329c7614db9970e0b3482582ff059e08c425c8721187d26364fb89f913ea4b5c4fe42cf859e290a30dd109023236e498a859313fe24d44b78a1d13da464c5078a3b09c626348dd84d507ca23f4437885716fa414c280844f1ffe186a2c9d3150b26286c8ca8ecd1419)) (q (ReplayFast.packedGroup 6 0x584901897894f70e848df83a300264a6a4bcc08b0b3e24fc951490d8a8a194c486493f890a4932489c6d704fa3b342ea84850cf521061d0911c8fa716ec2718d29083a232c47e8571068224fc3d38d710f351c6e39080590ed63e8237cc81716fa440c7df833b18c6145a1dac10712f10af6083810514b1068e324906480b3068c5018059145a29348de8a451442138c58b875111fa205c5be8517083629144d5893d055f0bdc825410f84223e7c11f4059834601644f88a45021e16e42dd8a3f04d31a3c91c86f92641043e0d1805913e20ed4157810f0eae172434792be821f068c02c89f1076a043c990423f84da09a415e823e8cc306fc977881312250ed60d1805913e2288451f8a2d0cc215dc087857709c6280c17b88410e362c9440e878b206e4bbc4ee89c706861f4c06180e50a0229842d883e50e8e284c1bf832b00960ed23e9c7d3060a0c0c62f88de8cc3068c02c89f11442280c45d8a3f149229144bb89ab127a198451647d3865e30ac74b466189c60bdc42087d3226a32344338a89115e10742b88f3b0ae6041c0828a99170e334c34086ad157a07cc4c443c58b923fb2166c9df1392266411281011c45068e095857700b215441668715034625bc50e8935134628a44ff89ed259a290c3308a470ea223f447d8903102e2df4410878b1ee2145c2b88573078a04144738a3b1b6e27648038ebf0eee0e0c3cf48e78b7e3f243bb879b0f9e0e0c7db41a3859a1c54095857700b216ec0d189f913c227f49668a0103aa281467e89f50d97191c99041a3859a16ec38a812b00b2239c53d81a31922286c5138a3d14822fe45068d951d85068e09589f301b246b436584b9034644aa53dc12b0b3a167c0ea85b9235a3ec43b28d6e91cf4b344734905a1ca23f2473d31123590b36095857700b20b3450e8a2913fe138c3308ea1148d19860ea89ec859b016416689e113f227dc4c5891d233604ac2bb92cd1402075450286a90eaa23f45be8c9b1ee2145c20e841b0b272a6430842cd80b20b342c98905025615dc33089e7145e28ac3a888fd102e40444e98db7187e068c473466180b204ac166890514f61984648c6cb264119866cb805902560b342c9890514f638bc2bb8ec319222b948138661068e381c33e92bf0e3a175c2ea896501b63882703d05725a1365e02c812b059a164c4828a7b1b2e36de1a2812b1c5a1b2c1088f9f047e09946e782e9065a0a8c38e90649b2f016409582cd0b26241453d85771922239c6cac4430346198633090051391324652587511d1a23ea53dc4e30aee27cc6248e7e920b164c09585770b3a167c3b289051a76279a482cd3b09c6261c4a989ef1f620ab448289cb129226d439e91bb13c62b944f5494999023244977490585ba404440c881b102e2d6c457886710662b6c4828c211b29164e0958577231a4b344f989e70ea2138c2c945258c9a36da166c12b0aee01644f281d514461d4447e92cd143e0b3450d881712924c6a166ca23143e15dc6e285d90ea223f41758a07187e068c92041d58eca34ea02cc1d5148a01642dd8a3f0b72280c1788a21145a138c4bb89ab127a0b342bb830d0aa214941c0859d0b3e35ac36b82ad0d1e482c13a8e5d2532237c52480a51d0a29ec4178807213e1dbc663405983aa288451684e3140629144d5893d059a15dc18685510a4a0e042ce859f1ad60ab402c86d70b921a3c90582751cba237c0528a7b100e331c0f68ba78df2203a53dca6514fe440c7df85170456262202cc1d51442280c2a8830d0a4a4a642b9805890b705640c6461b9b2e23f22c9c8fd189220fa0eac2cd0aee154430d87150e2e164c4b78a1d126a28a44ff838110b6291c3a8857311fa23ec5be88211ee2145c1ac8357078a3e1c7d681d51d0d216e50e85b90b3a167c3b2918d0126290c42d8d6f1475216e4ff893512de3a544e182ad07021c5c18685d90b7e2a0c8d38f7304821cf43c887e1141e011411784d507ca3efc42d844e91b73244897459391b616ec38a85770b2627e450289fd262229ec5004b2d8d1e203c04f86748b27236c1868aa301b21c5459685bb174e068c2c98db18c9212e22c9ca410b2628f25d3c30d01b24b8c698864922552cb64fb8a171446036497d81a317f2281a46dc59f0b3a16ec2dc8577165a46343b28ba711b627f46b78d64974f289c6b7913a91b72e9c3b285bb0b7236c41c08d6f0eca16ec51e8e8513ae1cf446d8a0c9b63003c00980111d8a23025d3c765174e16ec2dc8c411adf1a3c36b91b70ebd2e9e74a88d6965b16ec7488a1a8c370b3430d8a29143a138c4ff8577165a4b9c5234b2d9452167c2ce89ff07020bc450e8577165a1d945218ec5134627fc49a896f1d2a270c2b9876501260e04178830d14761b5c3af8a8300fe0afc8d383490e7a283c26a83e5162a07b40fa81fd04c60104227885314fe15c47ff8a6c965b287487a89c3262245ec8b08a3b1ade27624cccc8113911a4e007801324a5186e16685771546186c4fc919b14021a4c4cc8a0514f71aa44c5891d05de1d5447e881716fa440c19c833b0a2e08b41158978933315dc3b289f913ee26644fe8f3123764a2c4fa89cd10fa105490a4999931624744ab8b2c8d271a4c1778db08d2727dc2bb89b713f21d944cc461b859a2a8c3498577061a186c06c8a7b0346381c5158a2f174e) (ReplayFast.packedGroup 6 0x2cfc655838b04011f4e63089c885d7087c07f82eb119a1f4c4f986df1936205c4b689cb2462089467a496d89c62df42c18be913c6191c28b840b1ee203dc4b6931e95b72d74092857114e125b61a4804b0a8a36f4821847116660fec04684dc8fa7087c466896d0fa52a8620d91de8fa7138c4378b61193636cc3e982ef13be260c550496d843e21bc5b08c9b16fa215c4b684150bf22fc46f9917f0c2a160486c496d81fe087c466896d09c621bc5b08c9b10ae0bbc6d992f3252a2854550c5830df125b63e1910b12d929c6024928307d525b64378b6116fa205c27189c912fe160c6db491b882a38ca38dc3d708950bae07f871b043e23345be881710de138c17580fe91d319041e248cd8e42016435980fe8fa7205c372471ba62227ba175cb612622269c8c88db6843f03fc3908059143a087c17588fd0fa6318438d42eb81fe087c175872100b228743e9c6a90e371acc51142eb943a205c4f282eb24823efa175c0ff0e42016450e821f0d66288c1758a0713ca24344dd81bf0b061f0c2ec871b119a23a43e98993124a1a12474cbab1fa923367b48b51105d1c6e4dd87c30e361f4e0808c328e37160c4c989250aa226ec0df87d30e360e2c02f877f911215d238dc583137606fc3e982410bb21dfc16d871a8fa7134c7ea88cd0dd11dfe3758d2107711c6e4c989250efe1ee43d187db16fa205c40582ef198e0c541008f970456035c08c8c248d671d9481f421fa622287a07fc71b19fa03fc4c38953123227b44f389e513d646b44f789f309c63e042c18d29043e15cc3e9421f8836107448c8987043d03fe38d8cfd1b2a03fc5208a3b232a470c93a8a2709c6267c4988e071475087e5be8c9b24f23dc207fcd950e3633f407f8929132e258c5148a2f145616ec354821f09aa1bfc33e867f0d02135c4508c030681135e46586ef05ae49b493a434187ca13542dd88a11016215c55f8c2d089e07d420785731e221d1c3cd879106fe1dc48228044843f1c6c07f8cfd043e3652128c47d0be2094210fc21f11fa0d0446588330ae628bc2c38589145628a43548f2112c6265c4948e470dde16cc1db4341945628a466a8a2e84a32f3c474421f945628a451786a912c6265c49488a1178e202c64d91090682274c0fd82dd1e12087c57b825107be49643ce879b0f221dc402382f519550d0650482410ca64bf44cb8929124e26f207fcd9519fa0d0407f8a470b0615cc26b89d905ba1acc48d88911196378c2b88c550d621abc4b6491b87ca07ec45090d11fb63d5a359c9d9148e160c2b989a312de24d435988fd123525b634086e1117a24ce0dc85b692371d4452346b385ba07ec27188a110de2f1c4058b7d1e12246c128851701960344023878f0f223f2473b83bd0bcd135e52385830ae625bc49a824109ae13543598891119623f42b885b703721d5435886af117a248616d868118a91ace1f284e3114221bc42b8b7d16ba14042278fff019601143c78fc90ee207d455f44d7948e160c507890d12da270a07fc3410b7636542718cfd1856135c49980ff0b061aa42b98921112239643e940ff8d66110c07f493396c22c845e1492191422f1c5e189211257405c4c14921902e16ec27185830d5235c469440ff8b76138c6158941135e277c16e89211066232c07f85810b0a24ac3568a57126616bc6a9492b85ba365c377867d0b663b6a07fc2dd124222440fd85bb09c630ac2b980ff0d5a1aac4958cbb1e124424370879d20be16da495c89d114e29fc3f985170c1a092a07fc57305ba248446581fb0b76138c6158d971e421bbc6948681099a106c3ce879b0f2229c43f58879115624ac1288f3b14ae03fc0234a7190d24144538492183f616ec2718c2b114221bc5e3880b1e12246c89c825101a2336226bc5bb1b2a138c1a08c2b19fa135c55088910d66160c354857315ca396449087d28d6716ec2718c2b128226bc50a8ae50d6616042c2885510a62e5c560913918a6418c6804aa18b76138c450885716fa326c5e1929515b61acc50a8f71177e49cc5db46b3882a30b226bc5bb1b2a138c1a08c2b19fa1c8422184d71122232c4868aa10b061aa42b98e590fa61e243598910954309042dd84e3185625044d789c901a206fc55085810b0a38843568a570f4e1e3c02481250f822e5c89c4e218b76138c6158f21209e1a042b985850b021e6c3d382d70b5e1bba550c9c912db0404359cba120563cea26bc443048222845be8bc3121a135c2c18f710d52138c5be85bb19362b6c120860f0d663964466901a8d67326c493931889af26bc49389c88683365467e871b0682276c5258a4309ae23f487f44d783f616ec4d389391142205c64d85e712da0f7c6b743418e3633f46ca91910ae6290c2dd89a71272138c1208e211066224447e8341231e284428b83e50ae221e443e8b97163a30642f18abf16ba112c1498aa086831c6c67e91911486292c1a089731272110c3aa86b3121a27140df8e151faa0e2c26b4e21934e24e42718e07902e2df46dbc5171ae310746b84d958e3633f450b8a1d143636545114d97a0c232ea6caca1f0d52160c2dd8993124a1d5447e881719362efc4b68d71883635be177904a99fb1c8402c8c918eca318e7358740924f1f0c4058926987f0b5c3754c2b806e00cc01a907e95130e8c4bc491392260c240b1910492f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc7ea901d1d35194618682cf0d520f0c68e840b0a5a027456685650e3e199c3e043c3941a1d3c1a0c1bf09aa380a167c6a9136e19444a589c1078626e212fd3172512097c50e86a9259d097e69892890d660d041678c1e8167087c0958e370aee03ec29e83490fda42f46ee80b28407308c4f240b3823209042888551016638ac1018a471446292c50a8a410b76097c44888a110ae32c4616840b0a5a254408588dc84bf13542db81b30f82298439f80e504bd1f060b392d487870f9426a8dc719a216ec47e822b0d023a844508c170bcd080e1018a1d14761d445218a0f11fa23fc48083e509aa215c68888950b6e113c2b889211ecd080e1018a1b143e49143548cd10cfa34740b3840b0a5a254408588e084070f0c51e89a7127228443a885bb07ca23f44508abf0406178a1e1c6a90ea223f447f88a11a220f0c2dd8d1d08b7102c296810b007632c44a843c3a03624c450684d50ae215cc668921f0d090d0635489f513fa0f9426a85bb0eaa49d437f890110ae19fc340889515ca113a059c0b3140a291c511894112f626bc5258a1513e629041a086ab0786205c42b8fbf0c1a30b21e1c38110663ce41d885710ae6391a1a0c3810b7628541f28b1503fa292c26a89af12f6250437f867d0cfe0d0441988cb181e3ce42b987c11ece104c22d40b390ea2874492895f1436287c4f289f70b76371435492e70456209468e83c3016646d243acc4910ea28ec3a88a43141e27b447e890112060f9426a880b10ae22543c585b72372113a43acc4910ea280451e92b7134e25cc49c8a1113de1d442dd83e5191e23f447d89031f96205c3c58fbf1e72003452b487598921aa443a875111fa23ec47f89011206202c40b88571936208468888950f162b6c4f189eb07ca13542b8844f243e2b967b385b695b71aa41c0882506ae303c6118cc71b6606f4056901d032121d6354891d12ae262c4fa89fd0b7621d2538c0d912f327d478689cc92db018c89246b3938627b474a89fe8d231d1c24f906c85c30f442af421f843e0c047158e2507c1087e07d821f0d66287450d8a1f14461aa44b682e10d211f76160826a8813127420446b3843e03ec3ee89790e3e1acc29c86ec92f31c744bc816311e22d641bd8c6d1a9125e62eb85d512fa22dc4bc88dc8d6725b438f82ed2626498c3598309060e22dc4bcc8d511822c8c674496d8a7a1bb438f8e250bae3574085816311e214ac5ac8c6d07251f7607d87dd05c1242e29c88cd8ca61cd2170cc6301f6087c170871d0baa175c46685391aba058c47883931a920ddc13e859b075923c6836847d179d233607d821f05c2175c2ea804f080a23343988d5d02c62d6426f84ad121614b42948393035a09f45ff48cd8bae175438e88cd02c62d6426f890b072635241bb88f311e2166c8bb8262921741b439f925e919b357401e80870e5a4492170c71f060e1bb439687310a72013c11f88f3043201b434b91f905c239b42418b7304d521d61f284d50dfe1a0426b8857089e44a402247dd869214f439d86530dda1c7c71285d71aba042c0b1852d16b210ea376c30706123574359c485005a41c4530421f843e1a6e34790768d2333a44e840fb81f60754390805901f61a6c2ea85d707c30c041ca83e124fa37d404386908d371c8402c8d0b01f51a4604283ac87c32f4434a890a84a31a6c6cc40ff868e03fa10fc5c90d2211f466740ff860239cc7d4832f0426039403940fb81f603fc39080590d1e3c5c016825120d903ee07f872100b2087c07d89ed0d66172448986ed0746024c2ce86d52562120c1f0875c8ddb244c014897901251ace39080590d661a9c2e4868f0ce611f483b46b3948e4c4452185830ae6138c63082ef11fa23fc48089031016205c5be8d11112a1e2c8818fbf067615c484f81050d660b5c16646b3934624d43cf851712de22f420b8d830eee0b341d7801c859b0ec41db837f0b6a1bb43a340fb8e42016407f82cd01f50fae60c8fbb0f550b3635385c90d1e0b34339867523ae09e413f8a7c87c32ac4175cd430cf50b3634785c90c8e21d42fe40fb8e42016407f86b305d623f41f580ff01f60bac47e88cb059a0f8426a8c610dde0b744ef42cd81f60bac47e821f01fe1c8402c83e111fa31844ef82dd142a0bbc46584e30dde1f742d782cc8fbb232c16e86ef099231dc33e86470a8a1f7443ac3fb20ed1f7668685fd0c0a11cc15282991a66172c1c9803881f703fc39080590d6603ea3e9c2d7076d03ee07d82eb11fa0fae63089f287c34c4452591910ea903ee07f821f05d623f446580fb0e42016435983e08243135409043e18ae6318420a84430c920fac45888b315be219c40e83e10bf2440c2c093110f8326bc4bd89411496391c92543eb935e250420a8aa117e218541f585f9248e366a1f5c5b910fa4c4452584d517d503ee390805901fe087c17588cb11fa03ec3598c6125e62852090ce470ddd03ee12084e30d661f4c06881bf07d621ac43a8ac114fe1f244088aa11f8604845d0812501f601243c787710b860bcc30881c919550fae3e981bf01a209042ec83eb10fa220445787c915422b6a1f5cb61048217643e980d1037e2d742b883d711d20fac4588b93024a02540248a710f222bcc78885af243e46421f5c1bf01a209042ec8aa114e20fac09288490f821f745ce82ef1b66) (q (ReplayFast.packedGroup 6 0x335c2db4cab98c631d264fd00d0cee4034051867a98db150c85e42d585aa1c6483e4c61938227f43308a2698a7270c514866113fd0026004850498773ae43a28009211e1432466c53f11992b763238adc85ab1054112810105aa311211bc635046d309636990c8956b10e45724401956a3b8410a807108012f3e59083d115c92f2e07d8c2502cd1b16369867a8ca331ec50041178fbe194408b42378d8a3d0a08bc7df01f6045c2cc859d046e18ec2fb8bcb179d17de00c801108721b6c2fb4bcf8fbe045c07d859d12262f3a615c9d1140e286c7c989ba979f004c5d5c063007e2f7a11bc7df022e167407d823717562f2e489800e975f0d1c4ac42378ba60c1c00891bf0db608da5d5c7df022e167407d891316e7004c545c5cf1755152636d80870852387a08bc7df01f60d94545811717921522341c6830381152607d862f0b9e2a2c07d87df06ca152436780808a9303ec0448bcb08fd0d961d08cee822f2dcc00880fb0ba61f7c36c8763162a07645908307022e158c0ad83651a71045e5b9801101f6174c3ef86d90c4210dc08b8b150466020c0288b21175e15242b1815b1b922f3c0e0873102712f3e0ad8dc9038204ea2a4c5491a992dce3ef80fb0b9e2eac5b98aad19de004a5b9c6d9086618823efc0fb0b9e1f7a5b5caa7179d151e7b285468fbf03ec5e488710fbe2dcc0b08b6b0109307e515919d0a2d2dce07d871f10e22dcc60f8c630b5a1cb43764c25893a47ea60fc5ad22962b9260bc4851fad0b1e16182c70c451f7e5b980fb011e48f426084c50c4218f43ef4c0393d62fee513912f13812fc651789f3225e27225f5c2790d1a19d25e6c4830da22ac25e2cebf13bd2ab6572807f155a188a5d5c03d007e189a23fc43308fd2e8600980110681151e5118a1513e6277c4e4854714812dce55285cf01f52d962148e0a846f188c11b81e124223d0a5aec58319f52a9638f90e7154a2d6634b874695cb189c4d28620955f18f421c8aaf15c92c8625f84bb0c412c5631184c30c4d2b9621c803d0c4d26a6329834913512b6e20a909094fb08948e94a7186122f324cfc2ef24652606153821892cb0064770492f80e2125c53e492185de2cfa365c601054e17f2359c45b02c22a2c901808488b7022c046893e82570d246ee40fb81f602cc2cc812b08b614e48f9852b085619444898bfe8ca30234544445b81f602cc2cc8c3a874f24c44b5899f14e90d0601f803b0a610b3e64f875081672a8c059424397f60dea10fc2ef1ed905061838fdc81e7034409240b3843e02cc0798141140a291c52589df255227220a0c0b3028203cc02680fb043e04ac2cd85970aee1d4495688fd11fe240448188a1102e215c68888950f16116c16786a911ea21d446e8dc51a3a102c12191f70a7214b426c81111c7e2b3400a89650e5e34ea121cf210b76135479e83e5157e487c22785b704863d9a0a0c0b3043e05041a091cc828302cc07980fb043e04ac2bb875111fa23fc40b8d110282116c36583a689b311c4237849909b90e9e10f812b0aee1d4447e8817016647dc07d80f311fe34440a089030f160b3c35493211f2a315c33e83a6859f276478e89c28283485c167834b0d6632b43548a7081e702cc10f80fb0a7a03cc0a08a05239a291c52589df246a0d1c97b901105ba08941bf8e2b0e76290440a88190b762e5c5ad88af1962184c12584d9081607b49069170828303cc07d853d0166087c09585770ea223f440b8651255a0d1c39d814108b74b1450041418ea2240c3c588fd1936205c45081411c56116a47aca1b248237120a0c9d913fe0b7462c83b701ee06cc296845f0281116e354887511ba2efc2dd845a91bb40444eb4875939a33a44fe465181e602cc32392f70b92203c38f81dd13020852079c0fb0a7a02cc10f80f3239a0d1c39d86590683172413440f38166087c095857701f603cc32c834107870d1c3f643418ea223f440b91f711420b3c49783e501b24b846218af681e7087c07d853d01e60d1c47a873a81e7087c059812b0aee1d4447e881723ee240444a805101f6485c29e80f30d1e12e43978740859f0d6c50e40f389aa16dc0d981430282042c079818b1e2d02ce10f812b0aee03ec059853916f6097c94493170ea223f4481881719361e2c16783411a610b3e10f80fb016614e45bd825f262e194c0958577059d0d0662483410d662efc2058cdb0a590b3e1678750868326ec4f28fe513ed0b3e40781ed1e2e0dfc62488fd1206202c3c583131c2a26d212fc65325c902ce10f812b0aee02cc3288db1009e38dc120825f1c5634ec1a2872d047e07b41678a471446292c4e48a15148216ec0df84d5157e49242db42cf87860b3c50e8a1f137649143548755037e380a167c2cf148628443a885bb17890b3e18682cf10ea1d441a08a0e90eb199c5b2889c8ccf16ec55e85e70cfa0f5c96a42cf859e270a1e1ca3b238628f41e189c0821f19241a2810e8ca3087c6d880b3025638dc12080fb0b3615dc12f8b190ca228145238a23128225ec4d78a4b1392285452081bf05ee0f9426a85bb0b6e224444c88a1102e215c3c585e3067630b41d983b70cfe03f420983851c8d19463288a1f1376491488a46518ca21d445218a0f0682270a328c651147a269c49c8a11138a1d442dd81bf07ca23f44808903114222543c58abf0bc6) (ReplayFast.packedGroup 6 0x1fec530874102ce1d5c67d920b007108262cf859d0b9e1b3c1ae8b8512e2114c28341ef90da057c52f8c5f0abe158423e8493195e2fdc8c1924f1ff6143403980c3199607bc913929f010a36d42eb8303041209dc1188441047a07ac23682571f66088a0f7cce902c207bc8b74ccb8116244c0b24caf90da21640af4beb8c96432a436c59902be33a4282850d0a820174902847d10da460c530822290db030c4368b13940628b457dc661138d222605c870090db1c8c4768b9325824a144da928713cd017602e8c6290b32c4c80541efa27607bc46b45498b8e1c7a283c2bb10d90f161118e971d550e4631f82350a92174c311434d88520f5217fcd810e8d0aee2e885d3010d082e2a08506830318fc132415f82be1afc0c08391195e08c410585c90d0e0bfc76f86750bfe1c3415d809e84170e440af86bf17d60d320afcce9078a32bc0c083910462222442c8c5f0abe158423e815502be01cc5aa820b11bd21660c08ce9078a291451f85bb111202345098a4909aa32bc50183910abe350c8fe8a2d24a210544f882f110b21a9c3318a631a0222ac4588b9d15be14343a3844701860dfc975485987222162444c181072232bc1188888869b32bc1a64a8992261a3657d8a8922dd136e4fa89fd1a0227e21e2c391030233a46a086bf23e2136c5f5868d0b921a1c17f83c51bf217fc33a923b0ac2487404f4beb98be157c2b0847d02aa1a848ff468d9a82136c1a6c3910699136e0c08ce923e20e4435f90e715f601c43468beb09b61c3438e82a1053e0b943b18cbf199535066a08caf072206041188e2b21c222222b3c15f0acd35263ec8c8895f71b542418ab115f5350e62f85610876069457e42b189aa487c79e85bb11523c8430782b10f36104c3d34d41995e06041c882310ac2157c444847d02aa43840af807314c2175c3a3820b06fe0a84152900d0e3e143428282ed03c603b4099870f04ce4222657c39117af439c5b6c697247d2b4e24684469113489c8fe83ff24ae203a21fc26f06ad0e4694c8ce90b3206042ce843f0aee0e4449e89ab142635ac5228a2d1492244c36b841509aa258422383d71111258620a8853158229fc2f48be91ffe147c355925c911314342828951240a153423e80dd01ce021c530921287230e4476287410e8a29840c2818b1ffa15921c8ce3719d216640c0859f0b3a15dc27b874b0aa21d5c02e839124a20f5c4b0900d1112481484e854d0e4623944718b9714ca2b4c5068be70cce19f40f686730e3a2a3c8fb4ad38e4623ac60c929511da22544728b9715a624a44b1913b1456289c15684d50b762f9c333926b088e16dc149841317ad2b4e39188eb18324a545698d40911325bc4d18a0f1452290c04982ad111125867ca93209113135439188eb11da344460c8895088e3f842db841103721e0444488c50aea1aec7f8439180ba167c2ce85990aee06046748b6d08fa0e442a685050a1225842e48f171f2a062c46c439199d206042bb85990b3a167c3ab805d16da11f42428119195e0e441eb900d0b923c5c3478f950bfe0dfc0f68d4314d6278a1c8c50d01ba039c53080731e660e42657c4f713da27fc65783d725092db684e854d09ee481428683d7023232bc6a48a1112b6263c50489e313ea22d4391838105e20ab44718b6d1f4a29fc0be8f9701ae1ecc3d386ab083a17a26a4c4f7240a14341eb8119195e350e39188eb18324a54477878b11c629944728b9d18922bac6a08a2b13f2279c61184d51e720e049154d418e46238c53f88eb115e306420a8d871ffe2fa422385e90162041c38a84a71bbd32be4b789a3141e28a452189ed13fe024c26a83810e4e0bc41568b6d1f4a23ac471817d183229fc2238f9708223c1a02ec7570eb6167c4898ea7028233d4380871f00ba350434a86772236159249fc60d088d082e2e6820b0bfd23665aa80730e8e0a942ff46018372391a1c8c89b250a236215ad1330e4506060c083910b320ad46da85cf14be158494f81a71f2a2ab215ac1810b320ad41c8c6cf0b9e16641b28caf15223d1a1a6d1fd244d06060c0893f069a36d462f86cf0b9e297c94f84391f2a18821a6ca810d9e173c49f859d0b3e180470d843906ba3e5405c850c830324fc0c082b5a3fa4a7c6da41818d9e173c49f8ce90b3a167c5c282b50d920d340c08390869b1b3c2e7834d090a10e45ef807f0586429437e8674869b173c3628e27058a429215ac59d0b3e173c3678b85127e33a415a8daf15c90ad621c83cb056a14120c0c051002e17445e78e1f240a15941e5850702ca45d4928834d0a9a060409c46018b3a167c2fb85c70c020fdc1c842b58a460f2c1e882b4970b16742cf80808533038c14c4ab3860e1c02365cc5513c518062cf859d19d2171c365860107222b94928821519ea2acc11a8e9e956b0b7455a88cb18aa284c84389e2956b22845c285e50e4e07ec4f8493f95021b3c2e7814112260c2457d897119ea24fa1c8c59d0b3e2ad2185c0b906150a661808f1907220a641bd4d33837e2702686c7691d3933f62a1850499f741bc26c4cf58b3a167c0094ce98eca32aa57dc59d0daa120c65785670baa49ba0e0c1c1030e14220e5c1cb15f5336e93b8560934b21fc7428d6492db005c00c830b1c491f764b689a50fb926b68d483a500fe26b266cc0dd0a15335629f8b7a995b))) (q (ReplayFast.packedGroup 6 0x1d1c33b837f04de0d5246acf3b006e31249578a4313da041c4a1833890bf00f42bb8599055a244c02c872311c629fc47688951cb21fec477878b14ca23ac4578c1911ca2e745cb8c1f1e4e28a44948963144e0bdc808833b0672183c2b98c2d210208ac41488d4855f17a416382ae88cf1a3c5d342af925600f42bb8599055a244c02c872311c629fc47688951cb21fec5328467127228ac521841d08360aba233c037007a15dc2cc82ad1226016439188e314fe23b444a8e590ff623bc3c58a6511d622bc68888e5173a2e5c36b8467145224a42b982f7202231ec19d90810456182c30684531052279c1348a27257e19f4443482994120bdc4948381198e0c5479c885f014e20a43258a2688cf00dc01e85770b320ab448980590e46238c53f88ed112a39643fd8a6511ca2c745b092af0e4623b444a85770ae6238c53f8f3b11ca2c745b0803711de1e2c53288eb1a222e7436b82ad05ee31ec0828107128627b495f85710cfa118c23384cd095e419a4a1c0370702427c7f4801d18623d62495c03d0aee1664156891300b21c8c4718a7f11da225472c87fb11de1e2c53288eb115e23945ce8b97183e3c9c514892912c60bdc8088c7b067615cc115885b13ce09a451385bb0c1e235661a8887957a2f9c80e848d2281216e17b8381198e0c5479c909f014e3d643b786ab0c1d1fee8cd891d13fe27e428b851b020a041c4c485c305f23dea2f4c9130b3200f41638059055a15dc50b8a1f143a0d764fb895f1326249417b872b11c6299453f8c7b067608ac0828107131217a428b86ab09da4aaa163d299058e292401e8a210b3228b427189131406173c36b857706ba231c41788530ae61fec4ee8ff508161f023fdc91314061b5c15684588f83173c61282351d3e18fc51f8c2d142511664bb893d05ba3fa475f8c2113e20e0c95f877b1aa90d7653f8a65145a145c20587fa858f1c8c163803d0b32244c2bb88e314ca29fc1ae8c1f08162f7c10d865086bb166436b8913055a216c4fc85730b32258c49488ef0f16238c53288eb183234442e7859d18f6086c5ef862306ba102c5138c2d141218fc22c860113a61f0416e8ebf0cfa1bc4436cc2107061dea42dc8e314fe173c2bb8f2708162f7c10d871f05da29a2163c03d143e00f448989f70e46238c53287fb08160b1a3fdcf6317bd0b1e01e891313ee166450b895f132624942e786d70aee15443fd82c70cea19f4347832914351fee36b891311c6299401e89f70b32285c4af8993124a173c2ce85770aa231ec10d8bdf06ba286c194867d005a4afc21c863f0a0d0d763478cc1005a10e2194c8e314fe145c27687150a3e23b444a8a6511d634444728b970bc60d74246884906520fa2300ca2d13ce3a944e94507944227dc50d89e51d4a2742229c57309aa15c479e841308a5119e271872311c629fc28d8105020e32047e18f2714ae1eac3da884f01aa10845798b2e88cb1c6482541f38836041c0828b8713121a040f98c6a88c713542088c5508a718042db435d85ee041419c90fd000d0ca67f08c550aea0b6c443423d83da08fa104c63f1e9507be9228a1e82d3022c0478db50b9e2ab201ed2990079057e133821b16bd04560258c98817f0e8c3b1405d9256261a01ec15f03de0fe401e805d022a005487080be822b00f40af81ef07f216642ce859f00ba0c14071800f0dae3ef408a80c10aba05640398e5105520a9c66240bf81c6057c1118e971f7a070c42d8a6080bb00f40af81ef07f20fbc1118e2b128500f602e803d002a057c0f783fd07ae33a42b090e11c523ef46a580bf016e2a04284853308ca05a202ec59d007a167c00786d7122616642bb801503de057c6748fbd00ba08f462483fd07ae1c9c10488e50cfa2e743a3816706fe05a4194846520050ca6477878b11da22544f78329136909ee61789b682d30d3c0b4823d93e2280c516930d138d05a6104867d0e8e0dfc773823f211209ec8b4405d82be173c54080b90a1211442318620807b00f47098ce902be07bc1fe803d00ba0fe41f783d70ac208f40b08155010a0694118807314c2175c3a38c4906fe0a84152871f03c605a47e2834f0a12099429992d9211245a4912827b8e4623944718b9d14ca356c601908103f64bbc4d94169846215842a085dd02d214ac0618cfb1f4a012c233423d807a15840f7805d02be0fe41fe83d719d205943fd818519b61d1c33e8533041227c451f886d1489082639188e511c62e5c5328c0317ce28a44e1912f13d905960398b6d02c901760af83f907de0ff46da85cf0d9e297c6668aad204a0d7201ecce90b32057c0f783ef04120ff42cf859d07ae017411e8507069e114c2848465007a1d5c36b87dd0e8a024c96c837f134900f61eb83fd08a61424232834f07f20fbc13d807314c21d1c905837f05420a9446a803d0036021c13189a488a7030c8478c6118a61d1c33e845284f70fbc1fe83d70a0611941a7827b13e228fc52288df241619f4436d131230109ee624872311c6299413d913b150e235a13dc72311c629944728b9d172e31240e1808704f6175c905867b0cfa15740c6837f10da07b460e908922d22fec15a922090db17ac18989ea8a0f33a42cc81ef047a01740af83fd07de08241eb816708c619f428480c318c2314c229c2b5162508f60af83ef0412167c2ce85990a82) (q (ReplayFast.packedGroup 6 0x57a15dcb0309260aec643846886531b5c3b182c506510f8e62f808686ab0bdc59c89d30b76258c4cb8929055a022c04785d72182482c736867d02da2f9c6358bf307ce40744148d490f3d0b8604782e1088105a606d83910dae244c0f582ad007a33bc2e7816905920b1462f862b1cda19d42838087081605b433e868f038e16cc217871f1c5615841768723028a2394410922d0e4623945ce8aeb11de1e2c4758c191a2220842fb83e31c861e0c3d2838106aa09c43fe85710f451e964f18c2d13d50f8e4c98a1b140e49144f28c5507c611345b38c0e8bef27dc4fe8c2d13e916ce156808f1252258c51589f908721c8c31f88eb11de274c688878b1d7e0b744368d52855f2adc10780728517161486f41eb81b60e440f580db122608c414582758116023c36b85c90d1e37e413a8e5d243a1582145c2af03d6144401e891300b2138c15685510e4623944718b1d14ca29fc5b08fc30516269c5218a0105ee0ce400281f30a2d0a2e01e851103d6244c02c872311de1e2c4758d110516026c04c901b186a1bc2145c551055a00f428881eb055e244c06d823100b217dc3d084e30e46238c53f8fc311ca2c745b08a6511da16cc2c285810f021eac43087a5000b1604955800505151e9658e8b6109c614444fe85bb0ae24af431282f9132226241ef87a48b670ab401e851103d60abc02c84e30e46238c53f8fc311ca2c745b08a650b651e86271872311c629fc7e188ef0f1629944758d1111ca2c744d189ff0ae20bdc97783390676270c10d8107020a0a2c28b868b099a10442578ed30dde283c4ec82d100960d0c135468b96c21e8452b45f78e46239458e8b6111de1e2c476889511c629fc5328b9d0b3217dc3458097130e303c4c5468b8b02161462484e30e46238c53f8fc311ca2c745b0851114ae1f0495e45f789c63f0c2888e590b67145c95787fa8b33312427189a313fe27b419c910307022a0c14589430a2d116606d8762855f036c15783918d9a2a7a157c03d122607ac06d823114420abc01e89f72642203c4f281ed21450b6639588eb11c622bc5328aa125550abe01e8a2103d6244c4fb80db04620abc2c08993055a257c2c287ab0f26287449285110116023c50d872311d6238c36b8c1914ca4c6c80892ef25560bdc19c835b008a0eec626821b0882281c02582bb0ec60afc16289ad23c2099c33d83430d2e077c10c42bb89264552157c91303d600f450e8a210a220ab415780db168107ce20d841d08ca2a6428d41eb8db6036c67782c906ca16640f982c51a56116416c8a031492141c2c08585055a25dc4d587ab0f26295c04785110db60b242ce8a3f127a0b1404582bb010e17dc221839113ba0b740f5883111920edc0bb85b320261aea0f5c2dd12ee24f45ce857112aa1e844f8883306062f1c40b81eb25de07b434547c191de1e2c2b887a085b316042c2808f0a221b6c164859d055a154416c80a505151e861ec86ba851716042c284e30e4e239447188ef163a208453f878b16c23f0c1ec8e430f42295c3d387d1029e0a2c17b8e690f070e0c1d8828506a91aee7218e470f3a0e0c1d8428b8e4e23bc3c588eb1a2228044fe85711ee61e74145868118d50b6604785110db60b2430382ad01160aec043862b038e17dc20584430722320c3c182d88b3f0e0c3ce42d98e4623bc3c588e314ca23ac5ad803302020f64721807d14ae1eac3f38793008e167c63d822f05b23c422cfce43139a15c416c879c8b331744170862a88b307cc06d8cef0592167c2cc836514061b6c6958a4909c60ab428b887d1102344460c878b0ae6173c3e0845913b9167e39388e314fe166479345078b9e0ca68bc8e6c83e7144406d8cef058a0b2469586db06ca181c01e82ad011e1d2c2a88a211326257c4fb8a1f03e6005c2ce8a1b0e4e141c19488e511c616142c08b9714ca1eac03e8c7b0fc6230c87e822f0d76438a2cec5c721290ca64af8993124a1c9428383290b33102c5ef45078cfa3d6a0f9c5110db633bc16482bb0c560d94047803d0abe0f444708439072233042d4850681b700f42ce859f01b633d4031800f002200fc0f98bdf01f5157631785c715c907ce06d859d0b3e15740498d6b007a16742cf86930b3244ec0088cf5001e220c416857703e6006c39388e314fe3c9c20e841b11763ec439388e314ca35ba0f9ccf50b3e16740078011007a1a4c3918883105a166489d857711c629fc79d8f27083a106c532802f0ae64aac6b281f325261724347903f0e8e41b43ab92ba83e7041420e841b020e296c39188eb115e16ec2b881f30d5a334a2aec0db0ab917a60318bde8abb33d42cf859d08a7003c0088baa86bb1cb488940db807a036c07d835d0eca42921dac5cf0c7a30921aec03d01f6173c36b859f0b3a166416482c5155a2f7c33d863b18b50b1e27188e511c621a453f85c31e4e0ed479d42af942e0d7450f40dba5320b1c2f482af0b721c742e485d50bae021c01e85770b320ab448980590e46238c53f88ed112a39643fd88ef0f16299447588af1a2223944108b9d163a2e5c052885f006e036c51489291456289c2b982f720220cec19c9081045618342298f211052461444383bd0d0229b206dc037007a15dc2cc82ad1226016472c87fb014a1b5c2718b611e7603dc46a92af0aee488c17b80db018205142ae815914c2) (ReplayFast.packedGroup 6 0x3c5d04029a1ce1a5c13c8397072629bc0148af5068100a61d191bf00260d02002c0db005204b401480db007a001402c81290b9e36d48b781a70342317c3678a03145a00f45108b412362292423a847d025e09a411389f084d33a5c95f8a61031a030c0728afa844f0bdc2e78a2d09c60e042b98227150609a2097c12f147d09a61c08b9d06260c542e789ab12ee24f42b8895513ba07f40fa902f0f3643843b88fc9046630441e4422785ee205441883391fd2086c4ee8623216218aa0f0c6ad227d05a60f08238800b036c0148005025b1b5497a408193ca3f944dd4005800a00a44fc80db05ee02042e4872711ca238c5ce8a650672086c096823104d2203c4f3813783da301a096c6cf18be1672040c005144e036c0148129227600f45a08a2b0e4623ac68888e314ca23bc3c58081145208c44578c1913f20bdc0c78a1712c6265c49483392102317c220812d14120aec7eb412d985a0f94209860d1ef238d41584081968228ac4fc82f712c624a436785cf18be0ce410d862b0c4610e431f860113a63afc16e8221070609ac378867d257d001606d8029007a0afc3678231000a1724347807b901e2bb425c400581b62d0415f86cf00520b2409682310d4e154439188e5163a2d8409b82f709c6238c53f828b11de1e2c53288eb1a222e7419c8e4307b200145218a3b0ae20b3403d822702d20202166ca430f4216620b4cb6102d211e43408ed0826f138c39188e314fe0a2c53288eb115e262c4ff89fd026e2a846698a5b05f633ca164c03d0e4623ac45786cf0d4e24944c9895f13ee287450d8d910c1e107416c42bf88b200a40948ccd074904be347929d1f2a2cb2002c72311c629fc09b88e5163a2d845328c7b05b208b430680051e4d02fe62190b681032c745b089a313fe290c51d8b1d07b220842718571025e02042de83df07920b3420b8e4681030bdc19d81050ef209d43e8814f0f0500a6094868d0252036c52f808122760e8c01487632276116c0b09203154a02143378a708103036c04085c91549020605f86d50d4e0afc06d812901021c8c47288eb11c622bc53f82c907460bac04942c981b604a404082c90d660bae5508b1d16c2138c007801300224a4c09b828b110616ec3828cd285931acc04940bf81b602fc7da8762817f036c05f82bf02521c8c47187630592297c06d8e4509c604a453d85bb10760bbc170cfb11b1e1d1a164c0bf0102297c04942bf8252036c01e82bf0daa21043598692857f036c094803d017e297c34940819b6a1b3c2e783a30eba02042418bcd25620baa13ac79f0eee041419d426b82ee433a0f5c21106860cb209bc41d026d05a680d8b610dd61ba42458e4680cf00dc019806712c504de2c08f26825f0bdc2718df116fe1a2a096c0370066320c4b1412981b600f409480fb0db63562094c1eb026e28b436b8da70252172434791b6825307ac09b8a2d01b6244c501803d1442022c094812d0abe14a4726847d0a760ca44e38c091d2a088c4f8412d8252036c1c8813703d628b4524891314060bdc0b48231147e00f4205812d0a5603dc2af8493160611cc020812f13ba012c4e381bf187104be5229037044a20644578bba825b04a448980db026e07ac51683911492280c17b816904621b5c6d38c5f058a0afc164803d144214ec4e38e9513e238ac46f8329181219dc23e826b13ba47b481b4129826e28fc06d81eb145a0e44524891314060bdc0b48a450b7608c401e86d71b4e317c3ae808b011e358421d854f15fa04b40858129025e00ec4d6920b13ba19f434b873f1c3a2ad20b4ca3f007a1b5c6d382c50592280c510850717be0f8c205842f1c56284c2b089f1185a05141c08f9d10a9057e2e38cc8826f244c04780db07221b5c0b4823104ea057c6d382c9057e317c1aa8469026e290c51e872305ee2ce447288e313b62e5c532833b01ee2bf4295843b08ba115c29d826705c2467a09bc46901b6023c48986d702d208c413a815f1b4e0b2415f8c5f06aa04dc1f183291812478423e80db04621c8c4718a650b661c8c4718a6511ca2e7417b9011067603dc57e852b087609ac29d89d72326088c4e545b385ee0cec07b8afd0a5610ec135853b13b22e3c4e1413781b61b5c6d38c5f057e0b2411882750bae1c7c71582ed03ba1c9447288e311de2e74532878b026e1c944728b9d15d623bc3c588e314ca23ac4578e43055a023c8088c7b067600d407b8afd0a56102c21d885b08ba099c4e5413783ba0bb491091a10676443c13280f7026e14aa234c0db011e244c1c886d702d208c413a815f1b4e0b2415f8c5f06aa00f44ff89fd0e4616ec47288eb11da2e5c4578b9308d20f8c1948c0923c2124c23e8b030b66322c57e45b393fe08c4205843b0c2608944e6826b0a5611cc07b810b00823bac4db426b8a7611741358223069d11a64fe808b011e175c905867d18d62fcc38f8e2b03da310c4fa910f04ca012c1a74355807a08c450e89f714360bdc3938b3911ca238c4e88b9714ca0cec07b8afd0a5610ec29d845708ba09ac133834f05c307b4333415f81b6244c1c881eb0dae00f40b4823104ea285c51589f9144e28a439188e5172e2e7447588af11de1e2c17b88e314ca0cec19c835507c60b8459c89d3183216ec87582bf065230248f082bb1412135461683e5089e0654306804103da)))) (q (q (ReplayFast.packedGroup 6 0x167e1c2859e8e273414339470993f21b762c186dc8e0b1f2409146dd8ea223f440b8b7d1b951b1e02181bf0f86205c42b8123200e11347928fcf01f20ef473a4693911e19b65858b428ccf160c5da8ad91e4d187e7b2800508f116761bd8375034e441a23cc59d08f2285a30ccc7b23ca0cfa300ce171449169e4e489491409167623c8d9c88ab16342758bf4886f089c363855c849b0bbc12642ff908621243d3805f095e487a10cc751238223f2076c82f161620cc40b87511df60cea02dc45505fe4b9434987650a6a1cec02d8601009e2c6430c90d71ada4034359821904a60f2c21b840300de01c4076895d017216ac04582e90c3e099a129c52d0cce14a210cc2530432100c8938e04843301bc03880ed002a086222ac2ff0a6a435c1ff83f71ada203c107820700e603846ae442b840e203a02dc2ff25ca016c86b83fd0cd9016e02d90d6849b0e0479f8c0e80b70bfc972853516321a4c30c84550d1a2b2c21587651576102c02d85ab03520ea41fc83ef0a6a1424061824d20da16741bb424d957615dc3468acb08161b746248abb0352292c4f98a05049a0e042d390f90f0a20ca02dc5770d1a0fe43b285350a12166c0618fc500b6312436e8a4b13e628141c08f3f0b4d1b763a888fd1206326c3c586ed23421b744f58d1d13dd1bb650089fd177e27fa36ec75111fa202c6248ee480b71bb4836805b04860eb222ac2ff25ca14d458c868d07de186435d904d08aa1b740368d6d080e38fc04582e9221e3f7236ec6bb12ba14d407685088d7714d4333c1ad0ccd1a3629a868c85ff1a4c32486bb22b214d436e90d71ada039c06e8073093a0fcc6ae814105fd1b763b285350e0a14b4294810b021a01b45308be300da298472485ab097a40d436e470580e2409486b46dd92da481c6ae46bb8d76435a36dc57d14651aee31e86530cdb19b434546b39fb21422345c5350d151a4e29a88cd1de231b431e868d8a0a19b4345d03b157519b629a8667011a06b45ed904c8ccf38fc28446198c9e1dac7784601a18e2ba405a85088bef150c66c45ad8b5a306a2d9c67f19d916b655184430476290452588a11446215c43789af12f6250426a844f0b5a3d5c55f867f0d021c542b990b30a0116b643788a1135e25ec4a081fb03fa16b42f187150ae614042b890b28b5b202c4d789410cfa3c443a3879106fe2484022438990a629fc483424d87de1c7c88689f305da28141fe8a4107ae110c27b853f0b5a194c31d89df148e07ec11285bb15ee2ecc1268cbd114e011c40a88110f2232cc18983170f6a029c1c480d68b5b14fc1f7871f221a27cc1768a050e6a1dac52583810b4e20cc40590028b4f0e047f28bc5121a27222cec30915650936177889d114e29943f988111966093408e831685a70a2c08287770f56088416986b702ee1e7a22fc45f00a116668978813250d160631e87368a1f420c0748e9707f2143a2b3c5430ad2287a283ca231eca1402249c42907e211b21eac71d07a9122e2d380050b59009e002802688f313942718a2485eb0bd441c446983da4c042dc85e688c303ac284445d8aaa0d6222dcbef01d6443422bc3f70a190b0622c85fd011e0b0422b870888b317f4704871308af118476f4445844a2aa221cc4e51471105e0859123229618aa1f1c3490f890f661e487c501f50f26730834506920e963ef9316872f15a45114393944628bc3c690d71f2a1cea175ca0513e614441c082ea86ab27240df8101135e25ec4a092cd14960d5450292ef0cc2252440a881b102e030c2c08585172e2e4c4338833024614743e98f1d07661eac52b89df06fe05ec3c983450d76012419a8491088a07b410885eb14810d569668a4b139206fc1ca87df1d721d1c1aa8391068a1cc44ef85091e3a030c41987c3023d0e46180832f1f5203ac153807286ab0e5434a87468683045c7304329845e1f843f3877300fa13b42c084170a2d0bae5f889c9102e20cc70a42d98b921a3c25c82d90986186436e80f524350b662e486730cea0f4407a91d70c66180c8b5894683c7078c38e8b150c461b4c3318fd7002100ee294852d0b42168c05e803b17fe1b5c4a242cd8daa1b3c21d42bfa566397215dc041089d08ee511823b14810ac610985fe84d3004c5cd41298c66419206dcd0313f900f64348bd90671001601e8005022e04a406d80fb212e36d2097c63d18dd00a61e88438800b09a406d812d04d200a4002812901b645bc501803d144204bc57e8f01021a06ac24289c70576369a097ca03025e08c48b7803d14420ac499084b913e20b2474a89c68563280c205812f148a45bc5a08a49007a288451f85bb05621a9c30788b115be30b450982c9084e271c15dc2cd23450ac68b78ccd1b4d04be097916e84d300a454442278b8e18b4310407b941e3c344ec402994be036c094800500b2333406d8129000a00a41138231007a369c15d82690b9201ea134c0db000a369c094802900b209a47808b3b090a03dc1668727189230f2134c22701b600f40028da70d4e04a4014805908160ac421382c9059a1c9c47588ef115e1e2c15f8268859b47a4715866d0ace0d02164c10d21250afe15f91a119e216ec62091ac857f27f458389fe8563089c15842bb8cc6157a158c00501b604a46a1805884d328745de8a1a844f036c094800500b204be6668db480b3) (q (ReplayFast.packedGroup 6 0x77c0d3806f075a19ec047848685472f4415182bd17a10b8624e8504857b118453042a380220e54398869507210a264e18a4318d2283a134c5050a1212744ca41f386020e541a3832f01ca024a02cc301072a0162049ca6117a1016683d8dac803714d4217863b1a8e004e25b84d880230e543a2400f80b23dfc0088013001e00fc00d85e90125018e38c8b38803703fc8b7801b10fe31e46c780ff22de1cac4718a65003621fc0078013002240445e8889a80731a3c2e48fe280370044009800f007e018c00d9293005e024c07f916f0e4e181c01c80ff22de0b8439388ef0f1623b444a80110026003c14488e100b23dfc01f8bff22762b2c3ba8ac9116a15dc46b81bf1fca2f94134889a8073238c53282e11f7e08ac1168c2314fe01647bf80130022003c002899d110620b488181051312200a017c6330b8e189a00dc0ff22de17640088013001e01647bf8005133a0904441882d005e0af400d872311ca23ac4718b971a22299453f82e1061a0bbc01c87470cfa260413382a30af201a44018fbf21b6440c08290fd03e60ca2151c0110026003c14488e101fe00fc5ff806322762b2c56491da84cf0a8c17440398026004400782e105de03fc8b7830d057a006c39188ef0f16238c53f8a6511ca2e742ec803900c60dfc7738dcf062a0ec41d9831304ce098c06182d703ea0d3c0d980130022003c17780ff051223841208883007220b40178bff022a04ec32a85371f7e308c7f386072276041419442e181fe45bc008800f00261c8c477878b05122384380803917fe3ec4170837f1c2a235c1a180e90d0604e215ec05925323dfa134cd1f04d10a2615e805981fe45bc3918b0d0aee160c02c913a846f0d7c6c5828904e1066e112874f23a623f438b8f4c82cb033c2c68eca81ff066c45a80ff0022004c007803f007208dc26c8165000a26740088013001e066c45a853f10d908de0098011001e066c45a86471182194c43f81650eca0044007801301fe006c3a087451a7619f41bf90ad1f6105960cd88b50022003c00980ff00363dfc11b80930d52003c0088013033622d411b8165012508de31d8a8a82cb059489d8f7f0b06066c45a874d11fa22841e08c9b046d0f060b2913b01fe0044009800f007e00e438a84e309d6238444b853f09b2191c4608cb10a0908de0b2913b1542160c0cd8011001e004c441882d0e9a2c5c47e8b7d0a36164c45a8165227603fc0088013001e00fc01c85bb2526191c26c85451902235a0cdc16522760044007801301fe006c0cd8093046e1e847bf42378022003c00980ff0036066c04984d502ca122c89d8005133a241c43e8d110eca35643a086a72615066e008800f0026110c0b2819b116e173c557419b846e3dfc0b2913b0b06066a11bc01308a5066e0088013001e03fc00d8b230e9a0044007801301fe3b5c00d41658022003c00980ff003600fc0318c0b11c2059429c853d116a235c26a819b046e157431e88c110fe0f94792885317be01645858b491efd066e0088013001e302c470819b001e00445b942378022004c0078c0b033623820b2c0110026003c6ae40ff8026004400780ff181620e207fc0110026003c01f803901fe22d4326848b078214fc23783f9046e225c00785610a12060c0b242378026004400783c101fe22d43268039007e14fc23783fd21a63dfc89d8237168623f45be8ce511ae04fc3b58fa123dd0f0689d80110026003c07f88b511c210dc2a283c111ad10de0088013001e238401f803901fe22d432689b1086e066e07d819a846f03fc45a864d0022004c007803f0072018c11b883922761a7c46b85450e7a26a43838470907303fc45a864d0022004c007803f17fe2b1c29c80fb0a5e355c2d5469f8022004c007823711c20f067b582bd9efe00140cd42378022004c007803f007203fc45a864d0a7e434c60584711efe44ec2648583121a445446b40ff80260044007886f0d3e4a4c41c88d701fe2cd445b40ff90de20e446b8543001e00440098c0b227600fc34f9293086e024c20a8641046e3dfc11282bd254a311444d88b3103a3efc7d88a5107fe03fa15ec225082a004c008800f110620b401785b90e2a1c5c2e185c10672206440d868716b622bc43385ff0c2a147488081ed07820af241cc0110026003c4378c0b107244ea16ac2d50e2a41f234fc00f0022004c4378c0b22761a7c46b8839846e1b747bf469f8ed621bc2a18ba5012616ec0078011002621bc2a18d5d22762e94049841518da2dc443f8fb1044a311454b8fbe846f21bc0098011001e001411b8769133a302c049913b09d610543a2869f06fe3ec41778887118216ec41c88d718da21fc62281fb158520e641c8c28910f1da46bf486f8022004c00788e110de18d407d899d09ca4c4446080930b76193c43f876b1f424ba444d486f910e21bc4ce48878022004c007803f1dfe03ea437c0130022003c436c56911c1217e31a8efe90b701b413c8e6c90933e4418a484199ca20e6440881d150d149e29381ad15c9087616e81fb0ea20bbc65188fd21aa0874450880b107e0e2c1c68f09062e16f453948299e4a46cc42e48138b8e3acc3fdcdd90c4d1f8e38e8e731e322654334837a8fc3169c51747c1933600144d747a59a1231447c28d5c87130e2448d47a18d5234bc45647858b9e342a3c1cce51381) (ReplayFast.packedGroup 6 0x3b143b2872d00730c1434785c901ea00e481c8672860b14a429681ad1c6216ac25e867285b304441fa8aa3002a34ec3b2872d05b22fbc294852d060a430a088c3f50d1e2a8c7628bef0eca435c31785c907ee1a2c05e8c0b03ce044433c867501160eaa1fac25d101e0fd4215853517de20e60ee88890a1110ae2e4868f0bfa203c25c91d7002a3d1212ec64904ba0fd62e5868f101e17f41fa83cd10710976324842b00b612e424f805b154603ec3248da30a721724347880f0bfa097498083fb1a0a004a44fc1ed101d10ae2e4842a8fc7242c3b280b288571924438842b0109127e02d85c712e221c424f80851e0608cc56b449f92e2005402d86490b8e006421a8e1f096e171c3f1868f07ea227c497849e92e3171c324805b12e23acc25b84b892e3016c324842f097125a64f289f7070202045d18d5a92cb15a44fb495d860a452c3fd4945a14a34d44a1c1af00c2122a0ddc41515e22fa2048c04307ca2c945c98adf0a0206ec0489144925715f450c49219466139450e49139416139450348f19462139450d48e193aa13944e848df945e13ac51c48d7939e274c5f489d891ab13ac56d48c3943627dc4e88a1d1cf62792460c9f9137a279c75d875085a715ac169421f9462282c4ea89e9137e087c50c48b793d213944f240c18182021245ad1271a4522c63af81af0eb91b36007848b0d9a2aaa456ca0505e227ca44dc1af0ebd10e621c8a2288b328a42c68a32853f116414f85fe896f14e431d842f14ba131425b46cb85ba1b2a128c64304a1225e50089f51e1627323fdc7fb0c41221e5a18ec7201121be181886e90ff279c7328583000a27ca173c7651e61004e009852885974c045908ca68563102c1e18a2b068e3e7c8c785c716963acc31382b105960ba44098129042209b439f887e8583173410a429f85820a7c17346a586060c14042444585ba1112158c6a50561220e205802e8803171c770873706963d2440984010866471a43fc133066921be18083051afa0f34042486d8b921a1c76048398b921a6c980482d9c1a3c323f1c62f0d3612e23f0c63d25c90c2618480848fbb00642e98eb48be717cc286420f940a26142e487dd01c317f42ff83ff07ee083c1038073010a038428447dd8bb23af2361cca7097e19d2360ca410b9205045f78309010a0fdc75e85fc87a72c543138eb5238e259217ac6c10d86003a015c72711ca2e7458e80d10d020bd459783d30e3200aa17ac0d1122e178417a831b02fe4282251c6ab09461ba21eec77307ba1e723bac2f720d631ea30dc675097e19e224bc6750cf6125c24345998c361d421e4c3c909b3136451143c9945e02cc50a8a4b09aa0d242a1873b025629042828a470b7610541eb844710aa214c5cb8a7f1962200c51c43a5999e125446c900c8167194c1d28a230a7e1cec05989f3074a288c29f805b145e0d244e48509018616621d2c4f7079213dc05983a501f61f7c4ac9316874b13dc6d1861f1ca60e92059c0b319aa288a059c3451b4628bc27b84e30eea394c059895906a91dd61a28da3145e138c27b877509b10e9627b83a509b303ec72f44418a8a012c32991a51b7a005c599808d088213621d2c4f712b21dd42b483a514711dd64ac8da3002a1f821d6c37b06ea069c1d6476b8d5235e2383c81510f225a4825470187460e84007469f8b46003a2fcc9e30bf2279a341c0e1010917a652389df202228122c9c5c11dd11576892808b0fb9149e1fe8bea833f067c0c644b78a5a149c29442138bfe17f410983ff00e506760ce800e88e3173c367829917bd05462e7808f0da22e62012c025126102260d78d68810f173c0078bcf213502160428089010e003a01fc6390d7a173c34486750ce611c4310823307a200fc0a8807110e2076a0a8c6390d12173c35e86750ce611c431082330d922c84007815104362934039885b14ce28120a8c3d1007e01bc03681511a0a076c4788561061237da256c1550ac900ae0bf802a893b272c1128b0488e3173c81e446193fe4bbc4e144538b9e35ca21bd0d71ada1c7c80683c1a40a45f42b242bd85ee27e2153c21b23a50a8e5858a650ea2144c62c40cfa1562b64067417b83ea000c48b831302f63a6214cc1db0cf503be0198035196502ee31e81f6816b192c5e0409396b630646428dff089501868d4875f098a1d8202cc3ef0a0900561ca830100221d943b58059002a005c04986071a320af405a80e301760cbc4ba80610e5e1cc4038850b0532100c0ae8cfb011e0eb205acd19057a00440498607078201643b5876503e60c041ca843701de02d4121871f05460eb40468df722ca14ac29c84ac8547181c1538e8881270f04180871f01260a8c2e380df9aee2872049c059086e037c049443780b20054180839512ea0f1603883c481770af402c83c100221d941808395198a14d402d83a906d20eb41bd808f017633721f0c569142d0f0602c8017002a00443b283e0857b016400a8301072a2d8c05b8d4512e901660f98301072a2f441518059065e03bc1bd86690e3d0a9e1538e531cc20af450c8a1f1b761aa40b242bd9ed627044df89c51b8a16ec73e86a9066e0592153c9c3054e291a02cc0111a320a8c08b8bd10eca0c041ca834500b234e4037806d0fc61c7a153ca291ed6287202cc301072a0a9c1b482171b5a0dec2ce80590032))) (q (q (ReplayFast.packedGroup 6 0x26dc4fa89fd07ca2cbc06380c31c6a1b7c27b872311de1e2c390830d123a262c4ab85b90b7e16f42dd8fc913fe16cc7ab81ed04b20dfc74b848912460c0c8a042598e8e0cd419984090d4a10d41ea866304b11f9e4db84f723362cbc0638e35061a090448e898b04461d1c244837f0fce2afc8c281cd14a91f9e48e898b12ae3f243cd830385b609ea06dc72311ca2e5c2e789fd13ee27d406d8323060634ea191c5cf13fa27dc38a84e50e3e178c4fd86a50cfa00b2181cb2f01860c0c0f68f570cfa1c7c191874686070d0c547833506061a9439f8e97073611ec6be40db87ae0f9406d47df8a722dec026863b085e004a3e2ca010d5227343a687b3a366240a3d0c681071607f482d473d8e2a1c6445c46e58fce08ba362c6810cfe1b8c610817714e91b0616e8c2102ee09ac3d385b31aa517de0d691428beb1d943af45ef8b7606ea2d4d265170d0f2655183c888cb13b4232403b800a00ea251c5bb0945021e00c8086863f160c18f41278d9e049a1ecc00507b1114e35e845282c71b3c64a40e3800a3a3a042c0e30109055e0ab808482bb057404240dd81ba0212078c163010902e605c8084817b02f404240b7816e0212052c0a50109005e00b80f082d7005c0b5458d938a26cc7f489b68acf379462b420f8d82083a290c009138911c64ea92331465066e0cd89ec8803393c29443ad97d2282a089ca9302250e966848e2501090e768f586c48533120c36882991629020e6128082861328144fa87a113f105660ac8084841f083c4f9430797de0b9e18383088107003c3688082853b13e42f1412b8a2215e41d69190824f173c14e84708217212c210400980120b9c2a18cfd021628d470792df0a86042c51a8e0f000a33f409580090a12298406e897d0749042e0858cfd0a8604ac508800914860e744838a2b0d161fb40938d6c873b2df447e8b430e22292a085c543073a292c08587652179042e1ce8a4b0aa233f482489ef0a8604ac50880091486276c32c83ff07ee17d42f784011036219c4838a2b0216357438f803b03ce0b3433a44018dca290a1ceccfd209204ac004874b13de0bbc5218401145613ac2c690ab073a23ec4ed86491cce28f2200c74b0d1603dc2be89a8875b001451a42a38a4223f2085c10b0d1617da130c2ef0b763bb2118c08b075907ce5fb80fa825700240958a2b04be276c13089ef196e0f0c0f987651402292c17b839d0aee15f41188a3484c304ac515825f061a09843b2921705de09843b28a4b00120a8c51a857d025628ac12f89db073b292c9178a428547151407d8505149e0fe48364261825628ac12f830d00123cc4151412b801209844f7812b05cf26c450f42b1801209844f7812b0a22467452189a712e624e43b28a4b23222c5c3a882ef1209098628881f304c228043b28a4b23221d4447e88170012290c48692c284c315145b8412b8a2204ac186800904c21cf4151cc6325b109861778009148614440958a3d0b7615143b28a4b232214242828a4f01860fe41bf906d062a280440382a325cd04ae2a28009148604ac17389db1496464411292370ea104fe7d783fd1d5a2d52004c5a914d24644004886b16161d44525400984c200241ce872d080228f409f8a1f13de2ebc0048a69149616a451582b10ccd10061ce85a904c204fc8ce8a1f14d246444f78baf1422292c515811912e624e41f285670a0228d42b987df14021d4447e8b7d1f2e03543d98fc91d410e762d48261027e467450f89ef175e28441a38b4b0f8a28f402883e50a02030c854806d05a70e7470e413f93de0d1c5d785a90a860f8c5a58051027d098618682d3147a09846eb862f14d2292c3ef91c925e612e2130c30d14d2292c2d4854307c60bbc51582610b8e18bc7c483d285a70b4c2d48a69143e46441f189db14961004536c37f149f150c473c509081b039c6fd440183f62dbc66342d385a60f9450884f7061a29a4525890d23921f7c52742d38b5228ac27184f7061a29a452589a712e624e4280817d019646442b88569146a1f7c50091c905e21d44486866711fa23ec508840d16fa20fc41088e71ee1002653485a9080228f45368349068e3d24508893912e6269c52589ef05de276c51591912392002451a84eb1cfa42ac4d485bd0b7e23f44818bc716fa1e2c88082d294db29a45258fa3143e16042b48a35001234ec8e44a698b521d942c089518b9e1b3c8528d35128a22c41d0819d091612f4558440195c646ec31785c71e62150c5a984011d9e0f4a2d4c8890b5121c631d8f61096e042c89145a98a7a21c41e185cf2092287c2b48a350b521c7c5e58d0923ce452c4a848718a7a292c3f091c91792173c438914b0a5214b42bb80f71351204e00c84351025297e31d842f175a189c35382a694a306bc55649b181f6293a400c0fb10022c241da800e935b26d436e89e687c7150c1f148018a7a043440044b7896e2eb24aec30312b926a6525821913dd26964ef8eb11429268e4fb8991936e3dac4fc43558c3e0d524c2c5771f2525d671b855e92e310d470f432b83160a94195839e8013045c00487450a8641b45b58c3a8b030d242c0492f99ce16da485c99f13a9066e30389cb13e63e040cd48898eca2ec2349c2ef21a90eae34985b6860b16ec73c42d98daa1b5c007411184ba2a8c2e4868f07ea18bc08880fb05b2) (ReplayFast.packedGroup 6 0x26dc36f80bf0482013400d870882a302fc04889f707c62ebc4e689e118920b7417f8151099a1abc6898ae082a302fc04889f707c6273416e891d1316255c0a883b7076216c41c5879d14ae08846514151906620bc40b8b0b06722d0c110815085ff02fc6108833102e0cec88180f7158e27e20ecc09113ee02fc26a832309b60bfc1f18543096e134405f844312f2173c26a89cd1aa619f435886a7123a262c4ab849f14ae27f43ce862f1696345c2ff8283068e076410a44b7817e02444fb82ff07c6273416e88990f1612da17fc4db012227dc19189b705fe0fb602d870885ff1354221891d1316255c4e689791aa6010c35884dd11322174268844d093e0bfc1f644dd80860b740df87c90fe61e2c0928bfd185e3da418884fe89b702444fb832309aa24744c58957119623444698857112a1e2c2688e47096e26dc0df85b70aee160c4fc90d7209a0f5c2058446896f02444fb854307620dfc473432388861abc1918979118e1abc2c38b508647161c26a80bf07c6016c4db89f9037e164466f4091817e24744c5895709ee15a42b8857313f62a8c0028a01140a0c8c4fa84d508ce27f4048889d114a2e5c4508895119212dc4fc84d1093e34f435781bf12f220044db44d18b1224ca24fc4d51c8e048437886b1093d12de53f84d50b06164479392750b6e118c35881b9093f1e9c2d944678c5e12e2191c0bf0b9e2a8c0028a05140213dc48e898b12ae0c8c4fe838913f2466c2c18467175e24344f0821d1399119e0028a05017e173c4c883898c7612da191c0bf0c76173c5518005140a280427b8f1708ce4c841bf8323093e24344d1432393c207b44e682dd0d250c26352871e817f02fc19142c18c8e2f0214cc3fd093613745e0860500e20b0205fc299017e27fc5518a0106123fbc4e6822513ea41244db804305aa06fc64289f90fe21c0c6b6430993fe0a644e68aa314022784184899f14090c263b28ec5017d0a6614c805b13f10a6614c8349136e02fc5518a010dba06fc502800513f613ac2bc892f09aa27d43b28adc853302fc32489ff129a27d41c48b4f13f20c243b48a050dba2fe44db84eb053227ea184c0bf0c922d3c4fc8389017e25343b2851114020c244ff43899b4a02fa18cc5cb01090a8666b8906817f0a843b280bf0646016c19182a1017e23344fa831913fe00144fd89f923ca13ac20a851d10fa22bc26d86a70eba250c3af40bf95462734150800513f60c8c4ff8a01017e27d432c87650e6a3bc42a189f9071226da05fc3230a7e13444db84fb16e2278462180bf0fd61d145ce907889f71d9415044d185421d94191853f0e72046469d834a880b08942f742a1954628144ff8a010d520a844fd832313fe21d414c833580b61c244db42a1940a15f44ff8a010d521d3447e8b7d102e0c8c15089b70f8a016c6e589f8854328044ff8a050d520a8443a432381f6398a18cc29913f60d2415087651f462592181c9f5120e27e2150ca05053227ec4ff8b4311fa2df4150825d13f2241c48689f4854327fc502829913f62a8c5a188fd1936280435489fd0dda2edc205821b0542016c4b242a1869227fc26d804b0a8a194c2378cfb011e449214cc0fb03f209662a18e0f0692293c2828509213a2984195839f02ce0a84407826d009640320fcd04901f5078e0fa873d20a105463d388850ae9031e25882b30f4d02464fd89f513fa24744c5815113c2024450181e31eae07f42b8913713fa27844fa81e31eae07f448e898b1e22031a0f1c9fd123a262c34085731e2216cc063c79103c502460a889e113ea27f41f2891d1316255c04880c70e2a1c6478284fb0bc616cc0bf8fa4818f27d439188eb183205444f089fd07ca24744ab8e35165e480406581f91e36178c7ab8fc903fa1e3c063804509a2113a0fcc9fd0cfe1a04063415193f613dc36f81510cfa00b420281f082a327ec4fa89fd07ca13dc36f85e317ce3d5c38a89ff03da07e400c802d1c4a121462f8697081205447eb848b086a0f520fcc6a509ee101469d89f513fa0f940f88a610e7e0ccc06180e5165e26dc5019197112d078e27b80fb0b9e27d44fe83e5123a255c4f081f90cfa1a5c78d85e3139a3f2431e83b50532359438f8fd703c6121405241f993c227d44fe83e5123a255c3a3837f03f2179c38a87171f92032c58f831883f30dfc4f084f701f6173c4fa84d5000a28144fe83e5123a262c4ab8c4303f60ed438f82ed014219d47a086a7008a3be426b40c793ea262c48e84d513f60014502879d0f221e6c4fe83e509ee1b7c4ab80910e463c1447588e3165e30645858a7f018e113c55f85e30cfa00b420281f113c207ec900804483e3088c96a847d12e9036e3528332818f16ec2de879b10963f246168ae1014e3dc421140938d0207e47ab409193fa27d42df8abf03e227340fa89e109ee0f942f1872311d622bc0e481cd012628145db89ff01b623bc3c5867d01221f9a049c00513f6139452a409189ee27d439188e3161627f41f2809109ca0c8c4fd89ff000a3c3c502409193ea26dc39188ef0f16238c53288eb115e23b439089fd07ca0c3448e898b12ae38d459780c7157e178c935867d0d02088c27f87a30fb6024c4ff809103fe07240e68cd3067a046c445409380e20c342e7809303fe071c6be871f08f61a92049c6df0482010c32f8092818f)) (q (ReplayFast.packedGroup 6 0x27cc00a8143139228544ef85c90d1e136422d82130cae18bc40d85e889b3119c26c4311828600e418683110a8e1aee73083f5822e119c07d431193be050c4e48a1500860fd4551868f14961aec0df885d0f921fcc3c5812517fa0c4476c46bb8286272450a8039145e277c35d8a4b09aa246c3628f248d77277c50a81431392010c01c8a2f0d761c6c47446c58d8e291a1faca1513be050c4e48a4103f60fd235dc40b082a217c523442b942a277c36589a487eb2a8c5258bfd0cae1fc20a1caa3028641244f989df0a8600e450a8a2f135e250452584d505ba0fd45238225082a067452085c90d1e10ac3018ba707ae394c4b084468a0f0fdc183442b93be0b740f68947049619d45e386a711963c321fac1432092150c2e780d9012217cc1e7c5090a0a039c130ca61079d050e51180390232285451789df135e25045518a4b09b20144520823b0ad228e408b8091239a0c342b8857302862e5c58e80930a0e1e7c3db80d5014e316440c88171a2220cc4d28c351e19050e50a89df135e25044bd8815106221544648c7b185a2694786822108221b12028c62f085500e602886bb0e12288c82489f30a7a277c5518a4b05ba050c523819d14823af41fa8be30071067611281fb04c2359a0a1c9df1546292c16e904913e60bbc29e820f03f6050c24e80908287173c29e8c6323ea050421a904d15921fec0d6872f038206740a1890f01ce2982384c4f70e12398201cc3f50c5e17243478aa300711c2608b80fb08ae473235dc6bb13be2a8c4e48a1514961354088823b10511c0e5f28a4a8d7714d4381904d0d7614b2381c9df13922854021840b142a272486b8d6d07ae030c225885d0f922f4a201c535209a14b40d68402841f2904317820e8dfb037428444bf8cea19e425f84868ddb1a9c3898620886f10dc37741318c8e0ff45a7813115891b2e32b88d08d8f0f5c2374365811e022c24583648d47356452885f48d3f13ac345ca0918d226f232bc043037e13545c98adf024a40cc792464d945e237c729892e898313046ac45f385ce1c7a2f7cebb168516362b48a1a8a43148451a8a2b13de236c672413b8a86070406e813a89bb27a442089b4896b07ec16e849d87024352239c62f102511be3178ea888af173c38f86a512ba121421a8bcb07a90cc635e867486330c6412185610aca12f4007431982c22a320c0c18106610a661fe86470a7e11cc23784b505310b5617385488303115c352411b8b9a0c62077c30117a22d5435180eb1e3217cc38f407195360c6a013c721069e1c9c47288e311de01c45ce8a650f16001460380d918f607b4587821b05a2476c0c0802704c901c64728b9d180e07b44718a6501de0d4c6248381062a2bac477878b0e420d3c6118c0f18f62c3c05381750236086c16889bf0b1a09948ed863f0c9646844e085bb1dde164c2728ea280cb01c4351806482cf059c4f885ef13d218142f789e91396059c4f883ed13da01344da82d50d4e15a44f2872911d6238c4778d1114ca29fc8088ce513c2279c345876709ba193429989eb0cae004c205849c8d171d743af83a106450b5611282d51d8a22a44f542d5936a1d9c16a464d8d1e3b142e487670cea251c005880f07fa19722f7c3ed13da059c4f889cb000a27cc11289b50e4e2ce447588e30e2e22bc5858a650ea2184c19f8577081603dc080853113cd0fb61f6816713e226d42f789e702022e7c03445ef82ce27c44da89cb0bde0b5230bc21b17bd13764da89ef130e24644f186cb092215b426e45ef87da059c4f885ef0c0b349c4f945ef8ece2ec21f6c9e902ce27c44e5800513e62c444da89e905aa1b7c39588e314ca2c2c00289f30c0e261c4a985cf0e3e0bb46f890ed16790b565c789ee82cf0d2c0b383ed13ce17bc16a89e90b9e1c7c06c8091022e0b9c29a843504a5164606c811701210b561a5816713960fb44f385ef13e616444da82d5154627ba16ac6af05aa278c303891912a62d0c26a86c711f917be00289e90bde14d464b45ef8eca1ce21f6c9b505aa278c2f780051a1a27a44f784eb0af20fb22f7c9b50dba27ca16ac63b0e761cdc29c89e70dba0b520b3c16701f6396a0b3c9cb13da0d2c2f781670a7e27ac39d87390c9a27bc71c82d58eca27ca0b3c9cb069617bc4f68225136a278c16a89e70a6a1414345873b0e7203dc32c86fd0ed2059c4f989e9254e2d0a2f7c9ed044a26d44a689e300860b544f385350a0a2d3c345864101ee27bc64291870fd116464da89cb154627bc3d9874e83371d2c0cd45758c2e10d418444039c7e4954201850a89f7062c1bc44db8d5a1eb225bc4eb224110de47b8d7887a70c8c65482c9001d0ae630982b90c1d0c8e2d0869e85ff150c5d2417d81b202420bcc1cd03fd05462ef90cc827f150c09f409181222a8c50040bf8a8644b2048c323140a05e40a8856b13f602444fb8c7507a61cfc52789b70d1e02fc2e7817d0dba27344fc82ff086d0f4e04889f7017e0c8c502817902a2173c24884890e8e088c1bf89e102fa273416e90ad121227f410d862f1fde0cd61fa83d282fb281405f83e3066905e605f816d0ada05e40bf817d13f6173c530871f005a0bb435289e11e7e0eca1f6c4d5037e24ba191c0bf012227dc3b287410e8a37f44a241d98a7e39c20a8c09113ee07644fa8151136e0bfc1f689cc85ff) (ReplayFast.packedGroup 6 0x26404a8833106a2f1c688824f0ea6406a130c099012e026c3a3867d048a1bc20dbcaa31356050e04c809701c31c940db88ee80bb03841208099012e050c02e8b5b106a0eda0a1c099012a050c10d824f16b620d47214143828626ac31d898f0c6a269c2e78095013609843f88bc715be232c226840b0c561a9c80d4261828626ac02a805700ea01dc03c805301c20e9c2e28261150218ec31a89a70d4a0bac60c88930e8a1d943968e590072083c24e42eb931e173c04a809b1f1a11342f0840b0c562f7c01c86a719a1098631d898f15020c941308f8d07ae0f94286899284c30dfc42e878b1635050e39288eb16b6038439082410132025402e824f0b8a086c0f681430e5223ac4718c1916162994175865f06820ccc1bf82608683173c18086a5131610a45ef89a1135d0bae2e7809501361af431b8fc10c5509863928b81163508ee1f7850a841f173c10741438b8a0384120805d00aa015c03a807700f2014c1d38a8102861a92107c4350c5614a42fb852c8287030c04a80970e5223944768b97163a2e4c092897f01d2264c0a1867d0bc21404272802d1335050e04c809b0df6263c31b83fb134d03863178631131e18b44d389ab0b9e026404a809b0e5223ac6888b5b1832171422781ed07ae364c30140d18072009a059c5cf1ef900e601c80d11546292c0a180e107c643a410789c900b617640df80b3142a13543268505201a1aca070c14301a200e411d8a410c921a3c2e480e0847708ec52381431546034401c82410bb216ec0598a1505d61414806855f0aca4274717815b1562098407842eb945e105452584d512f626bc51c88df1ca613644838d29037206fc43e86ad0d560faa11dc14300b600e20a1c0d100720f6473040d1954603442a189c9037e14fc50a8535149613540a18731195619320a1c3c900720ed4068853f142a292c26a85431392050c4f981bf0c7a013c27b878d0a6a449410d81010c9a32cc175881b16da439c44a823a828700e41e4863d01a2150c29a83b50b9e005438f834102850f260688543079215744f943c981a2150c4e481bf148e14fc50a84f70f1a14d455183c909b328e4729890719ae1c0a1e4c0d11a761cb429f8543009e13dc3c68e2b148e00549908a410b76281401c8345139208fc33092ef03da030c40a850d172e36aa11dc5770e05034601c80b30b22034429e85a7106628bc1868a15144600e4120894112f626bc55183c9149618f42e785691472045c50284d90e3e0e0411d914d1d6a303c10d8f39076215cc63d82db0ae220647b38e4718323e9a2d3ca150d7616b22c8c9f31cc200e407d81170c7a173c612871f06831a94043c4851fae021a068c9c9144603440df824d068228122aeca47139225044d784f70a6a14fc3c68a150a8a223c41781bf181e281455187030aee2f5c72944cf899e2b4a2a3c48505cd151620a810114ca29fc6598c29208e392c2f692968a4b16f4434450f8b76289a25fc977127a2962257c1ed1ab50cc62e78330895b1564434449d8b06265a241c00512cd0efe1df8f5e88b714fc6d0443987f21c3a215cfd70916157a1fdc72315fe1bc217ec5bf05fa20ea013cda907f628143b68a4d13e622b41c0842b14461c9c4728b9d062a030c21c85dd004d10e650a876d07f627cc52688ad0856288c5028a4b0e4e23945ce8ec514820e0418a80c311de1e2c79c88eb183234445cb89af12f6143426a83d7088e1d0433e8be722ae315c16b84af1a5910ae5028381149a1c9c4728b9d062a032c2158ec5148110ae5028a4d0e4e23945ce8f2b180e2e5c52589af128225ec3d0893b0ae21e6c7e490c487f71db463143938e3a0bb454a42bf831612b424280c0842b17245d382bf042a0b0641c871e842b14d463a85c90582150c0278ba7260211f424184f7000a1cc4396923924ae1c7c46c87471c5a0bb40ee80a100da19d410a86a70aba086c8e982eb07250d56078856524e20c62188c57d146907c64e292ef145506760f88bee813f191c04f819d05631724407868f128e17f436186788427191c5a3419d8b22027e323801526420054023c6470b92203c34793010bfa329c1fd83f1011e027c25f40398072011c32385c91fde06742ff8213002a48e4730421393be2a8c5258039008e191c16e85c9033a17fc0f685fd07f627cc34d8091115a12720cec68f008f2a8c01c82130a7e29041588a4713be011c4f98a4b05ba0672158c0390c76011c2e7871f01b202440a082e708521fea109c047068247320f9c42905cd011e02380390c762a040f8cb650d49011e520803913be26bc4a0897b148e16ec0f883010bd2089440c88171a222d6c45788330d6e184c65284af008e28bc0f98213139107ce2a2834716e2149415881e10d81011e20586a50776110c28885390cb614b420f81ad10a22b343cc8119068e011c2928c85149507c65208a470b7600e44ef822503e207cc4e480150bd2205c419821395463c7452541f38a7207cc28780150872084a0f8c9df148e089452085bb007207c40f988df002a084e3ba809083e328bc4ef8a47044a00e44e48101028603ec29f833f10362e4c7a99286828728bc72988df002a169a01cc31113e6050c4e48a15007228bc4ef8aa31496084c5208f931ca60d5450a89df149629047c985770856157c33e900d03e1084e5518a4b0622))))) (q (q (q (ReplayFast.packedGroup 6 0x6be60b81610ac20b9c0d781ad1fae05841bb906908fa480c15f80728d8f1ab461f46c581e21592361c17310751b0651691bd0af2001451b46bb8ab611dc2b682c08d6706f40dc8de105411a8e6d9851d88a22ef222cd28f0a39110601c8e530ea223f45be84791d12146c07b883f088248242b483ad875a28ca220c0090072110404f819b0c8e16ec22c444186921102230c461145108ee11d8a08853f2a1414f431d871a0c7234dc9e709d627a2342cddb1439143e2878a2889b7090487986a909b5198619a82a08caf0f9455f85e3052617c2326c2ff0541116623c893508b2287410e89d88c8f28ec4eb899f13d5190664485e68a8b23f438b8d8c82cb28a451989c30202059226dc2250e9a23f464d86110e2e474a029c0530a8912fe02984be806300c402984da893f00c4029849e818f014c01880c68c6b014c01886c08b3f014c2cf402b8062014c01545b380a616ca1eec05300620f720bdc05302f5185602987068c27014c0188d2c8bef00c402990a0865300c40298328843b014c018821c858f014c16345f180a64502232c05308c909d6018805304e909ae018826a88c7014c01884628bdb014c5b345e980a6412a2f0c0311895177602986f8824300c402981208b8b00c475145a980a616a226bc0530062135a2d6c0531d35169e02986848b23014c493455d8062014c723451f806245b228cc05300622b5227fc0530fdd136602980311679051e0188053028d13060188fc8893b014c7bc448380a613fa23bc0311de511be0188053124511460298988889700c4782444980a63c421fdc0310ef50fae01880531d010f66018877c800f00c400343c980621de21c4c0310ee50e1e01880531da90d060188776866b00c43b8432d8062014c52b431f8062014c3d542ff80a600c43d342eb8062014c3c0407d8062014c03e405f80a6017a160c0530f3d0a8e029879c8543014c3cd429f80621dba138c0531531096e0298a5a84771b744dc423799362df47258d01138105ce17b8a0282871cdc39c85390cb1020e31f85cf01050266352832c812b014c018882105ee1d3c3a88c591c3243bc2588e8100fa02b43fe823680f343dc2954067844208b44ec403784e200d61ab835f02e63eb2019c6a50a8203a411d40318062050c4bb4031806229fc04c803712c500c63df806712b602644b1807912de00d4019803112962ebc4a982ef067a206c4338037806600dc28f80690b060a82018c03100663baa033c09912c602544bd8067088600cc01b8583070e3a4a04ac067088602644b18033006e00144b384eb0af2146404a887c80cf019c04c896300f225bc0188033006e25cc14f897b000a1da44b382ff09d615e44a5851904b6220214fc09912c600cc01b831e80cf02644b18031006e257c033829f12d5019e0338aa312e5019e03c896f0132258c4af8031006e1354033844907ae1a3c23742a1890625ea14fc3e50896019e4298a7f00cd096e3e48eea813301e44b78035006200cc55189730b9e1c7c17680990fc2253c6428b9506790266551897300f225bc2e78389006200cc4a581bf1d261c1442e409598323a4a03cc07912c6026404a8035006e0a8c2dc85bb12d61a3c15086150d4e0b044bd86a912e61904436870b0e6e1cd412d829e85831d7c3ae91b706450a8e93282a19166207401a8033067d02664bb8723006a00cc01b8098828700d401980f3966e0cfa04dcad11909025601a8033006e025404cc8eb11c622bc532833d0e2e184a04bc533177102567cd8035006e2a8c3b2897312f61aa46c2407980f225dc04b8aa312e602544b384eb0a2200cc01b876512f6394c151876a812f02544b384eb006a00cc01b8ec512d616ec83f407980f20256002897b1c2200144bd8583006600dc28f40678a22019a03cc96709d62e7c7e1407787460ddc0a98dfa80eb28d45518a3680bb218423b405791e6260433a40558c7a173c367862109821a8a00fc053003e00c453a4053812a050c4d5805d1306025c029899b195601544bf81f9149e150c12c906d0e7e14241e785f101b9015604c899700a61b743e04053812e02644cb807500ee015403c805300ae025445e8143135601744c1809b135e1d94466898f05420f2204dc14313562a8c4d38099132e01d403b805500f2014c02b8095058222f204cc095028626ac02e898300b60cd204bc09502860cd44d5409585d601744c181431356026403c807700ea015c04b805300aa025407989930136265c12e8da3074e263c1f28f8d19c60eda04dc09701360d047018bb481e70bac02e8983028626ac1f1805b12fe1b744cb409580ba260c0a189ab0132025404b83450692261c4bf82ef076e20cc3e18817150e265c02d80f313250bae02e8983028626ac31e8097013626bc3e087650b0225fc1758ef1132e0d04275892e81b714341ff83f71d2e036a1e4c5791cb10d062bc85830f810cd607d82eb13350c96354882c85d715a44c942cb9fde027a160c6a90132026c21b405d9c8620cc5e3807500ee015403c805300ae017493488bc84c3203c34785fd2602125411141b79d8a1a3c40785cf0eca09841588947036e29bc160809f00a109862e7868f0bfa203c00a9321059506de347880f0b9e251c33a86d30eb2173c34785fd0c4e114419a405d836e269c02e8b1b06fe098202ec05d0b9e) (q (ReplayFast.packedGroup 6 0x238c5858b770ea223ac4578d3f01e62ce4031831f0e2e0bec3de928f0a2a0422079c22501e516a6824859181f6037a2c2c2ef11ca2e7418a88ef0f16238c532909f1846385416080a71fd5151e59490b50ea1151600280de89af1b5c1914473852a40747b7421f87fe0fdc1fe80050d1e172438f821f007500a6590802884cf015c339826704d911c63b4806111361b32207c729144d0eae0548171029909360a787cd0659047649583aa818b325c1a98c49023a3e2c062411d8ad226ea062c3810ada0d4c624840f12d2281c50f8a1b037e07f470a85bb049a082441988310ad6031408e80fd10ae326c2c98e3b0b51103e2728b3f100e330c73c43d98d4e21ca110c6b10442474a035c06b18b10b0e1f485e68413303c5c48c5882d30cb407b8c33054501361618168803710bc3b4904d22a6006c3ab82090099034e06580d30cc10eb61658a2886330b2c4e9431187b21b9210ac68f04290b2e2c185790072001400942b191ca238c2c98a650bd10916122831084af37ec0ad90710a8e0c62122c6a90db5087e682843b098619ca0d6c4311b3d04c63538bbc80eb07ec59340519d5e004e03a87650e8a2a8c51a801313aa0b740288a3106fe04c433e86951d2e27a40fd905c826330dc03ac72100ea004c01c81310b9e06b450c821f106620bc40b8b0b176a1d44512857721ae35b439d904d07963904048421f8026275416e81ad14323c741d88a6d137d06b601c801313aa01445188721125a01d42b981ad043e3c7475f89bf06fe0d1c3a38dfb0d2e039470e421f85ba087441a882f1a222c2c3a8901915c216bc17f85b31aa508766f78ec7184106b60288a310e4201d400989d5125a27a40fd813105ba1a4c1bf85cf0e8e06b433e821d0b6216bc37941ad802627544f48051146207ec17784f708f21cf452f8f2f0a7a087a029c38d07f5004e1658039048a282c48689bf056218f4551805314323dac51285391b4610bc29680130a5206b412b85ab098a447a165c245141624344df82b10c7a014c2078a18848b0ac402a82b10c7a0b2c97289bf037e00e4390807500a628642b8857300a228c449683ad0b0e16242ae8245093d0eb601c82b10c7a0b2c97289bf037e014c50c872100ea13540288a310b6e224444785cf10ae2c2c6168dc10ea90b2e01c805314321c8403a84d500a228c42b88573056218f44968a2508f2394c2e782cb111e231c268902d093d0b2e5858a7f0eaa370479342b1875a28cc0298a190562282c48689bf0596103e3a587650fc631bc51290f513d10b2e390807500721aa4451872100ea00e40298a19141624344df80511462090449682cb13d20d146d1875885971aa42c8910911fa135c2d7875085631c8403a8053143215c42b983ad00a228c451985bb048224b426a82b10eca00e495a86a9144a1bfc972867d0d0216cc4df874709ae0dfc450880b10ae326c55f8c2d176e072420782ca875b1c8403a8051146228cc2dd805314320904496865314160f9426a85730ae20ac43b280390d521bfc33e86810b661d1c26b82c106fe2284405885719361e4c55f8c2d089e2edc0e4840f008a0b2e32b904506690ac639080511462014c50c83e500ea16ec26a8d3b18c627a43a0874501220bc433e837f22e62f9c51288a7217e204459f89be80a7014c4df891f0c9e28d41f18a3306920ac40288a31059600e495a805b14490b2e02989bf027f1d946364123808a1e4c18f4053827e34ec02889e9146204fc4668a0b059628cc08c8aa3146a1a3451281bf09aa16ec08c892d1c2e014c44e888f105e1efc884926b175216dc3e98c330246161400f42cb827e18f47788a250dba0b2a09fc05b144a1b7409f42cb80aa00e2158c7211416358c6d04299993a1d3a028cec500a204fe3b28038826328cc35489d5044a11c42a2874e80a304c402886490422203a028c131027e28945da89030f161c8403a89d51e3a26fc97b904914160144416413f82621c8403a874b04ba275409f8a0b105a0144824811080a31c8403a86a900a228ca09fc25d059504c639080750e9627a409f825d13aa027c14c899f1465027e12e8131013d0a662e3813f04ba0a644ea89e90e4201d45058f0d0e3e234c3c58fe9012211cc17342998e4201d43548a330c5e0ac209fc3ad1466171c317813f0d4e37e434786ec827f0eb4519874b1ca628944f4813f05320f8c23c82ef0eaa2d7447e840b102e303401742998dba26fa09fc3ad14661d2c7298aa30e4201d44ea874d11fe34447868a0b013e0a6409f804c875b27a4390807512161c8403a86a90c0e1d2c7298a250dba1d544df88fd25e62cd45be847907591d6636e8a248ea732b45f4448b811e022c24544598e322b0453f84588ac715dc2b18e528e771d4477d8c588adf15bc2d5413180b62a8c14c813100991ce62d0852a8e6f1684654470b844a1c2a39ac0850a111cbe7078a60825704ac5154437811e1c7c4158b1484d74bbc30c8911137e26cc10d82211d7e0b7431183830d4e09ac21b47298f0628c238dc48b001e478c3b0413182620a62389c5d10699167e2cf832c8e1732845a1423384661f720c0c21121d20d1468185030301019631980648e130cac30147079686277a321c6431f1d1c163a889f28e07039c0c646fb835a2b3237cc3b7051a120a365c1b90ab90afe4f48dad13f5) (ReplayFast.packedGroup 6 0x38c519871f0f0a1c9c35289fb11c6299463d833b0436451c5ef860107961ea2024c02b00ca0bb417c82f705f627ec4f48395002628dc39288ef0f1623b45c988e5172e24b40f28c6b0bc607b480e84fd197e030c0748241137e07fc0df81250faa1f6c19a879707b60122032c013146e28e401589e9117628d449680650cfa053c0588bd113f502c633e872511ca21a4477878b11c629944108b9718f6316405880c10bce0efc83981518cfe1a040de86b30b660d7c0e8833481831c944718a6518b202c407b8c7b11de1e2c476889511ca208427b81ed039203041dd833502e216cc0a881bd0fa50306352808506663d740604171800e1eba0a8c0b109da17840838513071216cc19684cd1fbd01960098a37147200ac4f488bb146a1c94472886911de1e2c4718a6511d634445cb84f7125a436c63585e303da0efc03289fb18b240740e580b1066a1f5442181ff22be034e24683e880cb004c51b88bb146a1c944768b9311d622bc68884f7060213f406180e9137e06fc0cb9287023e02c438f84f50b9e0cb42518a32805728e40098a37125a05c44fd802b14660bbc0328d1f146a034c3928a1911c605440ba883a82a3004c51b872511ca2e745cb87a111da22545c988e314ca23ac6888a3914660bbc0b889fb0b7217cc0a890db032a0f2c13fcff317bd06561778013146e24b4286870f01860dfc1c68dfb01ce26fc0df819707f6419c2db84b10c2505d60098a3702e227ec1778d1f146a24b40698a190e2a05440098a370e4a23945cb85e307ae23ac68882ef11c6299486d8b9d0f4223b444a8b93125a143438780c306fe0e346fd80e7137e06fc092819702ea0fec25285b682a319f42e786cf150219d4081c3670e8d034e39388e5172e2e746c487a10206078c069844b0b65040e39388e5173a36245cb87a103c6034c38a84e90bee178a069c1e3173a21a42b885bd02a2034c597406580ca1a3c51840c98e8e0dfc387406594720c340b889fb005628cc51885c70d9e058c487867504fe459c25d8d05194e01946fc402b802628dc0b889fb147224b40158d1f146a1c9447288eb11c623bc5ce8d1114ca1e2c36380c907420e8c18e899d09420bbc6118fbf213e03dc1158103032a21a42328a25229e0b9c1638bef14610b1e5cb85e3077e0b1a0cac5c10c120cd437484d30541040e39288e30162040c41d83fb0c12419a064ca39002628dc0b889fb00561c944728b97125a0cfc57a80c9032a0e2c1c68c710d1e1a5434b8a310b76178c2f283d7061e21a41df82c709de13a40528a25143217540d68a91133a143413e899506f10b1e2dd85e503ea178c19a848d0541065617780c9002628dc39288e5172e3e940ca83551432032c28c8a310d1e0b1a1aac013146e3c5c3878a3107ae2f9a0cac16d1bf503260098a3702e227ec68f8a350e4a23ac68886c7115e24b435386d505b21ba43758195031e01dc26984cd0aba0eec19682ed071a3e940648db307110cfe51c8013146e05c44fd8d1f146a00ac39288eb1a221b1c45788e5173a2e5c496837f20da122419f86a705b231dc62b86e90dd6063c26682db0aba0cb43eb884514d60bbc6d982011b1216ec2f183bf07d10cfe0098a3702e227ec432839906fe1c944728b97067e16e42e485d5146202942f183d706aa4a4450c43558ae6146219fc17113f60a4e5c88a76805700ac5058fdb002628dc3928c4705de004c51b817113f641b424488e5173a24b4189829308722862149c29311ca2e744718d890542169c2dd81f5067d0b1e0b889fb17c2004c51b817113f609f439288e314ca24b43b18577064614541638a24867f112c41d402b9fb60cfc248802a867f004c3a18a368057004c51b817113f628e4496833f0056347c51a402b8e4e23945ce802b131a169a19fc013146e1c9c4728b9d125a263402fc05f0efd065657a82e706ee0dd40ae827d133900ae1f285bb0e4613540ca82b511d607ec0fe8c19089e00ac224915a841b29fc5328a87067e1c5c38c82f905f61164116828b08a1053e2eb80190be6053c4fd41b58d1e083411183ff0015053e715814e832f06d407e811e829f05c44f4401d87020bbc47288e3173a20845328d89184631ec18a801d06b2032c0cb814f10d21f3c273834080b301641aa43c180b21cd21a6c3cf01b90b561778e1884ab2d5c39a424d820a1142113c0fd05fd072e87e82f90671066686d90ed0c2505d6935801e82e30e0402888ef0f160ecc17888e5173a0c540ba909f180e20841ab81cb1f8d02a61c082f1106620c44058821062a0d5c7e382b7033202a40b8824c833b1ffc16f40d58a0238d406a402f805e0b541e0402f8c620ff40ce82270f8e10a41a68255005d0f060ce83fd1a060f04193830b0a91089e31885c71782067434e83c1044e10a43418326844f067431883fd0f8e171c5e08227005e1bd470044938aee2164729419d8c620674281434d87fa18c42e38bc109260d34259849a8a0718c42e383fd0f8e3b840ee85488783173429343558a0a14241fc868300e500b6631802d05ce0d5208dc0db0a06046c301439d8e3e1d8c33a836d0cea19cc94e81e701ea0fdc05e853084af0f041ce402d84ae1cfc016464f809a19d21cec4850b9e317c286878707960e7400745af968a40da28ac22d067103ce477878b11c629947f383b280c7))) (q (q (ReplayFast.packedGroup 6 0x1d44921819b11fa2404177883f112a1a7a0efc4eb24fe146a0d7c71f03320dac3348746834f09f413c81af21ce003c25e90990d8a0dcc7124199805a21940cc81a70357389405b837c834f0664016871d06020b9c33d83cd0a0a150c8968fc509f50666284850d0a7e141c64f402d805a0dbc1b881a71c4a050405b8bef03321424286853f193d00b60a0802c81f3278c78689ca805b00b40d58e250baa0db407c83a9033219ec1e88481209a07242d540f9835638941b08015005a00446488e5303be324401c875111fa205c4058e2505da0eec6fd8f1701f1077e0d081c10a86070a07cc16d031a1c0c0618c0315d60cec4d6856b062a245c18b829105820d0408280f9137907261d183a101fd06ae00a82e70be606ac338837b03920dfc2f985cf154632448368039092a065c87f850d11fa030c4d6880b18fd072617385f3035619c41bd906d092a435a0d5cc91039217cc173918903be003c0d590f90d0629846fd83630ced077e162824314f219da0e4c5f30b9e06641d18aa32331066616c9106805b050401641978a861bf20cace73072105fe3548dd682eb1754334815706f505c61788149107e4b2a010c02100460c6a0a7c505017e143208fc55d07721f4c1c5864c81df024450140e3981e3f347e340db8072293206ac5b10ab5030639388e31616008c0fa81fb0e0e03045a1803e8183238c58580c1107616ec5a18a46818323bc3c588e3161623945ce84e509e213cc1e487b9168628141c083b3062a06fc0de80d681630d3428440af85ca0aaa055cfd51b7e0a8204acfdf0129018e28680db07fe17ec11140518d56324a024c2ff1d6d00de34385c90cea341c3398c73052d004e2eb8748802300440098a37009228cc03185bb006e27a402888e3161637bc69f8acf05fe23bc3c588e5172e24b4239831d012b49ac1504063802201444718b0b0e9e00440318583006e27a402888e3161637bc0248a331a7e2b3c18f87bd05fe1ffc3ea88ef0f1629944728b9d0d520bbc7df8c23150a427c11582df04020edc18b81bf1ff1018e02888e316161d440084049802200dc4f4805111c62c2c3a88577176a28945bb88ef0f160c746f78a6511d630644728b9d125a0bbc16a8c23213e0bfc19680f7054201242248a188093351c2988a0b0816133a01bc013146e2bbc58580111bde01244df80370ea21d3c0df8013146e0c3439388ef0f160edc1d980c7051a209c0bf838e809300dc4fd8301061a00443a58013146e04641ca804901de019465f836913aa1cac15f859d0462238c8c49177161615bc6f7875100c6394c51985371ea2105c2954049802628dc01b8011125a286439388e311de2c2c3c587510ae616c42b886f90a8d00f60558f7680072ddc17b809500060faa01bc013146e00445b48013146e151c1c2838306fe1d2c49685771ca6160c2c485870b621c9c47288eb11c623bc5cb8c1916161e2c3a783b70566031c196831f054211244278491091a286478b8a3117ce28cc6a38a0b24d61ec42de8422805743dc5644011805627a401b8a31002227ec78b8e9709120dfc0098a37125a1c9c17b88e511c623bc4108a650f1631641ab835907660ec414280ad0d65004651c802b13d200dc51880110ece28d40098395060228dc39388eb16b600f44df81eb13aa0b74024839506020ccc0729084809307b412582250a9228ca01ec013146e00dc518802b13d203bc50c872711de1e2c1a9892d037e012401e828d076d01260df8013171a28da01ec5730ae2120a01bc013146e02c44df872711de1e2c0df802b13d200f418089fb07660e0c01b403d802628dc05889bf0e4e23bc3c581bf1706311c0248a19002628dc05889bf0e4e23bc3c588ed172623945cb81bf005627a451c892d1af600f40f68c270666030c08f80c10bc60f9c1ef84f910d20734057857308de17c2060c7150bbe2cba01eca35009228640098a37016226fc39388e314ca23ac68888e5172e28e47b78f5718d628cc50587150e2e038c06089d50c7e00f2060cc771aa6129c0cc40b1802628dc01589e9147202c439188ef0f1603044fd8301072a03541a189d51d7e22ec51a40d5865e03946fd40c18162004c51b80c10e4623bc3c588e314ca23944108b9705ee31641d983b106b20d5c0e581bd015a0a140c840c1947200ac4f480d50cfa02c40098a370e46239441080c10b721c5c0718bd10cea10fc4fd40d58cfa122433f8a351d2e319a060c049143202c40098a370e4623bc3c580c10ae6138c274871911c6299408c892d07660a540dc8f4f058103060248013146e286439188e5163a046401589e9147224b42b8886905ee189417c89fb01aa15cc06040d58cfa1a0451a839518cd030616085f70f6e0352058c02b009227a41bf8013146e286451c892d0e4e23945cb85730ae21d1c3a2867d0ece28d40608a0b006e0e0c8c580b0806f004c51b8a3900560dfc3a28767146a1d1c33e8049143215c42b9872711ca2e5c471892d09060a8401b82fd0b7e0a7201bc7f50f96004c51b872711c629944758d1111ca20845cb892d006e178c1ef851e806f1c5c62c90db006d03065f98f5722be16fc14885f0816327a44fd83010506176427e91c506d232d44ea8217057e23e40ef91bf14661b64216862a80cb03a48e24049802628dc51c802b13d201242dc87170b76) (ReplayFast.packedGroup 6 0x205c2e790490a22335431d826a81db14d42e7820f0611021e00a808681bf00540be40bf9762251203dca0f1546290c4ec801501221c8405f80db1d22196451d80df106620d44058d11244201ec1e186a7138626146ac40df85ba00540488fe9201227b41e189c2817f276400a80911546290c16e80bf1fd240244f685a9138502fe00a809105ee20bc0768b0b01f62d0c008408f802a024417b908b18b23cd48404037806e023c4e98005002a02fc2e4868f0c92203c2fe9301194e12f409640bf811e00dc4e9850f027e0054048800500220bdc4de81bf0eca1d1469d837f13ce0ecc07188330ab220fa047c05b011d00de1208015012200dc0478a2b1d0a0dfc87d408f802a14d404785c90d1e087c38f850b0c0607743d2830a811f14d401b86590e2100de00a8c010ed21afc23880370ebe14d419182c5193e1412046c2ef0b89006e438801a811315a4008405793ca080c18e803d1c2a035c016cd510211005e2f98239228d005602b8511002e0054551802d022e00443a38c6306fe0e648368765091200e404487510e9e1a9c12285cf05250226481878b11fa205c405856d0ad224944f2820305de427c55c83151e6e0a8c3dd8ff880af005c00a8aa3005a045c00880570e8e318c1bf876500721d4429089030f1601fc1d882dd1df901fe120801107c211e401c875111fa2df440b851b020a041c390878912061e2c405856913ca0bbc66385991f7e01fc0e7800d0651015e01681170aee394c6ac876500ae1d8203fc607002200e404485931cdd005e00b8c6280af1b540e44017828229e4530815d02da1a3c33e8015154600b408b80110eca00e40ba82ed05ce005c03f808f0206055c0d684310b1e102405f87510a7223f4296881701ee037c101401782ea0b9c1dd82ed005a045c0088765007229840b6868f14f219f400a8aa30d4e198c332808d0ade005c07f9199029e015c2c7840b0e9a23f464d8dd701be405450d40ff886a297420483d4802f00b408b8aa3002a1d940ba82e70776023433286630d4e0bb40088039028229e4530815d0d2a1a3c044874f0da623f407f8b7d02a60de40d0818d002e05fc2058de907c105fe1ea840923f624343fd408d85da023426284c30da2015c0444175828229e453081658e3e057638e817480ff29840b6868f0cfa0504016807f04fa03fc0c785f302af1d9400a8aa3022e040c38f82ed029e10d405f414f802200e42be875111fa23fc45088171a22375c06f892513ca286c50e8515221205fc1fd86e881bf0044272883f060a037a081c3bb00720044081808905de325a081c0bf081611541f040899ca611e401c84410ea223f43e1881716fa037c8e88e890672146c58b827080ff00b408b80110eca00e45308a790282005455184970ade19ec23a83d10e3e01fc1bc814523ba11e4729855b107a39ba03fc2ed022e0dbc03f808b034202240c68017088202fe878862080ff0bb403f862b00ae11040e180170319015e29485310a7a2b32016c015028202fc0cb8103016e17cc284853f009e055c078805702ba0b64729850d07ae00e401682e70cde0dd42e782f5060e1a9c7738c630e621cb43a78165047e23f426d924310ae274c68789ce817f040c71285d506e602fc33c83cd1fa6040c71283730baa02fc33c83cd0602053a05fce250602040c0c3850d0a0a060c05f41879c4a0fbc53080570cc619f4081830102ae1a9c838818702a6150c16c82f50072394c3a688ff1a2208ec62b85208207015c01681030cca29e41bc4103805a015c0d88e250206069c28683f3033601ca0d3c02d00ae06c40818e25060244b42a181a704f22d5c03941a78baa19e41e685048207040c0ccc18b0e8d040e01680570362040c1e6850c820700b402b81b10baa19e40818e2482af015c01681410332069c0ab81b0834f14d4282806f07de0fdc1e58e0f080506660cc814100ae00b40d380731ada06ac0d781b185ce32e42f941af834e01cc1f990d6835702dc71285d508f633aa0d3c199028214d401682790a0a35b40d5819b8e3a0b9c1e691f8833314d402b802d0cca37f41bc8a61030f01b41344057833209e40cd82e700ae14d408982e100e614141f783f707963c54201411394a6141202bc19903360d9c3a3819903360dcc173871d005a21940d3827d00ae03fc0e283cb0bea29842d2850d035e061c08981b0838b066c17381990cd6165413c83d507e601cc1f783d704fa015c07f867d06e60c0438e802d10ca069c55185f518c6158c01c85a5035e044c02781b1030e1424398872d04ce382c92186470ea223f44508b7d0bc62f9c38a9222835f150c1e7405780ae066c17381af079614320d7c1990cd6066c173802d10ca069c1ea83ef07e62a8c2fa85a523b1015e0cc866b03360dcc17383010e3a00b443281a7002209f413c80c3154617d4631868f14c21a5417485630b4a00e402b80e7035e0f5426383ef09c106be2058425079610cc027850524f61d4439888fd04c62df46f489e71452289c4e9850f1a9d066e01688650e3e173c7128197033209e40cd80590d1a10f428484070d062fbc2829127093206bc33881a704fa17d42d281c5098e06c407f419b805a21947128197035e0ddc0cc871f0b9e49ec33885b917de069c008827d0a6a14fc0278aa3002a17d46318dcf11e600e42b1873104c6)) (q (ReplayFast.packedGroup 6 0x1f84551928900f6097469883810ad2021447e88fb1206202c41081e30f160c546c4909f1f8e0d5c0658190810b15a400a80910e9e1d445bb8081815216c4607407b93ca2494503808113760e0441b81bf01fe17bc55c88951a7a016e054874e806f016c00a809100f6006c2888607006e021203dc00700f627b402d8007154627bc1f689cb013e3afc1bf840d1ad9027e00a80910e42042203dc01b000e005462480910702016c03d8849002a024439088071616299404f4109906620bc40b8b0b013f1cec44480da8037001c00a8c491546024404f81170212006c08e8b4d04260d2c004812f13da28ec25a89d8825f2a8c00381170212047404f801b002a04bc5ba9088825f042429c809f000e045c08e8b4d06960f4c04581c1055a2a8c004811904263bc400a809109ee00140088c4907023a1448a89d70b7604b407b8ac90816117c2138c990276030c0e38315101a201c457881f10762ef41ac86ab070d04b62dd83811846082440a81bd173a21a42c984f30b8904763b2809e8037006c0ec4109822e027c3b28f550426001400387650e8219f400a809118922a8c96c85450212272c8d688b725d104261c08e85122a27444eb88e10b76407c08488690eea0f7c41188cb102a22ac25184fe822f027c3a587e2813f001c00a809101b2016c00a80070122036412f811d022e027c698411d800e005401c8c490b9e297a08bcaa3002a001c94480390122312407d80110afa1d44481878b2342020435485bb09ca3172088d2f9142d043e0038aa313de13544f3887f000a1a6c3a981bf0eca31b44da40ed882a13ac64640df800e005463683e3166a24d41d68a29141e28ec26a876500721d4412c88ff12020044688889508aa15ac2b684d10822127a044c1470125021600380d8808f001c06f4035800a0042003c035002a0244003808501f6004417b8aa301da011c0448a1d1376287c34284b7142e14e45bd89d123da0d6a044c035010a03ec04440ed806a021407d80110ad203b2084c817107e16ec46e40ed810a001c01a80fb1546004439089bb143e49140df811d03aa036a067c0fb002200e42be85691376287c0df8e830211011e00a8046811f1a9432d84270df62b2a042c0850a7e021e71583c0810b001c01a8aa3010e016c0888e2b0cb235b45a783210109021e69d87651546001c0438015012200e40278035021e08ec87f88fd11fe240448188171a2222543c581f108c21aa404782370d15023e00a80910596161c2c49195125226f47908102810f34ec3b280391546001c01a808704760c6409583250759021e01c82cf011d001e0ea800680bb06f43654007800e172401a868f034600e482492f71546002402e8a1d0d5204b202ec00725ee41241fa8088800f00540488039006a021c0fc890d002215f43a888fd11f623fc64d883d1a222a8c004904901323a8427884f309ca244c4788921124a07bc35481e11b66323c90f8f21070e001c02e8092813315a43424087807200d45518009209203ec008857d0ad223d450e4035806a021c35385cf027e18f4067862f068e32dc824876508ae00e4008857d0ea223ec41080991cda01b407282d28133005404882f704de01341b48357228e0dfc04c40cf806a021c09f863d0d4e173c76e8111025e045c0768765006a021c09f86a70b9e3b74088812f0c7a045c22b80cf002104fe35385cf12e20c22043c035010e097431785c712ba1522096c12d143d024e2b586ba810f00d40438092825f14d47a88d6d04a610d404240939546024c00480350fbe013c00a8091022e0d14097863d0eca00e417b91d304360ed48924117954600d450f84570111024e01a8093022e32dc5d787e10eca00e422b80110ad204b6503882d13a1045e01a8aa30fbe013c2e78117068a18f402a83b50e3e00e489282ed054d045e01a8aa30fbe024c22b801101da1d9406740ed806a115c0088aa30fbe2ec4067c0390ad215f46154093806a021e02d8535209203b42e7871f04a618744ae40358e4200d406d8765002a02fa01ac0150122033c5518a2b010e274c16e8929057a08741108035137a2ebc8248a09142e20b43578467065a289c049883311963afc1c18634812722840498448806b2a8c515801501220af411082dd043a3c744438833106220bc5e3881710422c2c63d8c590e9e2ddc2e7821b0d4e0cb431187cd0fee18ec01a8a091f322ff2081c1bf0fa6167c70a40ff837e1d4447e89011206205c44a878b21da16dc7ea87d31c2a13342cf4087819e03fc31e85cf076a0f84008871f010e1a9207fc12f0eca00e431e8aa3019e412466a823301fe15dc72a85cf074a317c35240ff94563a0c34540cf8a2203fc067810308f20b2c00a8091022e25244dd411782060222067cd3b01fe14445d78aa300120d1c081847900220b2c00a80910eca00e43a88ea108aa033c47e89010b72102c07b8817112a04240d981171ec6189a08bc63d06b904262db85692489040e07f85cf0a221c7c3528485020604241da80868213144421b842a820712142e78bcb08fe10aa07fc0ff002a41242e78f510e3e1a942428fd704ad03fe96680ff030218bc0db40ff802213ac00a90490a22024469d876500722ed447e88ff102e2df468881f1081e33942b6891101fe08ec2b591010516127a07fc01501222ed447e89030f16) (ReplayFast.packedGroup 6 0x3ac03d40c18702483a002c0050181055e00285ae82a700143604151800a1b0a0a7c00502e5050e00284be807f001401f413f800a40da09ec00524a104ee00291d482730014573412f800a0d42096c00513b90476002893c822f00143b64111800a152a087c005069d04260028a488207001450940ff800a153207dc0051459037e002854e819f001451040c5800a27c205dc005138d02a6002865c813f00145224099800a1952048c005147d0216002865e80ff0bbc1d981bd037e1712014c0290c4101ee284850d0a663f42033c8690b262a14279833510110186191875b1ba5016e2de85bf04e901563fa83351f320922023c8e50c0e0bbc158850f10d100e60028a2d142627c446a8a3e806f2a44009827d001e0c8c24084bb21ee14c2013c1e10d45008689e916680371ae417588c48013002452589c922b227cc177801511ca2e7400d80c301ce0c543508c7080373fdc4e440158e4e036a004c0050dbe009a003c2f720e90016390803701b6008402380211546001c004801501221c8401b80db000a148400880390702006c4de92dd1c2a06fc41b80e3112a1d9446685550d15008601c801501220e0402a880b0042205c0038721006e036c002801118920b2c89784eb18f6016c03089c304561772030c05b002a024402a881718f61c8401b80db000a00442758aa3000e0024290801b18920d24030883f0c16151422d80de80c30b2c43d405b802a024402a881718f6086c390803701b6001400884eb05962df400d8007189218f468a40558e4200dc06d801b00aa1c8401b80db002a00e40488381000a00445518007001214843b280610e3622c435388331fca016c27583b105ae208c7e3814b1e7231247488067138224448d085bb10d222ac35140678e4200dc06d8015007202440028011000e0024748876500c21c6c45886a710663f9402d84eb0596006c6248c6d0a8a0264694886903be10743c4861480b700244de8047800e002400a80050022006c6248765121a31b42c091bb0e82282450b8a270a1e19f482a4037807200540488381003600240038c49154600dc411883311fa0d5c7f290ff176a1d3c13789bd01761a9c1ec83490b9e2564014867a806f00e400a80910702002402380370afa161c03389bd1c2a2ae402d40678012006c01b874b1ca616242c3857d008e005404888170072001c624838110160c5401e8c59023209641f58ff9142e20943dd8d891f5500de0048aa3008e28ac01c8007002a312440b83390122316407b80370702202c6ad81f503fa0c5401e80c30042215c00d87511182240c55c83490f163ce418e8c0f001a3fe41fd81b3121a1eec09c8a0907ba0aea023c039006e005404883811016356c0fa8817000e312418a803d0672008400d824100120b2c7648bb511f6240c3c5831d008e01ec27b85c509da16f47454047807200540488aa307022ed4481878b07620b4460781b31016356c40b800718920ce4165821b18b203dc0f6831501861d2c00d8009069204f413285430c7a03ec03f4037806e2a8c01c801501220e0400d82410012001c6248a27147a465449886dd176a01ac65189c111fa23ec4818107020a2df4410878b06ae00340e8890d141a0ca43549020806f00dc0338751008e23f2033c0090e96006c00380151ca6019c1fa890d25b9011e01c8007002a312440b83390436202c01b80910702006c00487511182240c023878b032500de01c801501220e0400d82410012001c624872105962ed403588fd11f6240c3c48107020a328c40588210f16086c006835707620744168804700f6019c00884eb16fa00da03dcbb512061e2c1c0800d11fa2df40358105020e04442718036808f192400a8091069212bc1324039800e00244f3887f002a006c624804713d601ec01c8705135a328c47e8b35121a086c5be89e50bf23c9c44189ec80f7001c00489e700360054624800509ba1d948dd4047800e00244f3801500363124390804701b6001400884dd121a278c2b489e507c6043c4f64047800e00244f3887f154627bc48c80150122006c62489ad0ea2328c035890d11fa23ec47f8901020a278c5be88211a22225426a92b51ffe3f842db89ed07c627942b486670ae20544231401b8036011a033caa3002a085201bc5dd0651006e004803700362a8c0038009002a0244002852113da27647f48e9125b5006e3038015012200140088aa3000e0024290801b09ee31243b28e9100c21d1438d837f031e22c484486a71d0a274c18c89d7122a13ac43b85bb025a21a43ba8105115608ac033851c803701ec023801b0a8901ee0238009006f1d944a8401b802a011c002801100121d2c30f80070c0e3a442b488c28013001c00a80910012006c06c400984ba002200dce91001301ec303801b1546001c0048765006e050c32c834b0a7a1c4201bc009010a001c00a8091006e01ec30380fb0022006c5518721018902163b290be80130054048803700f6181c07d80110036001c6248aa30072033c2be80090ea21aa447e88fb1142205c64d88210b260264308883f0c1e244c47888b708262f0c27f407b806e164403d8889008d01ee00a8091000e312400d803700aa00e43f08aa3251201ec12e8d31010a24644f189b501fe15cc2b885870b12127c6908102810b005404880071892006c01b80550072)))) (q (q (ReplayFast.packedGroup 6 0x7c635a822d053107ae2e98d1a83cb400400841e38b8e33da0efc27d0dae19d20eec19702e507663538e6c83ab03c40d340438086093a0e9c3fd0212027c05a8603025a07b422241cf88ba16da0e6c74703930cac28640ed82a6040c07680fa81c706fc7f280e3106e15548a441c794fa04b20e2c5cd1a4907062e583f70bf906de081811d01f63ffc0a3c56b028d06b66f78b77065906860d181a1001d0306060875082f705cc85c801082f331fc06241778a822e2a0b7c5d323e904962be811d018a1664000831d08ee0b02085c1bd03721932070c39506021cca050c1bf1389022603489bc80a301345ef4037806e181c0628919006a02844f1808913d6038431b863f0e4a27bc4e588e511d6238c4768b971a222d6c53f8895024a01444f388030816173c3678bdf04361adc08585bd15e6178c33e864e8217200c275816f1fbe354c76985b316fe042a0b7c803099a134c210884d02cf15b4151410d809a08e433a867b00321a5425e81aa80a300dc05089e301c2031439288e314ca18fc028842f02ce173c0868f60824b00dc05089e301c2031439288e314ca18fc028857710fe10bc0b3853b0b9e14bc086c0f7021a0cf488b8c1481c300dc05089e3006a173c3679163035a18844f388e3081605ba044c035006e028404489e2812f15ac04b40a1818a00dc30380350e964a644f780e10aee15fc2bd8db5024219f401b85cf0d9e028438f41218e5623ac688915718ae0b5c30940a18cea1d1c8db80a081c34a6406289ef0e5623b444a80370d9e173c48c803517ca15a40df89e5136a037c4f38ff70e3e14dc39785050cea294c0f380dc81bf1cac476889517ca06e426a8fdf006a15ac477878b11c629fc4758d111006104404dc463186a0482044c02f192d01461768a81006f031448c803513da00dc4f5929913de1c9447288eb107a344445780df0136278c07080510d5615ec33f868111522ef40e981b70952106404489e081c34a644f780c50e4a23bc3c588eb1a22049407090dd0de10386092929913de00dc4f580c50e4a23ac68889ed123219fc34080e1037a0a8c0dc80310b6a1bba070c0e10189049606f929913de00dc4f580c50e4a23ac45788e5172e27b48d68919006a0b6c16b81250cfe1b8c373805d11522ef40bb831f0fb20bec12d83bd02f505de062872511da225401a857f0b6d049616e82db018a1c944728b9718d6178c0e6848d0ada008a04dc0df253227bc01b89eb018a1c94477878b11da22544758c191a2227b48d68919006a007c35586ad013615fc01882ff0fae11cc07c82dd0dc605e463540f982ee03e204dc4d517ca026c7ef81b90249025635686ab00620bfc42280d317ce1a043708094836f4a644f780c50e4a23ac68889ed006a014420e867d13ce325c82090768363107c4268851071208a417541afa08214cc0a0906d16b20162092c2ff01f316cc62a40df806a00dc8d680c5253227bc4f589ed1232012a033c55317c9012e39288e510d213cc2c988ef0f16238c5328b97067208ac19a804b157a15b42d9404b867208ac80e8066806f4a6401b40418bfa180c3258946806f03144f789ed123200d402089e309aa1cac47588e311da344460c8a7f112a241c4f3804b003e1a9c34780370aee16dc2b481bf13ca14dc4da40378b9219d4339839d0ec6037c8eb80372539007e26a86e90dde007c209809b0afe124404bc56d0ab9007e26a86ef05ae487c769844d088e123c7b3801e809703144f7804113c61cac476889511d6306468884d5006a025c12080f9089a111c025921f0dde123c7b382d7003f2f942bf857b0ada007a025c0410d1e1724353804b022303d433940f9806a01044f189ed018a27bc39588e314fe241c4f388ed112a23ac688840b082603e4347804a81f3135448c86ef013615dc294409b89aa16dc2b5805c8097025c01a804113c627b4062872b11c629fc48389e70d4e1724296804b0c06081c38f80bd0226325a04bc0350082278c4f680c513de1cac4718a7f120e279c4758c191a2213544e581b701f2457c1eb86a70cfa111c2e4840b0097294c339849500761c7a020c1b1018a27bc088804b139601044f682250135012e0208035035e0314025864b136a06fc39588e311da29fc5c98895024a030c0e08097192d07064f3887f10064bb42db41118362010406281c10e56012c47689b5172606fc09280c3038a0c9c08841c5838e00d20d8c035018a06bc0d8872b0382192c0e281c78a66325a0e2c8ed112a238c53f89e710fe200c2b4840b13ca11b42a084c9182626d20e0c0c513de00d44e58c970a822e3c4da41b7939627bc6a98ed30cfa1a9c2e48675128e002a0d8c0351f12325a0d7c3fd192d06b639380c480030bcc00040338a6600ca0b5c55102d506ae2a884868023159400841a78ac20042078c0f1002105660ac801082ab0554008415b82b600420b0c1610021068e2cd80108343165c008419b890a00420cbc47d0021016e38b805a82f716ec3204001800205ea047c717053d00ce019808e820f041c12641938e4e033a0c3c645055d008e01185f0830717540d641818b9209820bfc5d1228d05f638e886e807f4a6401f41298b8e04a20bacbed023905ce2af8010815b312407780c50ea20e0410c8ca311f6240c410878b02760d5c18e83b1015a0a140e8819082bb) (q (ReplayFast.packedGroup 6 0x173c01f890f0026005a038c039004a01940388091011214dc08c80c518c6045c3448b4305de23ec07e848920da01cc13c81fb1dda32f409681ed015d03f60628b4312061e2c18e82ef11fa202c84f811d09ee049415081390982004c08980a4811300940628103011202ea078c4ab012502260df857d023a2d0c177821901fa2ae447e890112060e2c4058817112a1e2c69e80ab076e375417f407196d215f4032c039004a012c0d181a118c609f408b821d0d12065c83b405f9faa017a02ac039004a218c025c04b034e05cc29b8fc51ff900e601280890072015403289f301b622b45028a410e4e0e044728005117d019602a8039011200943448065018a03ec04880ef02a60bc41c087511cfa23ec67f81fa80cb349c02ac039011200947c186890e8e0dfc6c08065073e35d414d82a500aa143428280c302f603fc0cd8133026a03742eb8a770dee09b406c8c4301de01c44f0403981120094344874706fe41b41cc801101e2036c0a981270186143480684530072027a093c025023705e4336880681e3004439388e314fe046c50a8a2f00da241c2758a470d7a114c00980f11332403406e850c82371c9c4718b0b16860042078c5d508f619ca008c197002203a6078816105e9022608b80d10e8a1d0433e8a6102da01940c581850a1a40342b18089023a040c08480fb0ea2115447f89011a2222542b5846281132da4068408781a2349c39388e31616045c0688b49040101960c581850a1a4034008406382ee1cbc83b4055a01a449c33c404ba01e05ca012c065004a0dfc1ca8e9700c6012c04488bb010e456439588ef0f16238c53288e510422e5c01a848907620ecc07489291412289c51589f9057a06f463d8dd505b60d641ab82a102960152074c02506fe019474b80630096021c04488bb0e5623bc3c583b307620e5434a88e314fe299401a8489073606f40dc880302363afc16b82db01d20e9c2088a0c81d300d48ac872b11c629fc401840b0af213ac4728b9701d204f41eb900d02fa11a40938a8f11ad046e20586510c2e463a075c0350af2247450080df13e902260128e97009601948ac806309120e6c1ca837f1a76045c044872711ca238c4778821161629943c58b43076225045208a05145e0bdc1ab84eb0ada2954142805a81131a540cb81730022122c0d482f503d10176265857b0b6d012e0128e9700c612241ca837f00ca012c01a88bb00ba4104075872711c623b44778a6514fe2e4c3c591d107620ecc16d81bf037a34cc4de808900b61864275833714a901760128395009622ec032837f1d2e018c24480eb0e5623b45c991d111de1e2c4718a6511d622bc60c83b107663afc16b82db037e06e40de805d1a663d9c4dc89b707f608542268c7b1386102c30b405583a20152075cce11389012e012837f00ca012c69392608097009474b837f00ca065c0b9857716d24982012c11b004900ce2dd804a804b37ec07587470cfa3c5c0128065006614341eb83ef0d4a0ccc54081ed025e1cac49889c1144e28ec4718101041904be54e85ea82372fdc012409d813a045c3a2409d8d421d1a045c25b160901b62bc857d145d00960b2806d22b204f478b87470cfa1a24032816522b21cac4728b97004a238c53f803507ae022c04e8be7141e290c51480e18af2037a04eca0d144e241c51d408b9e2e1d1c7e883cb201a0384093406d806a37ec0758f1700da04bc08d850d0baa0f2c38f809d2222022c0e1816b031905963a38d3b0d12045a0aeca0d147a34cc5f2411b81fe1422051ca41056a291a043c0e9041501b63a38dfb1fa2460a035c7090a1901960358d3b0236045c04380e9021234ec7fb80fb00ca3a5c1cd873f0416040c286817d00d900a60b186cf005101b601a850d15020f5c04f8907050e343a032cbf70e8e19f46fd806d006a03a47fb80fb09d6054c0848091023a040c26a80a300ca1a9428683bb07ae40341e58127013e16ec531841503761aac1388dd080cb03a40328733042e00647e8850c8147040c01a80e91fee03ec275809106020384032809f080a04b2043c06b1a76045c01a811b025e03bc051814f0a66021a0a7c0bb01f613ac0a98948806705740198e24814700d4077814f017606fc084810309aa028c1bf83b3106220dc4108895039d028e0a78dfb0e8e03ac33e850d07ae028c7e8900d0796049c284809f01fe1c7c0b285770a62027604e819f15990596084810309aa16dc0da8891102e215c49f8338825f0e541808bd11bf61a540ca80eb025e3c64102816480d722ec34480db043e03a45e882230e8e3fdc0a780ef04160dfc07d8153176a01ac47e88fb1206041440b8b7d10421e2c19c8d8b06ae0ecc1d881d1037a0a140db8190843f22ec06d868901762f441118747029e03bc1bf8e15106220bc4108b0b06b22d0c0a28197002103868ac80e911760c040708065078a32d404287dd042d06d6084810309aa233c62b411b9e2e018e3478063036a0e5474b832b0236095210ec2f51e3d082e1fc820a842b16ec3558af88427180c0f68070841f00f406b42098afe0cb20ccc8ef0f160c742c2407380e6066428442078b460c8c39b85332432135c905805884070fbc38942018e821d141548173034e2a9c91441ff819e286c3428c6a83f716e409c867481e3056c0fc8db901e107e60cd85d50ce5) (ReplayFast.packedGroup 6 0x140048141002a005c29b872f1dc600ac5ed83cb0b4201e2015c537005614a426b8a52808f042c00d404383c22a5c28a4017800a347c00480150132005c04f81410212040c26a8091023a009401b8035009e02ec08781bf0086227445288a7158222543c582150ada16dc2b5857f023d010e048809f0b7600b488480470cfa017c4488bc700c604b411282dd0085018e11f8ee70e8d017e0df84d5023a017400d8c71045a0b5c4844047813e16ec65d85e5047a04b200dc56d0b6e0a8c1044017801206bc00b80051a3e009439288ef0f1623b444a8009006e00d400d8046802f002400b801b8a6e05040584017800a347c012872511ca2e5c00b8bdd11da22544718a6511d622bc5ce80090a2200dc01a801b142226e450787a10b760784031805b8afe15ec02d401b8e4a23945cb8bdd006a1d2c00d872511ca2e745cb87a111da225447588af05de017c2dd821503c200b4085806714a9017e39288ef0f1623b444a8289138615fc2bd81bf0fa615ac2b688bc80371c9447688951726238c53288eb115e23945ce8b970142271452182ef0a2a01742b585bb1eea02bc2bf81690035011e5068a3d126234cc0ae805d0afe15ac2b6811e802f002400280159a3e2a0436782e7152210d44b8817f010a08d419184010a6e34da004c0050012005407d8153004a00dc1778035008e005c05d404789d633e200ac009000a009401b805f008e289c00a8a290a1e347c5158929088600d427b806d8e4e23945ce8b970f4220f417788690b2615ac2b685570ab20b04049884703ea034c580406385de06fc2b685b721da0fea00ac01503e62a02023c025000a00dc01a872711ca2e5c0318bdd00da28ec4718a7f0b1613ac023406d800a018c012872711ca002402f88e314fe00d4275806510d216ec00b922280cb0bbc01b40638e4e238c53f8005006a13ac02f85170816002400ac365006a005436785cf17be3014086405f804a00240028d1f006e00d42bb812b0af215fc2bd8a271252110c01a80151452143c02dc72711d622bc47282ef0b26295427981b1011500565408db505ce080c24087008013001468f8025006e00d4004811d0206024407d810902a6016c00a809e80b713ac26a8907082a16ec3a988791a5215ac5cb86ad0d564424085401582a600d407d84eb1a3e0424048811d05de005444888931132205c5be90531a221e2c8818e570a2e3ffc0828411066a050c6ea80f8802b0bbc01a8d1f02121354048811d0ad63f842db81b900b6104400a8819102e3444419809a80b713ac26a8de7191a21f46888c19088e11342ed85ed18a9009e20d9103020a0254013402d8cfe313a004c0051a3e00240168931141a289c06f8a3c805b00940028d1f0e4a23940048b97006e00b45ee872511da22544718a6511d622bc4728b9d172e00d402d8a09145628a42b58be50f420bbc10a85150215016e39288e314fe00d42758803231e0bbc52a85bb01be283a016c005004a0024016803680ab15ac02d402d82ea1c94476889511c629fc5328d1f006a13dc0168a09145615ac5f2819906fe0ebc3a3867d22ad00b601a8803002b102c13f4009804a001468f872511da22544758c191a2223945ce8b9711de0d4c01b8035025615e42bf857b1252282451387a10012143c514801f00621ab43fb831f04e60bbc2c9886909e611dc12d81f503ad00262bb872511c629947df821b1b6a173c2f98bdf08661c02002c005001200b401288ad13e628141c0801511ca2e7418a80c311de1e2c28485411fca2722025cfc702960232016c009004a13dc02580550a2200b400280550a66009402580c5001203bc1c085090186017c2bb875111fa202c0bc405f9ff60fbc29985092082069c0a291af016e26540aa88250bae09dc0ec4055804a012c062800901de0e04002815301f61d4476488fd0176202c2a08025018a03bc1c08509018605e2025cb291686218c002804b0a6614240048025034e46bc1648fc480971c9c4718b0b1686009439388e5001200e64718b0b10421d442bb887f0f2a0a3c0d340098072036c0048005208241b42998ffb0e8e142404e83d707de19f4341816f0145002601c8a41002a23b444a8b9311c629fc4728b9d000a00240368a2f09d6266400bc54100c500265178941004a27cc27b8009002e27240df82ef02024234619805e8073001401c904120da318c88c8116807300e40488025018a001407d815318c6004408b84eb0d121b742cc80bb0b7204e42a0885b0026016201ccd270021005e2a081770a1241b4073809c8023318c08b86890e8e00448364009804a15dc0d3815b013a41b41fc8492800b009401c8009002e27cc06d88ad140a29040688381002a23944768fa5173a2254603908d000a25044f984f700aa012c4e48577037e033402f4017801200e400b806509ee0094288802d8afa03bc06283810ea2046c2f788fd1206086440b856d0f16029c1078f3900590196693801680ab3fdc771900d02f5005e0128039009615dc0048c4900aa031407783810ea22ae447e80bb101637347fb400980720094032807113e600240688689002d006e2bb857f0a62102c30782b90035005e06d8a15037e1c9c476889500ba238c53288e5173a0344520894105de423400b8a470a2a15ac04480af8156089c19d40898afe059c19640178d7a))) (q (q (ReplayFast.packedGroup 6 0x2e745ad8c07216d001e0188025002a00dc002868f0b92011c021872511ca238c4778b9d14ca1e2c59880070e3e00241c08fa507260fdc1ff802700760b340884027806e2e7460380350a6e00f48d08027213e023a004c5c90e3e1c944728b9d239623b444a88eb18323444347803513fe27d400f86a70cea19cc1ce81e701ea15dc5f281bf019200ac4db40078e4a23945ce91cb11de1e2c4718a7f10424a6401a804f0702301c00390291f4a07b4407800b01520f5c1208009141e28242bc84eb10063e5c025886880131c94477878b11d6306401a84d50072113c2238a2908260024091404f860627fa021c0050d1e00540188025006e3124021838116561724410804e80531724367867502c600a4811863300a1010e01280150062011c62480050d1e24744fa87230072010c4fc4047800a17243478015253200c40128037006a280417883810e4e239447188ef173a2084532878b062a0c4c02780471485013e3678fb88097170c228404391de1e2c4728b9d000a171c0188025002a00dc3a3837f06260c540f680c30bfe3fdc319827b05ba273201cc0e1006900c60128015006e00142e4868f0e8e0dfc83683ff0a1a030c1094015800a021c34c8043002a0ff40e68642802b010c0188005010e009400a8d27140a4734322872311ca2e7444f8c06802b010c0188005010e009439388e5002a2e7450291cd180e191444f4015804a00540218005010e1a643a3803911c62c2c5a481a702e6061407a893680731c9c01c88e4808700c400280870d321d1c83683ff05de0322018c02513e6349c0188005010e009434c80150e8e0dfc02183fd0392190a021c72b19c2238c4da8b0b0e0a15dc43f81a702e614dc7fb91af034a03d42974031804a18140084015800a021c79181ed002a00b400690a31a4e2812016c0050d32223483b4015800a021c34c888d004a27cc83b8d27001b18b434c81c11e4622342e3802f0e8e2364152818500e60cc435e81a70a46076c3144009837e025c1dc400782923f1a002c00d0096027c0128005006e00240778381012200d427b8157025a013c084800701f625b400a8815106222ac62c8e15005a03dc05d8ac90a6e1ce421d401581de16ec1c082f110420052003c09f01de0bc402185bb07020474275912102a21dd4434800702e220bc403822b1156041c082831d062a2ef406b87b50061013e01280910b7600dc07782f1006a1d9c3a28d8118ca1a846af8189009e01ec284850d0a6622d2027c0fb029e03b4275811501ee001a025c00500120034048802500962054418804f0b7e16f4077803707024a6408490290c0e04744b68ebf18f60c4402f80a4809f001494c800d021200340128005006e0024077804b106220541c082f1006a3afc6078e1507620c740d980bb05ae02fc36785cf009e201c40f813b06ae0514137867522a239b2027c0bb0c0e0bc404884f7062a0c4c06181f51fee03ec2758775041e08bc3f287b8809700940028037001a024400480ef05e20e045ce831303ea07f44108035023a04ec02585bd028d012e4108025000a00dc006800901de0e0401a82f1002b12b409d400d801200940028037006a003400a89fd14760bc41c087251f4a239447188ef14ca1e2c4fe8b9d180e0bc4023c027213e00f4047402785e2208443485591f8d005e2dd801f0d5a009a00ac009004a31240068005006e00d427b8017253225b439288e511d6238c47688ef172e2e7441088af14ca22543c58bdd211a012c43484f309e200540338035008e27fa025c5bb0b7a27fc8d0838102320c7402540478a2a00b401389f4805b00d482085330e6e00b40d580590d2e081c90c852b18fa003a016c737006a41040d585330bae1c7c0f3803b0cf6102c098402789aa00b410a8046802f00240128c49001a001401b80350e4e05d447288eb11c623b45cb8b9d104222bc5328a7f112a4a6402780270702301c00b81f509d611dc51487f9008640c200bc72711ca2e740ba88e3172e23ac45788ed112a4a640138381062a00d453f801710d2091c287402794fe299401a84f713f203ac4ff8579100601a422185bb004d013e5158a430b16164c2f4400d804a001401b800d001227f41c0803509ee24c4393856b033100360128009000a25b40278a8100be02f405c803509e213ac279871518924a64303803700c61c9447288e311da23bc5cb8b9d1042299444a878b239642340068ae91fee0174033c3810ab20d62006d1cb13f20e04603895518f607d4006406389ee0054392404f804a0024002896d0b9e4a643038037006a1d2c27b80630e3e017c05280bd15d21c94624804f00cd01764fa89b7005a006e26a81bf0fa6017400d404f8e4a23945ce908d2396208482888690b7a13041e487d1009e23945ce908d239620f44fa806f01e60c5485781210756159c2bd80f080df0e342b582a080cf239462485250029018e0128009000a25b4624803700be029400b405f9502173c367803503ce11ac736867b00de12ec0d540178e4e239443485bd20a22e74846882102ea00d400b804f8702051c1ac40178e4e239443485bd02ea41441e487d109822e7484688ed112a238c53f8a65107a4a6401a89f901d615e4401856d2206110c05583c7029a0352006c00d062100564728b9d239623bc3c58a01256e01fa004c009035e) (ReplayFast.packedGroup 6 0x299494c8a1f11ca2e74177908d0022285c36788eb16b62a44004856d00250026041801504360022009c72711c629944768895143e23945ce88ef0f1623ac60c81ef140e15ac177908d05420b0400d84c10f2600f4177807517aa01142ef844e802315b402a400f83fa0e2c663400b8702004463d4007800600d4002800d000600d42b480050006003c34780072532172401a8925143e287439288eb11c623b46888c1914ca2254685818113ee31ec1ad82110c96002c0f78a0707ae111c306801e800f17243678163025219d40268bdf07a2001a007c003006a00142c6800f000600d4002856925320c3401a8925143e27dc39182f711c600cc5328a7f143a31ec36785cf04362f7c311840b100615d450b400f800600d4002858d001e000c2b48034801f0014001872311c629fc3a5800f0c3e004a007cbd10cfa0e5469d8005000600d42b5856d25321c8c477878b11c6299447588af1a2223945cb8a1f124a0c0403b830d00c238f400784a103961e1450e81ff03c211cc31a802280272f4434b867d072a37ec0028003060200d450b8579190226ec93380e509fa07b410b81ff0032017a008c2f720523afc1ac814b0621000e0018005001a349c1cb400d8ad2033a001c0030b9200b434480050022004c00680c501b603bc1c081f70c8a071425c880f0bfa09440f683f1030e356c0ac8807034e2c2c5a4400d800a00b434480030022004c00680d90c8a071425c85c90bfa0fc4128818702b2069c2bb8b6915360082006cc49005a1b7c502872711c62c2c5328339043600744ff8b390a2a1d4439388ef0f16003200ec6bd02bd004e2e486891a76060401d8e268007000c0488005019e036c0168689003a03141778013002203bc1c08751018223f447d890304de202c410878b03f6331c6c4909f1b16189496440138006007406282ef0122001406780db023a00b436f857702a6161c2c48025013e16ec01380ef02ae0e040098823106623f41ab83b10e9e0adc14280c70339009e34480e9034d009601686890d7a173c02580b30cea19cc0778c7301b218e436481eb0e1a0b94140401d8006036c0168689008603bc00e81970e8e0dfc012875103ca23ea012c57703b9007634482228027205c41f849d18f5000e01686df000a000c4a08a2314821c9c47188ef14ca1e2c0098a470b760094502847318f64044115802f003a15c4013402f837a0e141d94027804616b47b7402592821b7c02189f305de1c9c4728b97173a3dd42b985bb0c4a146424885ac802700b401f804100964732001c02d0dbe001402380270026000c624872711c6299458588e500521d3c6f78b77004a00bc0188869093a0ce2006c5870b1201f440285b10019004e016872711c62c2c344874f0ea21a9c2bb81f900260752013c0470e4e238c5328b0b005a1b7c303804b1892009a025c02d0d121af42e78673032e07e4074890f00260b9c836837716f20752023c72711c62c2c3a8802d0d1215dc0ee822280631824533402f93fa247439388e311de07c4585878b005e06b2012c9ff0e4e0bdc5b488e30b122c2c5328024800728740c988e511c623bc5858a650f1627dc3a7875120222ed469f8def0962000c17f803080871a245e84041805a1a2435e85cf214e00ee0cb8222806306fc3ff800c805f11cc224402d822e3b140438005019e15a40178087005a00c2017c08701a215f401789030f1623ec41088fd101600b40628091000a033c08b8c63063a03bc17883811f8e05e484f831306ae032c964402f805e1d3c068402f810e045c068802d005e021c00280cf0ad2021c018c11701a2318c056402f818a0424357857d18c60204077402d822e34ea015c68f0cea19cc4a391d7001500a60ba8918804f43bc012ce1909b100865028181101e04dc4f94015885e37b2006c3b71e260eca004c9d11b8642ea003c6a50a9100160128005000e031400492a1001a0ff434785c9001601040f686750d4e0b640c78109016a04b416e802f013e047417781d3044a092c3f587e9178e2e7453288cb20b237ac28a80530ddd00360138007004a03140048035000a4a84084801501de003429b896d0b921c7c010868f1e2e3fdc6c080dd00e600ec07a9206804f001c012800500124a8408480150042027c2e4868f020600d407d815309d62fa443e8c191e2e343c1eb806a804300d407785c90d1e031436780290cea15240f3896d001a02e47fb40158b921a3c00a80210be60fdc0c184df0d223c5c23d906c8043027c0818109006a031407d815309d62fa443c887d173a30646388d0f07ae180c0f68ef6802b17240ef86cf00522a440098020801b040c26a80e30175002600280090d1e3b142e48d07022d002600380db004a0314002868f1d8a172408b800901de0bc41c0800d168623ec410835704de19e433a861b0dee07042fe83ff035500360128007018a0024077838105e2001476281170b921a3c06d800d1e2e360403583f7002a009c096809f027e071c40a86a710423ee2013c5c90d1e19140c3880f038a056498081a718e60b8c0d0401581b603bc062838101f62ed447e880b01b21914257880e8013001476281170b921a3c00380db004a0314016809f00220bbc385812d0c8a141c2fe4007804a005401b80050062001c1fe802f25421a3c2e4800b016a07b439288e511d6)) (q (ReplayFast.packedGroup 3 0x475c0f1802a8017000c0028a1f124a1c9c4718a7f0002171c01a874b0c3e285c2bc80390a2e281c20586311e51002600480028003000c0008009800a003401a4001800e000c0029299006e00d401480010ad21c9c476889511d622bc60c8d1111ca2e745cb8a1b0d0a287450f82ef001e005c434806d09d6016a000d2990e4e23bc3c588ed112a239441e8b9d172e00a401b80350012139450d8a1f0ada003c27884e50e2a154c2ac855724d6024c160800103ea211c00d82c2801300d42b48029143600dc1779299143e181c39388ef0f16238c53288e5104200d443490510b7a002400589f6801300d401b872711c6) (ReplayFast.packedGroup 2 0x9000600d42b4800b000a28740038003006e1c9c00688ef0f16238c53f8a65006a14540008fa501e6015c2b685790b1633947cb8048800300041bf8f16801b001c03280028017000400192a1000600d42b4800b0002171c0038003000a1a3c36781631dea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2113963 : (runProg 6 (evenMask 217) (s2113963,get4 s2113963 0) p2113963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h31 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h105 h112 h117 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2113963 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,Z4086,Z868,Z868⟩,Z1741,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z302 71),Z3724,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1051 u69 69),(R u117 Z1890 117),Z2766⟩,⟨⟨(R u27 Z484 27),Z3885,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u121 Z1249 121),(R (R Z2141 u44 44) u58 58),Z2899⟩,⟨⟨(R u70 Z661 70),Z3980,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1482 32),(R u48 Z2387 48),Z3328⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3591,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z903 27),Z4120,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1769,(R Z2641 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3778,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1097 70),Z1958,(R u126 Z2794 126)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3915,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1298,(R Z2196 u59 59),Z3052⟩,⟨⟨(R u71 Z720 71),Z4002,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1575,Z2425,Z3376⟩⟩,⟨⟨⟨Z141,Z3629,Z141,Z141⟩,⟨Z951,Z4152,Z951,Z951⟩,Z1798,Z2684⟩,⟨⟨(R Z417 u105 105),Z3823,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1146 71),(R u71 Z2002 71),(R u117 Z2835 117)⟩,⟨⟨Z578,Z3937,Z578,Z578⟩,(R (R (R u27 Z1348 27) u31 31) u59 59),Z2264,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4025,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u1 Z1650 1),(R u57 Z2502 57),Z3433⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3670,(R u70 Z271 70),(R u70 Z271 70)⟩,Z995,Z1836,(R u117 Z2727 117)⟩,⟨⟨Z454,Z3854,Z454,Z454⟩,Z1190,(R Z2063 u112 112),Z2862⟩,⟨⟨Z622,Z3958,Z622,Z622⟩,Z1455,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4049,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1704,Z2560,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z4103,Z876,Z876⟩,Z1745,Z2607⟩,⟨⟨(R u71 Z310 71),Z3749,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1065 6),Z1905,(R u126 (R u117 Z2781 117) 126)⟩,⟨⟨Z496,Z3898,Z496,Z496⟩,(R u121 Z1261 121),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2906⟩,⟨⟨(R u70 Z673 70),Z3984,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,(R u48 Z2392 48),Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3599,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z4126,Z911,Z911⟩,Z1775,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z373 1),Z3784,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1103 70),(R u7 Z1971 7),Z2811⟩,⟨⟨Z557,Z3919,Z557,Z557⟩,Z1307,(R (R Z2217 u105 105) u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z727 71),Z4008,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1583 u91 91) u96 96),(R Z2431 u112 112),Z3384⟩⟩,⟨⟨⟨Z164,Z3641,Z164,Z164⟩,⟨Z963,Z4162,Z963,Z963⟩,(R Z1821 u44 44),Z2688⟩,⟨⟨Z427,Z3827,Z427,Z427⟩,(R u71 Z1153 71),Z2011,Z2839⟩,⟨⟨Z596,Z3942,Z596,Z596⟩,Z1421,(R Z2271 u112 112),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨(R u1 Z795 1),Z4031,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1661,(R u121 (R u117 Z2519 117) 121),Z3439⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3706,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1001,Z1846,(R u117 Z2733 117)⟩,⟨⟨Z463,Z3861,Z463,Z463⟩,(R Z1213 u96 96),(R u57 Z2074 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3962,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1460,(R u48 (R u46 Z2330 46) 48),Z3295⟩,⟨⟨(R u65 Z837 65),Z4054,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1715,(R Z2566 u58 58),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z4109,Z886,Z886⟩,Z1751,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3760,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1074 6),(R u46 (R u6 Z1925 6) 46),(R u117 Z2785 117)⟩,⟨⟨(R Z521 u91 91),Z3903,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1286,Z2170,Z2910⟩,⟨⟨(R u7 Z688 7),Z3992,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,Z2399,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3615,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z4133,Z925,Z925⟩,Z1783,Z2676⟩,⟨⟨(R u1 Z383 1),Z3791,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R u7 Z1978 7),Z2815⟩,⟨⟨Z567,Z3925,Z567,Z567⟩,(R Z1319 u122 122),(R (R Z2222 u105 105) u123 123),Z3097⟩,⟨⟨Z735,Z4014,Z735,Z735⟩,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R u48 (R u46 Z2439 46) 48),Z3390⟩⟩,⟨⟨⟨Z190,Z3651,Z190,Z190⟩,(R (R Z977 u28 28) u52 52),Z1827,Z2692⟩,⟨⟨Z437,Z3831,Z437,Z437⟩,Z1163,Z2023,(R u117 Z2844 117)⟩,⟨⟨Z607,Z3946,Z607,Z607⟩,(R (R Z1426 u91 91) u96 96),Z2276,(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4037,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1679 65),(R u121 Z2528 121),Z3446⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3712,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1027 u5 5) u53 53),Z1850,(R u117 Z2745 117)⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,(R u57 Z1223 57),(R u57 Z2081 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3968,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,(R u48 (R u46 Z2340 46) 48),Z3318⟩,⟨⟨Z849,Z4060,Z849,Z849⟩,Z1722,Z2573,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z4114,Z896,Z896⟩,Z1758,Z2626⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3764,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R u126 Z2790 126)⟩,⟨⟨Z527,Z3907,Z527,Z527⟩,(R Z1294 u58 58),(R Z2192 u44 44),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z701 7),Z3996,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u126 Z1517 126),Z2420,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3619,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z945 u91 91),Z4139,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1794,Z2680⟩,⟨⟨(R u65 Z402 65),Z3816,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),(R u71 Z1994 71),(R Z2830 u53 53)⟩,⟨⟨Z574,Z3931,Z574,Z574⟩,(R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59),Z2257,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4020,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2488,Z3417⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3656,(R u6 Z261 6),(R u6 Z261 6)⟩,Z986,Z1831,Z2696⟩,⟨⟨Z446,Z3837,Z446,Z446⟩,(R u32 Z1174 32),Z2049,Z2849⟩,⟨⟨Z613,Z3952,Z613,Z613⟩,(R (R Z1451 u31 31) u61 61),(R u46 Z2283 46),Z3246⟩,⟨⟨(R u65 Z821 65),Z4042,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1695,Z2541,Z3491⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3718,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u117 Z1039 117),(R (R Z1876 u5 5) u53 53),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u27 Z477 27),Z3881,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1231 27) 57),(R u46 Z2122 46),Z2891⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3974,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1478 u125 125),(R u48 Z2383 48),Z3323⟩,⟨⟨Z858,Z4080,Z858,Z858⟩,Z1730,Z2583,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z4087,Z872,Z872⟩,Z1742,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z303 71),Z3735,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1057,(R u117 Z1892 117),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R u27 Z486 27),Z3886,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u121 Z1251 121),Z2158,Z2900⟩,⟨⟨(R u70 Z664 70),Z3981,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1483 32),(R u48 Z2388 48),Z3331⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3593,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z4122,Z905,Z905⟩,Z1772,(R Z2642 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3780,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1099 70),(R u7 Z1965 7),(R u126 Z2796 126)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3916,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1300,Z2201,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4003,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1576,Z2427,Z3378⟩⟩,⟨⟨⟨Z161,Z3632,Z161,Z161⟩,⟨Z952,Z4154,Z952,Z952⟩,Z1799,Z2685⟩,⟨⟨Z421,Z3824,Z421,Z421⟩,(R u71 Z1148 71),(R u71 Z2003 71),(R u117 Z2836 117)⟩,⟨⟨Z579,Z3938,Z579,Z579⟩,Z1415,Z2265,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4026,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u1 Z1655 1),(R u57 Z2503 57),Z3434⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3690,(R u70 Z272 70),(R u70 Z272 70)⟩,Z998,Z1839,(R u117 Z2729 117)⟩,⟨⟨Z457,Z3858,Z457,Z457⟩,Z1196,(R u57 Z2067 57),Z2863⟩,⟨⟨Z625,Z3959,Z625,Z625⟩,Z1456,(R (R Z2326 u110 110) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4051,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1705,(R (R Z2562 u52 52) u58 58),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z4104,Z878,Z878⟩,Z1746,Z2610⟩,⟨⟨(R u71 Z311 71),Z3754,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1069 6),(R u46 (R u6 Z1920 6) 46),(R u117 Z2782 117)⟩,⟨⟨Z504,Z3900,Z504,Z504⟩,(R Z1263 u91 91),(R (R Z2167 u105 105) u122 122),Z2907⟩,⟨⟨(R u70 Z676 70),Z3987,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1492 32),Z2393,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3602,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z913 27),Z4128,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1777,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z376 1),Z3786,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1105,(R u7 Z1974 7),Z2812⟩,⟨⟨Z561,Z3920,Z561,Z561⟩,Z1312,(R (R Z2219 u105 105) u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4009,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1584 u96 96),(R Z2432 u112 112),Z3385⟩⟩,⟨⟨⟨Z187,Z3642,Z187,Z187⟩,⟨(R (R Z973 u28 28) u52 52),Z4164,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R (R Z1823 u44 44) u52 52),Z2689⟩,⟨⟨Z431,Z3828,Z431,Z431⟩,(R u71 Z1155 71),(R u48 Z2016 48),Z2840⟩,⟨⟨Z599,Z3943,Z599,Z599⟩,(R (R Z1422 u91 91) u96 96),(R Z2272 u112 112),Z3211⟩,⟨⟨(R u1 Z798 1),Z4032,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1670 65),(R u121 Z2522 121),Z3441⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3707,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1002,Z1847,(R u117 Z2736 117)⟩,⟨⟨Z466,Z3862,Z466,Z466⟩,(R Z1215 u96 96),(R u57 Z2076 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z632 u69 69),Z3965,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1462,(R u48 (R u46 Z2331 46) 48),(R u126 Z3301 126)⟩,⟨⟨Z840,Z4056,Z840,Z840⟩,Z1716,(R (R Z2567 u52 52) u58 58),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z4110,Z889,Z889⟩,Z1752,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z315,Z3761,Z315,Z315⟩,(R u6 Z1076 6),(R u70 Z1935 70),(R u117 Z2786 117)⟩,⟨⟨(R Z524 u91 91),Z3904,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R Z1291 u28 28) u58 58),Z2183,Z2911⟩,⟨⟨(R u7 Z691 7),Z3993,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,Z2401,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3616,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z4134,Z928,Z928⟩,Z1784,Z2677⟩,⟨⟨(R u1 Z386 1),Z3792,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1120 7),(R u71 Z1988 71),Z2823⟩,⟨⟨Z568,Z3926,Z568,Z568⟩,(R Z1320 u122 122),Z2251,Z3098⟩,⟨⟨Z739,Z4015,Z739,Z739⟩,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R u48 Z2444 48),Z3412⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3652,(R u6 Z255 6),(R u6 Z255 6)⟩,Z979,Z1828,Z2693⟩,⟨⟨Z440,Z3832,Z440,Z440⟩,(R u32 Z1168 32),(R u48 Z2025 48),(R u117 Z2845 117)⟩,⟨⟨Z609,Z3947,Z609,Z609⟩,Z1428,(R u46 Z2277 46),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4038,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1682 65),(R u121 Z2529 121),Z3486⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3713,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1028 u5 5) u53 53),Z1851,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,(R u57 Z1225 57),(R u57 Z2083 57),Z2886⟩,⟨⟨(R u6 Z641 6),Z3971,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1471,(R u48 (R u46 Z2342 46) 48),Z3319⟩,⟨⟨Z852,Z4062,Z852,Z852⟩,Z1724,Z2577,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z4116,Z898,Z898⟩,Z1760,Z2627⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3773,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1091 70),(R u70 Z1947 70),Z2791⟩,⟨⟨Z528,Z3908,Z528,Z528⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z704 7),Z3997,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u126 Z1525 126),Z2421,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u91 91),Z4147,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1795,Z2681⟩,⟨⟨(R u65 Z405 65),Z3817,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),(R u71 Z1997 71),(R Z2832 u53 53)⟩,⟨⟨Z575,Z3932,Z575,Z575⟩,(R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59),Z2258,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u32 Z751 32),Z4021,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1640,(R u57 Z2490 57),Z3424⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3658,(R u6 Z262 6),(R u6 Z262 6)⟩,Z988,Z1833,Z2697⟩,⟨⟨Z450,Z3839,Z450,Z450⟩,(R u32 Z1178 32),(R Z2059 u112 112),Z2850⟩,⟨⟨Z616,Z3955,Z616,Z616⟩,(R (R Z1452 u31 31) u61 61),(R Z2302 u61 61),Z3247⟩,⟨⟨(R u65 Z824 65),Z4044,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1696,Z2547,Z3495⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3719,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u117 Z1043 117),(R u117 Z1884 117),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,(R u57 (R u27 Z1232 27) 57),(R u46 Z2124 46),Z2894⟩,⟨⟨(R u6 Z650 6),Z3977,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1479 u125 125),(R u48 Z2384 48),Z3324⟩,⟨⟨Z860,Z4081,Z860,Z860⟩,Z1731,Z2586,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z4089,Z873,Z873⟩,Z1743,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z308 71),Z3742,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1060 6),(R u117 Z1895 117),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨(R u27 Z490 27),Z3896,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u121 Z1252 121),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2902⟩,⟨⟨(R u70 Z667 70),Z3982,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1484 32),(R u48 Z2389 48),Z3333⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3596,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z907 27),Z4123,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1773,Z2643⟩,⟨⟨Z368,Z3782,Z368,Z368⟩,(R u70 Z1100 70),(R u7 Z1967 7),(R u126 Z2797 126)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3917,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1301,Z2203,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4004,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1581 u91 91) u96 96),(R Z2429 u112 112),Z3380⟩⟩,⟨⟨⟨Z162,Z3633,Z162,Z162⟩,⟨Z954,Z4155,Z954,Z954⟩,Z1803,Z2686⟩,⟨⟨Z424,Z3825,Z424,Z424⟩,(R u71 Z1150 71),(R u71 Z2004 71),Z2837⟩,⟨⟨Z580,Z3940,Z580,Z580⟩,Z1416,Z2269,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4028,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u1 Z1656 1),(R Z2511 u53 53),Z3436⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3696,(R u70 Z273 70),(R u70 Z273 70)⟩,Z999,Z1840,(R u117 Z2730 117)⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,Z1202,(R u57 Z2070 57),Z2869⟩,⟨⟨(R Z627 u69 69),Z3960,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1457,(R (R (R Z2327 u105 105) u110 110) u125 125),(R u126 Z3291 126)⟩,⟨⟨(R u65 Z834 65),Z4052,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1707,(R (R Z2563 u52 52) u58 58),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z4106,Z880,Z880⟩,Z1748,Z2613⟩,⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1071 6),(R u46 (R u6 Z1923 6) 46),(R u117 Z2783 117)⟩,⟨⟨Z507,Z3901,Z507,Z507⟩,Z1269,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2908⟩,⟨⟨(R Z682 u110 110),Z3988,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 Z1493 32),Z2394,Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z916 27),Z4129,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1778,Z2674⟩,⟨⟨(R u1 Z379 1),Z3787,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,(R u7 Z1976 7),Z2813⟩,⟨⟨Z562,Z3921,Z562,Z562⟩,(R Z1317 u122 122),(R (R Z2220 u105 105) u123 123),Z3095⟩,⟨⟨(R u71 Z730 71),Z4010,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1585 u91 91) u96 96),(R Z2433 u112 112),Z3386⟩⟩,⟨⟨⟨Z188,Z3644,Z188,Z188⟩,⟨(R (R Z975 u28 28) u52 52),Z4166,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R (R Z1824 u44 44) u52 52),Z2690⟩,⟨⟨Z433,Z3829,Z433,Z433⟩,(R u71 Z1156 71),(R u48 Z2019 48),Z2841⟩,⟨⟨(R Z601 u5 5),Z3944,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1423 u91 91) u96 96),(R Z2274 u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4034,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u65 Z1673 65),(R u121 Z2523 121),Z3443⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3708,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1003,Z1848,(R u117 Z2738 117)⟩,⟨⟨Z468,Z3863,Z468,Z468⟩,Z1216,(R u57 Z2078 57),(R Z2883 u64 64)⟩,⟨⟨Z633,Z3966,Z633,Z633⟩,Z1465,(R u48 (R u46 Z2333 46) 48),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z845,Z4057,Z845,Z845⟩,Z1718,Z2568,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z4112,Z892,Z892⟩,Z1754,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3762,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1077 6),(R u70 Z1938 70),(R u126 (R u117 Z2787 117) 126)⟩,⟨⟨(R Z525 u91 91),Z3905,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1292 u28 28) u58 58),Z2188,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z695 7),Z3994,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u126 Z1514 126),Z2408,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3617,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z4136,Z931,Z931⟩,Z1786,Z2678⟩,⟨⟨(R u65 Z396 65),Z3810,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),(R u71 Z1991 71),Z2824⟩,⟨⟨Z569,Z3927,Z569,Z569⟩,(R Z1321 u122 122),Z2252,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u32 Z745 32),Z4016,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),(R u48 (R u46 Z2450 46) 48),Z3413⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3653,(R u6 Z256 6),(R u6 Z256 6)⟩,Z980,Z1829,Z2694⟩,⟨⟨Z442,Z3833,Z442,Z442⟩,Z1170,(R u48 Z2028 48),(R u117 Z2846 117)⟩,⟨⟨Z610,Z3948,Z610,Z610⟩,(R Z1449 u31 31),(R u46 Z2280 46),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4039,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1687 u105 105),(R u121 (R u117 Z2531 117) 121),Z3488⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3715,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u117 Z1034 117),Z1852,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z473,Z3875,Z473,Z473⟩,(R u57 Z1226 57),Z2086,Z2888⟩,⟨⟨(R u6 Z644 6),Z3972,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1476 u125 125),(R (R u46 Z2354 46) u62 62),Z3320⟩,⟨⟨Z854,Z4078,Z854,Z854⟩,Z1725,Z2579,Z3517⟩⟩⟩,⟨⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨(R u27 Z900 27),Z4117,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1763,Z2630⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3775,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1093 70),(R u70 Z1950 70),Z2792⟩,⟨⟨Z529,Z3911,Z529,Z529⟩,Z1296,(R (R Z2194 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z714 71),Z3998,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1526 126),Z2422,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3623,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u91 91),Z4149,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1796,Z2682⟩,⟨⟨(R u65 Z408 65),Z3820,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1142 71),(R u71 Z1999 71),(R u117 Z2833 117)⟩,⟨⟨Z576,Z3933,Z576,Z576⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2259,(R Z3103 u123 123)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4022,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u1 Z1644 1),(R u57 Z2496 57),Z3425⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3660,(R u6 Z263 6),(R u6 Z263 6)⟩,Z991,Z1834,Z2698⟩,⟨⟨Z451,Z3840,Z451,Z451⟩,(R u32 Z1181 32),(R Z2061 u112 112),Z2857⟩,⟨⟨Z618,Z3956,Z618,Z618⟩,(R Z1453 u61 61),Z2317,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z826 65),Z4045,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1699,Z2548,Z3496⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3721,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u117 Z1045 117),(R u117 Z1886 117),Z2753⟩,⟨⟨(R u27 Z480 27),Z3883,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1234 57),Z2126,Z2896⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3978,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1480 u125 125),(R u48 Z2385 48),Z3325⟩,⟨⟨Z863,Z4083,Z863,Z863⟩,Z1733,(R Z2588 u122 122),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3563,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z4102,Z875,Z875⟩,Z1744,Z2594⟩,⟨⟨(R u71 Z309 71),Z3746,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1063 6),(R Z1900 u69 69),(R u117 Z2780 117)⟩,⟨⟨(R u27 Z493 27),Z3897,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u121 Z1260 121),(R (R Z2165 u105 105) u110 110),Z2905⟩,⟨⟨(R u70 Z670 70),Z3983,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R u48 Z2390 48),Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3598,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z909 27),Z4125,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1774,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3783,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1102 70),(R u7 Z1968 7),Z2806⟩,⟨⟨Z556,Z3918,Z556,Z556⟩,Z1303,Z2214,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4007,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1582 u91 91) u96 96),(R Z2430 u112 112),Z3382⟩⟩,⟨⟨⟨Z163,Z3635,Z163,Z163⟩,⟨Z957,Z4157,Z957,Z957⟩,(R (R Z1820 u44 44) u52 52),Z2687⟩,⟨⟨Z425,Z3826,Z425,Z425⟩,(R u71 Z1152 71),Z2005,Z2838⟩,⟨⟨Z590,Z3941,Z590,Z590⟩,Z1417,(R Z2270 u112 112),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z792,Z4029,Z792,Z792⟩,(R u1 Z1659 1),(R u121 Z2516 121),Z3437⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3699,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1000,Z1841,(R u117 Z2732 117)⟩,⟨⟨Z460,Z3860,Z460,Z460⟩,(R Z1210 u96 96),(R u57 Z2072 57),Z2875⟩,⟨⟨(R Z628 u69 69),Z3961,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1459,(R (R Z2328 u105 105) u125 125),(R u126 Z3292 126)⟩,⟨⟨(R u65 Z835 65),Z4053,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1710,(R (R Z2565 u52 52) u58 58),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z4107,Z884,Z884⟩,Z1749,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3758,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),(R u6 Z1924 6),(R u126 (R u117 Z2784 117) 126)⟩,⟨⟨Z513,Z3902,Z513,Z513⟩,Z1274,(R (R Z2169 u110 110) u122 122),Z2909⟩,⟨⟨Z686,Z3991,Z686,Z686⟩,(R Z1506 u62 62),Z2398,Z3351⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨Z921,Z4131,Z921,Z921⟩,Z1780,Z2675⟩,⟨⟨(R u1 Z382 1),Z3789,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1113 7),(R u7 Z1977 7),Z2814⟩,⟨⟨Z563,Z3922,Z563,Z563⟩,(R Z1318 u122 122),(R Z2221 u123 123),Z3096⟩,⟨⟨(R u71 Z732 71),Z4013,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1601 32),(R u48 (R u46 Z2437 46) 48),Z3388⟩⟩,⟨⟨⟨Z189,Z3645,Z189,Z189⟩,(R (R Z976 u28 28) u52 52),(R (R Z1825 u44 44) u52 52),Z2691⟩,⟨⟨Z434,Z3830,Z434,Z434⟩,Z1158,(R u48 Z2022 48),(R u117 Z2843 117)⟩,⟨⟨(R Z602 u5 5),Z3945,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1424 u91 91) u96 96),(R Z2275 u112 112),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4036,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u65 Z1676 65),(R u121 (R u117 Z2525 117) 121),Z3445⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3710,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1004,Z1849,(R u117 Z2739 117)⟩,⟨⟨Z469,Z3864,Z469,Z469⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2080 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3967,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1466,(R u46 Z2334 46),Z3317⟩,⟨⟨Z847,Z4059,Z847,Z847⟩,Z1721,Z2570,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z4113,Z894,Z894⟩,Z1757,Z2623⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3763,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1086 70),(R u70 Z1941 70),(R u126 (R u117 Z2788 117) 126)⟩,⟨⟨(R Z526 u91 91),Z3906,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z697 7),Z3995,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u126 Z1516 126),Z2419,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3618,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z4137,Z937,Z937⟩,Z1789,Z2679⟩,⟨⟨(R u65 Z399 65),Z3811,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),(R u71 Z1993 71),(R Z2829 u53 53)⟩,⟨⟨Z573,Z3928,Z573,Z573⟩,(R u27 Z1336 27),Z2253,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u48 Z746 48),Z4018,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3415⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3654,(R u6 Z257 6),(R u6 Z257 6)⟩,Z985,Z1830,Z2695⟩,⟨⟨Z443,Z3835,Z443,Z443⟩,(R u32 Z1172 32),Z2034,(R u117 Z2847 117)⟩,⟨⟨Z612,Z3951,Z612,Z612⟩,(R (R Z1450 u31 31) u61 61),(R u46 Z2281 46),Z3245⟩,⟨⟨Z814,Z4041,Z814,Z814⟩,Z1693,(R u121 (R u117 Z2532 117) 121),Z3489⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3716,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u117 Z1037 117),(R (R Z1875 u5 5) u53 53),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z474,Z3880,Z474,Z474⟩,(R u57 (R u27 Z1229 27) 57),Z2117,Z2890⟩,⟨⟨(R u6 Z647 6),Z3973,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1477 u125 125),Z2382,Z3321⟩,⟨⟨Z856,Z4079,Z856,Z856⟩,Z1727,Z2580,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3589,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z4119,Z902,Z902⟩,Z1768,Z2636⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3776,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1095 70),(R Z1952 u110 110),(R u126 Z2793 126)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3912,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1297,(R (R Z2195 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4001,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1528 u96 96),Z2424,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3625,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u91 91),Z4150,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1797,Z2683⟩,⟨⟨(R u65 Z411 65),Z3821,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1144 71),(R u71 Z2000 71),(R u117 Z2834 117)⟩,⟨⟨Z577,Z3934,Z577,Z577⟩,(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59),Z2263,(R u126 Z3199 126)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4023,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u1 Z1649 1),(R u57 Z2497 57),Z3432⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3661,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z993,Z1835,Z2699⟩,⟨⟨Z453,Z3841,Z453,Z453⟩,Z1186,(R Z2062 u112 112),Z2859⟩,⟨⟨Z619,Z3957,Z619,Z619⟩,(R (R Z1454 u31 31) u61 61),(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4047,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1701,Z2551,Z3498⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3722,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u117 Z1048 117),Z1889,Z2765⟩,⟨⟨Z481,Z3884,Z481,Z481⟩,(R u57 Z1235 57),(R u46 Z2135 46),Z2897⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3979,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1481,(R u48 Z2386 48),Z3327⟩,⟨⟨Z866,Z4084,Z866,Z866⟩,Z1736,(R Z2589 u122 122),Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2113963 ok2113963)
