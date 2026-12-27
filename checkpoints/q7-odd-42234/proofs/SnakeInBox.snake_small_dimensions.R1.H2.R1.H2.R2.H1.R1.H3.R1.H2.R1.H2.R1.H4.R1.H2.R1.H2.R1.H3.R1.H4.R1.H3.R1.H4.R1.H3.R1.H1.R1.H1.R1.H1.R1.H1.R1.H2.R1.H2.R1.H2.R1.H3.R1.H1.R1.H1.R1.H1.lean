import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2443422 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (lf 1053944579064430763) (lf 1679437) (lf 132507192090831)) (node (node (lf 810733705035423890) (lf 128655343566906) (lf 810733705035423890) (lf 810733705035423890)) (lf 3557187619) (lf 121510599237829) (lf 2072701)) (node (lf 14832607389) (lf 855787295844221082) (lf 7181475939) (lf 3244301)) (node (lf 99517145063587) (lf 175925887369248) (lf 129207851638955) (lf 3440961))) (node (node (node (lf 147339658756124) (lf 3416479) (lf 147339658756124) (lf 147339658756124)) (lf 12684992683) (lf 15906611405) (lf 1657386792661942320)) (node (node (lf 1261025489527668744) (lf 1966192) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11363464594523139899412) (lf 50033349713947) (lf 210015244632126)) (node (lf 14966595743) (lf 8389107765) (lf 1603340847750594628) (lf 3277079)) (node (lf 2751782947) (lf 6778560579) (lf 68727060930661) (lf 3391829))) (node (node (node (lf 5570207763) (lf 1245208) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 14966972619) (lf 9445818463007429755056)) (node (node (lf 50031738740763) (lf 138554169589866) (lf 50031738740763) (lf 50031738740763)) (lf 4228177943) (lf 121510733455517) (lf 1153061708849987774)) (node (lf 10805821592) (lf 1135011022027194524) (lf 1062975421309026468) (lf 3424553)) (node (lf 128104984289447) (lf 125358554316997) (lf 139104127639757) (lf 3514795))) (node (node (node (lf 29139004497941) (lf 136350717116456) (lf 29139004497941) (lf 29139004497941)) (lf 26941189365801) (lf 14027440332) (lf 3080313)) (node (lf 1286173) (lf 11584834534455804051498) (lf 69825364451407) (lf 3260675)) (node (lf 12013887651) (lf 8523341871) (lf 131957033566376) (lf 3424565)) (node (lf 58827831894059) (lf 58829979639883) (lf 7584211051) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 7315529805) (lf 140203773485263)) (node (node (lf 1677910035) (lf 139650460008506) (lf 1677910035) (lf 1677910035)) (lf 417811) (lf 120960776315076) (lf 208915598770236)) (node (lf 2214846487) (lf 1548349) (lf 811075) (lf 3162383)) (node (lf 125906229436579) (lf 5570601027) (lf 1062978719843958954) (lf 3547567))) (node (node (node (lf 13691617436) (lf 3539325) (lf 13691617436) (lf 13691617436)) (lf 15906250925) (lf 5436465223) (lf 132507192107185)) (node (node (lf 119307280490633) (lf 125358956118106) (lf 119307280490633) (lf 119307280490633)) (lf 103915996995733) (lf 1558295504352788506) (lf 141304358953199)) (node (lf 12819095703) (lf 68723570810909) (lf 128108474425541) (lf 3162395)) (node (lf 385063) (lf 5704884293) (lf 68727060930605) (lf 3539285))) (node (node (node (lf 5570256915) (lf 131951596797976) (lf 5570256915) (lf 5570256915)) (lf 11879702699) (lf 16040845519) (lf 203416228479026)) (node (node (lf 102815008792731) (lf 139654083887216) (lf 102815008792731) (lf 102815008792731)) (lf 170428463366166) (lf 139103053717661) (lf 141304359002353)) (node (lf 2885984291) (lf 4228341791) (lf 7449665575) (lf 3195179)) (node (lf 128105521160357) (lf 1630402) (lf 132507057823917) (lf 3424613))) (node (node (node (lf 10182836931263069331474) (lf 116560312827956) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7583703081) (lf 5704933443) (lf 136905775456473)) (node (lf 2214830101) (lf 11584834533905444192282) (lf 140202699612319) (lf 3416479)) (node (lf 29139809902627) (lf 105015844126878) (lf 59930565173323) (lf 3359031)) (node (lf 10994736881380318609451) (lf 113813212455107) (lf 7584211023) (lf 3342701)))) (node (node (node (node (lf 2751668233) (lf 3449251) (lf 2751668233) (lf 2751668233)) (lf 4094042157) (lf 13758980293) (lf 1080995317913600174)) (node (node (lf 10201784466) (lf 128657088397396) (lf 10201784466) (lf 10201784466)) (lf 12148170899) (lf 990910679573102740) (lf 141304224522429)) (node (lf 6375596059) (lf 8389107771) (lf 15772459235) (lf 3293455)) (node (lf 125906229502117) (lf 13356277955) (lf 68727060930667) (lf 3162443))) (node (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 6375989323) (lf 141303419314385)) (node (node (lf 7969714099905612644488) (lf 138553095848026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973625493) (lf 122610245001371) (lf 141304358887615)) (node (lf 1318945) (lf 139100906021037) (lf 125909316706469) (lf 3359007)) (node (lf 11678310562) (lf 117111747289283) (lf 110016824881924623630434348) (lf 3490139))) (node (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 663631) (lf 16510632114)) (node (lf 120409073885339) (lf 136901614182553) (lf 1135028616763637916) (lf 141304291885296)) (node (lf 6644129827) (lf 1040447) (lf 196819963920422) (lf 3326251)) (node (lf 6789194545579406164104) (lf 5436399625) (lf 139104127590573) (lf 3408231))) (node (node (node (lf 117108257235091) (lf 128654940913716) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 12470404363979179180050) (lf 141303956185273)) (node (lf 10537361557) (lf 103916399648939) (lf 139652943691934) (lf 3547567)) (node (lf 29140078370853) (lf 139650795946142) (lf 13355938164155175485482) (lf 3522871)) (node (lf 129204227498147) (lf 129206375243971) (lf 8523735147) (lf 3375473)))) (node (node (node (node (lf 1376393) (lf 3187075) (lf 1376393) (lf 1376393)) (lf 7315365933) (lf 14832771277) (lf 62129856946257)) (node (node (lf 18143619768341) (lf 139652204838996) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 16644776088) (lf 139104060407996)) (node (lf 86441664369572614550798358) (lf 68723570860077) (lf 15772442787) (lf 3227925)) (node (lf 1026919682631049378) (lf 15235375299) (lf 59930565189709) (lf 3391821))) (node (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 14027448523) (lf 9445818464107210014896)) (node (node (lf 7969822190145161560200) (lf 138553766936676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828761849185206420) (lf 120960977551514) (lf 140204310257855)) (node (lf 270365) (lf 851282596235411612) (lf 130307497435301) (lf 3227941)) (node (lf 1333088032240467976) (lf 116561924366530) (lf 132507057873069) (lf 3408225))) (node (node (node (lf 1220629) (lf 119858042454056) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 7583965261) (lf 3080313)) (node (lf 120409073868947) (lf 136351858360472) (lf 8523604059) (lf 3187075)) (node (lf 15235063971) (lf 4228341791) (lf 136904835899561) (lf 3260721)) (node (lf 8560118009301034123400) (lf 180325276221448) (lf 9298240007368015970476) (lf 3359083))) (node (node (node (lf 99516339658901) (lf 139650057355316) (lf 99516339658901) (lf 99516339658901)) (lf 131953275027624) (lf 186922681647124) (lf 1153058410315186360)) (node (lf 12684894365) (lf 105015911276699) (lf 193520355377184) (lf 3227913)) (node (lf 10773132750418941878306) (lf 175926021685296) (lf 130307900137643) (lf 3522875)) (node (lf 129205167055019) (lf 129207314800843) (lf 8523735119) (lf 3482023))))) (node (node (node (node (node (lf 548883) (lf 3473779) (lf 548883) (lf 548883)) (lf 1053944578930204834) (lf 5436448843) (lf 132507192090799)) (node (node (lf 954848893111279762) (lf 131953878499386) (lf 954848893111279762) (lf 954848893111279762)) (lf 3557187603) (lf 121510599237781) (lf 25502392428)) (node (lf 8117414157133615939732) (lf 855787295844155546) (lf 6778806339) (lf 3260685)) (node (lf 125905424130211) (lf 1597507) (lf 1071986469458690250) (lf 3473729))) (node (node (node (lf 1417373) (lf 3441021) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 8707854109071898132676) (lf 1657386792527724592)) (node (node (lf 101715094462613) (lf 2031736) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674136010772) (lf 1558297154224275530) (lf 210015244501054)) (node (lf 10671579287) (lf 8389107757) (lf 1603340847750594596) (lf 3424537)) (node (lf 3154452519) (lf 46734412128323) (lf 62129722662989) (lf 3424597))) (node (node (node (lf 1812127763) (lf 119856968712216) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 16040714443) (lf 811091)) (node (node (lf 50031738707987) (lf 139653681234026) (lf 50031738707987) (lf 50031738707987)) (lf 170428463464486) (lf 139103053766861) (lf 1153061708313116862)) (node (lf 10805805208) (lf 1564735) (lf 1062977070777794724) (lf 3457321)) (node (lf 128105521160359) (lf 1630279) (lf 139104127639725) (lf 3539297))) (node (node (node (lf 46731190542357) (lf 138549740404776) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 16107839694) (lf 141303956300009)) (node (lf 2214830107) (lf 11584834534455804051482) (lf 69825364451359) (lf 3293443)) (node (lf 15235113123) (lf 8523341855) (lf 136355080077480) (lf 3473717)) (node (lf 58827831861283) (lf 58829979607107) (lf 69826572574827) (lf 3195245)))) (node (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 7315497029) (lf 140203773485231)) (node (node (lf 2080579607) (lf 1736788) (lf 2080579607) (lf 2080579607)) (lf 3959840787) (lf 120960776315028) (lf 208915598770236)) (node (lf 4228128799) (lf 4094124085) (lf 811043) (lf 3211535)) (node (lf 99517413531813) (lf 6644342851) (lf 1071985919098699946) (lf 3408201))) (node (node (node (lf 647199) (lf 3359103) (lf 647199) (lf 647199)) (lf 12684992677) (lf 6376005711) (lf 141303419363561)) (node (node (lf 119309428007061) (lf 128657491050586) (lf 119309428007061) (lf 119309428007061)) (lf 99517816152213) (lf 122610379350219) (lf 141304358953183)) (node (lf 14966579351) (lf 103916399665325) (lf 128108474425509) (lf 3195163)) (node (lf 96218610196643) (lf 6778626117) (lf 68726792429645) (lf 3359067))) (node (node (node (lf 10134659219) (lf 136349643374616) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 8781650092566125297862) (lf 2023651)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 1135028616763703500) (lf 141304358969585)) (node (lf 2886000675) (lf 8523341883) (lf 196819964149830) (lf 3244331)) (node (lf 128104447385737) (lf 1687751) (lf 139104396091597) (lf 3457381))) (node (node (node (lf 10182981046451145187346) (lf 1474612) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11216124826914795126824) (lf 5704933395) (lf 136905775456441)) (node (lf 4093911069) (lf 105016045559987) (lf 139652943790286) (lf 3449251)) (node (lf 55528088969251) (lf 139650796044462) (lf 61030076801067) (lf 3408183)) (node (lf 102816082665643) (lf 120410416455883) (lf 7584210991) (lf 3285391)))) (node (node (node (node (lf 145138219417609) (lf 3473785) (lf 145138219417609) (lf 145138219417609)) (lf 7315267629) (lf 14832738507) (lf 1144046262788145326)) (node (node (lf 10604445847) (lf 131955623329876) (lf 10604445847) (lf 10604445847)) (lf 12550824099) (lf 136903762026649) (lf 140754468831452)) (node (lf 4228112407) (lf 33539064504365) (lf 15369789635) (lf 3326223)) (node (lf 810742502202319010) (lf 13624713411) (lf 62129722712141) (lf 3195211))) (node (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 6375989319) (lf 141303419314353)) (node (node (lf 7969822190145161576596) (lf 128658162139236) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996881045) (lf 122060556427466) (lf 141304358756543)) (node (lf 2214846489) (lf 139100906021021) (lf 130307766132933) (lf 3522851)) (node (lf 1384489) (lf 125907840311491) (lf 132507057873125) (lf 3318163))) (node (node (node (lf 12013723795) (lf 102265856147496) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 7583965263) (lf 17114800375)) (node (lf 102815008776339) (lf 101716906541208) (lf 1135028616360984732) (lf 141304291852528)) (node (lf 87650737709102135901454371) (lf 8523341871) (lf 1612349146315407398) (lf 3522861)) (node (lf 8560118009301034123428) (lf 5436383241) (lf 9298240007368016167116) (lf 3424615))) (node (node (node (lf 99516339626131) (lf 131953475846196) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 1744981) (lf 141303956054201)) (node (lf 12684861595) (lf 103916399648923) (lf 6376005665) (lf 3383707)) (node (lf 55528357437477) (lf 4228358193) (lf 131407546245323) (lf 3359035)) (node (lf 129205167038635) (lf 129207314784459) (lf 7449960527) (lf 3408241)))) (node (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (lf 90673421238059478307651620) (lf 15906513101) (lf 62129856946225)) (node (node (lf 18143619751945) (lf 1785946) (lf 18143619751945) (lf 18143619751945)) (lf 1387141674136125476) (lf 1794139) (lf 2089087)) (node (lf 10805829787) (lf 68723570860061) (lf 1053967672365564066) (lf 3277077)) (node (lf 1026919682631073957) (lf 1017924579749298371) (lf 59930565189677) (lf 3277139))) (node (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 14027448519) (lf 8892402629997261095088)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 122060489179290) (lf 140203773386943)) (node (lf 270361) (lf 1135011022429913260) (lf 1062977070778040516) (lf 3309861)) (node (lf 1333091880732508168) (lf 125358017388738) (lf 139104127639781) (lf 3440993))) (node (node (node (lf 29138736029715) (lf 125355600674856) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 7583965261) (lf 3080313)) (node (lf 837756402579759250) (lf 1531963) (lf 6376087583) (lf 3195139)) (node (lf 11476983971) (lf 8523341883) (lf 136905372803241) (lf 3309873)) (node (lf 8560118009301034107016) (lf 1663051) (lf 9298226494919463764140) (lf 3391851))) (node (node (node (lf 117108525703317) (lf 116560715481146) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 1531270608053633044) (lf 1153058410315055288)) (node (lf 14832378013) (lf 105015911211163) (lf 23622975520) (lf 3260681)) (node (lf 10773348923201055662114) (lf 175926021685280) (lf 131407411962059) (lf 3350935)) (node (lf 129205167022243) (lf 129207314768067) (lf 8523735087) (lf 3506545))))) (node (node (node (node (node (lf 141841429446674) (lf 3506547) (lf 141841429446674) (lf 141841429446674)) (lf 1053944579064422562) (lf 7315497035) (lf 140203907735759)) (node (node (lf 954862087519248530) (lf 136351925076026) (lf 954862087519248530) (lf 954862087519248530)) (lf 483379) (lf 119311307415701) (lf 208915598770236)) (node (lf 1302559) (lf 846779546229620890) (lf 6778806307) (lf 3293453)) (node (lf 99517413499043) (lf 4765294659) (lf 1071986469458690218) (lf 3506497))) (node (node (node (lf 1679517) (lf 3473789) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 1695823) (lf 132507192107241)) (node (node (lf 119307280507017) (lf 2064508) (lf 119307280507017) (lf 119307280507017)) (lf 101716973740197) (lf 1558297154224275482) (lf 1720444884026638398)) (node (lf 12819095707) (lf 8389107741) (lf 1603336999258325028) (lf 3490073)) (node (lf 335911) (lf 55530505150531) (lf 62129722662957) (lf 3473749))) (node (node (node (lf 5570224147) (lf 125354526933016) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 14966972615) (lf 811059)) (node (node (lf 10404224882845128286226) (lf 136355548954736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 170428463464470) (lf 139103053766813) (lf 1148553160883421374)) (node (lf 1335331) (lf 516155) (lf 7449894951) (lf 3522857)) (node (lf 128104447402121) (lf 581699) (lf 139104396091621) (lf 3375461))) (node (node (node (lf 46732801155093) (lf 139649252048936) (lf 46732801155093) (lf 46732801155093)) (lf 7583703087) (lf 16107839692) (lf 141303956299993)) (node (lf 1946378261) (lf 11584834534455803985946) (lf 12913288357382577569822) (lf 3326211)) (node (lf 8338730055520019054755) (lf 140200551866543) (lf 136355549880488) (lf 3506485)) (node (lf 10994520702001000833058) (lf 12175256455500821782594) (lf 62129856929871) (lf 3244397)))) (node (node (node (node (lf 13020446866) (lf 3408249) (lf 13020446866) (lf 13020446866)) (lf 4094009387) (lf 12249124497688531386436) (lf 1144046262788374734)) (node (node (lf 1252017190694215698) (lf 119860995244116) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12550840499) (lf 118761551593620) (lf 141304224653533)) (node (lf 6375612447) (lf 4094124077) (lf 7181459523) (lf 3244303)) (node (lf 125905692598437) (lf 5033746499) (lf 1941613) (lf 3424585))) (node (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (lf 15906218149) (lf 7449747535) (lf 132507192074417)) (node (node (lf 119307817394313) (lf 131956025983066) (lf 119307817394313) (lf 119307817394313)) (lf 103916265447589) (lf 122610379350171) (lf 141304358953151)) (node (lf 14966841503) (lf 103916399665309) (lf 130307497681093) (lf 3244315)) (node (lf 11275657378) (lf 6778691653) (lf 68726792429613) (lf 3391835))) (node (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 1712209) (lf 2023603)) (node (node (lf 102814874558611) (lf 139654620758136) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 995415378645057692) (lf 141304224751857)) (node (lf 3422871587) (lf 516143) (lf 196819964149798) (lf 3260715)) (node (lf 128105521225897) (lf 5436399685) (lf 139104396091565) (lf 3539301))) (node (node (node (lf 10182981059645553156114) (lf 119858847760436) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 97318524526761) (lf 6107586627) (lf 136905775325369)) (node (lf 4093878293) (lf 105016045559979) (lf 122610177917086) (lf 3482023)) (node (lf 29140078338083) (lf 139650796044446) (lf 13355938164705535475786) (lf 3424567)) (node (lf 129204361732267) (lf 129206509478091) (lf 69826572574799) (lf 3309935)))) (node (node (node (node (lf 11275534473) (lf 3506553) (lf 11275534473) (lf 11275534473)) (lf 4094009381) (lf 15906480331) (lf 1144045712696787118)) (node (node (lf 10604437650) (lf 136353669906516) (lf 10604437650) (lf 10604437650)) (lf 12550824083) (lf 16644776148) (lf 140754468831420)) (node (lf 6375596055) (lf 33539064504349) (lf 15369789603) (lf 3178773)) (node (lf 1026915284316102818) (lf 15235326147) (lf 62129722712109) (lf 3244363))) (node (node (node (lf 1695919) (lf 3506559) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 7449731143) (lf 132506789224625)) (node (node (lf 7969822186296669536392) (lf 131956697071716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571364) (lf 122060556427418) (lf 140204310388959)) (node (lf 270367) (lf 139100905971885) (lf 130307766132901) (lf 3178789)) (node (lf 26940786663461) (lf 125908377182403) (lf 139104396091627) (lf 3342687))) (node (node (node (lf 12013756563) (lf 116559507521576) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 7583965263) (lf 17047683319)) (node (lf 120407194820755) (lf 136351858458792) (lf 1826911) (lf 141304157634800)) (node (lf 11476967587) (lf 8523341855) (lf 136905372803301) (lf 3178801)) (node (lf 8560081976655523119240) (lf 180325276237892) (lf 9298240007368016167084) (lf 3457383))) (node (node (node (lf 117108525670547) (lf 136351522422836) (lf 117108525670547) (lf 117108525670547)) (lf 97318457409704) (lf 46734814781461) (lf 136904835801273)) (node (lf 14832345243) (lf 103916399583387) (lf 23623090256) (lf 3178761)) (node (lf 55528894308389) (lf 4228259873) (lf 131407546245291) (lf 3391803)) (node (lf 102816082649251) (lf 120410416439491) (lf 7449960495) (lf 3441009)))) (node (node (node (node (lf 630813) (lf 3375485) (lf 630813) (lf 630813)) (lf 11879686315) (lf 14832738501) (lf 1657386792662171728)) (node (node (lf 1261025489527685140) (lf 1867876) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136125460) (lf 52232909905995) (lf 69826438225983)) (node (lf 10805829783) (lf 4094074925) (lf 1876069) (lf 3211543)) (node (lf 1368103) (lf 1613893) (lf 68726792478797) (lf 3342675))) (node (node (node (lf 1812111379) (lf 102264782405656) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 32437673631771) (lf 131957099724906) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163456660) (lf 121510733455565) (lf 1153061708850118878)) (node (lf 88521357631641) (lf 1135011022429913244) (lf 1062977070778040484) (lf 3326245)) (node (lf 1333091880732491784) (lf 125358554259650) (lf 130307900350669) (lf 3473761))) (node (node (node (lf 46730922074131) (lf 128654135607336) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 925777) (lf 3080313)) (node (lf 981871590655615122) (lf 34638710399019) (lf 8523604047) (lf 3219847)) (node (lf 12013854883) (lf 69823216705583) (lf 136355549880548) (lf 3375413)) (node (lf 1400875) (lf 43435877294147) (lf 9298240007367613317292) (lf 3441003))) (node (node (node (lf 117110136316053) (lf 1523770) (lf 117110136316053) (lf 117110136316053)) (lf 434227) (lf 1531270608053633044) (lf 1121531562716496056)) (node (lf 12684861589) (lf 102816351084699) (lf 1859683) (lf 3178765)) (node (lf 10773348927599370608674) (lf 1441185969645944864) (lf 131407411962027) (lf 3375425)) (node (lf 837765199746654370) (lf 981897982156300482) (lf 110621361578709332567638062) (lf 3359091))))) (node (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 5436448837) (lf 140203907735727)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 417827) (lf 121510330671253) (lf 25502392380)) (node (lf 2214846491) (lf 855786745484361882) (lf 876643) (lf 3326221)) (node (lf 125905692565667) (lf 5033730115) (lf 1071986469458493610) (lf 3522881))) (node (node (node (lf 1679533) (lf 3506557) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 5436465227) (lf 141303419363565)) (node (node (lf 119309428007063) (lf 2080894) (lf 119309428007063) (lf 119309428007063)) (lf 101716973740181) (lf 1558297154224209946) (lf 1720444884026638398)) (node (lf 14966579355) (lf 68723570810925) (lf 13134568224772871192612) (lf 3522841)) (node (lf 319523) (lf 55531042021443) (lf 68727060930637) (lf 3490133))) (node (node (node (lf 3422773267) (lf 128653061865496) (lf 3422773267) (lf 3422773267)) (lf 7449600047) (lf 16040714439) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 138554572243056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 170427658059798) (lf 139103053717709) (lf 141304359002361)) (node (lf 2617548835) (lf 4228341807) (lf 6644359207) (lf 3162411)) (node (lf 101716705222821) (lf 647239) (lf 132507057823949) (lf 3391845))) (node (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (lf 7583703085) (lf 6107603027) (lf 141303956299961)) (node (lf 4093878299) (lf 11584825526706189451290) (lf 140202699612367) (lf 3350935)) (node (lf 1351717) (lf 140200551866527) (lf 1925227) (lf 3522869)) (node (lf 10994736874783114616866) (lf 12175328513094859710530) (lf 8523751535) (lf 3309933)))) (node (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 14027432139) (lf 1144046262788374702)) (node (node (lf 87421443301523) (lf 125358553464916) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 120960574849172) (lf 141304224653501)) (node (lf 2080595991) (lf 4094124061) (lf 7181459491) (lf 3260687)) (node (lf 125906229469349) (lf 6644392003) (lf 62129722712165) (lf 3457353))) (node (node (node (lf 148439304618014) (lf 3408255) (lf 148439304618014) (lf 148439304618014)) (lf 15906349229) (lf 5302214727) (lf 141303419347177)) (node (node (lf 6789122479188201341064) (lf 136354072559706) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 121510733373595) (lf 141304358887647)) (node (lf 8191210140627843104918) (lf 139100906021045) (lf 130307497681061) (lf 3277083)) (node (lf 11678318759) (lf 55531042086981) (lf 110016382146554406048989228) (lf 3440987))) (node (node (node (lf 12013707411) (lf 139648178307096) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 5436465229) (lf 1859763)) (node (node (lf 120407060603027) (lf 139654889193596) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 1135028616763703452) (lf 141304291885304)) (node (lf 6644097059) (lf 516127) (lf 196819158614054) (lf 3309867)) (node (lf 128105521160329) (lf 4765294601) (lf 139104127590605) (lf 3359079))) (node (node (node (lf 99516071190675) (lf 125356405981236) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 6107586579) (lf 141303956185305)) (node (lf 10805813403) (lf 105016045559963) (lf 139652943790238) (lf 3514795)) (node (lf 55528894275619) (lf 1144019321196232862) (lf 13355938164705535475754) (lf 3473719)) (node (lf 102815948431523) (lf 120410282221763) (lf 69826572574767) (lf 3342703)))) (node (node (node (node (lf 1245321) (lf 3539321) (lf 1245321) (lf 1245321)) (lf 7315234853) (lf 14027432133) (lf 1974385)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 837768498751226002) (lf 14564360344) (lf 140754468700348)) (node (lf 6375858207) (lf 68723570860085) (lf 15772442819) (lf 3195157)) (node (lf 1026919682362613922) (lf 15235342531) (lf 68726792478821) (lf 3342667))) (node (node (node (lf 13825851550) (lf 3539327) (lf 13825851550) (lf 13825851550)) (lf 3288719399) (lf 7449862223) (lf 9445818464107210014928)) (node (node (lf 7969822190145161576584) (lf 136354743648356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571348) (lf 999920078253801626) (lf 140204310388927)) (node (lf 2214830105) (lf 139100905971869) (lf 128108474179749) (lf 3195173)) (node (lf 1333091880732508196) (lf 125908377247941) (lf 132507057873101) (lf 3375457))) (node (node (node (lf 801725406134829203) (lf 1376296) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226791) (lf 663629) (lf 2039929)) (node (lf 120409073901723) (lf 136351858458776) (lf 6376087631) (lf 3162371)) (node (lf 12013838499) (lf 4228341807) (lf 132506789388457) (lf 3244337)) (node (lf 8560118005452542083208) (lf 180325276237832) (lf 8855504637150434525356) (lf 3539303))) (node (node (node (lf 117110136283283) (lf 138550545711156) (lf 117110136283283) (lf 117110136283283)) (lf 131953275027628) (lf 186922681647172) (lf 1153058410315186392)) (node (lf 10805813397) (lf 105015911276715) (lf 23623090208) (lf 3211529)) (node (lf 55528894341157) (lf 4094042145) (lf 130307900334251) (lf 3440955)) (node (lf 129204361715875) (lf 129206509461699) (lf 69826438324271) (lf 3457393)))) (node (node (node (node (lf 630829) (lf 3391869) (lf 630829) (lf 630829)) (lf 11611234469) (lf 15906480325) (lf 1657386792662171696)) (node (node (lf 1261025489527685128) (lf 1917034) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387137825643986964) (lf 52232909905947) (lf 210015244632158)) (node (lf 12819112095) (lf 4094074909) (lf 59930162274341) (lf 3227927)) (node (lf 2751782947) (lf 5704818755) (lf 68726792478765) (lf 3375445))) (node (node (node (lf 3422724115) (lf 116558433779736) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 16040730831) (lf 9445818464106941382832)) (node (node (lf 50031738724379) (lf 136355146301546) (lf 50031738724379) (lf 50031738724379)) (lf 3422871575) (lf 139103053766869) (lf 1153061708850118846)) (node (lf 10805821596) (lf 1135011022429847708) (lf 1044961022799544484) (lf 3375401)) (node (lf 128104447402149) (lf 1026937276964839618) (lf 130307900350637) (lf 3490145))) (node (node (node (lf 46732801122323) (lf 131952670539816) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 132505178595533) (lf 3080313)) (node (lf 981886983818403986) (lf 94902964506261946789871642) (lf 8523603999) (lf 3227907)) (node (lf 15235080355) (lf 69823216705567) (lf 1117024664621449384) (lf 3391797)) (node (lf 58827831877675) (lf 58829979623499) (lf 1957999) (lf 3457387))) (node (node (node (lf 117110136348821) (lf 125356808634426) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 186922681532436) (lf 1153058409375531192)) (node (lf 14832345237) (lf 855787295844221098) (lf 827491) (lf 3195149)) (node (lf 95119098552483) (lf 175926021586976) (lf 131407411765419) (lf 3408193)) (node (lf 1053937981860438178) (lf 1053955576194228418) (lf 140203907735787) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2443422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20443b64adb90622b6640887d295af05d414d898312ad292e525865e95ab197440586f31056285a569c30b05c52b460578496959f02ac053805694df29bc16187ff10421daa3fec6f30ffa1922566c0070012146a565c13b0cba13dc4f2c9e5101d2b261848686958f04ec27b4ac584fa0a72561c1630ca12b06134861e957f0eb423b4abd8bbe152a55dc5e30d3d2ae62ef86bc92e725cc4ab4ab7859a19e255ac45d0bc21872559c13b14152ac632e880b0de620ac557c5f10d3d2ab6280852295570ffc25d4aa986962682553c6c90d292a961a58aa382760dea550c6c90d252a7e49882a2953b140454dc9730a451e1e1bd86f18de21e1a54cc82b0de61f142914a97834a153254ac5f10a952a4e1a28a91850a2462547c8db14e92a3614282c491b7236c3e44a8b88ba1872544c45d0c452a1e2f8854c950b0b0c0da837895070eac2904a8189aa12ca53fc13b013929f61a282c494f706942a74a7988d211ac47d4a778cbe23d647a82c493331bcc2f88351133116662808599075e148253ac5970d0929ce329865094e31b343494a6f850a1922536c50114d7163c29046db90361b6a534c13b0701299e09c8905920a00ba532c27d0589298e2b8856f080a0f92530c59711c9297e2f88a2694bb04d41a7837e94b7067452d406180c20a7252dc54d11e323c43e74a5986160dea52bc27f06160a6a52ac46708ed1bf637e802094a70c844d74a51861226ba46ec8dd101d293e032847892030eb429046d98db22402526c5970d05292e40a86ef08f12926032829c948f14042cb8a45875a290e2908a4191ba1f2251fc591147b1a0c4c9c993103d28ee1d685210f9611da1f1c1df03c6129425180bf01860f8c1ef88fa8f23260c29143bf90321e4219ec39308220efa19dc33d00460cea51cc6970d2a13244ed4a378d0e28d640e86f3105623a2519c41b082e14ea518c93d07f928be20e83b8945b10741df490f898a243a3d0c7a10dd21ee427b4a2b932a11ea3c7c7f90f1d28a61158028944f0d443504a25859e19ea511c2cf0cf128863418a1f92f2207250ec5ff1281286e411868294330c843434a1786a21a8a50ac55b0da1284e0c785570a7928462888650941f01dc06c805693c3063c2ab85110b6614f24eac42b13c11c4e1a889d48dcf00bc3738712941b0c5c1714a0b88ba13e2504c64f0b09279e4f3847e940f1e8441087b8940b11741ec4a0389aa1a8a500c0d9060d27fe2e380288e8b1bc43a2474190221d024fec9790f8927ee2fc869e93f327d434349f789ba1a924edc5cb13b527d646d876093e7236c3d149f18bce13fc2a549ef89fe179c2a649ed89ee1a7c4f5c9790f6d27a612b803693cf1e8c27d89e58dd61eea4f1c75f0efd2786216869e8ebf20843af49df931e1a7a4eec8210f8d276e2e680288e4b1f0439245538be2154a3b4c769105a1df24ecc6eb101d275e3aa872990321ca24eac5e70d41274e3c089d18dd6203c32d49cf825a0dc24e6c28d0601272e01780c70e161cae40d872a939316844aa49c7937e1d724e2c6f31056270e2f3869e938319744bd86a2937f1bcc41586a2937b0cbc18049bb856615024dcc82b0de61fc430f49b7876e00a23a1c3110d0d1bb63768742936b0fe425d49b38ba200a24d8c6f310561a7a4d7c65f135b1a1c4d5c80d1353208440f49a78dd2207c34349a591e61d724d1c6e90fa1268626c86a292d325a40dc499f91e21da24cec9310535266e379899990561a824cbc3fb09751d9e3788766932b1e844c9c6e91323203432e498f92f61972377c6ef0f4d1f2e3e587f90f4926363e0876493171e2c4c4c8210f41261e166867c930b14944c1c91b0ec526062fc86a092ff179c4bec6610d4225ee4058979905a20aa4bbc54b12eb256c40549739266197a4b8c80f10221fd24b7c64f056925b61e3854a92d713fc29247738de61dca4b4c7430dda204c32f49678b761a524b2c8111061258e28386489263197c498875e92c31cbc3a6c7eb0e99257e13f83170535257613e81a5053e153c3ae895b905a1f3a4acc41d0051255e1d6852492ab13fc291495388ce192249ec4131279254613e882b10621bcc375875d0efa1db414e837b01320b124a7c23503c9253629f853d083e1724014494b8a7e14f420f83b8929307ec2c549478a02163c2b749458a02165c2b647d9905a1f624a1c25b006d250632986cb0d7924fe20a8223005124f620a869292770bcc25a493983d60c0a49bc5150ca124d630286c90d7924ce3e3893190422032497c2c30a9a24b63b7892b8ff21f52494c29b124f059c2a0492582020c02491c301124304b425a491f81b212d248ec52112371bb43e54919834a0b0a48bc6950d52194248ac3010c9a1afa489c64b0b0524462a0853b0ab2064a487c4c30051243619988ee921716142c5822f1213105401449078ca61b1c36049058e161b7601086dd0dfd240e2f0854c92031b5c00248ff8a2e0fec2c448fd80ce23ee00280210dae206437e48f98cbe23de16188f5901623ce416876891e31bcc405865891df170c2e0802891db0fe4475c4e7096523a61ad86a091cf1684472c3210d09238e0d381a911c3001401786db10361c2a46fc70b005d237634188db8dd6208a46cc6490cb61ff4416880a91af0e541c9858291ab0ed424648d380fa1232468c0f10051) (ReplayFast.packedGroup 6 0xa3c32844eb89de00cc2754bfb8c5618bc2c14bf98a2e19425fbc12b01292fd6147865102b20ad25f7c5910b4222ca5f6c511076a0fec24785830f6612e42de88d096ff146400649f5905a1344244482d891a03fc2444809897a202240cc39307622062403c0070522201a410c9f50d09206e01280da9033160c3d985dc902316142a087b182aa1ec2404c4ab09821ecc014480780ee201615c82b704560652401c3fb07e612ac1dd8488900309fc0ba829a8fd70d141bc47e38a220ed43e0c3fb07351ece2c182230b151ec610f81928f5b0a141a281a505861eae3b483788f3b09f45f7477b84922fb2010c77b004100163bd80048ea31dec3a8473d8ef61cf2017c7b3005d1b8e3d986e28e071fac38146e58fd61b92370c7eb0dc11d663f587588df71fac37d46df90121b7a39cc8090e711c7e404871e8e33202438c46f990121be23cdc81b0fc51e4e40d87928e93206c3a4473790361cda38bc81b0e2d1d1e40c87468e232044388479990422dfa206c82108191e2641087ac8eeb20843ba4119905a04623bcc82d0f55086e3c4821a82a71e240a947538f121de2393c7890e4d1cce3e087b08c93201c3244731900a1922388c8010c911c3e401864888e31e6c23847078f3a11c2206c7990819086e3a9821a82a71ccc0a941198e620462017c711005d1c0e387802e80431c1c01047018e020082372c7030041001637280048dc71b8c00246e18dc2001236fc6df00092fce280891c95df01545774b8b89fe2e2a5eec51117b9154e2838552937b0a344de4bbb843e2eea4a7c209129d2dae2088b6a97e3156433e46d789fe1424285800502f61b5c40c873497df191414381790a452fb610e827697d704042698be9804e0d025f3c4d91381258e1fc84b28fff20843ff896297cb0fe42c14be38c7210fc32047f987f2112a3efc7f90fbd26ae4d5865c97c315e425c476190221d823edc8210fb52f7e32986be97bb16f42c184110a752f6e093830097b316dc2dc802897af23bc34a4bd583e60bfa5b6cb6d005d2f4e11181fe97a310742a0432986521a1a5e7c247048a0b0a5e6c3631797137c351470580421ecc3824bc98c8614825e3c5910d092e865d0861c978b179c4494bc389fe223a36dc6db0009282650482fe978308e411b82c2977f0c2417f4bbd8612016414e4bbb82aa06625dcca1f0d09207e410881f0d092ede10f82fe976b069c285854c976710542ec4bb189b22aba5d7c1f306052eb60fd82fe975713544ef4ba9851a0bfa5d3c5590cf12c1e2d08ba28f9f2c1c3e74ba58a0e22425d1c61f17431a145cfc9a90fe527fe18382ff01e6242a384c8190e1217a401745d58b9227fa2e9c5d3004e17525cec28506b60b8a5cdc0250046175a5ccc4bf0d2e2e5e25a84b3045e2e56079836d927a00a21b5c36d00620daa415c82b11d12e4e12a81fe972313242638028971f00940138338971b11742f085910c392e2e32d89750a9d2e2615c82b501fa020a5c3c3111101106e20d8460947713fc51d4b85850a2e0e1a282c29703156c55b4b7f8ffe19225bec3cd09e924be283892e96f7060c29e4b798c0e0d9435f4b7788ce2afa3e5c175075a1f2a5bac5550a85254e1138338923b0eb448e8952930705d44c18aec96e7194c4514b718012002c5a04b6f81e612e25b6c8190e11247648e88029307260c14d4b6b87260ffa5b4c0fd13b52d9e36a86bc8f8f20843e34b658bbe2a5a5b1c27f05351f2e23b87cb0a492d8649682c293170eb41ea898b08ed2d5e3638b568f7f1efc3e08835142d2d7e32986cb0ced2d762c6868296b709a43114b1789fe2c5a5acc3690d892d5e32986bc8f4720443d147c990221f22391c8110e4525760ba895c96ab160425d4b4f84fa2d3c50c478d90221e325a9c5070be22a5a5a8c99f05912d3e411876d05891dc63c4877092ef196427f8976969b1eec5934b4b8b020c1a5a4c05501b52d1e190829c968b177c2c2480f8cb2203c4088831144d2d0e4bd869e96830a5c3284b3f89fe179c4b2c6490d3e25944004b3d851a284259dc9930e852ce626c8ad48e271964407881110621c4a59bc2690c411fde3fc87f6966b11741ea498d852219423eac4d913bd1e9e33088130ff21f5454b470b8f4e263414e46ff805e1c2c40d82670dfe0082599c3ad1663265423b4b2f8b1e2ab2596c64505851c36386802e965717145534b2988ba2c9e09d84fa964b177c31e4b2393d613da53bc27d14ed2c8627d8b1f8f821efa58ec5910d052aae00480d915552c6e2c78522935726ac3454b1987f623fc17e84ba962f16842904b158b1a14f2589c3170d0d2c4635a85828dd31ba440f8a1891bb19642c688dc8de71f3c2cb86f3103a1a0a587c6e9103e1a0a586c65b0b422372585c6450a992c26343817510521d9c14d482b8c3a20ac583c82d0fe12c1603e80b89607287c3434b018d06287c34f4aff89ee2bf63438afb93521ee23e3c7c712a92be62f085070a9527964f28ae2929314644a44af784fa0a6a57ac3430d7d2af61e18abc95e701dc15d4af185aa01f416c4aef959a1942576c17512a92bae1a886a48fa715f418346eb8fa61bac418869e938b2b8c4e287b695d3184c2c14ae78b1a14824f2c9e50cb12b9627f8a9695c7117427a49a3834a19242a689a30ffd2b861a88a1715bf0b0c56ec8310edb)) (q (ReplayFast.packedGroup 6 0x2c4c40e89790d46137426f86a1062e09fc3b982e104820b8c41187610f46126c670870311be1cbc0638067054211e40a48cd299cb019c1504ce384fe331414e805f018d3386235805f08f1275626e89d486270c4c4354cdf8a0221c266ec0630141336e2f3887299b31a5c34a85d1121d335e6698b3099ab0454162431386262292669c46908d61b6a666c5110a790e8e5b6870d0dbe0e8c37e4b9982b607f2542c65d101a1d7c1a58ccd14ad0c4e5cc8a850626229a668c30b13c5333e1d684770c86255a664c65d101a26246644ccd8cba202c4bc86a309ba137c350880d0ebe33143ba898902d209fc6638ccd08d211dc1c5c38b0f31333637086df0e5e1c34063824105d1332e5b686fd075e11fa664cb6d0e1a1bf41d186df198f11ac02f8a4a874711a41d18476987327643bb4313893630e41898cc709be13741a58c970d4209fc18589e3195f09fc657875d11e61dcc1628c4500860b8a657c27f198a0a7402f8c45195e1daa622c2c5179e31140464caf8eea0b8c65782e0998f126c64b8c0493ab275427a4c9790621d844d28cc504fe20dc378882f0eea0d2c185840d06f20b8c1708b63053a098c0a4805f018e1d36396872f0dbe1d3428681e6862709fc24d886106960c2c189865d0d421a8c40684df09ba1d7c3ba8cc5053a0b8c170805f195d30e642b8c39192e331c26a869d199633242c6827f0616260a665c2db0bbe09fc34a869306122e3c2628b6306721d743af82270ee61dfc17180bb19960de413488a0999718f423084390975331e42b8c97198e20c46024c97992e05d460284d509be332c664ccc90ba2243c5cb4cc9972e13144ed8cc899970b6c34a8693098a0ce434a822706121a740ba85df199a1d7c3bf8379113a09a466588a0999b1a54113830902e205a40ba85df04fe126c662829d00be227466588a104d2178c2f783790efe1dd417182e112c3031c4b081e69997155431c4cc991de22d42f188b2998f1d8452b4c3991d2331c26e84df10621d84662849b1871331e42b8c970d3d1436234850d0e21278e0328aa313c60a723acc8ef07bb14640f88584862720dc378882f0eea20c43b0830b0696126c5b1840d06260f72206c30b026a0dea189c31304fe082c1a582e087bb20c43b08cc5106e1bc4417877504fe0d2c1858c3906f20b8c1708b63053a00b401e8149018e1cb439787390dbe1d64372817b074e09ac1ee85a308b61032662c27f062a330e033829c987320dc378882f0eea20c43b0827f06960c2c17182e1053a0de401e80c7046a30e2660c29d01ca0b8a65fc56f080a15c265ec72b0e92079c173803d018d32ee28885bf0a8132e600883d8996f168c22d861c996b196c40688170ebe1dd437880e384fe0d2c18580e29967126c6354b99950a2e644524cb18bce231a635c8370de220bc3ba88310ec209fc1a5830b18d52e665cc888a995f09044e540e3853a0b8c1bc8aa306f600f40718263195b01ac38c870c972f1a5c5cb869298d300f46344b9985b62dbe25f86970d2608bc5cc8b6f0b76173c01480f301fa12e42478cab88822daa654cc8105c52dbe25f86970d2608bc5cc8b6f01fa00a449e84b9009a303a5b7c22f097e123c20f83bb00520e4c5b74ca789b23014652c46710621e8c55f45f78bee1a82640c753106d269613f8c8088eb0a7c32184750a490f7e2f388e884c32694400421b871e20bc3c4883707c6143c1ef83e10ad21b6c36c86fd11be0c4c0b882610435328e22e8b36994311a423586d8993f2b8c4244c9d8be21a8264dc46f0dbd32662d880210fd1325e41888370ec21db4378834b06160de45b181b5186532560f3874d0e35324e2f08ac0992319744058979191f17c44744c8d8a1a322e236879899130c2c14e4c87827213da642c45709e9320e29f853b045a064a519ca3308c132061898c7f82e20a6a63ec92b106623a263bc5bb18ee31ee5c8869298f3117445e4c778ba2144434a822b044215042c28589076a110c518496592ca227a63ac5110b761a4c34a853b083a31ce08084cc98e31b843904c6f8de220da542c8a7150a21aa636c26906f12a1613f8c35150a215a635c29d05c62a8c1bd80e3007a041c634c0c700d6319e38c872c98cb0d6c16249658a0e17c44b24c638be2227a630c3b507352a166028831106e1d843b686f106960c2c5428b6298bf141c4594c5d8be222ca62dc35f06ba241262cc9311001315e03586e10e35315641882850e21314e13487ac98a313fc3fe4c4f84fe1e62626cc411061312e32986c09893042402180e30189311e27a8c370f6d311638f870c98871e644174c4189fe1c4261fc3af08ed30ee32c8c3b101930f627f889c987713fc3cc49c78696271c4004c398e56237a61bc979180920061858800986b229c26c889a98670a141614c3183da161a617c1fb13fd30b622d8455120930ae4408c29868a0b8a613c5d500520edc2a04c2584aa09640b24c2383f62f642c24c2197b2160a60fc035088230762c587b303f9306e2228441073530665c68848982f04ac0494c15887a118a543c507150d30366068c139186165c45d4c118bc215b2607c12701b530364618c071175302e27f8c098b2e1482603c5010a412fbe5f788bd0b2e22d25f6c51110122fb2602c35b0d45300e0188612980311243098bff806213c25fec51909df) (ReplayFast.packedGroup 6 0x1e621e6c5a109fe179c6b286a1079a152c3e88ad913521fd434283730c3d35962d08a20879b0f342d08b0f0fe5358e36e8116879b179c27f85a10c3a0f3452147cf8f9e187a6b0c8f30ffa0b1416185090112022c47141178866045c46f4d5f858a090c1634d5d8916123408089b69207141c4814d5b8a6a14dc2114c1d8c9e30726acc39d0911355e3ff89909aab119c2524d53809602026a8c05919fd353e0a4820b03cd34d669a88249337266c40e4d4d8f9225526a5c1671629352602f86de9a8f1ca46814d458ea620a26a1c0c3017e01aa6a0c6ef0e6134fe13283789a7b08bc19c4d3b87220eea597c175165d34e653689fd157534de48d870e9a6b1fdc30e49b38b9e26ca672c3ad14d90c5613f831519c92f465e8886a9a670d2c68986a29a6334b469786fd0b4e1a0a697c31b0d0d34b618c85a90d09348657d868299fb0e8436d4ce382760dfa660c285058a3114235803b1495068628581a10a99038e0718584997b0e4c659c411077531ae25a8c699a4a123a5e8c02d114d1fae13487ea938f1be438049a5827601aa3a6c4f5021a13ea0b4c51117a205a2150c45b081618720b4c5110a8214f431588d70771054601d808c80b712fc245402d84fe00b418b815100b621545898823103a1d843b98979069633f417182e10d46260435081110482237c3958ce282a300b418b827f00b60d2c67e888b162620743b9897905c61a8c4c086a1022209fc40e877305c2090417188230ec200bc38188df0e9e1cbc0a8846b19a6031c0b48ce480c30ee42a0405b805a0c5c13f847300b6136426f834b00c233045898823103a1d843b9829d18d20b8a030cb1310521bc4687405b88e60d2c67e8c6b0d4500b642b802d0542016c452827f0d9a1d34030834b061609a41bc87810efe1df43b0877512f20a745b189a505c61a8c350898101ca05a408884d90bde178c65e88de80c309fc44988ad00c21364233834b061620bc4e387990eea1e2445a84fd05c20f8c25181dd117a0f6c2dd85888e9b126c6598831105e20dc3ba86f11a5a1d8413f889306960c2c2068379053a2d8c17182e1134a098c01e81690e9a338a659c49b04fe22844e184df06960c2c13486a106f217bc2f187810efe1d843ba89a5053a2d8c17182e1007a03940b48960995f117431047598b061a34259405b84fe11cc3ac805b116213641a5830b0d4620c441788370ec21dd43788b63053a269417082e31a5e0de40b480bf0186098c659405b88e600b415086cd00b632bc418882f106e1d843788d211a5b0d2c693c30b18d934863ba827f115a0d2c185837b06f20a745b182e305c2269409c8263007a05a4659c06b0e2a1d1c36c8c8d03cd32be1a58c350d45018655488ac80b70a840168d310d9a0d2c13f86a30d42260426c84df115a0c2c6978d210bde1e0438187610e5e018414e805b018d1d66452834b093611cc3ac8c6b0d411d66016849b08e60b6c2ef8caf18d612fc35184d519e212cc25a848b091210441c98d2500f601c446880db006600343ac8b6a995f12fc24d847318d6348435180bb09aa12d264bcd27096500b6150802d0d021b3a64ac5b30a752a1638c806a915f150410dc7b10b11038e3d8853c805b00b41508caf131e22544658861105e1e24418876104fe33140718a85115e119c3cc84a3094a13f41ed80c30182086c4e388bf116e16ec2c485830f6214f431586d281c732bc016898f10c2225424d8c96805b32bc6598d2d10c222bc6988473106e1bc4417877510622b643b0827f134a0d2c185840d01c60b8c170837916c60a7401680bf018605a40da806b150e3252698c8370de234be1a5830b154534b64c78cae996732bc2398cb288b311642c9861c9a5714643284caf995e3012694c5f11181349e09384b89a4b03c40268080995f32bc4514d2381e2123a690c27f06162a8c17187750efd32be65784d91a42345442c4d219a4234544314d2189aa12fc25a80bb0cba20343ba8cc786162e72657ccaf180a2a1626c8859111a2a144574cb58b761a62657cc0504fe137c26e8caf10c2215432e835b11d2331c406880b13121d7c4798c4518662f3c0328a4f11be0a7c0a38cd2995f137426f8cb5195e345444a4d1f8cb6202c4798a90995f137426f849b06b623a41858cae99131974032880d0ebe322268ec5bb0a8132d668e8cb51129018613f831500c134761a58cd184fe334268dc1dd0b0934661af835d11bd0a86150886a98cb0a146324d178696343a172c2e105ca0a2c0634d15850a0d6c47cc1a511f1344e684882e9a23103c2304d0f86222a8a686c1730b5a2552685c80d1a1326a43a142a18542229a683cac7109d30de57188c8862730dc40e42a185420c4c1a5889b19fb136467e4d05943e1a8a680c3e700421e5a150c2a109360c4c1a28d010ece20a45894d03821e010c0634d01998209fc18b829d1626208c40e88290eda1dcc37882e3154600f403587150e520b1408780c699ff24c414e4cc184fe0c5c1948823103a1d843b98cc099fb1a8c67dc82f19f326a45894cf7904e2c7c27b4cf58a221502679c45109f133c6249884099df0fcc2304ced89162252673c16911f515ae39780c68543229c189834b19cd054613f8823103a1d84388877305c60b840a8856b03ce006c0b880c700be0a82675c7290df933a62b581e699cf))) (q (q (ReplayFast.packedGroup 6 0x14647334c618a2631825ccc251173139de2968e769c5305547144ef793f22bda77ac35b18653bce1908af69de31e6c46f4eef9cfa20d2776c2930ca1299e09a8a669dd7136427a4ee99446125a773c31710413b96190835112a2285a771c27d0cba20343af8b469dc30b2c15c4edf862e1a1276ec81f0fe5291627f8a449db70c844104ed982aa065276bc32f0d313b560fd85849da701f415d4ed1864226aa5e4c98913ba2f22767c5a11aed3b362d086829d970d14687423986f60e0411c826a9d9326a45264ec786221eb25e4cbc908ed3b1613e82c69d870eb452145058a0a051c2914ec189ba27ea75fc5fb0d42090c7084d678632359a75ec39d0a411f1e32c87c710193aee004808099732c0c35041bd802204ec134845d09f21eec3de87410f1a1fdc0de8cb90a3e2a2275cc40909f53ade108826a99e713746794eb586aa1a8a53ac5970a0229d4291830902ce0ad2742c3511d093ace33484889d0b1a8441884ff1d093ac626c8a169d5f16d43494819876a2062756c3250d0d3aae1d484768dff099437f4ea98b52099c30f4ea78a7615040e485649d4b0c8c2d489aa9d470d4c2fd86a0885710ac21b861c9d430fec2594e9f931e2aea74ec4ff12013a6e30985849d33141c2b74e97850a29f274ac14702f13a4e10983788c37163430d869906120de2748c65912661492747c0d9060926564ca8df09d1b01c424c4a438b42290a745c67303b13a2648d882511cd2c8e09d8b229d0f036425c4e8595b22a5a741cb8d0fe63a064d48b1c9cff11741d6861d1ad6148273ecb1f15c539ee1ca83ba9cf30b342b04e77872a38c273ac0530ca117be1b085ef0d49012e05c80b700960252739c07d091539c62de83b30b06111c1cd479182ea1e444004e6f865e2ea2736c58f0ad932ce46b8cb29cd722245a988809cd303fc51780090105399e0fd85889cbf0ae415a80fd1cbd399614682b51cc70cac19680289cc30a3c28a82b9056a14f429f80fd083e397e11780289cbb0d940fc860b1cb71b1432585849cb307e417f825b0b09395e3268301060e040411080289cab0b3416780148e671ccc41a4e53884204040144c9b88da326a728c28d1b25393e19886949c9b1a5c349833313b5114647783370d2d03ae64284f509ee114407589049c971a844c08e050476237a724cdf9050e1b7a723c0210fd216ba722c07700fe03726cecd9d0969390e13e82c29c8303f40404e3f8bc221c271ec8a11a4e21f271dc85110e6314c4334e39952221f271bc67503a138d608080f5060538ce1dd848e9c63107c1dd4ab58cb2204c3fb8ab49c5f10441fe4e2d844e09da715c0f301b538a610f81fc9c4f173434a4e2581ea0372711c27d1339388622e89709c3f0adc15d82cd032938762f3882b88ba20aa5dec699177a123a086c10d013905ce0b9816b11f5386e0b78281053d386636486be85470c740bb82a29c2f113412f863a8a070e8428185249c2b097c1bc4e139ba2191c5274e1189fe1532707c32113a5383636486c09c1712cc704c4490b05381e30484e70d893816085810d0d45380e362862b0d8138061348321174537fe4d4877e9bf7090c6fd4dfd829a051c14d4dfb846e0de268ec5111a3937e6144846b0f3137de27f8520964304ec22e837b16421e126fac32f057537ce4d3877e9be3119c23c4c7f863a31fa6f7c36505fd37b618e829b1bd7083c1bc49c7938e004a6f4c73902f5379e219854a9bcb096c1b84de383f20d941834de186420d4413e8831106e377e3b0876d0de20a6c16181b51bb537762fd86a69bb70c841bc4ce7869a06a4161417182e2339a661c31f198529661a28a589bb3047404a4dd7874e1b7a6eac5070e6137461908dd09ba7156c1694dd180ca373e14e87611b9b208c50c436386c60b1408a86a29b9700f40624dc986c6022c1624dc7897e123a5e5c5ab0d0527de27484b29347178428389a2881b0d24206435f86be2f2a2f6c5ed13ed37161bf80eb06f1370e0b78cd29b8304d427b4dbf86221a126dec6dd022a237a6ddc177063a0a6a5e7c361179e1a826dcc1f90b0936de1a882c29b6b25e45134a9d82ea2a724ccc65b1332202a6d9c12d024e0c0a4e9c13b13a60dea6d8cca10e6a05e2592c4ff034a30cc3b5876f13ba1bb43c7892b0a4206ec1ec854d0b1a097c2268b248f9f09a40d287cf0a991c2e385847e9b5f0b4433d4dad84d236ae0d281b69043208414e4da9817202d408e813e9b4f16d42c14da5806a0da257dc13b0d170c8427d8afb0d1534866908ae29b47049425d4da18ffa20726cfc13f0236366c25a4d9d888212e26cdc121027d36662d683230d152ab60bb8aac9b2f16fc2de80289b2b0b3c6c9c07d056d364601280230bb5363e19a83370051256634a8693066a0cdc4ac4d8d8d2a1a4c29e81011451362e1988333172200a420f86929b132dbc25f86970d260cc4199841f0051361e2338a4e9b0b034425c481f8642207a6c1c68b10461f242904d818f321daa4c2c27d130a0a6a6bfc26b070135f61a288889af71934180830704420d026bcc30104420c1a6bbc27d0642260a6bac31118a525c630e89710cb535ce11e814b03c935c64e6830504a62f4a6b7c18f0a79356627e8d590a4135b65608d6b93ba1fca6b4c5230c8a0a6a69bcd370a410c9e1938d678b5a1a126b2c5050502) (ReplayFast.packedGroup 6 0x42061b2907f86ce00da83ec8c10b1e231a83dc85b116641e664e907795b62d4a83ac891111e224c42a85e31d0941ce35085e7114141c612d82530b0941be43288f9119941b61888bc693fb27f4466506b850a34da833d06720d304b409284b6a0cf001c06d84b8a0cb03c406d50638ab241865e8887ca0bf2f44443505d84fe283282dd01b101a1dd44358a0d10f941660ae8650a043408482bc03500660da282ac5070a99414e27384b6a08713548245021806a0a4c8108d9d05f6410c28a85370aae40ba821c00b077610448215051914e413c62f87c90a4a2272827c8310d4541363e4889d2097317c2928c0b10e205d442e5049a08e27044fec8bf116e232c64e89fd1815411e46688cf0cb224cc606504598ba1a82821c8eb2059410674888baa07f15648174fc3859a3f0a81ec83120771f24290889ca0730b3415a4d6b918630346b58b8ca06f22e4431887706e709f41b95035879a2272819c83115b22a1c44f46eb91921bac45e50319832211a62fc4ff18bd40be0d78164a0434084816c03500660dc2815c9fd0a4140a63698692a04f0ad415d82cb0105409644e88a114da227a810c2932042194c49b84e72042194c14984b30ca20fac73d5023896e0bbc34c50218526157428a8537204236741db82fb05de03442b2816500520704118502189ce002c1dc84110965407e13e88f8a03b203480dc6591145406620b83b8a02f034407e8304a02b10842c1501380520fcc6104f3f851a16142db8bd90247398c79f40518246014404a41b982ea06e2808c8f11c21403e1ab835911bd068e0d1900d8bea1532805c3ad13ba26242cc8f0392ae338423f8f0308ed389e19a8e269beb0a346fa500984f60a1415d832f1111401e6ce8b6b097140167e882ba9aa335442475003897e336434985bb136603cc07e90019b3a12e45b5848e849318f431b8249043a155c13a4fff88ee3ff6233889a9ff700c401986109ff3155c7b5428b85161ff27fbc64f05713fd60c582bc938f04e409d89c69fe71b247e34d6d8b223802597cb2f0b1e35b27f8c3171dbe3fbe6a282e29c33181c70c4fed862e2f1a7f5c48d105a02025e9c16317a53fa6190837a99bb093431e4943889204b44a14137826e33727f3c63f0c6e08a413a4fe58e721c027f1c3fb1ead2e8e1348ba29fc31b543604fdf862237cc6874fdd83b2075c11282769fb718243624fd9802225a27ebc1911cbe15027eac019092a02d27e9c15d02ae07527e8c2911f9f0a3c0064fcd8b0e160c0b181fc9f9718cc31782309f9312d425980d107e600a25eac33117a93f1e51c8fbf1f8b1a5434984c71b1d1bae2f886eb150d3106620889c99c709a46714fc383020ad27e0c6970d263efe2e58d8e9f7b314c42b4e399c72215a7ddcb3b10f907de0fb80369f7313b436249319262295a6a6cd4d10613ede19a82ba9f6b196c61c82e09f670c1409280dc9f6313545574faf8d0e22927d6ce4310d53eae50c886a9f531a647d3c3331f4b0cc40144fa38bc2227a7d0c6970d260ccc4d94c038066300a7cfc6c91f3228e41988b909f3b3b344504f9b949a22927ccc6c91c992bc615a8af105753e5e2f088a09d2708647494deb842a37aa0cfc287033e36da7cac82f0eea2e727c9c0dd005204941988f9183de0bfa4bdc97b11d13e3e35f86c104aa3e3622480369f170bec7a74f898c023e1e30180369c4b0c1417f81251c493e16234846b11c53e0e2da85869f03130425e80289eff01f47bec0fb09153dee13f88d89ef31c0405e870c9eef08ac0cc4f758a2a00327b9cd8f0d2a08b415d4f7189ce3dbe27480369edb107c210848e9ed7063c6b7853f083e397a7b4c35111913d9e080833e9ecb08bc11682bc9ec7193c32589371ec3144c0064f5f91de16125edc18f05711d160968bda86e7069427f81750a4a1f143e688f30e8a1d9c16181b706e60a6a7aec6a51eb72b6c7084f59897a12e27abc5890b0609540fe4f518b063d442c34f558c961adc2c14f538bfe30842c386bf1ea314647a7c25303f93d3626184c51e97363c5eb445188a21a4a7a4c0ff056d3d1e00583f703fd3d1614a8f43852600327a0c46716653c2e0918f0a9e7704b479d4f3f81a20c1279ec87310de0f3443b4f3b824a12d274ac1a51d293ce6283856c8e770c8c13383788dc705e4371873a9e6f1d1c37e4dcb8952128c0888dca9e6b181435e4f3384de18f2798c19d1c213cbe09480569e5b10e46884f2b811e0032794c683143e285a793c8e9143e36fa792c22b05fd3c8e43c8f218be221c2189c3131b7d3c7e4d48dbe9e3b17c47424f1b850a219a78cc41307fd36866d086829e2f21fc0ba88529e2b219c1888e3a9e2704a41b44f11897612cc07a80da9e1f008c2694f0d9106168443f4f0b80a2036a784c83b1d96219a783c5a11e0b28644374b35875a2cd271fce3f10e53b0e27f8ec29e0711a40b788fc9e0307d417f4eff883a134a3d0c13b0f42293a53fc06514fd3bf607e83409df70d9c18588869df3096c3084e718b1a160c5f74dd1849a07624c1c89d1142215c19085a113052ab612c80368c1f3744420402d853200b21f4c51707d118362cd8aac899f183401a860e8997132c01284ce9c93191472441698b6605a2016c69b00590fa61f48e7090330e5440c4e6d8a0239b260fc449183d2a562838a949ccf)) (q (ReplayFast.packedGroup 6 0x2d2482850e986de3e0425f84871cf214dc87485649fdb22fc46588c51fda44265cf8b8ca1d3439c1a183692212094c126864d04620c2419d82b9059643a445151098daa0da4883c25b0d7936961b78e790a5243bc8738537220e369482151079f0212fc26090e706d200d412d8253049a2dac31e823109761ab419d898d01b543be517836ea19b05940065051a0a212ea73cce7906de43bc25590cd025a0da2882ce911171440e443910190ee43fe18590f4a1fb0c5c5898d4505c1383e7078887119621dc426830b13a5383e87e883d110a383c43350fd862243ee34389a9203943e61ee86bd0c9619347aa9071095e3c4c87bc0570019347e44388cb1a3e218a84dc74310fd2a463b689d90cb62214548886099bb096c66e4e799cf20daa744ce89114939e61b790d7097e120420e839d21de04b435986bb0d72139c8218c5f213600dc33d824d0c7a0eec004800b072a194473c8296a1eb221c4638c5310c543ce32890f3131a014c87850f3801a025414790f181620b4a84dc4e70d761acc0968037049a18f484d50ef86de43ac876c0090726258a875c36f21cb10741dd509ba136439284ed0e9116e221445f88cb0b2e427448d8c0aa1d3196440689a90d0e274c426496392c612ea873c033024a2dac25d50e5916e232c52188c4a1b7363c5a050d786de411620e83c09d13317c3418823103a1f244bc8c0d0a4241124b1c0f5024a036a1b7ce8906de258c86d852920e2435c1da8f3b21c7437c867800ca1bf247c00650d7a1be04b44b1836f21b614a483890b921ad438617b8a10a1bf42e425950dd9cc60aea86dc9632046436c1b78f3b197a435a86dc96306de096c65e8cb2a1af3e34659c58705f612e24b1cf3b06de32cc29490711d12435c4b150d98f1e1ef45714963a0e2258a86bcc1f006d258e4b18036a1a342e486883b8a1ab39ec7ab4cb39e760da41b7825b19664332869c8b70a4a277480e4d0b8cb221fc68588b8a1a3009c7ab50cd84b630c47a85069a09e1d4e56d8c9c86df3a241b785370ea64344866906906e1434601a8253049a2dac74384b9001a0bbc06883b32169433e01b84411d0d433683483652192432e2738036a193247c84c84b29fdb221445f88cb118a3fb443a50c780e2122a862c65b11992bce1488af2a187327444f50c191822d4c43150bf9186233c74188c89fe309fc7f850b1917e42c44654a3f919e230c4668a3f119142f605281d09cd739ac42950bb88ca112a85cc41107260ee23a9c75306d542de442887504fe0b8a85ac231005142ce016886aa1633a0c46250af96762222856c8810b22220a851c8c30b2223223a9c36f0a520d0c85186b309ce1ae43498b6b0ca212e413d80bb114a21f418882e30ea620a43a1506980662dac8344ad384fe2b4a854cbd11111428e25a84b3024a41466d28b6a97df194425a84b300aa42621b7c36f17de3a2480380d9213212cc26a82ef01a20bec79d8343073a428c1b8824d001a0ec4014823102ce4142853c6cf0c7a1572851c365214542661c9800c97df2fbc3498cbd213212ca6b5c8cf1ad6232278bcf1710cd427e832848a97df2fbc1b55097a08618f433786ce97df401c092902309ce1aec3599043006e0e74126863d114a22745f78c5f213d419e6df887ca0930b2c15b5043882e1182811ccbd09650dbe1b7833d2086408c34986b3209241a41b85043a0920d0c1ce90a72086425c854504386de4124821833d20d2419c2ad83bd078200dc1ca8027097212cc22482f9103642ae13a863ca087429c1a1839d208642a619e84b2926724cc60550a7867a41a4851504f834a240a824c36f067a3a241a1825b06ca093425c84b301b20bbc17c800d0d324122515cc5f0cb62034405881513ba25e458f86a3117622644618e910c1a321c0b786fd19421b6401d8a2a94ef29dc82790a58eda299253bca77119941261ca9067073a412484bc4d5212d412626a863d2092206e331865086df206c19e906906de0cf4851c8eb006d42867158698a0cb0134832481b867a12e4018881aa13f148448d887d213b20946df509b8cb22034849c9dd21254266359836aa12f317c84486a3106220bc3e49093935229ac5f7868294d722e44608a6b118d422e5f786849827233c6098c0d11b636fa844c8bb1132233c6098a44a10f263c8394c0d981a233a40dc3bd0782002440d5067882e0f02810c025004e0cfa744d0211e7600dc833902b21123a22815c5150a6e4212744d06720423cec01b8365200e0bbc34c8b6b09661354149824d04b60d0c1ce90872116317c849855b1d1222e446788c1118e1a8c2c7902a9d132fbc74486a3106220bc3e489a90a421a1484ac32110dd3a2645d887911923a246065093a06e4234351907b10621f24825508d917621e44328c131aed422e005908b211a3f0c2b0508d8c7a105c1dd508b8ce2198c5fa5087a0ce401c177869920422dac25984d51e7600dc1b28343073a4122833d0211e7600dc129825b13d20d0c84385150a6e16140b28b6b04f60a3c8039067017603cc34c908b0aaa15644528f1511424234848c881211f21745c38c52a11b17842c88ff11c02214a845c9e9006e094c28a8165051e09ec1a1905ba0b6229283ecbef20fa22e2843d0872113146483850878062002c003900701b600941dd50858526095c841c1f502c9) (q (ReplayFast.packedGroup 6 0x43942c281ed229545a62c182550b11459e474887ea2cb179c6028882a2c7161c01a81fca2c3182c618515f8c164394006515d82fe05928adc88711d2233a8acc0310c264512676cced0ab9455e4418b1310e5455630581ed0b09454e06a800ca2a31b1480e84b2a12f062c15a5023a046401c897848aa03b110c5b54fcd84420aea676cced212e407455085632256009c20890e9192e3e247e6803509e1453e64082e0a29b0c5c17350e58a3207dc2c25097a1ca425a89cc51903e2162284bd13919da158c8958025004e10441de90e90972451c64b8c0f000e3e242c381fd091600d41389096a28b032c06a91450051452e014914980ea00328a3c4b3225e12e289cd0e5227145161ee800ca287419415d513999da17fc65e83bb077a158c2c18587097227dc32781dd017641942458499204241244518659101a1dd478d887d226f0d141744f1b84fa3c6a637cc0518de2a9289ad00700b644be0939064a24713548564ceda24640748118ced197a0eec25c8025181e19545775123a1d233b44fec4d5073a27f482350ad8cb2202c4bc8dd98d461a7c2f890ac93fb27f432c880d101627744bc8c8f0d460d6c89148078172201c6ec80b4981b22ec46188cf181a236c5264c8f910e323c460512390fe302c44050ef90fe220478b85010a4943ae1a5887ea1d332f41dd841d0965435e1a58886a15b0d2c44049fd910a0d6c4fe502b82ea21da80ec4bf1459347e44383451a3d39e628d8163006e057c30386bf0c660972676ccbd07760ef42b18025082e10747ac88eb13ee12cc06d80370c0e09c431e86ab15dd10fe452843f18130d1443e443f887e276432c8cec887f1ddc3c08f0920ba407443f888113ba30221b7d09b0d0e29345c3436b8eda276432d8c331109065e1b7841d06d642b48158393072a3e3487381970a6e0ed42aa855921d610fc73c83709d13179c2f888bc9cf34504731833117d510fe1a1890f0052034407f84bb21ba42fc26a86a3106220bc56c89a921d243020cbc36b20563e348738395072642b41b78343073a435c25f819720fa43ac744419786d642b4815839506de435c7c08f8d21ce0e441c9843f06e2156c12691231036065c73c443f86ca44bc89c8941087e00da875d1390ca644da815d0ad06d60dbc20e90d3205643ac29485370ab201847c090ef222940ae1b7841d215a434c1b590eb0a5214dc2ac80611f02439c877837106d642b41b7841d21a643ac29485370ab201847c0902b21df0d9432982791cf219420cbc28d032d434e2aa83baa15b0dac1b7841d21de0e4c1c88f8d21ce434c29b90ad121e0cc466c9141006e44d423286d322721ac42255135a1de0dac7c690e721a614dc1b790ad121e0cc48a08aa706e142b687790d3076a0dac7c690e707260dbc20e913521594506129824d046142b61a184d301a212ec26a9139147e27048565135a1a60dbc20e836b21de0e4c1c88f8d21ce0ed489a8365225e00dc21e913f897644f607a84d2a1a7434c2ae4f8d872a0e4c2c4907111ae0bec25d812d1f1944ee290891b13ba20943f9861f118e293445e513986ca432a869d0ef072a0e4c1b5836f21ae3e0489990d2a26f12ec17c8650a1a70dbc86b8f8121de0e741b58393072212fc87390d3226b1b3c8918370a1a70d9489780370c6a10f425d856318be0bec177823102ce062c8699105a20a274474888231e0944ce0f98588a263112c01b512f86ca0d9c01b84e70c0a112a896c8a3210e28fa895c557077544a61b890e7825a439a815c035006240ac2788aab0019449e32d880b12f21a847908c9d224b407c42e506f90f209f483750c392f2430a891c035208633720cbc293032d4486327851921ed43be1b790ef097e121c1b5841d21d614dc88fd0dd1146447632c880d13523eac452511b860a446606c800c8ff3139c30487f8a22f17fc2c250dd851a437288ad07103e616142c483f90c2543f6487833121eb1b4c66c5069919a22fc4309069118943a650c90e89df7243c1988cd89cf30bdc17582309c1f1ab43284da58956160c224861286d70dac6d28e790a5241c429b836f083a443c4b18e0f0aaa156403086530032121c24084bf1f02194413d911106860da4789833b04f2047c11880b103ba444c88a90fd1df643d288ac88310a620f448c876919c5444e78a8876a223194c885510f89561aec2c150f9910a2c4c43a4e0f86de36944b18e790a5241c48778487090212fc87c910f06860da47898e0f023e073e05881cf0165443e6d28e790a5241c41a180191c1e0b5478980b4a1f30dbc6d2896321de3e0425f84871cf214a488786d522161adc87c510f9cf214a46d285370bfe161411082bb0c9a442e3288bfd052200324b1c00907f6258a856c8cd118a3bbc3514da586d639e4856800b0012369409685290d661ae42738651006e410c14b8cdd12b243ce45290ed913e3a0c4504d098cc221f44068d09114942b61b5836f21de12fc2408487098239e46d285290d661ae42738651208642b42ac867b003204b46cd90f2a15b1ae435990ed221a3fb432c880d1352229488590ad0d0544364c68fcea1db04b466e83689b4b0dbc8768da4a2172c4c874c873163a21c2425c9d920351c2e44a8885109621d4032827f0e15414607f8101057536961b5836f21de130473c852921ce369487486530ca2) (ReplayFast.packedGroup 6 0x14c32985290ca215642aa910d10fa38f68809113162620a43788c091c7a215a8b5c75d210f23cc549500986223ef27c3c3bd00a6194c2948a2f217214dc0308025146a1942693cca911492d2615d82b5059e020a51ac4b9192e2d22029c053146a12fc5174ced8de2349a51ac05319da14dc51a8557145e121c7c3888510c2232c7e7c7431f5f208c7cac76d15252e1e4d48ca8946b2e1c7ca88cd118a179c4658885146a1d0a7cac05319da14dc51784870cb220344d488a5159240146544b879146014c6768a2f090e14dc5c385571f0f347c32c880d13522b2465482bb057a0a447e74b87832e014c6768a2f090e107429b852908ca1b541e48659101a26a454087f9170e22947c384e910121ad482d4f878d82193415d8ca98d0e31f6188832110cd2e1e1848fae950322940fbc6870d062e1c2c887431105014e029908719da07dc34c83091502221445f88cd0be231f41db90071b1e02ec43a827f195131f646688bf0be2221485c8f870aae31f44304f87910a0c2446284b9096602ec26a8f9515752a06029908719da07dc349869915020edc6c786d30aae25d2654c34b195223a2540c53721720ee43698557171e2a0443291471afa402447c4c6d9f0e196c40b86f118da45ac4294c6d805a21441a58c6ca2d70d44636508799da014c0fb8693210e155c36950878d261a64294856517f610446c7906083ef014c67681f7210e155c8b54c8fa1822b6c647497597a225d432d516b914e34564518c918cb2204c4958e6b192234528b2c885117e21842f88c7d98fa2d4a540ca8122bf2ac468ac8811a2a21728acc8811182345c423514b8cb2202c4bc90d1913e17c486650b598c61a7a59dcb3b119918b64c7862c97df19341478bee8c5b301431688809677222459d88cea0d322141ad90689f0f220c016887292eb25d4735484ba2ca1a7a316cabb110507de0fb8ced0a52382c0298f87210d07de676852903ee382c1db8053210e14dc8218557006206bc64b86cf1852177c316857f216a12d426a884aa16b035485a800d06760a3c0b24f87a0863e1c3678c2984921612425cc29219a212c4184c2998522332866c8e910f907de67690870a5242e486885830b12180464b81f6a16b4514065857f2169421e02990871145382e1fc8e0aa15f07dc37d4e0987f23822843c8a5215e421c1a5887c9fc31d0c4444fb5a2b24192614c9df114d2e660798b489623195432846fb8b0a2ab4866405399da14a402986930d321bec5888a0501e62d2432886ab096610446c78f1b01760c244518659101a1dd4614887c940b12d425c84e716d51bee67680530d320c243498aa10a6e14a41ce88ed1fc213a435586af0ca243942c1858504f610440ee877b0442363c0148b99001a038401c83b90aca11cc0d982d7012e1bec44188c5068a3ed237dc8a30cc21bec0358cff10d51bee409878f0e361bec0098a049fc323b467680530d320c243498aa10a520e7425a84b3017603cc20880291b1e455411080371ebe0414354865104f6228c330880d0eea3f844418873068a2b4a7f0c661101623cc409878f10fa21ac22e834514fa33fc1ea82c300760f1c1e288e285af005c16b81d093ef1ffc44f42138c42084c30e423f85ce0b8c11f81e683832c4c43e405380a613a46768b11006214dc29489f7096a104406580d5228a00a4006857f1fc219340b2902f038208c485ec30911463fb64d788a49fc3014c2748197159e3f82588c4e900662dac2594acf89d200cc4fb84b508222dac2ff9144839f00dc06791550051014e67681cf0a6e14a40cb8fed00a645ac3268b110aca23b436a915f006e182c8aa914b0b0a1b0c5cc848b0ef612c424c8acf217a015a8afd15f006d45ae0298fed11da065c36a905b8d7e0dae305803680a7073c7f688ed208633b429b85290bfe1614029836b096a1aac124436b8bfe43948b99175184d014e7f68ced0a5217fc0e788ed21ca155c00c8651001a013c148805309160b5424c80af0262416c442886110ea06941a28a5906d61e0282dc65b101623cc8b74fed99da073c29b900701764194245916b20b619342b284991dc20cec15d8f1b1fd9416e05d85290ca2015413d800d051e3fb682d8fed0cb2204c3fb88a5068a22045c68882a2d733b40e785570032401c832848b0a6e14a40cb916b09ce126482191770c9a1aac35a80510c7a45ec613826f006d45ee07980ef057645e616a80aea2ef155c00c90650ca22d2402a80ef00a202bc7e7cfcf05a945ae2ab9007017614dc29484b322a22dac8b6864d006a06bc8b58c2701b6001c1028fcb0612228c33089af101a221c3ba8285185145be43e83451c71073e6768529039e23b48b75175a2aa00da8b9c0cf001945c644288611aea2312588cb11096545be85c8ec7a2d200da0e7c19719da3b1c0e7516b96d600d401180cf0402059484c41cf8daa45b425c81cf169200941dc41cf8a6e45ac0e7516d96d6407427386c2839f228c85c83b9092a22942b284b30972451c0128d9b01763c2c15d81cf141945ae81083b89d8f33b429b85290aae42e41dc8495003212cc25c9147004a105c27380bb006e2d2478586070ca21aac31e825f204204fc15d80b11a3e28344428ec710c1283678d8659101a205c3ba86f110fa3c241a28a0c9fcb3f940bc480585b220128a5d16907e6))))) (q (q (q (ReplayFast.packedGroup 6 0x433a8ced18909623ed4180502ba33212c47a283009f6b0a540064e5b89720bd42c4433d85260cf25bfc12b00ad1bee274829501b2378c86743bd8226014c0cb891f096612d47e483f903e60ef40f980d7123e24ec1158b7f0df530962ff8e5a877b3d0c17f4113984a185c815919d0226014c0cb839d2346135465584b9192e46ac3408fb522560ef420086991b160bd43158633035600dc21288a71146317c32c880d101627744bc89bf113a3a4429082170d3e3bc612385f10b620d5477841ab835609728d5c11323530e7445288a31817196440689dd113a302c44f51a7913a165c44f51a59176230c54788cea347044c87451a19f6214925a1ce891685467e744869ea05746740898053032e281406b8c251f6a32f447580370c0e07d40d5827104b93ed60898562984b044c2ae4acf917e232c54788b6822714a429b919d0226155c567805305262c42567c053052619445678fb509ce1aac8218c249f6b0a4c2598ec516d607bc01a902e8227014c8ce82af032e044c81485290a6e05ec5db8ec5896612d420880d1005105ee14981ef20560bfc0ce83091f6a196c40589d912f205ec39ace89144d05ee43c8dcd119d044e0298529233a0a4c29b82af032e281406b81130966139c841803703561592089ca0501a214a414981450a6e14742088b6b005200d4212820703de40ac81782ff033a06cc18483311f6a196c40588f310d63b1413e8e23058605ec0898735069a2db27dac8bf118a3ed4465519d80a643248cdccab23333a1c0065197805246361988698957722fc459887110ba05d471149b99576178c4dc502b83de059280dc1bf04b93ec681588629ab30c845e34bb7976e202c80d4bb792f2227c7d888a6867b07ec18342af80a6065c146833d055e10742438f811cc62edc86e42af867a014c14682af231a356424286750cd232f415c86511d0e05640064d59867a122c03b800d055e0e74029833d1dae46340cb90e909aa32f46ac8e671ad6156c83dc8a7207b2e2473cc35120f535ae62f8d6b20fa3a2481e869e9ab3325c2458077051a194c2738651001a194c76b828d1cce058c73c82ff114a41f4184889d1ab2246c412908aa31b0a342948537076e19443358e64855f014c19e82af090a463465e8e87051a158c8cb81810019465e2b18ee10931463629b9047876e4372157c33d091601dc0068053067a0e740cb8ed71ce6122c03f8077231a465c20884b309aa005c2b18c9723320abc73388eb208e2b544515197851a465a8c6d199051a14a429b83b7184e398c8c651998aba0a341db91979cc600a48c6c2ff03de0032157c28d030200dc0fa81ab04e20bfc15781d0867b28bc029828d067a0ef429484950cd219428c3c2bb01560ad219ec33d07792a3e5478c0aa14731744ef4c25806e420c612824b0c793c7675f89049713215c78e889e867b014c0cb833d1d0e0a342948537230e15640308019004a19442598c970cd6366c0258b889747233c46488651186428c2f08ba2a107420c01b518780a6065c19e828d230e46348c79195914e228c8c9c659101646464bc8a5f113d463e7439162a31b2b3c1dc84170a6e14a40298e870ca212cc35a84e70d56003431e8249006e092c0b2518b8bfe404a5d5ca3f1d1242c45d584b2a313160c8b48612a30f014c0cb833d1d0e3b5c2b28537051a0ee401290270612458c7f690b0a2c7399c0064fb5978e208c735cad912050cf61468411067a398c29b82ff139a437406c88d103de42625f7d0eb20f5014e0298bef15d628b47da90d3197a0094013841d191e19a425984b9192e303c278800715de00d43008e6a97ff00d45ff4b99973243427dac05317de2bac5168cbd07760094013841d1f6945666b588a5206a22827dacc8f0cd212cc25c8c971802303c278800722c62bba735c1fd0b0d323e8a3848a9733323c41888370f922b643788e6b22b2302c5cc4d9f9aea233a5f7caeb07792e661ad907a95d728b402985290aaa156400c8b99230e12fc8018699076e206c33786710612363c13d848b22f603f40278e0b0052367c00680811f6a02dc1ee84b5010e38ec5f785df09aa462442981a515d60d4456e8e42a31323a4418876d14f9461e5cc80530a6e14a40308a2f217200943498a351035461643e8e8911d245fe4188f5995b2227c54381a510ad2fbe44488c918a621925ccc0530ab2155429b8529145a3d645cc848722fe2fba8c1c02d10e621440d285e706b62b7c4744bef8aaa15645f7517fa2fe442c8c0c8a503ef35d474490cd105e26a40fb517f8c9a19ac15c4b999732014c2ac8555145a2fba8becc8f119d45ee8a3900716d645de0199064a2032a4c4284befa22621f487f802d1ae92e667ac80530aaa14a45168bef1f0e14dc8038c97228e44045cc848b0cea0af27c3d1691c162ba25f7c053145a14a429b85551eb20edc7c38b6b006611045f791009aeb22244648d7510c9440629490070ca24194334848a9f0f0fe4885864d0cd219ac24582b500fe3ed419f84b5044230042c24f5980a614dc2948a2d00c242e45178537004a15648109061146a451c15d4a2d9eb2014c3638b6f0d261a5420e8a2d121e08ac29480609eb3065c0298f872202194c65e83bb21d2009420e8f5909d2139c8a38c0f006e122c577860b0cde1afa8bacfcf10bd44366ba885aa203) (ReplayFast.packedGroup 6 0x283605b84ad032e2832606c0b70956235c2c381f300a52c964998bb7016e12ac26a85290ab230042c190ae941b2e640294933976e065c50686cb1265283605b8bb70aaa10741e084bf1f02121c260848121a600242ad8019095a065c1ce8b25181a2fdc6cd80b11419303626a8d79051a3032592c0b7176e155420e83c11f02121c240855b003239ec86984ab073a235c47f8e0917f6177c0f984f1025604840589041117621944448d7d109e00445925041a19a40fe418903d8eda45ba81bca7711912ede5db8f3389aa228c4f288a09a9321944448c138cb2421c4054939866224e25dbcc131a922eda609c0b71826243c27384e90d92410c01b86071e65304e6a48c13114635ee45288a10cb220344d48b1d113d304e05b841d1af6134c08080fb01fe304c1e080090a6e155c24a8019114a447c81b82bd17ee40ee05882d8a06f228c819c9931951408e32c880d13523eaa7d2c65516813e4643a88cb110a0c5c5674ec78cb220344d48d269cb70c247f68ace9af7304c05b84bf076a46a46a4cc13072a02dc25588d71c1245a42ef803709d2135445389df1145304e05b81971826014a68fc60d1f69304e20e83b9095a3e045ccc60d1f6a35e2306c29303de0c1a089cf43174502de089800907260e5405b8b990c1a12ca605c0db20ca38ac0118e1e978f124c7394b998d321a4c25c8c9710360bcc7154a7198be40ea306c113072618341ca86eb21e528d614686508c1b02dc538860c9267194c5cc460d82260e4c1ca86eb0c1a02dc2ad855509aa002c004839d12660f040128027204228d46078195140a42245a48dd917a220c43e490ee9267065c0898393016e0e54375860d0ab615541ce8933092619bc3348a0d1733139c27486bf1687181c01b4a0d97322d0a499c0b702260e4c1ca86eb0c1a1554811460d816e29c405b85550c1a0f0401381130726325c50683950dd60e742ad855509e200d47638933051a206a306c113072612e406883b100520e5405b8c97141a1bac0cb839d0c1a229a506c4e714d600da306c69b0ab6155426a84f10c1a0a34731881b05fe08746034933a07a423481b460d9cb640da05bc113072602dc259443f9c56450a05bc1130726002430680b70972325c8504203981622920e2c9791bb2229a05bc60d02260e541c986eb016e070e45181bf8cb2228440689a9113e21f483688a4816f24cc27381130726325c01b800b072a1bac30680090972303c011820301de00947159147032e02dc30380bb073a0f04239856304e2317c12e81bf0386071415e8051015e126421f49fd868a21fa05bc607001614dc1da8557016e1afc3198f90816f006424a80bb0c9a0aec0288d1f05aa02dc50688a29267044c3068393072a1bac49989fc9687304c44449339266135485f90ad216124ce26a85571676457c4428d33119518360898393097203444998bc70c1a3e642ae4a7796861962515c69907623e92306c113072612e40688933178e3b5c1ca86eb09aa0e0c1ce8c5f1af610041d89033061228ac45f88cd116e225443a85f10d3e20c441788350f922c7c4ab860d190e05bc3808df90dbd28ae62f84d50cb6203440a89dd163e28ac4618899117621e48208c870c1a05bc13e87011a9233fa515cab110e20d445158a76a0671a644994d7b82260e4c25c80d1232e24ca5e3c3b3232d24ce0898393072a1bac25c80d1192e35ec273803720862f1c2ae8113072612e406883950dd635ec64b84e7006e410c0cb8bc7073a40cc452889d126622fc523889492671964499889ea0672f1c30383950762158c014826d0c7a3c0435582f30ca12f1e29b83b3005207ac81988a30cb2203444f89a90aca2294450826d178e0c24118503383d614dc303826f0c7a08c435582f3174540ae73182fe9f2306b412e4f0183d6406c1184ec7806e09d46034d7b82260e4c1ca86eb176d301e21e84490c791bae64b8e0b1d8d044e08980531af63c0437584b3096a4324762893b16d60bd4115803521d214a481f46eb9e0235ec089805309aa32ac25c82f30dd61a4c36386630d9a2e8c1ce889f114e3a2434f88310f922274603858f11411bae0298f011af632ac25c82f301a2044c15786eb0ca62e8c5f483ba974714a43284a6b8ca61b2c5bc46eb80a6044c7808d7b195612e4179830923360bd426a839d1f221bac62f91a51d121a7c418882f0f9226a48458a6a8dd7135418485290a6e15640b2819d0dd62e8c81989c29f2335ec02982af02263c0465584b901a22fa48694f019af6044c02982af032e1a6478090c91d8a0a4c7c84f0199563a1c64b902b09ce00341498f01006d40ae26a839d205635ac2ac90afa17e4136744917f0d3d40ae26a839d0aaa156c606d037181a396e8268831216935ee029902b1af6247c25984b51f9224ec06b822b07f2003428c90ae9af740ac0298197235e35ec1998331235a00a26bdd02b032e014c8d79199197a065c02991af02260abc2948e5b21723ed42588307142207cc3348d7b01fa3572815c053032e2eb486f819700a62eb481543bd8b120bf432841138226014c0cb83bd235e46ac8d18b4b233146be73384b106792d2e32784b1169546ae0898053032e2eb48d551ad882246625d6c293175946ae1de8053032e40aa8d1ce5b08222dfe72d84b1067a3ed418381f303f200a407e800d16fe)) (q (ReplayFast.packedGroup 6 0xfd401b4933804e3c3a48bcb930491044e48b8861119622fc0898b52922f196c4068813101626a449589792182297c05949078976104c731870b939a0c1412981fe8a531a847908c9d1b9a2302179c2f30783218c465901f10ed0bce83782f310c222fc43a8de119390bce893906e84f308ac1a0419784560c0a0bdca95117d046e01b80d7097502de5f788ba80a7014c08d9045016d05a61908874823724cc0cb811b05e6241c05b82f300a605ec5758933023613141c984bb083a0f042ac800901b600c413c800b0066243c29b8529231208141188d8f230a42a208dc17b15d60e4c0048053126602dc0cb82f3098a12ec05d8f0b01b600cc018811b02d21c2c48b86c51746184413d88ff03ba228c43e8659101a1dd489b491782d202dc179890f02f62bac294864d1a8a235c47f8221122d35160b4864d02f62bac0cb80b71266014c17984c5072612ec785800901b6046c3858565006200cc05d85370c221b0c348902716e6347e32c887d068a20343ba8ad310d51c2e24a8009073a155c69d86c9154e006436189590612177c04280b10e16196c4098c0d92560ef20b4c17b15d6002405b82f3098a0e4c49984bb01b600cc29481692312228c8a588a682d3014c05b82f302f62bac29b800b0726243c00484c5126612ec06d80310caa30340b488ff04421a52606c5370a52081420e8fa521b63f2c4ac4bb7869635f25a6c88114be2222592c01922f12b3e6c79186877b215c44f81a520a90bce0bd8aeb072624cc25d80b701ea014c77f417b80a624cc05b841d032e0ef40bd8c4b21721b1c89f417b82f602dc4878331077a0bcc29b852900a624cc20e819721720ee423283910976035c592864d05fa1b1411885df04be228456788a2964b0cc448b8d6b05fd2b3e32c88130fee32ba1dec2f30a52014c49980b7083a0ef42ac8019217212ec07a80d7005244cc89e8331027e336433786710096228445388411eb211745a643bd85e602dc87e8933016e10740cb83bd00520344080830105260a5484c84ba945b0fec00643bd816e014c20e8f0e872b232c4678713118d0bce29b8053126602dc20e90b907720e4425d80f501ae00a40bd833119b218c43158d6b1f9505ee02980b7083a42e4499913e82271f4449589a91026196c50c8874816728644384053926602dc0cb84810982121c7c084bf022605ec3298c4b1c061b1433885df00a60bcc516800907260e5425d86510ac202ec78580db04f600cc018811b0c2202cc47f801703ba088410e821f057a07440ce88a5077a38445c387d0877b21bc43f909b1a8a4532179c113126602dc20e805302f6065c32986c50bbe380c25f8f81090e0abc1ce8cbd1cf612ec1de865105e60bf4567825f0462059c452886b20fa1a0c41187611de52b3e83e8c5f22762272029c17b0226194c1da8ba31e8a014a267c18b057105ee49980b7099e05ec25f84c1073a2b3c029800907260e5425d80db006646248ac4acf816e133c0bd84bf032e0e748ac8f81164a07cc47f44cf816e05ec25f8f81126610740cb85290a6e0ed423280531732133c5db80d9095e035c1e488a5159e112c00681eb0526420c17f819d06121a1c45088231cd6227a567c4cf143f0f24898417b822615542ad817b20f50abe86e828d043e40aa0bdc1130aaa32f449984bb017602dc20e855b1cf6434c25f8f81090e235c47f91330bbe0774110821f02f60aec452827b055e40fc8668d1e855f1a1c40e89790ee64334173888882f7417c8548ca9143e4332089c1130aba05ec05b8113097e3e0424384c11266065c1ce8e030c9a0abc004800b072612ec2b18c0d01b600c469d82051cb6062c77082bb06122b3c84e8659101a26a41b78345110d396e62f856304e60e7419d8f910462059c8824d3b8bfe235a606c197126605ec05b841d022634ec1578393181a3e042b182731c0612ec32584bf073a44cc06b80370c0e396c7804c0d8c0a1b0c318844a855f02dc20e8113077505ee606855d181a02dc25f8f811266065c2948537076a014c1578b9902f644645db4b99973244ca6b5c1eb2261303605b84bf02263e046068d6b1b4b22944518d9b8cb220344d48d83a34e1a0a6b5c3950726235c89985df11461974406880b135225e48ad90cd1fc1347e1888888981b02dc25f81131f0224cc20e8197073a014c157912b164a317c5db80d9001a0a4c0f782ff06122b3c32d889d101a277482591a0976f12ec3068d79052a4262592cf8103e62edc3278519223235e2089c0b7097e065c1da8053164a2294089864d05fe0c2487d4bb79f0216245ccc4af17312c961da8f81083a07bc08991191cad044e089829517450f062aa83c0950308842c44a0d90ca230c444904f125a2a4a499cbb7016e107450686531266243c3638695066228b4004800b072a436a499c0b7083a2a041e080b7141a13a42738933095614a401b916921e52a064998a0d164a02dc7c084e909ce065c25684ab073a303401b916120fa317c26a90930f722a0441187c90a422b8c45a4c0d9af2193c899839d006e07ac181830920fa317c4528d8311392c9605b8f81032e2edc32984ad17460ed468f8052941b02dc20e8b25097e0f0405b8b2512662edc26a890f141a0e545ff8da5114e15648264b25816e107459283c1016e3e04592893309aa0e746008c0d1ad5) (ReplayFast.packedGroup 6 0x2a4446788890b661444299887904fe0c5c2a088cd10f2059c4ce4a918a82064454841a18a66068418c85b30a2215040c88113152306247ab83fb15212c4603f903e9563033c25a4a91801a0a4458841a182260c642d985570342232c43a888504fe0c5c288834b1522266e3bb883105c21a840ee8b448343044c18c85b30aae14cc0d049278e56340a408c31704fe0b820d0c65b101625e40d08511102223a20d0cf1b0cb620343af880b11e6204c495851110a6219c0d288f9058e0d840d088118bbe20420d0c9df0a9a06842a881170a121b6c01d8927053d0c660898557063222244328c1311990c6608985571a290b7618c831b05ba32fc62d45338a66014a179cf1b117e21844428b53034a0d6c5b04113947e14d417985bd1b2e044c068828d1cc641445f08304822728fc089858d1562231446688cb10ea179c4668b99133623925d5c57906092ac62c6865b101a26a45d5858d15612fbe351869f0bce3da25d5c8cf11ca21e2558c65b101a26a434188c70bce3882179c2f3022628fc55885d9082a10845d54ab1851a0cac11182ff068644b240fce890d4114a611182fe872b2294472886a85e728fc089858d05e60e5434281690cb6203440589d91d0225e41a8852885e7208c40e89d912f2431474486a10cba2e62089ca3f0a6a16cc2ab85c70baa044c17990dd1cca01e416c42f389aa16341798b990cb62ac440688cf103e21e25ccc3511199044e0688113051a414425a4907947a229231acf810969044e2c68113119a233c768887888bf1454289864f001a036485e83008877155c21d83430782408c430890710e910ee3258e0309ce144c3278f6301b235e41808341004a04041ff8e86881f10ec51f80530a82117c0c4840f06ca0d9c31a8917a19e247a31acb93006d103e029854108be06240c8828d087628fc5cc8e63081e18c421186350ca21aac25a46359cc60fac0c480d901ae0bd431a440f947e2fbc1838917081e12e25f7c0d901ae0bd45c986358aae06b401b8607001a09741f786351ab52e66146870b01b203445c98029001a0fbc825445f80a6150421d8557147e1ec45cc81930526117c5f7827901a2383c1834bef83261ec45f7836505de420413a90530c0a10e431e4bef85263c94183445f85262fbc22f4b998aae1ec451f82250456061c67a81ad172642040cb8b991e6a049c357825d006d2e4e5c988ea9e6b1ec40cb82ff1732049c3268c0716e72de401b490794320694411876d1c851ade2738f34887728fc0298541087618ac35b828d0322062482f8309120e383c1468307095a1b147f68b72920f0a3417a86510d56241a82fc28d0e16036425786510d5a0bfc0ff8035001a412e1e5839a8d6f155c3d886b703263e041498beb17df383c17f46b78aae1ec4115818717de33d435686b306ca0d9c0068651006e0be41fa84ba8877014c2a08557147e41b4465843b0322062435b83091cc6106448b868710462b6482f904b147d41b602985410aae28fc21d819103121adc7318419122e1964409892b2096417e1b2836704ea18f43028036a0970a342ab8307095a1b0c2ef83bc8d6f0a3438580d1095a00a4328841920960d9435b90aaa0970bfc361860703fd10ee2ab8a3f0f6210ec0c98f8117d6117e149830505fe03441b29081005209d4302845f0c7910ee2ab87b1147e08941158187126633d45f7836506ce003401b860507ea18f421d8c6097df1ec40cb84ad17330bfc3268e02947f014c51f8bef0a2215045bf8efb20863f845cc890f196a0ccc014904587e6463a5ccc511045644545cc8cb4a08714442ab862b0f62161277dcefb0d252fbe5f78a3f21fa40a2785c18d121e40a25f7c8a711463c2c295864f147e155c5f7832f1bea0ad428a8513001a01bc16c4bef9e1628fc2ab904309aa2ac65588beea0871454289864f2086411448f8f62a08b130c5558f62a08700cc01a800d01b2247c48783711af13c2e4538a3f00a615045bf8557232622fc43088751d1f06945a9827d125a36da67ac2951d1d2dfe76b8191121d28fe51f85111e1633d47048b7f20e24106096803696ff38248c483fb096212ac1f9833d16fe4672780c58520e2184a67ac0531e1628fc67a85111fc23c048b1904107e60fe40fd81870b0a3f24014861320e238d2780c29501b23d6448f84bb222a41c41f983f900523c0401b504180a600347f0c3fb0736160c2239188947f3c2c7f08a3e9d03230c74088c894432884350503f9f02123a815c28d01b2241c48f5027831a3e0280fc8cb171a22fa7f0cf0b1f2242c27d2c4b5096603441f780289f233a244074f5981b2247c6bc830109763e04080841309a53c9606882789e43014c2a04f0ba32a14446dc8e6b0aae014c785803701ae04b419e8f21025a15040cbc7b1032e064a790c28d16213c3e73580369e1746542888db91cd6155c029803701ae3c2c14685410322062425a84bb14223e041f983fb1cae134c0068f0182523c02785c5111cd636e401b854101ae14443d888ff0b123c2c1f98fc90f623c2c0c98029052604041824f0b8456061c7da83049e0303fc02b4db98c0636e277fcf25032539ae1fc86010b0503ae09a80ea9cb71224247807d093135ae146800701b2247c03b8907097a064486e4d459af23e025f7c87106a244925d1c22b1f012e4e1fa800c95d7))) (q (q (ReplayFast.packedGroup 6 0x22e432c880d1026202c4d487db125625e45438a95193a090c21983c5022e1d243c986830d0e167c2ce82dd07ca0d623f2c31b0226317c32c88131016345449589791182225c5438a95193a25cc1d68243028e335c08b431b82260c6c2c687e5147a22e23f2c31b17b216e42c684d502261f947c08635096603c4564ccbd091d1f9632c880d13ba26a43418e9c86370c6c79881131a150c6e18d80531e62159c26a8f0b0366185c7f18ac9112e13fc4b98659101a277474e821720220a643f25011912e13fc4b98659101a277474e8217102624ac3ba83ad110e126c26e84df166215ae323846b1b62051c0a48e110d3a17ec17482e10e06039c2b54fe39f0218d425983f311a2123a564cd150cb125de28c8e6b12ee00da0e4c0ff20a2072415b4abd8016145c7f149778c06439218dcf310226342c18d88a48653145c1fd839b157a308218dcf31203e081c78589770cb22034409880b135224ac4bc86870d0616ac26e84df06520c6c78e43298652219a4bbc18b0cb220344d48ac915e609cc01180532022145c1fd839b18420f0c2ef8976a03f13544528659101a26a44998ea11e1609cc0138113202212d425980d507f23e2480f501195923dee006817f03e208c23f2c89710ee13fc1d689730cb22cc40b7880d102611ac23486df194226245e4878f0fca1bd423f85b100ca3dea7ebc01307b13d6628b83fb0f653cc626a81131e6216342dc8ed90cb220344ee89a916ba22e474ece9d112d3cc60898f311139399e1f98e669e633c2c79884d51db207cc7eb84d51db23de413981f3004e40a400680d9052a3d6467a84bb04560fe4367846119ba3cbc03881b105ad0ca61948f1c9e633c2c26a8659102624ac7988fc909aa40a480881fb03f2414c26983f3223212ea829c0ff01a212ec1fc800d1e5f0a547ac8f2f006d404626a902920a64044269505381a20404182904b99ea3d0a821c12307e61622814c51707f639ac6dc811aa0473d24014501f88c2429a808c3f30b0e1804301811a82470a3409180289e6324cc750891f03e6003428c829307ba45742ef8f309faf14640bf829307ba05942ef819d20213dee009840907b13de6195827303e6062c1184f6980c60272617c519052630ba79ac2951eb13c7e43088b710ea05d446581691ded29062d58a4114e9236e68688db1b313c2e08985629db33e047e44ed1962200a2740c329120938865e8887e885310a42a54e0f9b1e1a626e2ce63051a0c0417f80d11961356e35085fb11be2db436e875504d637126a4c815163e20344ee813b1d7213ec2038df69a2b2034409880b135231b449589790d063afc2d68cec8f83145c3e04ced89ba137c46f8ead0db932c60f98028992320344d48eac98db26a45e54c698b6a316c0f9833111fe33d4006851905262eb47358db9060a049401b4c5b921e3f22609c3f308452b9e1ce8ae700a52d4e10f8ed894eb0ebc2d58520947f04e427d49319d9220322b8c9dd135229d21accd730ae106860138fd682f717c4440411382f623340898533034214442dd8a3f0a8222240b38975126221e20d0c1a102260d645a989b3066e43d25b0c077091d0d660bd88c30a0e068446485e1119a21e432e880d1026202c40b875f0eea24ac47986f115f2240c1e283c716c2222452b8f7b04fe0c2c0a38cff1bf6010436d88df06b22d325b0c17b119a28fc2c68e2096a743d46c784c3205106860bd88cd0226171451f81a092eb2d4c60941a18aae35220bdc1130a6606844ba817b0a2216ec2a08b61118a179c7858861110a231487a88e906962d4c41b8ced10e92d86299811302f616ec288854103423c2c299811302f616ec2888541034225d45b04c138322243c65a4b61a1ea0c246368b53845616ec28881891b1e0fcc7ab482b91d221ea40fc80d10261f6c3fb8f39117a31e430e417b83423a244ba81130a66207c462888520d222fc142835b0a0e23a4418882f10661db456c87750fb61fdc0bd854d176a11641e283c703522d4c5b0858d10552d860c788c5093615047b180390dbe1e541f2856d0b2a3de4171830921e92d4e4428875169b0a145698a7d021e010c471481f834225d440f4b3b931e2cea5a2c8e911052cee4748b4c903f19644058979103e0d2c5a64ab1958221724bac113147e26cc19981a121e90bce3ef88328343044c29985c5147e068417985110a8206440c4890f1eae32d41f98d8e85e70bcc08985c5147e155c8b242f38226171451f85571921068608985c5147e155c29981a10b8a14442a090430d263364115890e834325d417941138342044c59d4a918a220fec7f08ea1063312ec07a8d9683430c640d088c50bce044c44288cb0a6623a441789a915222ac40c78b450a22266c2a04b45910a179c47488330fee407a558d0f911952a4618c81a1022645c4465499d918e179c86b86a0933716346df4713956200a2383c5350b7a397a18cc319022606842998565031e3e4428885410b1a1c1c38988c721ae25fa389c18f0a22150432c858d1e3e2032383ca3d110d001600287068633068418c81130e263c6c28886590696202c4bc86a119b632c440689a913b20c5c76f858d13351c4e08981a10e26220a18cc11303420c624bdc6351f0231a218cc3190cb23a244bd43199d12221c44188810b2238820d0c1130a660c6428885b30342) (ReplayFast.packedGroup 6 0x9401180d11b8a048c6f18367196607ec48b8a2c9f173cc400e8f7b0636158a7bdc0530bfe462c014864b07e6304c65986310d7d3cc600e8f311ef31b2467e4f31803a158c7988d089ea721f43a188a49e630a34798810103913cc649985ff2316134c325851907e6161c0fc8f3106ce3bc47a6c6b7006d3cc68c5864b1c0e3dbc7014f0b8c960fcc7a94f0380de0032778c6b31f1612ea74ed14505f60da211bc92b0fee17ac70882370c3d1d362f586190e9a237a740c4bf0d2e1a4c1978d8f083e1054089d147091d0076089801d0ab9399e3238cc29c3723bc2628dc3921a1a5a6b3c1f319e935862618fa70d29056e128815b0361356e26186929a5308ac11381d09a330fcc7d34d1191de1a625f0c0d117c2048a67ecf4d08a1331e3d98ed898bb3d947c04bbd83f6059259dccc3120903e607b80f9056d2b9e45083cd1149298e4ee895702ee10ca3cdc04100d51e4e31e8d110b0d1bde565884e8ad70c846a8428b8dfa328414586d888eb16dc7334471832a05640aa9042803b007445343a18d2e18bc34c42a385260c12141c2530601090e13f87fc8417014c21141ab83d60bfa08bc4bf14723abc34989db16d203cc800410d93ba1d7c23a879881372b3414a8650803b228c089809b021a3c2c00e84d52146448c26a86810c2e045c25f8e4d0c5e014c76b8699091e0c247d38059080219644058979101a1d7c4ee8aaf10e2354470d82a305061a8c34f89fb06aa0d4c77888df19fa37da08bcc5f0366045c32c84d5101625e440a8b1f101a27745578891041625ca08bc49b0986243c1038116803b026c0d5801d0be22cea00ec09b0356044c785810d003a220425a8b9701761964317880d0d321dd41848b9c835704340898f0b0136007448f84b509662e5c06b862f0c5618cc34c83311f4e0bd41778fa507d600340d58036841724042c682171dae21c46428432803b317c0d9849b0986243c25f82070cb2202c4bc8117003a31748b3401d901625e434081b30c2e126c1058aaf0d4627ec4488881003a3462105c6f7102624ac3c7880d075a25cc598820b0c8e1dd444083a109ba137c14c856a822f19644058979102624ac40687db18be0b6c2388c5d11661a8482a854b155e137412183c5022e1d243c98d7314c511c640a8b1f101625e4406898908e22abc4488c85075a25cc219847f02ce21c402c90dc88e311c437bc20b112111c6409880d0f1e26241d6897308fe2cc40b380590c8e37d41d0820b8be2082a1d0c989075a11fc438843300ca11c422b82dd8dee3f5a04dc10d0d02185c08985670b6a014c04d879b116e13fc16e83a1110a331c5738831106a1d8458f8d5b10ea09fc6948bbd112934a63e483ad12ae34a42904d5b8b6a014c70784510c62304a694c21704fe05bc3888ca10fc232142d84ae787422b9a663c4bf1ab622521d0c5b500a634bc69485b51a5e3ea216ecf0b0f36044c45b809b021a16d41d0889505ba22146ad8ae7105e1dd425a84b301760fcc7078cc710e9356e1d685670d02185c4878207180a20c441788350f462f2458f847f190a13dc0748c989a5f243c25584ad1a2934a61f984230c621a4a68ac33103e644cc32783048f37026c56a401d8e2e1e6c00e409b8136228a634c13b00d111c64ee87991b86149204dc113021a13541d08f0b0136223c26a8c6910fe1964405897922ce137c26e869d08e13306185837888e323cc1428db71f0a3584660409b89aa026c1d0c5b500a612fc25a84b30d323a84349848f07e618ac46891450662419204dc09b0cb2202c4bc83a0813716d4029809a8743289c26a84b307e616d4707865909fe0b7440689dd0eea159c34086170d3a10dc2fd84df074225cc48082170e061b9c46f871b0fd200721d0c4b5017621ec56988688137196426a84ff05ba204c495880b12f213141948a27121e16d42b385df0d3a10dc2fd83dd09be243c10384ff0cb2204c40689dd0f1e202c340861709361c0c37388df0e361fa400e887b001a00e404d886904fe1ff423883a1078a14841ea84570b61026e48782070986205c378880b12f206cc30b8d8f03160a4415a82cb1ab6352441f401d89fe1964409880d13ba205458f878f13120eb44b98901166211fc2d8846b19a6007422b8eb902de0f6404d80689a1712d466bc0bb15a50b762da902918b60cc413982dc821b228c0868ad495cf30144424a879c0a13da086c10d11451f960d48e108b371f243d18f0288670eb44ee89891e050d662c68a44863716e47bc42dd83e633d47bd410d8226126c18d8c5f05ba0c6c0898c5f093604344608d290cb2082e4068813101627743ed892b12f22a1c54a8c9d048610cc08b83c50e921e4c531835b1ae6166c1058522821b0d6418d81131e16043432c43278656062c14682b4821b317c40689dd15ce04344068ec9101a26a44408d67101625e4409892b101a26a44408c6d1d7e137426f8d2f120904364058979102624ac40689a90c2e3b246368ebf0fca3e040868871064e335a086c80d135206cc247805900fa366408647e5901a3b2430b87e5040e202c4bc8813125620344d4887118da3afc66bc4dd09be3a023f2c027040e20344d481b30316437402c807d149a043640b86f1102a1c944058979101a0d444238c6d1302356c08a810c86b30c6c0898c5f09361f9416ecc5d1166)) (q (ReplayFast.packedGroup 6 0x14d600e864b16e5117e00e843b0c5e1acc22f840e8877171470143c180ea33bc00e8e5d078210ec29a840f0c4a420436145358876007432585130a2a2de47aa443b803a18bc20785130a2a117c7a68365006d0f0600e80750aae33bc72e860508761adc361864b0c9a0d0c20786590b1a14d42ea880d01a226a425a90510d060f0221dcda3003a18bc20785130a2a10ec659800c9cbb14442ff85b31cba40a42c28d2f03f63d5601b8f4d86ce3f8a6d1c01d1cd6368c701c6c91df5368e00e8e6b1b46380c2074e6b8b92175406886349c0700746d185130a2a10ec6b5800c9b4714442ff85b30b0a07cc76c4d2f8a2239aa677c075003a368c27384e91a1217143648aa1154e243c261822708c22d0c31e4c298a2217fc2d98d2f19de30a26d1c0750a66007468485c50d9224c45508aa717d6243c2618227045611842a0863d0c96144c3038e03006e0ffc6d14f3183223e0472d4f0f882612ea782c4b5091e049483242058a2a08126dcc51120e2346e2c28e290a812d2e48785cd1c9d0a9e153862f17b203445a542a783f2181c1b28db9054e161a663c2951a8930961fc8cc6962316d45884a4584a63e0c2558eae92631b242ff85b516221af2145c4ff0d0e208c3e48a75103a1dcc3d183ad12ae291423b847f0b5a191c23482e305c203940a4828a87430c444d487751b7e0b842c68d1a80eb228c44e8075003a309432c889f101a26a449883a11f363e64713890e926300741d0893114c33e6448785cd06622a9a498c65900ea227c49888b914c221da498c80d135224c47824f0b84fa35426a2c4ad1a893a7600483fe9967247c499902a95770c8455d42bf8a9e0afc3fe4a618cb620344d48a611149309600e86c900ea304e32c880d14c726a444f88a5149a22721d0c01d1e1e342408b807518be158c60984d509ce13a45a18c250742298c44e43a195423efc1d04a638cb2205458f880d111621ac6428a62984b243c2e68f3098273c3c684811700ea317c5cb890f040e389c44e8659101a222c44f900b10d52fae01980350c0a0da43614bab8012002c1cc8b40970f0a141714a8d8cb220344d4836e8df72a4c42d46b9910e21dc0e4c30b04fe354203ac01d00ea18bc35c8bd901a22d2c2ff85b90b6a072437d8f7115192d2e6f1864d16f12a3635e8fc9097619345f58baa8df701d45ec86b901a200742ff85b909823b6447684b909d21bec1fd803713af0d94617800c8d7301d42da858d039218ce32c88a50c6320344d48dbf101a26a41cbc8e510cd0b5e61284b480eb2a3400e807505ae13a42738d2f0bfe158c230863d065309c401b42d7803a01d469785ff0d721af4361864b20e23d542c283fb19663e0410e8cef0c7901d635c8053039200742ff86c90c622d2c19d856305ae139c27486b312ee0ca43758c13006e00341cb802900ea123a1cbc6331e9a07b480d432989d2139c7c084ab22c200da16bcb4b0c621ae4029801d0bfe0b5c75084b518263c2a16bcb4b0392007432c8813125620343af856303661b2419d86330c621ae402985ff0c2e126c2608f81097a081c1ee8b87072e3a7445c888710ee13fc185827f14ae0ca414e8167001a451402c8fcb0072077416b8105102e1bc440588f3101a1dd41a1837906f60b7c5e08139018e275c1354e9d83922d2c81942d79c06193402b81b1011e0b5a1cbc5ff006e1fe41fc8e6b072e161c25d864b1d3a381a5c3c6b91f022d2c0e4801d0cb220343af86c906763d340b38b87110e295c43b4f4d83da3f2a785d145184b41942474b4b803a1ae42ff8c2509d21acc4bb8b4b0df61bac0064b4b9f0212b40f98b4a984b17fc76c8e5d03e6161c61283f920fd2a3635c801d151a3e047e486fb0dd613a44bb800c99df33bc27384609a5f00940138f0a99df17fc35e86c30c963d547358cee8d73158c00e85ff1a5e1ae458886b715423cc648784c304e6118431e4b1196223d3235cc6b91a113c3e516801c8dd7145c1fd86ea9a5f007435c8a2d8d92342235cc01d0bfe28b436486b90d8634bc55046b98d920d947988b110d72316a516c1c9003a17fc5168f0f0d7e1b0c32584e709d236e401b4f0f86ca0d9c798864b1e1d28b62ff8a2d1ef240047bd80d1169607e47b88fc8a00317fc5f58a0903f23dc42ff8c2f20523f8e79a800c9ef30d941b386ad0d6625dc81490e317d6003414a865116ab03645aa8cf49e9b243c5504b4b8b0a193c1834b11804617fc3258f5f04422a9a546c01d145b17fc0f985850b0e0fe484082a78c962d2c70141c9803a17fc0e482a70c5e2f642dc85b7098201fc4d68be1091639dc65e83bb0ac6162c25c800b1e9e03cc35f8f4d09310a9e0e480530ac6196415389ad80462c42153c053003a0a9c01383f3097a3dec08942a78052396c139831b0bfe0f7440588f31ef20a9c184822111fe242c2c3800d0c9e12ac257807700ae30940438343135a2a3444342a783160f7411881ed03623f8c15382bb052228b460e42a780fa01dc00b800d03a20a9c5fc4fe38c9619342c182bb07f63e2e03b800c922f193415b41c9803a3de448b862f0cb220344d485b70b722f642b181c91ea53d36326807920910726146832d01a237146f18f310d7207247e44f3186ce3d32785d18b1e1600a248bc01d1ef2245c6844cb38d723a7425a49179e6200742ff828d1f16) (q (ReplayFast.packedGroup 6 0x28327f0c5bb1fc13fbe66c8b5d1b1d3c5618589509a37346c0e68f150ab63efe450889d114e3d9627f85e7111621ac7b285a50b4621f44748433105d3d9644584ff1cfd3c9e6a084769e2b418468dc005039a346c6d0c1b31a5334a414c889d114e21f42f384ff11d220c456c888b0a9a1f241d689570a42085c0a382851b621c42694c92d1141346e0e68005125a1582383c8c91d121c1a496c6cd1c4e243c7e040db9f7e1a5a024c3bd125a38e2002c0db0fae0734002855922061f5c0e6800501b6156478a804910f91eae3d58e4280932c4c411876d1526215a002c8a5113a346c7f7847301b6126c27f85a11e3621f443583170d0a208c3e48711103e27242908389009205bc0024b4d868a2d3268dc7d711411f760b781068dc743fc44344cf875a34da0fbc8c70bce233a07cc4210bb9036e0e681f701b614cc07c8653099e03e406d853303ee07343eb8f81032232ec371867108751b8e0fb8f8101b614cc0e68191197603e432984ef135a15643eb86e300ee003428983f50a820f2c2c68c6107b622843ee909111811f7629a85e10fba2d1656c83bc81f307340fb80db0a6626b42ac87d701f24602277c51509dd1b8e0c88ff71eca150207cc5331b2e03e47f040db83ee07343eb901f059a3c9c3298d1b01b6133e2448f050cde1b0206dc7d703ee407c79381cd059a346c5a2907d099e26b432981b305323e04103843b0cde234c00b8bf5001a0e0c06d827b113a229462f86831b42208c40e87c90ee621f44aa8311068a207c170804902921b8a06dcbf50ca2425c1cc8d29097606c401880da97eb0a3c5fa865102be34a221dc65308752d160e6865317fa0b344d684cf168a0032793c7d71aeb227457388a69a3732f4874805309660ec42ee84871ec9133e5b0829100ee133c7c04b458f820fd41e5443ba02a312a0fece890bc2230a0fbc8a503ee1f5c87641f783ee1f5c7f781fd0c12182c2ef81cd0a66156421d865307961f04288845d200216342a08d1b006d07f628881cd0a6607f41e587c1222110ee8ba888283ef07347f78559087645f421d81cd1fde15643eb81f6952328344644707917a217c83b8b44887722947f787d7039a15646ba8f2701f307342888559003214cc326866b0cd22a440d087070a8206247ab83f907e610ec0148031001a03e403980cf0096024c02b4f27914214cc7f0887d0b1a179c7934fe18a2215047f081890c272634006443b8c2610ea814c5f11e4d407e3eb8560a037089411382baa02b1af482b8ef8a023443443f500b875a41aa800cd350d053fbe45287d71f2b2274761c8a11d86222a6adcdbf1a2f40f441147d7839a1f5c50e8d17119e22242ad8d5b10461d0a6adcf9510c9345e45287d7039a28746ad855b0aaa21f400c8bd1100e215c4208d170ed31da4549480780fa0b3c249880695af215c435827f15ad356e6ad887d1f6f0c441a5828b1115356e0e685550ab6216c43f8faf21351f5e0e687d70ab645f43eb88a7113e07342aa855b0fae02dc2cb85f11e4e21f2631cc63114d1f5e0e6855b0aaa1b2c3298c4b0d6e1af42ef8607006e049425d83db10fa22941de87d10fae1f6c3b88fcb128a1bea68fc4bf172d2d762e78d5a839b07344514b419d42454c25a473d84ca06a41bc8e1112b61df20bcc7970e7a05e2583c7d90fe1207e14283111b7e0d147f7440f84ca17ac58342358ba2061c2a041cd80ea159403a8235081e14cc0e68ffb0bbe2d7425a84b3017641941ed8d1f031e2d0432785410b1a207c3304b4198122d025aec07516ba08d42078533039a3fec48784c30ba206342a0864f0a263fb425d80bb20ca3edc68f4fed88860ffa0e6c075039a15924ddc9bb0d313f8e549885e9f972a4c42e4b8793661a642a0822b0671073600e81cd09660f6c5ae84b5017608d42078b970a66347c0c78b870d8a192c326854113661a3c07882ba970f14cc03a80bb1a3e063c1a18f3b20ca2d0432785410b1a198444f8f97103d2d0615d83090cc220343ba8b8710f914ae09d8846839b007403a8b5d081e07342b242058016144c5a041cd921e1744299818d0a82192c35e86c50d220d0c8a0820504be073429589d110fa1e04660ccc110d53dee25f82d691eb0d1447a4f7993a62122677c89d11423e5c736496197361a621fac03300120fd406d84ba8abf32d425a822b01e600a211acb5d00ea08d42af85110b7614cc2a0816712ea196c40986ed12c2202c479880d0ebe295c88049619106214c1348cee846b2d7420785330b7614446088541121e063c65a833901e612d2083c37906f608d408389609eab13fc4374e5d861621ca701c44708860e6c0064dab845e0aea6d1c4bb2272454a5f2c60917c92d765ae8075037d346e328910b02ae00340c980d5126612d2677cdab10a532ce10f88fe96bb103c452853300ea159432c880d135214445ae8541031e32a218cc3fb1d420c6455e4c11831a32ea295c64f0a560ad221dc5111a35073e87281cf001907f6288803507f210ec2c5858303fa16f40058b7388ca0f243fc45358a0e304222fc4c11f02365c65d821f0b0910ee1fc87b2840b32ec2a082050461103e03a855c87830fcc80a407580ea228a153c6c9022d01d603a801d19de10ec1e084e709d20a9c22f8535081e175431280d1006e0d9448a862f86123fb2153c2a7006d) (ReplayFast.packedGroup 6 0x144c5d94be197c200a2797c0d91e5d3b9e7c980de8e170a343854e69a26a34a2729c0271ee535c61468d7088bf144422f4beb8d922faa157c027055d38be243917a8347141c0d14ddd84fe3b9a53ec27d14f931d663b8c7493af182c4eb496392c63a82697c28f1f85308e28c8c22976f0b6c5db42358a2a08d2694c4bf0911342e01a8f4699c7121c7344ccd872638ba640c22f1ca52b962dd8ccc95a317a446f4a0d86a637722fac5f50352415224bc26b06f90a2e2d98d2e816f2b4414580b7092e28340028bc91902228443e85e711d220c456c8d2915ca2272640ce8f11412f2628885bb0a7641ac29e4a0d892e229a4b7c5110b7625d429e43b9869623a46408ad2816f2834002828b092e2b441dc896f114e0b3c05b8bc9031e46125e4c4b3217214fc2a1864f0b9e397a506c28b15a2125c7b2896f90fa2b4424b88a71d1223a44178775176e02dc685886a877321f424b8bc9016e2b445db88a720e620dc37888a110820b741dc8ce30612215c0c782cd057a1e2c25a43b9954a210205bc28b016e2b4424b8005121e1a443468a0d07720b3c7b2819112de14f27b2c8a71b4246121dcca0d016e0a2c346890f098600145e4819107712f265688497114e21f474488a111162edc4748831105e1db456c87db113e210444e8e1113e2163c7368285034e0b14045808903522f24217838711c13a3e7b2889c941b0a2c48780b70d1a130c5688497000a3efc506818d077314f42a18513077128368548bd11d1e219a05bc28b172e0a2c00284c3098a243c05b8cd9136608ac6c685430a2628ba05bc28b09862b4424b8005016e3efc1678a231fc219fc3268ace816f0a2c2618ad1092e001480a8fe11b1e40f46c786950b1a317c82980b70e0e28347448e7ea0a741d444c503d859a40e43268678a02b125c80a50198b1e39fa80ac87d176e0b727f1c6cd1d063aba7dbc6cd19b2171468d86930a26243c115822716ea40643204ad185161b340028ad11d07130c262890f13b61a54730c2271b4719045f1846095a31b345cb449785161b1c56890150516001432986c70cee2b4433c8b571896096c7308369024a3f8c26184c5121e258c5eb88ef0612368c2bd8d8d092e0b441308fbd10f90b7616e886a9cc30a2c363843b15a30a2c49686530d8e2d5c625825b06d204945684d1b96ba17146c64d178e52031a568c6b712622e5c25d82050986131456883ff13b6002c1cc90db154d1eae19081a504d21eaa5d9c53b17660e6a596ca9310c5261e0c48e608437261c10d44d3834a2cb454b43df8a7a0c660b38af6843714442d9853b0a7a42e410d428b914a21f414584d307be346c68b83189a3721f4002828b07be134c68b87431046407c3b685b3152635bc42b4d178a22414a1efc4d31a2e21f4654881d12f222841ef88a69a2f134c145800510fa2f4481e89878a2216cc29d853d217206340c18f5689a7134c43e48118ca62d7c3658ee889a72044329828b1a36261c16780050632193c2888fb709a63a0c832818f1dc10c6600290ed11420c44629831910ad261e40880050ca6125c4c38d169d072284741908e902321f4445828b20da43b424d8567062232a4411881d10521e8c3b0876d0ee61bc4435834519c22bdc6628deb18662b4c4088107834e041a836c653143a250436586070c0a312c1b481250409252e3b687110a0e3f2a18cc18f1ade252c2df8318a0d742e4834d1691c52162282fc2d10cf1134e26984b498ab31543a14d179a2e1d0a829d01f0e8540f6654901f903a25e486888a69f6f00cc7fd86c5024a439c25a84bb1266104c2ec83ff1f2b144c29d4f678206047c0a04f498ca236060ab853c9a371b2c6258653051625043028607143a0da40928205054b1b2c6258653000a19e44a08605143a049487384b50976104c1ff85130ca20a9429f4205896a12ec20983ff1fda0812145c28b1149134e25d893308263d9c7a484d299a33b2c4204c5590521bc4765428b9f2a0a2c4524c4f850a360454949459a2e0dba145c28b0d96312c4a086070bbe28741b78369128a04941ed84ba928b20943ef889d128a227a59dcc05189e20ba4c5cc5518091e2e02680f101051cf67db889c851721f414588a6886713fc81e428b91160d2c45281cd913a0c441454085884210643204005839a00140428b6f097e19bc24584b5091203c402988ef22f5021600281cd1a3602143638b96810b073404285551a3600143638cd90a66243c1158cbb08750b7643e888b19a22102042d01f000a073468d8b570d8e312c12d83430bbe194c042855b1e3610ec1b48105024a3f8c262890f17ae21ac450830905ba0b4444589e310810b7633d8497012e22741848207036613fc445873d075a39fc22e89850b4605bc2198cd30f160b7239ec4ff075a39fc22e84770b46262c39e87a9078e1d9c59d503d875a3c9a042c0850ac13f8e3638b570d2615cc25b426190be220c45a887304c23f8a815c89d10d6215c597889e95a32bbc7f64085a03e00140e68d1b16ae1b1c625825b0ca624c400c8b97098613141b48f13023e04947f6808515a219d48784ad195a219ea7f6c0091fda12ea80fc005039a346c363892d202b33f421d4fe18986243c6c7822d0d29346e00281cd0cc6346a747c8531d1e2202331c55920c215542ac85331fde198c7f088a1230a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2536011819112992f96731802901a21c2a490c2cf12412dfe2ac82cd1ed524861468e631cca0adc0c880790051048e2de81228d4b0a347f7832f0d4a2004490868d098613144878b7f1692399406c8cf50ce226f40f591290a8524861978ed71366173c2e880d1024626f46b881f512420dc2400c5110b762dfc1bac54100a614f20f2c657016e0dd40f286530d4a2294286880121d9143628889d707be0d9c01b84e717ca0fe430486bd0b7e3a0a1efc9d71c0e341401b41e590d60dd445381e5114a286419088230ec2143463185e70a2222842aa83de8a1b229450c823f9b6a20720f2c8a706ea222c4358657016e0b6c7db823f06a209f4761889f0a0e3274418882f106e1d843b6850d0fb637e43788cc31c8637b40d481a70dbe1d2c38081e5197d3b0e28885bb1d863bec348890f03e644cc88a84af895e0c0a761c5bb196a1bac8228fa69d1f0c74616423f8bbe3edc352823f11923a2428885bb1d1d08fe35285df0a3a17842f381fd047e1444747c5830b0a42e40f981fb12213a0e4a48ef10b1539fe6bc81fe9cdb0c7c6164cd9869a09941bf4c9588ba1bfc3104b5d8aaa070251fc03712eb13a41b386c08d4b1b1c2cdccd916ba3e9a1efc5b307bd0dd6435889d111625d464a88a7114213fc2f3845d1cfe168c2d2859b0f761fd4310837509be137451f86fe86eb20c43fa87bb06ea13e22cdc3ad09fe166a1bac6a506ea1882716c35120e5384e51f86dc992b227464a8657016e1b1c6b08e1b12ea222c62f88a115ea227a6f1c2650c3d35866b08692992b32544524da186ce341264acc951139275e4eb829501b2378a682c0d7067a315a64ac9751d85315e01884e91e9a046e1fd811a93af182c0fc89d70a2e30061fd858a9697139c70383f90c1223ac25d893301f20bec2c349758cae02dc4ba86cd169639324bac86b114a25d4453888b113a286427f8823103a1e8c3b689791c2609f41a88a71179a0b143508981008a3112589c6a30d3e0d0c2ef8c2e94e328644118a4584fa1c424bac657016e252e329880194d61b2c35b8f6f1001204668288e490031b2c5358663a0fe312a307c18f130e092a05bc0b71145106e2dd89751e4225ba1d0c90f0969092e0ed81d7049606c21acc4ab121e1a348b040db8d92389c48780db154107062888c94816f21f41ac850709fe191432180b709aa07041d0841b10d6183c44e866312de230c6ec88311802252a307ca45016d106e1d0886b08361b1c67e8fef18bd106e40880b6874302dc26a83a110d624b430743a18a0e02dc27384e9100229c436586531702141c27e83a10836227a1d0c4ff0c8a13f462f88b910b627f42ff8a9307421daa538c4fd1eaa21c420dc41b006d0d6643e81c111160d6458980b709aa29c443588a717de20c43b68a9310ae3684600c2cd016e2ffc331818f130e06c40e98e2d04ee0ad4114864f1add2c4e1ac8a710d8e21ac4508cfd1fde227c57a889c94e302dc1ac881189aa22848298f5286b302dc1ac8811148b1354307c60f11490d661ac8811925a21aa1acc6cb016e13a4273865310d62e041ac88110aaa22721acc6cb0ca6229452285ff0d7e0da4126825306b21e4a522c51d06de208c3b68a471f952616736859907c907060e088a28e7b291470c423f917616ec461421b94e220c20e0cf73038221f411f8bff0a0e13fc27e84d50532086c6008bd10c1e227444f88a50ab216ec5728e290b09086e11f850709fe0a6410d8fb718be38842ad8fe284370a645e8855b0e7a086c80f8b1311811cf645c873d117508fe27484e70ca6141c27f84fd047e1b1c44e889f006e16ec30590710d7d08fe445887d0a161424283864509363d4c1858823103a20a43b0876d0ee61bc457b8a7d14b20d146f581391f8608fa400c6cb0ca613f47db8c5f0bfe3abc2da910f0d7d106e329841b05bb1b2c30386be8383070443e41c5a2d620020e0cf73038a222c13f81c109aa0a6416e88a51142229c22e85e71d1e301459d830b0cc620c4419883508d22f243b08ad90fee2c7c44f854d08b2084c6438dfd20290b767b981c51116070426a865309ce13a416e88a1114a1b1c185898513c63ef24c2c89d06161b1c01b865318a6215c168845d075a26140b38af5113e182c35f89e9049a074400790d907b12bd62f0901885bb0a641a282dc93c70b445d3461595ee0a740b78c56838b071443e441b8b6641c20e2cf730382135414c89e317fe2f442ad88a50d9a2edc7f181c51d061df434986970616276c07984b90882185420d8e150c7d278e7b981c113c63edc45249e39ee60704329888b0532278c45281cd113a2b5e1858ad693c71b2c27484e70ca62bd4329827f061600dc4208e190686278a57ac27f109a00dc18589e30c0e2bd282fc2270c793ede2aa8fb6839b1b342ad905e8383073426a88a10382414e73e8826839b21f426a81cd0c1f34cc45341cd8c1e222c36586530bfe1afc6148343039940f631c841b0c7d183e307901f0381183e32986cb207a155433c827f11160704411860f0eda0b448b7503d9116227c523889c9f873f0c36f423f8e5a1d2c681823ea02b1bf436c8fc380be0a721a4c34915a53efe03384789f2716940bb89549ee702dc4514ee7800e3b9a734c4bf1cd134562e18d149ecb145c8904f4788ce12a20fec61703f931de8018c769767) (ReplayFast.packedGroup 6 0x5c329865104f6108c36088a504162a3c146829310d600345d985d3113a30640298feb073619d425881d11eee0c0a60cc42320fa317c00b81d502ce06647bb802306060204256848f073a149c3e6876718170c8414d4bb38ab20ed46eb8bb2951f108c00b865310ce174c04c82cd156e0744029818b055640fa433c559125a3f4c14b420b9f860a341498867001a31841da84b10956123c7208302837b00c42ef825b155a093c12a876508463d8c2e986530d82193c0de801708c622cc6a282ff060e12c45478ab70416398a547c24f04b63bb47208053091d22ce7b180170c9e00c404c82cd03a205640c5800d18163e0445941bd88c606f2211c4bf1d021a5c6c48e41091d06f632784d51f8622947b18d4505fe0c1c2e98867113a0c2473184b108460e7454781bc8ecb194c5008b6f0eca29064c6809990fa2294188886b1952209441487f70de229646da8345169e227c04c8c18940b2814247476596de194c36084d5159a005c7e5855903aa24b443e88a502ce14c40c68f81091e0164435895f0eca1d7c424877f1d951d964af8ddd0eca16445204fcb96de3f0a7e4c6770a6612327e1c87d114a22848478b450fea2e327dbc591113d35b62e98052936b139c4da486798be227483e8857152e21ac3e889dd15d9214e44188531102221c6b688669f4b0fec78843f5897612cc07a83f49f37320431d4f8d927a3a1a7a9c031001a0a5473f4b0396061a7a7a6cb53060939fe73f83069e7b40ac4504f2f83e616e42c24aab81b22aac48f4be9804a2fa2179c5010bc60bca787c1ef06092aae7878aaa9e4b0a0c79742f38ada0bcc35041e589863e9c48784c511de07cc0f2493b8ca2316c49d85c30d310c661bc825f063208c270dc4bb01b20be47b186508bb3386c4264529851a398c29485d895b73a6445e4735919e231c43188c10e6a2b6c8274f19a0960a0a621c27d1885280614a8a009a570d4413e81a51a552ee65dc86a29de308b40cc4e579cae12d2776c031006a0954556830705fe3c940ea4ec3923e07d40f58fa500193a1628881f31b2e1622724c75d15ed24266eb89090a75386e42483cd1089375e29f822d0a7536d613e8dce823700c4019811a9acf0b445f84d619ea6231a6a5c8c90b4222ea6a0cf3d10f134ae2f3817898f32b7450b4b2d965a221a5aec5151dd90a0e14183049697190431b824f04e91d4e1a88752964713144ed4b0b935202ca573c2931a55165e0cc824a81671a0c50c80b30b2e21ba523c847148e211256fc32112a12a964338aa510752a664af8d4b11c9290658f852a925b1564166860e91b72c8c60241df8fb6163c4a3895503be36c43cc48b3873212e2400c4bb1e3212d2295c52b18f213e2352c8b51166211409d845d0d4906f645e8847037a21723efc75315291e1e34c84231f4d1a9627c89eb155d195e1f78fa68aa7063429e419b8456066a29ac24f03b112be117834088e3386c6b0445b86a2117409d86a113d613ea0f2c4af226505e656f86a0811f350452740578cae02dc24d81e50532222c02b894b1142023c44e84ff08e2227c778907d1f2e22947cd900110462094521845b08aa1f243fb87df074e27245608ea90a6a251c1f2814902f111c64a586531ace2d2c77d408f8cae02dc02b865303ca1a9428690f280af229c02b889f18c6023c4528471113a08fe11f8a4c88e3222c04788a5114e015c44f85070cae02dc0f2828d06a23274418882f0f461db456c89a91bf21a0c3438ead0b3a167c18487010dfa0ecc42b81a5033e154c36f8ca1070a11da1d9c18f2071023e02b889f0a0e229c32b80b703ca0a34496832f0d4a228444e858f17120d4481c8c9d02ce2a6202bc8a71116079432b80b708e2229402b889d15ce13fc23a808f10ae236c74281a5148217e42fd8787106220bc3b689a91b6e3ab432383b30e011e1e1a88bcd142e237c67686dd105204e41928786811f0d4444e84ff11160a340d9831b011e1a0c7948823103a137c26e876d12f21a842fd870d0766191c24bcf851b6d0ece3d18711056311dc14482871bad023e1e684ff0b5616b40478831105e1e8c4d48df90d0e3ab418487011c3e0164158847d0e220e9c72442b18eda191c23486df034e36da047c3510d4226045e68a170bf633b446f802f10521b743ad86f102720c9424b4057914e195c05b81e508e20a342888b7f10ae0d44400855505162d742d984751e9a253429e803701ae0ecc0068ec3011e0ac402b43b387663e346e24801834a228483985e710621db456c8b0b058511c6496880108e236d428b8be088e32004496851908e13dce32986cb17013d4e46085e10f9e218a79fc2890dbd3bc6146832f0d8e1a5434b8b9b121e3f841118cf5169139e673c88ba88eb0a3428c81fb1e9a3cfc300803701ae0c1423a8e6296ab03645aa8ef109753b0e06c828d0066023c02b82b319ea1d14761405781b2015c60b8f2e811f01bc04780569e9b180c0fc8f3e9df7275c6d0cda1006d359e3638cfc97c30cbc5f08d67001911c60fd8007051a0cbc7378d2f060a03444778b49222a11c2778c3f31cc53b0e06c828d1f923cd425d82ed07e6408a6dac28d065e33f46da82b51d07199c3284db5851a36d40ca822d222a2f526dac18b17c3243c76b85c117c134162748f4c997f009401185d8977b144414681891779)) (q (ReplayFast.packedGroup 6 0xc640ab86cb009e00143638653222643b416985110cfa1944071860b0c1200dc14b84b50c6a12046eb42978a22032c06a8d971b020a5a071c5110ca61b141a180e30b1a16fc31a80bb1fe221f218cc1570d96194c27790ed0a2226341948e0706310ca6288898d09de415c18cc3cb0fc600320dec1570d96005c02780050ca622cc0de83290d8a1b8c18c80311ff6120c874887d1e360c446df882310521d843788f091042257c02c8167091a19cc7ee824b02be4162241c00900160a5c5fc431982ae1b2c02780170dc6194c36280050cea194c3628319155a005c241816703aa093c01b46e38ca61b1400282cd0dc600c47fd8fdd17fa06c2371c6c5000a14d433ace07088612ec5778f108a6b00dc5568534865322cc1a18329063220a43788f0906422a8c4204329800a0b3412a8031024a3f7431a8bf50361095682b836913d23742027c1570d961b1c32984e709d21abc0278255114909b60f6826d04b9095604c84930652095428886511012122c038807b052e365c872425589aa09544418f0d1a4109562498803114209542c680371ce243946188517001a3e04863425589aa09521cbc07109190ca604c849309aa21ac45083291ace42448298d5886530ca443e4099892639cc03e82cf18ba0262194c2850622025c239849b20fa174c04c886b1b7e207c4108823007a03943b6806b14fa351c38a409989260b3c46980530cf9013e0ab86c7114a21f40ab86cb1142194c36384d509ce13a435780990652144440480170ca209ec5f68311072e1634872858503ba1dec1a282e10ee61df476587eb006e003441c8251009e122c2ac8e8a872f005c4208ecb0f021dfc3b689a91dbe45bc496886a8653229416ec8a1116621f412ad0531b7d06f645090110b42356c43e409982ae1b1c3658099037a095400b892c84ab21f43b188a4837b41f4452887d1b7e209441487f70de23b2c818415782ae194c37181bc82af194c1cb87d705ba06f45b7832902ae312c35e80050686182c33b8369024a12ec25a8635114a15cc2bf857b09821204484833b04aa097c11881670906426c8ab85a10631120e78d882310521d843788c0b1e11095612a877f0f0626a43fb909b22ae168454442559bb63c220abc653037a139c274905b0ca60e5c3eb84e902822dbc194833b002e06f435d836902ae094c12685110ca220242c2858b10ce365c258804f0205055e5b788a5037a1aec2748369182e194c1cb905713d2094c126801702ae0ca416e8255090619d4459c89d0f9b16844504675802e0ca478d8397037a194c33a867903a2059c0cc822d22aa014c27e848f00b2227429187cd0ece1bc414f8f088ceb005c1948397037a19d40ea8199045a009c47f83bb091e01644594483895a2024241864f0a2e43da12acb6f1006161c2c68255091a016445288b386323c6c41188290ec21bc45a38f0882af14648728651101209547e981571c6e1222194c397037a194c1668ab70cf62e9c00284e709d20f2c194905a90a7139c84043978ca606f41cb86e393ae25d43718e07006d1b8e4eb89750c26432c35e46138c1242021cbc1bd0ca6184c32983970f26001416e81bd0d761b8a3c9c6770cf21bce24982d28dc71b8c24986770ac214cc22f84888dc72dbc88986e31e360b4c33c85610a66117c2478db900b2163476d4397837a194c1cb86138d821afc70384e906d50e5e82b81bd0ca62ff41e583970a221f8c309439785ba06f432985610cee0ca435e89630c1643a41b48f131e0a442c09284831ec90ca63298bfd09d21aec1b4825306520e5c35bccbd04aa161a1cbc7c116c20032194cf810956202424185870c9e08b46d542dd837a194c35b85ff143a13a416e855b065240f216ec94b037a30a432985ff0d7e0d0c35b811705ba094c12687930b1a16e45ec8f8104aa26b42448493114a2274833882311661f2441c8aed10750c666df839684ab32f473b858a837b194c0de84e70d6e312c35e8d1f0686177c22184b309763e0412a8e1b05de0bec83e85d30de60c9c18c47d7892636ba18cc8a510d60c84472882310521d843788318864f0b3419346f39a3e41f462f8d6108770ef444e86f3113d09560de84e70ca61adc21d41bd8ca606f412a86111ede1af212ac1bd0ca628fc12a849316be045c0de8f6f0fad09564a581bd0ca60b7412a8f7310a60a961b486bb024a12ec5d5880084ab06f416e865304aa155433c82d3054a214e7b786c0854b0da435d82a484ab06f416e85df022e229412a836e85bb194c4a086bf09d20da20dec1bd0ca62de430382dd049a214c81e48b390521bc4687887c90a7045c2ad8555128a229212acb451045082e73b8052837b00c432981bd0d7e0d944f48b6f04aa124c6d78a2504163c6c88980590dc60c846e74255849a0d941a1865310a6194412a8b6f114a2a3c3b1887c90a70d0c1b2824d04aa2dbc452887d11661d8a12acb6f0ca6290456688a510fa09543b1cfc3114217848474255802e156449681d510d60c440b3895f0ec61d7c3fb877f154640c20dec6530bbe096c36081bd092609543b2cd891a510956249820b00e2016451286771b5e095432883cb0ac214cc24484ab18c2003414981572226150442986e30b1a377212acf630ac1082e33b805b091a3f246b641bd837a00c42ef825b155a093c12a87650796) (ReplayFast.packedGroup 6 0xd94232409b8022228c02a801100ea026c15381f5040638bc80383b5076e13a4273803709ce1184277858d0baa14e4067800d0c6603cc14782ba89df181c31b863b0d5609bc01480cf1ec63d240064203891e12248a3849900f601c47b1890883eb026c02a82a7002207d41ce820283eb229472d9032813700444518055002201d404d84ef0d6a1aac326864b00aa139c51986370baa03440fa8a048137026c6558e8709de0ed45ae800c89df01541538c1281370154008807501362d742478489093201ec03885d51ec214ea0fac0d101fa0a0c7b8409b8022396c02a8075054e13a4273848f0912126403d80ab015222940fa802903ea118432e880d13522d0c04d825d84e6076c116863a83eb197440689a9004e2fa40e185970135070e149803703ea420417f409b8a1a227202ac01100aa12fc0e18055095a3e04273809b2102183204dc4e70796026c02a84ab18c213a42e9803680ab026c008852904ba13bc7178533200e122c05d849900aa192c32688a304620cec45088a5212221f42c8881e86770b2c7b5423190fa19744068775114a21ac1a2905c80ab026c294825d002213bc29983b5200e08c4717848b09320edc45184e909ce1b5402a4231981e003465f85151e91015602a80cf006e194401485310a5a08c419d9140846300dc35f8f8f049e08c419dc30906763b8445288a11356164484844ef802209742b588a284bb00444518011013614a473484990dc6401c1db83b520061aac12e84ef1c1e003406789b284bb004404d85291cd2126437183b520061aac35786b309d2139c3b9800d006e24dc0ae816104ba097c43e865d068a205c3788cc08ee7004404d85291cd212643719007076e400c35786b309d2139c0678037136600a434c8221044e0974450889f11e2067448146e39cb6123c03d80711ec62e1a294c09b09d2139c00886e311461dcc2998cab076a0edc8038e8701a200a40068293030e00dc0fa90810a2a14f417f8529095d1dce00886e30ad7396c452886b04fa15aa371c09b182a004480186ab16ba1b8c65583b523311b8e2478489093201ec03885710019026e26a80110dc600443b9809a8f231a4c34b8e810f0f2e6c69e477d95de38ac4b08c0e8137026c00881c99cb6228c43e81c910d5026e00884d501361b8e25f86e28137004404d86ab0ee6396c24780590efa1e0e34b830907bf228c32c880d0ebe2b14435409b80221dcc04d801110a6135472d848f0912016424c80ab01520f7c3bec8a3114a3b8c43543df9146396c327855d0cb220343af886b04fa0a7414f830902ce1a6417f858d02c6092c1ef409b80221dcc04d43959b161a5a04dc01110a6396c04d907d1146196440689a907291dce1ce88a30cb220344ee90248137139c1e580110ca2371c694809b09323d0c03d8f71073612c41f7893900511d8e21d87630cb622fc45b8861165e21d23b1c8130fee2a2a39fc80d13520dbc45246e3a0fa1b8c4628d2111951b8e32c880d13521a0c4f288c68d17163c4b8467595a6221a32bc659101a26a432b88a5212a14362868a4d10e1195e34388b910ee3ec471145d386ca331c006457193661a6432b87868aa73a34244450d949a2aea241c4610c7511967c084bd095a07ac13784611f360c0a1efc3df0877231445a88bd10e62a7442f43df8876119428083de88cb279445f443b93ca22da1efc3df13ca21821efc26907be1fd454443df8f922764291865b02ea21d2194c34510790c6609c837a85a70a3486e832b043e0c12105c13b1089055e28087908023055c3638011114906ee4e384fa809f0c846da40118ca6013c00881570d8e14340ab86cb0022082c43588a11f6e06ea14bc4931acd082e329804f16ba055c363828d013219442898d051ec6024c50741bd8f922722071c4e70c120fe461284bb0a2e4462008c1570d8e013c32980110d96038c57381bd13ae082c01b851709ce18246124255827e03dc7be41bd8066315a071c09910d609f419085d320fa124c4c182d10cfa014c24680591041004602781570d96194c00b801101c6275c57381b1037a2284420845d0276227443585a10d15082e4eb8d05001a00dc06c89b4837b0a3419382cd0ca23e047ee866f04161222071c1570d8e1b2c83e80e310d622840ddc32108ba227c2f08ba081c7055c3658011009e2284166828d113e2e343f985711139004602781570d9622840de80e302ae1b2c3638653040a3b64013846510ae2b9c13482550ca209ec008883b1d9e2112008c1a5002206ec39f88f305860d0c1ef425593ae145c68283c90ff200da102c9d71ee106f602781570d8e194c146865101c6275c5738bf91a0a00dc2738b550019038e0ab86cb1142227c2f0843a809f21f4071804f000a194c249867d05a2055c36586c7013238f2071c1570d8e229400b804f000a055c3658653037a0c6407182550d8a08147fd85110ca20a5c25d86350ae6154a102c04f0ca6055c0028017037a038c12a86c506321b2c1028e0706d5081600b800510d60c841028035088612cc7888f81000e28640c681b1104a20a40ea87f70de2097c5349030840b001429a8aad0c220814339824f20ca0754813848a84ab415c12a81250c6a063416985110b7e14f2169c12521ce20042898dd684ab415c1b489e904aa093433981d5031a18d47c0909e81c7))) (q (q (ReplayFast.packedGroup 6 0x12cc25a83f301962f648a241bf837e0354071903283d70354071801100ea0144059820509823e045ec803700a217fc05981eb0d8a192c8aa42059d4243a416b41eb92c609348748f05098212f45ec8482837f014405980d512622292071c051016617fc76c80e31e5e192c84086c482ff064465d40d581aa004402880b303d600140df817f040a00dc08282370a2209741ce8f310a7d0976450865910261e3c40588f30fee20344d4887d08ba34c41ea83c716da17ac1ab861d1c7216346b742379142196440987f7101a26a443e845d1a6222742d0861d046e1c22118c5111bad08160088051016603540f58005114a12fc4b78ea121d2396a071c60907f22524071417f8166014447683f907ea12f45b940d583d63b1c059800500a212fc68f84b51d4212cc0bf83f301962d0406a802911de146434c914503360c24113822b0d5232f4328848f091209ec0ae8081015235440ea8e3a83d701440598ed903d606fc10286091b410816008805101663b640f586d516ce1b0c3258c25210107ae25f85c3231906fe00880510c1602cc01889d7000a05fc36a86bd0d86192c838858d037e196440689a920cd06fe02880310166275c00288a502ff12fc7bd8ea121d20edc2af8ae48167004445186590022202c479880d1352014427384e9037e0a9c05981eb114a09742ff807504620814833858d12ee00341488077091612640bf916e84bb014400881bf054e139c2ff8075046202cc1ce820507960fec37587e30972163405d8659101a27746fb88b9103e21fa0f5c051037e0a9c1028ec68167014427381bf0bfe004403a8231054e13a472d80b303d508c62608f81097a12ac5ec84610b0e087431d41eb8cb20f2c3e086b90c6216344bb800d0aa6123a0dfc0111e6506866968dff0e7505fe03e90491dc240840c783ba8167275c01b405595c62282028c011114602cc02a8051000a05fc25f81bf0342264c0f541f584e6062c0ed41eb9f020dbc343894d03221454289830903932bcc00641a182fe12fc45240b382fe12fc763805182fe12f47c084c100220684240848701660a3473182af05a6437415b836700a2062c09f8019207502ce0bf81a1002212fc25e8f8100aa02cc03a81c91cd60ed40cd800d01b22aac7f684bb087218ec10e822719e902ce0bf84bf08e602cc1a1836506ce07aa059c17f097e004436a81a11f02015479a86c10c96197440680b3135214cc1da88a510d60034472818716290686008817f097e3e042608055034201d40fa8c131cd63cc42a1420383aa0b2c00b41f5802201d402a81c91cd6375c2a1851304f2087c67a8f748393229432e8b0b101902ce40689a9016622920d0c01102fe3e0425f84bd00aa11cc36a81c906860d941b381eb051a07d40d08d6b0c96080a0d0c1a11d4e163448342038ca23d8c0fad07d120d07be34188a483d709bc32e880d1016205c3af88f30de2229443583211fd209f4532803703520a7455180e9026a00ec2128cac8393015436186c11e6a192c326911d1cc60bfc0f581ef1c0618420bfc17f0022072403a81f500aa12d425982031c5e32f480e8b6b082200cc21c848b093208c412e864b0c9a253419d802904ea033c31d8539087d08c6008817f040601542598cbd16d607241538075096a02ec118825da0ae4542118c64b0cba2034118886b0ebe26a454c887c846321dc44383450cea30e432e4203802207241538e5b00ea05fc1018a8d0d7105fe00881c900ea015425a84b301a205fc65e90c91d8a17540cdc515030e14f20bfc055096607d425a80d715d6034448f8011039201d40bf8f75121105fe00881c9054e396c02a84b303ea12d406b80d1123e01d4118819b05f200dc1f58439172600a432b827302fe18fc356848f09121944692815f01520752118c6051685066e0088055096612d406b80d1123e01d4362864b0c9a123c2448d25015602a401b83eb08722e4c01481ef04ba0bfc0cd902e839307d402a84b30022072436a8341046245b48738368846301541a081c9002212d405d8e5b04610d060e480110daa07d402a84b307b612d448f80d101ae2bac0068293006e110c1f58b670d8600a4325834305f615ac65e8533030e14f40b2858d033a1974406880b0fb623cc161889f0c8a3e5c2b6426f8cba202c4798fac839300440fa8055096a12cc13780050392080c717901d16d6016c0198b5909321044325864d00a20d0401180cf01de080484c83df03122b3a1efcf1b164a060c0b2819d10fa19741a288f6868326cc0148699045614f20e4ccbd039109be02a8d1f002207d425a84b3123e034406b8aeb1e8609bc1a086ad05de194434c8e770b1a26cc72d8dc71a52157428d8d2502be02ac0548fdd0ec63e8c21d434185fe3e9c1f5803684df0bd449f869883eb07d40088075054e0154259803516d600c425a8e5b05ae181c01a836501a23b0c362864d05fe12bc1a08be904de120a0fac01103ea0154259803516d615aa0fac03508c601542598b6b006212d40088dc71a520b5c02c80f1009a0d947618e6f010202ac05481f50ae226cc7b1800d0a8214ec0c1856483eb0d9401880350aba07d42ef85351e7907d6362864d177e0f7a04dc1350dfd015600888a300aa004403a84e7013612f42308f8109820a9c7b8860704de07d431d85d50e7e19620fac4e70c0e) (ReplayFast.packedGroup 6 0x79426a8a7718be004444c88c315ea22ea0f2c0110da612fc0f28e81072a371c02c878283d7230c31688be83cb004436984bf0f21077e46788cb1d3e23020e7c1910a79012632d828511e9004600880570091070e8288b48816f319c034407581ae2002024c01100ea02dc02480751a1103562f587e480970a1461d40498096012403a80d50c120fe482b827081ab01d443e804900960354288865d101a1d7c002841b15ca21ac0b38a5681ab2274025804900ea035401b80111262228432c8813101623cc3c7887d050a04144458b83166a0eb41e38f85166106ae279862080eb0124025801100ea3bec30483f9129223ac25d893301a20364014800d0a2e0f0203ac04901aa012c03a803706ce070a03ac1ab0c1201d435e41c38356381c36280370236035c19e81c3001a15f450041c383ca24ea0d5c64d08e2316c3568bd480eb0fe44758c5b0d1a07cc2c34049914601246848011009206ac450807501aa1a6c24d888b114a227c32e8507101a202c40a881714a626a46fc88f3163e1bc443586871d5a1a0c1468309064616342ce870100421bf438f87b5038600dc2128605039e2db4272834d03522b2c04682c8839f04d452e8e1709f5070e06b8367060106ae0248659101a26a411b889e81b7087c0ff40499146227c02480d50096004444588a101b601d4283886b0cba09f4406880b102e27743af88f30de2330c530887d03560d145c18243113a37b40d3859914f106ae5f580db0d92346c3258e0d054a1af2024c89f0c2e004402581ab000a222c43e8f9703860a141a286590a0e21ac47c8049101a204c4ee87f712562ed448181df033a07ac44e41ab8c2e004406a804b11163e5c32c8507101a204c40a87a713ba24ac3928857120606a40d58425039e21ac146832f0406063c6fa82b500b20b2c420813b013a022c7c28a4a8407339444e41cf8c2e3e5c008888b0cb2204c3fb81cf12562ed4406875f04fa330c1018cc8835718440d580368407196440a8b1f101623cc09a834f14ca045427b41cf84ce165430f41ab81ae0d9c3628e57098612d2077c34511010356008805711460354684804b01aa0974077860b002200140e7888b114221f444e8659101a27744098345050a202c47982c3040608cc0ce88f910ae1e3c27f826d049a117459a83ad07b225cc2a4800f02ce06aa136c60b04e209b41f9890f0e2508ce0188fa50019080e27f8031006a43942c6890081df0354025887d000a03ba0e1c659102624ac57c88170de21fdc406875f04fe103466183c704f103be44f88a10022222c32c88131256240c0ce8af90fee20343ed89dd0a0e3e5c24d83bd050a2ed46fc879908d21b7c3ca80ef038621ac0f5c18f03d6097c65741eb8406074a0e1c659101a0a143cc8469101623cc3ba83c7169903be4508f97113a33bc34584271309035601880350096275c1b280d501de181c03a86c50c96227c452865d101a294c4d48ec910d61a1c341889d129a0c242c6853b0516070c20e8be481df03544eb8d7a81ab012c06a80ef04ba197440a8b1f101623cc409892b0fee20343af89d70466227c43588a10a0e3e5c13e854b198611740f58459078e084c6b18cd504f10a2e01a84b5096603445b5890884bb181c03a825c839f00c401a860b0a2216ec5ee9155157a073c1d040d5851a0cbc06a427988b2325212ec6c904ba093431c8b23172d09c636186c50c961d6206ac0d501c6243a12ec6070d921b0a0dfc30d06f2082416f40eb861a1b72025c4e909ce00dc008804b13ae02dc684804b037e2c4407541bf809603bc0df85110022135402589d7016e19644058815163e21f447988130fee09c412e88a084e3004402589d7016e1964409878f11422cd444e426f8b763c8457241bf81de06fc450801109aa012c4eb80b70cb2202c40a8b1f10fa23cc40987f704bb0d14619854903d506fe00884d50466012c4eb80b70cb2202c40a8b1f10fa205c37888f3102624ac406875f13ba22841a28285152630cc1628c87034e06fc4358cfd0836227427f854b04ba0d6430d425d92aa37dc6f580511fc906fe142834506162bdc14e840d1bda00ec66486d70bd2152a075c60b0d921cf2025c01100ae228c12e804b01b608cc26a88a50cb2203440a89a9163e1a1c27b832301d503be008888a8097004407780b71d8e03bc12e80750c0e139c364903d04e2093470c864b1a36012a077c8a304ba03bc88e413f8dd22292077c365037e3e62025c01104de09e478d82d50096227c07788b710de322442240ef8a022b5c435404b8032004424a84e909ce012c09f80ef01ee009407d8fd509723a745fb4279910a220443f8f170a0225ca137c89510f6223c4348c5910a9097600880571146135444f88a11f2e196440988150fee24ac58f81eb15f108de58e88a483d7321c22e8c85195e0f1c0f542059942117464282130df907ae04d84f883931a5c3c38692837f243c25689388357296c0ea40e386ca06aa06acec31bdd014620384f48023004402888a281673cbc76c40518166014400880d50bfe01d40df81c901c614442d9828b038225345ee8d3b039e18d20e4c033046e13047c084bd17b20f74230863b043a089c11288ff0391038e0df80d501c601442ff80b3040a13047c08bd903d60f7401a83f907ea00342c38c1d00ee38a47e642379d42)) (q (ReplayFast.packedGroup 6 0x4dc2ae81150423154c423411594fe04ec08a837f154613ec66c82111cd9157645e855384fa375209bc873165220ea031c55310e620ec436887108ba136c59387bb0f7a1c8c56c87f715f209e409b8063079e11fa2a9c27d149e3efc4218849108e136c3ff87f304f1152602b8c348a5f1364580452d9d42437a277c86515262222248c7a3049e222a151c1fb05450d762fd835d0d4111ee2848c8a88b314f429d8191136d107e116819487671a0c46743859176136445440cb819612e2193c3950d3630d444e825184fa313450b4233850a21f20fec6db19a60e1423d41139f02044a0ecc45d2001020e28885bb00f31a4c29d841d1b1901be82b86bf08921b02012c02501060d0c03c81590d8e01bc0fe402582b20094004800700f20a3419781d90466094465a85bb0a22206c517853a8467056403c86c7186a0cbc14683b3004a1b3402682b70cce28441194251851a0cbc182870b0046009c11184cd1dad07f64538c3503bb0da44df87b683b3009403c828d065e01dc57982b7032219cc5c8848a82b30094004800700ae14d448f8e8716c22f846554083804a001c146832f137a01341578e1e804b01e4363828d065e020c76b858d03b2077401282b500ae059c44d88a7113a3534758402580f207740ec805701063b5c36686c7051a0cbc166866702b22d24012802308b219420acc28d065e08b45a981951cde0c141cb850d00160564092802517360dc42c5803507f9077612880831dae16ec197828d076607642c680790d9a1b1c037878b060a27340ee8343064e2324461886503fa3a645838c92864f3a24350882f10661f6c3fb8e9915622b6a128c32f051a020c76b8079056e37d4333852f0ca108ce82688a683b3020c76b8079065e07644d985cf00fe08cc6fa86730a7212420ecc32701063b5c29681d900f23b5c36686c704a2175c20f8d2909de41ea128c8ef00fe122a0ecc0790d9a1dec037828d065e19cc33782b50466005c0aa8b530b8207fc12881d88a5b01e419380831dae1b1c146832f1cde0c14092852d056e08cc722841509662ffc1b8452d851a0c1433985298912122c20f88d0864f020c76b8079051a0cbc013802304461744119850d0ce6199c6948e7b0ca1020e03c86c700de0a34197868d0a6a38940418b91064e07cc10f82b5087e19c42a1907a83872e2473c40838386055410f800d010603fc29482b70a263a0a041c00d010600a415b8e1f083a19c47ca4079865e1a5c29680790a6b12fc02b452d865e1a5434b842109d20a34003852917ae00a46b8804d1ca514a601180ff1c3d01e619786950d2e1084274828d1c4a088c5c88029038603fc0aa8e1e80df0a3419782cf1ca20ad415b805700f201bc286821f005214a434a84210d2d14a6146832f059e0adc03c8e5100ae01bc28682b502aa087c3638529006207fc477800d0a2e00a401986cd07e22ba2294c28d01ba0a0c1b889cc8a1b0a341978fb31cdd13be146832f059a34bc84b82b7046601dc03f85c11ae20374018812503fe39ba276cae3140e2dda274c28d065e1a5434b89671366174407a905103121c2a028c05108ed139e3238643152e1a7447c44e58b76144445744af845209da256c8311d6112ae0138b4a890717145504471804607cc7af44658cf6285433e43f5a07a0fd47f344639b0e27cc50c44598c9e398c86e88d1060a0a0c2bb8bd2887f107415d9051090e13321f0c3e10be615b2218cc810202145c218443b9902040428b8541086310741c98a810051109e1da848f19021502140c9a91312119c343868308ee0864076840b0dfa1b94010871b0fd22624233847708161e241d6839f0b5e0a04034803f007a1e642b48f468503262423b840b19c20a0436c4003800600f47a38d55083710c41f34407883a13421fac461004e09d21f5c02309a107860f082e081d70c3c07543e5919e136445843df914e1efc1b443dd8f6e0f164bc8eb087830a343668e4d065e1a544ed905101ea3d321d0c89d18be402a1cdc8a700220e521cbc30505fe04946f243959ffa222a1b7c3511af90da6563884086b32edc61943579af23bf41804341942e0d44852883086770a4c78742df8f9237da16ac493072d0b261e283c711c106d64aa861f0a0a083c0da8fe4854f21bc45484670f410a066b282810b5e0a962878798851732047e2427182560972136c64f07350976276801109e10076008801c849f3ff423c424d8012025205cc07f059e124c7bf80b8848708dc01a824f146618da11bcbe314661902119c28d056e399403f822d00510816239805684070c841a88a191b9a377c41441eb8d5e1ac409741e58c9a00442c58161183a3d3c01a80311f71077e2888d970a8206440c48f57082600a2085ccb3157904260858109058902f605e81df1196004426a88cd233e20d458f88330fee20c456c8761117e141c46285e1176a231400888cd0da6400c2cd8fef112a221443a8b3b198a08120efc4d5002240dc05e801109aa077c53b88ce83bf135400886d32006166c7f781eb1e36178432d8d5713be204c40a88990fee24ac58f8c87176a081205ec4d50022126c0ef88bf119a23145cc88b70bc2163c8cf87df1eba26e4179882f106606a4133842f071a1dd43ed87f7128e187420183e50f2e1d4437380211ae602f41878b9c83bf1354008903703be) (q (ReplayFast.packedGroup 6 0x13a425f8489073a401c06884e5197a12cc26a8d39113913a600888a689cb0edc4d98fa8852b004406c8295123e36745ff84f11e7639fa211c53500ae1d9434b84931f4e3e3421144cf860a0a0c0ff44ad9f422e442e88e4e87bb018c7d0425784ae06ba1e0c55516bd080e13e820286d70f7427c41c78bb2213a08bc6771ba619ea08ac3211ded0216304836a80f3045444580850ab601e408b83c1038d090e34a8b8f09d1045e08b8653048601e4366806f0b2a16642ff8c5f113a0dce1d682331e4d0c9e1a284ec822f045c44d81c7064e00944538b770f3e25e4554887c864f009408b80850ab601e445d887f115212b437d4243822e04541ca421b89b222320e6c85908ce21520dcc83f08ce210a08ac6cd010a01e42ad8115113a215c43e8a9303723f1c43541b98ede24ac376876b13ba13fc0d28a7b02ea06e41e7896a838f01e444e81c7022a02142ad887d10d6071442b41c7911601e444e80850ab60eb4435837310ad045e366811700ad045636681151471055e1b7887d108221ac78a8a16811f21b42338868810b073436681c7011e02141218fc11c9a16d42c6807904360e6c19388791176230c444815710c90c9e78d80790d9a01bc2ca85990bbe317c606870e84371b341218fc1011e02142da8079039a1a6c726858d1c423c6c193821b00ae0e52193c59b0a0200b4440421b899e222a0e6c08f0d9a090c7e08793038f023c04286cd04861a5c5b48fc11c9a16d42c680790ca60dbc0e68117091e229c1ce821b038d073678d8c5f0ca60dbc02b83950e2219244188771038e13ba047c0850b6a1b341218e4d011e194c7e08f1b00f2173434b8b69039a317c02b83950e2220c41b784e4839b122c247866d0926005c718800b0b2d023e366808504861a5c5b48fc11c9a172c03c85af0d9a090c7e0808f00ae01e4193408f8d9a07341218fc11c9a021434b8b690b9616d403c808f0b5f123c7188e7b16e1023e34d839b00f23c6c04744e5838e13922cdccdf10dd023e435888b1082317c047432790d60c9c45345998d7e04b435e4595806e097430389408abb222413f8878887f04b435f4243810a17345c8890f072a01e42c6888b147622720e3c653186a1a9c2f88eb11155021604286530d9a1a4c34a8079038e009c26184c708320e5431b8243004a10fc272c889117622641428432887f194c01286cd0d26130c61a836f0bbe1a9c41884c7072a01e41198c4084871b340808b4b00c60ce20e3c6cd0d261a540808029044e1b346d140858d9a1a4c34a8101010a398401440858d9a040401384c708322d2c0318b81067101e636685550b8a021403c864b0cf21a4c34a8101044e00a420e841916ea071c5a540798b8a15543668078810b17142aa86cd0d2602146d14237846e090c29e414d8a161e640a6854e84df16ec2888d1d04de10fa147c28f0ab9018627280608ae31ccc252456f906241ca2b6c12d04b915ae2ac8ab689d31a4c63986948487090c1128274895b1db4256443f887e1a620efc4e90b7611444b389590202077a039c0730019073e2e881ce8ad316342b740d58d8e0352224c44904b9157e325864d16fd1576146829121323d5a2a9c559002e183a030c5110b76259c3498101005208ac21d806089cb1704349893d083a13920b0cf19050605847da409f8a222b9c5088c83052a0ed4006406d813e028401d806c885317a4214861c874b1b6c1d286dc8a930a3418241d585a2005c0ea44ed850a29ba265c58508861622201cc43142d0f8e35e86bf16f24102160c41d091906d603d8101091504567d386cd098e393205ac493059e01f405a404789fe0e9c1d78ad908ce27bc2f389f10e221a7c0a6882f0f121f6c6aa84a3008e10bc36f874b0f2a0f9c2c789b9128e0f8c4a740839f2616940da406380ae132c03186c7004a0e54041886b111630d408a408380ae132c012808310d50a9e44d825b042109e618282ff024a0dc212dc9eb00a9020e02b84cb00c61b1c61a86cd0106223444988991dde3ac2041c0571136015c03184cb0d9a1b1c04b8c3501061ee44178eb1186d084675888a6810709f402b84cb00c61b1c1ca8c350f12229c1a087991aaa128c5708043021e02341c7814f18e1018e44580630106015c2658025072a21ac08ac7a11081020e4458057099600940318083072a0b6c0e68653114e226c7588831105e20d441b87610f122c7c3788d550946321c27a84f7080621ac1a8827d068237b46758c488107222c03180570996009408a839510d60b44041889d075a3ffc4c481378f720152041cba70ab2194c041827d12ca229a08ac88b00c6015c2658025022a0844439886d026e04ec22e84ed0f761ef43e182a70e462b643fb86f10ab2020c71f88710c3a415457c858d078e1a54184837b069e0b047b48278842309f403287a108ce22b409d8b2908ba1eec4f387230ec22b641d680a114920a9c1e7830912ce2be4455411590762124421846715c61eec58f87a304222ddc422855918e9035662586bf08923fec12e40639116135402b84cb004a152432986bd0d82177c12d834306ce00dc21289350c120e54435806301aa21041ca89e3157e227206ac3950f3e1e943d486ef12b623cc48d87f70ece157410889e3113a32dc13e8a651f2603546618dbc80c7025c03187a913121bbc39386f10f72) (ReplayFast.packedGroup 6 0xb3c14a46498882162a31fc07321ed18ce3198283096a12e422080368c67035c49146319a4a0d5a316c4270322357424682b7076a3f42213c2b9057a193c2138fd0866f0cdc11acb91066a08d219bc62d136601fc19b848f0a720ed4802462d8c6218b44dd84f18a2a13c2318c48f0c5b0edc707423589922e444d98191046a0aec3278fd10c3f0ed42a042359722064426489b3090e150411a84f0889f135c22784f48c3703f4181461184460c0a276c5eb15a10686700885681d3068427687990e221ff40d481a70efe1ddc411875d14b20b84472829d01d2079c2d38f3680c3077c030460f8466268a2a7c6050cc5152e19289ae848b153c122854a8c1b446487b42a5850e0a92204c4f509ee1024533447f8bd21864709874c808301044d243ad93f617e46f34065875a190c748890102ea05dc0b78ca10dea1bf4204847f07b2019400946078bf225b2271c4e31d6917c65fe8f8a8bdf124c75d44f18a263e2a145cb1f165102d6295828b08a1016e249867c80a7124c05a808109e212fc694805b191e23bc0ae805315ca32f22a3c1d700ad0b1e3228547058d0f9e26c884a821b05bc0868d64847710dc11d8b6c8057119c25284a30006031401583e68bdb317c46c45d980b243da2ebcc6d1e3916962d2831d02ee35a22e8c4df150d0a064c482811be1043632186470219078614286df0db61c3480781e081071b1c5ef401f803e020a0abc69b02ad16fe34d8bee885313fc21440d580f203522a9c4ff0f9d14fe0088f868a03140457a43e18a0e0f8206fc0d31ea5033658c8f44801b033400640d381a60032038c07100190136026800c807300e400640098012037a06ec00901b902460048090800f001c06e42d59fb2218a0f7c5bb1149033e2c685b30b76365c0708123019e222c450839503de22943418823104a1e8c3fb889b09b6135c75582978dfe2a220f7c1ef20a622820f2cf451421033e0f285590b7616cc16a829709260b4432980ce85ab02942dd85b30b1a2284452886b1082117457d429185aa327a0fbc351119d079605285bb0b66163445088a510d6215c22e8edd16b502c673a8090815b01ec24980b0814b0a4414681f70ca616fc6cb85110ba20b34496818f0aa62fc42b58559015a029405482bd052e14fc07990b903ca07ae305860903d600da2e9c5bd1141174614885bb0b66228414685bd914a402443e455f80b2124450d450d912e21ec7ef883e87d3415c7ed4317931a2fe400642918a2229cc0fbc5bd03ee24840918c3507bd07de14885bb0b661634368856b03ed0b5626c8842852316ec2d9858d0abe07de1b78d9f114207dc2f38a2083ef2cb456e899c82e3233c0fb897c824716cc09188a0828f0c5c51b41238172163400888a71c3a21f208ec35b1fe103660088654817302e408e8056817316cc05c84d50b1a036409188c50d0620744bc801113862332091c8dd01b1047605c8d9701a216fc09140d981b216ec2d980b91b2e03442df88c71196047444b81239f0212e46ce83fb0af23d142b68306823b0044467887709aa038408e865d101620544bc88f3163e17bc13e84f709ea0424747411d89aa004446780e10cba205c378880b11e625e4406875f06a209f457b85ef1c8617b41bd8ded028e04d466440b99b2e034405c82a3020212d205ccd9701a2265c7a285bf0b7614b405c800d190203fc79240d99b2e03442df811d0af212ec6cb80d10b7a398c14682830e8a036401b411d8a22048c82140d98a22004470485bd205a371205cc52d07f212ec07a80d900520fa4006407781fe2e4425f8077043e1432033c2f31046019c02f87a30e223aac2848170816b01ec260848a812b01f41678493003202e458280b5023a0b5404a880705220edc6c98a2905710b5605a82cf09262c1408e82d50129172e65e88191c62160a2d7c7570471166e01882788b2f129425180e5070e23ea29ac52b0662243463d452b8d2e13245eb44f18926020425f805b00f63442277c27d02ea1ff472444e5892619ea211c32104fa2c22179c9f905350a5605c849300fa36a20ebc2cd0132124c03e8e730c9a41245d182b8838700440408d7482bf0d4440840cf8da219fa040c05700f2004425f8081019e34a46e38493228e0f6c0af86990b1a070c4d985d100fe25ec26a88a71d12467c41788350fb62c7c79c852a838701e40678d290926005c0408b6f0cde12fc0af86991b8e451c20a85d7045a19cc11481db0b1a0f6c008836f1cf22a4438382f3113d057e0678d290926005c25f80811b8e451c5b786650ce619bc03c80110d1e05742a1829516c2383c15483ef0ca200340af81d703862a4214ac4bf228e349429a8b8f1b3a3a720aec0fd04560acc19c40cf81022dbc25f8079002238bc803805b0176124c33786730cca005c14a83b7019e363c079886b067208ac11381db0845033e00884bf200e0ed400b80bb1c5e1a6473b89b30a72194406782bd001a21ac0ae81d708472a4443e8e8907710a560408b6f1c5e016c33284bf200e01e465e8c970efa12ca040c89f0102056603c88a08103108c0ac84bf00f2004427784930cca13946e38c6b1a4a2ffc6ce84f11e760a540408e410a6a008c1818b5d03fd0a5625f8007052914d60408e4112c11396277849309d212fc03c839d200e03442728cbd0966135469c86a489df))))) (q (q (q (ReplayFast.packedGroup 6 0x18d4094853321ce0ed405c8f45033643da153c0d7025a12d431a848704e70074138c0331bae08c42898074847f17ac6f1423788ea398c0f991190a91088e2cf859d0df904d609c81351a2e1bf20c9c653006a30d44538a17106a2c7c1b48193114a194c01a8c35114e285c41789a9143221ac3268097044633c46ca807d080e2f1a111c193114a194c01a8c35114e285c41789a9143221ac16788310d0e0c2448b8059092108063c489a9163a1a0c34384a5094616a42d380e7071a10bc680419380f2194c01a818d986a0a9a0c3cb291081060e48c86d682f30c7c18c416598ea156403040b3816622820a3c95b11e6134a059c5e7016504fe42d8d2b10dd04764528113809e21aa059c1a50d3e20c43b68ad90a9a2ed42a88645108205e46e482c706c20224164403580ae193432580b30226020401a813f0b1a17241178223045a229408e82b5057619ac6eb83b50e89047632b8653114e1934435811d060a051c43e411d8ca621ac45380bb02ca047443e41658ca621ac453864d05fe0d0c861881d11c904fe01a81130166015c32988a70c9a192c1ba81670322087c115813f0a7619a4831886b091a0bfc13e80590686430c3ae829e827f00d4059864b06ea0634115821f0322194c453864d027e0c14859887c827f015c05983b5006a192c1ba818d030e0644329911920c100d608980b300ae194c453864b1f02064c01a8375027e14cc80383b7076a00a4468917301a2122c0c1887d1e36199411b9182806b02cc089819300ae3e04040858d047e401c1db83b50a7200a48b980d1006a2dac34540358ca6229c43e835b1e3602ec326864b006a08040b288a5033a3fc47918178847f163405981130326015c7c080810ca6229c326848f091201642498c6b1a4a13545ff84b91b3a00dc20a83ff025a002c73f887d114a376463e88371bba1bc4552419380ae3e040c9823f0972401c20a8ed0847f015c7c0864b0a5219a43368987047e26b42478909009a1a2c60d84b2847f19341db85391cbd064e02b864b06ea062409f8533200e0ed48b98458827f192c759853a822702cc02b864d0c96048c36181131f021bac705868b07e600a409f807f03121c8c8b982710c6904fe02b80b30246192c0898f811c161a2c1f986eb0d8612c401486530326418476c80d10ada0cf2089c0b302461b0c329864d031a064410f8187045623fc88d90608167015c329864d0c961b5411f80b30c020f2c08980270b72118409f868b2266162489c887d20d2056c110821d04e600645e888070576338c3e08f8a84e7156c320866703a504fe36a823f01663e242ef853f0ca6229c326857f027e035c183830506860c24112ccb9114904fe11f80b30afe32f41fd86d50c02044c01384610b72180c2ef853f00ae194c453887d11d220bc4d4813f091a349c02b864d0c963e2c0c281650dc606ba09fc6530c9a1994334866d0c8209cc1128227056a2f42089c6d5047e02cc7c485df0a7e015c32988a70c9a3e0464b83f3197a15fc5648029135a405c09f886a816708fc36a80570c9602cc31d8f810c6e1a2c259858302261aac60f46378c9608fc36a863b2026015c7c08653114e02cc43e835b0a7e3cb465e8ac9105a26b403d86650cd225ec31b84d50b1a22941888bb88c77193432585b90f661614796821d0c7a206c31d40b380ae193432580b31e5e202480980d1097218cc07e8ac8847f14fc32988a7113e22744528c63047d1b5629f86531ae914fe02b864b00f2020425f86d50cca34a465e853f0972170c29446ab801638c2258c64d0d5606340c18271096200a48a490f68e9b15542ea84588e8b3e2c71786530c9a192c13c90851751080e43588570406229239fc94304eb18f466e82748e7b2f7c1838127089108361428884808b1dd414288e9180a0d6c6328bcf06c610dc622802f008a010c3a78799173a0ba41068ce88e770b8417480e71a051c9e34186870946129410c840501ce391a143c2871e7d1c8e8b990f68e270d9c18082ff0e1e2eb40698517019223bc2c186950d522fe2387c1fb03e6034c06483f1005104fe43e88e9027e20ba385cbbb1de21612384c4f1091d1c1e00680288dff136434f41cf95ca073c2dd853b20d2104485c8b911c1d1bd63438683064a16ac38246ef8f8a2074291868502ce0c2481c41d785a201f46c98e7303ae101e24681b5080d1b8e16681f48dab14d45b746cd87f63d120f6c1ed006d1b0e28883748d73224c2d0888e8717144488b438987120e2a0fac55b03ae005c0fa46b597f23e2a359cf4506091ac68648cab0971115622a84d709e91aae28886ab06e91a2e64b825d0965179626d8dc0886311542f2868a8777122c2468431077510ee2dd89671a3a1a4c21d8a2e8d5f193c13d89288887370c34940cb820203f406583fb21ed0fe6038848c87cb002c28c8442821714441ba9069021621f41f9801107ca1aac453802d10d606440c483f88d57060c0c683f9805245cc31a43e58a220dd483483f900222ffc7148e9a879b446425c8d190c650e161c286ab079a0f92355c4d9115906f60de8ecc8d4f3d1432841bd837a208a352c3b503c919fe245848900f623bc515462d80fa18b2033c04f14320c8413e80668ceb01c42454007824a001a221c5850b12110c1fe467185161fea331cf8b056d195e7d188a0852b) (ReplayFast.packedGroup 6 0x59c091889f0b2202e461a80e9113a15640b38123113e001436588a122121a0a091c511019e14f2074c0b91136001461a86cb09fe03a4450886b0b42239c1908823104a103c3e487f7139210ac0b784db0e1a326c52240e9853202e444d84d709b6001461a86cb1142168428e8681082a20943fb823f0e1a1ce441486f110462b643b687c9037a13fc0d9819309aa03a42ef86c50686048c191820f0c4613cc1be41238f3a3a5416140e98a9a3aa474a40cd80be23f205cc0050d02004436880cd0ab602e443e805707fe03a443586e90efe3342074c0cd000a1a0400886d10ab6015c1ff80b910fa064c26a82cd03ea005c7c0892d01d22ff4750863521d2454c16b40e98022229c44f91a72051033605c887d1f9e215a05cc011114e0d440c980050d021b4402b80b9113e002c64e882f1d9222742aa8b5d019a09cc1468a350126144c278860c819b064c43581231bc2016c16888568173002c26a8ed91f122b9c01385b91eb2033411b911910d635e450c834310461db4532804f010e1762002c19309aa02e4074889f143a30d4002887d08ea015a002c0e9113e02e426a8a1d114e0b6c00285df1a264332002c0b909aa03a444f8a1d114e0d2c0c98285000a215c5c0886b0dd21dac3bf882f18ca2e141b1898103521c34027871f1d960542002c0b9062200143d68a9304be1dac31c89a9133503a605c84d501d2068461a823105e621f414283111136215c2838a930ed61dd4171849f189d0bce0c9837484630d0c62541a181d2215c00888a706a241e2074c0e90022229c05c81931702015c3eb8351193a048e1a8886b15be2102074c0b90326135461a8399032600141a2867905a23f7c42040b981d2159c32b80b9034103a644f82310d0203a461a8d750216015a074c8a1046221f418880b9000a064c34084d500221b0444d83430b7a08cc6df8ab7104620a443587610eda1bc476d8ff105e637b401e849f030603a2085c123021508c605c800503261354243801100ae229c450867708b6227c76c8ae70a5a1204118903488b7121c00888a700ae22840c9867719e2178c22d448789aa30d425b81a183b2228205cc58d000a064c26a88a10b22168444f889d0172144429e853b034230d435e90690c1233320d0c10b00ad02e60c984d5113e22740d08c350d821af41b38609017106860c98532800b064c26a8487186a12c445081a10b1a16442d0889f113a0014299c0cd1421068645088a7186a1a0402b8d750bce22842ac8a8b03421fec435828b04e62102258c487114e30d40c984d50ab615540028057113a11d45c4448789aa121c43e84b10ab6155450e88571f5e360a258c48710fa1354450845d096e14a42d0889d0ab212c2294cd351b7d12de0c98ab889631a042e944878326135436086bd06ce177c05c86050c12228444f859103b111d60058ed915ce3e242dc81f31eb203342c3911b1e5a417a230c4bf1a2203446c286cd0c65117e2638b91097e3e9c773833a83e3131c5c884bf03e20f9222cc7050eb510564528f9d1139101e3b48eca8027004c37c870c87ff064c168805a87eb0c9436e43ef9eb61a821f5c7b11dfd0e6643e837594d6153c35e416598ee059219ec26d1e890c6626a84b718690b2622383ca858f1b2c4a083f5087a3f9a153c28d1292398c70f427389260b3c316427199e219c4545419b83260354363807901723be42cc415d898e2e443488e60823b01f45c8869101b1046e01383ea81b30b2c7fa40cb9566210205ec3b51e8902e60c9825d006e441c625401d876e0072053ceb115ba36da051c15d0a8101d603d8102806b144c28a8f02803b171c2a1400b8062035c05c801d0016029c01a828d1cfe04b425a84bb097e0e6432881931b4900d6053801d0016035c01a8681097e020464b84b50d620fbc05e82731f4e173434c4035814e02e401a84d50196298c417403581ae029c0518011114e00d405c801d006612d425d84c116d601d44528d83103a03642498143025e0d0c86140d981be1232065c011142e229a03ac8a70122124c03a84650405028e05180a7803a046c1fd8517192e3e040f99133045e36ca051c0b91b4901d605380a30919007600e811d01b1007606b80cb096a12fc7a2863500220474367807503e6166c1138c81097602e4328857b003a18e46ba411d81ae032c25a84bf0c6a00447a28d7900ea07cc2cd832b025200d457390f701bf016408e40cb80ea3d14096812b1a8a032c64b40759e8a035c0198075025a0c1c06f8163033600d4328419b9e8a00cc03a812d01ae0c1c06f816301b2194205cc0d7006609c40cd80b91e8a0a9c6bc83070c963e0431a8c970256032c1ff80df082a05541ba40cb81ae0c046bc83f3067a032c01440b9858e02e447f86eb03e63e02163c3b50a26002c138819b01ae00c473f828d058e09cc31a42c7803a375a139c00b00623e040ff8c97091e36cc1f78fa71df909c606b8031006a2d741388f810c6a325c0968273091e0a9c1f783fb005207fc07e8db2854f2d740f280de84e70ed40f2900684e300d406b8271076a3d140f290e71af109c601a8b5d01ae09c46bc864f051a375c2ac81970a8208bc30842718022229c01a80d700660d0c09684b504e212fc2aa85591806117c03a87352186144c40e8a351f55066e06b812d0c6a0a9c13980d7025a)) (q (ReplayFast.packedGroup 6 0x202c62888170de2202c4bc880d0ebe119c64d846d08de1d5c36d86e10e36083c444830b04720a7409d813900d5083e26c820f0d3d0dde64c85b102f204e43f3835506a633cc017431f863e0a72179cc2f051a27fc2d982f30b060b5c4e642e58b6614442c285831e5a0922096c5191da900fe01f812c808b0d2c72583770e561b7410482e4800326041428045000231121cfc4f10a62411a1ccc235076e1c2209ac285068a203440588170eea23cc3788e9705c20b8c1bd83790412010c09a428b8cba0a2c40a438980fa41221c0c699061235421bec5130c3d0dae29a868d06d50dd634c836b941207cc5c843658d7e24f4489423f8bfe1b242da8aa7047e1afc7d383330c9624f461043638b3a28f2024c08b00910d36264845e8677114c2f4861c865704cc045809c86430d14185827d101a202c3af877511e6330c53e8b85053a37f4171805f021e031c3cc872d08d21b7a179ce63076e1504159848e85af07e40f9870f006e0fb46858706857316ac36e411189fe0eb42eb403d861609fc3c0877f0ec21dd414e82e115a60904088803d01ca272a153c75504d509d640e89790d46229a134c00b0dd63d1488c83071b3a07e401b425f8a6a12fc12f8f45079902f605e86ae84bf12fc230868f0dd509664bc884a84af156c1ff424f980e2faa11fc36706ca00dc30285b5049e24d4220823f0b0d093e2da864b0b0a08fe1768694846f1cac10242318d061a1c75682190816391a10ec8170de2202c479834f02120dea10dc1a516a100d601a8ff681d7115c27980eb06f5084622e8c46840309f4406875f053a205c378880b11e637b45328aa30e0200ec54241e3902a2c7c40589790ba106be4c48643174a11dc23c83890752142c06641ad9d2637ac3e3416382722bfa0a6c6310916123420e84d101ea24920a2c8d503c904b601d82c481cf1c2c2c184af03b501ce435889d1d9e215a037c1ad035e095c12c8c2e800f001c450847301ce02e4008889b08ce05340f14015802a39545ed40678d96064c037843f0b29001e07386cb00ce11cc0c9800707821554774400781ce004444d8073025a001c43e412da34e119c1d0400780e6039c365806703260a341798b79000e1cf435f8449024e2b0c73f400781ce1b2c1798067051a3dcc0088073234e317c23980b91136119c0c986810d760f8c21e812d028a19440b182010e7e176c6c88401000e0c141848689104620743e487a309221c443bc8477113a215c1448d0d0b2d0806011832b000e0cea096c0e70d960bcc0c986bb07c610f4033828d00e63dcc008812d004e080402c90dd2036107c31e420188e612444118d82825b039c36582f303261aec1f1843d025a019c1468073234e3dcc00884730d0209d46c8820100b2124432888230a361a2406e8309099d08060ca8067051a469c05c8e1f05720c241678689104e2c7c5638a4680e7039c03386cb002211cc0c98a1d0bfe1afc0968595088208042c685b917b216dc0398bfd183e157c15340738a32145c03982a720ad080650e843d0882064c36585ff0d7e3dcc2c38c07043a09d2033c06701ce004444d846710d630f453840678402039c008889b08ce064c435821111421b2c4f1806710ad084643580b90642078a100c86b1082039c00884631135078e57e8ae2829b2b8c3dd87b915b212444d48683040208640a681e2841f17e40d540e788e6083c4538211105e26a426c84670f1220d458f883115b2039c28e821b15c62df454a87268437084441887a314a9081601e80e50189039e239820f0422081444d88a7105e26a46c185670d0e1a0c10c8835163e1e2423384d90946129420280e7194a2b8c723420f80ae226a0f1c467131226a43c48eab08ee1a1c58e839f01da1c0437e86df077e000a02ec6170cae0d142338b2916421eec3dc87bd0f6e0c24186830f0f461f6c3fb897908ee11e46518eb1073e0ea402e885d114e1c0436386df0d2a078c287856882b3083c1a28fdf02b22292107c345050a119c5948b210f762c7c186830f0f4611dc23c839f0752017438086df0a161cc20fac21b06d506e641f8845037210ca0a1c0f7028506f6417878910621e8c23c80e5094906ae2718a0d11bd05f61fe8586822b33645b640b9822a208c3fa878101d2215c00280b9186a1b2c45082691136136c26b86830d0e16a42d383250dfa1b745b684ed0356336208ac0e910ae001405c8c350d96228413481bd0bbe045443583211432209441487f70de218842798380822b07d400280b9186a1b2c45080e9037a177c44d84d709b6045428e8ad90e82215c1348299041e0c8c0d28bb5069a06dc0be873711bd083e6518b9f0d0d07d60de80e90bbe2b643b684d310ad06f605c8c3515b21db4074885703261354362834303ea06f426941f5800a02e461a86cb114203a442b84d503261b141a182691be60de20dec005017230d436588a101d2215c26a81930d8a0d0c3d5886b022a1e8c1348309062221f414681bd027621041678273056e222c02c824e837b0dfc3bf878513522c7c34181a18c3213ea08ac0b9186a03a442b80050d962284134819309aa22742d08683104a20a43fb86f115822d6c2ef86c5068613cc1bf40e981d222742ac81a1037a14440678d6f022a21aa0dec0b9000a30d436590ec8343001405c8c350d962284074889d0ab2) (q (ReplayFast.packedGroup 6 0x5c07d8253010a17fc30488a5079631841368bbb0902040c09080830d8103ee0c9811300ea039c28b8033092602c4573858902822fe417891690bbe229c2758c3501f6040c09889ec81f7120407d833d025e111c01b403383262b9c089807501ce145c2c4814100462fe4146882d091605141ce8b9101f600cc048c09109d604bc7c48d7481230494452403383262fe414688a50a2e01d412680910066045c092c5ff114204ac092882282573c1c34141258f922c5c44e41178326045c33d867d0c56462208bc8a705a2080a073cf450fa61a9a056c64f1e8a0e4c89940938b06235c1f8882d005101d6092809305fa0bc47a2828d0c9e064c0898c2f028207e40f980750b06235c48883f107ee1c2c0148037105a124c0588375015a13ac09780fb01ee123a056c8a5002e245436580838ce619bc13b80739142076c039407580ea056c1e54075824a07e40ad80370af2163404982fd05e23d14146864f0326044c617814103e6318413683b10052020c45285cb00ea120407d80b9015a02c408b812f0d9613aa056c19304ae0064056812b0d8a3ca4453407581ce04f403a40e7832602c4073811709161b2c07b84eb025d039e24280b9020604c467b86828107024c7a281250af231840f9826d076200a41ce81f902b600dc2c682fd05e20a343278193022630bc0a08079010614d41b58319114e13ac0be80b1002e04bc07b848b0ce619bc07388a1027e16fc16f883082fb124c33f415b82b616340498f45024a07cc089819302fa0e44222848f0d8a2e4445388a503a302e4794417d824a15e404982fd05e23d143278193022630bc0a08c6104da0ec40be86810b960744365891483a3229c44d858d09d6112c341844d104e2c7c775417d914a01e404184eb2175056e092857901260bc47a2828d0c9e064c0898c2f028207e40f9805903ba01e4041853506d616ec47785c104ee13ac385807b21760f0c1c880170912056c33981d102f9077604980df851a037a0bec86b113a215c61e895c819712244fa84210826160a049c113185e064c5fc81dd07c605f409286510b02024c03c8083114e0c642df88a1106a2c7c06540938326044c6178bf902fa024c11290f68127229405c8193022630bc5fc81dd07c6024c09586c507bd0776089817d06020c240c98c2f17f204940fc81f3172222940ee8037045a43dc79580b907521a1a116c1250326044c0f98b9102fa2fe411241dd8326044c617812503e62e440be8301020200a45fc803303ba08962f8835683bb0b0487b417d824a064c0898c2f0ca2056c2c08a1117f205040fc81f3001a013417a80d30052387c01b8bbb03ba2e4420e8419114a1234249817c83bb064c0898c2f0ca22fe4026812503e600340148a1105ea387c5dd81f901a600dc0ad85810aee05041f1848b0d32123c452841702fb005c1e4844b09d62f7c365867304ee22840e88072828307e40f9800b1db23e0401b84411b3a466417e8bf8824b044c6178193024a05043278c011e8905065fc9119060d04960898c2f032604940a08bf9009a0c1a0a0c141024a044c327828d1e8a162c1c9848909263aec692861a828304940898e3502be050447784d0828330bc50485851cc63e9c3278517009a0d5a092c141024a057e21084130b0d049608981411c6a04920a0c193091e1a9435b4125832600a409286a71ebe3cbc40c84d1091d049608980290c9e14445ea84d102bd044e0c9811305f20bec0928bf9023e4464026800d14220ffc0af814104a623bc263902d02f9050608982fb023e064c17c8bf9009a284409283ff02be003488c814109a20fb47b6858682bf1adc247414182260bec0c982f917f2047c88c804d001a04941ff8141114a28441779081114e05842c3858d1eda00a411682bb1a820e140af414197b2161c0a0816187fa3334209848e828340b42208940823f064c573411383262b9c0c9811317f20bdc175851702c20d0c0ee80790a6a094c61a902d023e05043468f008283094c45386a3106a2c7c688807506d1047e08f8255092605020eec19302262fe417b851702c2226c45281dd0b1616242ef83ff0b1a0d9c29788a683bb044c0b0834307e20e4c1fb908113ea229c452849301720772089c25f02c20d0c0c98f4503ca1a9c1128581060a0bb413a8be906ce0ff42208a1d02250bb618480790a6a094c7d38691114e1044839848f1062016443587611589044e4528113114a13f487b80871142024c24983f9073a0bb2112c22504a60d9c0c986a703ca3d1412f80df21ee0b0404984931cf60fe2176ca43169e21ba089c0590225094e3638534844b08940c986a71e8a40b413a8d151722094c01b81291eca45244778d1105da161a129c253050624342c3427584be0d0c45280b904ea3eaa112c1930d4e3d141a185df0afa0ffc182836718060c24453807904490b06049849305820f8a12fc193051a2fe45738a35167a17c487b812904be0ffc20281f305da387a202c5490b0e3db473143ff810a379212fc5810a92398c2098411091d05860058011068640b41b88de502c212d4005825c82c30044453819315ce097c4528f811eb205841848687103a25e405c86a287c7124c33a43cd90ae328c45043bf882627d21d4c827163e0da21d0c5170aee0034182420f891217bc247406b8cba185c0bb816f02ea) (ReplayFast.packedGroup 6 0x15645380950a8e226c26c8a17106a2c7c067807900a903560c987d7023a2f1a067c193059e229423280070926222a04ac00510fa229c04a88a5017234ca04ac00506de229c03c8095114241cc02b8835186a39f2062c89b09b2001443e869f106a2c7c46d829081672294003800510fa0d14286409199f63012041c6c702c901d6002824280e7001c002887d1f9e2152033c00522dd018e420800510fa0c4405c8c6e802b019c031801500ce215c0088005032601cc28880cf0ab2048c29d9069199a11041f4407380ce228400a8857000a21f4008889b032630f444e80730fae1b1c45284150b42290c412881f01e20eac3fb80c1017e17a414b4073913a2284002887d068a210403988a50d8e14ac1848b2080e702e42d0809080cf0054002887d10ae019c03c8257114a31544204067913e001443e86571142117401288a50b2214a2012c0050326009200ac1b3000a21f400a80631142314c2de83090d8e14aa031c005143a17fc0334015800a064c00a88a5004b035482b819a802b06cc002887d002a21ac04a8407108100560d2800510fa33e43b58b848017055406d4005800a015c0398075000e229403c806300161634041869280170054005889e802b01d400388a5000a015c012889b002a013c5f94075800a222a039c015000a147402b83950016222c00380c500e5001600a851d001602cc03c88a5234e02e400288571aee21ac58780950f720da2002c0b304ae156c03c88a50172002c00a851d234e13fc00288a706a201d4861828d0ddd02ce07380150a3a002c0e1889b0cae13fc450889f01ee0094435827d15161fd43f987f10e221f6c059849d19dd02ce07b802510d609f400a851d0016227c05981c31142039c44d865709fe064c4bc895b0fb223cc3fe8a271c220f84677846d08de1284453827111c61b1c6d78109069e0464045884081ef002c45080e70cae03c60ec88a481cf228400a800b0b1e227a059c00b0cae005428e80b320fa009479e40b38016195c45080150aa6215a00ac89d01ce005445380b30aaa0f04249800580f22294365800514d6002c44f83690a0e1eec3dc8ad9135228644358f73058e2d9442b40e781660054453800b21e61b1c256889c8167005445380df1116227400388a5004a002c45086c70cae0f74059885681bf01e4069c0c911490056005869b002a229403c808103190056069882f13523eac069883103a2032400591a704e62b6400b892d002a195c1de401581a620c40e880c90016469c56c800b0d36318c00a40c9800e222a00ac00b051a09cc0648015125a0ef2069c0b9142d032603f84f10e99031601288a48167328c3fa87f30ec22b6454b904f0c8a21c463f81ae815b09f430a4091961e04da03ac86b1dca2102039c86b113a215c62f87ca801b0e9446f400b801a2294003800b11150036039800b00f2003403184430d8e229c12d85be806709f450b834108062b84418882f029e1d843c484a50946010c087838f0dbe1cb4102831f018900360058057001a00944358079031a1b1c34a8309006501ce00580570326135461a8b570d8e184c360403380f20634363839502ca227442b84ff09dd003608f890d11de01cc03a800b012223bc019844301ea24342ba83030c260032048c8ef0066110c07a800b023e2434039807900ae063448a8b5705ee192484040838d8e063203ac1930ca101ce32783a0809f09f4435403380161b1c006c07900ae0632005c0750bbe044c0c98ae70066002c7a286a7001a4464069857d010a0bfc0278309114e30d403984c716062292039cfa709a1013e03a819315ce00cc00580d3010a3e240f2804f004a35d2027c19315ce002c1f18033009a1a9c2458017223201d40698085186a229c0898f450afa0bfc7c481e51eee35d429a86730cde092c0598856801700cc089819317f2145c17e800b0b120e4c0278e351a45013e019819317f20bf428b800b0b120e4c1f883db15ce03dc14680bb041e226c03a85df09a2094c4538c35094e1ccc34f400b8066064c5fc82fd00ea177c089858d001638d421088ef114a02e42688b0109d1002e0c98bf9051a00cc005848f091203c42f7400b8b1a064c5fc828d15ce0ec41da8ef1009e23bc5ec80290452002c06f848a8017064c5fc828d114a00cc57380750bbe044c24980b900e6020c00584490a59020e452819301ba049c34186c1103a26c44534073802e2294339866f00e5013e03a85730b1a00cc2ef8d85019202147c488a7186a1a7c41987f715162282019c19315ce01d408980e717f20a340198575060608bc640890d009e0ec41da80290bba066407e86030c4e18a4312848b036219e40ea86f2809f123c24480fd0bdd00ce0c9811300ea039c5fc8ae70066013c056848d091e020c0488534815b0ec405680288107064c07b8bf900ea120426883f1010503ee245848d07621342027c193022601d4073803317f20a3402c804f1d7503de0a088fe809f064c5fc828d10d6044c24980f7009e229207bc5350cfe02463488baf172100ce0c9811300ea039c5fc828d0a2e2b9c01980fd01fe01ec07b830304d21a64058857f01f60e741da809081f7064c089807501ce2fe4041c2c9067900ce0c9811300ea039c01983930afe38d424740338046064c089807501ce2fe414685170b1245a417880330926)))) (q (q (ReplayFast.packedGroup 6 0x229444e801111361a6c2b384ff0cb226bc4068325064626a434186f50b561fb4380828700a500660028017001a009400c911d1e3d006600281b3004a004444d800d002e185c02b88cb003222da02bc025002e4472012c00d002e00942ff8fd100ae003c030862f07110186008889b002e0034007829908e6229444e8c3d1082196409d8acb135e204c40a8d4909b6135c192832312561c9458f87010dfa13ec38c8b6d00da01761e8824480af001402b88a280b70c940b14057914a00147e88011135e0c2402b8fbb025a3e2c40240579fa201f47698b530b0a161c28c8161032a0fb408d8e3280a7196c40588f3102624ac3cc8ce71936069c5da8b8b086a17f201ec46f08ce09f4711816f19361d5c11c81390276185200cc169134e1dfc00281690d0e208c3b0887509fe09f457b871102de05dc00c8c9b027216ba012c58d002e241c0074019800a11b423784670c8e05a443a84231de618540b781770276326c2d740178b6a2a9c3648eaf002e16d411f85ff0022040419c82270442093c7af851714623e0a00bc5b50d9208fc2ff8e270d2a11446c7836508263d4200ac7470db2353c281400d802a00340fc85ff0b6614442c1801706ce00dc1fb843904921ab43534017800a005400b800d0bfe16cc09685110b060b5c01281c10a82155c00c8197139a0ab4731832d0566104c6d482f30929009600a823f001a17fc2d9812d0a22160c16b800f1a763d143178300802f005411f800f0a3a1a6c2b38617002e0e6c32e880d131226a4452888b046211da00bc005002e193400685ff0b66005409685110b060b5c11f801105ca126435680cb060205342088e62802f00142ff85b3002a144479780170932024c0f240178bfe0054006801721c21b1200bc0110d360e6c00785110bfe16cc2c183db1136135425189d10f5d00562ff85110b66160c796800f001a28b4124400f800a228a006c5b3071500262c282d70b05001e2fe86e70fdd001600788a7000a025c00488a5000e00544454005801a001443e88a1004a0c2c1a28b21108100264208009000a004444d80171e36064c36387d713c601d4445889d187a163448e400f800a21f41a2800d0ade0094002887d06160d1400784d909ba014c4208aa312a200f2029c017001e03a4452869b186a137c26e84d9000a21f41a2876d004a002478d830b0ec20a7401f8c65012e014c622815111160ee438e8cc3124d003e00688a1004a00240028f1b0eda36dc43e8c65010e015c185876116c605bc0bb8345053a00fc02c878d002e30140ab883712a20b44378840d02f229646fd8151185a04c438e80af074a003c1ec4057913a001443e8057180a017441840578d36005c0748c35114a016c02b405d804a00240028f1b0eda36dc0ce876110fa0c2c1a28017180a055c41b805d0de2385202ec559000a21f416881d302ce2d8a012c00910d5005e012801680b70034002810b010100960068005114216f4002887d001a228402d86c7004a14ac1848fbc80b7005c030805d00b5018603988a480bb00440418024807b00f4474405b802201cc45280090d8e01d42c6800510fa3c6c006826100b621447aa808f189d016e1858c5310aa216c0e684ff1a6e022c3cc8327074e1ddc3fa876b0fa210a45a6400d80f2229400688a70012001443e80b9012221aa00bc009000a4182006c01501bd00260048079114a005c0644009802e015c00688a103260024511888b000e229436388a7186a2712004c01700ae0e54450805b0012001442b860f113d016e2ac801711420024445889f0a02227200bc00d059e064c14a805b092601f404c8019039603540eb82bd1fa206d407d400d801200344528079004a0292006c00d002e24b4004800510fa001c05c91a71116005418988a680ab004444d400d801a229402a80150161015604d800d8012003400a800510fa0a1403c8657068a01540d28147125e1fc465188bc80ab020444d8079000a21f442a883900ba217a006c009010201e432b80c5114d00260068055002e002402b80b3125a01843638c3500cd003602a800900ae001443e889b050a06e4006800502b221f2045c76d0e2213fc37d400d8012015402b80b300f2001443e8285113620fc449845d068a04ec0fa88a70d8e2c84594816506120c3418787bb0f7a1edc4478bc30d2a1f243b687f70ffa163474b8c3319ce11bc19d85050a42022c00640b1800e001443e8743104e2c7c41f813b017213da004c00900aa01e405a86c7014b0014453836f20e620d4031cb1f030e2282004c0150012064c04d856b170235d2004c009114e229402a80628137229405c8067914e31e40334009800a1b2c00482cd0ba500263658009013600140c9867d014a15840c58181016212342458cbd083a03e486a40b185561ad2052c011000a0294288853720d20efc244409b8d96064c337809b014a14440c481910a760a3c18b409b914a02e400282dc801322943658005001219bc05c812305b90026365801100aa00140c9809b028601fc06782b50c9e3f44058800903d6206406540cf80fe0044002819320420aa419f8bf91cbe08841f28f8a8137109c0674055800a064c167805501360a5402d849300fa09cc27286c70032072c067c2bd20420eea04dc00500aa004406986c702ca0e54445889d187a0dca04ac1390135) (ReplayFast.packedGroup 6 0x14ac34988ef01fa03cc2478cbd0632025403c821110f9025604a88a681b300140e440c38102229c29a8f91001d028e32e880b12f221f463188e8812b196c12c880a811303f4079848f197a040a022ccbd1cf6162200ac0fd01e602842474005800a0cbc604800f000a0c241978d8f098e028c0228ff30112159c33088170de2202c479880d0eea277402a840106f20dec44e88a110fa08cc09c8c331782099c17182e10dfa030c00a40898cc220344ee808913fa02d407781af14d9022633088170de210041bc837b113e2274450843101290116002832f06de003c04480051b1e131c022800f00fa028c200832f0612123c65e80b109aa19744058979142e04d44444045800a0cbc0228ff3001e0c246c784c70146036405a828b065103662008f790cc2205c378881312560de41bd8095032e082a00ac14b002902d61a28882808b0014197836f0612003c02280b506de2f9a022c045000a363c197836f098e0c2400780db016213544e080b4808b0014197836f0612003c02289d3033501160078005065e363c20083090cba205c378880b12f220343ba836f008a02d64e9884e808b285c35084df02f60de41bd813900890126024848a81670a34389808508e102860818cab01fd01de0a389db0d31018e0be88a68093047c08e8488800b003c0ce8b9100c601f406c8661101623cc002828d22dd0016007819d1722018c330880b11e601f406c916f033a2e440318ed3043e059c0028049001e08d47f985c30cc2205458f880b11e6204c3fb880d0f1201f406c809703e2081c26480e90e262f5407180c5010a00dc1a180bb01ba11c42c38425007213f41ed889d153601dc16181a90812136c62283cc80ef191c254406380c600160ce8b91009202d426384c901d2003c040800500fa01dc1b780898cc2202c4bc80b280ef0a345ea81f3018a166c81680dd02120662002c19d009201dc26480b5010208d45c880e9001e0284002836f04f63f440c581050cba202c40a881712f223cc58f86f11342213c4448acb164e339c26b80eb11bd01de0ce80491722170c0f88f8b0706016405a8081046a03a4007807706de1974405881512f22c7c04489a11a0d062e28b8f8918423d7c1fb81ec8093067411a80491fe6062c03e8b9101b2131c0078661101a202c4ee88f322de437462f8167113e227458d88a083170124031c00f1fe619840318814830b0d9c06e4049833a2e44074800f009201f4330880b12f206141b780b2830b0abc1a180b39342229a04ecc8514ce13da024c19d01d2003c04e80a10091001615d81850009028611a84c7172202cc0c5409d801e0674074804900b2067400780e9046a02cc7c5865d0706202c4bc8089142e1bda044c65d102a1c9458f84d909b6135c45d884f02762c9c04e80a101120f444718b8a800b001415d418b851a4374002c18b000906c626c88a6833b024c0ce8cb50d3216340078661101a27741ce8df7113906be1ce8092833b1a6419b800f0cc220344ee858d113a317c75e809282b305646ec40498cba2034409880b125625e4479819d109e22244618b85050a01242fa8119034e1ffc64d870c833b0dbc4d040a39b1e0cbc2e783b70732028c24740778b6a07c405a869117220a3418d808f00ee00120cdcbe7109d06667c48f8281b30cd406c419789fe17a44b641958d36020430b8376832715040b38a9e831b10240c3c4db11bd060e40b86f102f208020c0cbb1114d05f64d080e90d36020450181778d261a5c11780b1172a03fa0b8c64f0a32145c331416981b6162207dc0d102ca308c07d416581be145c2c1416386c217ec0d483ee82c3193c28b80fb0609056e0fc860b0b09056626a80b082af160c79780db0051055606880fe829b036c058414781021a5a0a2c0fb01fd050653384fa827f0adc15d818f011504f67d0869501ce3e9a09bc51516f504c628983b50a7504ae2ab818f14260e7c2a1412586fa3e2a091c64709b215c434f400b8a920a0c005412191be238436e816f062902961ad80a5142d047e058912f020504766558b6b22ee03fa065c0cb1099007e32d880d1352007a08dc5071bf6403208cc5070be625b208bc45d166e18841328119078e045c26d870d0df213ec04a813b05423f5a08cc45d04262cdc1eb83d5054206ea08bc45d09f2321404a41139e5600da00fc00d1b05006e00d801e801304b4004402380463a12085c49b0999037624d80dc8213126c1fe4107893613aa081c4b9113503fe25a889a81f7446444d40f9897a226a07bc4c1113503c6262889a81a3034444d40d781ae226a074c4bf1135039e261889a81bf0fec44d40db87e6226a039c17100e503564ad82be81a719140c140cf88ce06f2065c2d500e5032632e8060818b009c16940b98a22073a059c293069902c6259889a815f12ec44d40919e3621f402b8c0506160d04570882f106e1dd4378809105c205e41bc80430412041a052c30b229d00160028804813700141064099800a2e62049c0051cb5024600290b6811f0014578408b800a0b62041c00510c1020600286d280f300144624075800a1b3a039c0051195019e002849880c3001444a4057800a21d2029c0050ca9009600285648033001445b4011800a158a006c00d0022003c34d839b11162ccc44e401785022642008c017001a185c00c8383001e)) (q (ReplayFast.packedGroup 6 0x39c0a6407189fe0d2c474827f061620c441788330e221f243b08ad90eea1fdc234846b1f2627bc1708cb7047a0482033c03d00f2179c453403d8102009401e80670bbe00140ef85bb0d26259c08088a70faa008c035c339045610ea033c5bb0d26259c08085110b0a160c110836c8093399c7df403d914e203c45385e7007a229c66d8005178a009432d880d102e1bc44058979010222d47a08049180a220c031c44301e2039c7d38bd6809317ec2fc84df0d3a04340bc81ad199100f60128081114e001401d803d178a1f5201ec659101620544bc8b1f13aa00f2022c5bb0b0a160c3d890b91a3900f632c880d0f1200ec5e68aa909b226546aa8237035500ee22880f101ce3d2a012c00f1f22229a011cfa1027a03c44d9401589c210bc251401386fe3adc1bd4005801e008c002801510d600f401d80490cb620343af88170de21dd4006805510fa0c2c52b8071008a059c5728d1d004a0e740d9865b102a2c7c409878f08ba0f641ea83c71652004a024c03b002a0034011800510d60154239888304fe0c2c32e880d1016205c3af88f30de20a7414d80b500ed00ee0118005002a21ac02a84730076196c40988150fee1e3c58f8049061609fc67f865b101a1dd40388815163e204c3c787f7022e17842768b2918561c5c6a140499102178408b403b800a005443580230cba202c4798055007a11cc78d803b09062cac2e2815d0aae45ba01dc883117a02d4185803b0cba203440a81830eea2c7c0358c8480833e5c1de4023807a001400a8023007a001400a886b009219740448b91040e3e7c40987f7102a2c7c3c780550082228444f859308fe045a024c58d1f3e01064508ab5113d008e28884ad1f3e21ac0208b91004611c401286a9013d010628885bb0d320c247d383b7091e01640c940238a2216ec02a8b91098e07cc0118c1109960ed40844015809201ec01e80630b8a185c0028473002a2ce444490a90aba0c2c0d98557026e196467f81310072203440988170ebe1dd423d892b0de2295c038816715ca230c3ff811b02321c3401787190dbe1d6c020816d1afd0056024807b007a018c2e280050a3a03a434c8309171e196c4068813102e019c3af877512561bc444490a90aba295c20681b30aae0e040b38ae5002a028446180290176046c08c820705ce1c340a48de880cf001402480e90cba2034405877512f2019c602887c8093025403d8063000a00f40d8865d101a202c3af8979013a229c28885c50d461bfc0248b130686177c18483311f4e0ccc05e8c2717ba155c1f5409d8cba202c4bc8181113d025603d803d00c6171407480898d323e9c1db827d070101ee002886a80c700f4453808118ee12b403d834b131e018a03dc8811106178c3ea89df01d213540bb407181820d2201ec03d001d01161a38d3e807b01c4002804510d60154239803d10fe09fc185865b19fe2034405881711e61bc443f875f14ae09fc4fe807780ee37b401f80d280ef0c2c13f875f0eea11ec3cc8a57053a2b4c170846f093e02fc0a48acb0dc21c6c3cd403d80e2001478d804510d60154239803d001a196c4068813101620544ee875f125623cc58f8dbb09fe1e64237846d00f6339c22e8077032e050201ec071000a3c6c022886b0bda196c406875f00aa11b42378473102e1bc401e830b14ae0a740b786e10e362964020c139008100f640b86f10ebe36ec440803d0b1e2ad201ec05508da220c3648a390612388c0ba803c80770c2c32e880d1016205410e81830ebe1dd41528c8d11e62c7c227829d14ca00ec0f0407b901a1d7c40b86f1110602d472e8179154602b2038c071001d01de2d18a8280e3227400280451f3e01c4435865b102a2c7c40588f3102624ac406875f13ba22846428a0b0b4a09f40cb8ce714cd01c600280451f3e196c40a8b1f10261e3c3fb880d0ebe277440b82db10d6015445084db09ae22742d28c3d022e13b47cb85eb0e921c340f4827d08f61e642378c9b11c605bc0a9406b893e2b4a033c4d510d621f407f834b19ad0126351869f0686177c1ba4045914e003c04a80490b6a011403b800510d61974406880b102a1d7c4bc8b1f0dfe268487582470d3a321478d806b05360a7c18480ed0d322e444ea81e3040e2412024c0770146003a022c0450092229a022c0e900ee02540028eaf0b6a1a645c780890672254c110822b008a123c244811f00ce037c05480ab00e21464485862b03b64182024c00f00ee03a40248067012a1974405897900f6123c65e815880f700140748049090a01ec4ed80e910d621f413f838080ef229c007807701d2263c4d086ff0d3a091c32e8815163e2e441038ec1013901de04a800500ee16d434c8fa70666003c06c8107114e1974405897901b2268437f83430bbe30bc0758f4501c6122c2478067197a105c35b81f905ea0f2487b844b0225038e617807101c503ae28b83f10b05038e03381431a4a3aec6a98489025e32f420b86b703f2287a06cc0db0206035e07d80d71f1101de00788a7167201da061c3c5101501de06180771f4e100418480951c9a001434080d9073a32f405884d518be197440b86f1102a2c7c4058979101a277444e852513be148410b8f23155e065206ccf0b10d5030e06880a1091e122403d8066812b229c061809501d2003c4c783e6812b030c04088a701b2) (q (ReplayFast.packedGroup 6 0x14442b3899500be205458f85e50092202c479881312561a6c4418ce702b6001c5da83a3084a113c01b80cd0e260e0c7a24007800e014427b84f5085a299a00dc65d101a26242338477132a017c40a8b1f0bca1d7c024880b11e6204c3fb801b005f115401787988037006c45e4033804a013a00dc27d0bca26246c38467191a0a9436d86df0e3a1cb40468a7d1abe00b400d40198032003a017c5090a161b6c27682a1192900b626b8186804b003c0008055002a119c00c8025005a196440588f316620e7468e818f22dd00b60008055002a119c00c80250b76144414c82db065e0a340ad80b30e2609bc04280370cba0624525858307ee0fb4406803900b20f6c0148789027e038404b80690e2a1ca46e54025804a000402a80150cb2227c406846704661ffa012c0150032000402a832f1656265432e8059102637d4376892b02ce063c02088bd1b5a217200cc89d002a00047a08054802b00144454001800200140198015114e018402b84d91d62119c13e87a10682100c41780a7029e1e242518d55071e010c08786e10e42023200ac033004a00642888001002a0014017889910f2119c32e880d13121d7c23b839d1a3a07040b3855715ee0114184802c8067009400c851100020054002829913c200ec45380610132020c26c8eb108ce20c441788350eda1e2458f84a3158e0f6c6d38f89152600ca01dc015004a00644f080010ace185c002802f11322194233865d101a204c40a89890dda24ac58f84770bca0e7468e8167034a25a40db83cf07a6098c2a8800709e900be59c800080330004002803b005e00fc4538061194e006201fcb39113222ec233804a807700ec45380610032015c26c846704a100ee59c88a6805f00040028299005e229c030809910fa13642338eb1065e0a3441788350f122c7c2528ac7017626f4141837100670414418876d0f4620bc23380cf08f2006c01f80b6805f0004017836f17ce2222017c001002a00942da8005065e3b5c146802f006622642338acb1496213c02c8df520922d4c182839701ea057c085403395aa00be0008005005e22647a088ba805f1364000402d8c56259a000c025000200540028047006600bc02b88a710fa00ec016402f800a00540128001008e00cc0178bd10077155c5e4402f9e360dbc00a8617000a222443d865d101625e44798db7058a23e46738a170cba205c37884dd09be3e1401740338a2216d40ef80b917f6036c85c8e0f02fe00ca000c0010032001403088a7004a159c04c803b00ae09f4032804710fa0c2c35180a5106220bc41b87610eea1bc427f8af7198637b45ce8df90fb9011e00a80250b6a018c01280150b6a035c7d382a3008e019c4e781f902c241c2033cfa7060607cc019869880cb000401d805704fa026400c800500c2229c01280150c2e135426e84df00ca13fc023887d038a0c2c03387770f0220c4170837911d20904104823b054d011e2da80d71f4e011c05781f301be1aca032c4d500ed00ee00088a7002a009401d887d003213fc04d8099000a01842b380650d46262c418882f106a20dc234846b0eda1dd458f86f106b231946738c87034e1b7c396874b0e76340c0df81e680cb00044538015004a00ec43e801909fe026c14c8099000a01842da856709aa137426f80771c1e03c4014820700ce1ddc3c087bb106201941ae84ff16da237c38a872b0e921bf41d78f2708d63e140638ef505d21dac6a789dd1312149c6658c691d71019e3b687111f0a0d62003c437000d018e07380d8808f01dc07f803381e200a2000c0250ace005430b80050d02000444c88bb0cba20344058817131223cc37884ff00660dbc44481ad06b22a4c0d380650642011c61f806280cb04e4187837a80c73f9464c87c6808f13fc6508db10fc21f1c74883af0b6100ce01d887904fa197440689dd0ebe262402484ff10261e3c03288d88003005430b80050002019c1b780331e36197440588f312f220345138bcd1302011c03187991f0a0b0a017c4dd09be1c0c01787210eb6004c09d81511495019e01280150cba202c4bc83510b6a1a8435185df09aa0594096814501e2039c01481571f4e07cc0b040018cb220344058979142e001400a8617004a00ec019836f008e289c2da84d5050a01dc70780f10052081c26f84dd1d462db43aa865d11f2202c40b826b11e61bc41bf813b0001018e2a2899f1709011e43f865d09fe203440581631382262447984dd09be1c3401e849711b100f632382b0806703241a8880d1016205c4bc88f30de221ec4158c0515260d741af843700022db4019403b8b6a035c1978ed70a9203c40738cb0804b0094007401b88ce262400d403382761d540094025913e2664453402388d611a440689dd02e6255a00dc78908f208146aa4015800a229c0408025007a018400a81df00ae006c16d802308ce1364019401b804a020400a85bb0d26259c08081df000a01aa00ac03d00ce00140308079004a159c453801900e200ec233869f167e20c4417883302461f243d18ad9008e1e243fb89ef13e211f42518cb700360054072838d1a0100ee038803d004a159c04088a70076018c43e834b0121018e012808100c501c601e801900ce00140308079004a020445384d509b2137426f803b00ae01c443e807700f603c40aa407b9f4e00940408bd680ef) (ReplayFast.packedGroup 6 0x78037000601940008009000e0154002807b0cbe20344098815102e26244d4892b0e4a1bc4528809300b21e2c6f8807f107e224484085f50a9600642128b6d00bd001e004800700ca00140098a5100ca001400080030116005c02a807b0126021403e8063001a002c0c2804c801b015403d82ff060207fc026803101b90026000800d000f228400080550cb2205458f80150a963a9439280070dfa205c3788005003204ec22a8114800f000c42040018022001c00180110082000401f865f102e1bc440a8725101623cc4bc8813125620344c48039000a019403d804b1d46297c50b80190d42260438688df008a177c28881ef012200240968033033e23e410d84e70c8a0a24143808701aa07f41c185d88003004401c803b002200e4002800300ca004c045801b00ca004c01981a5000607bc037808f0002059c038806c803701143a9804680230074453889f0cb6202c4bc8011101a26a475688131256141c64e83ad06aa006a00ec00500ca014c01a401b96da088c51e40198006019403d8133069e0cac1bd830900b2024a00bc02700ee0202009c05b0aae026400e85d500fa0222008c3530bed001e025804e800b00dc6cd8011000a01542b380070cb620344d4868300261ae2003c065000e196440689dd1352005c34283090032059c4aa889c803301ec0424017913a1f34008c01f000b366c00280110ace196c4068813101624ac4bc8019147a26bc10c80131132005c4474019800e000c32d880d1352004403a889910ca22ec42784ff1a923ab40118b328023001c001808b00ca01ec51e89af0b1a0c2404a8e5904f22d4c04240079b36001c02a85670022004e233806505b619644d78b31101a0c94191898913521e246f886830816008437287970e5e372c1c3802a80230044003800d11262c3444740079b36001c002c65b101a205458f880b12f2204c49589a90d0626a400180511a9616fc1a88ead09be1374350813b03420012003c567002206cc30b80070cba20344c489a90026119c343868304322954756840b1666391a009c8990032223a003c61700ca00440d9800300f6001c0398659101a202c40b89dd131226a447986f100d6226445d884f1b3213fc53a8ead135e04ec3808705061200f43ad830119ce0d0c0094011947a00442d0889c8023469c008800d11410046008865b102a2c7c3928813125611cc00180c31176213c2d685ab09fe26bc192802f0e021c6409d8acb00c213ec02e802c8023469c0d98011116a00646a5401180ca000c03d808d0036001c0418029060201f407b8f668007000c01b4005916a16b42eb40038022025c0128043000a197451e880d13521e2403386870b4e16442d4888b012e292c07680210e021e5c38c800300d1010e0088055114e197440589791c59009603c80110cba20344d486830d0e086440a8b1f10261fdc45083cd002a11fa008c03700220154032800d00f6010c012865d113e141c40a8b1f102624ac40689a90d060d8c343859f10ae0fd4024400b8016015a04cc12b00ad02560b88056812704fc02b409193c2015a036c42700ad0186030806c811f2ef402b408d8636015a044d0dd00ad021604780568107398c02b40819cca015a03fc9cd00ad01f603f805680f70a3402b406980c201a203bc19100ad018e0c4805680b7063c02b404983462a5c2f9818c808700dc00f80118022229a01acb3d00ad004602b801100ca19644058053167a4642012c0570596063c01a80628023004401b401789c6016a008c8a71672005c0088659101a27744c489a900ea22ec01288648023015c0328017051a01f432c880d1352004402b80f701f2360c01480070189004602b801100fa010c0498053197a194405881031cf63db4093825d087a12aa012c025113201246cc8ead0dfa333c28f816b19422cc202dc3250221005e00b803900ee012c5f3401780ae01dc1658617012e0194146805b135e005c1848d931131016e03b80790c2e025c00b805a80f3015c1658065051a29446c94077806e229c03acd9b00ca01ac039c057000e01ca035c0570cb2202c4bc8065000e0a345288549050627341a189cf06e21a8405781290bbe01aa02dc659101a202c4bc8813125626a44478bc31b322f2c3038bcd1d7e175c676805a80d7160406f857900d6055a039c1fb0546146473185b702d101c6092805680d718fc02b40678502224a032cfbb006d018e7fc805680c30a6402b403b809600ea015c41b005500ee4bf803a80bf088c3414057801e21ac52980368003000406540518002071a027c00100e5012e00081f6809300041d9404780024302022c0011181010e000807480830004426403f8002225a01dc001118d00e600088ce806f000445240338002218a017c5ad057100962d58a3c803703e42db80d88033196c4058979102624ac75f880d18da13fc4ee89a90032205c378801b1c0a0d5464884590025006e2a58110803316b434282150a4500562d38a3c800f03445ec80d6800b119c4454001801e001c000800d004a21ac34d80050cba20341cd827d13ed001e012800110d61974406898900aa00542338477132a017c40a8b1f0bca1d7c024803310261fdc0178001004a21ac019865d101a1d7c00c898900aa00542338477073a006c68e816705360c741848a570b76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443422 : (runProg 6 (evenMask 217) (s2443422,get4 s2443422 0) p2443422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h100 h105 h107 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u36 := (R (R (R Z4103 u43 43) u100 100) u107 107)
  have good : Claims4 f s2443422 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1054 u69 69),Z1905,Z2835⟩,⟨⟨(R Z468 u66 66),Z4085,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1225 57),Z2154,Z3158⟩,⟨(R u70 Z679 70),(R Z1477 u125 125),(R u57 Z2493 57),Z3375⟩,⟨Z873,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2745,Z3616⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3875,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1091 70),(R u70 Z1951 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R (R Z4128 u43 43) u107 107),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1294 u58 58),Z2294,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z721 71),(R u32 Z1494 32),(R (R Z2562 u52 52) u58 58),Z3427⟩,⟨(R u51 Z902 51),(R u36 Z1696 36),Z2764,Z3708⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z4022 u43 43) u107 107),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),(R u71 Z1999 71),Z2911⟩,⟨⟨Z596,Z4160,Z596,Z596⟩,(R u27 Z1339 27),Z2362,(R Z3260 u125 125)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1533 u96 96),(R Z2592 u122 122),Z3510⟩,⟨Z984,(R (R Z1745 u66 66) u100 100),Z2787,Z3763⟩⟩,⟨⟨⟨Z433,Z4045,Z433,Z433⟩,Z1164,(R (R (R Z2059 u72 72) u100 100) u112 112),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨Z633,(R Z1450 u61 61),Z2396,Z3323⟩,⟨(R u65 Z835 65),(R u27 Z1552 27),(R (R Z2696 u100 100) u115 115),Z3566⟩,⟨Z1019,Z1866,(R u51 Z2807 51),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),(R u6 Z1921 6),Z2846⟩,⟨⟨(R u27 Z477 27),Z4089,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2164 u105 105) u122 122),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨(R u7 Z691 7),Z1481,(R u57 (R u51 Z2502 51) 57),Z3382⟩,⟨Z880,(R u1 Z1649 1),(R Z2751 u125 125),Z3620⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3879,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1099 70),(R u7 Z1965 7),Z2889⟩,⟨⟨Z568,Z4133,Z568,Z568⟩,Z1301,(R (R Z2301 u46 46) u61 61),Z3242⟩,⟨(R u71 Z729 71),Z1500,Z2570,Z3441⟩,⟨(R u51 (R u27 Z916 27) 51),(R u36 Z1704 36),Z2768,Z3715⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4028,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1139 71),(R u71 Z2004 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z609,Z4164,Z609,Z609⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2374,Z3292⟩,⟨(R u1 Z798 1),(R u32 Z1537 32),(R u51 Z2613 51),Z3519⟩,⟨Z992,(R (R (R (R Z1796 u67 67) u100 100) u107 107) u115 115),Z2792,Z3778⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4052,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u32 Z1181 32),(R u57 Z2072 57),Z3086⟩,⟨(R u6 Z644 6),(R Z1454 u61 61),Z2424,Z3331⟩,⟨Z847,(R (R Z1581 u91 91) u96 96),Z2706,Z3572⟩,⟨(R Z1028 u5 5),Z1879,(R u51 Z2812 51),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3861,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u6 Z1071 6),(R u70 Z1938 70),(R Z2855 u115 115)⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z4118,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R u121 Z1252 121),(R Z2169 u122 122),Z3200⟩,⟨(R u7 Z701 7),(R u32 Z1485 32),(R u121 Z2519 121),Z3388⟩,⟨Z889,(R u65 Z1670 65),Z2755,Z3661⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3883,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R u7 Z1973 7),Z2902⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,Z1309,Z2317,Z3246⟩,⟨Z739,Z1516,Z2577,Z3460⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1724,Z2777,Z3739⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4032,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R u48 (R u36 Z2016 36) 48),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨Z616,Z1421,(R Z2379 u112 112),(R (R Z3314 u96 96) u112 112)⟩,⟨(R u1 Z811 1),(R u32 (R u27 Z1541 27) 32),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3525⟩,⟨Z998,(R u36 Z1806 36),Z2797,Z3786⟩⟩,⟨⟨⟨Z451,Z4058,Z451,Z451⟩,Z1196,(R Z2086 u43 43),Z3096⟩,⟨(R u70 Z664 70),Z1459,(R (R Z2433 u107 107) u112 112),Z3339⟩,⟨Z856,(R (R Z1585 u91 91) u96 96),(R Z2726 u61 61),Z3579⟩,⟨Z1037,Z1884,(R u51 Z2817 51),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3866,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1077 6),(R u70 Z1946 70),Z2862⟩,⟨⟨Z528,Z4122,Z528,Z528⟩,Z1269,(R (R (R Z2274 u100 100) u107 107) u112 112),(R (R Z3209 u122 122) u125 125)⟩,⟨Z709,Z1490,(R u121 Z2532 121),Z3415⟩,⟨(R Z896 u66 66),(R u65 Z1685 65),Z2759,Z3672⟩⟩,⟨⟨⟨Z368,Z4015,Z368,Z368⟩,(R u7 Z1118 7),(R u71 Z1988 71),Z2907⟩,⟨⟨Z579,Z4151,Z579,Z579⟩,(R Z1319 u122 122),(R (R Z2327 u105 105) u125 125),Z3256⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1528 u96 96),Z2586,Z3491⟩,⟨(R (R Z975 u28 28) u52 52),(R (R Z1741 u66 66) u100 100),Z2783,Z3759⟩⟩,⟨⟨⟨Z421,Z4039,Z421,Z421⟩,(R u71 Z1155 71),(R u36 Z2023 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z625,(R (R Z1426 u91 91) u96 96),(R u48 Z2385 48),Z3318⟩,⟨(R u65 Z828 65),(R u27 Z1546 27),Z2688,Z3548⟩,⟨Z1002,(R (R (R u36 Z1825 36) u44 44) u52 52),Z2803,Z3801⟩⟩,⟨⟨⟨Z459,Z4062,Z459,Z459⟩,(R (R Z1214 u72 72) u96 96),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z3100 u122 122)⟩,⟨(R u70 Z673 70),Z1466,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3353⟩,⟨(R Z866 u2 2),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2736,Z3596⟩,⟨Z1045,Z1892,(R u51 Z2823 51),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1055 u69 69),(R u6 Z1909 6),Z2836⟩,⟨⟨(R Z469 u66 66),Z4086,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1226 57),Z2156,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z682,(R Z1478 u125 125),(R u57 Z2496 57),Z3376⟩,⟨Z875,Z1640,(R Z2747 u125 125),Z3617⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3876,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),Z1952,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z556,(R (R Z4129 u43 43) u107 107),Z556,Z556⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2297 u46 46) u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z723 71),(R u32 Z1496 32),(R (R Z2563 u52 52) u58 58),Z3434⟩,⟨(R u51 Z905 51),Z1698,Z2765,Z3710⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4023,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),(R u71 Z2000 71),(R u57 Z2926 57)⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2363,(R Z3261 u125 125)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1534,(R Z2593 u122 122),Z3512⟩,⟨Z986,Z1746,Z2788,Z3764⟩⟩,⟨⟨⟨Z434,Z4046,Z434,Z434⟩,(R u32 Z1168 32),(R (R (R Z2062 u72 72) u100 100) u112 112),Z3083⟩,⟨(R u6 Z635 6),(R Z1451 u61 61),Z2398,Z3325⟩,⟨(R u65 Z837 65),(R u27 Z1553 27),(R (R Z2697 u100 100) u115 115),Z3568⟩,⟨Z1022,Z1869,Z2808,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),(R u6 Z1924 6),Z2847⟩,⟨⟨(R u27 Z480 27),(R (R Z4113 u43 43) u107 107),(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1235 57),(R (R Z2166 u105 105) u122 122),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R u7 Z694 7),(R u32 Z1482 32),(R u57 (R u51 Z2503 51) 57),Z3384⟩,⟨Z882,(R u1 Z1650 1),(R Z2752 u125 125),Z3653⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3880,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1100 70),(R u7 Z1967 7),Z2890⟩,⟨⟨Z569,Z4135,Z569,Z569⟩,Z1303,Z2304,Z3243⟩,⟨(R u71 Z730 71),Z1512,Z2571,Z3443⟩,⟨Z925,(R u36 Z1705 36),Z2770,Z3733⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4029,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),Z2005,(R u121 Z2936 121)⟩,⟨⟨Z610,Z4165,Z610,Z610⟩,Z1415,(R Z2376 u112 112),Z3295⟩,⟨(R u1 Z804 1),(R u32 Z1538 32),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3521⟩,⟨Z993,(R (R (R (R Z1797 u67 67) u100 100) u107 107) u115 115),Z2793,Z3780⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4053 u43 43) u107 107),(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1186 u8 8),(R u57 Z2074 57),Z3087⟩,⟨(R u6 Z647 6),Z1455,(R (R Z2429 u107 107) u112 112),Z3333⟩,⟨Z849,(R (R Z1582 u91 91) u96 96),Z2713,Z3574⟩,⟨Z1032,Z1880,(R u51 Z2813 51),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3862,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1073 6),(R u70 Z1940 70),(R Z2857 u115 115)⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z4119,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R u121 Z1260 121),Z2265,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z703 7),Z1486,(R u121 Z2522 121),Z3390⟩,⟨(R Z892 u66 66),(R u65 Z1673 65),Z2756,Z3663⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3884,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R u7 Z1976 7),Z2903⟩,⟨⟨Z576,Z4148,Z576,Z576⟩,Z1312,(R (R Z2323 u105 105) u125 125),Z3247⟩,⟨(R u32 Z745 32),Z1517,Z2579,Z3486⟩,⟨Z951,Z1725,Z2780,Z3756⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4034,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1150 71),(R u36 Z2017 36),(R u121 Z3026 121)⟩,⟨Z618,(R (R Z1422 u91 91) u96 96),(R Z2381 u112 112),(R (R Z3315 u96 96) u112 112)⟩,⟨Z814,(R u32 Z1543 32),(R (R u51 Z2620 51) u59 59),Z3534⟩,⟨Z999,(R u36 Z1812 36),Z2800,Z3787⟩⟩,⟨⟨⟨Z453,Z4059,Z453,Z453⟩,Z1202,Z2117,Z3097⟩,⟨(R u70 Z667 70),Z1460,(R u48 Z2444 48),Z3341⟩,⟨Z858,(R u32 Z1589 32),Z2729,Z3589⟩,⟨Z1039,Z1886,(R u51 Z2818 51),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3868,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1079,(R u70 Z1947 70),Z2863⟩,⟨⟨Z538,(R (R Z4123 u43 43) u107 107),Z538,Z538⟩,(R (R Z1291 u28 28) u58 58),Z2276,Z3211⟩,⟨(R u71 Z714 71),Z1491,(R Z2537 u115 115),Z3417⟩,⟨(R Z897 u66 66),(R Z1687 u105 105),Z2760,Z3703⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4016,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),(R u71 Z1991 71),Z2908⟩,⟨⟨Z580,Z4152,Z580,Z580⟩,(R Z1320 u122 122),(R (R Z2328 u105 105) u125 125),Z3257⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1529 u96 96),(R Z2588 u122 122),Z3495⟩,⟨(R (R Z976 u28 28) u52 52),(R (R Z1742 u66 66) u100 100),Z2784,Z3760⟩⟩,⟨⟨⟨Z424,Z4041,Z424,Z424⟩,(R u71 Z1156 71),(R u48 Z2025 48),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z627 u69 69),Z1428,(R u48 Z2386 48),Z3319⟩,⟨(R u65 Z830 65),(R u27 Z1547 27),Z2691,Z3550⟩,⟨Z1003,Z1852,Z2804,Z3803⟩⟩,⟨⟨⟨Z460,Z4079,Z460,Z460⟩,Z1216,(R (R Z2141 u44 44) u58 58),(R Z3101 u122 122)⟩,⟨(R u70 Z674 70),Z1468,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3355⟩,⟨(R Z868 u2 2),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2738,Z3613⟩,⟨Z1048,Z1895,(R u51 Z2824 51),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3840,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1056 u69 69),(R u6 Z1915 6),Z2840⟩,⟨⟨(R Z472 u66 66),Z4087,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 (R u27 Z1229 27) 57),Z2158,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z686,(R Z1479 u125 125),(R u57 Z2497 57),Z3378⟩,⟨Z876,(R u1 Z1644 1),(R Z2748 u125 125),Z3618⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3877,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),Z1958,Z2886⟩,⟨⟨Z562,(R (R Z4130 u43 43) u107 107),Z562,Z562⟩,Z1297,(R (R Z2299 u46 46) u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z726 71),(R u32 Z1497 32),(R (R Z2565 u52 52) u58 58),Z3437⟩,⟨(R u51 (R u27 Z907 27) 51),Z1699,Z2766,Z3712⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4025,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1129 7),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨⟨(R Z601 u5 5),Z4162,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2365,(R Z3263 u125 125)⟩,⟨Z792,(R u32 (R u27 Z1535 27) 32),(R u51 Z2607 51),Z3515⟩,⟨Z987,(R u51 (R u36 Z1749 36) 51),Z2790,Z3775⟩⟩,⟨⟨⟨Z437,Z4047,Z437,Z437⟩,(R u32 Z1172 32),(R (R (R Z2063 u72 72) u100 100) u112 112),Z3084⟩,⟨(R u6 Z638 6),(R Z1452 u61 61),(R Z2408 u43 43),Z3327⟩,⟨Z840,Z1575,(R (R Z2698 u100 100) u115 115),Z3569⟩,⟨(R Z1025 u5 5),(R Z1874 u5 5),Z2809,Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3859,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1065 6),(R Z1926 u46 46),(R Z2853 u115 115)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4114,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u121 Z1249 121),(R (R Z2167 u105 105) u122 122),Z3198⟩,⟨(R u7 Z695 7),(R u32 Z1483 32),(R u57 Z2505 57),Z3385⟩,⟨Z884,(R u1 Z1653 1),Z2753,Z3654⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3881,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1102 70),(R u7 Z1968 7),Z2892⟩,⟨⟨Z571,Z4136,Z571,Z571⟩,Z1306,Z2306,Z3244⟩,⟨(R u71 Z732 71),Z1513,Z2573,Z3445⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),(R u36 Z1707 36),Z2771,Z3735⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4030,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),Z2011,(R u121 Z2938 121)⟩,⟨⟨Z612,Z4166,Z612,Z612⟩,Z1416,(R Z2377 u112 112),Z3301⟩,⟨(R u1 Z806 1),(R u32 (R u27 Z1539 27) 32),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3522⟩,⟨Z995,(R u36 Z1800 36),Z2794,Z3783⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4054,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1190,(R u57 Z2081 57),Z3088⟩,⟨(R u6 Z650 6),Z1456,(R (R Z2430 u107 107) u112 112),Z3335⟩,⟨Z850,(R (R Z1583 u91 91) u96 96),(R Z2721 u61 61),Z3575⟩,⟨Z1034,Z1881,Z2814,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3863,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),(R u70 Z1941 70),(R Z2858 u115 115)⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z4120,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R u121 Z1261 121),(R (R (R Z2270 u100 100) u107 107) u112 112),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z704 7),Z1487,(R u121 Z2523 121),Z3412⟩,⟨(R Z894 u66 66),(R u65 Z1676 65),Z2757,Z3665⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3885,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R u7 Z1977 7),Z2904⟩,⟨⟨Z577,Z4149,Z577,Z577⟩,(R Z1317 u122 122),(R (R Z2325 u105 105) u125 125),Z3254⟩,⟨(R u48 (R u32 Z749 32) 48),Z1525,Z2580,Z3488⟩,⟨Z952,Z1727,Z2781,Z3757⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4037,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1152 71),(R u48 Z2019 48),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨Z619,(R (R Z1423 u91 91) u96 96),Z2382,(R (R Z3316 u96 96) u112 112)⟩,⟨(R u65 Z824 65),(R u32 Z1544 32),Z2684,Z3545⟩,⟨Z1000,(R (R (R u36 Z1820 36) u44 44) u52 52),Z2801,Z3789⟩⟩,⟨⟨⟨Z454,Z4060,Z454,Z454⟩,(R (R Z1210 u72 72) u96 96),Z2126,Z3098⟩,⟨(R u70 Z668 70),Z1462,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3351⟩,⟨Z860,(R u32 Z1595 32),Z2730,Z3591⟩,⟨Z1041,Z1889,(R u51 Z2819 51),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3873,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),(R u70 Z1949 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R (R Z4125 u43 43) u107 107),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1292 u28 28) u58 58),Z2287,Z3231⟩,⟨(R u71 Z717 71),(R u32 Z1492 32),Z2541,Z3424⟩,⟨Z898,Z1693,Z2761,Z3706⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4018,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),(R u71 Z1993 71),Z2909⟩,⟨⟨Z583,Z4158,Z583,Z583⟩,(R Z1321 u122 122),Z2360,(R Z3258 u125 125)⟩,⟨Z766,(R Z1530 u96 96),(R Z2589 u122 122),Z3496⟩,⟨(R (R Z977 u28 28) u52 52),(R (R Z1743 u66 66) u100 100),Z2785,Z3761⟩⟩,⟨⟨⟨Z425,Z4043,Z425,Z425⟩,Z1158,(R u48 (R u36 Z2028 36) 48),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z628 u69 69),Z1430,(R u48 Z2390 48),Z3320⟩,⟨(R u65 Z832 65),Z1549,(R (R Z2694 u100 100) u115 115),Z3563⟩,⟨Z1004,Z1853,Z2805,Z3805⟩⟩,⟨⟨⟨Z463,(R (R Z4080 u43 43) u107 107),Z463,Z463⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2142 u46 46) u58 58),(R Z3102 u122 122)⟩,⟨(R u70 Z676 70),Z1471,Z2488,Z3372⟩,⟨(R Z870 u2 2),(R (R u32 Z1611 32) u64 64),Z2739,Z3614⟩,⟨(R Z1051 u69 69),(R Z1900 u69 69),Z2830,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R u6 Z1918 6),Z2841⟩,⟨⟨Z474,Z4088,Z474,Z474⟩,(R u57 (R u27 Z1231 27) 57),Z2161,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R u7 Z688 7),(R Z1480 u125 125),(R u57 (R u51 Z2499 51) 57),Z3380⟩,⟨Z878,(R u1 Z1647 1),(R Z2750 u125 125),Z3619⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3878,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R u7 Z1962 7),Z2887⟩,⟨⟨Z563,(R (R Z4131 u43 43) u107 107),Z563,Z563⟩,Z1298,(R (R Z2300 u46 46) u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z727 71),Z1499,(R Z2566 u58 58),Z3439⟩,⟨(R u51 (R u27 Z913 27) 51),Z1701,Z2767,Z3713⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4027,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1130 7),(R u71 Z2003 71),(R u57 Z2928 57)⟩,⟨⟨(R Z602 u5 5),Z4163,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2372,Z3291⟩,⟨(R u1 Z795 1),(R u32 Z1536 32),(R u51 Z2610 51),Z3517⟩,⟨Z988,(R u51 (R u36 Z1752 36) 51),Z2791,Z3776⟩⟩,⟨⟨⟨Z440,Z4049,Z440,Z440⟩,(R u32 Z1178 32),(R u57 Z2070 57),Z3085⟩,⟨(R u6 Z641 6),(R Z1453 u61 61),Z2422,Z3328⟩,⟨Z845,Z1576,Z2700,Z3570⟩,⟨(R Z1027 u5 5),(R Z1875 u5 5),(R u51 Z2811 51),Z3816⟩⟩⟩,⟨⟨⟨⟨Z141,Z3860,Z141,Z141⟩,(R u6 Z1069 6),(R u70 Z1935 70),(R Z2854 u115 115)⟩,⟨⟨Z501,Z4116,Z501,Z501⟩,(R u121 Z1251 121),(R (R Z2168 u105 105) u122 122),Z3199⟩,⟨(R u7 Z697 7),(R u32 Z1484 32),(R u57 Z2506 57),Z3386⟩,⟨Z886,(R u1 Z1659 1),Z2754,Z3656⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3882,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1103 70),(R u7 Z1971 7),Z2896⟩,⟨⟨Z574,Z4137,Z574,Z574⟩,Z1307,Z2311,Z3245⟩,⟨Z735,Z1514,Z2574,Z3446⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1710,Z2776,Z3737⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4031,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1146 71),(R u48 Z2013 48),(R u121 Z2943 121)⟩,⟨⟨Z613,Z4167,Z613,Z613⟩,Z1417,(R Z2378 u112 112),(R (R Z3313 u96 96) u112 112)⟩,⟨(R u1 Z808 1),(R u32 (R u27 Z1540 27) 32),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3524⟩,⟨Z997,(R u36 Z1803 36),Z2796,Z3784⟩⟩,⟨⟨⟨Z450,Z4056,Z450,Z450⟩,Z1193,(R u57 Z2083 57),Z3095⟩,⟨(R u70 Z661 70),Z1457,(R (R Z2431 u107 107) u112 112),Z3337⟩,⟨Z854,(R Z1584 u96 96),(R Z2722 u61 61),Z3577⟩,⟨Z1035,Z1883,Z2815,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3864,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1076 6),(R u70 Z1944 70),Z2859⟩,⟨⟨Z527,Z4121,Z527,Z527⟩,(R Z1263 u91 91),(R (R (R Z2271 u100 100) u107 107) u112 112),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z706 7),Z1488,(R u121 Z2531 121),Z3413⟩,⟨(R Z895 u66 66),(R u65 Z1682 65),Z2758,Z3670⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3886,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1116 7),(R u7 Z1978 7),Z2906⟩,⟨⟨Z578,Z4150,Z578,Z578⟩,(R Z1318 u122 122),(R Z2326 u125 125),Z3255⟩,⟨(R u32 Z751 32),Z1526,Z2583,Z3489⟩,⟨(R (R Z973 u28 28) u52 52),Z1736,Z2782,Z3758⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z4038 u43 43) u107 107),(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1153 71),(R u48 (R u36 Z2022 36) 48),Z3052⟩,⟨Z622,(R (R Z1424 u91 91) u96 96),(R u48 Z2384 48),Z3317⟩,⟨(R u65 Z826 65),(R u27 Z1545 27),Z2686,Z3547⟩,⟨Z1001,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2802,Z3792⟩⟩,⟨⟨⟨Z457,Z4061,Z457,Z457⟩,(R (R Z1213 u72 72) u96 96),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3099 u122 122)⟩,⟨(R u70 Z670 70),Z1465,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3352⟩,⟨Z863,(R u32 Z1601 32),Z2733,Z3593⟩,⟨Z1043,Z1890,Z2821,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3874,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),(R u70 Z1950 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R (R Z4127 u43 43) u107 107),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1293 u28 28) u58 58),Z2289,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z720 71),(R u32 Z1493 32),Z2560,Z3425⟩,⟨(R u27 Z900 27),(R u36 Z1695 36),Z2762,Z3707⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4021,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1124 7),(R u71 Z1994 71),Z2910⟩,⟨⟨Z590,Z4159,Z590,Z590⟩,(R u27 Z1336 27),Z2361,(R Z3259 u125 125)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1531 u96 96),(R Z2591 u122 122),Z3508⟩,⟨Z981,(R Z1744 u66 66),Z2786,Z3762⟩⟩,⟨⟨⟨Z431,Z4044,Z431,Z431⟩,Z1163,Z2040,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨(R Z631 u69 69),Z1449,(R u48 Z2392 48),Z3321⟩,⟨(R u65 Z834 65),Z1550,(R Z2695 u115 115),Z3564⟩,⟨Z1013,Z1860,Z2806,Z3806⟩⟩,⟨⟨⟨Z466,Z4083,Z466,Z466⟩,(R u57 Z1223 57),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z3104 u122 122)⟩,⟨(R u70 Z677 70),(R Z1476 u125 125),(R u57 (R u51 Z2490 51) 57),Z3373⟩,⟨Z872,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2742,Z3615⟩,⟨(R Z1053 u69 69),(R Z1901 u69 69),Z2834,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443422 ok2443422)
