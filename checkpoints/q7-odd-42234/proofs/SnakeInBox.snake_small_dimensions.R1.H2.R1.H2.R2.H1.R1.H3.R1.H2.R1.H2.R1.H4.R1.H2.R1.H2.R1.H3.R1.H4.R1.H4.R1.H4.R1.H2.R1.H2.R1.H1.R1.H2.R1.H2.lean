import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 4722875450107657584688) (lf 155653) (lf 155653)) (node (lf 30239321546787) (lf 17046839422) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148511) (lf 119311441666201)) (node (node (lf 1695879) (lf 70927023743041) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 126456320278586) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235375299) (lf 122610245099727)) (node (node (lf 1253401) (lf 3260715) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 16913350762) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 131407277777063)) (node (node (lf 4228112411) (lf 15704342533) (lf 4228112411) (lf 4228112411)) (lf 106115288703145) (lf 16040714439) (lf 132507057873069))) (node (node (node (lf 73733) (lf 9445818464107209818288) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 12080971816) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117023) (lf 122060489179290)) (node (node (lf 1812127763) (lf 1157564759124345056) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 14228717640) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 4722803383716452892704)) (node (node (lf 119309428007061) (lf 3195211) (lf 119309428007061) (lf 119309428007061)) (lf 103915996995733) (lf 129206375243971) (lf 1908841)) (node (node (lf 1318945) (lf 1474695) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 132505178595529) (lf 9298240007368015970476))) (node (node (node (lf 1630343) (lf 1056825) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 12886376512) (lf 128104447402149) (lf 128104447402149)) (lf 35738356162593) (lf 16980287645)) (node (node (lf 99516339658901) (lf 3195149) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 2064596) (lf 12819243183) (lf 12819243183)) (lf 118210990497987) (lf 15369789603)) (node (node (lf 102814874558611) (lf 1089543) (lf 102814874558611) (lf 102814874558611)) (lf 30790016876566) (lf 7315497029) (lf 128108608430249)) (node (node (lf 8264866511433774596240) (lf 15033491552) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187757) (lf 51682952798278) (lf 69826438324271))) (node (node (node (lf 1417361) (lf 141304358887647) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 117659958689846) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 52232909938719)) (node (node (lf 84023517438318590189256710) (lf 3277079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446953) (lf 15302656096) (lf 62126769446953) (lf 62126769446953)) (lf 3837319128084159971396) (lf 130307497435301)) (node (node (lf 4093878293) (lf 12885426181) (lf 4093878293) (lf 4093878293)) (lf 35737953558569) (lf 7449747535) (lf 131407546245323)) (node (node (lf 8338730055520019054755) (lf 12215001142) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401697964) (lf 1777753) (lf 131407411994831)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419363561) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 102264782405656) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 123709622395033)) (node (node (lf 927837191354318982) (lf 8657838145) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 1459208065340948484) (lf 140202699612319)) (node (node (lf 3246879176145877778452) (lf 3309873) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 12550840499) (lf 17047715966) (lf 12550840499) (lf 12550840499)) (lf 8560262142083443753096) (lf 131407143526599)) (node (node (lf 3468267126628559306774) (lf 2064389) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 864792845495992488) (lf 53331750412365) (lf 139104127639757))) (node (node (node (lf 1122437) (lf 2023603) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 109962437656616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866543) (lf 15101288605)) (node (node (lf 12013707411) (lf 3162371) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 126457259802696) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 17248821471)) (node (node (lf 7969822186296669536392) (lf 3211601) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973625493) (lf 129207314800843) (lf 7047274569)) (node (node (lf 53328528777241) (lf 12483354682) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 132506252353741) (lf 62129856929895))) (node (node (node (lf 79791760605864921497911300) (lf 17249050813) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 14631207002) (lf 97318121808009) (lf 97318121808009)) (lf 4722659250934311747616) (lf 1826911)) (node (node (lf 6641530511650192507012) (lf 3162383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 15302574166) (lf 16040452267) (lf 16040452267)) (lf 127008023060679) (lf 15772442819)) (node (node (lf 120407194820755) (lf 1089553) (lf 120407194820755) (lf 120407194820755)) (lf 135802505339063) (lf 1679563) (lf 132506789159081)) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 122610110881991) (lf 110621361578709332567638062))) (node (node (node (lf 1679493) (lf 140204310257855) (lf 1679493) (lf 1679493)) (node (lf 96218878664867) (lf 126456051843126) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933327044768) (lf 69825364418591)) (node (node (lf 118207768879251) (lf 3178785) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645356941328) (lf 16913268832) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 3837319128084159954952) (lf 1062975421309026468)) (node (node (lf 1286299) (lf 1736709) (lf 1286299) (lf 1286299)) (lf 3825655849) (lf 6375989319) (lf 129207851638955)) (node (node (lf 99517145063587) (lf 1736721) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808193998979228) (lf 5973401673) (lf 140203773452495)))) (node (node (node (node (lf 1204359) (lf 141303419347121) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 117657945423896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405495) (lf 1008925627771322520)) (node (node (lf 401425) (lf 141304359002305) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 119859653066816) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 8265145767599913156766)) (node (node (lf 88520954929301) (lf 3309887) (lf 88520954929301) (lf 88520954929301)) (lf 12282388643) (lf 58829979607107) (lf 131407143297191)) (node (node (lf 14966595743) (lf 1187847) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 62127843418185) (lf 132507057823917))) (node (node (node (lf 1105927) (lf 17114783959) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 15302197288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7084410014100092207262) (lf 16980336845)) (node (node (lf 801725406134829203) (lf 3227907) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3154468903) (lf 139651399532616) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 1053962173398221003) (lf 7584161833)) (node (node (lf 87046200935750735069642768) (lf 13422878792) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 846779546229620890) (lf 8855446076609906966672) (lf 69826572574823))) (node (node (node (lf 7379454313395251101828) (lf 69826438225983) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 15704948842) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 53332690034719)) (node (node (lf 30238247673875) (lf 3293455) (lf 30238247673875) (lf 30238247673875)) (node (lf 8781505959783715651750) (lf 16913186902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023109831) (lf 128108474425541)) (node (node (lf 981871590655615122) (lf 11274616837) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 15906513101) (lf 1080992019110232232)) (node (node (lf 11476967587) (lf 2064391) (lf 11476967587) (lf 11476967587)) (lf 106115557138605) (lf 135804653068487) (lf 132507192090831))) (node (node (node (lf 918828892453732484) (lf 1153061708849987774) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 139650191573046) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 123710025195727)) (node (node (lf 118208171532435) (lf 3227941) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 16107995248) (lf 106114751783081) (lf 106114751783081)) (lf 110514274869385) (lf 61029808136231)) (node (node (lf 12684861589) (lf 14630469637) (lf 12684861589) (lf 12684861589)) (lf 4362543129) (lf 14027448523) (lf 1062978719843958954)) (node (node (lf 125906229436579) (lf 15033573472) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244511) (lf 53332287234073) (lf 8855513644349823500462)))) (node (node (node (node (lf 1597587) (lf 132506789224625) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 128653061865496) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372719) (lf 6308978714)) (node (node (lf 1450129) (lf 141304224686305) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 128655746220096) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 1843297)) (node (node (lf 88520954912905) (lf 3342661) (lf 88520954912905) (lf 88520954912905)) (lf 6863008549520194945170) (lf 113813212455107) (lf 8781695141208057757862)) (node (node (lf 12819095703) (lf 10201653272) (lf 12819095703) (lf 12819095703)) (lf 32989308600346) (lf 101553901283135817486237712) (lf 139104127590573))) (node (node (node (lf 581639) (lf 16577650871) (lf 581639) (lf 581639)) (node (lf 3837174991453258285064) (lf 16912810024) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9371810785588483047582) (lf 15101239453)) (node (node (lf 99516071190675) (lf 3178761) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 1867988) (lf 7449600047) (lf 7449600047)) (lf 98530627489893313900199942) (lf 9445746397715736690848)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930775) (lf 5167996997) (lf 128108608659657)) (node (node (lf 106113677893785) (lf 14362402902) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026781) (lf 119311307415701) (lf 69826438324327))) (node (node (node (lf 368669) (lf 576530578674532414) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 102266795671606) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744817) (lf 69825498701903)) (node (node (lf 47832447000599) (lf 3277077) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446959) (lf 126458467762266) (lf 62126769446959) (lf 62126769446959)) (lf 8486466157489772093574) (lf 125909316706469)) (node (node (lf 2214830107) (lf 12214255621) (lf 2214830107) (lf 2214830107)) (lf 9076626847213796245654) (lf 1695823) (lf 59930564976683)) (node (node (lf 12013854883) (lf 10201735192) (lf 12013854883) (lf 12013854883)) (lf 139101174472861) (lf 1108007568621101206) (lf 132507192058031))) (node (node (node (lf 1433745) (lf 8658083953) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 117660227125306) (lf 129205167055019) (lf 129205167055019)) (lf 13624713411) (lf 140202833862871)) (node (node (lf 7895918115861830975622) (lf 3227943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 131956831289446) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035269) (lf 495453140528185382)) (node (node (lf 2214846487) (lf 1867781) (lf 2214846487) (lf 2214846487)) (lf 101717107974297) (lf 13893198023) (lf 62129722712109)) (node (node (lf 125906229502117) (lf 16107315312) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956087) (lf 119311441764553) (lf 1974385))))) (node (node (node (node (node (lf 286725) (lf 4722875449008145956912) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 92369177608216) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705591) (lf 123709622493385)) (node (node (lf 1433759) (lf 70927023611969) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 1017924579749298371) (lf 140202699612375)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497320592) (lf 139653681234026) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560226109437932765320) (lf 135805324288199)) (node (node (lf 4228112407) (lf 15704563818) (lf 4228112407) (lf 4228112407)) (lf 106115288703129) (lf 16040845519) (lf 139104127639781))) (node (node (node (lf 172037) (lf 9445818464106941382832) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 100066832859176) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309487) (lf 15101288661)) (node (node (lf 14295127719955) (lf 1157564759124213952) (lf 14295127719955) (lf 14295127719955)) (node (lf 15906349229) (lf 117661166649416) (lf 15906349229) (lf 15906349229)) (lf 8412670172895966150788) (lf 576514084523606048)) (node (node (lf 6789122479188201341064) (lf 3260747) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 99517816152213) (lf 129207314784459) (lf 7584161895)) (node (node (lf 53328528793625) (lf 12214255623) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648939) (lf 132506252353743) (lf 9298226494919463764140))) (node (node (node (lf 1122313) (lf 860217) (lf 1122313) (lf 1122313)) (node (lf 101716705222823) (lf 13423247432) (lf 101716705222823) (lf 101716705222823)) (lf 35738221944865) (lf 1008926177527169180)) (node (node (lf 117108525703317) (lf 3244301) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 17047388286) (lf 16040468655) (lf 16040468655)) (lf 127007083520195) (lf 15772475619)) (node (node (lf 120407060603027) (lf 1106053) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913847318) (lf 486432745389113412) (lf 132506789388489)) (node (node (lf 8265006124671624773776) (lf 1867783) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187741) (lf 51682952798230) (lf 69826438291535))) (node (node (node (lf 1679505) (lf 141304358887615) (lf 1679505) (lf 1679505)) (node (lf 58827831861283) (lf 119858981978166) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 69825364451407)) (node (node (lf 84023517546408279781031942) (lf 3162395) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91880723694654925561987088) (lf 126458870415456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 3246987285079943315464) (lf 1062977070778040516)) (node (node (lf 10805813403) (lf 12885991488) (lf 10805813403) (lf 10805813403)) (lf 35737953558553) (lf 5302214727) (lf 131407546245291)) (node (node (lf 1351717) (lf 12483436602) (lf 1351717) (lf 1351717)) (lf 9298023808194401697948) (lf 53332287348809) (lf 131407411994799)))) (node (node (node (node (lf 1204357) (lf 132507192074449) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 105563317338136) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672799) (lf 1008925627905638600)) (node (node (lf 1187857) (lf 70926084087873) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 109964048269376) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 140202699579599)) (node (node (lf 3246879172297385738248) (lf 3178813) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 12148170915) (lf 1663051) (lf 131407143526567)) (node (node (lf 10805829787) (lf 2064517) (lf 10805829787) (lf 10805829787)) (lf 864792845495992472) (lf 53331750412361) (lf 139104127639725))) (node (node (node (lf 1220741) (lf 1859763) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 14228455464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866527) (lf 14698586317)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 15101321377)) (node (node (lf 7969822190145161576584) (lf 3342673) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 129207314768067) (lf 7047274537)) (node (node (lf 53330676293661) (lf 12885426183) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221098) (lf 132506252353737) (lf 69826572574827))) (node (node (node (lf 110512261243017) (lf 16980484285) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 15033860192) (lf 128104984289445) (lf 128104984289445)) (lf 4722659250934043246624) (lf 53332690034775)) (node (node (lf 7822122132367603810436) (lf 3211535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 126458199326806) (lf 12819226791) (lf 12819226791)) (lf 118211393151171) (lf 15772442787)) (node (node (lf 120409073901723) (lf 1187973) (lf 120409073901723) (lf 120409073901723)) (lf 101717107859607) (lf 15906480331) (lf 1080992019110461640)) (node (node (lf 2617548835) (lf 15704580202) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 122610110881943) (lf 110621361574202983892762670))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 128655075131446) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 105784551419033653416149022)) (node (node (lf 100615985504407) (lf 3277089) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 139653010145376) (lf 97318524526761) (lf 97318524526761)) (lf 114912455614661) (lf 1062977070777794724)) (node (node (lf 10805813397) (lf 1736837) (lf 10805813397) (lf 10805813397)) (lf 3825655833) (lf 7449731143) (lf 1071986469458690250)) (node (node (lf 125905424130211) (lf 1736849) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 48934106505241) (lf 140203773452463)))) (node (node (node (node (lf 1335431) (lf 132507057660081) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 123155503644696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691405487) (lf 1794139)) (node (node (lf 663569) (lf 141304358904033) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 123158187999296) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 9371954918371161194654)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (lf 12282388627) (lf 12175256455500821782594) (lf 135805189808295)) (node (node (lf 10671579287) (lf 1105937) (lf 10671579287) (lf 10671579287)) (lf 34638576050203) (lf 62128917192781) (lf 139104396091597))) (node (node (node (lf 73735) (lf 17114783927) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 126455112319016) (lf 1384489) (lf 1384489)) (lf 9371810785588751548590) (lf 16980336797)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 14363033686) (lf 4228243499) (lf 4228243499)) (lf 56630151012419) (lf 123710025113761)) (node (node (lf 50031738740763) (lf 3309935) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 1053962173263995074) (lf 62129453998121)) (node (node (lf 87046201075363972919820304) (lf 1736711) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 855786745484361882) (lf 8855446076609772716176) (lf 62129856897103))) (node (node (node (lf 237573) (lf 70377267904606) (lf 237573) (lf 237573)) (node (lf 8560118009301034123428) (lf 16107602032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 53332690001999)) (node (node (lf 47830433718291) (lf 3326223) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (lf 7896134315035445444742) (lf 128108474425509)) (node (node (lf 981886983952629915) (lf 11275378728) (lf 981886983952629915) (lf 981886983952629915)) (lf 7010591510958326464662) (lf 1679557) (lf 1080992018976014504)) (node (node (lf 12013838499) (lf 2064519) (lf 12013838499) (lf 12013838499)) (lf 106115557138589) (lf 122609976533143) (lf 132507192090799))) (node (node (node (lf 647215) (lf 1153061708313116862) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 105565599039546) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 140202833862875)) (node (node (lf 118209782145171) (lf 3309861) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849705) (lf 2064612) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614601) (lf 60480119693382)) (node (node (lf 1286293) (lf 14630821978) (lf 1286293) (lf 1286293)) (lf 3825541145) (lf 14027448519) (lf 1071985919098699946)) (node (node (lf 99517413531813) (lf 1867793) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 6510288921) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597603) (lf 9445818464107210014928) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 131951596797976) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372703) (lf 14967070923)) (node (node (lf 1712273) (lf 141304224686273) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 131954281152576) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 53332689952801)) (node (node (lf 101715631349909) (lf 3162439) (lf 101715631349909) (lf 101715631349909)) (lf 101716973740197) (lf 120410416455883) (lf 9076843046387410583718)) (node (node (lf 14966579351) (lf 11274616839) (lf 14966579351) (lf 14966579351)) (lf 34088820228122) (lf 101553901350691461298487312) (lf 9298240007368016167116))) (node (node (node (lf 1122439) (lf 1144050110474928310) (lf 1122439) (lf 1122439)) (node (lf 3837174995301750325256) (lf 139649252048936) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9371806279240076607646) (lf 16980385997)) (node (node (lf 117108257235091) (lf 3211529) (lf 117108257235091) (lf 117108257235091)) (node (lf 4058562945784431853606) (lf 15436775526) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 98531217821732469624815622) (lf 15504023779)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 7315497035) (lf 128108608659625)) (node (node (lf 123708011454621) (lf 14630469639) (lf 123708011454621) (lf 123708011454621)) (lf 1423171021246398492) (lf 14295802005) (lf 61030076833871))) (node (node (node (lf 630813) (lf 69826371108926) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 105565330604086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 69825498701855)) (node (node (lf 47832446984211) (lf 3162391) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416605737) (lf 131956025983066) (lf 35737416605737) (lf 35737416605737)) (lf 8486466157489704943750) (lf 130307766132933)) (node (node (lf 4093878299) (lf 12214902838) (lf 4093878299) (lf 4093878299)) (lf 9076653869361651826838) (lf 5436465227) (lf 60480388161610)) (node (node (lf 15235080355) (lf 11275477032) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 1108004270018969750) (lf 140203907735759))) (node (node (node (lf 1695889) (lf 8658083937) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 119859250413626) (lf 129205167022243) (lf 129205167022243)) (lf 15235326147) (lf 123710025162911)) (node (node (lf 7896026202252887867526) (lf 3260711) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607917) (lf 16913317990) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 128108608643271)) (node (node (lf 4228128799) (lf 1867909) (lf 4228128799) (lf 4228128799)) (lf 106115288719529) (lf 14966972619) (lf 132507057873125)) (node (node (lf 6641602578041397330052) (lf 2064401) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956079) (lf 119311441764505) (lf 62129856716849))))) (node (node (node (node (node (lf 548869) (lf 132507192107241) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 12080840728) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705583) (lf 123709622493337)) (node (node (lf 1695903) (lf 8657969249) (lf 1695903) (lf 1695903)) (node (lf 4094009387) (lf 131953878499386) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 122610245099679)) (node (node (lf 31338296188951) (lf 3178801) (lf 31338296188951) (lf 31338296188951)) (node (lf 8855301943827497287824) (lf 16913399920) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262138234951729288) (lf 135805324288167)) (node (node (lf 6375596055) (lf 16107044869) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 8781650092566125297862) (lf 130307900350669))) (node (node (node (lf 303109) (lf 9445818463007429755056) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 102265856147496) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309471) (lf 15101288653)) (node (node (lf 10134659219) (lf 1157564758318907584) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 123158724870216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172896167501956) (lf 15101321433)) (node (node (lf 7969714099905612644488) (lf 3342667) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447589) (lf 120410416439491) (lf 62129454243913)) (node (node (lf 53330676293663) (lf 12214919222) (lf 53330676293663) (lf 53330676293663)) (lf 105015911276715) (lf 123709085556937) (lf 9298240007367613317292))) (node (node (node (lf 40134926082057) (lf 17249050861) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 1736884) (lf 128104984289447) (lf 128104984289447)) (lf 70922862469153) (lf 1135030266031079580)) (node (node (lf 117110136316053) (lf 3260685) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 119861129461846) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 15504007363)) (node (node (lf 120409073885339) (lf 139269) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091763) (lf 14027432139) (lf 132506789388457)) (node (node (lf 8265006124671624741008) (lf 1867911) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472891) (lf 48384350666774) (lf 69826438291503))) (node (node (node (lf 1286277) (lf 141304358756543) (lf 1286277) (lf 1286277)) (node (lf 10994520702001000833058) (lf 123157516910646) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 69825364451359)) (node (node (lf 87421443301523) (lf 3195163) (lf 87421443301523) (lf 87421443301523)) (node (lf 91882494582086001678942224) (lf 128657893703776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 3837319124235667931144) (lf 1062977070778040484)) (node (node (lf 10537361557) (lf 13422362629) (lf 10537361557) (lf 10537361557)) (lf 4362543159) (lf 6375989323) (lf 130307900137643)) (node (node (lf 1315075282931302404) (lf 12886089792) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 9298023808194401632412) (lf 6510288983) (lf 140203773485263)))) (node (node (node (node (lf 1335429) (lf 132507192074417) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 109961363914776) (lf 56628540203047) (lf 56628540203047)) (lf 96111964126363120197550110) (lf 1008925627905638552)) (node (node (lf 139273) (lf 141304359002353) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 14228652096) (lf 7315234853) (lf 7315234853)) (lf 117111478853827) (lf 140202699579551)) (node (node (lf 3246879176145877778440) (lf 3277117) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 12148170899) (lf 58829979623499) (lf 135805726941383)) (node (node (lf 10805829783) (lf 17046683653) (lf 10805829783) (lf 10805829783)) (lf 864792845495894168) (lf 62128917192783) (lf 139104396091621))) (node (node (node (lf 1351813) (lf 16510632114) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 117659019165736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551833775) (lf 16980336853)) (node (node (lf 12013723795) (lf 3195139) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 131954818023496) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 123710025179345)) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571364) (lf 981897982156300482) (lf 57731273269289)) (node (node (lf 53330676293657) (lf 12886007872) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844221082) (lf 8265082710607389065360) (lf 62129856929871))) (node (node (node (lf 6198790635083801870468) (lf 140754468831420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521225897) (lf 1867956) (lf 128105521225897) (lf 128105521225897)) (lf 4722659249834531618848) (lf 53332690034767)) (node (node (lf 7822230220957683957892) (lf 3244303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 128657222615126) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 8634112179769926238370)) (node (node (lf 120409073868947) (lf 10200743941) (lf 120409073868947) (lf 120409073868947)) (lf 105015642841255) (lf 14027432133) (lf 1080992019110461608)) (node (node (lf 2886000675) (lf 16107044871) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 119311441649815) (lf 132507192090855))) (node (node (node (lf 1679517) (lf 1153061708850118878) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 131953610063926) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 105785658228184424664121374)) (node (node (lf 118208171548823) (lf 3178789) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 15436906598) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125765) (lf 1892455)) (node (node (lf 12684894365) (lf 14362001413) (lf 12684894365) (lf 12684894365)) (lf 35737953443865) (lf 7449862223) (lf 1071986469458690218)) (node (node (lf 99517413499043) (lf 14362484822) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244535) (lf 5973401625) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597575) (lf 141303419314385) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 15302066200) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 52232909840411)) (node (node (lf 1187977) (lf 141304358904001) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 15302393920) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 9371954918371161129118)) (node (node (lf 119307280507029) (lf 3178821) (lf 119307280507029) (lf 119307280507029)) (lf 12550824099) (lf 12175328513094859710530) (lf 9076870068535266394310)) (node (node (lf 12819095707) (lf 1187975) (lf 12819095707) (lf 12819095707)) (lf 34088887476266) (lf 62128917192777) (lf 139104396091565))) (node (node (node (lf 188423) (lf 16577781975) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 128654135607336) (lf 57727649128487) (lf 57727649128487)) (lf 9371810785588751548574) (lf 15101239501)) (node (node (lf 1243008891726479364) (lf 3285391) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4228243495) (lf 14631469146) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 15101272273)) (node (node (lf 50031738707987) (lf 3342703) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 1679437) (lf 7047028777)) (node (node (lf 106113677910169) (lf 1736839) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 14564368581) (lf 69826572574799))) (node (node (node (lf 368645) (lf 70377267904574) (lf 368645) (lf 368645)) (node (lf 8560081976655523119240) (lf 2064564) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 69825498701911)) (node (node (lf 30238650343447) (lf 3178773) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416622121) (lf 123159932829786) (lf 35737416622121) (lf 35737416622121)) (lf 8486430125394151096454) (lf 130307497681093)) (node (node (lf 981886983818403986) (lf 1474565) (lf 981886983818403986) (lf 981886983818403986)) (lf 9076653869361651925158) (lf 15906480325) (lf 1925227)) (node (node (lf 15235063971) (lf 17046683655) (lf 15235063971) (lf 15235063971)) (lf 139101174472885) (lf 1108007568621101254) (lf 140203907735783))) (node (node (node (lf 9961593105864873607174) (lf 1148553160883421374) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 109963645616186) (lf 102816082649251) (lf 102816082649251)) (lf 40686628405315) (lf 123710025195679)) (node (node (lf 118209782210711) (lf 3162407) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607919) (lf 17047519358) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906183) (lf 60480119693350)) (node (node (lf 1548445) (lf 15033171973) (lf 1548445) (lf 1548445)) (lf 106115288719541) (lf 14966989007) (lf 1941613)) (node (node (lf 125905692598437) (lf 1867921) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211759) (lf 5973286937) (lf 9372026984762097385646)))) (node (node (node (node (lf 873787397950718084) (lf 9445818464107210014896) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 16912678936) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117047) (lf 14967070875)) (node (node (lf 1204243) (lf 141304224555201) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 16913006656) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 576514084926324816)) (node (node (lf 119307817394325) (lf 3227975) (lf 119307817394325) (lf 119307817394325)) (lf 101716973740181) (lf 129206509478091) (lf 9076870068535266164902)) (node (node (lf 14966841503) (lf 11275395112) (lf 14966841503) (lf 14966841503)) (lf 105016045559987) (lf 114912858317001) (lf 9298240007368016167084))) (node (node (node (lf 1237127) (lf 1056873) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750308872) (lf 12215287862) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1581121) (lf 16980385949)) (node (node (lf 99516339626131) (lf 3227913) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 15705210986) (lf 11879702699) (lf 11879702699)) (lf 98531217821735768159698950) (lf 15772459235)) (node (node (lf 102815008792731) (lf 57349) (lf 102815008792731) (lf 102815008792731)) (lf 34088619008038) (lf 5436448837) (lf 132506789404873)) (node (node (lf 123708011454617) (lf 14630838362) (lf 123708011454617) (lf 123708011454617)) (lf 1423172670715166748) (lf 118761551593620) (lf 61030076833839))) (node (node (node (lf 9887797121271134814212) (lf 141304358953199) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 109963377180726) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 52232909938767)) (node (node (lf 47832447049751) (lf 3211543) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672361) (lf 16913219674) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 130307766132901)) (node (node (lf 2214830101) (lf 12482723845) (lf 2214830101) (lf 2214830101)) (lf 9076653868811560468630) (lf 5436465223) (lf 60480388161578)) (node (node (lf 12013887651) (lf 1474577) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 9076798002144061472918) (lf 140203907735727))) (node (node (node (lf 1302663) (lf 8658083905) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 123157785346106) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 140202833862863)) (node (node (lf 7896026205551489900678) (lf 3162411) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607913) (lf 139653412798566) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 135805726957799)) (node (node (lf 6375612447) (lf 15435874309) (lf 6375612447) (lf 6375612447)) (lf 106115288719513) (lf 16040714443) (lf 139104396091627)) (node (node (lf 8412490009117514285188) (lf 2064529) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956063) (lf 123709622509769) (lf 4722875450107926216784))))) (node (node (node (node (node (lf 548899) (lf 141303419363565) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 100065759117336) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 119311307448473)) (node (node (lf 1695919) (lf 8657969217) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 16912957498) (lf 3288703013) (lf 3288703013)) (lf 42336097181763) (lf 140202699612367)) (node (node (lf 48930482233367) (lf 3211569) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282405043) (lf 139654083887216) (lf 12282405043) (lf 12282405043)) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 1712209) (lf 130307900350637))) (node (node (node (lf 565253) (lf 2023651) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 105564391079976) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866551) (lf 16980386011)) (node (node (lf 10403094675) (lf 1157563658807279808) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 15302459464) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 15101321425)) (node (node (lf 7969822190145161576596) (lf 3178833) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447573) (lf 129206509461699) (lf 62129454243881)) (node (node (lf 35736342732825) (lf 12482723847) (lf 35736342732825) (lf 35736342732825)) (lf 105015911276699) (lf 132505178579145) (lf 1957999))) (node (node (node (lf 79790579942186610048679940) (lf 141304224653501) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 14362771542) (lf 128105521160359) (lf 128105521160359)) (lf 4722659250934311747632) (lf 1135030265628426396)) (node (node (lf 117110136348821) (lf 3326221) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 123159664394326) (lf 12819226795) (lf 12819226795)) (lf 127007486189767) (lf 15504007331)) (node (node (lf 102815008776339) (lf 1187845) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091735) (lf 13758980293) (lf 128108474212521)) (node (node (lf 8265006124671490523280) (lf 15435874311) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103916399665325) (lf 423386749323493398) (lf 110620845065368920025317422))) (node (node (node (lf 1417349) (lf 140204310388927) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 15302311990) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 69825364418639)) (node (node (lf 100615582834835) (lf 3277083) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494649641645491191824) (lf 131956428636256) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 3837319128084159971336) (lf 1044961022799544484)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 7449731147) (lf 131407411765419)) (node (node (lf 95119098552483) (lf 13422960712) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 53332287348761) (lf 140203773485231)))) (node (node (node (node (lf 1597573) (lf 141303419347177) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 14228324376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96114251522628260181950494) (lf 1008925627905540248)) (node (node (lf 270353) (lf 141304359002337) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 117660629778496) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 9371954918371161194702)) (node (node (lf 3246879176145877762056) (lf 3277119) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12550856883) (lf 58829979639883) (lf 135805726941351)) (node (node (lf 12819112095) (lf 17046741118) (lf 12819112095) (lf 12819112095)) (lf 864792845361676440) (lf 53331750395977) (lf 132507057823949))) (node (node (node (lf 1613957) (lf 17114783975) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 123156577386536) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551833759) (lf 14698586269)) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 16913072200) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 141302345490649)) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 1053955576194228418) (lf 7584161865)) (node (node (lf 87045020344130017658339344) (lf 13422362631) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844155546) (lf 8855378520966094717072) (lf 62129856929839))) (node (node (node (lf 7379382255801213173892) (lf 2089087) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160329) (lf 15436513382) (lf 128105521160329) (lf 128105521160329)) (lf 106115691421881) (lf 69825498701915)) (node (node (lf 1237015) (lf 3260687) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 131955757547606) (lf 16040583343) (lf 16040583343)) (lf 127008023044291) (lf 130307766132963)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642841239) (lf 1712333) (lf 1049465172316979368)) (node (node (lf 11208532131) (lf 16107233392) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 135804250415255) (lf 140203907735787))) (node (node (node (lf 1679533) (lf 1153061708850118846) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 16912924726) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 123710025195735)) (node (node (lf 118209782161559) (lf 3195173) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 15705342058) (lf 132503030849709) (lf 132503030849709)) (lf 128106595147973) (lf 61029942616103)) (node (node (lf 1319069) (lf 14362386518) (lf 1319069) (lf 1319069)) (lf 4362543145) (lf 4058707078566841499718) (lf 1071986469458493610)) (node (node (lf 125905692565667) (lf 14630920282) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244527) (lf 6510288969) (lf 9372026984762366017710)))) (node (node (node (node (lf 1335443) (lf 141303419314353) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 126454038577176) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117051) (lf 6308978762)) (node (node (lf 1319057) (lf 141304358772929) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 126456722931776) (lf 15906218155) (lf 15906218155)) (lf 117111747322053) (lf 9371954918370892693662)) (node (node (lf 119309428007063) (lf 3195205) (lf 119309428007063) (lf 119309428007063)) (lf 12550824083) (lf 12175328519691929477186) (lf 9076870068535266394278)) (node (node (lf 14966579355) (lf 10200743943) (lf 14966579355) (lf 14966579355)) (lf 34088887476250) (lf 101553310987325458780586000) (lf 139104127590605))) (node (node (node (lf 319495) (lf 16577781943) (lf 319495) (lf 319495)) (node (lf 3837174995301750325284) (lf 131952670539816) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9371810785588751483038) (lf 16980386005)) (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 15034122336) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 17248821465)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 5436448843) (lf 132506789404901)) (node (node (lf 123708011454623) (lf 14362001415) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026797) (lf 14564368533) (lf 69826572574767))) (node (node (node (lf 630789) (lf 70377267773502) (lf 630789) (lf 630789)) (node (lf 8560118005452542083208) (lf 17047126142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691323553) (lf 53332690001951)) (node (node (lf 47830836387863) (lf 3227925) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688745) (lf 15302606938) (lf 62125695688745) (lf 62125695688745)) (lf 8486466154191170060422) (lf 130307497681061)) (node (node (lf 1286173) (lf 1474693) (lf 1286173) (lf 1286173)) (lf 9076653869361651925142) (lf 1941709) (lf 61030211084363)) (node (node (lf 11476983971) (lf 17046757502) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 999917878962077846) (lf 132507192058063))) (node (node (node (lf 1302673) (lf 2105473) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 14228602938) (lf 129204361715875) (lf 129204361715875)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 6715326495144419672198) (lf 3211559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766697) (lf 128658296356966) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125705) (lf 57181517430822)) (node (node (lf 1302559) (lf 15033475168) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 16040730831) (lf 62129722712141)) (node (node (lf 125906229469349) (lf 15436226662) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 123709622509781) (lf 9372022478413690945710)))) (node (node (node (node (lf 1089541) (lf 8892402629997261095088) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 139648178307096) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117039) (lf 14698504347)) (node (node (lf 1543675923) (lf 141303419248833) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 139650862661696) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 576514084926324768)) (node (node (lf 101715094446217) (lf 3342663) (lf 101715094446217) (lf 101715094446217)) (lf 103915996995749) (lf 120410282221763) (lf 9076870067985174806694)) (node (node (lf 8191210140627843104918) (lf 1474567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 132505178595533) (lf 8855504637150434525356))) (node (node (node (lf 1368199) (lf 1056857) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 12483723322) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260913) (lf 16980287693)) (node (node (lf 117110136283283) (lf 3178765) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 16107864176) (lf 11879702695) (lf 11879702695)) (lf 113812943986883) (lf 15369789635)) (node (node (lf 120407194837147) (lf 1105925) (lf 120407194837147) (lf 120407194837147)) (lf 34088619008022) (lf 7315529805) (lf 132506789404841)) (node (node (lf 7084274890716363292816) (lf 15033171975) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187765) (lf 1761367) (lf 69826438324303))) (node (node (node (lf 1286289) (lf 141304358953151) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 14228570166) (lf 58827831877675) (lf 58827831877675)) (lf 141300197695665) (lf 69825364451415)) (node (node (lf 84022336846697872777953286) (lf 3227927) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446957) (lf 139652607492186) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453641) (lf 128108474179749)) (node (node (lf 4093911069) (lf 12483338298) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 6376005711) (lf 60480320782378)) (node (node (lf 15235113123) (lf 1474705) (lf 15235113123) (lf 15235113123)) (lf 7084401006900703232156) (lf 1108007568553853078) (lf 140203773485287))) (node (node (node (lf 1433735) (lf 70927023743073) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 15302344762) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235342531) (lf 140202833862815)) (node (node (lf 7896026205551422750854) (lf 3195179) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7084346957107568115856) (lf 131957099724906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769540) (lf 131407277777095)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 14966972615) (lf 132507057873101)) (node (node (lf 1368103) (lf 17046683665) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 123709622509721) (lf 4722875450107926216752))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17744b24057820e05fc0678057046a03644ac872103fe251c49f87310e561cd44c2897d12f2259441b86bb0e361c5c26184c70f4e1f543ec8089131a145c47182b511ee0d7420d896111f721f442a48f7927e007c18983110039238e4a28003127a01d410988cd116b24dc47c45178e5625f4398898512b220dc39081ff12f21aec38b87d5131a199c5cd423580ae07fc4b6872b170225f202bc105004a008411e88fb01b2256408381a102fe04bc0678947127e014c4a28003000224f4155823512ba04dc18788e5115e232c46e88f700ea084c2ac8057171e2e0c0d68971130225d428b83b304f2022433a819e8a2f251c49f84250846022211ac2ab11f603644ac8235020e05fc0678053128a000c000893d0a2e01d446488cb119a22ac45788b311d22e2447288f90272084c5d081ff00a625144b081b30c9617043788853131a20cc20e835b0f670dd44aa451782fe2e145d08057855605fc02b805500a625140028001171e04e447188e511ce22ac45788b511d2241446e88f7124606cc1738b830f66145c5904b858556014c0018001127a084c47b88af11ca04e432e85c10ac6185a47dc235020e04140bf8053000224f45c280e311b6237446f88e1115622bc45988b511ca233447d8137173a04e25d3c965174b132425d4b9d928a0094010893d173a081c03a823d120a23a45c48ba5174311045d04ba580aa014c4a281b305ce2e8e326858d0d392e862218394973f126c2844b9d804a0084001893d04260aac11e4b85819e05fc0838205041225f44b6844512ca2e1c4a280270042001449e8075119a22cc48e84bd09c9246e3c1884c888b20d448d4235846a2e14395810508892e1611a817f056207fc083810500a625140018001127a25f45c28959042620dc47b88f911f622bc45988b511ca2334470813900ea038c32e844517371c844bc86bb0e362e5e25385c0970b25f40ff810501b225b42228b818e4220d439a897912ca1aec480c4c90e351116012802104790e4e49b891c846b05fc1588b81072607fc08380cf00aa014c4a28003000224f44808139046a25645c2896d088a2e3c03a88cb115e23fc1338945127a01d446488ab12aa0c1c5c4896913122e5c1ac8833131a2e663dc8854972f0dd44b08b93835a2e4631b8974971f197425b85c0888b256415881ff128a000c49e897d042620dc47a88f9115622cc46680750ab219744a3893f17122554183835d10ae11125c2c959056207fc0678055128a000c000893d0b7e20e407188db11ba237c47088ab115e22cc45a88ff119a23ec1338075042615643dd8947127e2e244aa830706ba2154222c98d085e10b4044423580a605fc00082b11702240409c82350726041c0678945004e0084002893d01b208244b6897d106a25542228075119a22cc48e84bd09ca259448dc4c90bbb25a425dc5f90bb5111606c896d041225f441a8235056207fc08380cf00aa000c222898104ce1b0c47e88ab17122e1c4b284c90bba1c7c42b87df1319111606c8209046a0b4c0ff81070342033c5c788ab12362e142228961097615be5c389648977143c4b6897d106a001449e84dd099212ec2ee8b910ade216c5c9898c970b143c4b6897d106a0b4c0d08005127a2e1c4b284bb0992177442b898d172215bc5c98b8512c12e4e2c38b9312ea16344c288950e7a2e563ea88229727225c2fe86790d712e463d387ad0e3a1cf44c245dd8c9219342ee85fd12e92e1e0138021170d240611a82b100aa2514001893d11c6239447388ab115e22d446588dd11ee240403a826712aa2e0c5c7c23503fe041c067802700420364104896d12fa2e3c5c38964971f20d448288e909922e245c782e1170a26143d3873d0e392e3e02a8053128a25840d982e70b1a1eb43fe8b3d0eea26344c48b8d91222e2e1ea884c97132414474805500a6251422281b3110a0b9a5c3c4e50aba13a25c2c1ad088a25d459e85fd131a19e42ee4b838006000449e80e3042612dc3dd86f2970301540298003000204dc13288e7126224025bfc55300e12df624e85b906660f4c5bdc3d100e12de637386e50aaa1e440384b778dce1b942aa849e96e316045b84b758fd616040444b7384f61dca5b8c2cf01112dbe13583ae96db1b044164b6b8fb622344364b6981ba036c59a4b67906210ac346887496cb036419f4b6384120cf25b0c84d10ba20b25afc82f16bb1b0c4164b5b904e1daa5acc63100e12d5e3b687730546152c0384b558c02176a5a9c8cb16a30174460c8af11812d3e3d486f4915322a40044b4d8d9214ac3b84b4b801201744548939117d2d2603a8597119224e44934b47954a2d1625886f296871e2c3c4807096830c241df83ac967f20ac4148b2a967b100c42a4b3b8992175259cc4bf166f14942414b3584160834456c00900ea22b449d88ca9667232c03a4b3188f611e43b54b2f84321c6a596c0ef0bb52cae10f871a965321143744b2790561afc360801d017e21241994b2583e20c34191801d092a16f2591c0c50b792c8625b86530b1a15ba58fc1f70dcd2c5e527872314a52c4e5888b13162e07dc58eca5b16370dbc5114b1995761c8c55f4b1796260da41b281f7144d2c5658a8ac70bde2a8a58ac5e50bd22a92589c35f065a2c4651e836514812c3e576872315e12c3656485e515c12c2e55985e5156d) (ReplayFast.packedGroup 6 0x1e4c038497d92d226245c98bb889c706b408744b992aa25b422280cf10ee12e44b089891122227444d898d12ea2614271883512fa1ec4391805506761bd2271c36b09c525765d3897c89c7008c010810f09c6215c42984030f621eac4ae897d13020c245ae4bcd86120efc1964ba987020bf423044e3804e0084324869b12d217642ef85f9094e138a25cc4b906d611145d448d3925e22de03a88b711a52f2e2ca86a09793192c30c4bc7829a18825e2c47709a92f0e0a683b297831e3c0384bbd8f86214a001c65910b10006001800101b225642f68ba9170b0dcc1b8895112aa2584183835f12f226240fb83d50659251624d86e2927b1e4c5de48b3906610742ee485b88222e122b7c21f0e2d0ce618784270759014e32a88568003000c0bf80cf000224f44b68339066e20e407188df11662334029856f10b620e44a3893f128a24f45d4835f06e60dc44a8895512c2041c10f821b060e17744be841d08362634044855900ea1f1442a887b10f226244ba898507aa19dc2d182fd065a177c1208bab8b02208a4b2c68b11ef1fa443644e389c625922b7c05302fe000449e8339066e038c46f88b3119a25b441c8003019e15bc42dc3eb17560d7c1ab830712a91ece26487148adf21dc41c8947127e251449e8ba906e60dc44a8895512c2041c10f821b0bba25f420e841b131a02242ac80750f8a2152029c00102fe24f419c833701c6237c45988cd12da20e40678947127e25142f085f30bea15bc4b4897512ca263425d84c90bb215fc260897d0cf623dc04482a700ea1f0c42d83eb00a60d5c3d9896090b7178441c85d90c9215bc42d898c976b0b2c0444bad894e1bca19cc96d0006008c0108959175a25845da8339088a043a5dfc56110a52eee00e80bf01612ede33785d8976b000c5dc8bb7019e17cc2fa896912ea25945da85e1107e2eea5dec79500e12eee4a3893f003e2ec4413883512fa215c42a86490f4e1ec43dc85d7130a260426284c10b561ae431a86390c4606dc2968071011209b43b94bb780062edc5dcc36b17512ede2f98975113a26225dac56f13192ece24d86e6975b11145d64bb18bb2192442b44458be611125d7c309075915be41885f312d215bc4ba4bad92b20d8c5d5c0031753008c010810e8423215c2b688548007033c00180d9097208425cec30f175108464b08959034208444ba8b9d07d610744c6865510f6215a28cc51909052e764b089591312251c4aa83d5060e0dd45ce8461065a0d4c44d82bf053208fc1804ba9878a0eb25d0c65f10ad2e761ea837508c92e6e17e846897132574213898c970f0f2c1d64b85861e0d5a5c1c7db1703168c4104b278e461bd2590c49d00e1237634085290c41000e00183eb12da04bc067897912d225544c488dd12c20f54590898d16822574201895910721772590c947003e22444b8c84d0c7e1904472c79900e123764b680cf035a014c4ba898d026f20c42b7405382fe014c000893d07e60fe409b80e311ca24ec46e49238faa21ba1dec4cf0bbd041620b8b40800725b40018105019e0cf44ac8839077a25f44bc8955123b1aec485c307105923f643d88af8c9e215a377c1ad10fa25d442b85f70c9217622eec30706ea0d5a2b7c5f70cf217621dec96d004a00842b783bd12a115be41c8517928e24fc00f897912d225544c4830706ee041c0fb8217065a0cc41ed83dd017e01c400e849d0f2e1afc37443bd8e5608e211ac6850bbd015e17e846a8007033c02b800301b208d44ac895103fe0fac4aa830706ee0d4a11ac95912a207fc11a897d106e145a11ac947003e25544bc830706ee041c0fb8331104e20cc196898d02e201544c2874516f1000e02b895103fe033c4b6856f000625b402b833b12a208d441a85dd12f908d6390895103fe04042ee823512fa0ef44be872103fe1c6c38b84c90f4e259439789850faa22ba2eec72103fe040437787230e5226144b285dd046b08d44b048f987ae01c22eec1a1035a25d42fe85ab0bba1ae433c88af91f626322eec877112621544c6400392da015c4a881ff019e000c2b7c9591072145e4aa8107860e0ddc1ac400380ae041c0bf80cf0676040400184b9835a11164ba821192d218dc4c4400392da25440ff8961000620d4418897d131a25e402a89850e8a08d202ac879000b1ec442a400392c225440ff80530002000c09b88e5115e232c11a8945127a00141088075041a25f2001c96112a207fc0018055046b251c49f801f046a25e44b489551312013c0fb83810bb90ef635d8978846b25e44aa81f70702095a02ac951128a24f4002821112fa083403a88c91156242c02a8053077a0e52108c73b12f10016222856e800725844b6895103fe251c49f805500a6251400f8005000624f415889550702145c11a80751192232c46688ab115e22cc47488ff11f224740d98267042225e40fb88fd04a6095c17e804f130a13743d484b90de523f63a3874512ca261444285950f5220022eec49b07aa1b9c415832c846b25544a88235170e259422285dc91eb1a0c2ef45dd927e007c4bc8969131207dc24d8b270dcd11163a38978846b25844aa84450bba08d44c04445888a25f2471c4af0de517764bc89890f062e2a222c4450add145e1588055128a000c49e82e3120a22ac46488f511fa01d41088267046b1eec37984a7095e)) (q (ReplayFast.packedGroup 6 0x27d2643c077132a0d3c6004c8590ee223444889f913ca16540d686a299072e544ec80cf10e221b41f587a7190631dc4f281ad11121bcc35184df0219320e0678c81867e278263fc1ad11121a7a626cc4d1842278463ecc7713c931ee42589f8972b1c84394872f13ee2e544fc4c7993da192c4f680cf0bc2170a63bc89117b531d632585c298e700640a68c3298e318b44f54c6f865e0ccc0fb838c98db033c19f4c1f90621762240c9fd090227ac03d80770c5a18dc34844818902307c4fe4c4d812e02541af836b13be27642fd8c45818a04b260fc9eb00f601dc31686370d292dce3d486f293b71b2c5b9484b910a16542f7869c8daf0ed43ba884c8903017c03186790d0619144f589f11062026404b807b132a252c4fa89df090222441ea846b07020e0c622884d0dae0c6c18e89d90f060c3418585f30a62007424a8c1e890327ac341805f00c619e43228c4d13b620c403d807900ee26544a58481108a212c3c185310dae20ac184830d061610c400e886f092a1fc4632c4cf09051b5e4ca894b105a2db435f86d7003a2eee05f8332890327ac341805f00c619e43228c4d1062026404a8079132a252c24085cb177620b45b686bb0d7e08c400e80bf01d216f436886d904aa0e341984bbb932a252c415830d06163194592801d08f21ba2240c9db00be018c33c86830c8a27ac4188079132a01844a58bbb0d7a20b4184830d0616319400e827d08f211f424086e30dd212ec3ef8c6383ee1d425ddc8310d0601ec03b806300be14c46328bbb02a60f2c6318865109931964ca894b10560c34185801d092a1ba424185c916492eee4ca894b105a2db435f8bba98c701e4030830907562db413f4c4d906201e403b899500c2017c4a58307105a2db435e86bf04fe007405f80f30162054c21383cb0755308604b809506be0d941b889e113b203bc2fd812a93b7017c03186790d0619144f589f11062026c04c888d18ca3134618882510420ed439087a70faa318c4fb89e513ea277c3a187450796279c4ed89e30bde0dbc37a86f31842082425381ad13c22764635c0ef17a5313602f80630cf21a0c626864498d317cc6244c67871203141c64c658cf227c4631888913c9314e629882c98c7018c341805f0cf21914446809b0132318c626882098c71a0c02f80630cf219144468099012e21ac23383d513bd318604d80991046211440f4c5f8f62214a62ec2090de9316e2ca869c98b31b0c3b54c5781de04aa62ac0611296074c0fd4c53802e00643664c5188fe11ec2814c4f904a31363c689f4988b1c8404d8099012e0f542358467070221ac4ed88231889302e04c809706be0dac6054c4b9096119a624c1ad0d3d311e170823a988b1cc44fc4c4381b2170a240c07b00c61dbc3b6861b090214b2620c2e10ffd30fe3d3881e987b1eac42949479106251a61dc1850d4130e65a289f6986f089438f4c35844a1c6a619c52f0c4130c6446884c91eb20c447a4c2f8d9a20b2616c7b90de530ae2ca87fc9853222c2ca8802984f12c437b4c258f721bd2611c0d91839307e4ec835f13b6307c19983b507aa0f2c42489e5071a278c0d6883911123086224869f07d60fcc32488711401307e4ca894b10560c2c1868307003a278424184a7099e27dc10486f6983b0fb419f4c1b83562d4e5a980748ebf1d7c3ae853b0a2530663dc8980982f06b43504c1583fe1bd25cac09b013222345ca4c138e821c5245fc8bf00b9304637989f691572e2441148a9915622a2607c9f7181b12c42e04c0b93c2302620e84688f8f01d43e388d1125a24ca1f1c25f04c6186430b8131026a14442868b4a87c30f8c03583e0980f073c1a58330980b226c601863f11f1300e42686411279300605680f697ff087c12c48f987b223e25fec5510a9a1b8a5fdc7d904461c5a5fcc37b06a92fde31d88e5109a18f447c4bf58a9214b25f9c86d10e210845b84b9389a22e4a5f8c55700e218f43d14bef8aa6127a5f6c55309452fae3ec882297c72f8c5f4c79916b12f9e35d86e697cb2f8c3ca8b5897c721341eb8b5897c301140874bdf8c42177c0558633029d2d663198b5897bb1f6c2d0882297b710744384bd98c121ae25ebc3d5065d2f56263871497a717ec2ed4bd1891e1b9a5e7c2f704b52efe10a82569773085c1ac4ba7899a1c7c5cdc7a710a92e4e3eb871497231dd43714b898f4e214a5c2c1ff0e3d2d76253871e931b100c029498187f221524b0c1ff06b1251e32a890f87f2215a222c2e10479000600080d912b22e14222440d80ea10344678931121d111600080d912b211144b08947003e25e44b4895513120c1c1ba83d5065e0cb406381f912bb18fc0384445888a25a44c4895d172125f61f9885692bb008c01084e292a31e54377c3db109914661ee83db1301145e3918b4489731af4416400192da033c4a3893f003e255425c895910720c1c00089610bba0dd420c841b06b2022428b897912d226241ea832f065a031c05f81f903e20074038822b0d8a132c2498518888707dc3a286bd0ef61b92000c95509722564183896d1072111400080cf004a008c01083710a2e25a44a8895d047a08e40878441088607fc377839717120d724aec72b0e6a25724b8c55f177d12e64aa8445128e007c25c897d12c225e44b4898907aa25c24c2c3811735015e1c080569303) (q (ReplayFast.packedGroup 6 0x15ba657c66910ad30d63638837186917ae06c85eb0b8932b60858109035a28bc0228aa49957134c2b98581103d32a6164827e92bb19044ae4ca78c7618f40384ca588b611441aa4ca380da01bc1ef4ca1833a10da64fc331065a05c40654c9d883603ac1ab4b7796ee326e01786e6993315442d64c9787da0cf25dac03f176932563ee8c91885221ba647c02b005e16f2646c29b07bd321e217868d10e132160cc85de919324e44644c8188f214ba28cc97b0a322932638c87510da105c4534c61884e0d7262dc2e1100531563ef886c98430c3c4164b9f8ed218822ccc5f90b312e563dc8c5c9403129c4fec0cf0bbd27de00c80ab186527d60fb825093db02bc0a749eb906a006426780f70bbd017e02f89fc93cf0e1c230405f98e2017a4f2c0ab0759017e02f89f493c716ec0924599906a2cea06fc88d0faa037a28ac31910590cae2f18c5a80bf017c4fe408b808a08e203bc04509c9018e022848509c90186369882c80bf022c4f784810136025c030859910ee212402f89f918c2323c39b8743111a226c4f889f713ce28044f285ef0c9e215c03b8c0d13d9017e28a89e313ce0cac500808b13de017c03189f10c862e7c39c89eb13ed0cae2cc8845011627bc240809b012e025402f894b132a018c19589f10c86126c28084a7172a27b45cbc64b0bca17025cac49b106213042ec85bd014a00743608b6d03a61ba24f1c59900c2022c4f784810136025c02f806313c60cac44889f10c8627942f78c911062308443a85d9190a0fac06789d901de32024f1c7f90b3227bc5ca851513e101de1f5807700be0fe41f989e113c620e418783ad02a202ac2ec4b9594021a643278c8d11491666030808b13de120404d809700be018c35c89f10c862e5c4fc8b95173e16644f34b9f813602545cf4b97813602646434b95972a27dc39c89e70136025c35c89f10b331664500864f10952e5604d80970d7227c42cc8a0113d71ec44c845998136025c35c89f1012a30e44f6864b0bca16644f3849b172e14024c8c88518f101ee25880798b2a1382030c99113d627e43d3808b0902026c04b809500f2017c03d806300c21dd442287830d721fcc3f889f10c8631545ca89e70e7214225cac88517293156442849b13ce2e565ca8c2a93d701e403d86bd0d761fc2030c99113f21e9c4f78061140231544f54c7b8cbe170262ac8790c6e31ea030c08b00c6017c04b809b09020cac32189f118aa01844fb882f13de325437187390dfe279c2ea8c90992b022c031805f012e026c240832b0c8627c462a806113ee20bc4f7894b132a126c24a89e7105a32442ea85d90dfe02b437281d30039324604b809b065627c44f6864b0b3101864c8808b0902026c04b807900be01ec03186ed0fea0184321832b911e1ae2030c07b132201e437687f50fe227e404589ef0902265431b89f100c2279c1958bc518c627b4592c64b10950cae37186e90ea207dc4ef406180c2252c4ca849b0dc61ba43a38c9103f616f4592832b16c1324e186882c992301ec031801b03a214b43b84c55929626542f285ef13da279c418849b105a1b8c3748b250e8e31524c8c7a7011627bc240809b012e26443e78a01191e31f44f84c8f91321ae263ec64f10f6214a4c8c78d0f4e27bc04d809913221cdc3ea8825140221dc44c8c7b93e231e6327885293231e343d3808b0902026c04c807900f627dc3fb888d104a1c843a189e713221bcc4f684a718c720c42ea4c4f8d7607dc39d86e698970fcc42a4c39906221b2607cc630dd1022e28a808a98170cfc5b4833c919b233403a49918f4e1f5461c48cb89621712455c7291689173e39b86e28a2b27f431b89ea811717844f7848100be018c4f886430c8a14542fd860713da279c325808b1402166642585c113f212c4446859913ee037e417886c811717ec4f6864b0c0e279c0808c8f18f621ec2f0864b00a6060c42982b91322022c30b86190b82158c05084b100ea27dc46785cf1262226c47089e5121e037a2e7c87b0b9e1cdc4fa45cf81360264455451593e2173c28a45998faa303a28ac9d913e2178424085151402166443b8889110a27944fc8c0b1196312c419883113c227b4626c64b1885312e63b886d10e227843d387d507d627dc37984a7067e177c06c89ec98231e3461848cb813602643908c4e8b33145450089d913e2120446589f90bc216644f685f91062279c2ef8c4d172a16542538c850d46139c43881ad02060fac4f28c771901232e28a8a0113b227c42f08481111a16644f685f91062279c2ef886d172a129c3d387d5182116663258c430d3e27840d6883318f914564ec89f10bc2193c28a85f913ce21ec04d8099012e212c34f885310ae27e40d687a707d6279444d8c4a8a2b27c44ec85e113da183c26e887b00a6193c42982b91322022c34f869d034625c403a88cb119224ec49c8921124e185c2e0853708e6166461e85148b9f033c2e78a0118f2323e32785e10bf6323a63cc5cf1402193c06785e118f2323e2e189ec99171e9c4104c7993b228042fc89e710f6322c63c8c8d913631ea645ca0113b221ec04d8099012e31a442589e513f2214c42b87a707d6312e625882099131ee44294c878f1a2082641c40310ad31e663489e48b9f17842408c790bf217ec2e789e713b231346428871190e20b464189f70d76) (ReplayFast.packedGroup 6 0x356603e80810d21355e020803d0bb535560cd80fc9aa715fc26d4d5187e6100c52d4d4f990629b461e8a6a9a9b1ea43ad4c9b805a326a6a5c595008a139a6a4c0830d2d351e016802b066135163658693861620b2347c693010a1a3a6a1c6c9105935066a085ef0bea284a6a0caa50be6283269fc4970a0134f624685009a771b1438a4d39861620b40ea832c812b0cbc19a830b03f9014604a80509a6f002c00683189a6b2b842f98a1497ef2fdc56385ed142534c600d81dd0a5a1dca4e4c1730b791206240862b13913406079835699730a443b64bf78bca17cc50849cf932617944d0449188f212444e74b9d9496179452349d7805a00ac19a49d3808200fc38f49cf8ed626e43d249cb8dd226c60e889b09393186c31789b900e12716198832f053e07f24e0c3ed06c2111a4deca5d06220c4c4a149b98ed60a5c3b949b5835a0db422649b1852607ea4d6c3ed06c22d8a4d4cb310d7a1274296876a934b22745fb401d930e00724d0c96f136126764b589ac9333258c4d4499592b626924c5c98b1341264e4bb899c92e7263c4cc495f930626524a1c967132524fe4ab893e9277253c49d493992fe24e249bc97b126d24c64a98930925b257c496492192e6248221ac8370869244e2088b9c8113252c04448ff9296244a478c94911fd00ee014803a806325040184099803e23c2046c2bd013101460148050809b00a4026404f8052013a023c08d008d01260468048808f00cc023404980660122044c9430111005600a80888027004c04440118022022200ec9cf003926c64dc801c935b26d400e49a9935a00724d2c9a5003926864e9801c933b270400e499993ae00724cac9cb0039264e4d8801c927f268400e493b9332007249cc9c9003924de4e2801c9263267400e492d93520072490c9bd0039244e4ca801c91ff264c00e407f80fe007203ec07d00390106020801c807f00fc00e403b80760072018c031003923c649f801c8103020400e403d807a007202ec91300b901d64968074918b24c446248b1926222c2004c937001123be49b88f091bf24dc46f48d7926e235a45ec9371179236e49d892091a324ec47f48cf927623ba463c93911b501d64688074918b233c03a405d918e0172461c8c300b922c6462805c801322c400449f98e4627e44c387210e5628dc0fb8729155a126c37386bf139e1b0400e80bf10560ccc0ba86eb0546155c0384cb586d62d925bec02f16f92da601a8b68966b00dc59a4cab808232aa629c0af18a527ae00a89ea98d322246344bf380822fca5f2c89b17c9327635e8d008a331e3428c4c078622301a60cc87d183132663d48516924720bc4914435862210d25fdc83719692e1e1be8c9c96eb0c245c3491d906e247225ec6c717f50ba60208b7481c300d407042e781220b9a172c09105c90b8e04882e8835f023c0d741b3811e06ca0d8c08f036102d601180b483cb02441714025804a0792071c03501c5083e01b820e842700dc1094489807212f2013c0270911165e0498596808f0084023459b8126166a024c0210091026604c8d3098ef0e0465c409b813632625e2c04117892fbe0178bee980320cc63b4bed805e2fb25d2c03d180116ce41a8ba489b7010426d44d38082134a26bc04109ad136602084d889ab010426a4051807601422d8c09b0b6516b604d85ac8b5f026c2d84305813616ba064c02b0191032e01580ca819b00ac066430181320c0217fc09905fd06fe04c8304812f025c0df41c5812e0712026c03b0099071e04b81c6809f00ec02741c1812e07025b8c04116e103de01e80f681f300f407c40fd807a03f207dc03d01f508be01f822e845300fc11440ff807a03fa24fc02f093d0c0e04c83028387025c0e1422d807e08b2118c03f046108ae01f822a894700bc25144a1805e1282252c02f094907f601681fc83f700b40fd4cc3812e330a640c547190134ce2f68c429a630a441814d2f8d7a1e143724d2d82ea191c03783e89a57012c0954d298f562152693c5290ee13496268871e9a4707cc0384d21896231ea68fc5290ed5347640e85771049346e1f588549a331b0c38f4d178bbe2aca68ac4770e35344e025812c972720d45c94d118cbe214a3d9c8350f65343e3c68ac09a1b31e455a4d0b906a20b2684c1f50dc9341e12e875c9a0b123c2414d0389321baa680c7850ed6151c3714cff832e0eb267ec77f0f0201c267dc7750ffd33e613983aa9193232403a4cf7852e09fa67ac67d10e533ce2a986e899e320c433c887099df06843514ced89ce13a4237848899d70ae415b833c99d307441d54ce78c9e30f265dccbb070229124fec9fd0681339632485de91830b8c02e88c1120d338e15682ab0679338613c83aa922f24ec48b4cdf8096048a66ec1d903ae0eaa66dc82b0d7a1b0413f83aa99b3129c38a4cd781b2283a66ac2930755334e3ef887499a31e9c43a4ccf858a0eca666c20b0de9332e13d83aa9993123c37149e5862e2792663c4c10ba933163418874997f129c65f4cc38316058c0e04cc1968a2a8265fc5870a0132f6293848299772ae45228cb983ee2f3265bc4990dc52f061d983ab02ce2d5a3cec79117811e6e3cd806f0f3932d610f83549967100c1cb4cb1967a21541f98a5a886b08941ae443380da01ac3cf435b886a020c219435386b620a41a9456f906e)))) (q (q (ReplayFast.packedGroup 6 0x3b3e75a800f001a002c3248cb5003a250400f80931d9b069434f4ecb85b233ac3ff4ec9801e0034005898a9d23003c006800b1d223b1e4ca8307127d3b163258e7e9d87086c20c83529d23003c006800b066e3a441af83651332255c4eb8e8313153a46007800d00163a4406d80d11342253c4ce85fb191d3a467488ec192ee3afe4b58ebd801e0034005863713153a46594833f06820fac007800d001632d400e88851d6a326c414882b005e00b44bd86e70dd21dd474889670b2a1ff43d3886f131e214434e4e91801e003400587390e8e3a4449c4c9b90561c8464d4ebb929e17ec4d04b29801e0034005882b005e00b44c58b2912f53ae62ff85d89d6f0e0c4eb4e93801e003400583651d253ad6007800d001600bc01585e10b7a2672759c2790ed93ac61fc833c996b003c006800b105600bc016898b12f61e3437443459052003c006800b10da21bc0ce83eb068a3ab420f895b0706022449d868b196a25ba757c1a90d45326e64d897a9d5b105c20e8d369d5706740cb83ae9d5319f45b54ea78332048a752c67f01113a8e0d084489d43003c006800b0c5a18dc490864f12ed3a7e3ee87db01113a7638a8e9b8e361f641144e63905219e473149c185c2270274cc4b116e53a5e0968129031a070a74ac77d0ed5389e2828e270a113a4e4ca830712ad3a4610489309d1f0d3438f4e8d832a1882745c1a10d3d3a263f08d5e9d0f06542184e8592ae0c244964e83801a002c1ea83c506313a060c881c29cff222c1954e7d8f0e1e140384e7b80da01ac3d14e79896239de39686f68bd712c42f54e75896a12dc4564e7387b60f740384b7f909a0f6c1ee8b7e9ce30f344ae4e6f88ee136a158c3ad052a0eca132c2b1039a0992736cbaf07620b1c67b4e6b83ee1b92734c2e10e622002733c427075539960fb87870f0a0cb4198817100e127c64f880130022264a731cbf30ba939861c18bcc9cbf20c434587e910e9397644b8cf09cb7064c07b4e59867e0ad41a044a989521712590c5bd02ea2c825bdcd7316f5357e4158d5e9caf004c00a803c9cab1f3438b4e53893a173a728c0a50191393e17d882091a718dc3118adc8cd7234c3354e4d88fa15e42694927924e165a721c63d1c85392e33d86771ba139262028e478f6e2152472c79711c90f661ec8e458d7a1e0c016802f0dd1390e6e183d7194d390601c80350b890f6648d83d91349383e35d8e0e9c7f17a42e04e3d8ad2139a59dc5fd1675384e2f88e129c2b0c4470a4e3b919e1cd40128d6e856f0abc15b823a9c730db40d6844a9c6f293c51e840300a938d610186f49c6711e42a384a09c031ce47004e3189621382679c8bd1185164e35e8cf31c6115062c985410ff938c635e86e90dca20243a18b31093d38be35d87509c5b0ab411d4e1b9c3606c2715c49b0b79024e049858c9c5321143b54e278ae616ba712c0510259388e3bd86e29c431ba44d8877098d720e46354e1f8e6e1aec3c686e48b2316443bb87fc9c3b0c44365882c96bb07fc5ae41af835e386e46288ea9c33089c38f4e17819e042a70ac22106a9384e0228db989ce36e42744e11807200cc6c489ae9c1f1ce43d94e0d8f061ba2705c7b71b19382620384051665381e0c886969c0b15142d64e03835a11224efc9df00220054009893e9c031aec4a24dff82de04b26fec37d02ff03bc41c8356827305fc05081389bf7060c0bd810c9bf3004c498402380460084000810a9bef126c3754db1907236c26fac17b0d3d37ce2b585c09bb719646ed4df194a61ec45274def94a21eac5294be997d221326f6c4a709c137ae39e87b29bd31ee45724de795ce1eac5724de58d7a1b926f1c1d704f9378654f83ed14e1377e41b80ef0c0213242ed4ddd844a13446e84d7f867e33ac6bf80e09b5f20e46d74ddb92e21a726eccaf10f562bba6ebca990f562a6a6eac6cb04e21db26e9c19108cd374600a8011007d373e022823a9b8f1aec3bd8dc69b9b1af43c386e89b9701142744dc98d76371e39b86e49b8b2bbc61e8af09b0b18c43198d849b872d0c4264dc18f562cf26dfcae30f622b9a6dec7b1167936ee4be8a409b7311bc2444b2d90722cb26dbc5950f561ff26dac735154d36ce0d6810c9b6317ec6d7c0ef0bb136b61038203115936ae2c7869c9b531b9c37182a103f5369e3c6881a9b4b2ff42d64da385c2111a6d0c0ef06ad367e11e823b0396084a6cec2e1136936666cc895c9b372bfc2ca8aaa9b331e6435e884d053e0a54374876d0ee212542be8bf487c70f8c1ca4d9788062d8a6cac403067d364e2c084d29b231cc41708c289b1f12542414d8d85ae20026c5c407080a2d4a5a5c82b06ad04d609a8b4a9b1316542734d878c8218fc6c2cb4311f221326c1cae11592192c56b49ef93de00540088013124136061f1875c9aff237c4664d7d9492192c5234adf94820dbc5104ad594420da451e4ac595be2b1456a865f158d2b16327865515892b7e5758ad30c962b7a6bdc26d0edd35e6345868d002935de6ab847f0bb535d613d8bc08b1b164c2c68b529ae7031c1e9832e9ae335c45118373140d35c61b58369140535be1b98045047935b60c881c09ad71e74038849d0dd135a616482cd03c1359e111871e9acb09ec67e876c9ac733f43b54d61810e15ec6afc773137209f26aec73d0e29356e2bf857b0905) (q (ReplayFast.packedGroup 6 0x25042268447003e05ec5a44957801e0034005894f1262323c61d896300ca007417087ff0f52257c722898a80cf0ed4199893e80cb003c006800b005e00b403286e90f1a262a032c6bd130630ec4b186ed001e0034005894f0052000c015802d12ae0cc41998379127601944c787b918963b4a032c827001e003400588e100ca256c446898a80cb0ed44b1802900ce01941f58427085a10bc22483e5011206b4754897692b7209c0148003001a21bc4388e9f0fba066c115835c92a722544a9494f801e0034005894f127d254e20e886e929f00a4001802b005a0ddc19842b58f1a351a155c2b50556111a4a5c37706a9146635e8e0c8053000c4a5802b001e0034005802d12ae00a44c3897b0666253c4a98d470a32262a4a7c00f001a002c4bd8029130e3b544ad802d13161e346e489d7127100a64a78977001e00340058c3b12c6221c76a895b00523b444ab8003005600b41988333076a0cfc22382e112a60e1449d80d9134217dc4b5494f9876258c4438ed51da2255c001802b005a0cc419983b5088e112417081ad12a60e144a74343819e07fc1a14ed5801e003400589571876258c4ad83ed1da724b44c58003005600b4760c3cb066500a64ab8c3b12c6256c001802b001e0034005802d00520fb449683330796262a752c67d1d4900a676880291876258c4448ec09da330ec4b1836512b500a64ad833f019e255c61d8963000600ac014800f001a002c0168333076a11240d08125127606b47604ecf85c23b2e2ca88009d930a1c2234ec79106193c4874ebf8e7e1c5a75ec279076533ce67980469d7715a43794ea3819e3a8c0924eb984f210a41d94eb78cce12b42e04eb587f20152750c64b1a653a4616483b29beb08a438f4d898f7e2322647c02f005a1c843958c8e8817102c6bfc0d5067d351e017802d0e8a1baa486c64f10ae18641f5812f075922c6458890c889f0cc42278332996b195c6fa4c9b8bbe17e426a4c8f97ce25fa61dc00f001a002c4b7c98b12de24fa4ebc20911c20cf24b7c003005600b44b3c3d506652386001835f1a8e255a220cc5d12610d161df83aa835f17ec07b4003801e00340058cb5003a000c4428ec0803f25244a0801f035606942c640e185860c02034c64910e9000e007800d00163b1c75f800f001a002c4eb8345067e252c4148ec900d211044cc80cf191e26842ef8859131e03840bc85d90bc2129c4b7833d193632d400e8977000606bc08188e10f6225fc2648d8912cd21664488bf281c301a4007800d0016275c1a2833f019e20a464789a10bb2178465a801d1afe253c42c860112ee259c001859518760382001c7b5000535fe0808ebf00d2003c006800b13ae0d1419f80cf1052323c4d085d90bc2177c7648cb5003a25dc47087b112fe13244b386110b2a3a8435048e1868a2152070c069001e003400589d7068a0cfc0678829191e26842ec8e91193632d400e89491282253c0708d7f10b21804470897712ce23142ca8e8399c620020d7c94f001a003c0058999129225040158029034206bc0918205070e254a647c00d001e002c22089991d920cdc74189d7068a0cfc06c894f1d6e24fa4b7c96f12d6003c006800b1d9232d400e8c8f1d7a18b42f0897712423b4c351864b0b2a26842fc894292df003c006800b1d9232d400e899d191e3af43168977124206a44a786070bf6259c4b78ead8c960caa220c4411d813a16225815f088d2ca6447886c90b320a475c444190b210f4007800d0016275c1a2833f019e0cf40348cb5003a20a44a0801f088216544a18b291d0a024c06e80d51342253c749c6010bb13a161a2800f001a002c4eb81ab08920ee47424b2983fe019c014802d054e0814106830312a625fc3a08254888311044b54859868a003c006800b13ae32d400e82df1da2111a220ceb51d92003c006800b191e18b449086a30d3a06b43258eba868b01a4007800d00163b2464d8cb5003a20a41f58345131e21c443a8891111e1e9c4b189771d6a11041a2898f1d9201a441483eb10e2223c4bb8eb51122258c007800d001632d400e859512862674647862d0bf2181c490896f1276192c63f4441900211043514345801e00340058403125a0c2449f40699652003c006800b0c9232d400e8345131e30f44af8ec900d21e0c4bd4069801e00340058649196a00741a2898f187a257c19b8ec910562134741806912c61dac1fc87a710b10d164eb882b005e00b41a287750dd225ea034c00f00d215ec30d852c9a6f224442649d7866e3b24007800d00160d7c749899912ae3a0c4eb4345801e00340058337193632d400e89491282007c5948ed507d621ac19f834512c634dc76587ff1006112c223856102f2057c76888c9012623a475681b09a6f0cdc435834512c600a4016800f001a002c1f5833d03fe0b4c65a801d05c2254c12882df19c60cfc0ce8649066e3ab44a783851a6e10a4044867d0d1625dc4e7869f0d3a06ac7674ead8c92003c006800b1d6a036463f89a10cf225da1a2cec91d5a3a0c1a289d69dab2ca4007800d0016192419b8c9b196a0074414886f0f4e1ffc3fe82d31d7e25dc75a8ed71db226647458ed49db3003c006800b19c632d400e82df1d9d3b5676a8ec89daf3b24007800d00163b4c0d081ab13323b5674184669da73ad434f4ed1801e003400583b71d09) (ReplayFast.packedGroup 6 0x42a786c837105939be2838e6f0a113c2e2088f0902ca2d02784c375065d3c1e17e881c9ce71cec7394f0587963c0e18483aa92ff20bc4bf4f0190f2214a77fca5915122e545414efd86b201941ab4efb82e62fbc77cc01901953bde13d87709ddf0cc419681711ddd3bd6184832d1de70f1c1e480709de30c2c3608331065a1b9437381710aaa3bbe1518070926b22dc49a4eed862a0c5c4ca42ad855a391a775c829075a0ecc0ba829500e13ba6167843b010a1fca773c6c10dd13b962ab817500e13b8e31e8c05127a3b861e6884c9dbf1ddc286875a9dbb17dc2ea4edb843a1c5a76cc89112ca3b544f0868d1daf10844384ed591221fac769c41f10dd27864f08013002200544ca4ed18d7e1b044ca4ea5953a21f45844e9f953a2a1c64b8a6e9cfb0c3436188290616274c18383091abe152c23c847d0e2a1c7c1148c4f1ce71cfc3d24e71818a0cba5c2c403167a0cf43d38b8493b327640098015002224ea732c7a914a1395e5108a4f147a2904725c9ad147d390e5b18aca9c0713ec5f74b7f85be2d4a001c00316fd37b60018e7096f7000c5bd4ddd800639ca6e8c0031c95370e0018e5691cb000c4724d99800639f26c3c0031b8536160018d869aef000c7324b2180062c825f4c00317d135d60018d849ad7000c6ee4d65800637426b1c0031ad535660018d989aaf000c6b24d23800635d203fc00300fd33f60018d628903000c240407d800601f201ec003007902060018080807f000c01f4ca78006355a020c0030081274e00189d2993f000c6bb495d800625723cec0030f3930160018ca69783000c5e04c03800633f25f8c003193d2f960018c0297c7000c5f8493d800624f25e6c00318092de60018be2934b000c4d248f9800623e25acc00317c92d5e0018b589687000c5bc4071800601c247fc00316ad16360018b4282b305d40b483ae8133000c04c88ff12ba1e6449b4099800620a401e804102b2007431b8993013226842ef84bb0c92212c4a140998006056400e8637132622145e680810c7e16bc316892111fe2574141803d008200ec01888f1013216fc3258d5918ea212c34f869d128606840bc8ea91a3224ec0d681a9188626642c68995061e30044968e4912e53466303812498ff151c2964c3b85360c0a5e9c2d304a9220e1b88e028303059c0a74159800618dc4c988ff180a266401888f10132257431682831242220c6018c3110ee25cc3278bcd0c32185c42b8ddb0d3a1a7c0c0853707f605645a948838006020431688ff12ba18dc4c98c05133220a403e803d00820f344968bd312e61a5444183f30bbe30ea5e9c003010218fc316852d105623fc4ae82950ee2257c1e6892d076a18dc4c98c05133220a401e80411a32177c6ab8bd30c92178463f893a9a33000c4908993105200c4478809913423564325802f07d60f8a5edc28105492f360018bda931b000c01f803d1bda21dc448889d12e6264c68c898d060e0d4c1ac83eb107230ea4c6c0031a3237b4448897310ee3a7c00e83d500fe26545e6892d1c8626346728d231d493aa60b986430b7616dc2804d2392e6348c3b687a71679348e0018973003a01fc04088ff10561af4361832f161e24e43fa81730f621dbc62e85491a4624c2672c29304f926360018ded10ee224444e899512e62f3449683d51a32264c01e8041065a20a44c68c8319ca2682752cdc112bd2f3668c8ded112225cc44e899310ee3a7c00e83d506122f341978003061201f447f81731d52257c75283eb00a621544d087b112721b0c6854ea580060c245ba83ab1d4a0542754c00311fe1eac61e88550c9e0fac49083ab1d4b0a4c5ac4d199bda22744c9889112e621dc74f801d07aa0e0c1ba8455132a3464496800306122dd443b807d11fe3a940b4815107562d6414983329a33000c01f80410806263459e805513421e9c3d58939106a34644af4ea5800601f40b980cb0c5a24840a8864f16ea320c4964e0d818a26726f6c00307aa23fc6f68e0d10993a7e1ea889b1d3e1e544264e9f800623fc4ae899c9c8b05bc0e049f5870227d2721c00311fe37b4706c8e5126d37b6320899c9a8f1b0c41b871e991f1b0c417871e9877014c4d04bdb8bc2273c4148d56969320d438f498f8006263a4ebc6550d3915a62e285690b85263e44e8e42930f0dec1a9497b81b20422001c00312f5260e36187e31d6525fe3ef886e92ef2234437496f832603e24b5c65f1879258e39f856e92c312c432585c092b713542ef495783fe033c1ae494f81ea0d724a4c27d0ed925066f685d491c30fac43a42b5819e258204bc65f0b850226213886e805f2234438402d90662f6a015c7d10ed500a62c1876a803f05ec0be8856801f21d44048870801b0df4077885a8017109c43a4003801e0034005898b001e0034005801f005e00b40018987056a1e343748dc90056209c001898710ee00a4444887d12ee263c754895b085a10bc044400390ee00a4001800f001a002c4438879110a26644c789771066300420e8ea50cfe19e443782cd06aa0d741be80f880cf025c35c4065859608aa015c96f1331007e00f897f0d7600a441b80031059007e007800d0016253c49888e1191e000c017802b005a1bb461d896300ca007417089570eea1ba437586bd0ea2260c26e87a90eee1de440086f30dea157410380671292))) (q (ReplayFast.packedGroup 6 0x33e2823c88f19e141161bb83071ddd40e681c8a0b06ca281a81cc37106d6296a5f2cbe52072410e42690418c7e377281fc2a1207b155c3cf503b91160b8471c50398f2637726c9c7171b261c6a81bc7db002509de13b8012a06b0fcc47e50338e3e1c5c39c84d2a0631fac437502f876206540a8502d87860f04038502b879e0f340384bb38e8e2eca814c50d16a5409e6f68be4a04b0cb463383329dc722647714ec98cbe3c523e3c85504221f1a145c28b1d91408e1b082011d613b960a88071032a0f3413783aa95ab0d7c1988ad480bf017c7724eeb80be3baa777c05f1ddd3bd602f8ef49dc7017c7714ef180be3bc242cc05f10b1263e02f898e8007017c0014ded80be37b26eec05f1bb9374602f8dd091cb017c4724d9980be36626c3c05f1b0d361602f8d8487b3017c1ec4e6380be398a6bbc05f1aed2c8602f8b2097d3017c5f44d7580be35d26b5c05f1ad5358e02f8d629ab3017c6ac4d5780be355a691c05f1a4533f602f8cfc8027017c009401180be004200ac05f002935e602f8d7892bb017c4ae479d80be1e72602c05f18092f0602f8bc09807017c6014be580be2f925f1c05f17c524f602f893c979b017c5e64b7980be2de24d2c05f13492fce02f8bf291f3017c47c4b5980be2d625abc05f16ad2df602f8b7c85d3017c1744b4380be2d0a026c05f0099013e02f804e96e3017c5b8407180be01c247fc05f11fd163602f858ca0431cf43eb901f898e1c6280ec05f1aca004400a801300821c6262bc37f18ad406e3be876ea033017c317862b00e1405e2fd85bc919717a44654b7b86f203145bd5015861e20c409b86790bee03cc07a88750baa16046e18fef05920ecc0b381509b430dfc6d0501380be3774426901185420cca807c86f1efe0d72806c05f12ba1e82805c05f03ee39ac37385551ddd402658383f91535401e4138fd4860b1ae42a783049de7017c7794b7b80be39c41988b7b200b0a7c0ba83e4a0070a8c1508334a003017c2c6876c9fff17542ef860101ed3ff602f83cd16ad37e602f80151bf13fee02f8ddd0f1a32da7c1c05f106e0d6438d8f830e2d3fe62be8ff78c4223d47fac1691f353fce2ec8ff1814a03da7f7c42907560b2443a4cff833a33fa2c5c4af0b16139a7f6c82910561c6c69d8feb859a08a27f4c05f0c6a18e40384fe795923f963258c689fc731a450a4fe18ee21dac164827c9fbf017c0098011002a24b27edc76b1fb61dba7eec82710ce1daa605c3ed06ca302a7edc6cb1fb30b1c13e4fd780be18c43198ddd1b0d3f5602f849b0dc61b9c4e48557054201c273bc2091ced3f4e2bc847d0a593f4600d852704fd24063a089009f9f03cc1ae4d6983d635a27e6c317062a24fa7e5c4d31f93006407c4fc78fd621d27cdc1931f353f1639b87169f871ce438b4fc1828a0ec27dfc2730ed93ef626285d49f771ee45284fb9885e10b44ef4fb78fb621b27dac2ef10413ece078807c9f6306640584e058ae238127d7c0e500f92fe610d8bf89f5b086412b4fab844e1c5a7d4c29f07553e9e42b88530c2e0ae42b387c69f4b088c0f04fa38a9214ba7d0c19908613e7e3108169029d3e7603586469f3702ac0a74f9980be21c47c1886c9b87017c0088dc29f2f0b1c3b94e6594a639945274f958ae215142d74f9384360d520e2c1c3038a05ac02581289f1b10b47c64f918d163e3e3f2886c9f1b1f9c4374f8b859e1fc27c4c05f00260054008898a9f0f136c7c2c5050a0e15342514f8383322dc27c0c04b04b53dfe1668d649e4b03d42ec4d6580be3592680c3631e49327e4138c9e8fdf0c4c680471d80be059403847198e3a1c623f6c7ed010e1fba7bec72b18b939d601c8e748b271dec2c94dad806e36b2248c47b092134c64158d309ca71e3c7294e69910e39a26b0c5831ac135be39a8d6e92cb20c44b24d678d8e359a680c8391a013bde3658ef6991f1f7c6474ec386f63b0a733c30f1ccd363e35f8d8e9bc70b146f14f358af23cd2672c1d119c9396e0558e5a9ef714142b985089ef3017c0098011002a24e24ccc05f0026004400a899897ab2f547bb496f815625ba7bbc05f0022005400989d2976b017c5da4d65802635927bac1fb0dd13dce41c882c9ee320cc1aa4f6f86ea10741aa4f6d88060cf24bdc1ad12f53dae3a28e6a9ed30c544164f67834a306a7b2c30909713d8e419830f084e0d527b0c5e318193d7e2f18f5d8caa30327adc307107203bc1bc83589eb3005c0644db78cb21ed478047338e6636da7abc83110593d560628f53870a0cc2597c4d3165d3d460fb8f4f87020cb27a6c82f10593d2e0ec82289e93179463a48b183a207f21ddc8b107753d1e13d876c9e8b03141994f43819e23d27a0c21706a93cfe1c28607018a344a79ec017039e2fc249ac0d502191f2e49a87ca9e7710745fc4f398032032279bc53f0d453cd623e84d4984320e46104491892a1242799c7f50ed92dfe16c8b7e9e63075c1d94df386f62fea2b6c56d1be53cbe0f883329e5b1ccc222c04506da11125c8c48517213cae06583329e53157c2b687fc9e4f21f44be4b2b8e762caa792c3f916c93c8e3d589809e430cc40528bf09e3f11fc26a4f1d88fe136a78dc35d048e0d5a78cc14d07613c5e415882706f60d5a78ac5e918193c4e23d84a08e3b209c38e4f118caa212a787c373008a) (q (ReplayFast.packedGroup 6 0x458c31051b38b060052693c27100261b2c693515b860e456a8d8c199032a01f418980b09fbb3754436882710523f74898861f08623e84058807ca35f29bc57d8b63147146b6824832ea1270b3c8495125a35244942eb8c81033246ae043843aa353175c7cd8620a34f0c441898080a34b2ba42f28ad0a34722543ed8e4ea343467c64080112325467e0428195190218828cecab9233718b4579519990f221f454d51979bba14528cac019232718848c8c169032a053a8c7c76d10ce12e28c6cef30665462e1678d7b1fb546261878493105a0d2477a5187a0922eee1868bbaa2db2ac451d8afd15a645b450f5185955628d457b8acd22da28628c1cb0114de2bec5ca8a38a303113c52a513ba2f644ea77fca811dfe28928bfc7f31eed45f62f48aa0a2f72c2443c8b049bdf37bc52b51798a8e11e424f51558bb245548925177969e2c128bac4530ea1390e5308e43145945ce8248332a2e302f4058516f90ae2b0a8b6c4b100ed44661ad83eb0cde3d6c8a588a3104225341bb9118929b0c1c79083588047008c4a6516b957a2acc5508abb19322afa8b4c125068e04b28b3c08708614596092838e9cf3082473c5163990211e40405161860e0cc28afc5f722ad3eee7dd8a4ea2bb0fac89d515b86ea27128acc681107200540088ca6a2af20e42ec85d51b86455607984cb0081454e277915188ee134a8a7cb010f722bea8a6c385065d452e27c854d0b594526008801ca28f00540088936a28b08245a75143a12a21e443d8ae6a2830c1c5eb512b814e44aa89fcb09160a21fc574513d80da01bc1f2513b90ae2c2289cc2e1152944de13a81e0a26b10a42158012a267215c42a910b0f624432898c2cf058e1db2897c42f085a004a896c311223e031c0f68070a25705940a75129a22a2c22893c82d03c220cc117512590721752891cb05160228e45378afb22431ea47be505b9066107482d511fa09244761ba832ca2372c245808c2515f544665828ae914722a7481d8a1ca22f445442b445388aa114c410511590f62ba2889c3831ce1444657787b915d9443e5848ad10caa2ba2882d1051591443657186551595442e5838acf0caa2b9a884c3bf078a2952883c6c703da20b438281e0a20b19545705103907620b2880c32d06660e1406550ff8d8e20b287ecb0515a22abc57d8c99160143ee5478a9b15162a5c64c8a98a1f3293c5238a5314a2326452150f790be20b287acb05110a2ba247bc82f11ed43ce1e78070a1e3153424f50ef906a176a876c0710a4633f27e0cef31f8143ae0c980ab01fd43a63a18944a1cf07dc1c08334934b18f44d250e58d76176c2ec857f1e3d438e0d1869f030a0432870c2070f7a1bd25ecc89f037a17fc1c190e108d6015c17a82fb21c61ae45ec85a900a201c40b9812ca1c719ec33b908ea1c30e0c2ff81bd113e41241e885a90d72017c33d8677211e0bd4234908d1041423e009908ea1bf10642344ec186123b02829d05306654376410881b057a0a443a282fea09b01c4824904c9f5b07a47d650db8aa641225ecc5ab17b143663a2900aa1af180c85b50d5905a0c2c1868040a1a720ac198509d8d76086484e50d18d76434282ec6bb01ee417400b90d18e2a1c7c39d8228a19f0c3418590a497231ff45c884e0a19b431c062855312ba3774865c1f30669432663185d909a203b46e14cf3835606b467950c7818a405a862c71f0e321aec3a950c38d761cec38b4135826204d26d1c88706de368a860c2cb045142ee34690baa17f16642d9868d0d16370a85ec88d17c942ee3458d64a1730c4c1888098a16f1aec39c8fd4a16b165473450b3832e0c3c1d98cff052a09fa6a5ca1d160a352c57450918d1a1a2c8598227212220ac18890a50e3d4246113835d2122174c6b350b3862600441138fcea1630c4403e4cf181de17fc2eb8cf1187210bc5b849778fba25da7dec5f91f7942be10d835ca15b10b42178014819316f44e480c8a1571d042618b3ea15319f459450a1a1161a3485050a7802a132c82b501f8fd2407a75fc7d51d7d42962678040a14703d482e50a1a1161a2c0085091929e0d747e7905d20ca426c01e494f885e253a846d08d2121427e7bf871a96571aec595509d8e761c6a843c4d108361064843509b899e1c7a84bc21f06f61cfc84b50998b6603cc83250979f0637ca84acb07110a2baa849c2c1104142460ce8583059e423e008801512e542362c1819d059e004a145c28b05b608f2845c0f30bbd422620d8bb5060e0dd420c8dc306b1421e0099078a10b1f8c3f08dc2a107208c40d829d05fd420634680f50e22177a83fc7d5112a21ca83ec52b1fc1341e68383aaa0f70c1c1bb8bfaa0f3133c2688011008141de00a80110026268283ac30706ee412a37dd01d1eee1bec2ef507391122662838ca8f11122b1a67ac2271aca1fa467a506f813e038a836c3b9012541ae1e981c0a0d305cc06550678fca21d27c9c30706ee3e4a832c6c70d8a00f25f8cbf1019601ac0fe408b86e6022a5eac717044e2f52831c299060141862b984d2a0bf07c4198505d8fd21fac6e1505b914e21b282cc0510c1604a282bcd790bbd41563e982f3103d414e186830b12e5414615f83009b131f046c4504f992a21bc3ed8dc2a09b0304197504b843e20dc1ac4817902e203c152504987a60f440384cf9879a) (ReplayFast.packedGroup 6 0x47445ab8627079a2fa44068877002a0e842d89169114a116415283a90c42192488c5169a39a218c2c243a1873a0f848d9919f233a1b7c8e88b57079a203400a8be910ee18cc3138495091e11ec23b847900320fac24287210e8a1cdc5ac8c310742014421c81c30d02462430580cd22d246d456151d1873a467440cc4951581203616382c105490e8631083a907420a9440c880ca36711ec23c877122622cc41d48621033a46ca8e7c8350ba9473621486870029472e1878f0ca12709cc3b8480d902e0a94849880d2393161400a51c3885210ac00a8687237f1f6c2c251bd959a1954572519f833a467a8dbc835105a0c5c18a8ca6a36b2c5442b918523272e64886518f8d063f745b88c38a3032ba44448a9c873b0f841ce91810b76154c36f8d27231b18b452a5181a3360e728acc7cf0ed93f763418c629a4f0c248c6439d9c060f845f68bef0da21b7c27787390e8e1d0c1ce8fdd1a4d3f5e89882730eda1dc429487f49a4f2fb42a98fd72262460469391590a521dc41d48620a2b344c43fa876d074a12e441d85d7227706646e14d27884a10440df8d270c8e051431085291f113f5e84a84fd87d6468221dcb57079a2fa21cecbed17de1d0c3a387390dbe1b441f085530e4210a420b81bf087613f4314807104e60e748c744fd8852105c0df913b09fa349e5ab8ffd04e60a9227ec42b0852191c0a286210a5244d4227c01113390e761d2839d054910ee21391c287c3467436883e1226210ec00d893b1ac2067400a443b9c0613f41f0919d0da244c47eb86232032113c0ce84810876349c2c191590d2d3f5e27e83e1233a1b448988bef0e721d0c8c08fdd1fad460630d876b0b061fd2701c5b51c05113e27e83e1233a1b4489886df1fae16ec316918106b610ec52a8fb91052113a7ebc6df0da2154c5f78e0309de1ce43a18fd7087606642eb8a4510763ee27ebcfd71489425643b912916f242527ebc307223e46444528fd689fb0f848ce86d109fa44ee30d886b0ed513f627e86231fbb189c5604fa1865a0cd418680ca89fb0f8449d84fd0c5a29541f0893b09fa406431685bb233a126c36891310aa626f47d0913b0ea2468c21888a71f72219c7ee513ba33a1b441f089bd22621b7c3e7876b0eda14a414a914b06660cd441484531f7210c27d0c9bd105e1cec3ef8d4521aa37d227ec3e1233a1b4436f855317de380c27e87390e8e1d0c89d8fa0a2eb004c4ce4fa1a262154c8ba8fa10842470432381690c4214a44ef4fa187d60e242188fa1031e04ac8de5175906620b41888313133944ee1f5913b137a20b46a2830d127224c44ca915d86d22d8a89dc82910be46447ebcfd70c8d3ee64168d45061a01f24dec833121524ee00c852b23250f864de919d1276125400d83e1033a1b7c2a98fb915822d5c3138697010e10dc1408b7911f211641524fb9937a467449d848f07c2067432486df0aa60fac340866f002a452c16382c11f722d5c8da82a5083221248499119212b466484a511990ae2ac4575884b160d3ee652a919d127612542a983e10cde191c0ba8173033a1a0400a82c1059e452c5da8fb9137a123c36f9191066a20a488c838122e93ee64de919d1276125423b83e10dbe1b442a98fb9227629128a9cb79237d44ee0ce891d06b6458421d90490d2e0b1c16082a5225f18a40384fb9833a20d43408bb5002a0b3c38f49bda33a24ec24a801b00320f84368886510d21a1c41690ad0632000c560493b92763ee4311862d22520f84324915c92773ee480c862d0b6a16ec317919d0936188c1f0819d0da2154c341886b10d21a1c4169153176a452c38f886910d621940ce893b0ea226f452a91a319260c2c03f8430937b06743248337085a44bc18989bd13e2212c00e493b833a19243a28e4f212601447408431002600444f8899922d231a449d4fb987c206748ce86df0aa62fbc39c87470e863ee489d8b570c4e46dc52251b586b610ec5bc88f908b246d28dbcddd0006229488f8459087646d616382a4a27719241f5913aa35720a4185830d194d3ee64328687158247040018fb91cad468655e91a115854656199832d06f2032a1f0c3e108f246528d0cb99157546460b981750665458604291aaa24b0ddc8b043e187c2449431685bb233a1b7c368855314aa46841ad9187089e464418591b4a34318b42dd918194aa45841a4890a87c344948ce86d1236e0f848c090190c5a16ec8ce849b0dbe154c3a891a1234629528e2ca7901b228228d1d04921cd46868cf83eb0862021c16382c119020a9431083b5025e0e5c5435181a33e40643168623233a1b7c368882f105a460420f91a111ee116422882a503ba0a028c0c8a708620b3c43643e1a33a1b4489291b7233e18b42dd86230dbe0f848a58577102a021c4368431105246021f0d0190c5a18bc1f0841f234646821f0d19f0862021c16782c70582320441082a50c42217c1f08c93029d44968ce86df0da2154c1f5872117de380c27787390e8e1d0c8e28ac116ae189c319912523922de447c845908aa0a94522832d058e0c2c14051c9a37e44cc561511f860e447a8e3c307066547168db91c3957a2afc55d8a2b228a297a8e0c89116f146de2168833236d46fe55f8ab711162a328decabf156e28ac507903b151946ee54e8887160946e61bc9160a36f46848d3882ca36b))))) (q (q (q (ReplayFast.packedGroup 6 0x19c6251847b0036186c1ce8b31169a00a490487a70ce200543448191248a4a1c7f0829505224a2443b846724f14a26324885315854a1e1398b5715814916251861b08f6482401480150d1219c459887a70c9218b48949244a367128c316849515e5128e30e8553073a36f477584a323662d5c3168f33250a0c5c4ce44a38aa61874775928709463ccc18b831513154a1e30e901924cb4a1493282b0a50b0c5413783b2a50739e44d052818d021a1400a46758b061fca338c6710cea005293fc309105949ce816927300e147be17a8466830341240c08333065a04fc1c180ca830306048f74d6d82d635b293ecaa10bde2ada93dd243158540c6417903087c30f8453f5279a4f221f443d8a92a4f32bac4448a9ea4b7214c42b87b924b547f641791fca4ef0afc15252759de60eaa804c85724da30f4804527384d648e2938c73715e52c7658e836506d2289a937c5750b062082936ca99121e29aa799c6d11059332e18a8cca87470c5c1d1807f1e65335618a8cd4a4d70bfc4105269842a0b428d7c7dd112a46ba933c14b0765499618b898aa4c71b1c7b452618afe160c38f525f84de07828bfc829062a01fc040807d22fd497658287ab161140268048a6ca4b72a5c1fc8a68a4af4854530471d8e3a295266ac27b07651c766de839d06121c742a985bb20323bcc66a8d26a26f0c241df911297db1274693471d9b7a0e742a98bed17de3bcc39c8743175e053438e4121866604841965111a222214a110c013044244dc0094f2b82963e22730c309077e3984795522f9dee0204913c76b24121fd238ec6df06121d1c24c8ef31a4e0eac5d781450e3a4654139826f1262257c49c801d224226526a4c0871a9148461138354a327483c77e51079442317451e5053935a28f2701ca8915fa28ec54f89ad14e11d9e30d887523ee1f9c3b381bf054936f690886df1c0618b43138bef0e721d0c82990950c5a2914313862d0aa6000c452911f1b7a29da829d2111c0618b45f787470e721b448e0862d151a29dc52289bd15763c4651589ad14bd380e8839211244e1cdc39c8bef0c4616ec70185530dbe1b448c98a5524b6461c824917320a60c2c4d0899312863c4400e519394aa188c39c8737232620d48d5882ca3272c245688b0515d22abc54e86551cfd441e1ce922724221ce45f787370c46464c80c85bb0aa61b7c52a9187220e262a8c9c82f114e21c443786890d0e1fac00880132325489e9089227245e44a48bd86230e862fba917d2271c06154c90886df0da248bc3a18bef0b76188c80c925714aa2c248d5925b150e2bec54e91d306660a546258b990f4e1db4580525ba35645ca92bcb1516122b44574865523d548be91392110dbe48bc5f787510b76495a92ccb0523a6015292bca55161244949254dbd95862aec55f8dbd14bd489e1ce8e0324222b0424d92570da2489c3a28a55137a2bec5688a3914de39e45575227873a380c90891e71582126c92b84850e42489a92bc8311fba33142c084d4a3cf188c560519380fa3e227afca3f14823eec6254f5d962a479c8e88f5f232629d45408f5d14f13d7e5478a971ebe2a2a8c9c3f3232625f285cc837217220b292ac7b11689494e52b8dbb9b7628fa928cafd14762ac45388e7915a547465718a7d23a22a4a8f1d1e30bea17b4551524f94ea0fcc545524390a6215c8da87b924853d3e8248f4ea48319246a7cd4f24822a0a926c3b501660cca925cb0515f6476c0025249960e2c0c57e8a3b224229c2923c0ab007949164298b089bc33784544524395020fcc54b5241987a2a1291fc6b308cd48f60b189eca47709b491cc2ed0549365e1b48d96a40b48144295237807a00fc4c340298a5200a291ac3f314fa195453c5233860e0ddc196523190a6295a917c49b158101ee03d8a46968f2d1c571407b9486292c03d8a4ea45b2b2c6218a168513200414487fca457283c5158d9d151948a655985ed141d489e58a9225960a2ba457d8ad100f62aba911d1ff00e148863e788729c6329745328a610b2a38c290fcb45128548763078f5314a9486e3f58f88a4330e24091521794f2298454783ed1c85485652e8c0d14d138c652e8e3114d1484e05e9172828701ac0a1807f04f948369068a5ea27344e451849d39eee359c4e95211a3662bca907c0a5007948361f68a8ca4170e344e252098ed60b243b8520794fe2cf45335205a40a1ec45368c83150948165408c8314d135ee3f38d7aa407079c0f0520181061fd28ffc7e704da1db2858c3132161334e4178cd2a3fb1fac10e871ea3f707cc19651f98c922bd48fac3a110a5441e185910703da47d28fbc57d190147d614a8332a3e729cc1fc8a5884ef1b2c13b876ca3e304fc0a491f100e1477e41c91df105a03cc365803ca3e3375403e51efa2560cca8f6c30706220c4c49f51eb95a22bec6068aaea3d30fb453751e7959a2b948da8052a3cb100c52f51e3942217a450651e190a62bd28efc8390bb5477641c90aea3b72a1c2018a6ea3b32d1456851d794fe0fcc54a51d58aa612828e9ca8707e62a728e8c7b9189546d654183f3153146ce3168beca35f0bd441051898022053a8b4ca87147229bc54e836907da46ba88cc88d15e50f861f68a9487430e843d887ab15ed0e8657c87b915fd0e761f0855307d60e7423c84772366467c8ce86df091e) (ReplayFast.packedGroup 6 0x370c4ad402b8a5200aa4d0cb0913421d0c7038e6123ce44a2799c41323dd39863248ac11e66398457d4f338c462c52730c8530f722aac6068acc9c0f268433791290c92453c42949a196122b043a181810e42381c52a8705203207e437486bf0d8224e44af87b9203207e437486bf0d82250c5a289a09c0f2b040c08a551c0e1c161848017029a02fc382862b1c6307e46934e07861218ac80c8ef303f20ccc37485b7104e381a70cc1f92031381e1ce85d88b27308435f86c10b261c7641c908b0e392416158901885cf232448282e69b7b149400a4bdb829a0eb25e3c06f1f3928a635f86c113391d9e65490dc8e3b209c1ce85de8e0b18842a48ef30ceb2ebc1d882c704fd164e79a8bc70081128e14f83ae873b1afc360803c830347a43168ab90302128c1ce807b105e21c48f48891109218b45ab8cd310ea47dc3f4800f1f8e1b7c39c873b17de06fc00d8bdb09f300540a586208303164c3168ab90b2618b4313807b0cea36f423b8633094611e43108019029e062c041808508f6006c5ab8553073a1b7c39b9095148a24740018ddd114a060441490d10fe62d3414884f88ceb164c3168ab90b262d5c1e6862d0c4e18cc03d85530dbe1cdc39c8be9093e229400c8e61148913e6230835f09f1164e57984a3073a1b445609019092a36f42c9861f145209cc33a4593958201ec24a8dbd0da2406439b86df09461884849814d22fe3ccc382925f131513e65618a77170a297a277c835046901ee38e807b15710336703822a80f713bc6de848f08ee11e400c86d10e3a128c1ce84850e4247a431986270c4204bc0a78085010603347fb91c1161613e42c988750fe22afc5a6825d00f626f453b8a8d1c620fb41cd407b961601ea2c9c0cd23d22d5c2778dbd0da220a42c98b31169a0a545b04593819a13bc6de848f073a128c38e91e908f211dc7fb916b09f3123c3908745001e223427c40cd89de36f400c91e90c6611e42518621029e020c042862716ae123c00d86df0da21c742a98e1924f21d9c06692271eba2b0a066c71d23d2189c2778dbd091e1d9c30585530da21b7c00d847916ae006431984a30c42053c04280831c32062c7cd839d0e8a014411580cd22ca164c5a682951099459636f86d1050245944858a44a2cb154c9439197102e000a066c82910760d4c66080cd22c933066ee91948ecf154c36886df09de36f400d8479091e47a45ab80190c66128c310814f010a020c70c818b1f3604bc31384770e3a177c8d48829107218443b380cd198138665ac88f90ea2489c17b8bda998320543a29227114a21341da8cc1072e35466a88de099832a0c5448a8114e6306452c481580a248623b3cddd024113e643988330f4e33045168acb18ba2982277d239102a1b7c368839d23d22d5c8e083cd1c321d1c2778cf9212620a43b344ef873a47a45ab84a31452187c91c8e19091e47a440a871d09460e74310814d09de20a418a8875010201fc3f844ef89f213bc5ab83cd0da2128c2a9839d16c20eac2c2826b23f138668f48b572472189c40a86d10e3a128c2a9839d22f2127c2d884770c42052c93283cd16c238641d552658612291292dcab70b2a2a8291cc8150dbe1b4438e84a30aa60e748f48b570c66189c1e68be9114a49cc92d84ef09f2123c1d187ed247247e62478c7323f1496e8bc849f0b62424c23b87ed0c4216140a58014a473161430f8a28a3f345d40a5928500f9205636f871d0946154c3a19179093e11dc3108169029601c48f483cd17d220544048e19102d47a638e8ac0a393058445f51b39456082452f4cc199822aea8c2cd2706120a4c93a516da3d22a1a1d1d09304e6187c294928505620e8c1d75111a4b649b270cc26b23912dbe020803d0bad1c76316871d15e528a6310928505620c5c8b1471d8c5a125438e46758c5a40643b8861f24c919c681683ae894b29d45148aa914ba26b454544a3a516189c25286750d06450c33886750d060e7430e928b16ae128c9408b6f094a189c8d9847b08ee19242a9911123f220d48fc864915ea353c42987a71c31444623d84770dbe123c888914b148a000c6ee92391149452e16482c51691444688891f515d6212c5585111a3ea2c1a7dac885153519d68d98ab9094a4a2c5ab91b30ce2128c23d8477073a1b7c24786750d0e1a2400a916b105e1fac818871f1092381e16292768ceb4a2c31391b3094a19d44528003148919d633884a52516189c6a48675073a154c251801b08ee46cc2478e0705021b7c5ab88f916f20a9417b845f0ea22914196891d10524342703c62716ae187477583cd05622dbc5f4830f0cea22948688cbb0ea1129694586271f6a12945ac9278894b19c47da839d0c3a4a2c5ab84a31c0e4a045b791b30aa64444252873d16b2192493d51118e6e4a2c5ac84a30ce20e7430e8b571c0e4a045b7864924863ed48d98ac296df0f345b74e079f6a4a2c313863316ae46cc33884a30c3a154c1ce911110ee49e447c82fb08ce49bc7034fb5a516189c5ab84a30d0e1a24446914b002a1f747da51118c9245b4252873d22224612946c307232946165ac927aa2230f345d7911114ad45b658580190c921214390848f0e8a1cdc5ac860b1d0249ec02883cd05622ebc18780cd071204b48b6925b23094a2e8d98ac0a51304941c6528790761452922c8391215)) (q (ReplayFast.packedGroup 6 0x181c5914b8395f62c143d886f323ea129c3248b83221d35de0fb86bd1aee1ba284ac0e7007940de2f08b0b16462fda7ebc3070dd20cc441386bf0d82464a71fd245175a1c724c9c40122f6264c9254e2d81820cd25ecca81144a3df452c44f58bbe13d42ec49ff82d21882200c07b14aa10043bd86bd235124be45b892b225d05f60c2817c8cdb081c71644018e861d144c9872114aa40dc8948ea5212a2bf45448b03156210041ba8fd715a617a45ec87bb0f7a19b487b88ca82fb05f4086466d95622b4c57e84b113aa27fc34c8613116e24bc3368e3ea25f1394273853d0b352f665a28ad288032bf45818ab1147627544ff843d0ff249445388bd906d2082450f8045047208ec8708e770dea0cf4143856b08020b9a84ac7430e8a1c8457d8b01155e1ee48c18375212940de81b8b08a1ef06146064b53834e2d4a81bca5513261d0c3a2872115f62c0455791830f7240dc84acfd723b140de1ba91d317313f5e183883912161afc36086d32326434a7dbca7515022a0c3dc8c2d168a214c2538a790c922e0e41c871d121501ee36d807a93270e8c36e89931b3229541849190932729544c983a317063bde2ab87a097070c241e3829707560fac8bd8b8316113b461e08cbb852e0eaa5edc3eb17070e8442a499387461b743c7879d14aa349c0638ac089fb209c52a882b09fa3bcc3158ac092e700544f08f791bf2370c4a1804111ea4a0a49fc4290856277a489c6871f6d13f61d6861d001d11061d181810dd211048cb84fc8ecf2abc2588ad089fb22544498745136213f40fd9019062a34b487b83aa89fb1d144d8829f03de13f478c885f10ca10a4215893f105a00541d385250c41167e3ed88208b271f6c439444183021ba43a283a30e42164c0fc81f10b3e3bcc1df854f0a921d9c4898429084e10ac17f88210f4e2dc43ed91c313c23de4008844092270c243a287210766053430e814b10e626f43d387dd0fb627846fc8c5d1ef1167e1848675028a1874038882d0a9e167c214841710ce49aa2cfc3ab10e61f7413f45938e8a0e8c4d88593122607ec80c83150b3e05d46968071082e153c1d991af0c3a052c81b88728b3f0c541d883ab028a10a420b913500e20bfc3ed859f1041244e3a289b107460a6414f81ef178e3c6427e8429085624fc00a87db0a4a20842b98d8e89fb26c4251861d09f9164e3a289b10ce63d7414c829f09fa10a42158b8313bd13f61d58829001d0e8e0c0859309fa1af4374916b08761fb48f48b570d7a3f5c1d147ed8d7a1d1440489b10ed913f62c984fd0fda244c5ab8627079a2fa44528c7714ad244e4c986c10fda1afc4b9814d09fa164c5ab8627079a2fa445289132491264e3f68593030224e6374916b14ad1fb627e85930fda24e45ab862d079a2fa465d88a49273189c2c947ed8fda13f42c98627212a2d5c1e683a11a3620ac5ed8ed09263109421180128fdb13f42c987ed10ee2de48cc47ed8b26060437487ed03ea2d5a3f6c59303021ba427e875123de1ba48b589b107421fb40fd829f17d23c6431388a51dee020403e807f127224c44c988531efa19544ca8c2120ed3bde4d881fb053e3c6459c8ef7082a104c00a44fd8b2613f43168ac289fb44bc369882b0b263b8c5ac92790e861d148de83cb1d8218b419691f90c3a13f45ba51f98d821afc4139279245e02040a680b916ea18841c683eb1e6a47e28ded12f0da61b0435f882b0b263b8c5ac92790e8648648de8b570c3a0f341588cff101a004449f51bd81021a040a68b5705620fac8de52198d821afc415882724f24864917c6310c5a31cc5145219810a021c040814d0c422d5c79a82b107d610e48fcd08b237947be0f78b56a37b215c8868b99237944be2c981810dd245ac8974f19862e3c628b5c1f916ad44be2c98fa98c5a291277bc1fb053e0a644d883ab09460c3c0a5912e8b2706042c9916b0d7a3bdc8f791e912e647e47d451959de60eb277bc6bd062a3bdc13d91950a4614a43b681ef00e21fd40a2913119a947be8b586bd0b2647bc8fcc0290c36489a8f7d16b0d7a164c8bd818123de47a47d4898b245e2bec582827b03de148c3d8807110aa0fac0ac4fa9862e053432386211fae44c4291852900e23ea400851ef8d7a1ba28f4c52b09061dac2c09226a32b3bdc13d81e10a521db416687f4a2d72c242c9917b14aa47a48b58309074247bc3a39194a3df21541f586471da147a652a818123531ba48cbc1f920322b028cad1951a36191a8cac6c10d7e209c1ce80811272257c020807d00fe250c00e85df193241da8bfcb0116e62c128b5c64923e9191e0a682b1075a188480c8f5d02ea15243234ed18d821afc4158827073a24e401f893106ba3df4768512f845a0b4400a4b39967202024d0c1810dd1128e4d884a303f5164e2c989a10d7a3acc3a2818114aa0c2437481f1045644bc0ce819b0d0a33fc1928353220545961c1904c9f5306647d4459393421af43a1874503021c8452a86e903c607e40f883090b2644bc0a584b90c4220ec29184251dd544be35e8eb300563e222c9c3090d7a3acc015859315f628e45578f8914de052c10486210116148c2958a1d00e201f40768fa982e602c27cec013002a004483b85e912853bb61878eec9d671f4c7594ce1a26233827aec625225d39867d481fa9c0f3cd42ef495b802a) (q (ReplayFast.packedGroup 6 0xa4c3b649b98a5226e2953c83320b621d2140cdcd0dd20a0415248ff906621c416792a687cb23fc14a83e4a54b063c0cc812aa35b0e040f48334a33b0e048d6504f8c5618bc2fc8c3389ea3f747cd84c1186525ce20f84211f11201617b846089fb20c47de44818fba107c4394441906610b4007443ba33a0334402843b254a2b0406686890d0e10ec24084fd12e64b242204973819a1d0c3a2882710561b0464a904f12e513f6066843b101e219427e844092e700444b952a5a33a20149528ac0a32710ac8c9807ca54b0334952843b911a10ea952c0cd25924b1495287430e8a11043608a5509fa4b1c3828429085625ca964c79120314b1e06692c50d7e1b0452a870501014b1635e87cf0ef61db490fc273203100ae35e802a900b46743a180cd0e42201434386890d0619cc962878d111a30c45ab8631053616b490f8820a49b19cc926521f8f4e1f7483b80111ef2004c00a921e89031af43e78480a58b03344028673233a1d0c926c6830c922c548f54805a33a1d0c03d80cd100a1e34313888d2576470461892b116ae18c4319829b053e16b43748821104e1afc3ee800f1d1b46242978e8c900b467403d80cd249a003c41392c510e6201456086e91c322952962d19d019a4934007889510661d148b45053a0a62882961c5490c414b068d9833d14bd4aa63e7877b257d4936066924d253e46743a1874515f628e45578ad109624aa473b8a6ea49b2b04066889511260fac8ce87430e8a40643158afb153a2a1c51c8aaf15d20dbc2f789ad14de493450e8a5516f70c1c5bd524d835a011452a8449021e07e4183924c85031b0414052bf8d7a44c43b692b999ca1ba24ffc52913fe4ae2935c52924d54a763be929ca57b0b1c30d901aa57722343e7877d253a21b295ccc0300554ade324869ca55b20c466249539066254a827c4271066413c80752a5884e4a9294fc683253e4ab295ac61d1209002e419800aa5672a545708ac914ce25ec50a52b196d620cc957529f90624a5427a8913001e1f7489d479596ae1e5494f51478026451a957c085010e1f6c2188872a313462400a8c32a55b1a0c41892951226003c3ee92a312b54aa6419891325514aae216886ea55320cc436800f0fba4a9e2178f88a54b20cc00752a38d0606640ca8e070c410b960be804505c9381e41884f51c0d4a862148d2300fd3e364198f8ca53f2d5c31882f90b5a208294ed29d16ad2e7e0a68b9f1e314a7603587cf104e400414a8c30a53701ac80c529990520cba94bc8290182453294ac68318714a4e7779291866603041c6528f88421a24439444f885644d400a844ea51703a401e52878c661632942cf950b5e15dc3b55283949617cc502527b858a075c1185277829a020293ac29f05360942939c57d0fe93e861c083d50c5a2d5c31981f31f4149b62d78500a4d726e480c51ab95d217cc50e50db8c02431c86d848d2355436e86390db2225499613d81e082d705ac0b6832e998f20a466391aaa4bf0c5492f5251862a0ec26e9c19d1ba5492e16383aca49309ac1d55241802a27c291cd02d0826119a46dc017019523461c081f304a1099646888db04ca1d7a91bc83906f63d043f79236a45f2a8c32a8aa4a43309b48004f4186223d028fcca7712fa2a328ccc781233147be1e381f306120cb28f4c0810a5d41f600d86c920f9476644f8056a387011c27451bd870e06f42354fb18d9214ac4dc4647862e191c7d88010a3533f0429187709f830c247e08070a3330f1c17c827303e60a928cbc14b1209348e36583151a45464e18b8646801b20e40064df9802237e2879cb6314bd38de71b8cf921e544be77983091c6f0eb41d581451c6d3ede67c8b569f53033c0844e3fa0920c1c2088f0b075638de1398070970700e401b86f691630a4c45840cd819a4672583c62d1571280e0d586a2902f033c086445f941e17d45504401a1120d5a1d1c36f06e2280a066c4011f52117c200807b0746117c20080cd16f222745758b59160e2bf403d872116061ea471b83d5102e1d1c1c081f715620cb42ca882b0dd224e63ba87fc902f117c20080cd1c6e3edc5ac924887471af43c18938819b38dc5c1845f080201ec3c683a314ae38fc57e874514762a7c54489ad14e2295c183878d0e8a01ec3188b570c6618b46ee81f912a2330440b86e90666005c00c8281104e483c06682c706b9117e200845f1f5321dc5bc862724f1117e03d840108be1e0c35e87ed8dd245ac7d4445f88be100471b87ed1f6f0c1c1ba83d522d60cb23f6c7ed1c6e2e0e2008b831ebf18c46ee4eff8a16366e3ad8aff15ca366c3fe4e379f5210025c1cbe90c4e229222fce370fda3bfc200807b170618c45ab86271bba07e45f486e9114a20ac35f86c122e60cb44c6845f014e0a9414080870a5e49043104e378fda3bfc51f8e3714a53bfe20083a3170718cc47247ed880201ec3c687ed170638fe35e916b0dd12e0e3f684010f1a0e8c5ac87450e423d7c71f8b830f7218b455e4b838e421d0c5ac8fb70c4e2e0a71fce3f1dfd3d7e3168aba9c7f32c43dc8a3514d626b454c4b839896490c54986490caa38fc54747ed88021e341d18b5900f63d7c3c686bd0dd21fb45f4829f16ad10062008b08932718840b48d9888032bec2008b050f622b044c98a5522f61c843118b830d7a214c922910ea1ef) (ReplayFast.packedGroup 6 0x20cc79d4fcf8aae40326b4c6c11ad1368641c8da092c3178c4b04fc7905e3f1a785c8391f9d240641a89009cc70c1c7854d6b912e398a6abc2271ad535463658d5692270e446a84481912a12023f6c6c10fd91e564898794a2830dd48a0508b9072422a595c8371655417e185905e9fa3021c7e84efb8b763bea76ac82f1da9394e35d8e5287b322741ec508d831648f2435c86b21193f361848fcc98ff11e463f405f8546017a7c0c3871f0137963c18de49d9b195c76652db8f7a4b6610686f480571dec01552018d7a1e0c37192010dc94b5e35e878325a345ac3724d03908e340c6ee522da45a29a2965c29b258f209468e85ac9ebf3d7c5294cd799ae2aca951c5d90d7a1dec41686e5015a074c5b7529f9de207dc12d825705e208c2936c1f724653bc60f88ef0a40f07c45bb5201a2f2479e90491e599ca1dc28b3cc3310e9454e50583ed140d308e0e986e4829f18842a4852f09ea053a1b1c36318454526253858709fd1fde41288230f021fda8a2c0a702ca032a892c3d302e64a62126c24d15093d7e520888b149513d600c84f50c412fa67af8be8a2470a84801832d0152032a87cc2cb0461414e58287b116113fd604292009faf155c3d246938d821a4a7ddc1f921a6400c3744fb580fa020403f91889d1b0104040926c9b37481c57a4b0387421ea45814cc58da61b3c7eb4b79802645225acd20f13892d1e14c829b0665286650c85d8960f479453b4a198baa3cd44fb42819f76295a030ca8714722a744d68a6e801f0334030800f0502189c95d89131aea1e523a7c87710e625cc8c0400f80c221dc140862d001e1d3c31391530e991d3e140862d0e9e1d0c55c474f819a018443b82810c4e18b4007874f00f62de45f4878d0c624ac43198b570b5a0a6c14f88210dd21f7441386bf1d1a00ba007c00f13e31d1c55c4913910e222457347959f6a2a4a007c28100c221dc007862722a61d2a220c83118722864438400f819a01841408627001e2d643ca8ae311122a5a007c877106611040078b6b005e222421790ad13e11e56066806110ee0a04313929f16b241c4066806110ee0a043138721255e1e543d38b47168a22245454281960e0a043a18af285032b040668061160e244c43b874f00f6188c8c0848114aa4a6c31590190f3a0bec1404bd9853e1ba2140d04903f20a02489cb070e8a2bca007c833005a11040078913085e2662583c06123ce43d250cc1af1f1527de7fa862086cf0d9c1a047ed8f3207bc374471d96ae21140c4c1f90dd1018621d81890fda2c1c03d80611c6a18b45ab86310f3229140fc83db0dd220ac35f833309ea44ac31045158dd21dd46cd44f58afa14ba126caf9153629b44d68a36848b2b940d68a18837f07dc8924061887606243f680cd160e09148e0807b16ae1e641268061037e0f6c0fc86e9104e20ac35f86c1258e21d4199838d224602e403e41bf819a10ec0c487ed160e01ec122824d00c247043908bd920a62a6c54b8a2714b6451454c414f80361afc28a406196ae1e643198631238220cc96892d310da46240df8849029e0a048d38060849b2d5c3cc807b0e8e07d4374882710da21d4424880d0502093496390f8848b03349518831198a47043188633048a1d4427a8f9b0c421c7461989f68e3b20c466292d301e60d3c6de8b6d0079091661c8849108a18c45ab8831198a470403d874703ea1ba48b3880d10561b04965871d0502455412682450b9a0d6296aca9906ca29aa8b3cb57106230e466292a3108a448a619c08522cd27de41884f5186618044fb80f6a5a720cc2168874a54720c49518cc4a5a320cc2178874829f021400c8525029e18823f6c18908764b443a687830d7a01ec3f65053a0a6293a968c189160e01ec49c8b56960f2c1c0c44d75912235d2967c5230ed548764cc83ed13c1448e4068430a0fb2d5c424904f83e648ca7fcc37901f138d604280830fe1381e44b802c8313479c0c44d1f912e3b5a65ac3eb1b4511463f28d1e835f16047fc418983122b02055c0ab258627da0c4c451087641f465a87f1010606bc3a887a715e60334390862b1c0e062429786bf15f628e452a89bd2599381e418904e996b10ec0d7875120fa11443d38af3019a02142c0857d1fee2b040c4c07b0e421884317812f2256053c2de809d0bc2181c582898913f62bec5748a3916022b4450e8b7321c238d473a8657196a035c0d18188835f2b04228843b20fa448c3f882c3059a020c7c58af30e8e43f4066862b203218bc3a3883110e2229c90e92cb105a27b43108f350a5e381c7ee8019035d4b2e35f8f1f0a5e3fda90ecdb106f6013c0e0927508c1448e56084510b0203342be8ff7010a2bcc3a3807b0c4218bc80c912b13da07d490e85bca0fb2bcc83e874708a203343f387e50d7a1e9c03d872122462bec7c48a39259620cc966cc5d14dd4b2e51c8afb105a42c47be8a6ea247264c3c38dcd05262d3283ecaf300f610ec3a891231581264e295899320f9448e80c893983ea3732228caf30876033495392cb08a21d1c8914451958210ec5828ae9155e16543a892cb16022bec57990fd0f5201ec21d80cd0e4220c461c8cc5114e1164228841f203207d449c8280a5972bcc03d8ac1258b1af49624bd997b22a0454287a915054b1e41586d3065935de1c08d76a58b18bc80c8d991b9a)))) (q (q (ReplayFast.packedGroup 6 0x12547b49153105932469af91d51c66133427c4223905e088c9af937b19221f5443a842b203a133480e901924c602040a686210ae215e438c822905f2207c151933a899b20bc36284cc9923088c9bd933d0c4632429bdd35f105e0cdc0058427061e1fa48cb8c60a67b1aec37193311f9d454e18b934a992318b4111935f105e31c43f48c91082e454c7958b40a2a7088c6488417044620bc63887e918e64d7c80c862b07823e240a586711f461884158829108fa3fb488cc9e70c1e03224f3c1b513cd32464178c710fd24d7c45392f5228d088e41786870d12088c95a91530faa446464852b58d121a1c41786bb26621b9c9bc93431c3207ec93b82e9243708748615153a2a6105c41786870d12088c80c862b0c3a4ad4338882b062e09ac93b933ca2a718b441786870d1219cc453921b19213e6e8a98a088a5f27dc2978fa300da3e6a9bcc6870d124d929bbc21d0e314dd618b92b49923324480e53738612349c1e3829307614dc60d68a14a6df21d40ca8fa30c4211f469d536d8fd2459a9b5cf9f1b7a4d4c8f44b6d86222db293bc6870d12005290ec6870fca14a493586210d9249da7efc011002a00ea611d21d1fbd04fe35e813f029236646118318a6d3006400d83191a850d9e06c820906cd2b2e50b8acb15020d8c53453678d0e23da6b6c8711ada119276dc41f20611f8e3f18edaa6cb134c9a15363a68211f49a14bf197e2271298dc7e30ee500fe020803f00fe4d2c38c86c30fe534b60a5842b01064bf41848d2d178e4c6a9b0c01b0026134c3f58d6684471b1c18a8013226a1fac111535f88523f1a915cab724562afa266c7e9099a1c529aec08300fa0c5c97e535b953a0fe453753598afe160c38a52fda5fa0eca9abc2c3057e1c5a933d267157d4d5613987810ed92aae55687ab155537666ec8af498e7053463953538afa15e461b52c384de0ec2639d2c318e54d469a18bb516e21c5a9a7cab3156e2a344a38a5ea69b071c0cf534b807e010438d4b37899a2cda9a4c01500264caa9a3c6c50d8e4caa84fd09f13a54d162618feca4cf1eac55e4de79bce2baa111c7170446075c933901c9d9718c48158b570c6616341398ecaa6871c6c7bf8714a68315f42bc8714a67f1c5c2c0871aa67b134c01f871a874f18840a683a7266e20b299dc2971e3132ee1848ef319761e82393c72718814ce635f86c100fd4cde35f86c101014a1e984928697870c5c5e1533595922a9c5768a671cf228c291cc829104e09e45e042ed85da48e2999d3310dc6152c03853318dce0a84371532f943a17ac53752eb81060214975532d83f20cca8c9c08516ce10ac8c98e34a61f0bd420c930ea657010401e85dea6530214041814b00fa13e413f85490ce10bce179932784360962992ca7d152629944d68a2e9ed31b047b4524ba4960ec21cec5d90baa03a4260839d1ed2329a991c82510360b0c17f53218c6624f298fc0f51b854c762ea85d91e6a4c4298dc27f075d3e8e7d18620902f205c2ef4d078a0a11ec7c248478eea211c683531986c2288298bc63316ae2fbc47281f50dd54c562bc8620a62718cc5ab88e51a114c4672d8620a50f0a8c1f44bb981de2ee27fed2871ff93b2e7659092a61f11a4231816d03814c3654f81ad143d4c2e3c78cb6a61301b403587a0a60f1af418481f124c94c1603581f916854c0e2d38502a6030c247798ef5065e07e406080709f831e147e052ff8dd206043724ecb8c3e0eba392c7251d9531866b280151b8627847768c60a5fb0ac413f52fb87ea0b6422552f98b2a2dfc40052f7896a1bca97ac68925e710ac43852f1835a205a0d4c1a90d3d4bbe16c87fe9ffb3ff442652ed9f12484621591929d73484418b814d1d71464e0a58cd501061a248c992eb8a5613e2908c7e704f24844364852b0ee50ea61d4876e889f10a422752d18f1a4b428b5c1f71de24ba203dc78322d64b5c03d86e8a5d3096c12b82bf046138567c9830706ae38546a18b58a5cf22344a88b569c471af47114cb3827232ca95ec1f71e4125de95e8976a5cb2c2462f8b04a5c71e0c6f292e199ca1db204dc09b103945d6008801522e94b7e3c192be9287004400a801312854b763d48abca4271af43bd9130a2ab15442d7513385ee07d47c050cd909e44ca660c30719813b9600b8ee485cf1b44173408f90724552010c08f0041424621690909e1f17d4787408b8e6a022a37dc8350df542ce0ce90b29ff71d0c7fd505d861a484a7c8c38521992c0e3fc8b02986f20dc61b4f0b90623e42189c3131e15398e1e48e629ab318b46ac500f913225446025009909e4022323c14d0c8d3a3601d8e8c9dcb3b940aa4cf3905e4172662c833201d0b9e35d8cc4812302441734675861219d2010c02119e542463f59090a5631cbc61450c9906a432237dcdc30df542ce04190b28e6721fc399501380de404a736c3091cd927fe34389fe8e3b1c745f452a1911a4ac291ec973237546160379184a42701b4909422186220882840c70f21013fb600d8fec9fef1a0c7fb5015884e405276cc82f1db148463f392a09a3f19fc68f48d185ee2342581c6ed1605473641b9210828705140a150e5833a4732850c8312141415e4189056a14f20c48534ebf905e3afa59dc8351675403641390e4986f1b1c61b4fc38d763f0a4a7c831129d33c633c8cf09e77) (q (ReplayFast.packedGroup 6 0xac6d286e50eda3e2482a89b0904b02bc21d82e5069a1f3c80c89db001601bc3c09355104a16b440f882710560a6c14c82f910ea409449f4c61869a0b940578cbb231a31844188a190c5a40642da8af31c3307e46e64c61a31a02bc1a68cbb001e0b9458a862d15e61af46308afb0782489265dc2e51d72276c31692ec98c3121470c86e6987f1af499849db8fca14a44ed921c96db22446c24aad81ce205a483c76f0522207a40bc37906ad0b9631182e4901f07cc12a42e5869a0b9443b862d230243d4057855f001e18bc80c862b05f6203c963455f90ee18b48c090f50902105c43988710fb620a48cb8f8885cb188c17243c18e461ca455642e5869a02bc80c862b0c5a0f04418918d16da286400785b505ca2bcc0fc869326621afc8c3932a85cb0f040578831069a2db450c85fb20320a0c3168c3f0ff220c450c85e115f626244fd89d115d22abc5808a87143a2a743948371035a31a4351855f0b1e137c37987a70f7a4ab41f5844908960ee45a8890705ca2cca26fc4a709be205a61fc8a708812db68c683c1106218b43159019069a02bc1848ef31fde2db420b8825226e4ab48c283ab23261fc42db826f011e3fca5b6c3c1231a0c247ab862b1de620c43169019069a02bc61f843b165e2db478990c7263a16dc693832f03e60e325b6d2c91ed22db499586bf092a4cc2597c427165d30fe41888a718e2464c43884271f162dc48c7857d0bbe17ec98849b985f207cc12d496f97763ed21e0c0af203218b41e0834d001e463487e8b150c5e2bec5688aaf09621ca4579879d260a07e436086bf0dd6262c2428bbb053613845a28587187d0f06316862b20320d3405789b9082e0f04412918d19760c2489b8b41230a0eac4b785bb052622cc7a787510dd64cd2412c4170876225417d887310e21f6c41485ad1da220924dcc62b203218bc4dc85b50b7646341848ef3230a4dcc693832f0856109c87581f3038601449444b6d829a31cc27a86210ae2207c148829b1e3126e631680af137210ec52a8af3259238643754b2f866e20cc187800b05621f743ed814b18c126e631689b893db1b040f786e4937302bc87e480f8f3a2bca338c0c50669147e4198b6c869b02bc316924c862f0c540098275226a0eaa0a7c385201502be41780af0d06053c669831712760d3428f8737255216d4951451f815e053c1a686830a2b4aec579434d829e02bc341862306310c5e3ef86c30d064d7c9358b670df5053e0578683105e466c35d814f0faa1cdc9568b931dfe4d420a7d19b0d7602bc341882f069a1fa43f58317203218b40a79277266227dc27cc5b50bb1053e057919b069a1fa43f58317105e1a0c316862321ea40643d386bb0e42060437f8ff70bbe142c30f90a3029e07e428a4317905e1aec41686230d063da418b932b092a13e428f933d20321cec3168670869b20bc8cd86bb105a02bc3118683255a4a541a6862f0c5618b49318f2b114e1cec8618219084241e438a434d8c460d32339c683105e021c268936d21164daa0a4c1491f450d36341882f0c5a31c2057c623015d088e5da8c8e815f02bc3ef86c3044620bc3398cd310da24ec18c89ff09a6323c38a8bb505961cfc407842f0eda4064138822886331f7c417886d19a61b0c80c862d13723cac45384211eed02be111882f0ce60c648cd86bb105a0d3431180ae869b20bc3ea886d10ea3bfc38b8895069a454a057c62d105e466c35d882d063219cc1118f2b24ee18843179019015e27b49988085092a45448588b2f1e961c6a93bc6bb268232043719309266549c63978aa6a2a720bc43a936d22a61b149a85153905e21d4218936d0596134c38c4eff905e02149b74b2f9dfe2cbc03e4eff8d8a1b1c03e43198ce6088c417872123361aec39b873b105a0604317862b0c5a188c795915324c61fa437f918906320c1c52a4319a03220b477f87750dd238640f7814f015e0c6277fc7a70c4618b487a862b231a3864349918700fa3bfc24152639e5620bc43a905b1bea3d2c8c489ed262a43128a9c62323361cdc31690f50ce63cac315862f03021cec35d8721044620bc453936710da21c48c487a7032a10bc0a78e190dd21dd488ccb051472310454e41818db606026fac82f010a06542178fa30c42006c362847d1be943966158aae9e5720bc3f58fc710da107c45346738ce6466c39b882f0d0e1a249b086bb256a12549bc4c9194ca325c54946738c9219cc3168b37960a2ba4168c84b155d088e41782230d861f7c75c82d124d6334c2158f7685a320bc34386891eed088e59b82d10446037c93842d184462cdc39b882f0d0e1a249b090190c360b448a3842926ea01fa168c7d50d8a439493b892304d60bbc40782d103021c1c2414b37844620bc648935f166e1aec7b4873b105a0c5c80c862b0c5a188c63887e9131619c641683091ed2125400a92f50856052c45384a30ce20a5c3744b3784462cdc0c0862d0f352cde31182230ea632449af882f166e18b463887e91e563e8a59bcc9126be20bc00c801b0d8a2cdc27c80150a3e4bd4215814b25fa40643168309114e40b417b9118992320bc343868926c2454c35d882d062e324493b80991f11454e3448687228e3246339842920624064315862d0c3a09ac33888a6844720bc111901d19221a1c3449151268618ac789501d8d76) (ReplayFast.packedGroup 6 0x3fe41ae451586120f2c28a44e38b224be2055c02b01562a34207d1c1157102ae27183e7081e003c05587dd096f223464882c126422072055c02b081e29dc27183e7001e2adc25b8653157626cc4f4896916322afc5548911157a02ac3d4842d120e297a488c02b25ae2912055c02b157e2c6453b83e7157626cc4f489690b7e020c0438abd148a1ea44838a5f10664b4c1838f7f06ba0d541bc80ab01f1241e97b8c0a881f0a9c01589b313d22adc25b86530cae01d448884e315760f9c2148c911632103c55c451596722d5a207c02b1d722af42148c91157e1ea41c882a7109e326455086f516ba0b245e19339120e28ac8d991211cce103c28a4b5d885200ac96988752366209c483c747262512de0158b5d120e138c0158abb0b7e2c2c15383e7087a32ec58c8abf12ae4b4c3d387e7096e2af265dc02b165d2d765ae8a8c920f138c0158abb0b7e0f9c2148c9116322afc75c8abd0f5212de37984b5096e241c5224c918fba22344394bdd876e2d42344c0190d8a1c7c343c47d1f3d138e2df83e71f8e0b2c3f5882f0056021c271801915721aec81944e38b7e1fac7e382cb105e138c38f935f0106021c0158f9f08fa134c7e18ab887cf1a2434383e712ed26864ef81071bf125de01591748a2b0ed46d143e78a2a0f9c0158d7515810f9e01583e71581255e5598bbb14ed0f9e28a83e7253a25da341c783134237921f3c5151d721a0c01583e716160a9c343864915662aec58c8a77177620cc2168bdd10561af43648f1d12ae12c45228aa11f2638543a683790c1a01347c249578b8e255c37b4bdd80561924153868315663ae453b8bbb137a29125ddca8d13d225a452f920d06ca0cf419f820b01b6037473a85c092ef1f9c4bb4811876e024a1f3c02b0d062c2c28a8eb9102229120b6c46308d240b482482a302da0f9a28ac51516bb00ac55c91c115812cbe9738a44959720cc9554515805614540f792e715811456341802b156614540158b1900562af40158abf0d0614540f7802b0c922aec3d486f3096e12d4483c9e912d22c2c5a781ff0b86033c5b4890714bd2aa60158ab8920f20cc1838cba8a2b07bc28a802b0d062c2c408c7eb105e1a0c324802b15722acc5468a770d76247452f920d06ca0cf45ae85c08c8f324453e45158fd620bc214830910de229c5ba814d0a29157e3a0937687cb496c55f43c187822aa43978af885cb2acc55f8aa11d322aea0f7ca450057188c0f7862d0abe1f3c015887710222b2c172402b83de157c3e7802b202218bc80c8c0307ca22545ee43e5a03207bc2af87cf0c5e300c6ea8fb110223fbc315862d231a2cbc323807d23e20c3405f80b1033221d441383e50eda33945dd4647805607bc2af87cf202240643178c03120e20443234b2fa31a00ac0f7855f0f9e404480c862f1806241c6ea8fb110223fbc315862d242243dc5978fdf008216ec2db8504920f16842948906902307bc2af862b0c5a18bc40886bd15e52f7617d881c9023300c911474f90220af43b6455f83de18b468c8fef0abe460443b8481231a4a6c3a787d50fb6003c80c862b231210844388827260a2bca3a7cd190abe07bc3169181090221dc3a78bdd26ce003a08dc4670236118a68cc02b1a9a3e2a597c1ef00560c247798b2f1a4e4dcc81b832f03e607b40a681c3071a00ec01e8d189f174064317918d005607bc808919b0f3a3e2a5eec1ef112a00ac947862f203218ac17d8bdd2311407e10f901e9a5734ac310512784fe399a808c73d08753e2e0fc86ea95971a1c34486478c5a3e220f7c623005635340f7431995e22b8450a8a31227226d454a431795962a5a0f7c3171f1640643168319231a07bc05f8647224d276e02f90108c8f3ae44ed864683df463418b8f8b063218b480c81ef224f003c61f8af283df18b418b8eb913b648440f79146a1ef276c90880109f170c5c3168f8b0c362bcc80c862f0d7a4b146cc8dcd0fce4792857c42d215d3e2e31686890d0e0c5c75c8f88862f188c01583171a9b126c8cd496f95de2bc46a68aec862f463418b8fef0c5a466c0158f8b001e25bc4139331203125be007929b0d26406431581f926621bac35f805f12dd3e2e4178f8b0e721aec349893f19264d2a845c7390d764cc2695c57908fa3e8a152c2d305491c161c38d2a862f3fbc8c6919b0e0a422c0f7c02b09360c2480c862b03f20f1c81b8b3903de349c18b80150b6e3a32773c1f11dcd2ce6214924883df021c015849b266e2ce499881ef04de0c543a39126a11700ac82ac49b0e724cf281bc42b02960ac27f7c02b2336126c34186490c5a18748c6903721ee41544158fef017e02c406785c315a141564de8ff795a228746998a6e9fdf1b0435f898a92f70dac4bd4fb58d763d327c5c82f0e7249da7a7c7a918293cae06c810a8347068c0494eff89e2095265dc42d06b9318681c80b313ff2fdc959493f8986120a412c74d009a140a28acf4d09c71b14363807e869b299450384e314b50b963a7886d104e27fa057c41f0fce21ca015c34d05ca00ac43b862d015e1f3c436882713fe188c3a740af805618b431190f48057188c17280af18c210ec01585150d7a4c1480c402b85ca318441280af08761f3c01580830a2a1af43bd92e10dc91456172834d0a2a3182015c2e5069a318495d80af08761f3c57986bd0ef6))) (q (ReplayFast.packedGroup 6 0x396c1d4445180e60f9c418807b15520e9c47a80ab1ed213b4015845101d24cdc57b43a7906216042bc83a7255913b641884d10fd24342228c8310056184498e43a996ae18c49b98a44846b20c40158611143104fe0ff8bd3089501ee03d843a81e307fc75f407b846a0f9c0558073106210c41d48451001e01ec49d819911ea17645ab84d509da30fc554407b87ce02ac0398235075211440078831086200ac4388d75108a2aa435e8de500f64804371882d0ca6123c0e990b1265604fc31980f12699194e0768e928a5f4c945714475870a094a228c3e7015601cc11a83a9106210c40158cd30d8624ec7dc8a44889f3c7c5e286e2846b0f9c03980ab106210c422782350875113e0cc81951a5623d211ac3e7015601cc4188431255a00bc3f882352146420447a843506264292174ca6519320cfa11ac0ab00e64ab41f38831005e1fc443888910f4e0ba46488431005629dc52f8a8d241a2afc1b282350a5e23d425386ff09921c241f28aa10e5e2e4455c42359062133c6368234886300449a443a990622d5c3c58273079a3c645a6843119964caa174c073106202ac1f3802b18e610c4956887107520ba43f888952692052c696801b1f450ba603983e7015631cc21892ad00562044174814b1f46006c5e39328886320c42159135002a4caa174cdc305d223d21d4c3e700e631cc41880ab255a00bc3f8934710e200ac8ba814b0c422d5c8fb8849108a0ebc1498bc280e700ac0398ac08417225491040db83ae08a2039c07301b62aa435e878308a1036e0158ab300e60f9c05580db155200ac105883319a61f7c361842f1eed036e039802b01b61f7c554820b8d7a01ec52240db87ce01cc2278d7501560ea42188e870c42142c0bb83eb00562c2c4b489e9156e2a3453b8a5f06ca25dc55d8c97067e083410580db12ae39d43298b6908ea121496f8ab892ef1b0c5548783257e0604971444f80e60f9c1d4802b0156334c43a8827001e18cc8008ce51bca2ae21d4c43b00e602ac1f3802b07521f94227917525d6052c66a8ffd00fa21245cf8eca875302ac1f3802b12ee0ea48ba88270a5238a47fe43a987ce02ac015897710ea21b48ba85290c4221141d44911964e2c12408c82f10ea21c43ea88a680e700ac0398ac08caf1cac37a44f58d8e2712083c0b9145101ce015840f00e6041c01583e701560b964198abf005e2dac58d410780562acc0158b0b102201cc4888a1707ce003c55b8833157a2a345228ab917d213d443a83eb020e0dbc83e8a2a820f2fa43d4802b136625a439187f910660b7c5a782e503fe041c5198a2b05c239a48708e850125041e32b81a50b86112c06782e1020e28aa27acbe9060e00ac5ab86330c6221240fc8cc10666029c27a4b1b885e45d2519c1f71a0648ca50bc02b1575244601580ab00e620cc21388110ff20f9c0058e3512222912344c82d0d121882488c3cb1e0a2dd40a2814d12224a340eb897b852609fa344c14d266d07be3d482df25b6024c59987fd0eee2d42039c07300562cbc55f407380562af4408802b161607bc55987f912d227a44d98ab7157629dc5468a5f16321ea448380730ca62eea0f7c02b03de2aca16fc2df0ef21ffa0f7c7f9102200ac58581ef06120f2c3448b0f0e461cc458d8a9714d228cc0fb8ec1065a02cc1c2897b142d1a260f7881100562c2c55483cb06122adc55d8a8d14be2d3c8d981f70d1125de0a5842b10ea18c4775481181560f9c4178811112221c447b842112ed205e18388169a2b1ebc6c64811955207bc48e88109903078c11b4c0b843e430a40bc0eb102d20461f380df0056204455f4b5d8ef20b743ff481195522d741f3882f26da00ac055917514ee483452f8a4500562a341b28a77067a07fc0158a8d06ca05dc55b89b312d21aec417882d0d260c344ce8c0b0f4e314c51582e11b4608147348e851021314e35d873b1a2a313a605c82f01560f9c43a90c31be90f861f08a6697871ba455c4b5d905e00ac55486bb15ef49fc5224a35835a2832344cec1065a02cc1c2897b141d1a1e57885158e6228c227bd27115e1110600c8bc2815702ac21dc02b1581091635d8fc481570f9c015824501562d7455c424581be10ea055c0ab00562afa055c08701060f9c28a80ab048a10b49698f7f06263e7c6408f950d12110457b872309ee4ce49228a5089ef2bdc96987a7085a20c401586f3094e23d42ea80ef14a218447c988248883021c04183e70a2a02ac122842d25a63dfc1898f9f1902142c3d38689001e00ac3ad8ab90eea4ce4371424580562afc28a80ab07ce1a242208891001e20c4041808718162a0c57b8a9925aa29ac1f6915d146a0cf419f81ff019e23d42ec86871f46135430084f7048a112c52882d304aa07dc0f48c5300fd302e28a80ab0d12302a343c0190d0d302e1f384411122302a64cca7d14ca0fb45494c0b80562aec53b8a8d241a2c6452f836518153246418802b0bc249f47ee85d9098214ba605cb73067e129c7a14689815620c428a8083010e0f9c0158fc70fd63b5421682cb0d1214bc7d188f50bb244ac264861115721aec861882d21aa423440a40ab815600ac5594515805614545604bc389823ffa28ac02b0a2a291258dcae30e462b9a055c02b01562b0225bc365163510ee3ee843b096d2d7635e878323fe2d5a488c30706aa) (q (ReplayFast.packedGroup 6 0x265441c883720ee3de439188530cce0b7c37a92f704ca2cca6fac829104e0fac5e082731bea01c4291876b0f123e226fac82907d601b471b8f889bc30054009801110ae014c324907710724caa30dc61b090537562fe84c90bad343e6878b189b370c1c805409b97d64d5c3ec809a9b2720d42e9819b268536369ac9343033643ba5c8c30706162e948528b909aeb3fac38d4d699656133c10f873b106a1aec99f8c0b06264d2c18884351ad24c7a6a6c7b11e0134c61ea878d11362132696c553066646442dd86429a3320a48ca475b8a1e1eec3ad4d07892a017c3744d03870247ba66fc6550c9629c40078a6299ab06ac0ad844c9983197c62f4bdd87722f7265dcb090c9e2b7265cca9314ca284c1b18a7c995b2a4c5178a1306da32b25f8c9c5014a2fc265bca1d15d229bc56e8ea115a132c636284771d3932662699061010e3262489cde1122647ca64cc7d7210532465088ac718922a3a639c91306792fae9ab8bea98ab1aec74d807297bf021c17f413b861a04ec8b84bd38e2e207c9ab8228978f15ac1444bc384363cea5dfca650c9e298a5c8c19b0ba92c9e2ed85d503362c9a5bcccb123e621525b4c31525852d4e8fd8070964f03dc00c863f094127c63c58c04920307e40384705839e364a34bc21f120116763c690e88adf12ac25788ac897f21341e68c048917017c82142d5888e112416a8b5282431aec2b78b2b08362dc208ec4c3091e140a08ac07111ca32da01ec1150c0e2b04382811d00e200f41c3804b0e823eb45c8854f16d202e44c684c30916140a08ec03d0e821a5a01ec1150c0e27c401e40e59056120a01ec59d07aa1c1408a86010c0e00f41c3804b164e0bdc178807116d202e408e80e5131a153c62884bf16f2048411f8bbb2206106c1a94bbb912210842324b79860e0c8c9744b6987aa00f41c3804b17ae337c8d6830d036a12fc4c64b279776045258dc0b91319167608a8607158112fe2458015097e1672382c03d070e03040dc8cde8d2f07cc17b8f80822b045401e804b070e04a40628ac08d2302e4706411b8d22003c34b4115963600f40258387025202e4062811501ca263438281b5097e0054178811b176a27d455c411b807a1c140258387025202e4062811501ca26340da84bf002a3b0c178847f0982130c1ea811b112220ec593832310592c9e0258387007a04a405c80c5022a03944c68705036a12fc00a82f1164d2c6e0258387007a04a405c80c5022a03944c68b1b00e207cc17b8b2793e23e0258dc48b0a9b153c2804115870e0304074c1b91a2500f601e80e90e8e436c55c40e98a9a0c1c0748115018a16f42a9919c8a9b04540748f3f018a06d42de80ff0aa60c348ce4259801e0332074c9f1007903960f4830b07aa440201ec0e5022a0e1c025803d010a03b407581b5253e3cfc074801b1f0d03a608a8387007a06d468980c101da0394075804b010a39bc97481f30a9e01c201ec0e5022a0e1c025854d1a262da45e181b901d2370c26284bf0ae600f4284801701ce4ba40f98071092e2ae2074c11516d22c9c072838700960bc47c0825903d2086c58d80e90982174c995454d81ca04541c3804b018a02e4060811116f2483c2a68505097e13046e180ff05e24c9a5bcc01b03d23bc45df8013007a13147c2454da41e122c824807105ee2de2072c115070e012c3a08fad172203946e184c716d2141c28280c50172483c2bb848f1a0e15bc3d980fe81cb1d041c3804b1f5a04540728199036a01f468984c30182141c282854d209220140384b91843a0bc412c459d8b3a140a08ac387022a181c5c8833507aa2b025e1c1bf0e8e4a7a5ddcb911f012e7e1668230972307dc3038ab896f32de412c846106a208c25bcc08701060bc412c8bb508c12da61c3804b1a26141c28281b90a9a2cbe82490cb00e12c6e118808701062c6a01ec03d01fe07a410b8256964f0e1c4148bd7104e402c5794b1b89b62c0e00c80fe95ef0b541f78e3895531aec39c86e28d7315dc2c186b8950318ec6ee4a338bb203b42184a1990c2218c0cf4a1798c6176c345868d015a00f46e187e71a6126863f287df09a925de35e8d990dd207e40f88fe10a9201c24afc65f0c9e29e42fb8a7c92af1aec685493b927628ec57e8b031ef924ee1d08b3d15023df451248f5a20a30f2408c85507f22a520bdc17b02f20cfa3c0cdd91b351c263c08cb910391bfe0fc86e48d1320bc62a4673802a2de2292cdc31aca268228fc7e725a5146e39d8e6a89db20cc213887088a30054008801312bd11065138373141510ee17082051c36112a007c43b0c4e003a207c6bb21a90f9e41392fe801f003c21d402b8fba2b2a007c02b081e003c65d879487531d0c2d643a7a0e6490211ac47d09a506be5b28a8e815742044a7408f82963e8a03dc791103d003e015800f158101ce35d87370e29003e03d807307ce2aa41d383a9035e30e400785290d7a38a2007c3e700e601ec55483a70752147c04288310156003c5ef90a10a3614948f4400f87ce01cc03d8aa9074e0ea48e08441001e147c04788310056131426585cd046a469c98b8efd06f22912220c08510621344339851b17bd0ea6418800b061e15f434443a79552470403d807307ce0e9c0d78c3325590e9e554807b00e620c41f3808500563da41d388f50baa11442208601241e) (ReplayFast.packedGroup 6 0x351c5a489d30eda10e483b88291742248434186fb1c6e3392066c0311ef2370c00a80131aca004406641438022359400980151b8600c47bc804108a203343d387ab0e3219cc39b893680a70fcc02940cd98962154029c92d07d60fe44ca8eed106e0d72018c0051bf20054009801111e200c46e18d650e56014c847898d133221f43678995125e0fac1f983fd07f624b4776835d107241dc0a1895b16de199c92088b71256262c066801d1cd21c9c29f8b450b2d256e0a1898d1332014c5e5908e8287005400880130d9e26546b2892f07d6370c4c6899900a6423c1f9892d1dda0d7441c907710fa1ee442884510286383449b41439aca005400880130d9e265449783eb1b8626344cc8053211e0fcc4968eed06ba209c3dc84510f4e1ec43399355178243b403681431dd524be029908f131a266443e80150026004442b86cf132a37844979077174224849208623133924be9208649002a004400986cf132a457c4ce46d7808a24ba367c0051bf226344cc836f00a6423c1048eb080a70054009801100a624da353c7a90e4d14964478a811099014e00a80130022014c4ce43a78f061af471040539f1200146fc8015002600441d3899900a626b449685251ab2114489090270ce5149600a8011002600146fc80531c36250c04c800f13de223c4469241003a2584890907708a220c425c405380a60e9c00a80130022386c4a18099001e27bc3768dc31aca2654419835d07d614944478865248225844ad90768a4b00146fc89991ab21144292867317ca277a292c72b1b461ea436b8c40874f00540088013013200146fc8dc311222f345b6801d08a21ea47be8995083a3312029c05304cb26344cc4053887a0e9c4ef403b905e2e6a002c013002a00444ce9147000a423c4ef81f704ca2784029803b104e20a441788311eaa3de483b89d901b2232c5d9894280a726341d3403b9aca004c00a80110082451c5cd8f7904ca27844ef81f7133a0014847898d13321a9c4c580991c363d544a1882d13b200ec3a286cf003a410c2f5888f20ee49044ad81ad0a4900ee13289e1228e277c0fb89f100260054008899d00a60014847898d133200ec6e18d6504ae09541c282d313b2112c0d69241026e2d9483b4b9b8e761aec38d4265800a423c119826493e30014847898d133208cc00a801300220d941328994921f0a7418145258c92278a1d3c999002a004c00883a7110e262c807867288631924634405387d60014847800f131a08cc00a80130022262c0298c2304cb20cc292405393be00445ba816902a100fe4f884be800b3e24427898d1332370c00a80131aca004401f899500a6007400283eb07e624b4776835d107220dc83b8f790fea1ec464f865f124209946fa8450800b004c008801500a6007401f8995131a266443e80411aca10c469484511a8e00147bc4431931a10c44cc40cd87e63b8c496405380a6243c920403f80a649044c6803f1ef20334339890fa01e277a066ceb5133100fe4c6884f066e10e44cc83f900a64904066803f0e76451a37dc789259d10c643e8b9a807f266443e884f0026005400880411aca1c6401f87a70fe620a441a8c4b193e41dc496865f19f23d7449040cd931a266443e8013002a00440208d650e7e2e6c38c4053931a266443e80530d4e005400980111b8635944878857132a0fac1a9837f18922762029c98d194e3e243d3899910fa213c00a8013002200ec6b286490caa193c42890771242378402986fb019a278421c84311ef2306441387b108a219cc3be876b0eda148c71b827d19ca34fe1488254994f26345b78c9f93322f2e43e885296df266443e884f002a004c00886490caa193c83b8921086220a441c883513c210e47bc898b189630644968fb708a1014e414887b002a004c008805310ae41dc324932a93c722145e5498d802a004c008898b131a277a4e7c013002a00440208d650e421c8c8a38f790d7620bc38d47f78b4a34fa353c01300220054353801d0fee22144c592410c6e26723fbc01300220054353801d0bc201046e187f716de43bc65386491ef220c462f908e8fef004c0088015139e1fdc4ce46a780260054008899d0bc2004c00a80110082370c35390ef1c511a9e35385e1002a004c00882590fee273c5b78ca710621a523fbc6371f111a9e2f08013002a0044020803b1b86359471c89431f3a17bc2fa8b6f193e267492089d90cf231ac35386ab13c51a9e2de86a90d563fa4353812b0fee0be417d8c669c73178400980150022010401d8505133a126c8a34c9f993e20d438d4e2980260054008804100763e744e785ab0e7a141a70dc6370936010403e808100fe00ec9208e1b0e8614142fc8607179a41dc4ec89990c5a3f944f74e1b810201fc03e92410936007470d90771c521aec35e862d12ba18fc4f787991d1a192c30389d9110a31a44cc83d7109a22448fa908e9c53020403e807f093625743cc86e903f2277a70dc5f90c7e3a32706c0151dda004400989950d7a27bc0208dc31aca2e8442983eb0f4e0d4c1ae8e0d1a8e3de43d886730ef61dac63f852d1c461ba4036874502a207ec19283ac9c2b01ac13990009c1b209c3c38fbe85bf21e443e887b0ce62664920898b05be403c52242df802a004c00888790ce62f344c542658022004c00a88f100620fe41fe83fb1102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eaa653c46508d60b041804c9f9e222a325d5c67f00091f4e2699061175502d6086810f013e02d23e8c7d10fa60012066c0850199321618483b098af1db42be877098471f84692454b8eda1dcc2a5852c97b30dec42d4bcf9de60c9c2a985bc9797108c75e4bc1810a021c21b4b3f967e412a21cc3b10756065421c4bbb885610a40024bb38d1a00125c8c88b17212e6e5298a0514963d7c5208a43172316540094b71875a3b445b7c16900e12cae9728afa96371aec5f386e50aaa3bba54cd05108d12a5e0b581c0952309ec92847c58f8a101442a49ef94ca320c53e49df952e2a7c6698a98931b108420f898c9373079c69f92028fe7130c3f1c48d09fd1e962bd853089230b7c2f090b70922478a3cfc6e50dc607e424e8070892320d435d89571926124222fc19910e90b7e22f9229106a178416f85db239e066c3938ab88f37001411492608e4f1aec39c87268f130a840fe4727a6b24d0a12bc73b04ad12465c8879a85bf48a4264845e84972a943278ab084932bd4570864f15ad08fe20a83aa843b015c0658d9915e503de20a8004819701b403583d30182439c3d2405787020f54065805701ee1e242c6878b0372277c0609165066a46b4184830d00fa2114235846505e2092c1248ea70921015e1ea889b127a05bc02b40f7908a0e04065821d07aa010411f80f7060e087c83a907b228248cc0888f83049611aa11fc3d5001e155c11f817321ce10ca11fc0710c860bdc8de40f781960f541c080f70e7610cc11f83090aae2cbc03882f708d6118c08c81b522c22ed4468423f81ee1cec1c083d5207e0cb210ec82b0d8a1b1c58d8bd681ef032c07b82a103ee40f207bc3d507020cd4060855700e20bdc12d811908d5032e1ea83810f3e0104065884507aa0e0407b9003066a439c1979299235a0c2403e85571f423014597816f00ae11ac232843305e2092c1f5849117762b148a1916e81ef010483440cb80820e0407b8307043e41d483d9141210e01fc079872720ca032c5a487e1212e10ca07bc84507aa01041c087e3047e1cfc3a0873b01ee184416f8557043908fe41a884507aa01041c0855720d20cd419791ad165e20ac852816f0e3608fc23547e387aa0e043cfc30d17ae0cb405e82a10aae01c207bc3d5070203dc3cd832d03d24294877479b906a0c2c85285da81ef20d41ea838101ee06640c6846104962e4419647618bbe176426486108e23067464244918d8600149b18e8884af1aec805421d8866448c3cf40418082155c040407f906e422483d407d80fa01fa04cc8e9036502061c08d7320922d4a020c381105620a4185830d00824d2c12b8081013212542aa8e7b165e031419187108133155c040804104ae313c3cd82fd1cf620a4186830b10564d2c1c09049165e01c406289b9009e130c49f871526c6201c3b040818082095c414830d061620ac9a58381179a020462784330aae1e7c59782a1018a1e7c17b825b04a6013c10e84c3127e1c549a087f3001e14c2040c381092a1554219879f165e0a84062871080830e0439f87410e7602042aa8099008210cc59780c51df5010602089ee81331d0439d855509421cfc3cd8e73092227bc38080c5009e2342040c557013101fe040807f0009026639d87410e7e0c34183830906160e0482487e30f3610cc3cf8099165e0bdc062804f11a21c1c38080e513e22a447d08530952302148b0846108c622740e049f1905220ac00788910a62356c43647e38e7627bc063858d15e51d86235818f02d9095e4f78323061620a4063858d018a02fc361838126961c4412b807105ee096c02784c3127e1d8438a47118aaa1234038804f179d095e41486c30fc601bc2a58e7d090624fc388804f04ad27be36189ef165620a43f189f10aae2a42595c38100be0cba548c3812006468c8ce87a50f9a39f24f8c38113c127be39d873f0702400c7eb89e1a00625724efc06d1bba4a5a2a2c5450ed52766041827d205a1054233499d906e087c39f899c93a71f643eb8004939f37442ef499d8d8639524ccc8971db52656345868d0992157c002498b85220c024adcfdb10e9250e1bc817e80cf04dc33c863901ea019a49bc8930cf221ca497c78d1ed524b60e782289257033c09b4921953e003c54848f1885a10bc80f8004838b0e14025874703ee053c778916b17ce20a4186848f269506460258daf01de315c0c881c48e4f20d46058d69043e2cac5b8819906b2133c85846fb801e1bec3b6876b1fb201bc7e946fb801e1e143c38fd31fb21dca367c68d0d161b3a15cc8530572215a341c5e50d3d19ce3a389448ccf001433e8f8e897f12fc2cbc63d11c9127e5388d1114c11146217800485bf18f46c34265a5ba2afa0a1cc3310de160c43840cd810e10e2029c3cb0cea01ac03786428083031c2c6401d86120f2c00e403187d605fa00ed02f1e09005618483cb109a246c472879902d246440f88674802706b42f886a28023193c4be40058022004c00a8041000a37e40188f7900a6423c41780cd003a273c8a386bb13a6427c3d387391286262c4c68999110e310476787752482223c31b8c050c76213424f8bd8819b014c8478013002a004402080311ef220bc3ea8073126d014e009801500220b7c7c48265109e00c47bc8013002a00440208dc31aca10f402981430d86451c3c180cd0f4e) (ReplayFast.packedGroup 6 0x2c645228ac11572014c07382b1158615dc09983eb0d7a00ec55d8265098648342598a768aef30c44468ddd0aa6153c37581f72645130e56080e700a60ac45618c0515721af455e8a29104e291426183eb085e10b40998005186222343ed8ddd0a9e206a261cab7151a2b045228aad141e130c218802e898729145568a8d00762aec55f8313076a0c0a189ca8d157e221c5a7922b03fe252a181c00f156a00ec55d8ac1148a21344478ab70606283c634864b15663d3c18944b39452209c1e58f05175e279466d80a7058a3b041ae81f714be3174515413380a6039c1588ac3001e2ad455c86bd157a2b0452284b3076a377429a8133079629da099c397072a097c09944b395721af401d8abb04ca2c6455f805301ce0ac4561800f14522a345608a45109a223c55b84b31a5a1baa259c03b15762ae452281f7145640ec62e8a0f14be0c0e05c826386f20cba099c26104c600ec58c8abf157625a44f489b3026604c409a88bf119212cc5b942b19582301455c86bd05610b7e6258a7685632adc01d8abb157a1ee4546887d15822d5c68640e795721af4514882700a62a345608a4500de01ac0fc83db0dde0ccc05c80a7014a283c07380bd158506e660c8a5e81cf003c4478642817b21dc55e80bd156e403c31386a90d6e2afc55a85d912d62aca05ec69918d2190c32486551a56345a029c03b15722b0452283d500a6269455b8d31109a2afc43b88911586039c35e8a29017a01bc0fc911f22e60cb452f80a707021154158893a817b00ec55d87b1017a2b02073cab9148a2b0401d8abb00a634c455f83d5109a224456187b1134a2adc4c080bd96ae264455a405395822ae44d28a4515822ae43cc879722ca1e0c01d8abb0f1a099455f8abd1a1e23943ba8ab7110a46440fb86e1009a2dcc25387fd0b0e140c1f2403b95722b0452286bb01ce2afc62a8ab7110a00ec54680530eea1e0c02b879711ca1e6455e8a2b0e6202f48b282df141e01340a781b909860c0c03e856b83e24642181c6bb157e2adc44287750f062af402b8a2b0e62239416f8a0f0372013482e86e106062f4c38e8ab486070c0c28144c38d76123c261811d060714148aa860d0aee1eca0dccab71542496c39980450ffa2b0c27387a7105e33620a7c8e50dba464205eca45157231540738abf156e221401d8a8d1582014c02b879714561cc43c187750d7620a4184830b060e0c3453b8a5f00fa0da405e8fed170a1ce436d8ac324b6120c3fe87a713e102f65228ab918aa00ec5468ac107aa014c02b88e5017a0b7c1838a5f061a0c2c25390a51566335c2e240bd86160c3403e8307070606e406083350dba3fb485284c30c163892029cab900a62aa45508ac1148a00ec54683d501ce2afc62a8ab70d762134448871d1586212c3278ab480a7039c55f8ab9148a2b0401d8a8d18aa1aec28d8a2b07aa2adc442884d1122154c56180530e72123c4c086e500e22d5c0f8817302d22ad403e91410c9e0c3452f8bd708aa2dd46418a7680a7154c2428731156e2214550925b24fa45e45f784771b96212c4eb8a0f0c92193c5598383156a20d42ef930113ed00ee0738abf18aa2adc4428ab90d7629144b489e9136625dc561800f105e2ad401d8a2b0e620dbc17080530e722a8492d927d1b221dd473487a7017a1c7c0ff823703c60a34374848522f2138462c856b157a1ddc68a884b0d46194460d40bd8d76129c5cb8ab3099e4352029c03b1456039c55f8977158620bc62a8ab715721aec52280530e361c5c3d3814f0eea02f4371414f8e62221462040bd88ee4352029c0e7157e00ec515843d18aa2adc55c86bb158229140ff80530dca2f9c3ba879711ca36446ee8aa1091e02f403e830b1de2089494840bd861a02f4199405381ce2afc01d8a2b05c20dbc3988c80807725dc561800f087a31540738ab90d762b04522873b0a3607dc4c08783007608641818a770612014c760814f22890c0e5228ab901ce10f44bb8ac315821aec39d8981007607fc28d879703ee411452f8365192d00ee0fb8c4f0e7620bc35d803b2186314c3f58b7706063bfa4bbc43d01ce2afc62a8ab7110a2ae45608a45109e229400a8be914ee004455a491b802a1e0c48d800302ea25da62acac1148a2a0455c8c550e7628ac39c80e7157e1aec5608a45134a2a344438597111e2b0c09d8627180a18f435486b7156a07e43748bef003211dc94691cf14be2acc658c3f91741165e2cb884c98ab2ae435d8ac1148a26046024bfd817a01f24c0c7990dfd04ee5608ab90f061dd455f88870e62499c62040e795721aec5608a450e6e4c1460280e6822b2ff499140e7998a039c4178835106e4d3c56140e7956e33145468889148a2b0455c86bb125e28ac39b878d0dca07c40f186e31302045455080e700e61c6c3d387d513a607fc561808b10aa283c1f5881681cf29145608ab9125e28ac550927d0e6a0c1c24284a708ee139403e8045141e0de405c80e71ee6416208aca4513022adc55c86bb0e6e2b043c686e503e21b8c98292d1091e04547fd8ab500fa2f4c18380bd065e357438d89d3069604ea5e9c4a7099234fa4c0cab7198a2a344448ab9148a1aec39b8ac10f1a1b940f8892f0dc64c1452f8c55196234949918bd3111a1e9c4c08ac29a7f2e5c5594d2589d643c2662cab9148a34c45604bab8cfa)) (q (ReplayFast.packedGroup 6 0x6dc33d83048b9f1a2c3ed8c388b2f2c1454e8a1d15d22e4455745778fca1f9c00244c38c9e3222186c307061a429415844b38a1e40a2255c5d50bb62c9c0cd8ff10b7902c6058807c892721bc0ce886c88bb1084233415982d205641d681dd04fd0f2e16682bf1039059618483cb1d820ec40538165003910fe43884210009103e041930e87cb1d0c98543d9805607ba192c0cf18e90c7e40f845d10350c4e2ab805f16e10c0e17a90de83df20cc0168d1f03dd0b961f783f1076e41b216fc6c31e190ac66ba871484cb0e1471641a38d3e068c34e41ef8cfa00120dccf0b1f1a321c002414f948e35f432a800f14ad04ee0608dfe8267133c207410780361b0490340b9946a2a2a052c29905fd014e35d85ce80770bfc40f401586160046186807c800729145608ab9002220ac00a8ac300762afc3c6888d1862000c18f86e8807729145608ab9002a2b0c0528ab7001e0044185830d00fa20ac01d8abb0ff21c8c4428053151a02e40fb810702661dd409d874717a104ee55b88850ff20f943fe413383ee2adc73586e90e8e124c55083e51bba190c0b98335070a004c50741078f4e09943c18b310a3102e65228011060e297c0298a8d06ca0c2453b920d00764b0455d4053948a2b0455c8015158600ec55d8011060e297c1ea88911236213455e88e502e6439c8908a2a802b29140088307061200ec55d8b07002a015455f4015948a00441838a5f061229dc415803b15762ae4560892f1b2e28aa008c03b158229140298259156a005455b80b91586193c43d801107960f548fc4011802a2adc05c8ac310f600ec0298259156a193c55d801118be2afa008c01500a62ae455b80b9158621ec01d8259156a2b045228d31151a00444868a768173014c55c8ac1148a02e409d888d0172005455b805315722b045228abf029e2a3408381f70e8e0cb455083851722283a083ca4515822ae401d8053002a02e40a78a8d157e096455d8a2b0ea204cc52f91b305c206e40f7864309321524158832d06661ba4083838c85631c843698c5d0f4e1dac13241ef86d2014c3908a45190246420dcc79711ca1b74949414f912204ee0a7884c8267014c01d8751157e02e4560801515762ae45228833026604ec54683752282107444888b31ada0444232413b9456005455b888500a61c841708cfb145602e45608015156e00ec02982590e422ae452281b90c86126409d832d251a14641bc8abd141e0c0c1f5903a8277014c55c813b148906e68c8813b8da626f2099c265017b1af44de40b99582014c01d8abb157229141e583d507b60f746ee8a77151a239405c87a7017a099435e90010ed6378c2a38519257e07dc1928a2b135a3dc452f40bd951a1d144468a2b0a9e208417f89ad0056297a05ccac100a61c8401d8abb157202f455080b90ff21d1444686f5168a07fc8d98ab30056253c172868b000902e600a80bd15422adc5608a4507aa2a344448ddd0a6a0f2c53b83b50076014c12c8ab50e422aec4b489e913662afc3a883e50172297c906839705121bcc66684ab026902e65228ab903ee00ec0298721157620cc1bb80b9182a253205cc1bf017228a44de40bd802a2b0452283d5151a2ae41e58a77076a014c390803b15761d1c3a18a2b157e327c41980bd182a0de465a8354817b2a3455b88892455005655c8ac1148a0054052ca810561005601d8abb1582291456181b9002a0f2c1ea8a77151a0fcc47d4015827629145608ab906262a34561887d00762aec0dc80a5002a0b7a052ca4515822ae409d8313151a07bc199832d06f24514507803b15762b0c44c8abf0c7618f483480a5026620b435e80bc82670d245d7813283df291456081ef15710c4e1ba832d03df07e4602413b948a2b0401d8abb03722b0c02987211572297c09d83d9157a2e547a88a2a83732b0c3d8900f157d04ee52f8a8d01cf0fe447d405380762aec55c8ac1148a014c54680e70f061e343cb8abd1bba07bc1588ac3027628ac0fb904503710ac6447859683df00ec55d8053151a0ac41898a77087e0fac21381ef14be12dc8d9833c887f2b045228ab9062629dc00a80e70f1a00ec55d878304ca211c55e43138562014c5468ab91582039c3c68abf110e29143cb8ddd00762aec3c18265157a343c472877509660fac906883304c60c4c21f87fe84c7030413144b380a62a3455c8ac101ce1e3455f88870f062af43ba803b157607bc3538a2a83df0ac40078ab5156e014c5468ab91582039c3c68abf110e23940ab8a450f2e37743c18abd0076343c3ba8abb12d227a44d981f7208a3bbc52f8b13070a283c3ad8d7f03dd0ac65608a451572039c3c68abf00a62a3401d8abb1586229400a813394ee0fcc02a40e780a62ae45608a4501ce260437181330aee2b0c6028ab7056229dc5ab8553156a01c40b48b7507230fac47e42b195822a345228ab9130215dc56186e503e21b8c1c883f305624b5c90091e72616123c296857d010e2522158ca8d158621f401d91a08267291455c80e70dc62b044c0805302662b045228003180a2292099c053151a291455c80e71cd628ac1b7803b157604cc4de90f282672b045228ab901ce26047358a2b00a626f41f5803b15761cac55c8ac1148a297c9068c5d14ee1e9c13283cb175e32745b740e780a600ec55c8ac1148a039c1588ac30aee) (q (ReplayFast.packedGroup 6 0x1cd442b828b02fa362445b866b123e06b4709810f0892163c8e447c79492291c5108a3d14824c640078a5711f61e9c1fc8a050f8e290c5dbce0f14991f1e5208a49148e2edc3fc8835001e295c43e89dd133e01142fa87c714a21f043df88570c9205f42ec92f10cd51f1e520800f14ae21f437689dd133e1d54675840b0f8d2ede41a8a532076292c6368bb691f7213c1fc88fb148126e610c89b899bf07d412a4cd9852e0eba66bc2cf22753336437886d08522eaa662c86d15962eaa234d0a909262b2c00241b7836e119423483d1060132d636280f2995f198406b85c28ca720c45d984fd0ca600123adc3850eb51f8e26087e2993f19dc7de4c93907219ec7924c879f321752640c3791ce12ece3458bb28b3f168c2cf4c73912632545d5886c97d320d45f44c718e7e258c17e8c550d8a32aa62fcc37106e03cc1a886c50e3d3166160800498ab1cfc10f871897f720dc4158e8e89e7274c5da871885e7087c81080bf0e7a2fec8258199000a274c16082f30abe13cc40f459f912a167a629c6850d020012619c3832092030475384649837106420d800488030c1c2004c15913e4124232846303760bec0384c09975621ca1e5c82f0faa1cdc6e48895048a0f2c496485b9cc60dd4208885b16823016602819315193016923819302a12d2e4138b4a97df225c6044be98bee13442ea4bbd83da0cca29fc69d0d3e14fc7b347c3977a1f0c75d442f885e21ba5e9cf8306a92f2e39d8258977319941fe885683df2f0c0f74b719a8a01f20fdc1cf03f52dbe6cd81bf1de22d6635f807c8917122c3dc4b19837a0df4234480390662c62157c5951856200c79482af11912d5e7ad8ad9043637424c2c2fd112a10744598b57130a06348354b57883a0dec2314b2b87fa32ba593c7b707f62152090c73b024237ca0c8c37f0c02064258cc88f085e3e345d5887096271b14363920e960f36643cf47a58bf23f52355c0411cd51aa62fb84cf1b1e175431a87a485db18d47f486a90d560bb256cc5ff1b5d10ee574859516090d861b0843a85ab0db416a44e39116138a28bc5171611285e0078a168ccf16fc3334ac3a3da477a55ec33718e52ade00a8b5893c717bc4f1474f85861d3a55ac31117712ab60a3935c83c30c2c0f04263860e098a554c00f20292a861878bca92870c1c4a141558fbe316205fd0ab23d901f605f807c8283050403e4147828e01f2079c0f300f902de05b807c817702ec03e414d829a01f2054c0a900f902b6056807c814f029c03e409d813a01f200cc01902a9054600c815081f7006407d4017802e0552546c01702a103e600b80f881ff005c07f4a779472022c5574445960a28e454e8445155d28ae50e8a391e1e2aba4d0c8310bb51bee3c18ac109ab1e0c53b877b237628ac5828afb0e4600443ba84d50bc217ec2fb85f913262ba44538aaf0b2a30ac50786a10f4e192461c44d5945629dc0088d990f0a1e0c3bd86bd1392126c24a8a8d10623d5c50b89f109aa268437d4a8da37618e45078ae894ef366400186391456000c3bd878314ee2c1457d8d990eea2a3455046fb8df61a2c8334aa195d21c8c55089c909364392550cae90e4617e48724a8d8ef61e0c5828d990d7a1e9c82988311eae2a343248cd120b631c421086fb0baa177c2fd8ba48df700443c286bd1fa61bec0ee8772951b2ba454689c909360b42546cae90bf20b4253bc87722f643d4785923d1cb928ae3c18d99145618e45604a2b8f0628ac50e801115d228a453b8a8198d22a7253bc783002228a4574877b21ea2b445158a1d0bda2b745078c751a66033c53788b314a928ae3c18a2b234a00445148d9923d6000c303849b1391297e04380830236147a515ca2b1b3128d644b8f8d03dd28ae31c800294532b74574864b15a1283e65d8b2a93e33f3425c49e5960a2c2457d8add19822b424f0d35b16110fe61fc8a3c93af35e42ea499395d22a740d68a1c8ccf48b490a85c3181a0364506442f9f1a10bc33341e183e207824c8cc3320cd1d8e6498d4300f90d263278ad880230d24008891d0ec60d2435e8011248a1e0c007877b160a2c248878d4d15f5004600783490f061dec3b1913f00521e1c5848a8723b629bc4c08afb1906004488749819612414c42a40118d7a00442958993099e4a048a5931a80231af441a882d0d2600423f7c8390fde3d0403e45178f622b4428b8aae91bb3bc45fe832e8ecb07c452a47638f0e3d721a4c78314a900a63c18a551b3205143c383490eca18843c383490ec636640a287851de60c24925800f19fe001446e80290afe12e463b8e3f232224b436e871910750d2635e8fc1235100a635e8309001e00a425c87851b323bcc897817325320d2406649778b764cb480c401d82e6257431680bf052600724b4c83306aa0afc0f7494b8aae1194231816f053a01c2423c5bf0d32192c423910a92934274868493b8aae2132497c0c507062784821491b8082146a423c00f15b51ff606291b88f7319046c347b3833a4d423adc0c51d2d1cce5718de915d51c760d586a08e37274c38c43f994820fe452b414994ca337c53040c9829218848b180c88293006404281488db720ac186c30b06191b4e2358463031e3912353c5d91d02049231ec4cf1a750ec61d8924b04fd18ee4ae87991dc1189e165822e8c1719e461c4305810a) (ReplayFast.packedGroup 6 0xcc2f785f3135e377c4cb4033934e266c1b780331b66265a019cb87136e269c4cd836f1706271c01b80330072270c6ef86bb135e1cd42728bd48b8f26fc2f285c6970f2e1c7204c359706271c35d836f006e00cc01c8735011613960f18c4709ca273424287370dcd2f5601b80330e6a08e25c3cb83138e26cc2f08b3f8bd226bc85b89c2934f270c5c189c7106e302c3d386bb10fa312c8e589a68d2f13243a0837b0d2e2cfc61a8cb4937720dc5c389d317a90f663978e1081c3225c1ec80e08b8f00d401c85c718ea19544dd89d4987321bc61c9131176500b60168e2180562eca6d9c033006a17cc6d945938d16164a708c4dd0bde384255ac83906fe2ad25fec6e70dd620ac36086bf0f3a2ff41994ba983ee0e0417e87451de2096c1298e1b21ce48cc5e890f9009e04645d44e1b87021d140fb82fd04b63bc482483d30f1e2d0c37586bf21a61264348804e9707267c4e889c317061c8439187290e5627344d7899b0f1a07dc6fb89b29c2f1afc4854e0f9bee07d44ae4e0d8bda39026ffc6c10d7e34926fcc307043e41ec1bb90751f062c4c1974ab3a2fa2aca5b0c42b07560eb409e8ccb028e1b246f7858d16c21daa6fac14f149537be13d8273028e04f42908070992b020c0428abd087131ce5d990c897c720bc1fb48239046206c14e8be287ef224c6398c950fb60fda5e8c74703ee0cb44158bd10029344e5e680028c13050403845a5837a0dec30487470096344c89985a502e601c26f4c3770e8e2dba6f0c7d700fd37563a38d9a9ba33d540f98fe89b870c1c1ea911c93f720cc1838f6e93e7193c8fa49dd93ba27ea4f4c63520910c06361877b060127764f989dd07f227a26d7c48d0b79079615681e48dff1af437f4d89860e3c226c3c01501010aee35e8011057625126bec7911fd135b692385de815f19e444b80af1ad935d644b882f0fbe35926b6c89710623c2c68f80049ad3224c1ec459f912621cc4c6859f05f63fa26b2c86f10da107c5d54cc5906633126aec6bd22b1351e3a28f069a7f15ec63f86e89a77165467647b3a6b21eca698c6c3060126ee00789ba89cb1cd4272489d913a3612032c3071eb601940bf4d2d891a3ce42de4d2b9a8601f23dcc5bb0b6a16223d0c83909751d8641a87608a9b17e486385bd1392013403e807109821532202d28b01610b5637193310f410aee39c825885572c2452b8af504c30fe4001417d85b20aac1f787af04c20aea0afcded0f71016e39a804502be016c02c840510aa215c0be82d5056e011439a8059012234ac59944058e6a011420383f3080a38240488d2b919e35bc11d81cb0049057e0af8161021d349605d85bc9a2f006c3658b1895b72b6c3278ae69a2b286c54d8a6d06c62b3a687c6bd06522ff46cc86e48b4b1694686c4990a11341e672808718fd33ee27881248a0b129c2824ce19f9a20b2666c307268a0052636c0c50b112ede0d6836d02192d6667087f496530a543b74b198eda1dc42be852c957b0eac2128423000922b603785572645035e06b80d3115926d6043915092cb021c041811b26bd23c6478907a924301f419748fb90561b1c362807d09e923ce36286c700f91b4e4ae805f053a1b4a44ccaed15de1ea457847c78da216f23dfcafb160a1ea458047b7a0a62bea180c7cd0ed9038620e837d037a2c64232829b060203845654589866207e459085bd065e125400a43318662162419a47b5953a2a541fc8a408f2f192c32a89208cc3197433088cc8cd702cc70b45899056341c00a43f992ba0f6c1fc42b59e1e0ad404545618d822d621fcc64112ba23940fc83f9066614f64158015097f125437443f992ba07e432088e50b761ba43f68b58868719342c4869c851f01bc3cb8f74807f28f4510828f149e00fc1fc915c807f0d0c5248a5514420a3c5278a05147a290429e87a7148a00fc52589ad1d4228fc5238561111a399425f8a4c8ac320c461c886f08522eca01fca4f1482223c7258ee3007e399229ecf7d147912fe26a8d590d7a22343b689b10a32379424d875086870a3c5278a21001e0fe48ae8a3c851f295429e8a05148228f41478a4706c628fc1a18a5707f221f45d04343905e0d0c525888f199a1fa43f583f797564bcc00243439d42291a147ca05147a290451089dd12aa267c25f8a5305c21cc444383430ac2292c94181ad20760fdc1fa83ed136a2e6c147866b035219242cc8a448cd70eec0498f3718b50a3e4438731051e31043d38bb68ac320d444790470cf225945948cd7026e000a1a1ca41097e294c4438a210e6214f45028a3d263227744cf8a5707f223ec811866b0f4e37bc3db87b514961b0c42b8bb90c9201d4479834314860114796828b00490d0e2648dd506862d2225fc53d147a290498c856114ae23ec3358a3d106a1e9c5258a4d1132091425f81ff157a28fa335cec71481158641a80df0faa22344b289230d1a2ed41228a4c8a7b292429e8a3d140a003c52b8d01148114f65238835144228f452093191492003c52b88fb0f4e0fe450287c70bc219ac361882d0a7a290c6f585fd14a640ec525453d8f4e21f44ee8955133e011439a8eb119d6102c14581ff1692129c26784e709ca3f342b0853d147e2ccc5ee82d48cd7178452387a71492003c52b887d0dda28f498c8a2113ba25544cf8a510f821efc5db8a43008a)))) (q (q (ReplayFast.packedGroup 6 0x2b844428979142a34d40d6903b07d621d45c887a70ffe1a8c55383190a7617e417283bb02c219ae7d485d880932b844428003149a08cc7c881f3142a34d49198371035a299c5c892fb154e23242fc8cc71172176419980490cd5101654a8af115c2184c3858af5080a3f8a28ac6fd0a2910160018a4d018a405c4258aa70ca611ac246808316723d5c199815303aa1012385cae115e222145268003109e30f4452848b15dd186e0018637149a18fc6ee80110c2642f457a82491a26186a381c70315c1186e570887b149a004430d830912191c0e50a8d3518911bf639084f7161e42fc26487eb26ed188e7508a668c4306944d1461f95ea21ec6e2461b94fe3c9c54a45d194fe40d454a44f997222bc2277cda314610f9e365877087b326f44198b4b10ea0d741bb870b045500a6014800280230044001825f8c5a000c524802987f22b5a008c50b00062bcc56e800f04be0044964917a80232bcc285802904be003c584885500222c04007800325924972159c003105615844ed425f8052000c0078af314aa0acc311901904be443c0fc84ef07ce4bfc12c86bf0d821bac310924709f10ace014864904bf003c58480030c46445a014c00f16122bcc52a800304be0acc01491d323b618ac80c81f9223d0ace1f58003056640640fc91850ac24bfa159c3eb0006474c8ed837513ee40645a583d884bf29540078b090a26097c159451386120c1c8ed42b3801e2bcc0088b0116120acc3ce925d1e022c12159d29b0005097e001862f0c920fac0078b0900062bcc52a879d0c42188c02f89772032228488790c7053a0a5c6618f0308ce474a0c3cc3d0aca34a41f58187109e000c30f82b3116e237449285130c2625ac29c85d10c3623940ab825f117d187e3ba87ab0eb9097e12e825f12be3c1430ec6371495186e4ba85f712d9174612485f7159114e656885f715d1009e29c802689df1aec97f418f8d7e1b043484181906e302a064c30f0192001208bc78f0dd500a60148117203218ac30e937316d201f208bc3c7203100a61848117030220b457984950052174430d4029805212546ad8005001e188c6a441818d7e2bca08bc11720320c2457986bf092a4cc46c7882d0e06096208bc61f061200a480c8621078e492c6de40c9884a4bf2047c117022616f2014c62d15e6052c04780291f9a2412014c0c90052487c5a640c9892a1afc00d808f0296020c97e830920324cc45e584a30dd20a8c66c408f833a40640648181011e09640ce814b203203240c0808f179616f42128415138606640c7862309de422c40a86fc8303052c80c81990302467c24a80291f9a27b405846fd8b6a422c30744ef89de255c2678fcc8193052c2128415033a40644e185b70b76023c12c873901922f2c0288389254903260a590190b76023c2db862f1eb23ce406489f10dfa4b12047c085266230fc35f808e938718ac9b981f91dea319c2dd856117961b9a4dfd18d0005084e10988b5119926de00488cc936732e456349af972228424d5c2870121269e454887c80b7232443e40338066277402d46618066277433040d78066277406b453f8066277429f42af8066277415744b393ba00cc259440d8066277420649a593ba2f72172c03305c9068e01981a28adf00cc4ee856e8f97277401987ca8daf00cc4ee86d686c327740198360920f00cc4ee890689c700cc4ee84e29183277446049a3806627745bf40918066024209ac03313ba04d24cfc03313ba3e9a1ddc9dd0775266e01989dd1b01265e01989dd1c11262e4ee80331b15024e019809287c7277401983e2801300cc00448a9806622a246ec03313ba2cca466c03313ba2332464c9dd0066232245bc03313ba22da462c03313ba231203ac03313ba01d202ec9dd00b9230e4ee88c2917f27745a8487d93ba22fa3dcc9dd1b591e5e4ee8b348e5b2a4c3cb8a8e8e4f1cb45a2471f9b6a28c2217c8330f9e10ba120c015060e1c7c31e8f4b048e090419a44ff8e9213fa2e7c5cf106a13245d9868d1daa1c9c57946b990a61ae45df8b3d14f91ae64298c7d177e2cf453d45cf8b32000a24bcb091b2a2a1a0dac20915f5049e0da80ed024d00e644a85cf0071119615e898a872b000c30380c508ca412424b85bc82b7181c2324139872a0e6c0ad813888cb1ee48894321837a0054414838310fa359409386b906421192235c0150c0e11aa43ec8291ad6347c58147b9802a11ae0628dae88cb20a444b8d1f08d63164232467b8cee19ec0024033806627421ecc1f90f721ba201cc481000900d600a88dc806700cc4d589b31706271c4e18035007238041ec89cd1136394c39b85c7a58e0bec4ae43d9806a26fc5c189c7138626cc01c8e0107b226ba272c72f185500e64e189b3006f1e644ae4035938600cc4d289aa806700cc4d18365006e00d41a0403389ca265c01989b70b8e2e0c4e389b3006a00e43028b3f0b8913960198e0d136d00ce01989d509ca26fc43e899706e236ca43ecb83138e20dc4d985fb1b62424463944e5806627545c189c7136619e409b8be9214603d49698004806721f44d3899b170e26dc01989bf09ca265c4cf89af0bea30d44e1499f936617dc6498b83138e20dc26485990b66327c3248005044e214c3d38b491ace32d2272c9b30bee324c5c189c718d6355c7ad899e80672e1c4db8b83138e) (q (ReplayFast.packedGroup 6 0x13543df8b0114722bec582911922422d3c5078a6f03fe27ea226c003093616f42b08fd4886300443098049000617e45148ad10c0e0f8c0ab85b700be10c457489930d0510c6024843114a90f8e0ab804915e6000c24d8a550022184c41e83e30b7a017c2fc86030c0e460451484319b123fda1f1ca550006031c3ce91bb21ea000c30180c70f3a36642b090d71faa2bec3df86dd0e8e18d488f92cd1471055e0248af30006126c52a80110c26055c1f184310313031c2b0818900e110c61f188770006126c52a85bd0bf2180c30390f52252460432290e9209205a4413882b0d7e1b0419780b106ea355476b80fc87c721dc0018a550346380424d806f07c6209c35f86c10ac215342de86350a9e181c87a9129230201343a185031aa62fca1f1c00321d23fa487a41578092000c5798a550346126c00886130a16055c037843103e2153456883e300fa363c2538fe9172e2ba21f1ca5500de000c57981a30936184c21881f10a9a2b442de86350bc2181c5748a290c322e5c63a8ff7025e0f8a218c00315e6380457d8a55034628e424d86e91bee1af4360856121a61f1c3a187bf0a9a180c3038ae9145228747be8c6914de0dd43da415780922bcc001849b14aa0044285815708621ba44158561066510c60018af314aa068c24d861303f207c4038854d018e272456885e10c06181c0b48ae914522e5c63a8ff707c7129c06783071b1e02c20abc0490006295457981a314723bcc82481570e8640146fb41a383ee1d1c6fb4157809229540018af31c022bec5829049153a3bcc54383b50936137428589ad14de068c1c581570d32412454e82e106de3bcc1da844d16f6264a1c5c3f11b45055e008804914aa000c5798afb13f22c0457d90e102ad068e35e91e70dd1055e5828b010f7e143c2868e691192249a024c04904c2055c0b0c61d0005055e024850b00061a640ab85e50bde05841fc8a4282c3000c2f0849b0b7a25741fc87ed2506291c1f180ba82af0124008850b000605841308a470716055c24d85f9216e16f44ae88450fda0f8c05d80a9241e068c529889b0e86383c803803f071e3bf20d1c003017628144ae828310ee25543fc84310f6a224452b864f034510c634c843d086220c445243e38982363a0abc38b10ee058428580110092098452389551486055c1f185650c9e194452b83cd111a2904529872f0b2a187c528850d0c461d5c35181ab0c35188e2ca8a0309c5187e41880030d7a1dac3b8815509721f940ee895d0526146424a8bc50b6a02b42ed43e38a1601241308a4302ae0e2c43b83e314a21af43b587a70c3e294c44692308c3f212c52143e3809205841308a4302ae0e2c52386990eaa187c311889b07c5188e52b88770092000c4528c89149e1aec41a87370dc640746dd461f80920984521838b111a173e4258a5282af0e2c008804904c225543ba88e50f061e340ab8a5114a6143c286861b07c622442e7461b92aa193c3288a57112229044d192b08717012400180370715173e0d08a4087c7294c4428a51187a295a1c5c84d02c201241308a470b9e000c6f68a3f0092127447c849509360ed46ac8a5112ba16d414f838b07c620e48f6882c87c729044aa8011147a0fb41f18615072d0e2e36086bb0da2403494580f3009e395c1c592e88b9f0ed400185cf11f240ac5208a3f1112257414f87ed0dd2209c35f8431202e28144418c6907d60fcc324887114ad10c62db920f017617642188a048b9f18fc0014515947640d451244b79726274c7d5800487c31d0c6fb43cd800622441ddc3cd109905860248003006e000c0b087b507760f3631f88f887770124008800302c21ed41308d1314a60eec4428a431c02293c6608d3714ad0eee5928a528493126c35e8673074d068639789e30c4230a20b0c8890022192c024850b00061a7c34e81ad0a6e156c0b083f914090586444864b0d3e06ac766826102c206844ae800283430ed44aa828305460f3414a88bf147e23741f783e314a21af43b8416191121a7c130895503563b34001895d05061e6445f88dd0572295c6188a531cfe290c24d86070fda34942e084a71b1d01260088613000629344bc863f12ba18dc6ee828315c201245648d83161a058454a88890492031430d8af10c3239fc3418ecd0d3a04bc55381a10356024c2358f3f190228c425b937314ce08141f0833c8493000c31b8ae102c22a5444480490022184c6c1870282c3000c31b8049161a00443098d8315922b844ae8283149a25e46898af1110a058450a824903462bd2124ca1515c222445c582a11b86188a0b0cd13000618dc02480110c26360c5708a4d0c7e37744ae850b226e031488983831056400c19a884d23ce224430f4049800618dc570895d0506293400886130c362bc4024816104922bd41dd90db10962a9a1ddcae115e222144bc8a151a6a068a18cc19b1749068e15c81a9034509260018613149a058431b8ae115e225744bc889116da2e2c5778775052e0a840b28a7f10962a9c2e788991335058631b895d0c9209246008831112221645c5892f10e2177c631871105422e942db89668093186c57880030c6e2b844ae8283149a18fc6ee86410022184c54a84050c9215941248651106201240b080c5202e17ec63185d908ee4a2c00a8bbc82c32a54518836f15e244e400185151062) (ReplayFast.packedGroup 6 0x12543748033053a45ec8dd884f01020e04414816d17e621ac6b2402580d601bc52a81f710ee000c00a8d871ba246ec02787450f3a0be46e489ed04aa2e7c40e40098092055c5798a550022000c01281f702f2127424a8d87002a2a746e88a1d009e0dc40048ad10c723fa405181bf0666349c5a38a6f076a2a1c74f83ed183a07fc1cb80cf04aa185409b873b0e8a481458440a38506012452a80031b0e2a7400a8af303ee2624008856100fa07240518a6f02fa069c0f0925f04ba09c45438b0107da144428681350735069e00181ff0432091c57d9305160e1efc37a417d9dea47ec74f81ff24e900260248a550006361c54e8a1d06e2055c0278af303ee05f405980c700fa01c40e48009014748cc1bb821724e900262df804902ae2abc50e85f5131200445378ff701b2185472c84a901460024330417d83ee06fc6938a6f06c62a1a0bcc04914aa2bcc01281f70d32055c5578003189e2bec0bc86e9105615846e881bf265e0e620bcc0490a1629545798025189e000c00884d51602143c52a8af30066313c00184d50f7e2c045828afb03ee1a642ab8fe900be0acc822829714de05e45a7917f03fe129c0f0817c82f32bcc52a8c4f15f607dc4c490e70732349c54e8907150d00ce0fb87450dd6017c5fe40258092055c5578af314aa000c0128033026235f434c83990006295451c8af30b7a3fa435b86b503f21ba46e4882b15f62d1c64587268263000c06385610f3a0a943744033800616ec0128131009229545798003092a005424e84850ff2055c0288a390d322abc4c48179143a01141b98dcb00ee14dc2ad859b12520aa46939173150e2a741c582830f2222fc6e48033034e2bec584810d12561d9a1c5cfe9000505e65798a55000618141528a5500061ff4693833322e629bc56a8a87076a2a741f68ea3183904c60248a5515e6000c24e8157155e17842fa8a1d18da03146be837907063fa40fc8dc91a4e45a2012c0491472055c5578af314aa000c58282a9004a127424a8015026217842fa8a1d18da03143fe83831a4e0ccc5378a9d150e0ed44e04131809229545798003004a125400a849d090a055c5578a39160a04c41548567131200441c580b3018a031c2b085b900fa28ac50e81c9019e01141b981790f3e0adc03b8751094e11cc87780d715a10e2e5798a5500060cc4693917306660d7c5438a9d076a0e2c17089c11b4629bc1f787fd119a287445a804500ee367c3788c46804b01245798157155e04c4154844d0006295430e801102f20cc401286050b790096024869907320d7c0018a5502ae2abc30e8567160a28e40088a1d008a0adc0c38d6f0476072c65788dd119e00941418fe88733000c29c85bc830f01240ab8aaf008a0d7c2b38a5500061fec17084e909ce1ed4237802706ea245453788c91bf635fa0bcc567160a28e45578af3131202cc06280c7145628746cc80cf008a0dcc58082b7021e143492e87a902f204dc46e88cd15a2245c45a80d919da1fec6cf413180921a645798a550006061c152813082fb363c03e41318eea055c0248af30006113424e804914aa2bcc00181570eea113424a8015090a28e455781312092447c5be9173222629bc05980c70ac22874515879f0bea033c06c875115a243bc2538076826301245828a39153a2bcc00181570eea113424a861b0dca1d443ba80490022142c0018131160205545848d11189614e456891b7150d04c61b7853b0092055c5578af31312295400187790eb204c405980c500fa287424881c9008a3cb40878025034e23bc461413186de01244c48a550022349c1998a87076a0e2c0be8399026212ca30dc049160a2bcc4c48a550022000c35e86c10d761584580809d15f6349c19985110a1e2a1c1da838b0f722442226c6e91c5e1baa0c3c04902ae2bcc2858003030e2c04226861b1b9a3fa230dcaf30d7a2954001849d0c361e1c37f90930ea22a1c0aa8b092232447c59e8a6e8c3729545798003092a005424e861e889b0124154caf314aa0a94001418780922bcc52a8003030e0a960fc8fe8830f1d540248b0514721a640ab8af314aa00440018187054a17842fb86050a721d7488c87ff16ba43f415486bb089a1ba4537830716f90a960c380490c362bcc52a8003093a125400a8003054a187e03891190863031c8b942a5960a1d7488c87ff04ba41241524187802214443aa815700922bcc4c48a5500064c240c3849d092a1b54038801505060a8c14b83330166031403e8a2b143a10c40e481e114de07fc0688a77115223b40124187809200442868511160a28e434c8157155e2954001861d0c36181429c875d22321ffc5ae818705520b4c584844d14de0dd45f786b11c0d186e001804914aa055c557861d160a10c430d8a6e8c3b17a42fa8ad1218e287230dc0491472004428785110eaa055c579898914aa184c001875d0ffe2d7489082a915f62c8c50e844d15a216f441a80b30d5228ac03e80d501a207244db444d94722abc50e804506d2262465780d9096628ac0ae810c886329540019119223e0f8e0378fe882af01245798a550006126c0ab877507c610c4301844d0e421b743a187390e8e2c8c5828afb09aa1efc51c804d16023df4537911916e6447c25387f688630f8c0ab877500922bcc0018a550022184c5748431089a1c843a187390e8e))) (q (ReplayFast.packedGroup 6 0xac50e836b046601141048b6318ba0e342c58a77068208ec0c1866d030e10f44d540f181c60124008800915d200ac50e802714de055c55785ef004a0dac7508ad115e6295430986490aca194465d883101e22bec0da8a39041239dc5008340836b20c40278a1d15d22abc0fb8381153a264c2cb80130e8a137c37b86f303fe1e9c12a82d311c2112a078cad110622abc52a86bb24fe06d451c83810b2e03c474f41b595a220c450e8a6f04660e3409a8341067a033c1f585df20fe129c6a541358dda2b444188ae903fe081409a40e3809200440048ae9005628740138a6f02ae2abc2f7802506d63a84568800315e62954309833103c607dc53b8a3903fe08241028d6f15f620d407185650ca232ec09ac8b7123e384c21d87d50489038e001833103ee28e450e8ae91312184c0d48dab01c62a7409a82db02f3235c46140e380060cc40fb88350d762ba434e843b1ca61cdc322830d1ae500ae00480110c2601240ab80e314522b4452a8003018a2abc57485ef15e6142c63a8b970056033c25387b51b1e0e0c00a905f013f02c40978618805701240ab8aaf00122ba42f780110c26038c0138a6f15e63b1c584802b013e47ac417817c81c7295400180c515e6405c2fd849d092a16243228015070a46440b7805103e24a2c092409f94aa000c0628af30c2619245148831202e17ec24e84950bb2191400a856b251500ae024800915d200440138a6f02ae2abc2f78ec71612295400180c50c262c1421d802b0c9228a441890170bf612144a0402b80920024574815705a1009e012804902ae2abc0048ae915e629540088613000600ac0138b0500ee069c514884a80ef2a745748b911439009e024801102ae0024012802b153a0cdc5578ae90bde2bcc4c48a55000604c451c836f02f220cc0be85bf034e28744c98045176e043c04f802700ee13a42b184df0a6e19245d9813503520a9c46a88d7118623246fd828a804f11c40138915118e438c07141a7818a0de42fd858882fb2abc57485ef0c262b4451491eb172e1f54253807282f301240ab8aaf00122ba42f78025002200ac54e800314aa2bcc0988a3906de184c5848cbb17720ae481a88fd10a62a1c1f585671192235409a8379060e000c0bf93011ca647aa09acae9143a264c02281a9016904c63a2803386ee2dba015ca55060e2abc57485ef15e6184c00183751ae6028c24e8033037e0cc40f185890262394c0158b09197604d450e860f14ee20e40ff839106a904d600190c723d504c652a8af3060e000c1ba8d73014600cc24e833103c606fc5578ae90c262c140988cbb109504c64fd81ff14ee28748638a29166d028e480911e8067000c5798a550ac20c1c5748aaf0c2614d4019843b01460486419882c81472c140018af314aa158421e8307066e184c58480a302423dcc4f240a394aa000c0628a1d01662abc2f78989147228ac0228e0b19da36dc47e89170306265c206403380de295400180c5143a2bcc2b080b3060e0dd46b9879d1ca6358c7b58afb03c628e415a8833107232ec7b08ad0804b00240248af314aa000c43b90f522524604012830706ea27ec6b9879d005603142b0840f130a1e7c39b822b03e200cc896402b860e000c1ba8d730f3a27ec0df8d8920be4124729854f235e08aa012c0090092460487a884102ae2abc57485ef15e6295400886130a16000c012802b0d8207c4185917300da00ce0378d628057460489490f5155e2954001802b15a228a401986451ca6303457d403395a229bc8c0912921ea21dc5578a55000601b403591a300a200cc24a801522e645943708a1d079617ac57d403380d601b400185bd02de183c8b283831866005458181228057000c5378aaf005601b401985bd202e05a40b780a31b1e132c2e685c912e612040cf90a68147468c51c8a6f002a02c406785cb1f6617341a0848119e606d2019c06d0006125400a91730db23d5a015c79d1062000c3228e530a9e2bec5d491af14721b3c0158d8f0bbe3ecc8df8004804b01245378009230244a487a8157155e2bcc52a850b0006031c2b0879d1ed60f2c51c8afb1cf22b44012807d1b1e00ae2538e76804b20c4349400980922bcc0048025005600cc52a8003092a005424e8a6f147216ec7f489db03f2349c8b98a87153a46ec6e489ad15f500ce0128841107e21dc34c815700922bcc52a8003006614e45688399218e04c48bd91bb060a3fc409b40338022012452a800314de28e40ab8aaf0a16028c05980c500662872051c5bf14aa2bcc0018fe903f218d42de8fbb0c0a1a941c68ff722e6197c414801516122fcc6c74033808a3caa015c00910ee012452a8003060e00ac8bd91bb06ea10744b489e908c500ae0248a55060e00240128a39107e055c5798003005600cc1ba8d730c6a01c2019c049001221dc7528cc50fba1f6c051402b94aa0c1c43b8aaf000601bc0fc87910ffa447c6e48a1d1d4a2bec0228033090a00ac982813502f220842dd8b4682f32abc2c384e882db10b4228413580061e9c405813500cf17dc0334135955e1c9c568402b8f220c1c00185610da233140158b471a3a028e5d588fe8067000c09885bd0d4a33143ed88fe804b21dc0248af314aa000c012830706ee2dbc3a2917b03de46ea012c04915e6055c28580031fd229540fb8877000601bc01286bf1b1e) (q (ReplayFast.packedGroup 6 0x1d448441f58e86126c30185ab1fd214240fa804c863703040c78b42846b4d0411a422f8d8e1b1434884f4845b08b41178627059a348a186d09117650c2e5e88c4f09324122178cef9185d06c60d888c511d50b0e28b8b04856706fc77e40db858a036a0e7c1cf04550a662138d22850f01145db42598d7e20c493f425386163cba0e0c9af1545060e0488ae682cb059c602411f9f92483a088c04515ee0e2c15940e99b0a211408881191b0a21dc5b6889d179a18b44ae83f9023e0a4c6e18af5240a03a435c4127870619c208fc11107aa0fe44ae862d1b0a21dc5b6889d179a047c41580150eda1dc43d38ff508f215f4002913124760b0c191831b0b7a118472285fb158a478208fc11107aa18fc4ae864116da046431682711b0a21dc44e8bcd2226020408f812722e645040f1816503064814074cdbf01d22b6a0c1cab115fa287c51d8a710412022a0b2c6b915fa28ec7be8a70824f01f4364876d0ee23fd42be81c1000a48ec161832908c1047e1388b6d1b0a2f3422a8bd700fa1b243b68771226249ca08ccd85061218b44ae827319f2059422a801d17ad0446088889d179a04645258df118fa292208cc25905e22932088cb6d14ad03a63d88348818736145b6889d0bf6211406180e912ba18fc3168849023e044408c411f84e6424c70a8b191fa6149c14385d5239e20a45ac40c38bf6030a08ccb6d149a0ad43a882f082230e1c074862d16da22746c2864112ba18fc138884905ee04642dd80bb023e049c0028695226248244028fd30222175a093c0ed13ce106c0ce93690bae20d4186411f899632f208cc2f7070e405c09381530232125423b8479165a1dc48f39369106a1d2c93d825282334a2c58c80b104da20a40028d610bb103a635e86c90d96060c69240c38c5a227407483870096030c2c6827102321b2405d928b0251046631f8271250a046480b8129091a4a2a08cc0bb09823aa2074cb6d1b0a227452686bd0f06092424d90b70c82257413888490dd23e542de8d25061a0a644d885270a02400408f81190fea44c423040c3818603a2178c6bd0f063794371849d092a18b41788b1887df190449e43cd8c7e2574316902b1dca2da21ccc49b1bfe43a2138c63f12ba18b41388d1687230e445ce40e9870e03a21c8cbf7161603142f085bd0722179458a8b0b09362b821cbc87717ca1e521c8cbf716162c542f08b9d018a16f424d8ac88277012c1c2813b0eb50e2e46f88cc86db48e460443458812391a186c47d061901a63d38068868307fc3d38244867726c4730430d8996489a182c3090689046e043808302350b460b983dd065d0ad631b83f90c5a356443b8305056a295c5248a4b0c9e0b42182c63714aa35644528e1f06020bc6149895c856b295451e86bb056a29544c78a4b14a6295c1788a3f137e25745248e150c9e1e9c78042f1931e292c20188fd0c5a292215ac6bb0b3a0ad216dc6bb0e0a1b92168c91d0f061aec00190b9092a1b8c374873b13622e243b6410b9aee1274040409982160434464815d01310ae66f585990b661cf43eb8d92856b1e3444d8e530e6e18dc2e342b3835a0db45db906f021d0a5e14b86670bc62832154ce1307262332153c44514390a968f680f31df90a5e2f3866685172ca47ed42879d561a52123c1ab034a138a01bc003006e0f32102d1ed06b907be31f895d10924b2a0f0c7470c82239470741c9818a25744248116836b1a2c27e4187810e1f6c01d41838c7e3c4a0bcc28b02f202d20abc30b21fd04d61838c80822f0e1486541098d861f843b940f1810e020c9b240e39f5e02c2048c847159d01e62fd8c7280ef2034924405b8d8a24fa024c0c5070a07dc198402ba6464b1c5ef85ac804f127408b4025853a337a008c06b00f60a645a140098006012452a8af302ae2abc0048721107a210c39a872f0e5228e45828afb03ee04c47298dc9189e29bc3ce8041092a031c54e80151ea6349c199804f150e0ed41f6844705a609540ff8e9e801301240ab8aaf15e6295400180090056016c0638561012228e4008851b0f3a010403b8b04802301240488a3900b602cc008800915d200ac50e802714de055c55785ef004a0dac7508ad1009e2bcc52a861315f6038c06a807881c72bec50e8ae9067e0d0408483eb03fe264c5d489f5160a283c16982f110621b3c668872480f301240138a6f005628741b58157155e03c402d8af313122954285800301a201e407185670de503c667592d880f301240138a6f00562874068805b02ae2abc0048ae90bde2bcc4c48a550022142c00180751266038c37b86f306761e5c47e851108e201e43e440e3894e038a048c05b016601240ab8aaf00122ba42f7802714de00ac50e836b15e6262452a80110a16000c0228f0f036a043c06a80d1035a024457d8e7716c6129c33680e39b1e15bc0e4807c812303545748aaf1d422bcc3768091026a0cec47e8b0881232abc022823306d629dc11d8ce3050e22dc048891f0b2a384a02dc01100920024574802b143a009c5378157155e17bc012836b1d42262407180f1035236ac0c38a39008a060c57d81b521c6078453b823b19c60a1c02d41e1840a07fc5688835008a2bcc4c4813511922c2448a885319da1e9c122843a836b158c2ad84e6830f29541c08a80830701240ab8aaf00122ba42f7802714de) (ReplayFast.packedGroup 6 0x42d4567416f8d9605ba143c5f1050d138e288850d134d137e28a8a2689ab1ebc97744c7860e0d6479e8efc897f1a742e0855d0a7d12d63bd86bd0eda43a43b58e0521b9083e3658f46800f083c0e680070ebd12ce1838ddd04c62d4a258c5610db22fb2254c5f91c550ace36086bb104e063c84a8379056508f6398823c89330c244198379084e098c19c8c0506ad125e062914c89271afc25f4481911a409a1e7c86f0a922d6a1cfc7cf111a1df4618839f10de40ac1e788270a9233f2195c7cf111a21bc4398821104e49bc19585ac805300a4524443f91223b5441788f7087d11e641a86c3043e308c60d8df3130e47b407a9085213511ce702881e88e31b2c36487690af615e46b68c84805300a456e40399062225401c8bb30fba3b4a01cc89510623b5c01c446f860e0dd441c89430bba118407a8a9688d3134462f445586ea0c1c1aa40d586ca035460e43cd8c820f32228c1671519113686785d4881b18141bc8c6c881717d45f043bba41e3bf405dc0bb00fa0e3a1a8c37916ea451476042cf861e2af40b2c16507650676167819d0b060012068cd95081603443cb434b8b561d0c40d434984f209cc6f780050a3a3f44304432b8aa21512188c83308d103de20980f68617227c2d185a9000a4124240841f05ea48fa0d9c17b03650b5e41788971332347c16b8d6485bb20bc44b83491332347c16bc7e900090aee1c0830a831b0dd41838c1b08c22a5c0c6808308020d4c41b81ce82b703147f483d1022d04ee0de86050c6a311482491d902b6014201ec03d0c0e04ea0e2c74703ee10246cd81c484732eac45341fb8e8e1af47ea402f906600bc950816c82df0c54932411d800603f639c86bb128a03f408e87830936313c52a411d89361ce435d908b128a3f3c07e849b189e1ce411c40fd8e721aec24d8be7128a03f43c68765023a1ce435d894501fa1dec3ce878d1faa181c86b87a5093636a466680c700be05a4197835f071a11547368a6f15a2287406c849714dd047639c86bb0936047418383111b51047641b86bb105903f624d908b12ba1ce435d8fd50c0e013408e90d70f4a126c8458be7128a07ec66681f120aa2d7c583878505ae2284063805f02de05a419780b105ba1c5c15d883708ca0e344ec80fc85bb0d2c860905108ce0e3208ed0d709361ce435d8945023a24fc2b8915483f71ce435d8fd50c0e013424d908b17ce25140fd8da91362006c0e98fcf05771ce435d90d70936251415d82d70e32131c2a542d78fc220b48aa870d0a0508e635d89450f1a2952111c3511f05057e1c0840c82931aec35580492071040e08186030bf205240078a630012185a081c10314dd050e3d788dc820718dc03140d3a0622eaa031ca5d00c629ac532810301a6281c307814314da165411c8a6f1db2224453487a909ca1dd41dd414394de42f451e40d3820617842fd80d2820729944448a6f110a296c5e68a6c81a705240078a6114ca29745318b9724ae129c417832b14da1f540398a6680c717840318a2301a6181430385fb14ca050c0a48a5d001e298c5308b9724ae129c41787df0d861c5439f8ead14d9034e03185e1140e040c0af8a5d0c1e088c418814314ca288c5338f5701a60b5c536859514de2db460b8a5a83bb3d5c41888750eda0e943b6876b257e077479a8495015a177a16bc831001e1f3c3a28e230ef630e424a89a9112a27c4345899081a7299c511864901a629b43e787450ef621d43b686e524260e9467240d381a6165411cc01314b5057e0318a2302be088e35e8a6682bf299c1118672828729944448a6f16da296a081c63714dd034e5b68a6e80c717841198a670d7a018c3e7877b0eda43a406d8a5d0e6a022c53480d3106229842588103140e183c022889309ce050c2c386490b3e4372081c0d31062298453380630f9e08cc35e877b0eda036c0458a6921d229740078a630c0a258453240d394ce018c3e782330d7a1dec3b680db011629a48748a5d01a6298408181491ec22992081c8931aca21b435690dc81a7018c0af8a6e811720bc122406394ce088c0078a6314ce29b40698a5d0e621af411985e1011618142fb8a0714c2040c53487510962018c371410394ba29b435e8233001e20bc6ba87df02aa296c3b68f2d01b6078c862844d093a3f4a045c00f14c6299c53680d314ba1cc435e82330bc229942ca8103106217ec50380451b96139c24284a70dc611343a881e30fbe43140ff808a820729941198149001e29845318b9724ae129c41787df08de4312069c7310d7a08cc2f089590c0e126c30185f9140e35c45328a61029222146578c75172e06a406982231c021ba453481e3171e12d43dc823704720b5c16e810301261a82111c78314dd057e41887cf111a057c785845110dd050e4498a6124ae17044178d7512fe2f8c34484a7033a050c111446f81b61db222ac82f0faa09148608229023641fa1ccc607073110a693792a0873f10ac21480050fb61df422a8b6b0af60e7c3b744558efa209c3b6839f873e2132228c00f0efa1f3c2498c39000a1b245fa918a888f1f5439b8da68883037c3ea892318aa15fc0b643f587461102106c20d07ea0cf2222c4210415103e1b98dce881b07dc735900b0dce155400a91a3091e3bea204c18f21a50e2e2c7869b134a11221c3c64b0d050d264148d648653))))) (q (q (q (ReplayFast.packedGroup 6 0x20e4077837f06b1082e35f86c101e508169458b54816f4a2c05b41df8d863c7a0acc07d02b1059657084bb0d4505668ea85bc824713143008c6281ff08d438a40eb90621314260816d0409032606487cf073e22343be8c3101fe0f5c07588f881ff223407f877d073e1f3c007817507be0a6c14a842920021b245fa901a81ff1df4446839f0f9e25444268ddd01d70f3c2a48fda81932bcc3e7800f0d7a1dec075876b01fe224c0648d470246082c604857b0cfe46bc63f830b1395048e3e780ff112603246b281650d7a1dec3b5834b255221a42cf9178819303fc44986bd0f9e1dec3b580eb001e43742d18c7f0192484c002842b2551032607f88930f9e1dec07590dd0b461af43b5800f0b5214b4305834b02b203241b6887318121924356826d024614543a28ab3163a129490b8c0d157503fe07f816501d609e43e7877b0d7a1dac0ef842b000a149c2b890dd10be33820efc0ff01d61f3c3bd820f0d7a1dac1a481df1c461ba43a284a3175e152477941df81fe0e7c07587cf0ef6083c35e876b0692003c63f85470af6419c68c8a54832715ac574416581d61f3c3bd820f0d7a1dac1a4800f082e22546a381050416128c69f40ff81fe064c0b283910d7a1f3c3bd876b01d6003c09187430e6e1d1470281df19ca1ba42a39179044e082c44a89531c9e114c1f5886d1ae201c44148d731c8637d433342278d7a1f3c3bd876b001e03ac0ef8ce50dd231fc09187430e8a1cdc07f819302ca00a49508227106605f2113d039094a14bc18b8961242d077e35e87cf0ef61dac00780eb02461d0c07f8165058e297c15e832b196d048e3bd86bd024503fe35e87cf0ef61dac075800f01fe1d0c091c6e51a0e388a07fc6bd0f9e1dec3b580eb1c0a03fc40f82bd19ca1b9207fc6bd0f9e1dec3b58e0503260594075874500a2077c105889512a646bc2228e4f08a62084672827d08ae1ba407f812b22f216e409141df8e8a1f3c35e877b0ed605940ac8e0501d64374446800314aa45a43fe8a5f19c9064e0b286bd0f9e1dec3b580eb001e15ec08d8c7f257103e64188b67041e09e40028bb301f105963e786bd106203ac0b2887503260e947ab419390621f3c0b2887524261dec35e876b01d6339437286e91b8e1d0c0ee917882cb1dec3e786bd106230e444680390ed603ac0078bb30d1609e43a782c518fe022c0b287431c450596702881f0e8a2bec52a890b00c1056641780730e6e08d207cc5270af24a2c2ef40eb8ef63572064c893085d02265798427061e20cc0078029019203ac005808901f209d40eb8bab17660d7457491a5064a2b42044c427061e20cc0ac835d0112333c97e4089861e109c419815906ba07fc1ab80eb0112002c5808165215e089c1628a3915f60eac395845b03260fdc8bb4193861e20cc8578a39084e0d741138afb0e5607fc324811b0326066e25386f683272ba454e8ac118d631a450e416590660c3c213815906ae03ac044800b019200145d5857f0aea05941d5816708b608e4039879d04850596075800b17560324002857510660c3c2138159011233dc7da824282b3109c187800f09fa109c187800f010e0b3c1358159076205a46024159801e109c04382cf058a3d8c13580eb0112002c1878833194a05941f483271216056435f80f3023505960758089001e109c04382cf04d6002c03681710a62056408d80f30ba6363c56041598d5e2c8456040eb8192109c18780eb02b2059474892fc82cb003c602806b02ce32a473341598f4e109c187883306ba07fc7bf87db0fd2244457d40eb8192109c1878833001e03e40eb80eb06b903e61d58451076503ae187800f084e05947b180c904de0b2400287db0b0613b407580f906fa0de427a8159151a0ce2075c00f106603ac42d8a5481d7229c55480028193109c1878833001e021404184350336064c16780eb01ea002c47f80c9075a07440ef801b02ca3d8c65285631c6a30ec1c7909d0e7641ec12a84d3250e13c4375438f8d260e3a2b1c80710121b9221ac427061e20cc1ae8435001642cc0cb8f30886b20cc187842706ba07fc3d38563155a085c21a8a390cae2bea2b1c833061e109c1ae808300361afc2b1870110321b8c67b805f0755158e042830f003620cc213835d01061fc42b1822a8adf1db41a4876a84870d5c1ae822b17b23c6c121881f114d02de05b80b0847321bc11c8874811320cc044456b95a20e4463a436d91260db41fb456795d2264c34f4565926e164c3ee80048ac7000c52a813115e511ee50f8a9f161218dc6348aea83ab16f4197833308f607540f9928b01e60e322aec3c704d63212176c7b5000502fe10f8837017e1aec5e941db984220e418781db016205340a3800508460d5c1ae91dd044e0b1455e82ed19361762176c0050d2a17dc1768bcf071d076e18781db12620d722adc1a9131515464368acb1765152e4458d9c8a8b003c01444bba6e22a5218cc015198e130418c84ba86470c8c695453f943215da29dc1ab0c4114e68e7831921dd08be415822e8a6f3a142258211177206c229aca31142a0a1c55341d183a225ea28ec0511d2d145e5478ea1141502e634e869f0b2a02e228ac76b166214844e480708a23155c2a4876e8a1f290452190b5144113f697e8c0500d6059c89344f582ea0fa20b2c1d702ca3372274ca2d1546) (q (ReplayFast.packedGroup 6 0x1a640758a430bde16544b08a47015a00843d38e650df603e432486a1035a29142fd8a0481f31af43b6876b1062077443a861122f203e495f40218b2a17bc4438e6910020b6401084af021e194446688bd0d4614ec0d68541238500862ca8887051239a42f784e700421382056cb17006e2904529888701d6290c2f78595032208cc10384e709c202b414480218a82008435140ad94a62c5c0758a4f040e2dcc52886fb0d7a1e9c0568f350ed5081e2a280eb1486293c58b80371482294c4b08a471062129c25782071cca1bec05642078b2a17bc44389551002043c32485d483a714ec351410f8b2a1a846d5853a815b06442a280eb1486293c4b08a4710621e9c73286bd1342043c374893903d620b405685151489043e3b588311662043a0c8c54501d6290c5278b17006e290452986990bde258452388310b2a28842a8850f1b2212143d38e650eea138435e84a716621dac087c5470a5a20b2075c0370d3206445208a53110e2c5c52789550a8a074c021828f021e288417080eb148e0e446fa823b047a2e5c10386f118820a3425f40eb83a62c5c01b8a4114a6221c147810f009a288402186990322293c623883103fe082451e80ef01d6176a087c0430a8a08bc01b8699032229040258747140a4a0c0d6810f01660bcc2548a4485e71a645238df5172e452435041d383a60a3e01b8a4114a6221c34c85e1051e37d4522860718922812147c5f91489074e117869905e614cc5298b17149e15442c38501094e13142608b7314a21bec01b8a4114a62884170819114aa1af451085450a320e9c0f189b109ca08dc3b6828f03fe08242bb81d3129e28f22a8ca21006e29045298887162e316c73487750f4e399435e876d047e26c428c88a68a67151458b80371482294c443822f05e6288434c8a47172e129c28085871f2a316c73487751cca29541248a4485e71a643a38e270a9e1422117c49b148900de52a80371499088e35d822e817f1cf418383dd106e0d641aa90210446066435d86c51626001455b832f08460bcc05f879322790f7641b86c7044a2f4a05fc377133a02fc179900300e21e8c1ee8df885973d6c165894285c719ec56c41e583ca0b8a28ac6c90a2909064148240885f0dd42174531a07227fa033ccf100cd14b64188a16881f2fdc20743198bf20c62019c73b00650fa631b83e88643225c19043d780d60f5a107c20f0add1106446844084470d1c111452b90521b6a1cfd21b073d0ace35f82b2864b20d419245298cee2fa2163c891058d06e641881b88a47184c322451b8c261a5227ec6130c8500663098018802f184c00b44f58c262a320a8c61302a113c6309853289db184c29844e58c2614b20a9c61302a50536309868e8053053401444d38c5600a2265c62f005112de3198028828b0514014414b829600a2259c6310051128e3428028893319bc014445b8c5200a222bc6250051114e294802888a31a0401444478a5600a2222c523005110d636288350036133c158424190560902217c30712d10e76300839c85b7006c16d41b7810606da214cc9909ad103e8388c908137021c04d440b9a8232b21a6d039069910068dd9118863311ac18c4149911a10a2019c03302910fa642286d286430c1c19043df8e7a26ea1ebc2a3224504ce41a8132801f003c24c434f8e6a103a111c34f04450f3e1b9840a854b20e415243cd910a13921d9c837096d08fe4188c3880cb0de403240d7847e3252000c00101ad0ec62a788ac874b2204593439f830225221c7cd6913090dfe037937286fb19ec8af436d88322fe2091c68b02450d4e418855086970de425942b3802a0aca1a4c88d088d04ee1c1813a856b0ad400143398d76246a195c74111e10c9e1bb8dd4864b1b1484d402d912a00b218ac30f15790c462fc87e2861b0dd420042cf8d7623ea163c3d51275017e02f894a85372ad45ab42959062275a13ec891125d09e641b8faa84eb0ddc6cd426f87022cba0cdc37f033500be600802e838b0e140e2408b8faa022a135c3150799090e3c386fe846b223c1884227906a18f210dc6bb0a350676417830c833703bc137419195be064411a8a4283230644523824304d506465208371140a292c56f8b1106be03bc0c88a4304de293c394822703fe086c0cd87a7033a368418791ed147e1be4253827520ae0fcc52b419b95be2c44113821b148620e45208371140a066c6d091ed04f2295c6bc887484f32c4456f8a4106e22814521835f01de2ad41378a4f044e066c6d0830f147e086c0ff872907e6309413a8a511e6a357a0cdcadf162207fc1af8a4106e22814077826f149e1ca41f5819b04eb2b7c588821b01de20e42ef90bb18a6295c47e8028844f0d7c5888adf14820dc450280ef148620e4444822706a60c3c8f6819d04ea177c388864924a610b48534275962247b4187882b14860d7c56f8a4106e228140778ab504de293c39484a709963cd40b68a57185a29447cb8d5e833b0d7c5888adf14820dc450280ef04de293c39488390f4e06745d685de84df20e410f904b06a620ac8f684cf213606742ef426b949617bc52088890b7e37d47b08a4f15be2c441af85c10b86129c067835320960c3c8f68bfb24a61fa4856424395be2c440ff821f149e090c5218729184d090e56f8235800629340f08a54805f2234276802e844f) (ReplayFast.packedGroup 6 0x48cc7f98e3508bd00262cc888d0bf220c42ec85d50982483c31f8891008e331c6ee81ed204a002c004896e809701ac418822701521764728920f0096194c08981e7042a0bac1284227898234b40258d3c815321845d9883105d6265411382690151089e4188bb310ca21849348995015302a46174205899217f441a87d90e7a16ac113855f1ace141c102804c85e323f412f42ef891a016a10cc54909e10096063821b0e76313c24e849500e201f410c802485cf20d46c685d485b720ac36586c912410b662228770821707dc29e810a841f083c5a042a5877e0a944c180f7000a052c5d742cd828a0b346a88028859b111c364876a83f707ec0d142c990fe30f20f5c5ff059105be0f5821902dd0a9636187e105490b2633d8a32858b1fac90d42af85ee0a8c8de42ad8d762e4a0f2c65b0cb221444008289055a0ca40f242a588a61daa0f0c5f9218e13242cc804d0a02153c2ba85ae8347078452a87470936068c58f882b0ac2276c77b429f9072473498f8356851f20cc4388cc50fb605b2052c9d312c609e400285a3014a207a146c37926010a2e3628c6484ef1aec39b83b2848f20e476e423b88ae116c038423585ea0b24410422f85220bbc21c42078e8a081a0b4d1ed0775051e1f29305209905068638495002a431c2a98523232205a40f880b68157053c05540d384361aec41787371b92022c3ea86e303e24304114807301a64d5c40f84eb1b4903c641a82b1268603d4186401181fa394c39b822b002240b46e480f1082a104c4e9892d0e3641846558459103503c639b822b1f9a3724674822b1f9a1aec19d83ad02821e7a008d02d1b921cdc35d8411106e03c416d81d1075e051c0a089d326ca01c40398573002108ae35f84950dc5088e35d873b1a11081e0fb8f6b09621baa0ebc0290161074e2fc849b1dce27241fc854d00de148a0e7c6bb239506e60628f570962405a0d2c49300f90686098804d06ea1afc2b082e71b12162418f860f0a06160426d4191923a20e470b82a4830f169c6864181990a492c0e841758106074406b4149906a0c240ab882d096e12cc362807100520dfc2ae869116261d842518451000900be0cb8152801700bc3ba8833008e002c21682cb1f262bcc29281490f4e0b3416484551e0a2bc45708a9512f2285453f8a31207639a4172854a82931dd45798525106610b443a886f112219241658a9510ee1c0a036c833085a020c04383070a8a1f9c13b882d0d9203cc1ae82c50ede1524272400b805e027c0238af317661dd44198c01002e002c3f8858100da149455c8fbd0bbe033c4ae8a9507b6019429a8ae080172ecc005806d9b622ae2005cbb310660d4c3ba801700162124032c377060e48cc19782d103d207cc4ae82f0801720cc43a816d0ab2002c60082350f2a2a542df83370a8a01947de800280cb2a9c6a08b0f0746008c032889915da0084570406587462a1451b8a1b15ce01148718110802f2ecc41983070a8a06e400b8d431c3a2dc407980b107b2177c0ca816d084e218c2bc815300d6256a00bc80303722ecc6008833060e151403287e50aee218c4a7881701ea0d5c1bb81cf04560d4400d86cb03ae1dc4272806d038e005c29f406590062ecc419887502da002c1838e1d105a1b2407985df183e13142bc86110516256c0328691022d00be0178af282870e448f1840d1565034e3f480d300e503ae4498c0881a715fc2b9907f01d5027e3ba804701a6027c20e816d085a109c0a48143123a2bc20a7c16d0fd220cc0ce84d118be177a0a1c04701a6027c419816d0fd242a42a28143065641d40c08aa7019e2b842f78c7508d22b220a1c04701a6027c20e883302da1fa485483eb02862a545188ae12076285427783b5026a2ae20a4c441111a052437782fe813f034c04f888f00f1027e023883302ae011c0a18ab9060e02ac1c888330a8a20b436288f315922b843258c75019e027a0a1c91d008d03ae10d8737260a061a06fc6c70d8a0c1c1bc90952096088a069c0d30d762bca055c833033a397c43a8fc701560012069c9bd008d02b653b8a1c80f320bc0698870808f011c0758a4a808f02b40238a43000603f45264047815a011c52980790c92037c52a40798bde00dc52088890d3a161c52a80ad008e294c1a48a4c808f01e452885ef006e290444480ad0dda25542a2872f0b2a053c6d589e30e3a06940d681750ef2050c45f805d0f5a22ec48c90b5008e33b20bac1a10f5a0f320a7c5ef11121cbc2ca89550ca21934325814f1b220abc26a88b9119a0e4c5c88175008e14342a184e7090e12220a7c64d0ca217bc444872f0b2a255435181438ef21ddc0d58247117e050a03cc4dd006e1a6452080ad0dda151442787550192294c0c886490ca219340a78cd303a61dd452280ad0d8644c4064803700f22e6a0e9d2b1079a0b643e541918192173a0bac8890bde16540e992b0815b02b4526402f911a388401740ad949e02b40c880eb02e907d63dd88e283df07bc31c879d073107be0fa8fe90f220f820bac0371496151452a888d0f1a3044651817500e213f4646829f02920f8452181ef0b5a1ca44b087451042291c3d387dd220e2ecc0174191815a29542408a44815b29540568160821f18dc00140f98dc61ba43a389b081d7000c31b8a54815b00dc5208a53110e2c5c52789550a8a))) (q (ReplayFast.packedGroup 6 0x229400980c5026a02a4028808f0496431c2fd8f131c6612848f381951e8a03b441486a6811f0c2467c827306fe035c066815109ca079a009c01b091618dc452895d0f1609c4320825f011e0344009830710720ccc3b18d43052603cc058819f005e054c2ef808503bd067e41c830701ae0c5423881e68027006c04780d10c6e19040e38d41091622941fc895d04be012c14b8353122600540ca8019010605dc0cf821511fa008c5588a9f143e29c457e8a8918d2004c106864d0716237210ac0150f9a133c120419f86b62bac5328a7d190619240cf80cf05d103464ae878b04e20fe431f86370c1e16f40ac8f131c66053484991e7238d023e00d895d0f1609c403e86c9011e491400d808f12ba1e2c138807d08da16dc31b8d41091622941fc825f0096093c19789130046034410a88fd03834c3434f40d192262bac5098a6514fa191c571821101a1023e4ae8641091618dc452878b04e201f40ca80850d923bec3fc875504be023c1c9814d060e0b7c26c84830a16185a0a6c63704be05344ae8641091622940ca81c707f2093c07d835b0032067a0cac6c90fa233f4800852704da0012047cd4115d62a945498ac70cbe2cac690899e80370fe431f895d0c6e006c85e81c1018a04d40548753011e431c2fd8f13094211dc5708f57086a318c1848649154e212c126408f87f2006c85e81c1018a25740548753026a18fc31b85b10c82097c0258ae1063e06544178157011e20ac10b82b0811f20bc0ab80c5217a023c7384195a1f6093490b8ec50949023e4178f4d1e261b1404780b1025e00bc0a9819510ea1e9c5e484e9151d0c7e184837f230a404c5dd842b10c621940a882190b0a085e2538b97159107061fc801b217a18dc50a8a95154e13e457040b9a17a18dc6a0804f04be05d419489b30172192c0e0872c82eb42f41fc864112ba097c184826b1672007403e8217204a1d2c11882550522321478281178856054200dc3f90c7e19044ae825f0c6e006c062813502ea431c2508117052b2b8448988fd15e9045e1848d27022e0dfa0bac1750497244c0d7c2eb15e905d61bf9185025e0fac1758aeb0726186200dc95d07f218fc12f86371a82006c19b904f02ea3c4c57081af070e1a7c14a8c21072506be25d8ae082eb18dc1fc895d0036413c18383370c82097c0d785bd0666183c0f685bf052a30841bf817504960d2214acd4115c2137c2e88ab1153e287c5448c690ca21934088424b90720c1c19981ed18420dfc8c281750d8a491c1f5842320f2177c324824b11fa0a52125c85715d506be31b83f912ba006c827825f016606bc12588f305920c7c19d8af4863f2bac5528a930e660c7c42a42c9907216dc183864104be09ac00e807d065a11fc2ea85db21660d1c0a88bae8497006c02586371a820fe44ae904f0e3e008c141825f18420b2457a83511072350447e864f1bb6092c9278a0b14e636ac2ad435190722bac1258a928593097c31b82c9055506be1a8830700db20dc479882c80370fe431f895d003601b42da85bb09420d4c23b8829095501b600d863707f218fc4ae825f035e0a5c1a98015074601b21a9c33303da0d4a1d1c28b09da02142bd89ea852f0fe431f895d04d60e620d7c63704be0fe40d7801b12ba16dc14b806d065f013c41a88f30956133c00a807d03da409439f89b8852f18dc12f83f9035e013c19780e7042a444414aca9f18d2287a10ac64f15e9039e5758a930e66039c53241af855640243278de71022299200dc63707f218fc4ae825f00960a5c2dd84a100360e6448982950726085463481af14b50d4e1a98332852b0a5457543998612349c1a9c1f324150a5e31b825f07f20a5c179860f009e16f41978352852f2b841c98297081d0e4e325864f15a50cbe184832e86a7244c175821515d629c47508ad2865f23cc41683ef12ba18dc135822f003a01f4812873f04aa1c4c387847309050bce15582f3065d0d465708aa715922584576434982a21b3219dc64f2485092e125924310ae0fac927907b063d092e5dc87f91a821924327824b0cc62b945098a7d18961e9c39987c112c628bc2058a010dad0b26164832f9bae31f454942c986560bc43279035236a0b24542432b94fa379c625431f87e629f45128a09035a0f3a179c31f05e50ca668a8a84863f197c80442f3959a29847918ace85d723f45d08ac6852b2b8448988fc80db2bd448988fd0e662de200bc30716be01b400b41db860e20e42fc8d4316e22b0c07984c503b602c401785d8836b04d4827804d060e17e40da80ab0b5e1d347138c510b762ef43664155a18e17ec71984a108ee35ec14a40ff82aa1f7c07f42c18e9649ec12a42519a862dc4199424f8efa09c4245884912ba0c248cc9025003a482a113cc87183d07562fc81d50b65085e1848ec111e63d320eac8f303a9012e31f804a82270c1c0f48112842b284c4578a1e83cf1f4480d404b80960c1c1af8ddd026a0cbc19680c700e207cc1fa411782ea0542089c2171e820d641288199058210da054c3db022d012e17683f906ca299a005c22312b900260048679036a18fc2d788911062002c3a68c670622011c03e8ddd1a71002e31f85f91062012c0548ddd03e60c6418884c11a7a093c19640098c7e223c0da888d0b5e17e441885990bb21754260920f0012012c0f3803d1bba) (q (ReplayFast.packedGroup 6 0x471404b408d8ca205ec34f4077906619f45d5816d1f2501b6183837704ad016e3e6805a80c706ac1dc844880b720d4122405394a2339c525404b8d8a1f4a023cb7906820cf201fc835089900260048002802f236c8a28e6c8013002402380170c6e49e200bc009008e0bb4004863714ae292c02d8637002e012c004878d1496295c01f825f0c9e014c52190e90d7a0a04429405394ae193c5278ec710a6258451e8281148e1af4610403f802e012c3c68053001218dc52b8a4b007e016e51f83f305e100fe00b80fd0c6e00240e7895d0c8216d42dd8223007e0e2428e404b8c6e005c15588a51ab218ec02583f3011a0caa025ca7d15062a143d58c7904bd010e2bc84e4807b20bc055819d029e47b443a84cf2146177a017c6c90a421daa011c2cd02961f4200ccc5709c9005e5268009801218dc1cb4009a0820022009c4ad0cba1702004c04b002600242458017018a04d4303846b07f20ccc24b81e3116200642a290bd0c6e2574320863f108a07b42de8b5f091a008c091865309ca35ea011c545004614bc90b8f49019e02c40978bc880472d8464281c321d604940218af1146244e411e4019802e004c2358497001203141fc83331162181c09a848b00c618dc12f895d0c8218fc42288a503da16f4047848d1a62006494580b1005e054c2eb818b19f500661758e02802f002424580130c6e257431f83f9108a0064183904f05be013401190bd1066005c090874d04a20a4c02d803d104a16d4283403d9e3a15e401e405b8b5e3e5401ec7e50edd008e31b800900320c1c4ae848b108a09c4320825f002622940ed80a9019a197c00e86170f4e142c3b78e950526209c12840198012122c42282710c6e19040e383f90c7e257412f8013009600f41cc8353105620a400a831908da123400c814d17ee03ec2de90bd0a7e040c800876b04ba0a4c136852708fa0cd4002838d02ee304c4d98329062e008c28b8ba300b6325c1f68c1d0f2e02841cd405b94123a8453c403d8012122c42282710c6e0fe400980b300fa1b2401e853110620c647ab403d8012122c1fc825f0c6e2294127829480374d4c08440098026012c00d8545217a0fe431b8009018a04d4303846b007a3d140f1895d050607b42de848d013a016c7ab81d50d99016e570868712f22a545778ac914ce2bc451891391792192c11b8cd50c2e08042714009803618dc1fc90bd0a8a004c004830712ba18fc09081b5142a2a547f38ae08013002400d863707f242f42a2801312ba18fc14b835310520054246807701ca016c2538b0f063226cc194806d062d01de03b854480db2e5c5b98acc8013006c31b83f9217a151400980c712ba18fc2dd85b701a202e403688310012089c324840481a318dc85e8307209e048402688f301a102e62a2882f11e6055c7a6807d06120bbc03bc4ed0af615f48b3406d8c6e0fe4630401b8026006c06281350c0e11ac31b84971e8a0fe4458825f12ba07b42de848d00c606bc94585b301ce23f4155406387d63c14489401b8026006c31b83f904be257403185f90b7a123400a833306a607b441c80f30f42176405884c5032e146a031c25f0c6e0fe406682eb0172475a00ecd1110a6193c563401b809618dc00983f9018e006c31f8071003a413c2dd804d00da01dc41c830704be17e4059882d0592018c5758a9f143e11ec0d685f30c9219aa036c5f900da03463a68e26803b004c31b83f90036097c2dd80d1003a2bd4031807791e60ae200ec3ef0b76097c063863f00e217e4184826b003a01dc812807d0e92130418885a109da00142418cff104e1752068c013055601b41d08c7901cd01b62fc84c903c223cc3a082e680c70cec8e88ae48037004c31b801b07f2097c4ae863f0b7616dc827804d00da03340688bf700c602a439e850518f5034631b825f019a02e605c80a8819b2bac54f8a1f072631a205cc2eb0cbe0fac30c812f175d02a65638393081d01b61838e2700da1d32031d24305d648d4396401b8c6e2fdc12f801b1366244c1c982eb0381006e31b825f05e60fbc2db85bb0c7e25740598013061209ac00e822f00ee01f48128749003620ec118882d04aa11fc02184ff0b0e018a046c2f10555018e5fb834d00c62b945758a9318322b8a031c3930d39006e3f982ef0b4213b2009c04b0c6e097c4ae863f07f2006c3c58013217a018c0628135015205543a9808d105620a418480b901fe12941268ead242d02e6323852f03fe1f7c38b408d92ba018c009801b16be0fe43c5863f02aa031405481352669018e009801b12ba1e2c13883f90c6e018c1838833002e350c307815880c702e402586371a820fe400990bd0c82071c027801b12ba1e2c138848b04be0a5c1a9882b002a0064068808d01ae1d2c07680830d1a08c4031880f049a03342524063909e1d5416982910ee21db471987a710c614fc2de80cf00c60cfc7cd81651516307453a416582ca2a6c39289de82cb30745c88a8481db20ac5d285772432429a06bc01510561f7c267900104da0902046c64705d207fc067853f20020c940468293058214ba068c60f01f616f429f8b3081730fe400990bd0c6e3504027801b12ba1e2c13885b700fa1b244de8175017220c47ab832309560c74267874b25d22bc4252852f019b16540b2401392ba006c3c5848b07f218fc320825f0c6e) (ReplayFast.packedGroup 6 0x24404e8f150129085626084c5183648da03cc7d500121aec39b882f00f21ecc436420d885213340b641738e8617e4254849b02e614242d381ce84172ecc83f41fd898234120f9c5650bee324a0f4c0e5012205545d041e7974202420f2c2ab01f602440548b65016107866cb80b083bf02740488ec90129075e04e8095012204844554169861e20e46108f690d7e082c0b481d683b7132c03841d5823202740918c89019905063328856800b00140a040ad800a02b20e7c0050a450726002916c838f00148d54089800a02220e1c0050471064e0028192838300142b341bb800a0b0a0dac0050c3906be0028512835b0014153417d800a05f20d5c0050ecd067e00282d4833b00148024197800a49720cac0050f6d05ee00287be82ef001453b4175800a165a0b2c00514550586002898082b3001421d4157800a264a0aac00513c1032e00280ca82a700148bf414f800a24420a6c0052235052e002840080c300140304149800a4c22097c00524b1049e00292a6824b00148dd4123800a443a090c005229d047e002917a82330014894410f800a47aa084c0052305040e00290fc81ff00148b440fb800a476a07cc005230103de00291d281db001489e40e9800a4452073c00521e903960028ea481af001474f40d1800a2622066c0051601030e00288a08173001445140b1800a29ba055c005114d02a60028a1c81430014582409d800a2bea04bc00515d102560028aae812300145684067800a28e2032c005150d001e0028afb0f86233445a88b7124a2c048a784c3000e309202fc16d0b46019a02bc00515d2313450e40538d8620bc64791fd03fe2ecc4fe40378cbe34ca018c76d0e12207415e82fe801b06ec0064023913e06f418182e2803b051460180228037224c3ea80c90e7a16ac411400d8786003200cc00514a900265798005800600245e68004801b03dc233400b86f6066c0278bfe800b000c0028009001600341fc8b6d00320dd400d8aed14ce22647be8a308037002400c8375171a2574150829d07aa224476a843f105e055c6e9879b105623cc19940058012002c00682c7171a22442a283810032001427e8071055e0f5a002c009001600344488b8d0702017c20f8421000a105c1ea912505a205cc41590e7235a10cc6b0857710d900660048b8d04fa0fa2006c009006e002e001800b07f20032005c00b15e9003652b800b80160984006400b8006097c0018a5300160584006810f2286006c327803118f1002e0058019001a043c8a180090f061af4061801d0f4e1db44d8851909360ad4074400b82c2193c006800b03463c04018c84b155500be60d829e803703f44f9401980322afc00c800d07f2294a00cc003001a0fe412f810f2286014c006810f228600243c186bd0032006c074849b01f21db43d3801d04bd006600686bd0f06002400d80e9093612a431f824904be190407c8f390031006e15a800c80171af43c180090ce6002c074400d95e2015c0879143001229341838375001a006c5778c3d1a5200c4882401b801a015c0048a4d06ea370c18383d5021e450c00d8aef187a34a488283eb107211bc1aa82bf20c5006e0068057001229346e19141021e450c0f48aef003623d400483d51072019200dc83720f641d403f821f07d62c4c5d3920e801b015c0048a4d1b860f54087800d005e006c04e809115d900be0878a4d001a015c00483751b8645048a181e9012a2bb43d880970121003602b80091b86450418383d5021e098c09a858d001a22c401781ed07ce15248b2402f91621a440fe86c900de1dc427e8446801b00241ea805704c616346e19141021e450c827834b03d212cc2a486910d9200bc7f087a7001a007204ec00906ea0c1c41c809d098e35145f8409d907200246e191410c7e44b4191401b86ea0c1c00d8c1b031a4734831401b8d8622c462b801b0f11025e1838839105a1b2468d87ee812b41ec83a84790836047a048d1051a99015e048810f22861e0402b8009149a0e54001800907060f5488980c5024e0b6c0748097002a025445887531fda1e2c3b8852b1c99025e00481c91b0902465788009078a015c0879143013a37645708a4d072a0e0c89b927d09ee2a9c2ca880110aa0b4c1f58cef08c1023e2ca81e480af043c047809715e2023c02b810f228629345708a6714fe100c02a8aed190623f488286c3106a20b400a852b088e133c3a9828b09f614e2047c057021e027452680a914da2bfc50d808f157e1a1c51b810f172a2be4573830900120bc41f583051162259c050809118862b3a054ca67149a0c2404e8057021e450c0048dd915de2b84518912110aa30f457683eb0c9e441418281491162259c050c8f31a15027600180090232293204bd1430f01015e001810f1a6a015a047ca1b0be62b9a02bc25f012e027452680a1011e00241ea838105b602840879143003a0bac3d38851240a1d0402b876b0c8218fc7ca826f1b0e16dc3f940a1801218fc04088290631025e0048097149902765268009013a03a4027810f22860f541c0811904be2574320863f05ee23448fd81f304de20a412d85b70e0e12ac00e82eb07d621444028e8b13dd027604e8af1021e450c029825e813b043c8a187810012025e681895c811f2bc40478879012e353c32f8acc812f21e43d58dc1093d023e5448a5914f2)))) (q (q (ReplayFast.packedGroup 6 0x378463840d58032250c7ad8225176a1a448d840bf923a006205ec0190d764c12057c019043e0ddc05f40ab9676081433d40698faa254a030cdf90031017e00c830701be0f7a010d09905710006030809d0042025402f80a9012204bc00088cb01b202c408180930011008602f8061012204bc00080650042000c054806905da028404e872306c602c4301800903f6126c033804d012605ec0a98cbf1cd1024e05e801880d3000c054809d0c0601a4058800903f60d9c0334069803202744fd8a350215018600080a1013a1c8c0328021025e01841768003003219e4418809d0bee04dc2ea80cf094e30740a980b10a3e324c6a2837c80c3028404e8723000602bc33c88310bee093202fc09d004204bc02f800900060064024840d00c1017e076805f0005018e00c81bd0706225c20e842f17dd017e00c8605018a0e0c0de8321025a374402840218006017c097800100ca02a40e380ab02ae0bb404e80a10e46039c04b80d10a8a002403480b100c2072475080d50892018c04883b703ba024c010809480d3006404e80a10e4603442a28307106601a40338de9012a12e4127406981a2152c81d83eb05ca39a403486a08157000c21e809d01421c8c073809701a2151400480ff012a05644b08eaf012220c408780b1048202ac0bd80cd05121c948908edf118102ae00c86fb0155043e00c809d060e27ec25c810b83fe05ec0a740ff812e151424d80ff01623a8404881dd0bf2074c4e481ce81ff006404b8545060e0dd44598de91ae6033c0518f4903a60242055c10b09721d44115801480bb0174273405f800204bc2a280d1013a028404b872300be0bb4055800900f6025401089610f4e05ec04886fb0d7a08fa03dc0770005017e0018019013a04bc004804904aa01dc0338091012a017c73c80b080ef006406286071c55017e00c830710660acc416402d80320314603915a800304bc04e802d00f601dc03380ff0012051c0018061012a027406480cd00be024439387a70f7a1eec00c8545012202740d58833060e02a404a85f50e56032437b810f119607fc1018649019e00041ae846d02da135c2d182190b0903fe03b807b005a002407f801901eb1034001407780f600b404e812f02e202a4004874500ee02c40a38095000603d42f5809081eb224c4188679255e067203dc02d05da04bc06480cd00ca0274068854501f2025c03d80670e5604c40548157038e26b400480f5012a01140fa8961050e04440c283f11b5606a40bc40f5838e025c07c8743000603d4048864b038104c603d802d01fe00b409a800280f7006404b802d01f20bb4097817102ae071c00481f70e8a01ec0278131039204fc06b407b8e8a02a42a2807b0162000c07a8c4d012105c600c80090092000a016c02d00120624001414783de000a01ac13b000500b604e812f005a025404b854512c200e4048402d8032025c2a280ed015200245d4804d005a02c400181731d420242016c019175200b40a3803481db0e5400c407b80320c1c0fb8de904ea06fc93683771e4203b40b88b4b00e205b417c87db0b4201ea02fc89300be07ca0cec5f70baa18e43ce844e826300640988002826b00643fe819d0269068686c801880ef006403b8893051d04be0d0809d055604bc07bc00300320aac0d080f705da0194072800903c203fc221812116f1078600c87f90556027409880670e562e643e2897d0422033437d86bd04b643a40488123012a06ac0a186550446103436b80a88343006404e82ab0342078408f81950142015442983eb01f6197c048883908aa07fc0a7425d9982024211ecc79012d07860018009031200640048ba900ce0aac032809d03c20aac0d080970c9e00241308391028e043a0d0c00303420284155809d0012097c11e41a1801201940d0800284b71af412e41a1803202745d480670556097c0f0412b803206f41c185ff0255063600c8c0f0f3d061e00c830706ea35cc31a80a2828f006418383751ae6028c24e879d028e43a42d381a082d7006424e84950dbe096a01ac743028e183402681870032051c026874306ea4124051911f006a1afc24785091ef60634371414780320dd43a183070566051a07ac0190f4a1584254406b80320c1c41c837500d6028c03784551bfa177407a8f21152e07dc54c406b80320dd4183806b07a605ac9368ca684c70064159825c831b204c0c64189803218e47f4806f03f21e74249801522e616ec0c4419180320c1c1ba8d730146098c0e987511de206420e9c0190aae074a131c019037e1584922426180322ea418383751ae6028c3ce849d1dce0642085c019070207dc19880c71b32042a12fc019060e0dd46b984d301450976922801884b7005403e917284ab00641c185fb18d907b600c85f71926095460d84190cee455c7f4863503da447a12ac01906ea0f8c60a425180320c1c31a8080849f05ec010424d8baa129c0a9424b883a37ca124c8e9036505062038140803f007c49a424586860aa202ecd3b122a24644648bc700b909066758e82842b20e42fe82150ba908f607d80548473169404a82378e464952118c49915b108be4b88e3c844f180c0fd42238cd2101c42b41dd8bf207ea049c0a101a21e9c0bd8ceb0d7a1bec0498673256e07720c1c0550141023e07390cd10a644340c1922f011e495456342178246) (q (ReplayFast.packedGroup 6 0x240fb802f0026027415580a10122058411b823907d602547908f17064d004e00c802f001249b41e8904907a606fc0fb83070042002c000835f10720a6c1b6894d11b63c8433d80131bc6273c10a84a70b020f042888153013900be00c800924da41241e980210016089c01e40218032002c000835f0186008401780090d760aec02980330e76086c62781f716ee00fc414813f0196155423b807120920e7c17b8ee908c500be00c802100da0022010c00102e2008c00582ab046610f401083c1005e0654047403d803206fc2b0849d0aae0632017c019001249b482481f702e20084005830701860aac08f800106be20e4017861100d63c841f58bb0805f002c0c884d280430064183817100160aac08f800106be00249368de90e8e07dc13a90491e4234bc5ed8b4a80170004005803500160004010802d80ce0da4058402381620dac054402181ee04b4004400b80420004005835f01ee00c400c83070e7e02bc10f907b20ea2f047c1819909e6037c7e540218032002c18380f700020d7c01083f502fe0b2c5e08ca101de20dc1de80d480430064057907b20ea03cc5e08cd68017000c00c80f700020d7c010800b005a04ec020400b80320c1c01181ed001600bc04287d709a219dc13b8c3717e2042a010c2ab0042000a016c019060e20dc39f821f212e0bf403f8de118aa01848108ca50095008600c830701ee00041af8d730042394c051402181ee00f4010811900020104091805f005a215a01ec019043e01fc810803c804303dc0008021000500be00c8307005d002e39f869705fa002a010c01906be008401e81028083019c1b980a8807b006402080fe806b0bb41b280b080630bb41b7806680371dac3b68031088a114c1d490dc802b1d0c6644013803220e498f830c8003000401e80150a8a00d4048801b024a039c21e869905ba044404a85e90012011c058805300ce015c054804501b239640098caf0131015e00481310005014e00c838104ad011e16e824b021d006e00a80350122000401e88770036011c03c80f8808f0024045809b044a014a00dc04701f2047400d4047803201a40588395015217b416b80570a8900d60008015007a00d409282d701cd00fe00c873b02bd00d601e8877002a00043ea80350c1603e201ac039002b006401e811f01ca046400a8115006a079200ac019007a0464072811f000202ac004873700b60ab401f8015020e03c201fc737017a08ea01ec0650002011c2a28009007a024405980950bd200fc05080590162004c02e82ed01ae07241b18c1d03fe02a406e807300ce0b847428ead06c101ce00c882f0e76086c0fb82c5121e11d202ec003003210f402c80b1012a17a42a2833900ce017434c813101522d9406c8caf008a0ffc2b48165021a23240ae824880bb0284756809680b3006404a80a10e5e1514376833700da027c02c806705da052c6c8809701ea02542f4856d00ce028417682e10e5e02a40d68caf008a0d3c0e582b7042500fe01e80b3008e0004004808b03fe00fc06b805380321cdc045812d01360f2c08381f103b21e743c78430807f006441787d500e61cdc2a286bb00da01a413c817d11260834075403d800600640298067016601d40508001008e0024032803d0162151401f82ed03920b8460e844b019e04dc0028156807f0254050872f007e16fc2a280d10dda0b5c12a809702b202a41208eaf008a0234122805c80a702cc03a8001008e002401e80b100a6000c00c821b0082051a01fc0190d7620bc2f084910bde000c04b81b5026e14a433c81eb1fd21254945803f03f209a47d240758002011c00480b3007a1aec417808b0e6e07fc5c980d70136263425e820a80a7006402990cf16bd016600c8307049600642a288b3021e033c7a48096808f019400082ab008e028405980950012045405880fb00ea079c15582111c92050445b891f118a23ac46c88550f4e237447e8835012a3db46ca81ff2186019c028820100b20bb417085371b460edc71d40598032033c04b85bf0e5e1bb421e812b015212440228db90ff638ec02c80b480eb02c41558133012217a475b8e49044634a47b68d95118a01d44738903022504ce00c883501621aec15581331709044e09c81cd04ce0a1402c8cb281e7006441b8377043e41d40cd8325009e044c0794111823a0022023c2ab00020024088814f016203ec0b6804703d1005600c8e530e6e0ab44ab813309da363c00a416d80321cdc0968ba1012214ac4ab414f803224740004111800200240888002822b000405fc0bf0011011e41a80468167002408e8000805b00641f580fb035e37cc41b837508aa177411280cf005a2714059816481ff1cfc17e800b01fd040e1678102805702e408a802a828f0064036821b189e01240a48555092a013c0388015004a0a8c637413f80321aec39d821d02bd043e00c8897021d02d60d980b4826b006470c8fe8826300641c1860518d904be00c8e1903b5026e00c812d0e6e1aec4178895011601a404d40f1803204b439b86bb026603c2096c0190e6e1aec10d815f03ee386c132879c813708a4041809b06162faa088ce530e6e02f40ed405b8e6e02f43e683011b8e388c6f18ce500b626d438c410f86ea10744fd81b719e9042e00c8375060e20d41ac85dd0bbe106c6ab4103803220dc48540ff8032) (ReplayFast.packedGroup 6 0x2400a82ab00260424007800080270004004801500320aac009816903ae07bc0ea40198556002400c80e90312047a00cc009000201741558029032a006411e802b0212000402e822d026a3fa4039816b013d00ae00482ab005206540008019047a018431a80a280330024000805d0556097c084800109a600642dd812e80530024000805d00ce027401480b10412053404e800100ba019c05882092212001402886bd0df608b48748073015a078c0058056805300a4004800122120aac2088061030e02bc3ce823d01361e9c06a812080530024000805d0556097c0078108804f014402986bb06021cdc3bd87cd01b6388c06e876b0e3232745988042803b0124000401b80de01040424015805e1d1406f80270f3a01640344013803a00c401f84d3017212d477584250fa1003e269801d00c6020413981da800b005400982ed024a0004028800f0162002400d8005012232c401582aa80370024009800f002a028400080510a8a006c155815500ce00a40618055013900ae0158fb5013900ae002809102e2019c004800f016239e403d400582e2019c00d80090002000c02380048037004c176801501420b84004800f006a0494080800100a21514015809d12ae02440aa82ab0422006a015c01302aa0aac00a8182803702c417682ab02aa0e9459589471d0a06c4225400f8012000c00a80a10026000405b80a5007a01dc04b800f012a0e4c425400f80a200ac044842710660d5c03a85770532070c84a8aa1001e059c0a8401989a6132c034804100e1005600080150032006c001401980020144004803b002a0324044801901ae0274045873712ca033c496878f018a01a206bc0150a8a006404880970c960e440048c0d00f701ec04a401980020144004801501ae000a00bc0170031038e0c0801881c33b9c00c40df840e006206ec2a50031035e0dc801881ab083c00c4025804a0062069cc6f003100160028018819f034c00c40cb82860062063c7630031003e0078018818b0c6c00c40c384ae0062060c30b003102de2068018816b096400c40a381460062059c305003102be6c480188157094c00c40a5834e006204fc2430031026e2b080188133343c00c408f86620062046c105003101f603e8018810b3bd400c4081990a006203fc21b003101e6248801880eb205c00c4073a60e0062036d1ef003101ae8c2801880d3349c00c4065a04a0062031cef300310186731801880bf39ac00c405d98ee006202dcc4f00310166063801880af0ccc00c405186120062025c3c7003101060fc8018806707c400c402f83ee0062016c377003100ae1bc801880530e1400c401b80320fdc4498309018a3fa44ed9185168e2eec4338b80802b004c00080090556006c0148015005e01240f4401580520aac00a81df0002002400d80470005005600c80010612002401d8067013a1cac014801b0556004c01985ab03d204243bd80148053006400d800900521aec39b9305047500a600c801b0556000418480090076019c04e872b0052025401580911cf2115c14680b080570064184803b046200c4084402980320aac184803b006600b4084883b007d006e00c82ab00020c24004803b0026039404b801b0c9e00a404e86bb0e6e02f4020802b0f1e0a340aa88568083002400080130036025c15582ed00663b1c05840298032025c0018077000a02544b08090803700640008309001200ec00980290082006c35d8737017a00aa00dc01900020c24004803b0026019c01480950e6a010400d8263042d006e05c82ab01ca055408488550d7a1e9c00d40318032115c00e80310475012600c830912ad00be00c87370d760c241bc828d106e2c6c3c7802f0149011e00c80c5218e3fa424e8e30808300643bd879d0792051406082531cd900fe7b28018807b0064269828c807700641c281f70812068200ac01900661d0c0e283090d7a090c116803b07ca005498387d100e204f405b403b80321dec35e8eb3048600ea016c0190e86126422d839d104e0f9498280708053006405c81c5061200a43bd86bd005a007400a801b0d22038c3e84029803202e43a181c5007a1afc360818f00520dfc33a83b11de500f600c874307ca4c147798071028a030412986748067006415983e5051900c67798273190900be2128816805b006400e827b15221b2c779877f05b1004e00c8001226e000a005c1a500310006016800b00260002016c001001605c4018400b805e00040208019005e002c2a28001005a22cc07080cf01de064a017c003003200bc00080090092008a017c019001600041af8307116600bc01992bd001100ce00c800b005e0e3c000835f060e092c6b98081006637a401e403380320c1c040806f001622cc067854500663fa40c940338032002c183824b005e0e3c58789fb03fe2f0c1288bb3024e1e9c37a809c805f002c00c88b301de018c06781930a89002e000800b00620004005817100270bb41b880a88017000c009800100160102010c1d309a5002e00c801300160004076802104aa00b40dd891d0139008600c800b002600041af80ed0ea60314010802d0376027400c830707ba456a010c019002600041af80ed00a203142fd812901de00b2009c0030032004c00080330011004e001801300420004011815b0031004e00c80210016047c000835f060e))) (q (ReplayFast.packedGroup 5 0x274391872b0142019c00a8002800f001c004800100a23ed40018001000e0024002805100160034044800f002602447ab80110136034a009c00d001e05ec0008007011202c400280a9013a002406c8f7d1196019c0d1809480230024000804b000a001c0288f571fd2026c2548174801f0004003800d011202c4005809d0012001400a8067001e0e341048063009612743c780e100260044048401380120004005800d002a003c031849d013a001c04480b100ce001402680a90bda036473c85c5012a129c3a193028023001405480070012000405a8fe9004201f40bb81e3011d003600280a9013a000400385450012014435e8f570122024c05885eb1d42025404b849b0269002e04e8001000e002420b805d001602cc0338465001a02240bd8c5d0161003e0008009000e0224002838d0036151402880d300ca0164019800f01c6045c053400f8a8a01441d583ad04fe029c0418150801b105c046910900a21af466580c7001a03542bb885d03161172006c0510625002e0008007082e02cc04691090012001402880c90072225400591450156015c0358ca903a221cc04382f51e66046c359800d0f3a46ba005c007112a03240008417016602342a28009000a002c0b1818b19861e7427a8151018208d413f807d00d5002e884805108ce3ccc17d8cdb03a2015c02c8d62800f000c155800501520024003800b0162003c176801d1a020242007c0050016008c0588009000e03f404a8079055602a4068800100ba019c022800f0142047c1a2801f002203340cb8c3d16ba164411788c910fa004c06c801d0121004e04a80a900ce0114086815d02c90046000800501520074048803701ba132c6cc400f8002017488480fd000a014439b8e53004e02f4038804900b2004402b86e10b7a18e4307400b817e001e155809d0032002c050800702aa0152003c01900160284072809d05560024000800f019a001c014801304ba001400080511fd201bc025804100ae026c01587511df6067a015c0511fd2012c0208057013617dc649801b00de20e464f84ed044207f405d4013805a01b47f4400791a6027400783370016028400c82ed01ca0aac0048001012e01541fe83fb000e07541198168801f002c0ca801901ca0aac004825b0122344442988d30245002e00c82ab001200140008015001e0e34084809d0002005403380b10412001435e86fb045a43a403980ad03c6002c047400f801e0014054801901ca0274155800900260334090802903de02542fa8d2101221bcc42984a70c92091a014c2ab0986025a009c00f0012027415586bd0df6096c87480910356032c63d400f8002) (q (ReplayFast.packedGroup 2 0x1c84005800301420024398872f0d76019c04a805f005e016c0068555001e01a2001c0090006002c003800101fa005404a873500cd003e031848f001e052400b400f800200bc005807f00b6155403480510186001c390816f01310036000802f001601fc02d855500d2001407e804f0049002e00380010012) (ReplayFast.packedGroup 0 0x8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h60 h105 h110 h125 h188
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2884 u184 184),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z900,Z4014,Z900,Z900⟩,Z1546,Z2258⟩,⟨⟨(R u71 Z310 71),Z3273,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z4084,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1685 65),Z2419⟩,⟨⟨Z527,Z3522,Z527,Z527⟩,⟨Z1212,(R Z4160 u62 62),Z1212,Z1212⟩,Z1847,Z2627⟩,⟨⟨(R u7 Z700 7),Z3929,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1412,(R u71 Z2003 71),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2909,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,(R Z4032 u26 26),Z935,Z935⟩,Z1570,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),(R Z3311 u124 124),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),(R Z4102 u42 42),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,(R Z2460 u176 176)⟩,⟨⟨Z569,Z3663,Z569,Z569⟩,Z1301,Z1884,Z2647⟩,⟨⟨Z739,(R Z3948 u26 26),Z739,Z739⟩,Z1457,Z2043,Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u60 (R u58 Z3065 58) 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,(R Z4050 u26 26),Z981,Z981⟩,Z1595,(R u110 Z2374 110)⟩,⟨⟨Z459,Z3373,Z459,Z459⟩,⟨(R u71 Z1144 71),(R (R Z4121 u42 42) u62 62),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1774,(R u121 Z2523 121)⟩,⟨⟨Z612,Z3897,Z612,Z612⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u6 Z1924 6),Z2683⟩,⟨⟨Z787,Z3964,Z787,Z787⟩,Z1509,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2821⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3245,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,Z4067,Z1019,Z1019⟩,Z1634,Z2395⟩,⟨⟨Z496,Z3427,Z496,Z496⟩,⟨Z1181,(R Z4140 u50 50),Z1181,Z1181⟩,(R Z1820 u164 164),Z2586⟩,⟨⟨(R u6 Z650 6),Z3913,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1380,(R u7 Z1968 7),Z2729⟩,⟨⟨Z840,Z3986,Z840,Z840⟩,Z1529,Z2223,Z2844⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2890,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z4018,Z907,Z907⟩,Z1552,Z2267⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u60 Z3283 60),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1718 u42 42) u50 50),Z2424⟩,⟨⟨(R Z550 u140 140),Z3550,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u121 Z1249 121),(R Z4167 u62 62),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1851,Z2632⟩,⟨⟨(R Z709 u143 143),(R Z3935 u62 62),(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1423 u124 124),Z2013,Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2938 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z4036,Z945,Z945⟩,Z1575,(R u110 Z2359 110)⟩,⟨⟨(R u65 Z402 65),Z3317,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),Z4107,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,(R u110 Z2464 110)⟩,⟨⟨Z577,Z3690,Z577,Z577⟩,Z1309,Z1892,(R u60 Z2655 60)⟩,⟨⟨Z752,Z3952,Z752,Z752⟩,Z1468,Z2051,Z2807⟩⟩,⟨⟨⟨Z164,(R u110 Z3200 110),Z164,Z164⟩,⟨Z989,(R Z4054 u26 26),Z989,Z989⟩,(R Z1610 u160 160),Z2382⟩,⟨⟨Z468,Z3382,Z468,Z468⟩,⟨(R u71 Z1152 71),(R Z4125 u50 50),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1780,(R u121 Z2531 121)⟩,⟨⟨Z619,Z3901,Z619,Z619⟩,Z1355,(R u110 (R u70 Z1940 70) 110),Z2692⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,Z1513,Z2201,Z2830⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3256,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1031,Z4071,Z1031,Z1031⟩,Z1638,Z2401⟩,⟨⟨Z504,Z3469,Z504,Z504⟩,⟨Z1189,(R Z4145 u62 62),Z1189,Z1189⟩,(R Z1825 u164 164),(R Z2592 u122 122)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R Z3917 u42 42),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u60 Z1384 60),(R u7 Z1976 7),Z2745⟩,⟨⟨Z873,(R Z3993 u42 42),Z873,Z873⟩,Z1533,(R u60 Z2231 60),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2900,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z4022,Z921,Z921⟩,Z1561,(R Z2275 u124 124)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3294,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z4093,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,Z2430⟩,⟨⟨Z554,Z3611,Z554,Z554⟩,(R u121 Z1257 121),Z1869,Z2639⟩,⟨⟨(R u71 Z721 71),Z3940,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,Z2023,Z2792⟩⟩,⟨⟨⟨Z88,(R u121 Z3037 121),Z88,Z88⟩,⟨Z950,(R Z4041 u50 50),Z950,Z950⟩,Z1581,(R u110 Z2363 110)⟩,⟨⟨(R Z417 u105 105),Z3321,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1122 7),Z4112,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,Z2468⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,(R Z1319 u122 122),(R Z1902 u69 69),(R u60 Z2665 60)⟩,⟨⟨Z761,Z3956,Z761,Z761⟩,(R Z1479 u125 125),Z2061,Z2811⟩⟩,⟨⟨⟨Z190,Z3231,Z190,Z190⟩,⟨Z998,(R Z4058 u26 26),Z998,Z998⟩,Z1617,Z2386⟩,⟨⟨Z477,Z3388,Z477,Z477⟩,⟨Z1158,(R Z4130 u62 62),Z1158,Z1158⟩,Z1789,Z2570⟩,⟨⟨(R Z628 u69 69),Z3905,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1365,(R u70 Z1947 70),(R Z2698 u124 124)⟩,⟨⟨(R u65 Z824 65),(R Z3975 u62 62),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1518,Z2213,Z2835⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3260 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z4076,Z1037,Z1037⟩,(R u1 Z1647 1),Z2410⟩,⟨⟨Z513,Z3491,Z513,Z513⟩,⟨Z1194,(R Z4149 u50 50),Z1194,Z1194⟩,Z1829,Z2613⟩,⟨⟨(R u70 Z676 70),Z3921,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1394 60),(R u71 Z1988 71),(R Z2751 u125 125)⟩,⟨⟨Z880,Z4000,Z880,Z880⟩,Z1537,Z2241,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2904,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z4027,Z928,Z928⟩,Z1565,(R (R (R (R Z2299 u41 41) u46 46) u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3304,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z4097,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,Z2435⟩,⟨⟨Z564,Z3641,Z564,Z564⟩,Z1263,Z1879,Z2643⟩,⟨⟨(R u71 Z729 71),Z3944,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R (R Z1453 u25 25) u61 61) u157 157),Z2034,Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z3041 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u148 148),(R Z4046 u62 62),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1585,(R u110 Z2368 110)⟩,⟨⟨Z450,Z3351,Z450,Z450⟩,⟨(R u7 Z1130 7),(R (R Z4116 u42 42) u50 50),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1768,Z2486⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1328,(R u6 Z1912 6),Z2676⟩,⟨⟨Z777,Z3960,Z777,Z777⟩,Z1484,Z2158,Z2817⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3236 u59 59) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z4063,Z1002,Z1002⟩,Z1622,Z2390⟩,⟨⟨Z484,Z3417,Z484,Z484⟩,⟨Z1172,Z4134,Z1172,Z1172⟩,Z1797,Z2577⟩,⟨⟨(R u6 Z635 6),Z3909,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1372,Z1958,Z2710⟩,⟨⟨(R u65 Z832 65),Z3980,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1523,(R Z2219 u105 105),Z2839⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u60 Z3269 60),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4080,Z1045,Z1045⟩,(R u65 Z1673 65),Z2414⟩,⟨⟨Z522,Z3501,Z522,Z522⟩,⟨Z1202,Z4154,Z1202,Z1202⟩,Z1837,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),(R Z3925 u50 50),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1404,(R u71 Z1997 71),Z2757⟩,⟨⟨Z889,Z4008,Z889,Z889⟩,Z1541,Z2251,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2885 u184 184),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z902,Z4015,Z902,Z902⟩,Z1547,Z2260⟩,⟨⟨(R u71 Z311 71),Z3274,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,(R Z1687 u105 105),Z2420⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,⟨Z1213,Z4161,Z1213,Z1213⟩,Z1848,Z2628⟩,⟨⟨(R u7 Z703 7),Z3930,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1413,(R u71 Z2004 71),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2910,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z4033,Z937,Z937⟩,Z1571,(R u110 Z2356 110)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R Z3313 u124 124),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u70 Z1103 70),Z4103,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1744,(R (R Z2461 u46 46) u176 176)⟩,⟨⟨Z574,Z3666,Z574,Z574⟩,Z1303,Z1886,(R u60 Z2652 60)⟩,⟨⟨Z746,Z3949,Z746,Z746⟩,Z1459,Z2045,Z2804⟩⟩,⟨⟨⟨Z141,(R u60 (R u58 Z3067 58) 60),Z141,Z141⟩,⟨Z982,(R Z4051 u26 26),Z982,Z982⟩,Z1601,(R u110 Z2377 110)⟩,⟨⟨Z460,Z3375,Z460,Z460⟩,⟨(R u71 Z1146 71),(R Z4122 u42 42),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1775,(R u121 Z2525 121)⟩,⟨⟨Z613,Z3898,Z613,Z613⟩,(R (R Z1347 u59 59) u155 155),(R (R Z1926 u46 46) u166 166),Z2685⟩,⟨⟨Z789,(R Z3965 u50 50),Z789,Z789⟩,Z1510,(R (R (R Z2193 u41 41) u59 59) u171 171),Z2823⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3246,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1022,Z4068,Z1022,Z1022⟩,Z1635,Z2396⟩,⟨⟨Z500,Z3441,Z500,Z500⟩,⟨Z1184,Z4141,Z1184,Z1184⟩,(R Z1821 u164 164),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3914,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1381,(R u7 Z1971 7),Z2730⟩,⟨⟨Z845,Z3988,Z845,Z845⟩,Z1530,Z2228,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2891,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z4019,Z913,Z913⟩,Z1553,(R Z2270 u124 124)⟩,⟨⟨Z315,Z3284,Z315,Z315⟩,⟨(R u6 Z1074 6),Z4090,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,Z2425⟩,⟨⟨(R Z551 u140 140),Z3598,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u121 Z1251 121),Z1852,Z2633⟩,⟨⟨(R u71 Z714 71),(R Z3936 u62 62),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1424 u124 124),Z2016,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2943 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,(R Z4037 u42 42),Z947,Z947⟩,Z1576,(R u110 Z2360 110)⟩,⟨⟨(R u65 Z405 65),Z3318,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,(R u110 Z2465 110)⟩,⟨⟨Z578,Z3696,Z578,Z578⟩,Z1312,Z1895,(R u60 Z2656 60)⟩,⟨⟨Z755,Z3953,Z755,Z755⟩,(R Z1476 u125 125),Z2054,Z2808⟩⟩,⟨⟨⟨Z187,(R u110 Z3204 110),Z187,Z187⟩,⟨Z990,(R Z4055 u26 26),Z990,Z990⟩,(R Z1612 u160 160),Z2383⟩,⟨⟨Z469,Z3384,Z469,Z469⟩,⟨(R u71 Z1153 71),Z4126,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1783,(R u121 Z2532 121)⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,Z1356,(R u70 Z1941 70),(R Z2694 u124 124)⟩,⟨⟨(R u1 Z795 1),Z3970,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,Z2203,Z2832⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z4072,Z1032,Z1032⟩,Z1639,Z2404⟩,⟨⟨Z506,Z3472,Z506,Z506⟩,⟨Z1190,Z4146,Z1190,Z1190⟩,Z1826,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z670 70),(R Z3918 u42 42),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u60 Z1385 60),(R u7 Z1977 7),(R Z2747 u125 125)⟩,⟨⟨Z875,(R Z3994 u42 42),Z875,Z875⟩,Z1534,Z2232,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2901,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z4024,Z924,Z924⟩,Z1562,Z2276⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3298,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z4094,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,Z2431⟩,⟨⟨Z556,Z3613,Z556,Z556⟩,(R u121 Z1258 121),(R Z1874 u5 5),Z2640⟩,⟨⟨(R u71 Z723 71),Z3941,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1442,Z2025,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z3038 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z4042,Z951,Z951⟩,Z1582,(R u110 Z2365 110)⟩,⟨⟨Z421,Z3322,Z421,Z421⟩,⟨(R u7 Z1124 7),(R Z4113 u42 42),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1758,Z2470⟩,⟨⟨Z596,Z3824,Z596,Z596⟩,(R Z1320 u122 122),(R Z1903 u69 69),Z2666⟩,⟨⟨Z763,(R Z3957 u42 42),Z763,Z763⟩,(R Z1480 u125 125),Z2063,Z2812⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3232 u59 59) u61 61) u191 191),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z999,(R Z4059 u26 26),Z999,Z999⟩,Z1618,Z2387⟩,⟨⟨Z478,Z3390,Z478,Z478⟩,⟨Z1163,Z4131,Z1163,Z1163⟩,Z1794,Z2571⟩,⟨⟨(R Z630 u69 69),Z3906,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1369,(R u110 (R u70 Z1949 70) 110),(R Z2699 u124 124)⟩,⟨⟨(R u65 Z826 65),(R Z3976 u62 62),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1519,Z2214,Z2836⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3261 u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,Z4077,Z1039,Z1039⟩,(R u1 Z1653 1),Z2411⟩,⟨⟨Z516,Z3495,Z516,Z516⟩,⟨Z1196,(R (R Z4151 u50 50) u62 62),Z1196,Z1196⟩,Z1832,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3922,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u60 Z1395 60),(R u71 Z1991 71),(R Z2752 u125 125)⟩,⟨⟨Z882,(R Z4001 u50 50),Z882,Z882⟩,Z1538,(R u60 Z2242 60),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2906,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z4028,Z929,Z929⟩,Z1566,(R u110 Z2304 110)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3305,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z4098,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,Z2444⟩,⟨⟨Z565,Z3642,Z565,Z565⟩,Z1297,Z1880,Z2644⟩,⟨⟨(R u71 Z730 71),Z3945,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R (R Z1454 u25 25) u61 61) u157 157),Z2035,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3050 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u148 148),Z4047,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1586,(R u110 Z2369 110)⟩,⟨⟨Z451,Z3352,Z451,Z451⟩,⟨(R Z1132 u151 151),(R Z4117 u42 42),(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1770,(R u121 Z2516 121)⟩,⟨⟨Z607,Z3868,Z607,Z607⟩,Z1339,(R u6 Z1915 6),Z2677⟩,⟨⟨Z781,Z3961,Z781,Z781⟩,(R (R Z1506 u26 26) u62 62),(R u110 Z2161 110),Z2818⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4064,Z1003,Z1003⟩,Z1626,Z2392⟩,⟨⟨Z490,Z3422,Z490,Z490⟩,⟨Z1174,Z4136,Z1174,Z1174⟩,Z1798,Z2579⟩,⟨⟨(R u6 Z641 6),Z3910,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1373,(R u7 Z1962 7),(R (R (R Z2721 u49 49) u61 61) u181 181)⟩,⟨⟨(R u65 Z834 65),Z3982,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,(R Z2220 u105 105),Z2840⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u60 Z3270 60),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z4081,Z1048,Z1048⟩,(R u65 Z1676 65),Z2415⟩,⟨⟨Z524,Z3503,Z524,Z524⟩,⟨Z1204,(R Z4156 u62 62),Z1204,Z1204⟩,Z1839,Z2623⟩,⟨⟨(R u7 Z694 7),(R Z3926 u50 50),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1406,(R u71 Z1999 71),Z2780⟩,⟨⟨Z892,(R Z4011 u62 62),Z892,Z892⟩,Z1543,Z2253,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z903,(R Z4016 u26 26),Z903,Z903⟩,Z1549,Z2262⟩,⟨⟨(R u71 Z312 71),(R u60 Z3281 60),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1065 6),Z4086,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2421⟩,⟨⟨Z533,Z3545,Z533,Z533⟩,⟨Z1214,(R Z4163 u62 62),Z1214,Z1214⟩,Z1849,Z2629⟩,⟨⟨(R u7 Z704 7),Z3931,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,Z2005,Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2911,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z4034,Z939,Z939⟩,Z1572,(R u110 Z2357 110)⟩,⟨⟨(R u65 Z396 65),(R Z3315 u124 124),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4105,Z1105,Z1105⟩,Z1745,(R u110 Z2462 110)⟩,⟨⟨Z575,Z3670,Z575,Z575⟩,Z1306,Z1889,Z2653⟩,⟨⟨Z749,Z3950,Z749,Z749⟩,Z1465,Z2048,Z2805⟩⟩,⟨⟨⟨Z161,(R u110 Z3198 110),Z161,Z161⟩,⟨Z984,(R (R Z4052 u26 26) u42 42),Z984,Z984⟩,Z1607,(R u110 Z2379 110)⟩,⟨⟨Z463,Z3376,Z463,Z463⟩,⟨(R u71 Z1148 71),Z4123,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,(R u121 Z2528 121)⟩,⟨⟨Z616,Z3899,Z616,Z616⟩,Z1349,(R u70 Z1935 70),Z2686⟩,⟨⟨Z790,(R Z3966 u50 50),Z790,Z790⟩,Z1511,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2824⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3247,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1025 u5 5),Z4069,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,Z2398⟩,⟨⟨Z501,Z3443,Z501,Z501⟩,⟨Z1186,Z4142,Z1186,Z1186⟩,(R Z1823 u164 164),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3915,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1382 60),(R u7 Z1973 7),Z2736⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3990,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1531,(R u60 Z2229 60),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2892,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z4020,Z916,Z916⟩,Z1555,(R Z2272 u124 124)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3292,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4091 u42 42),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1721,Z2427⟩,⟨⟨(R Z552 u140 140),Z3602,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u121 Z1252 121),Z1860,Z2637⟩,⟨⟨(R u71 Z717 71),Z3937,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1426 u124 124),Z2019,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z948,Z4038,Z948,Z948⟩,Z1578,(R u110 Z2361 110)⟩,⟨⟨(R u65 Z408 65),Z3319,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z4109,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,Z2466⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,(R Z1317 u122 122),(R Z1900 u69 69),Z2657⟩,⟨⟨Z758,Z3954,Z758,Z758⟩,(R Z1477 u125 125),Z2059,Z2809⟩⟩,⟨⟨⟨Z188,(R (R Z3206 u122 122) u125 125),Z188,Z188⟩,⟨Z995,(R (R Z4056 u26 26) u50 50),Z995,Z995⟩,(R Z1613 u160 160),Z2384⟩,⟨⟨Z472,Z3385,Z472,Z472⟩,⟨(R u71 Z1155 71),Z4127,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,Z2537⟩,⟨⟨Z625,Z3903,Z625,Z625⟩,Z1359,(R u70 Z1944 70),(R Z2695 u124 124)⟩,⟨⟨(R u1 Z804 1),Z3971,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2205,Z2833⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3258 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4073,Z1034,Z1034⟩,Z1640,Z2406⟩,⟨⟨Z507,Z3488,Z507,Z507⟩,⟨Z1191,(R Z4147 u50 50),Z1191,Z1191⟩,Z1827,Z2594⟩,⟨⟨(R u70 Z673 70),Z3919,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1392,(R u7 Z1978 7),(R Z2748 u125 125)⟩,⟨⟨Z876,Z3996,Z876,Z876⟩,Z1535,(R u60 Z2233 60),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2902,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,(R Z4025 u50 50),Z925,Z925⟩,Z1563,Z2291⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3299,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),(R Z4095 u50 50),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,Z2432⟩,⟨⟨Z557,Z3632,Z557,Z557⟩,(R u121 Z1260 121),(R Z1875 u5 5),Z2641⟩,⟨⟨(R u71 Z726 71),Z3942,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R (R Z1450 u25 25) u61 61) u157 157),Z2028,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z3039 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z4043,Z958,Z958⟩,Z1583,(R u110 Z2366 110)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3324,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u7 Z1127 7),(R Z4114 u42 42),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,(R u110 Z2472 110)⟩,⟨⟨Z599,Z3825,Z599,Z599⟩,(R Z1321 u122 122),Z1905,(R u60 Z2667 60)⟩,⟨⟨Z771,(R Z3958 u42 42),Z771,Z771⟩,Z1481,(R u110 Z2154 110),Z2814⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3233 u59 59) u61 61) u191 191),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1000,(R (R Z4061 u26 26) u62 62),Z1000,Z1000⟩,Z1620,Z2388⟩,⟨⟨Z480,Z3412,Z480,Z480⟩,⟨Z1168,Z4132,Z1168,Z1168⟩,Z1795,Z2573⟩,⟨⟨(R Z631 u69 69),(R Z3907 u26 26),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1370,(R u70 Z1950 70),Z2700⟩,⟨⟨(R u65 Z828 65),Z3977,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1520,(R Z2217 u105 105),Z2837⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3263 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z4078,Z1041,Z1041⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2412⟩,⟨⟨Z519,Z3498,Z519,Z519⟩,⟨Z1198,(R Z4152 u50 50),Z1198,Z1198⟩,Z1833,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3923,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1402,(R u71 Z1993 71),Z2753⟩,⟨⟨Z884,(R Z4002 u50 50),Z884,Z884⟩,Z1539,(R u60 Z2243 60),Z2857⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2907,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,(R Z4030 u62 62),Z931,Z931⟩,Z1567,(R u110 Z2306 110)⟩,⟨⟨Z368,Z3306,Z368,Z368⟩,⟨(R u70 Z1099 70),(R Z4100 u62 62),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,(R (R Z2456 u46 46) u176 176)⟩,⟨⟨Z566,Z3645,Z566,Z566⟩,Z1298,Z1881,Z2645⟩,⟨⟨(R u71 Z732 71),Z3946,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1455,Z2038,Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u60 (R u58 Z3063 58) 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u148 148),(R Z4048 u26 26),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1587,(R u110 Z2371 110)⟩,⟨⟨Z453,Z3353,Z453,Z453⟩,⟨(R u71 Z1139 71),(R Z4118 u42 42),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1772,(R u121 Z2519 121)⟩,⟨⟨Z609,Z3895,Z609,Z609⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u6 Z1918 6),Z2679⟩,⟨⟨Z784,Z3962,Z784,Z784⟩,(R (R Z1507 u26 26) u62 62),(R (R Z2167 u105 105) u122 122),Z2819⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3242,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z4065,Z1004,Z1004⟩,Z1628,Z2393⟩,⟨⟨Z493,Z3424,Z493,Z493⟩,⟨Z1176,(R Z4138 u62 62),Z1176,Z1176⟩,Z1799,Z2580⟩,⟨⟨(R u6 Z644 6),Z3911,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1374,(R u7 Z1965 7),(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨(R u65 Z835 65),(R Z3983 u26 26),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,Z2221,Z2841⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u60 Z3271 60),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4082,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2416⟩,⟨⟨Z525,Z3517,Z525,Z525⟩,⟨Z1207,Z4157,Z1207,Z1207⟩,Z1841,Z2625⟩,⟨⟨(R u7 Z695 7),Z3927,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1407,(R u71 Z2000 71),Z2781⟩,⟨⟨Z894,(R Z4012 u62 62),Z894,Z894⟩,Z1544,Z2254,(R Z2880 u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2887,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z4017,Z905,Z905⟩,Z1550,Z2264⟩,⟨⟨(R u71 Z313 71),(R u60 Z3282 60),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),(R Z4088 u62 62),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1694,Z2422⟩,⟨⟨Z534,Z3546,Z534,Z534⟩,⟨(R u121 Z1246 121),Z4164,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1850,Z2630⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,Z2011,Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2936 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z4035,Z942,Z942⟩,Z1573,(R u110 Z2358 110)⟩,⟨⟨(R u65 Z399 65),(R Z3316 u124 124),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,(R Z4106 u50 50),Z1110,Z1110⟩,Z1746,(R u110 Z2463 110)⟩,⟨⟨Z576,Z3689,Z576,Z576⟩,Z1307,Z1890,Z2654⟩,⟨⟨Z751,Z3951,Z751,Z751⟩,Z1466,Z2049,Z2806⟩⟩,⟨⟨⟨Z162,Z3199,Z162,Z162⟩,⟨Z986,(R Z4053 u26 26),Z986,Z986⟩,(R Z1609 u160 160),(R u110 Z2381 110)⟩,⟨⟨Z466,Z3380,Z466,Z466⟩,⟨(R u71 Z1150 71),Z4124,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1778,(R u121 Z2529 121)⟩,⟨⟨Z618,Z3900,Z618,Z618⟩,Z1354,(R u70 Z1938 70),Z2689⟩,⟨⟨Z791,Z3967,Z791,Z791⟩,Z1512,(R (R Z2195 u59 59) u171 171),Z2829⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3255,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),(R Z4070 u50 50),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2399⟩,⟨⟨Z503,Z3446,Z503,Z503⟩,⟨Z1187,Z4143,Z1187,Z1187⟩,(R Z1824 u164 164),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,(R u7 Z1974 7),Z2742⟩,⟨⟨Z872,Z3992,Z872,Z872⟩,Z1532,Z2230,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2896,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,(R Z4021 u42 42),Z919,Z919⟩,Z1560,(R Z2274 u124 124)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3293,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z4092,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,Z2429⟩,⟨⟨(R Z553 u140 140),Z3610,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u121 Z1255 121),Z1866,Z2638⟩,⟨⟨(R u71 Z720 71),Z3938,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1427 u124 124),Z2022,Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z3036 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,Z4040,Z949,Z949⟩,Z1579,(R u110 Z2362 110)⟩,⟨⟨(R u65 Z411 65),Z3320,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1120 7),(R Z4111 u62 62),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,Z2467⟩,⟨⟨Z580,Z3757,Z580,Z580⟩,(R Z1318 u122 122),(R Z1901 u69 69),(R u60 Z2664 60)⟩,⟨⟨Z760,Z3955,Z760,Z760⟩,(R Z1478 u125 125),Z2060,Z2810⟩⟩,⟨⟨⟨Z189,Z3211,Z189,Z189⟩,⟨Z997,(R Z4057 u26 26),Z997,Z997⟩,Z1614,Z2385⟩,⟨⟨Z474,Z3386,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4128,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1786,Z2568⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1360,(R u110 (R u70 Z1946 70) 110),(R Z2697 u124 124)⟩,⟨⟨(R u65 Z821 65),Z3972,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2206,Z2834⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3259 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,(R Z4075 u62 62),Z1035,Z1035⟩,(R u1 Z1644 1),Z2409⟩,⟨⟨Z510,Z3489,Z510,Z510⟩,⟨Z1193,(R Z4148 u50 50),Z1193,Z1193⟩,Z1828,Z2601⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3920,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u60 Z1393 60),(R Z1979 u167 167),(R Z2750 u125 125)⟩,⟨⟨Z878,Z3998,Z878,Z878⟩,Z1536,(R u60 Z2240 60),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2903,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4026,Z926,Z926⟩,Z1564,(R (R (R (R Z2297 u41 41) u46 46) u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3300,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z4096,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1730,Z2433⟩,⟨⟨Z563,Z3633,Z563,Z563⟩,(R u121 Z1261 121),(R Z1877 u5 5),Z2642⟩,⟨⟨(R u71 Z727 71),Z3943,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R (R Z1451 u25 25) u61 61) u157 157),Z2033,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z3040 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u148 148),Z4044,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1584,(R u110 Z2367 110)⟩,⟨⟨Z448,Z3328,Z448,Z448⟩,⟨(R u7 Z1129 7),(R Z4115 u42 42),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,(R u110 Z2473 110)⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u6 Z1909 6),Z2674⟩,⟨⟨Z775,Z3959,Z775,Z775⟩,Z1483,(R u110 Z2156 110),Z2815⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3234 u59 59) u61 61) u191 191),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1001,(R Z4062 u26 26),Z1001,Z1001⟩,Z1621,Z2389⟩,⟨⟨Z481,Z3415,Z481,Z481⟩,⟨Z1170,(R Z4133 u50 50),Z1170,Z1170⟩,Z1796,Z2574⟩,⟨⟨Z633,(R Z3908 u26 26),Z633,Z633⟩,Z1371,(R u110 (R u70 Z1951 70) 110),Z2703⟩,⟨⟨(R u65 Z830 65),Z3978,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,(R Z2218 u105 105),Z2838⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3264,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,(R Z4079 u42 42),Z1043,Z1043⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨Z521,Z3500,Z521,Z521⟩,⟨Z1200,Z4153,Z1200,Z1200⟩,Z1834,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z686,Z3924,Z686,Z686⟩,Z1403,(R u71 Z1994 71),Z2756⟩,⟨⟨Z886,Z4004,Z886,Z886⟩,Z1540,Z2250,Z2858⟩⟩⟩,⟨⟨⟨⟨Z35,Z2908,Z35,Z35⟩,⟨Z933,Z4031,Z933,Z933⟩,Z1569,(R u110 Z2311 110)⟩,⟨⟨(R u1 Z370 1),Z3310,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z4101,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,(R (R Z2458 u46 46) u176 176)⟩,⟨⟨Z567,Z3651,Z567,Z567⟩,Z1300,Z1883,Z2646⟩,⟨⟨Z735,(R Z3947 u26 26),Z735,Z735⟩,Z1456,Z2040,Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u60 (R u58 Z3064 58) 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,(R Z4049 u26 26),Z978,Z978⟩,Z1589,(R u110 Z2372 110)⟩,⟨⟨Z457,Z3372,Z457,Z457⟩,⟨(R u71 Z1142 71),(R Z4119 u42 42),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1773,(R u121 Z2522 121)⟩,⟨⟨Z610,Z3896,Z610,Z610⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u6 Z1921 6),Z2680⟩,⟨⟨Z786,Z3963,Z786,Z786⟩,Z1508,Z2170,Z2820⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3244,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,(R Z4066 u42 42),Z1013,Z1013⟩,Z1631,Z2394⟩,⟨⟨Z495,Z3425,Z495,Z495⟩,⟨Z1178,Z4139,Z1178,Z1178⟩,Z1806,Z2583⟩,⟨⟨(R u6 Z647 6),Z3912,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,(R u7 Z1967 7),(R (R (R Z2726 u49 49) u61 61) u181 181)⟩,⟨⟨(R u65 Z837 65),(R Z3984 u26 26),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1528,(R Z2222 u105 105),Z2843⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3272,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),(R Z4083 u50 50),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1682 65),Z2418⟩,⟨⟨Z526,Z3519,Z526,Z526⟩,⟨Z1210,Z4158,Z1210,Z1210⟩,Z1846,Z2626⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,(R u71 Z2002 71),Z2782⟩,⟨⟨Z898,Z4013,Z898,Z898⟩,Z1545,Z2256,(R Z2881 u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
