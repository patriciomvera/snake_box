import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2457641 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17248936173) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 3506535) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356211759) (lf 139652607492186) (lf 35738356211759) (lf 35738356211759)) (lf 119311441764553)) (node (node (lf 1433759) (lf 8389501021) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 15704342533) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 139103322218701)) (node (node (lf 48932092846103) (lf 3219847) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953460905) (lf 15033171985) (lf 12953460905) (lf 12953460905)) (lf 128106595131529) (lf 141302345474265)) (node (node (lf 4228128799) (lf 3309873) (lf 4228128799) (lf 4228128799)) (node (lf 106115288604825) (lf 119858981978166) (lf 106115288604825) (lf 106115288604825)) (lf 16040714443) (lf 15638012073))) (node (node (node (lf 303109) (lf 1153052362330144976) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 3506553) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115691372703) (lf 136355146301546) (lf 106115691372703) (lf 106115691372703)) (lf 136904298930329)) (node (node (lf 1812127763) (lf 69826438225983) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 12080701492) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 53332690001951)) (node (node (lf 7969714099905612644488) (lf 3293453) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1396149973103861798) (lf 100065759117336) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1414163272302936090) (lf 128655343566906) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14027432137) (lf 129758144315562))) (node (node (node (lf 40134926082057) (lf 2089209) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 1105925) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371806279240076607646) (lf 122610379350171)) (node (node (lf 99516339658901) (lf 70927023841377) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 15301640199) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 123710025162911)) (node (node (lf 120407060603027) (lf 3375385) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 102265856147496) (lf 66524279136309) (lf 66524279136309)) (lf 7315497035) (lf 15638257863)) (node (node (lf 123708011454621) (lf 3162443) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860085) (lf 117661166649416) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755513507910) (lf 139104127639757))) (node (node (node (lf 1679505) (lf 8121032761) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 12885426181) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389089) (lf 68725987057749)) (node (node (lf 84022336846697872777953286) (lf 17249067201) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 12080021521) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 53332689952801)) (node (node (lf 4093878293) (lf 3195173) (lf 4093878293) (lf 4093878293)) (node (lf 94300641405253634983526424) (lf 109963242962996) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1695823) (lf 66527500509225)) (node (node (lf 55528894308389) (lf 3490139) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 138552693194836) (lf 139101174472885) (lf 139101174472885)) (lf 53332287348809) (lf 69826438291535)))) (node (node (node (node (lf 1335429) (lf 16040927441) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 3457387) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956063) (lf 136354475212896) (lf 69823350956063) (lf 69823350956063)) (lf 136904298930391)) (node (node (lf 1187857) (lf 141304224653533) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 16912449541) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 9298167940976811344076)) (node (node (lf 84628054252200188107210760) (lf 3350935) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916265447589) (lf 15435874321) (lf 103916265447589) (lf 103916265447589)) (lf 8560226109437932765320) (lf 8302034753247350751392)) (node (node (lf 4228112407) (lf 3359031) (lf 4228112407) (lf 4228112407)) (node (lf 7084382990303170461848) (lf 128655075131446) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8781650092566125297862) (lf 61030211084363))) (node (node (node (lf 1351813) (lf 1153052362061512880) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 3375485) (lf 100617059360931) (lf 100617059360931)) (node (lf 105015911309487) (lf 139654620758136) (lf 105015911309487) (lf 105015911309487)) (lf 9150593986187843141784)) (node (node (lf 10403111059) (lf 14093889002892771967038) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 12885426183) (lf 11879686315) (lf 11879686315)) (lf 8412634141899923931268) (lf 69825364451415)) (node (node (lf 7969822190145161560200) (lf 3244303) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1396149973036613654) (lf 116558433779736) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 129207314784459) (lf 129757741613220)) (node (node (lf 53328528777241) (lf 3506497) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399583387) (lf 109964048269376) (lf 103916399583387) (lf 103916399583387)) (lf 1744981) (lf 59930565189709))) (node (node (node (lf 7379382255801213173892) (lf 2089191) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678565896) (lf 1089553) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738221944865) (lf 999920078253801626)) (node (node (lf 6641530511650192507012) (lf 70927023611969) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 15704342535) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 140202699612375)) (node (node (lf 120409073901723) (lf 3490073) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772715033) (lf 117659019165736) (lf 31339772715033) (lf 31339772715033)) (lf 7315628109) (lf 15503777959)) (node (node (lf 8265006124671624773776) (lf 3178833) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95509714816837451367415836) (lf 126457259802696) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1540282755446259734) (lf 15906676909))) (node (node (node (lf 1679533) (lf 17249018073) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 14227767301) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 123709890978005)) (node (node (lf 118207768879251) (lf 141304224751809) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 12482723857) (lf 1450033) (lf 1450033)) (lf 99135754527527676485877828) (lf 106390194929471084095471648)) (node (node (lf 10537361557) (lf 3309863) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297269) (lf 123157382692916) (lf 136901614297269) (lf 136901614297269)) (lf 7449747535) (lf 16712016103)) (node (node (lf 125905424130211) (lf 3342687) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100905971869) (lf 125358687682646) (lf 139100905971869) (lf 139100905971869)) (lf 48934106505241) (lf 16040943847)))) (node (node (node (node (lf 1597575) (lf 15906709713) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 3309935) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823216705583) (lf 128658162139236) (lf 69823216705583) (lf 69823216705583)) (lf 123709622493385)) (node (node (lf 663569) (lf 140754468831452) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 1187847) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97926681115943859833552900) (lf 9298154428528259072156)) (node (node (lf 119307817394327) (lf 3514795) (lf 119307817394327) (lf 119307817394327)) (node (lf 103366442524836) (lf 16643981329) (lf 103366442524836) (lf 103366442524836)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 12819112095) (lf 3506487) (lf 12819112095) (lf 12819112095)) (node (lf 9150449853405299277976) (lf 105565599039546) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 12396576851988690042896) (lf 1630363545496281162))) (node (node (node (lf 188423) (lf 991317) (lf 188423) (lf 188423)) (node (lf 8486322021408760414342) (lf 3359103) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551866527) (lf 52232909840411)) (node (node (lf 29139004497941) (lf 141304358756543) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 14227767303) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 69825364418591)) (node (node (lf 50031738740763) (lf 3391763) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292327) (lf 125354526933016) (lf 12819292327) (lf 12819292327)) (lf 129207314768067) (lf 61029942616103)) (node (node (lf 87046200935750735069642768) (lf 3195205) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 855787295844155546) (lf 123158187999296) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330671253) (lf 13429788191944442740780))) (node (node (node (lf 630801) (lf 1892535) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 11274616837) (lf 128104447402149) (lf 128104447402149)) (lf 96718788228421268288176160) (lf 122060489179290)) (node (node (lf 30238247673875) (lf 70926620958785) (lf 30238247673875) (lf 30238247673875)) (node (lf 91277957943850287122169894) (lf 16912449543) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007486189767) (lf 9371954918371161194702)) (node (node (lf 981886983952629915) (lf 3244315) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953542169) (lf 126455112319016) (lf 35737953542169) (lf 35737953542169)) (lf 15906480331) (lf 57731273498697)) (node (node (lf 2886000675) (lf 3408215) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472891) (lf 139651399532616) (lf 139101174472891) (lf 139101174472891)) (lf 14564384919) (lf 139104127590573))) (node (node (node (lf 647185) (lf 16711884985) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 14630469637) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 121510733455565)) (node (node (lf 6715326495144419672198) (lf 17249018081) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11215908654132681342992) (lf 13422362641) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 99135754527527676485861384) (lf 141302345490653)) (node (node (lf 12684894365) (lf 3457321) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297257) (lf 136351522422836) (lf 136901614297257) (lf 136901614297257)) (lf 7449862223) (lf 16712016101)) (node (node (lf 99517413531813) (lf 3490145) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401632412) (lf 138552827412566) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287332377) (lf 17114718439)))) (node (node (node (node (lf 873787397950718084) (lf 17248886993) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 3408249) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691405487) (lf 128658296356966) (lf 106115691405487) (lf 106115691405487)) (lf 119311307448473)) (node (node (lf 1712273) (lf 139104060407996) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 10201653272) (lf 7315234859) (lf 7315234859)) (lf 117111747289283) (lf 69825498701915)) (node (node (lf 119307280490633) (lf 3178765) (lf 119307280490633) (lf 119307280490633)) (node (lf 846777897163456660) (lf 17046683665) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 14966579355) (lf 3391803) (lf 14966579355) (lf 14966579355)) (node (lf 34638576050203) (lf 119859250413626) (lf 34638576050203) (lf 34638576050203)) (lf 123709085573321) (lf 131407411765419))) (node (node (node (lf 1237127) (lf 1024053) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 3473791) (lf 57727649128487) (lf 57727649128487)) (lf 9371810785588751548590) (lf 12765570287955624935450)) (node (node (lf 117108257235091) (lf 140203773386943) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 14630469639) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 140202833862875)) (node (node (lf 87421711769747) (lf 3162391) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 138548666662936) (lf 1515577) (lf 1515577)) (lf 1053962173263995074) (lf 1612345848116068390)) (node (node (lf 123705863954585) (lf 3408201) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026805) (lf 136352327729216) (lf 35738222026805) (lf 35738222026805)) (lf 118761551593620) (lf 15906726061))) (node (node (node (lf 630813) (lf 8658034793) (lf 630813) (lf 630813)) (node (lf 101716705222821) (lf 12214255621) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421873) (lf 68725987057755)) (node (node (lf 47832447000599) (lf 141304359002305) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 10200743953) (lf 16040468655) (lf 16040468655)) (lf 8486430125394151096454) (lf 9371954918370892693662)) (node (node (lf 1946378261) (lf 3211553) (lf 1946378261) (lf 1946378261)) (node (lf 35737953443865) (lf 139649252048936) (lf 35737953443865) (lf 35737953443865)) (lf 14832738501) (lf 57731273269289)) (node (node (lf 11476983971) (lf 3539287) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021037) (lf 125358553464916) (lf 139100906021037) (lf 139100906021037)) (lf 53332287348821) (lf 61030076833871))) (node (node (node (lf 1695889) (lf 1153058409375531192) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 15301640197) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 139103053766813)) (node (node (lf 7896026205551422750854) (lf 9482770506747171569856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953460911) (lf 14362001425) (lf 12953460911) (lf 12953460911)) (lf 128107668906183) (lf 123710025179297)) (node (node (lf 14832607389) (lf 3457325) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184565) (lf 105565330604086) (lf 136902151184565) (lf 136902151184565)) (lf 14966989007) (lf 136904835899561)) (node (node (lf 6641602578041397330052) (lf 3359079) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356244535) (lf 126458467762266) (lf 35738356244535) (lf 35738356244535)) (lf 53332287234073) (lf 17114718383))))) (node (node (node (node (node (lf 286725) (lf 16040960209) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 3539303) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 125359358771296) (lf 35738356211743) (lf 35738356211743)) (lf 136903762043093)) (node (node (lf 1695903) (lf 8389500989) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 15704563818) (lf 102816082649251) (lf 102816082649251)) (lf 1450199766641705027) (lf 139103322218653)) (node (node (lf 84628054144109948558278664) (lf 3227907) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7084346957107568115856) (lf 15033573472) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668971721) (lf 123709890896033)) (node (node (lf 6375612447) (lf 3375413) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184553) (lf 123157516910646) (lf 136902151184553) (lf 136902151184553)) (lf 14966972615) (lf 136904835670185))) (node (node (node (lf 565253) (lf 1153052362330144944) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 3539321) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117047) (lf 138554169589866) (lf 140200686117047) (lf 140200686117047)) (lf 136903761928345)) (node (node (lf 1234000593027235859) (lf 1720445434923434078) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 7315234853) (lf 12214255623) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 69825498701903)) (node (node (lf 7969822190145161576596) (lf 3326221) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396149973103861782) (lf 102264782405656) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 129206509478091) (lf 129757943210180)) (node (node (lf 1318945) (lf 3375425) (lf 1318945) (lf 1318945)) (node (lf 1414164371814563866) (lf 136351925076026) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15101206733) (lf 130857655943338))) (node (node (node (lf 79791760605864921497911300) (lf 2040039) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347790445215167578120) (lf 1089543) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1581121) (lf 121510733373595)) (node (node (lf 117108525703317) (lf 70927023841345) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 15301927012) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 140202833862863)) (node (node (lf 120409073885339) (lf 3408153) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558569) (lf 105564391079976) (lf 35737953558569) (lf 35737953558569)) (lf 5436448837) (lf 15638257831)) (node (node (lf 123708011454617) (lf 3195211) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221977645) (lf 119860189937736) (lf 35738221977645) (lf 35738221977645)) (lf 1540282755513507862) (lf 139104127639725))) (node (node (node (lf 1286277) (lf 8120901689) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 12885991488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 53332555767837)) (node (node (lf 84023517546408279781031942) (lf 141304358772929) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452263) (lf 12080783412) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 106390194929471084095537232)) (node (node (lf 6241624093) (lf 3162407) (lf 6241624093) (lf 6241624093)) (node (lf 106115288719541) (lf 116560312827956) (lf 106115288719541) (lf 106115288719541)) (lf 5436465227) (lf 15638257893)) (node (node (lf 88255274414894044026257412) (lf 3539291) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472877) (lf 139652204838996) (lf 139101174472877) (lf 139101174472877)) (lf 66526963769431) (lf 69826438291503)))) (node (node (node (node (lf 1597573) (lf 16040927409) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 3178861) (lf 56628003282983) (lf 56628003282983)) (node (lf 34638576148527) (lf 138553498501216) (lf 34638576148527) (lf 34638576148527)) (lf 123709622509721)) (node (node (lf 139273) (lf 141304224653501) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 16912523388) (lf 837765199746654370) (lf 837765199746654370)) (lf 111063963566275) (lf 8265136760400524181660)) (node (node (lf 84628054252200188107194376) (lf 3416479) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916265447573) (lf 15436226662) (lf 103916265447573) (lf 103916265447573)) (lf 8560262138234951729288) (lf 9445746397716005191840)) (node (node (lf 6375596055) (lf 3408183) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405433594024) (lf 136351656640566) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1712209) (lf 61030211084331))) (node (node (node (lf 1613957) (lf 1153051262549885104) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 3391869) (lf 127005338427555) (lf 127005338427555)) (node (lf 105015911309471) (lf 139654889193596) (lf 105015911309471) (lf 105015911309471)) (lf 9150593986187708924056)) (node (node (lf 84672462880915) (lf 1720444884026638398) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 12886007872) (lf 11611234469) (lf 11611234469)) (lf 8412670170696942895236) (lf 52232909938719)) (node (node (lf 1269787) (lf 3260687) (lf 1269787) (lf 1269787)) (node (lf 12819308727) (lf 117657945423896) (lf 12819308727) (lf 12819308727)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 53330676293661) (lf 3522881) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911211163) (lf 116561118134336) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237829) (lf 59930565189677))) (node (node (node (lf 7379454313395251101828) (lf 2089175) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 1187973) (lf 97318121824421) (lf 97318121824421)) (lf 70922862469153) (lf 122060556427418)) (node (node (lf 7822122132367603810436) (lf 70926889590881) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 15704580202) (lf 4228243495) (lf 4228243495)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 120409073868947) (lf 3522841) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 119858042454056) (lf 66524279136297) (lf 66524279136297)) (lf 14027432139) (lf 1071984270166769830)) (node (node (lf 8265006124671490523280) (lf 3211601) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557187765) (lf 128656283091016) (lf 106115557187765) (lf 106115557187765)) (lf 122610110881991) (lf 16980484301))) (node (node (node (lf 918828892453732484) (lf 17249018041) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438613270563) (lf 14228168788) (lf 32438613270563) (lf 32438613270563)) (lf 106115557105825) (lf 123709890977997)) (node (node (lf 100615985504407) (lf 17249050849) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416622121) (lf 12483436602) (lf 35737416622121) (lf 35737416622121)) (lf 99135164195684672269221896) (lf 106390194929471083827036192)) (node (node (lf 12684861595) (lf 3375401) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719529) (lf 125356405981236) (lf 106115288719529) (lf 106115288719529)) (lf 5302214727) (lf 15638257865)) (node (node (lf 99517413499043) (lf 3375457) (lf 99517413499043) (lf 99517413499043)) (node (lf 7084401006900703232156) (lf 126458199326806) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426882073) (lf 17114718443)))) (node (node (node (node (lf 1335443) (lf 17248919761) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 3482023) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823216705567) (lf 136354743648356) (lf 69823216705567) (lf 69823216705567)) (lf 136904298930389)) (node (node (lf 1187977) (lf 140754468831420) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 1105937) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 112713432342723) (lf 9298167940976408625308)) (node (node (lf 119309428007063) (lf 3547567) (lf 119309428007063) (lf 119309428007063)) (node (lf 103366442524820) (lf 16644186232) (lf 103366442524820) (lf 103366442524820)) (lf 58829979623499) (lf 1876069)) (node (node (lf 14966595743) (lf 3522871) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 109963645616186) (lf 1531963) (lf 1531963)) (lf 12396644407632502292496) (lf 1630363545496281130))) (node (node (node (lf 319495) (lf 991285) (lf 319495) (lf 319495)) (node (lf 8486322024707362447494) (lf 3383707) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551833775) (lf 1558297154291458122)) (node (node (lf 83418980840616371454885892) (lf 17114718431) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685025453) (lf 14228185172) (lf 12685025453) (lf 12685025453)) (lf 43435608825923) (lf 105784551419033653416149022)) (node (node (lf 50031738707987) (lf 3178773) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819292311) (lf 126454038577176) (lf 12819292311) (lf 12819292311)) (lf 981897982156300482) (lf 61029808136231)) (node (node (lf 87046201075363972919820304) (lf 3227975) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 103366643761306) (lf 125357211287616) (lf 103366643761306) (lf 103366643761306)) (lf 120960776315076) (lf 15906726117))) (node (node (node (lf 237573) (lf 1761463) (lf 237573) (lf 237573)) (node (lf 97318121824393) (lf 11275378728) (lf 97318121824393) (lf 97318121824393)) (lf 96718788228421268019740704) (lf 1810525)) (node (node (lf 47830433718291) (lf 141304359002361) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 16912539772) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 8265145767599913156766)) (node (node (lf 981886983818403986) (lf 3277083) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524816023605) (lf 128654135607336) (lf 66524816023605) (lf 66524816023605)) (lf 14027432133) (lf 57731273498665)) (node (node (lf 1306066984232058915) (lf 3424599) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 103916399665325) (lf 117661971955796) (lf 103916399665325) (lf 103916399665325)) (lf 14967038151) (lf 9298226494919463764140))) (node (node (node (lf 9961593105864873607174) (lf 141303956185305) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 14630821978) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 139103053766869)) (node (node (lf 7895918115861830975622) (lf 17249018049) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702701) (lf 13422960712) (lf 11879702701) (lf 11879702701)) (lf 119310502125765) (lf 123710025212065)) (node (node (lf 14832378013) (lf 3522857) (lf 14832378013) (lf 14832378013)) (node (lf 136901614297241) (lf 138550545711156) (lf 136901614297241) (lf 136901614297241)) (lf 100949364644900102929465414) (lf 15638241481)) (node (node (lf 125905692598437) (lf 3514795) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298010295745849426076) (lf 139652339056726) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526426865737) (lf 16040911055)))) (node (node (node (node (lf 1089541) (lf 17248886961) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 3424633) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691405471) (lf 136354877866086) (lf 106115691405471) (lf 106115691405471)) (lf 136903762026649)) (node (node (lf 1204243) (lf 1153060608667254972) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 11274616839) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 53332690034719)) (node (node (lf 119309428007061) (lf 3195149) (lf 119309428007061) (lf 119309428007061)) (node (lf 1499191) (lf 17046839422) (lf 1499191) (lf 1499191)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 12819095703) (lf 3440955) (lf 12819095703) (lf 12819095703)) (node (lf 1414164371881812010) (lf 123157785346106) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14027448521) (lf 130857723322570))) (node (node (node (lf 1368199) (lf 827477) (lf 1368199) (lf 1368199)) (node (lf 57728185999399) (lf 3506559) (lf 57728185999399) (lf 57728185999399)) (lf 9371810785588751548574) (lf 1558296054712582170)) (node (node (lf 99516339626131) (lf 1153061708313116862) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 14630838362) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 123710025195679)) (node (node (lf 102815008792731) (lf 3211543) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558581) (lf 139648178307096) (lf 35737953558581) (lf 35737953558581)) (lf 1053962173398212802) (lf 13208364209916567142438)) (node (node (lf 123708011454623) (lf 3457353) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026797) (lf 138551351017536) (lf 35738222026797) (lf 35738222026797)) (lf 120960574849172) (lf 139104127639781))) (node (node (node (lf 9887797121271134814212) (lf 8658034777) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222793) (lf 12214902838) (lf 101716705222793) (lf 101716705222793)) (lf 106115691421857) (lf 53332555816989)) (node (node (lf 47830836371475) (lf 17249067257) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 10201735192) (lf 11745452199) (lf 11745452199)) (lf 8486466154191170060422) (lf 9371950412022486253726)) (node (node (lf 4093878299) (lf 3277089) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023593) (lf 100067638165556) (lf 66524816023593) (lf 66524816023593)) (lf 15906480325) (lf 66527500738633)) (node (node (lf 93469629776035) (lf 3359067) (lf 93469629776035) (lf 93469629776035)) (node (lf 139100906021021) (lf 126458065109076) (lf 139100906021021) (lf 139100906021021)) (lf 48934106603593) (lf 61030076833839))) (node (node (node (lf 1302663) (lf 2072701) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 15301910628) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 123709890928845)) (node (node (lf 1253401) (lf 3162371) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 14362484822) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013061) (lf 141302345490641)) (node (node (lf 8117414157133615939732) (lf 3522863) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101716973658265) (lf 109963377180726) (lf 101716973658265) (lf 101716973658265)) (lf 16040730831) (lf 128108474212521)) (node (node (lf 8412490009117514285188) (lf 3408231) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244527) (lf 128657491050586) (lf 35738356244527) (lf 35738356244527)) (lf 66526963769369) (lf 140203773485231))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16040960177) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 3391851) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823350956087) (lf 126458870415456) (lf 69823350956087) (lf 69823350956087)) (lf 119311441764505)) (node (node (lf 1695919) (lf 8389369917) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 16643981317) (lf 129204361715875) (lf 129204361715875)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 84628054252200188107210772) (lf 3252619) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1482805) (lf 15301640209) (lf 1482805) (lf 1482805)) (lf 8560262142083443769540) (lf 123709622460577)) (node (node (lf 2080595991) (lf 3391797) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184537) (lf 125356540198966) (lf 136902151184537) (lf 136902151184537)) (lf 16040714439) (lf 9150634525732254580904))) (node (node (node (lf 1122437) (lf 1071986469257216176) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 3187075) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200686117039) (lf 139653681234026) (lf 140200686117039) (lf 140200686117039)) (lf 9150593986187843240136)) (node (node (lf 10134659219) (lf 1720445434923434046) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 12214919222) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 69825498701855)) (node (node (lf 7969822186296669536392) (lf 3162383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396146674501730326) (lf 105563317338136) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 120410282221763) (lf 129757943210148)) (node (node (lf 53330676293663) (lf 3408193) (lf 53330676293663) (lf 53330676293663)) (node (lf 105016045559979) (lf 138550948364346) (lf 105016045559979) (lf 105016045559979)) (lf 15101206729) (lf 1941613))) (node (node (node (lf 110512261243017) (lf 2040023) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826474012186542088) (lf 139269) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356228129) (lf 122610245001371)) (node (node (lf 117110136316053) (lf 70927023808609) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 15435874311) (lf 4228259887) (lf 4228259887)) (lf 98531217785703672605851654) (lf 140202833862815)) (node (node (lf 102815008776339) (lf 3424537) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558553) (lf 109962437656616) (lf 35737953558553) (lf 35737953558553)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 7084274890716363292816) (lf 3342667) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221977629) (lf 123158724870216) (lf 35738221977629) (lf 35738221977629)) (lf 1540279456911376406) (lf 16980484325))) (node (node (node (lf 1417373) (lf 13872528070709319761976) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 13422362629) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691323553) (lf 68725987057741)) (node (node (lf 87421443301523) (lf 17249050873) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 12214255633) (lf 16040583343) (lf 16040583343)) (lf 48933703852103) (lf 106389051217826615441096736)) (node (node (lf 85837127663781805736280084) (lf 3211559) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107974313) (lf 117659824472116) (lf 101717107974313) (lf 101717107974313)) (lf 5436465223) (lf 128108608659657)) (node (node (lf 95119098552483) (lf 3178845) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472861) (lf 119861129461846) (lf 139101174472861) (lf 139101174472861)) (lf 53332287348761) (lf 13503516619794991923246)))) (node (node (node (node (lf 1204359) (lf 16040730801) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 3342701) (lf 56628540153895) (lf 56628540153895)) (node (lf 34638576148511) (lf 139653010145376) (lf 34638576148511) (lf 34638576148511)) (lf 136903762043081)) (node (node (lf 270353) (lf 141304224522429) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 17046683653) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 9298167940976811344028)) (node (node (lf 88520954929301) (lf 3449251) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 15704342545) (lf 101716973625493) (lf 101716973625493)) (lf 8560262142083443769480) (lf 9445746397716005126304)) (node (node (lf 10805829787) (lf 3424567) (lf 10805829787) (lf 10805829787)) (node (lf 9150418326558640242840) (lf 138550679928886) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 53331750412361) (lf 59930564976683))) (node (node (node (lf 1105927) (lf 1024121) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 3416479) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866551) (lf 1794139)) (node (node (lf 1220629) (lf 17249067231) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 13422362631) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 69825364451359)) (node (node (lf 50029859676187) (lf 3293455) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639127) (lf 119856968712216) (lf 12416639127) (lf 12416639127)) (lf 129206509461699) (lf 1892455)) (node (node (lf 53330676293657) (lf 3547567) (lf 53330676293657) (lf 53330676293657)) (node (lf 104466222637226) (lf 117660629778496) (lf 104466222637226) (lf 104466222637226)) (lf 121510599237781) (lf 68726792478797))) (node (node (node (lf 237585) (lf 2089143) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 10200743941) (lf 101716168335525) (lf 101716168335525)) (lf 96718788228421268288241712) (lf 999920078253801626)) (node (node (lf 7822230220957683957892) (lf 70926889590849) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 16643981319) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 140202699612367)) (node (node (lf 837756402579759250) (lf 3162395) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136281) (lf 123156577386536) (lf 66524279136281) (lf 66524279136281)) (lf 13758980293) (lf 1908841)) (node (node (lf 1335331) (lf 3342673) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 136352864600136) (lf 106115557187757) (lf 106115557187757)) (lf 14967054551) (lf 16980484269))) (node (node (node (lf 253969) (lf 16712016089) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 14362001413) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 139103322218715)) (node (node (lf 118208171548823) (lf 17249050817) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416605737) (lf 12885426193) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527523827993837576) (lf 106390194929469984315408416)) (node (node (lf 14832345243) (lf 3408169) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719513) (lf 126455917625396) (lf 106115288719513) (lf 106115288719513)) (lf 7449731147) (lf 15638257833)) (node (node (lf 125905692565667) (lf 3408225) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401697964) (lf 128657222615126) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332287332425) (lf 16040943823)))) (node (node (node (node (lf 1597587) (lf 17248919729) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 3252619) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672799) (lf 138553766936676) (lf 69823216672799) (lf 69823216672799)) (lf 123709622493337)) (node (node (lf 1319057) (lf 140754468700348) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 1187975) (lf 1417261) (lf 1417261)) (lf 117111478853827) (lf 1826911)) (node (node (lf 119307817394325) (lf 3383707) (lf 119307817394325) (lf 119307817394325)) (node (lf 101167217803412) (lf 16912449553) (lf 101167217803412) (lf 101167217803412)) (lf 50033081278531) (lf 7315726437)) (node (node (lf 10671579287) (lf 3178809) (lf 10671579287) (lf 10671579287)) (node (lf 34638710399003) (lf 116560715481146) (lf 34638710399003) (lf 34638710399003)) (lf 114912858317001) (lf 1630363545428901930))) (node (node (node (lf 581639) (lf 1024101) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 3408255) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833759) (lf 12765570287955624935450)) (node (node (lf 86321931657363) (lf 17114718399) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 14362001415) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 123710025195735)) (node (node (lf 10404224882845128286226) (lf 3195157) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282290327) (lf 128653061865496) (lf 12282290327) (lf 12282290327)) (lf 1053955576194228418) (lf 1612349146718330950)) (node (node (lf 123705863954589) (lf 3342663) (lf 123705863954589) (lf 123705863954589)) (node (lf 104466155389082) (lf 126456722931776) (lf 104466155389082) (lf 104466155389082)) (lf 990910679573102740) (lf 16980484331))) (node (node (node (lf 368645) (lf 1144050660230742198) (lf 368645) (lf 368645)) (node (lf 101716168335497) (lf 12080021509) (lf 101716168335497) (lf 101716168335497)) (lf 96718788228420168508112928) (lf 53332555817045)) (node (node (lf 30238650343447) (lf 17249067261) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 17046683655) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 9371954918371161194654)) (node (node (lf 1286173) (lf 3522845) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 136350717116456) (lf 66524279119913) (lf 66524279119913)) (lf 14832771277) (lf 66527500755017)) (node (node (lf 11208532131) (lf 3473751) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 119860995244116) (lf 103916399665309) (lf 103916399665309)) (lf 999917878962077846) (lf 1957999))) (node (node (node (lf 1302673) (lf 141303956185273) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 15033171973) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 121510733455517)) (node (node (lf 7896026202252887867526) (lf 141303956119745) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106114751783081) (lf 14227767313) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147973) (lf 123710025179345)) (node (node (lf 12684861589) (lf 3195179) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703145) (lf 139650057355316) (lf 106115288703145) (lf 106115288703145)) (lf 14027448523) (lf 15638241449)) (node (node (lf 125906229469349) (lf 3391845) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 123159932829786) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526426865689) (lf 16040911023)))) (node (node (node (node (lf 73733) (lf 15638077617) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 3449251) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200686117051) (lf 138553901154406) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930377)) (node (node (lf 1543675923) (lf 2089087) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 11275395112) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 53332690001999)) (node (node (lf 101715631349897) (lf 3244301) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339772698647) (lf 92369177608216) (lf 31339772698647) (lf 31339772698647)) (lf 12175328513094859710530) (lf 130307766132901)) (node (node (lf 14966579351) (lf 3522875) (lf 14966579351) (lf 14966579351)) (node (lf 1414164371881811994) (lf 125356808634426) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 15101206735) (lf 130857723322538))) (node (node (node (lf 1630343) (lf 827445) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 3539327) (lf 57727112241161) (lf 57727112241161)) (lf 9371810785588751483038) (lf 1558297154224209946)) (node (node (lf 117108525670547) (lf 2105473) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 15033171975) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 123710025162959)) (node (node (lf 120407194837147) (lf 3227927) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813353) (lf 98967321215016) (lf 31339772813353) (lf 31339772813353)) (lf 1679437) (lf 1612349146650951718)) (node (node (lf 106113677893785) (lf 3490121) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026781) (lf 139650862661696) (lf 35738222026781) (lf 35738222026781)) (lf 990910679573102740) (lf 130307900350669))) (node (node (node (lf 1286289) (lf 8658034745) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 12482723845) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 68725718605909)) (node (node (lf 47832446984211) (lf 141304358969537) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226795) (lf 11274616849) (lf 12819226795) (lf 12819226795)) (lf 8486466157489772093574) (lf 1843297)) (node (node (lf 6241361947) (lf 3359011) (lf 6241361947) (lf 6241361947)) (node (lf 66524816023577) (lf 102266661453876) (lf 66524816023577) (lf 66524816023577)) (lf 15906611405) (lf 66527500738601)) (node (node (lf 1351717) (lf 3391835) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 128657088397396) (lf 106115557138605) (lf 106115557138605)) (lf 66526426882133) (lf 69826438324303))) (node (node (node (lf 1433735) (lf 8658067565) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 15435874309) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 139103322218709)) (node (node (lf 31338296188951) (lf 3187075) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879686313) (lf 14630469649) (lf 11879686313) (lf 11879686313)) (lf 128107132035269) (lf 123710025113761)) (node (node (lf 1302559) (lf 3178801) (lf 1302559) (lf 1302559)) (node (lf 136901614280873) (lf 116560447045686) (lf 136901614280873) (lf 136901614280873)) (lf 13893198023) (lf 16712016073)) (node (node (lf 8412526037914533249156) (lf 3424615) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356244511) (lf 136354072559706) (lf 35738356244511) (lf 35738356244511)) (lf 66526426767385) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 1204357) (lf 17248936169) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 3441003) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823350956079) (lf 128657893703776) (lf 69823350956079) (lf 69823350956079)) (lf 123709622509769)) (node (node (lf 927837191354318982) (lf 14020102025498287898684) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 16644087928) (lf 129205167055019) (lf 129205167055019)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 84628054252196339615170568) (lf 3285391) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11363464596172608667668) (lf 15302008932) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7969930299079227113608) (lf 9445746397716005191888)) (node (node (lf 4228112411) (lf 3424565) (lf 4228112411) (lf 4228112411)) (node (lf 136901614182553) (lf 126456051843126) (lf 136901614182553) (lf 136901614182553)) (lf 16040845519) (lf 1925227))) (node (node (node (lf 1220741) (lf 1153052362329948336) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 3219847) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200686117023) (lf 138555109113976) (lf 140200686117023) (lf 140200686117023)) (lf 8265118743802991411352)) (node (node (lf 10403094675) (lf 1720445434923302974) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 12483354682) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7822338331541218279556) (lf 52232909938767)) (node (node (lf 7969822190145161576584) (lf 3211535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437260579666835849238) (lf 109961363914776) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129206375243971) (lf 127558718357668)) (node (node (lf 35736342732825) (lf 3440961) (lf 35736342732825) (lf 35736342732825)) (node (lf 105016045559963) (lf 139650460008506) (lf 105016045559963) (lf 105016045559963)) (lf 8265082710607389065360) (lf 68726792478821))) (node (node (node (lf 6198790635083801870468) (lf 2039991) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 1187845) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356162593) (lf 122060556427466)) (node (node (lf 117110136348821) (lf 70927023808577) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 15436144742) (lf 7449485359) (lf 7449485359)) (lf 98531217821735768159698950) (lf 122610245099727)) (node (node (lf 120407194820755) (lf 3473689) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023607) (lf 116559507521576) (lf 66524816023607) (lf 66524816023607)) (lf 7315529805) (lf 16040911015)) (node (node (lf 8264866511433774596240) (lf 3490127) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311925) (lf 125357748158536) (lf 68723839311925) (lf 68723839311925)) (lf 12617996333166656798742) (lf 15906676941))) (node (node (node (lf 1679517) (lf 17249018089) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 13422862408) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744817) (lf 105181121517887267174711324)) (node (node (lf 100615582834835) (lf 141304224751841) (lf 100615582834835) (lf 100615582834835)) (node (lf 8781505959783715651750) (lf 12215001142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729796874311) (lf 106390194929471084095537184)) (node (node (lf 10805813403) (lf 3227943) (lf 10805813403) (lf 10805813403)) (node (lf 101717107974297) (lf 119858847760436) (lf 101717107974297) (lf 101717107974297)) (lf 6376005711) (lf 128108608659625)) (node (node (lf 99517145063587) (lf 3318163) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971885) (lf 123159664394326) (lf 139100905971885) (lf 139100905971885)) (lf 66526426882121) (lf 13503584176538449985582)))) (node (node (node (node (lf 1335431) (lf 17248919785) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 3285391) (lf 30239724199971) (lf 30239724199971)) (node (lf 69823216705591) (lf 126459138850916) (lf 69823216705591) (lf 69823216705591)) (lf 119311441666201)) (node (node (lf 401425) (lf 139104127525053) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 17046741118) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715075) (lf 9298167940976811278492)) (node (node (lf 119307280507029) (lf 3482023) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996881045) (lf 15704662122) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443753096) (lf 9445746397715736690848)) (node (node (lf 10805829783) (lf 3473719) (lf 10805829783) (lf 10805829783)) (node (lf 9150449853405433495704) (lf 139650191573046) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 53331750395977) (lf 61030076604459))) (node (node (node (lf 73735) (lf 991333) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 3441021) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866543) (lf 51133398212635)) (node (node (lf 29138736029715) (lf 17249067199) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 13422878792) (lf 15906218155) (lf 15906218155)) (lf 8412670172896167501956) (lf 69825364418639)) (node (node (lf 50031738724379) (lf 3326223) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 123155503644696) (lf 105015642742935) (lf 105015642742935)) (lf 129207314800843) (lf 61029942616135)) (node (node (lf 87045020344130017658339344) (lf 3424579) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 104466222637210) (lf 119859653066816) (lf 104466222637210) (lf 104466222637210)) (lf 119311307415701) (lf 68726792478765))) (node (node (node (lf 368657) (lf 1892567) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 10201636888) (lf 92919941079177) (lf 92919941079177)) (lf 96718788228421268288241696) (lf 120960977551514)) (node (node (lf 1237015) (lf 70926889394241) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 16644104312) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 140202699612319)) (node (node (lf 981871590655615122) (lf 3195163) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953542185) (lf 125355600674856) (lf 35737953542185) (lf 35737953542185)) (lf 14832738507) (lf 66527500755045)) (node (node (lf 2617548835) (lf 3359063) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187741) (lf 138551887888456) (lf 106115557187741) (lf 106115557187741)) (lf 122610110881943) (lf 139104127590605))) (node (node (node (lf 385041) (lf 16712016057) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 14362386518) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728417) (lf 123709890977949)) (node (node (lf 118209782161559) (lf 141304224555201) (lf 118209782161559) (lf 118209782161559)) (node (lf 11215841098488869093392) (lf 12886089792) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 99135754527527676485877768) (lf 123710025212113)) (node (node (lf 10805813397) (lf 3424553) (lf 10805813397) (lf 10805813397)) (node (lf 101717107875993) (lf 128654940913716) (lf 101717107875993) (lf 101717107875993)) (lf 7449731143) (lf 128108608430249)) (node (node (lf 125906229436579) (lf 3440993) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697948) (lf 136353804124246) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526963769429) (lf 16040943791)))) (node (node (node (node (lf 1597603) (lf 15906513073) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 3375481) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691405495) (lf 139653278580836) (lf 106115691405495) (lf 106115691405495)) (lf 136903762026697)) (node (node (lf 1450129) (lf 1153060608667254972) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 10200743943) (lf 3288703019) (lf 3288703019)) (lf 125907571876035) (lf 53332690034775)) (node (node (lf 101715094446217) (lf 3178761) (lf 101715094446217) (lf 101715094446217)) (node (lf 103366241058964) (lf 16912621692) (lf 103366241058964) (lf 103366241058964)) (lf 58829979639883) (lf 6778560549)) (node (node (lf 12819095707) (lf 3359035) (lf 12819095707) (lf 12819095707)) (node (lf 33539064422427) (lf 117660227125306) (lf 33539064422427) (lf 33539064422427)) (lf 14027448525) (lf 130307900137643))) (node (node (node (lf 1122439) (lf 1024085) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 3441023) (lf 1384489) (lf 1384489)) (lf 7084410014100092207262) (lf 1558297154291458074)) (node (node (lf 99516071190675) (lf 17114587327) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 14362402902) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 123710025195727)) (node (node (lf 10404368998033204142098) (lf 3227925) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855785096552431766) (lf 136349643374616) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053962173398221003) (lf 1612349146718330918)) (node (node (lf 106113677910169) (lf 3375433) (lf 106113677910169) (lf 106113677910169)) (node (lf 1548349) (lf 128655746220096) (lf 1548349) (lf 1548349)) (lf 120960776315028) (lf 15906726093))) (node (node (node (lf 368669) (lf 2039929) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 12080685108) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421881) (lf 53332555817037)) (node (node (lf 47830836387863) (lf 141304359002337) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 17046757502) (lf 12819243183) (lf 12819243183)) (lf 7896134315035445444742) (lf 9371954918371161129118)) (node (node (lf 2214830107) (lf 3178785) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119897) (lf 138549740404776) (lf 66524279119897) (lf 66524279119897)) (lf 15906513101) (lf 66527500754985)) (node (node (lf 11476967587) (lf 3490135) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 123159530176596) (lf 139100906021045) (lf 139100906021045)) (lf 1777753) (lf 69826438324327))) (node (node (node (lf 1433745) (lf 136904835801273) (lf 1433745) (lf 1433745)) (node (lf 96218878664867) (lf 15033475168) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595480224) (lf 139103053766861)) (node (node (lf 7896026205551489900678) (lf 17248821441) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879702697) (lf 14228267092) (lf 11879702697) (lf 11879702697)) (lf 110514274869385) (lf 141302345490649)) (node (node (lf 14832345237) (lf 3260715) (lf 14832345237) (lf 14832345237)) (node (lf 106115288703129) (lf 102266795671606) (lf 106115288703129) (lf 106115288703129)) (lf 14027448519) (lf 136904835899593)) (node (node (lf 125906229502117) (lf 3424613) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 125358956118106) (lf 1564735) (lf 1564735)) (lf 66526963769417) (lf 17114718415)))) (node (node (node (node (lf 172037) (lf 17248690353) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 3473785) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115691372719) (lf 139653412798566) (lf 106115691372719) (lf 106115691372719)) (lf 123709622395033)) (node (node (lf 1812111379) (lf 70927023595583) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 12080021511) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 69825498701911)) (node (node (lf 6789122479188201341064) (lf 3260685) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307581975) (lf 98966247473176) (lf 34638307581975) (lf 34638307581975)) (lf 113813212455107) (lf 128108474179749)) (node (node (lf 14966841503) (lf 3277117) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455803985946) (lf 126456320278586) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 123709085556937) (lf 1071986469458493610))) (node (node (node (lf 1122313) (lf 696373) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 57349) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588483047582) (lf 122610379350219)) (node (node (lf 117110136283283) (lf 70927023841401) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 15033491552) (lf 1433647) (lf 1433647)) (lf 47834057990211) (lf 140202833862871)) (node (node (lf 102814874558611) (lf 3277079) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813337) (lf 100066832859176) (lf 31339772813337) (lf 31339772813337)) (lf 5436448843) (lf 16040927463)) (node (node (lf 123705863938201) (lf 3539273) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311931) (lf 116561655005256) (lf 68723839311931) (lf 68723839311931)) (lf 1761367) (lf 130307900350637))) (node (node (node (lf 1417361) (lf 8121032793) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 12483338298) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 53332555767885)) (node (node (lf 47832447049751) (lf 17249067233) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 11275477032) (lf 16040452267) (lf 16040452267)) (lf 8486466157489704943750) (lf 53332690051105)) (node (node (lf 4093911069) (lf 3391779) (lf 4093911069) (lf 4093911069)) (node (lf 66524279021593) (lf 105565196386356) (lf 66524279021593) (lf 66524279021593)) (lf 8707854109071898132676) (lf 57731139051561)) (node (node (lf 55528357437477) (lf 3440987) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138589) (lf 136353669906516) (lf 106115557138589) (lf 106115557138589)) (lf 48934106603545) (lf 69826438324271))) (node (node (node (lf 1695879) (lf 8658067517) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 15436128358) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 123709890928797)) (node (node (lf 48930482233367) (lf 3195139) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953460909) (lf 14630920282) (lf 12953460909) (lf 12953460909)) (lf 128107668906181) (lf 123709890961617)) (node (node (lf 2214846491) (lf 3211569) (lf 2214846491) (lf 2214846491)) (node (lf 136901614280857) (lf 117659958689846) (lf 136901614280857) (lf 136901614280857)) (lf 14966972619) (lf 16712016041)) (node (node (lf 8412526040113556504708) (lf 3457383) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956091) (lf 138553095848026) (lf 69823350956091) (lf 69823350956091)) (lf 123709622509781) (lf 16040960233))))))
set_option maxRecDepth 524288 in
private def p2457641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xffc202813501c6253c513893a99eb1a144484cf3860211c2515ca2d14550156536805512ad260e66b89828c0f1074627405594da015407f80fd0c0e32e2678c8c519bb1a644534607804200743038a51109e29f43ab824512d6334648a89890641181e095884f109629f454681a3064226244c68915121a285c51b8cd10e9a1d3c3aa8a7914ca337453083010c0e29d446288a7106220b434a869914d22a2453886730c9533be4638a8c99db0c0423d4cd19066219452a882f106220b453c8a69151207d46688a6107c233561ba831099831f3c035405580aa330406c8cd499d723b45444cd594b233546654ce987ae2a2266aca5919aa2942673c6690c953356523801b106620bc52a8a7906ca07d418a831102ea1dd464b4cc1998229b402a8cd512ad33961c18cac99ab29444278cd514f9338e3e2882a99ab1d3410180fb0e9e1d5453c8a6519ba33545304ce187c601aa303ca471482006c30385a511ee20a4387871110561af436087c70f92021c03582e502f211da660ca6d197229b402a80ff01fa0c7c4ab8a6d01f6008c00e8cc1035a29d4427884b14fa2a3441788c714f2219450b8a1f122a243c51889bb114a1ccc2768cdb14c9337e24e85b299bb06b453a8cdb8c0e20c44168a691512128c33e85b299b3285c66bca33146133065308a510406330466aca471482006c41788311066332453c8a6914aa31040244cc9905e20cc53c8a5503ea0dd41314cc194a220bc3ba8a78997b0c0412f4cbb89461c9a656c30104c932a650f8864994b12ec39a4967905e29e202ac055194a036452c8ccb14b21d5c65d4003948a000c51f8073043624a450a8966994b0154536890512af211454249058eae329a02acca901b2296466580ff01fa008400e8055049225c44878a1f1066219452a88bd105e20c44168a7914d22a246688a6108970f84164c7c51125015665480d914b203fc07e81a3030a04ac0678a471482014c5228003000228fc16182c914ba04d44a6894f11fa240465689271276259443280730436285c2b08915139e27e402a8cc1194a06b45388a8114ea112c1da8287010e1aec0d0444b948e29042158429010d0b261618ca901b2296416480ff01fa06140298a450006000451f844b00e62494493892911fa24044828957195a253c4b38865026e086c50b8915132e273c5188cc900a629140d986970b821ccc4518cb1909a2a3244bc83314a9112e52c8cbd0896298402a8915109a285c546883310ca22fc4628a55117a20bc4188a8914ea29e453483e10f8a19f444b444b888e11242258865142e24544cb839a80ab0b0c0c2805500a6291400089cf198204dc658894c99a723644484ca994da32a465c4cc9888e11241cd4cbf8946143a651c4ed136724444de43998f76224a164c20305920e644d9820d14b2328c3ab8cca994729640c28ca3072e03fc07e80cf00a62914010801f003a28fc124896b12da25c448a890b121e273c4fc8985143e0c1c52a8847150a21944178831105a29e45348a89197e3324039892511fa255c6688a6103660d8c462833708462a32668c8bd199f06b453a867d199b1f144484cc9898617042b88734997f29644298a6c936729f44d9885114b132ae4e98a1d146d26ce53e80d9109e29b2483ca1513650e660c282c919460e5c1cc80ff01fa01540298a450006000451f8239120e04dc6558a59197229b465e8cbf122a273c6608073124e24044ba8cc904e9332e4238a849993291451f8073124a23f465f8915146232b44268a8d198f1f5c4524cc58cfa1f14661c8eb1121330635384c30b8132fe17481a30042007c4c18a17060e29544238a8510ca22f4225882d14c22a241b18976997b296465dc85114f932e64298a58996f194c3194cb58f8a226a659c7f1105132c647e897d05e125de1f0847a920f08e416480ff01fa01545228003147e25344a7895311fa24044838927127625944bb807304ea32ac52c8ca513f2245450b8847150a32b44324caf91b20f844494cad92fa0154522844b05e132ae06c8ca9841a29b4653c84f14f932960018001147e038c10d84c30fb21cd2651c05500a6000c000813504e632864a98a0f12ed327e51989f8993b15640354c9b894a16bc18b83df19330f740354c8f8a9e323a64bc7270e4a156c3e4806a992b1fa43d14c93917e2292648c551055e01aa647c5511121323613c83b0991710c421780869913037c06e8c80990f0c8439b8c85931e320e50989fe9903084c10a8c4b9896001263fc179075d31f61d78c7b833e192a63cc14b0c9531de258858898eb03641914c73841a0c82638c7b50f3531be33b806a98db0f6c62a4c6b8f3a1e8c15d855100d531a646a889298cf1fac3ce4c6591aa2242631c9271237016c480891a91f723ec0024c618a621e8262fc00500b623ec512891898bb285c62dca33131131663e6806a98af1f2c0354c558f861f040354c538a5e31463668646989f0f2c1d74c4d881e2292625c07311fe289c4934c49924e01ca623ca33142d3116243879a988703142dc4c41894630fe0fa8726987b0d4c5bc4c3b96f230e61ad8b3e986f30dc5f385f7178130de2f185e7178930d66198b7906a62d6a619c341068e2d7a618cbe90bc6300a617cc2f18622f4c2f18bd6986317bc2ee8be6985f2f7c5f785d9181130b6417883117b1) (q (ReplayFast.packedGroup 6 0x3fc6538a61105e20c44168a7914d22a241f08cfa99970dd46764ca794da212c546882f106220b453c8a691512333c463834d003e00740858ca7129621944898a2281ff03fc5308ccb19d533461e5831099970c746994cb186ea33ca07fc31d14da34cc54480ff117a0c74542834d1202007c00e810b1292244451088651a0a329e00e801f0216250448a8a31080a33444528731194d03fe0d680fe93d327a4484c073121224ba18eccfd063931061e0839c93f327e451989b692e71f844514901999624024b7c7c700d5255e511824511bb244c4b9431d908a29b202aca1d12dd000602a8185019e0c7406c8a5919963434542800111ba0d5e1af835706ba294452a8a610672310246ec3f7003e00740858947121e25c446e8a611a26294444b8021003a0d8c19b8851040629f43ab824491bb007400f810b1292244451088dd14aa255c5288851109a29f45468757118e2192532c021003a09143a687610eba299453c882d10622a2453487c512cf128c391495786ca213454683ff12ce29744168ce8800300045308cb112ad34563e3882a92af00045308957003e00740858949122228846898a51112e21444268a7d151a1d5c432882f117e29e42258a889a27225c1b58c4099b71f2c62c495792ae32c619c835f06ae294452a8c4192ce0f846894a458eaa31045324967862207d44b34957917a007c00e810b128224545188957105a2a3454488a711de2912000c01f003a0d740858941128a252448a890d122228c44d38a210002336c6584cff99fe2192000c8bd105a00046828a889a1b0c7467ec0d9108e296246ec3f702560d4446e83b7072a3472651cca3140133de25e8738948b1a7c53a4a3f897a1702000c00108a5014e34f88a68003014c5228001147e229c45286af0d520b1c68d4ccb81b229642f58cca863b29b4429831c99b734346894cc99146322e66b89ea91bb008400f801d02160c1c46e894294830b840434985921a27ba211c8dd13490c76536812b14b2108c530831d108a2a144c28957151926161fb840f14ba20cc6278a5492af20b45204905918a1a8c37585698ad2228a46eca2d13090c7602a818501f6007c00e88dd12ae0c74645810b1282252448a8911146228844828cf694832a244178831106629e45348a5507c233f2482c845150a34ac53a8203148e290400d8cdb0092241445f8d1515112416432874d120a33245284d2b918a34da66dcd2b118a336a695cd3719b729d44178cdb14f1255e02a8d2b19a20d344ab4d2b91ba033c0808845150a17d42fd85fd14d229d45328cf70bae2114542885b148e290400d884f14fa349c45388a50d2a1f543eb85d51502133c26585a50e0e1c3c33d867f0cd206ec299806b010e09ec3d14d2998b625aa46ec055030a007c00e88bd1a560c74694810b128224545188d3514ea237469bc053148a000451f88a7114a1a8c34c82cd1a3534d647788f51a6934ae02a8d291a55237654688d911ba34d65448d33905a2a12698c10b1a5f2884696c9f3129134ae668834d11e62a12668c01f003a042c66889409a53211454285fb11ee29d2480c90114d931063a6874f0eae29e46208a509a4f28dc486898d06411cf63eb873c9a43127c2d94927931228cc4d1442394da322c21149019202249a68fc90d143524064808a6c929b28944a64c8b9202249e4938a89105a255a4a7ca1b143a269a493c9570bae291c00d85f50bf617f45348a7514ca19f42d985b7093e22544488175057601aa480c90112ad242e51a890b140a1e52480c5fb14ea23ac689442394b20d1402a801f003a042c4a089151312347c1fb832107ee251448689a712822454518818508462a2469083f7148e29040298a45000228fc2278453077e0b0c52e8135129e240449380730ac2322c5468d25914e15c44524cff91a233fc53a4d1f928224544c48d1f10962a34691c4050641347e0c2831f08462a2468f8d21919a255a68fc945121a269c095844f076e0efc68ec3af14b9108e4a489111442251448689a712822454518842310962a3468689569a3701cc09b89271a2f289c4a74d0d918e114c452886505d21f543a6882f14f21f144114423917a114c16184231a0b23545464423917a014c5228001147e229c452857100e6249c480894f026e1a6407fc8eb14e9015607f805501b234145308a590346291c5208d1714ea34341fb8423083e1084546808719961a7c5238a41003623144538a37121a274c4178831106620b42e08a7914d2295454484b107c20d8c1898311017e031c0fb81ef003201ac24e851f0915343652c8ccb14c22964689883314aa23b46864d1794c229646658d171a25346666c88a69a2f23bc68ac831106629a452a867d07c22252689c82d151134462e0856f1145343e48a8a31114d34361f0836308e9342e1eb83ae9a130c3c3944d078b3a209a682c05501b2296466581ad14ea20bc418882d14f229a46628a889a0712940354d01921e25c267fca47003620bc4188833105a29e45348a55151219f446b8cc1912a22441f383e919810156536805512ad24ee24c85b280ab01541fb8a6d025620bc4188833105a29e45348a55151224ec53083e119fa2a346278a5d081e32e267eca470036236467dc89511261a143438cf98fa201aa49dca6d127633de4258a8c927706140298001147e) (ReplayFast.packedGroup 6 0x24c4e98a1b0b8212c4284874d10ca20bc1af8b070ef62b7a47ec699118a1b9c0d68aef00a60fdc04b809510662b8c1f088fc948f175c03a8a950ca6033c5238b1b0d32111456d85d115f603dc42385c31626273c4eb8a3313e627ac51d8d82888b1a642eb8a910112194c07d86050c362bec58988c50b8627444e789d7145a28cc4f989dd13d6285c51d86370dce1b8c02988a302ae05fc2b387d5059e3684039874d12562194507844512b606ba6c1c097012a231402986e710660fdc0d68ae315de0f841b184709adf360c4134d3b99161b9a523c6531b862bac2e88a46930b06b446886e7130a2192659c74d0eaa32cc5854a47909a2bec34b80cf0bae2a4404b8095011201d454a8a4715ce03dc30d81130b862c4c4e889d7145a27cc4cc89dd132223546b78b0f1a7237141cd8323076e0d1c69d4dc5812e02541fb83f908f22bba6e1c075152a370c420884d10962c4c07c80a91a1637026e1c0cf0bae01d454a83f7083a10b45778ae70ba22bec07b86970c36170c58989d7068e27cc4c883229b8320cc5714dbf93e627c26b0c015029635826dec09501260dfc30d8db49b7706b46ba8d859b5a1b9a6bcc34706ba36145738adb01ce03146bc4dad803627aa6b8cd71162e36cc4208dba9ae336b46b8807900ea19cc33e86d29b7736b46b8807900ea1b6433486da9b5b36b46dcc845162536b64258dad1b6f20b458b4db5818a04a26d9c82d162536c63b88daf906a2c1a6d6cd7100f201d4339867d0dad36ae05f831681df02540498339068e0d745738adb01de18140934da9871603141c7490f93fe243c4c783209b4f367c6a84da5905e2c1a6d1cd731b3b1dc441e8b069ae335c46ce8af69b43026404b8829111220926cfc099012e23943b488289b3b026404b88311626239441d8b070ee2338a6cdc1ad0dcd366610687369b2f28dc4c6ca1d1319365651b8d93943a27f26c8c83115ed363e20788aa9b031ed43fe4d719ae2018402e86930d6a1a426b8caf700f201d46c08af7108235c26c6c7c50e49362e4eb8d8993e626426c3c20d15bd361604a809306720d740938ada9b07223c23b4985930a286a6c0c6d90db619b46bfc837162d35f60f083069af720ec5834d79812a024c03a8a9501e603e41b381289aef006c50b4d7581b2170a6b9c833162535c64188b129adf026404b87eb0f6a209a44bc8c9112d35b633986469ad70edc44c4d6994da2c2a6b3c74d0ed235745854d6580c201742d6868a9ac723946a84d618a6a194266ec3ff19b926ae51e844f1227244c4d54d5f908e2b9a6aec4bd1ab71f5c39a4d598d3e228a6abc835162d35563eb87369aa71f5439b47178e2e35464178b129a8703644a3c3f90645245610687388e2f350c56f81e115c6077438b8915128e2bec30189bb90762bda4a3c5d710762bdc30b86130c362bcc5818adb0ebe010441a8b17062a02b418883e115de0d640d6810b128e243c4dd84ed097a353e4218b0a9a9304244c4c9891466250248ac83b122a2bdc3018afa922b0dfc56d837915de0da4573887706721c4c2eb80d910762bdc30b861315e62c0c02081ad0212250448a89cf0b86171434f84bd163635245854d4d834e02c408248ff944e23fa6a5c1ab18c7318c0394d498132025c030805f0fe232cc3e988249a8f03641924d4383ba350a6a2c7d7080a22926a1c097012620bc41e8b1315c61dfc6a0c37d04cd34fe1dc844e9967026404b88d51965246648c805a9a7b1a5445548fd91da11da47dc8fd11f534ee23d8aee8fcb01cc3f2892d13ce284269cc26d04e218dc319812f026614642898c5e938328944e043ef890e153425643ed87de01941f64cf591da34dc67087cb19e934de44a88930d0e336a68ac5a31a2933861f28ce09a6b155c2a987229a5734ac699c6810f9e2242695ccf91122224c3418ce09a3b323c2994d1b8ab2129a682c5590959182604a809915f62c0c304870e87c70f8c3e787d11a09344e3e28b069a1b0f8c3e687cb1a0b31bc0358cff87ca22521f1c89111260f8c6374cfd97e6180c5f14cf399e62f243af8b5099e71d443a98b4498df19e46374cef8b0215d44144ceb8702070c0934ce98c3e1c3a667c3e1062533062d2871099471af43834123818a18540914c5982e6157462c4a758b4a1432532c2e304c929764158a5985b22082528c2b900d5291610e8262932f284c4dd4971881e014a4a4c2b700d524466518734921b24544e785c09203335c51448978d3e15a620288a686af1a7c029831d9956170207fca1d13a5006e51989ce80070adc18a4001863a2a141ab831d150a225c0008901063a03fc06c80d70006298452c8a85148e006c1b1882f106220b453c8a6915120f841898311018e07dc03587cf0d0a2262001ca85112e29644288a7d109a2a34542882f106220b453c8a6915122914001856914a2285c1b281f5122a0c444cb83b707ae29741ff839c920b162c386472f83ea1dd43924003948e006c0018a750cfa23ac6604003918e007c00e81ad0d3e042c4a08945128e252448a890d121e24444e78a3113de25c451085c100a6228c4828865080e2994397800299731f341f3889298af0fa41f38c5694db12f439a40ff863a2a144198a6d01fe32e2653c1f50eea1ecc392456990ca33fc67745678ace15a207fca55063a2a144808a470036))) (q (ReplayFast.packedGroup 6 0x379e340868300d5379634e86eb0aca17026f1c06700d20faa6f0c19f0879377e01587269bbb155c2d34ddb868637661fc83209baf07a43924dd5841a321a6e9c7591ba308344878734948300ec5204dcf804e00ac2dc4dcd8ee21caa6e4c2b307d5371e41f8db1907a2f626d7c6030b6d368656780869ad321044258bee9abf05ac3274925944a2492644c4870a69315e013817519b5311e53d8c5716d52c3e013802b0b7528c65b5883f17b127c64748c8915c5274e0308da100c22c5c6e486691606274c4608d6893a701846e4866916062c5c4fa88431616194c4e985d70c36185c56d8af31b6212f458b884116361a7c51888f315de06b437389f113e628ec2b48d5e9463026404b882b161e36ba4e9cd690ca601844fa88431b9219a45818dc70ee22c2c2df8d8715e612f42f08099012e0254049869f161e20ac41288f30faa2bbc6ac8a3714621c8c50e8a330b62274c4f585c70dce033c0d68c46961f1a7c3d98b0f0fae0c746ac4d878efa361a6e5c2030e7137266dc8b169437185c50d4dc79aae2c1a4fbca1d13ed36e641b8af69b4319cc6bdcaf7125e35ea4a2ca1d128936266d08a38937b36244de49f595f627d46dc4445888a01824bbc8ed12ed264e4d689929b43320c39a49f580c236dc222c6731b2102260fa872880c335c404c809500ba018422280890d1627d434846098b620482044c089160e18246a84d9f8b821cd46cecc8313a9361e04c8093152a01e4286850f092a137a6c0ccd911452a4604c80970faa1f5c41387b5161d18266b48a910cfa2c0c57f8699113a361c6cf88431616367457788c9114628dc50e89fd1b0218246af4d818132025c03b80791b42360441546098e9a1dfc3044d9d908622746c38a9119122b8c04c80971b8e36744154dc7812e025403b8079111e1ed423d87fd10de36826cfc099012e1f544138d9f0f6a2c2c3eb8b0e9b0f23945484d679b2a228a623c12115b52a4658b80891b5d273e2fe88648113017403080890d1e35c404c8445012a1c3c4e78b1694371ddc54849cf905a23c45894089888a2bfc6b88099012a02244978b13188e22f46d089f50ec61dcc3ba88d511da1d345818b0b15e62b7c58d8aef0bee1a641ad88651436285c50e8a33146e273c4538d67147e2bea6b7cd7710c9359e2028cbf90a62b9a623c0891acd2a4604c8093197d18266c3873681131f542228aff1ae2026404a805d00c2194c3e286090f0e1fac3f48b1b161624bc58989f516061a2c04485f715e627fe3b9896693eb23ac387492f8f8a026404b88e50e031dc441540898d322a4404b8093011223144518a37146a28c450e8a2d146627f450d89dd13d61b8c373870110ca0ce439b87350c6618dc1018565090214fc0bf851d138a2684497807304162b7c3ba82648e031d343aa872309462bca304c7c50faa111457f8099012e0254049805d00c2194c30487630fe21c8c4158b1b117a239447688eb16262bbc581868b0d32128c2d888a315e628dc51885f7143a28cc50d89eb0dce06b456d8129067221943b0883315be0dec57146098f8a11146b88099012e025403b80790ffa2354387882b16061dc45898dc10f8a026404b88d510561dc4589877315e617dc3ba8adf0e9a31a41f08aef11a20d6c4328a1f142627fc4fa8d6e888b35c422286dd0e02311c30484e3162537160fa87670e4d360e1ff88a49acf1f1404c8097104d311e6238b1300c2017422286130d22188456d8af70e02175c57f883f15c632245778d671ad3210458d4d678d52357c6b2c0d9068a35d42028cb39b160c8a644c097012a0de44bb4c4789c61112523c32319120c82494c92900e527d63ea87f11ad124fe25e85c490ef1d8c3914717819e047a271c82d10622c5c33e8af6888b175c57f8095012601740308b030d161a3c6b28a4710ee047c30286190c360ce457d8af316261a5c2228b1b1966138c432883311a22b8c1bb8aee89c7285c51989cf0b8212f44248b0a888b186c589860515f6186457980fb088a231432985d70d2e1c5c029818911460b3c3ea8a91011236843a688651432285c5168a3313ba273c31986370b8215ac05084bd00e62c2c49584e3141e23b449f8aef0ad2038238bca371462287451989d3143627ac2e0886509cf139c37144e3918a175c04c8097188e1d343b18865160e286450d8a17145a287451989f513de28dc4e786e31146170427187d5104e1e943da87170e31311e04c8097105620a43e287d5160e228c3ad88fd9462311c4324877960623f458986170c062bcc57d86971082210c4728b1b0bae026404b8b0b097a17044ea89d7142627cc4ff8a3b10ee368441387b51ace2c3a43bc8e51636026404b809500ee01e43ea87fd114622ac3da88c907ee20ac577887708f1338e3e28c6891fb23f46718b1a9adf212c57d4ce391aa026404b8d6f105e2c1c3b98ce29adf215c425862891fb2b6c2d58b030bae194c34c88c511fa18045798d6f143a286c4198ae31b8a27c44f98a3b1b05371604b80950dce06b457788ed07c211ec665833915be370e3b088649b07231434c8d6f143a286c45187d51b421d34432882f06be2c1c3ba8ade9adf231404c8097012a194c4f78a370dce228c45381ad0faa0fdc57788ed1add23f658188c50d32215c56d85d715f618a46c18a1d13de28dc47e4d838132) (q (ReplayFast.packedGroup 6 0xd341a58b1c9cfb16c4243864e9cf72e243d38b849cf30d7c02082489cef305c3ae8b589ceb064c0e34e7392de01ac738c4a50e5139be16f82e303b539b61448e3b0f3939ae71d879a9cd31dcc3914e67810a15fc3d18a43051539963ae89849cc7160c2bf848a9c37067407b4df5835a1ba256bcddf15ad37b61ff840f16f1377e4538acf1be9309661287a7182d34ae0cc814c95af2e442b48b7695a700a46ef4acf881e229a565c0810db11b56014802706291b4636a80830da12b1e03f807b0db12b0e403880f0f352afe6c58324954b2a9455dcabb0bee17f45974abb978a17ec5934aa598122cdc2fc8bcc953b2a9454e404b8126012a55bcab7167e0d1458e4ab786b20d0c5904ab3980617ec5984aa5954a2f9c2f58b2e955f2aac34785b2955716e40bb85b2951735c43388a8a954f0aa43ce4aa58bc617ec5954aa193ce178c00c4a8380262a0a54ecc0917de179459b4a9996d22d942f18b70952b019c0a64a938e5228ce0eb8a3286e72c7c1b98b5a951718fc33a8a4300d52a0e05f8a7f862a0c4c15b81fa94e714c4294863f095216ca533c3f906861132524c5310915290e3cd82af0f4528ce15581f8945b0fe41a1820d0642249c2264a27988a1294299879a944b23bc6954a1d9182356200cca6f003128565358a1c9427298c50a4a0f94b6284a4f9ca8b141d279e53b89f293c32a1c4f349dd951e27824edca8313b9275e53389da938f295c4eb49c3949e271a4d7ca7f138526b653d89ae9343294c4d6499d94be26824ccca73133925ee5258998810f29244bd4037804a00da016ca430059012e012804a808f00940234049804a0122021c08b005e010a008c011010d003e0078086801b00340434019956e006250ecab300312856555801894272a9400c4a0f95a600624f9cabf0031279e567801893c32b5c00c49dd959600624edcaaf0031275e5508018938f2a6400c49c3958e00624d7cac3003126b654e801893432a9c00c499d957600624ccca95003125ee549801880fb01f400c407b80f6006201ec03d003100ee01d8018806f00dc00c402d805a006203fc07f003100e601c801880b7268402d407393ce01ca48fca0f123d240e5078902800b2854002493d942a24f249bca15126d25e651389c292eb289c4ba4961944e258249aca271269258e51289629273289449c4483943a120a0e9ca2d03a5028e51680a292bf28b44ee495d945a2662491ca331245255651989da85a326b41684165935a05924a5c9ad133924c64d6894a8ae727cc2b9492d93e62782495c9f313ad0a9e50982a68ae7271c2b94483935e120a168c97b05a10a9e4bc82a683a7257c0e9492392ba074a0b2c95502c9028e49880a280e724b4039491f925601ca02dc92300b5247648e805a9207247c02d40059206001264dc02b193532060198c8098b3025462c4d79807a37b2686c8ed1a1903be0778d78988f1f146234d878c2e361a6a6c3511a9938464638d44898f0e1c70d42f1870e3842177c08f05e1078e04782ee835f02340d741b3811a06ca0d8c08d036102ce00f80b2804300840f140e38062038a070c03101c108660198218842f00cc10b421b8066086a262c035098d124601a84c48047008c24845938122164a2c8c0910b21010e00e80429c3b23a470e4e6186f23342700c3751c01377604c8ddc9a3700ac68d4d058056341226fc03d09bd135e01e84d689b700f426d44dd807a137226cc03d09b112ae01584aa809700dc02545a78132169a064c0270191032e01380ca819b009c0664303812e0c0a0e2c0950389011e01b8046839702540e54049806e01220e3c095038d03c601c80f081e700e407940f7807203da07ac03901e908ce01d8232845b00ec11640f9807203e2253c02b094d08060148200839302540e44231807608c211ac03b046908be01d822e895b00ac25644a9805612a2257c02b095d07fe01481fe83f700a40fd41fd805207f20fcc02903f1381604a8e049c2f009c70b4c898a9a32221f7c02b07dd397e2f58d749cbb188c5944e5b835a0d442274e59808a049a72bc52f0c8d39565ec882f17bd394e0e187109ca31ed44494e4f8b0e15e44144e4d904615ec4154a0994262822725ccd7114539260228128930f28744c34a05945a2812723c16708e9391634f8e249c8709e41734e418f7a1e6c2a687229c7f06641d74e3d8b461c3262cc89318b2225271dc7b70f7201aa71cc2810759249649280729c6f148c3cd4e35855e0a32719c82d17c138c616782cd064138be35288a69c5b075c1d6492180b6279c4904e2b8d521702714c65917a9389e41185571051389606c833f064a362c2e34e23838211da47fc8ff0009388616282c30641387e14383ac9363289c4d84e1d87a2224a70dc7831c33188c43c4e17814e05a40664e15808a047a709c1d9075938460228623024d383e06c8b289c1b32ac6ba4e0b85560eb2704c7d71145381e1e584749c0b06340b381c69c0723dc2d288289c0307d46684dff89421c8a6fec3b5075a05ac635496f8f9225ba6fdc899101e22526fcc40f073937de62688a51beb0ffc5bc4df38ce62254659c64b0c8e0aec0b58c8f00d510ee06c8cb31bdd10e621d8081087137c635888a69bdf03642f485c493fb27f450e8a37114937b626b85770b0a20926f5c2df051937a6343868500d5) (ReplayFast.packedGroup 6 0x3f561e583ac9dbf0ff476f4fd3882638ba7e8c223083e0cda7e7c2870f393f360cf819907613f2e18082669ee73dcc0834fc98bbe35927e3c129024a063c0e44fc5907a271a7e1c83f14d53f0641c89c69f7f20dc4f94fbd83461b9a7ddc57f0c9d3ee606c8323132224ac6ba4fb7832607227dac8c90d3e2b5a7d9c5ff0b6d3ec63df87bd00d53ebe1bf8fad818a0c4a7d5c06700ca1f4a2e2c5c51f53367439c4fa7897a1d6402087391f4b27e42774447841a036425e8759008237bc4ea89d91a0224c44c982470212111c1934f9f8efa143a67dc4c10986312a64ec3e707d201aa528c89311220f9c1f48c9c937b210c423884517e621ac19c8a511f3226f459d8387070a2ef467d883f17c5252644988910e4a05e44a44cfb983e2e3c5ac820d16362a3c41e8f9f182e2f4425e87590e72280c4c98cfb064126f67cc8a511086307c4238b8f108a2fcc435833916362a3c4de8bbd107a20fc7cf8c1717c62f4425e843b19f70fe45d38cfb1f470f641ed8de900d6156c4484fa1961e19cc44a889107b20f6c2ad806a937b29444de8bd11f3f20f441f8c1709462f8a7cec1430c9d26f64228bf31086307c25e8a51091a211c5c78339070a0e0c59d8b5901b217a4106875900820c944de84ec9f37121426f4a519f3221bc4388b1b151e20f441f8c1714a22f8a7ccc83918553e5e1d783b5055a0fd27cac3af055a0ed271ac3af07660b7471a4f9383ea1c92539c9e90cd23c9c3258a730c9d3e460c981c49f1f2c0c007800d13cd3e361bb8cd081e306540784f8b86460b2c19244b5896a1712681c5b70b7205e46814c999d0632627c4c71d0e3e157a7c3c49f1e953e1600780110071328e2ce8ca29f0717f42f48bee9f031dc43914f7f894a21da7bec5a30e213dee17f88269ef31f145fb4f7791d622527bac1091ee724c44ec4f6d83861c2a4f4c6690b6d1ace4f486b295a7364c5364a2591ea18746b8877715a628943418cfe99f31f3c67c4d719ae23db27b8c027005629ac33e85bc9ae3025404c8d710e213dbe33e85b69edb025404c870e9ed7162c3884f69876e11d27b3c355069e2ee27b2c6111ec719a477c4f1d86b23c727b0c2c7059a091a7afc247048a0a6c1774d6b8ca635aa7aec359035a114a7adc2070e6d3d662438f578a9a12a27aac93501653d4e79385ba9e2b0ffc78a4f518eca259a7a7c4b50b813d362518f4b8c0216ca7a4c6050b6d3d1e1628246923f19cc2db41b1923e06c27a2c54d0c9d3d0e39287290eee129a6c4c7e1097636244b94f41894616e279fc01b136d3cf64218847170d3cee4aa89ea9e730ffc453495b92b6191a79bc7b30e453cd63948f3394661e826c6c7631b193cb632d8f2c9e630ffc797c3b91cb53cb609786369e570104276495b8332193a0d7c1af123f247c4ad45458dd615143734f298f6a2262793c169014e0322792c95d13493c8e3dd88989e43104c2088c489e3f064c36c4f1d87fe3c5a78dc74d0eba1d845b5896716c13c662a585a69e2f0efc78ac1ad089d38a6571800d0022003c4e346618cc238a2789c17302513c460c4818102113c3e00789a09e1b003c4f04f039e062e2a760c95d073919963328ec09e170bfc23c4f0985fe20aa783c7d718353c162c686ea9e071a7c780c85317dd007e301861b1655007600f801d0002041a77fc5290b4d3bf6251872a9df72bc477cc4a30b653bde05085c29a231abc6884ef58d5e0c744b94ef38eb21cea778c89511261f446374eef980a3bb63eb8c069dd71dcc4114ee983b20a2a773cbbd07f22e3a650c08b011e092213ac137194209d2772c77117653b8e3e28a7a9dc309fc3ce4edf877206942274edd832611da76dc011001a00ea76cc7930a821e5276bc7b31be53b563d987289da71efc3944ed1808213c26f9c7630e4932ce44a8cb31121357e62a8892961f19cc44a889105762c3c6f98d5f0f761f3c035816b02ea193c2dd8ecf8afe3222766cecb0739357e339889511220aec5878df31abe05d40358c8f0c9e029c6954d5f857619cc58785b70b76185c2ad84a900d6121c6af4ecb929628f232fc65f1d812c265848ac518c53b263b08bc69d8f082c1038c4a9d8b18142d94ec38cae3b062c786e29d7f1c9c39182b903f13af669a85a68437092412381cf043534763dd8d1d1bd2224275dc20d1aa934763e88893056e0ab4394879d0f4212742c08d1c9d73243450b4eb79b7e1b8a4cdc99b13be3ad669c839a9d673acc5eb85db17893ace2ec85e1177d3ac665588a29d5f014c72d8ead922628f2755c4bd1b3d3aa63b8872494a31c9c3918aab0f9e2942753c38510f13a9620783229d4728d44514ea1893a122a153c4130822318a0efc1df07760bb413682a698bf04cc62f4e9f812202343754e9d8f6a224274cce990d0e1a1462a8ce111253a6e6018be90d2e2fda57fcaff0022003400789989a2f345c09a42a78f560a9a74cc891112a0f9462a4e9796ce1a5c5b24d179a2e312274ace9506b60d4c59e4e9596860d545af434186820d2c1aa8b5a86832cf41a08b3e9d273a4c74a8bf50d522f9a74ac6990d3e2f92749cc0d17e61a5c6004e91981219645fe4e8f8af2160c2864e8d87f20efc2264e8b851237f2744c3f907393a1e27d84ff10493a1641689e09d07031c1ef83129d0303642e34e7f9cfe2cfc1af8b209cff)))) (q (q (ReplayFast.packedGroup 6 0x2ef2806cbbb174a37645c6500b8b4a23dc3884fbb9f76192a4e1cadb001e004400689c2a0130cec19046638356198c3734ff993a637a2528cc7317d5001e0038a509f43001c7d04fa3800e3e8a64cc007193132760038c9c9f0b001c7c24cf9800e33e27d8c0071f61357e0038d5e9d33001c74c4949800e2522681c0071a0532ce0038cb29de3001c7784edb800e3b6a739c0071ce534760038d1c9cdb001c7364e8b800e3a2a03ec00700f92b1e0038ac69cd7001c7354a8b800e2a2a03dc00700f500e6003803880ff001c03f403b800e00ea01ec007007937a60038de892df001c4b74de7800e379a6fec0071bf938ee0038e3a9a6f001c69b4cdb800e336a67ac00719e90f8e00383e299c3001c6704d0d800e3432637c00718dd32460038c90992f001c64b406b800e01aa635c00718d531560038c5498db001c6364ff7905e26b27f9c55b09513fc635488a29fcf18640904fe18a9a14ca7eec2e904c13f6e0b5814c9d6b25744af8eb49f8b19f46614fc185560a2a62cc3e111da31643e688929f7320ec4d64c5991da0f8462c88949a7f05bc23b4c59800e31641bc89e112f634fa6e7c173038d37360b6814e9a7f37a45474c5991da0f8462c830105fe224c3e281fb0621316600388ed07c2316423d4a8f90622852543c313062e0df40fd4a7b86ca07ea537c69f0dc5298e46b889094b707143864a578fd21d2a36ac83113c1009e06c8104804b1dfc43c400b832a03ca004c6970b81001e003800b0012009c53d8fc5000e002c00486d5004e29ec012836914d525ce7f389e08d5f1abc4b94a5385161e72527c475103611c2525c6a90b85271e2ce88208acf159c2c94905834a318a36ac02714f60024003800b0daa3f12301c6a9114d146e34b85c28597191c2c3879a805706040c188a68053042c27781a31209009e015802905962a1c01387c51b99009e0038009001627cc1658a871f820094013802906d20c52165c00b0012001c01580290e521f147f0406385960b0c22640259496009c0058009000e00a40128a57149e27845378a7b062e018c5298ff1188e3f82031c00b000e002453189af14de29ec4e38a5b149e278403185d70c063fdc28d8865142e316c6394a6394de29ec01580291ff1146e0058009000e293c4f08a6f14f6146c531802b005223344f98a778f8a1ca2537c00b0012001c5278a6b905e27822b2c5650b25271e0058009000e293c4f0851b14c6296c0128a5707f226744e38fe0949f018c0138029004a295c4388314938f009c01483d7062d180e0128a5706721b52031c02500c62a1c00580070012295c0138029062e292c0158dcf14d620dc41d89f314f6311c6e640638016002400388311b9e2852012c51b14c6296c3018a771fba2a3c4648405138e018c5278a3d12260092527ca5b1fe629bc28d8a631fba2a3c301889714ed018e7f98a6f0c0629dc7ee8a8f0a36298c0318a5a938f002c00480071fb6271c7dc8a4e80c7263451b8896804b296c30189c7149e146c531833b00c6009c0128323019e34fc0904f71819e3dc27f7c29b089934fe0d181c90322063428d8a6314b60cec0058009000e113c69f83b71fdd401e30285b89fe7271c527800b0012001c41f8ff314293ff614383b49fe718146e74fef875e26727f1c2e5087d3f5e143842f0769100e19d840301be0c8a4a7c94f089d3f0e35784b90b81180e3018fc29ee3068c0904d3f86760fe469f4603938e293c0058009000e16a47b886029dc7063c07c49c7801600240038fdb000e00240058603000e002c0048ff30a36298c4e38a7714b6002c00480070bca20fc50a8fef13321a5c6b28841151d271e003800900163f5c301c83913e5146e0058009000e00a428d8ffd150e39844e3900713e63f5c28d80070012002c80389f31ffa2a1c0148e61138e3f8c5478a5b0056009c30185b91f85180e53b8009000e002c0148e61138e3b8c00c86031f853b8e2eb83d111d222543298009000e002c0148e61138e4024527861b1dc629aa804c69f00160024003833f01b220fc50a8fef1332170c4e889d913260c8c4af8a5ea00f0024003800b0052146c7fe8a871cc23f02802c10713120c92801c4bd1c4940061c286231fff23cc3be88789ffb146c01380291066295c1e583169ff71f744924ff98ec61c9a7fbc02b00521d3439342c991de0b227fac41501aa0c8a7f8c02b00521dd43954fef8056009c7f4c6730b753f6634c88a714bf18dc1fb812b075d267e481899e8a37002c00480070a3627cc52f8fe89ee3001c0058009142a18547b84a5f800e0024005851b13e63f8c5478a5b1fb2271c7f78a771fe20cfc52f8ff3803220fc50a86031b9d3fc600380090016146c4f98fd9138e293c7f88fb98c363f0a771c89310763b8a52fca5f081e1a7c7dc4ff1804e00940038385108a04a409281b701f13fbe004800700163f644e38fd7907e002c0048007142a184c7b8451b801600240038fc1001600240038fd71d09115e18a8457062d11fe23f851a9fdb264c1924feb85f211da7f4cfe913c13ee62f28fb89fd30024003800b1fb23f9e41989c69fcb037c2e14fe39fba295c0058009000e21044f0800b0012001c7ec8fe1905a27ca7efc6cf0c8d3f760058009000e21047edc83313c13f5e01380291fad3f66013802907c20c5a7ebc3790629) (q (ReplayFast.packedGroup 6 0x350402f8b07125e2c4c02e8b1b088a319202ec0611606025c577805f160e24bc58988d11a820d54270807700ea01e456f8ae3142e335c57b809511320f5c5758f391b061a5434c87d515fe191c3258c89090e01743ce4095962601844fa90630b7e025257bc05f160e24bc6e08b1295bf017c583892f1626350403b807500f21d343b08adf1f26419a571c0611606025c57788d10bee350402f8b0710ca20cc1ad8ae30e5e2b7a04ac625012927c60d28d4a8e031dc4479882a8133322c53740979a8227c447989f100be2c1c04c80970e0127c66a08b131ae62b8c4168831162e2bdc1f0906313e12b9e34c86590dc525de51983ac86ab0d5402f8b071a821c8a1aac05f160e0d543b88b1286ab017c5838763197e2bec58584bd00c22c0c2f0874d00be2c1c3ba8d4115be0d54573834b12ee2c6c6e08d5310ca232c4688b17195e2bba6a9c20d143e320c39c43558e9a32fc57d8b0b09c2017c583877506aa25dc4268b1a95b7178451f497780c22c0c2f088c50d3e21944bb8a1686ab2b7c42b8afb00c20ce41aa835b06be2b8c5778adb109a2c6c04a86251f5a20b48384cbf80be2c1c3b8877516262b7c6a9834b197d354e02f8b070ee22c4c3b18b0b0eea2b7c3a68da315c6354c2df89f5210616ec6c85083818a36426a9c05f160e350439481dd00c22c0c58985f715b601046a9820d197d354e6a08099012e09144b58d01193e287c43288bd1aa6209a6dcc0130191350602f8b070f8a274e58b80939b7220b458989d300f201dc03a84e300be2c1c3bc8097012635026dec0c51b670dec18a4d4f83ea1dd43934d4183ea350250dc4052011274e6d989d31a9e1cb450d4daf9fda280a50dc05f160e1dc404c809700ee01e442088691b5d274e0308b0300be2c1c50d8af31b7a2b6c2fc89d310862c2c3b88841108a21e458d8afb117a23cc423869f097a2bbc573856919563a024e9c05f160e1dc46de805f160e026404b807700f221044e98aef11e6210c6d7c82b10521ecc3fe49d396360184581833915be017c5838a1b15e62b6c02081ad10722b8c1b48ae713a6250466b8897108a2bea4e9c0611606017c5838a1b15e617e44e9810b021202b406c8daf15f536f603b807500f236f4271508191e63a9a83fc5e30a3541f60eb81fa933f0f5c44c43c9933e0f2283dc0c50b7541e6144879ca0ef031418b507586f618640628e489aa30d6c43242c5889e115416281e280bf017c58d88411aa141ce4af8632a0e30f8458b405f80be354282bc3d113e323b444d405f80be2bbc41a883d13e22c5a694c3251a5209126e5cd931b953c167cf8f9b0a190a7e14f82a508a9369e2a485470dd9358e3518f0480bf017c4178847162526ee0ea81fa80bf2b9c02f8adf1376355c58588431aa1355e1a18753041a1cdc548ca031326348a4ddc9bb1616355c3ea8da69377355c6b18a9092f721b42d9405f8132025c4dd87d5105e2c4c3bf90571051017603a805d00be004c144814c80bf01dc02f897b02960a2a6c3c8c90d3215a226cc48909b126ee6a88ae7080a018458188c9114a28dc3bf884510862c2c838875115e6361c4dd507190862c2c4228afb1b26026404b809314da1cd439b8af30962080c286887104c936de4f586ea9ae31a7c2f28c751b163a02030cd71162601846db4d7191e235c26bfc6a9147d35c66bf8af700c22c5c6b886131b6541be1a38326a0db035c35885c29a23006c66b8d10a0d707bc18b4d7f80c235fa834c1dd0489018647580609af7101463a4d138a62191a030c0611a2635446b886131af5419e4198e2880c322443368060a0cb0a7c22650638ce60182830c14b0765417e4e58590a0bb179c755505b990628e450e5059876e0c1a82bc8e51aad41564978b16a0a7052c3275049907a38a26d2ce130459138e41c8e28812b025458584e3105a20c44178833162e2bdc5838ae31b4a1c8c392849d03de25ec05f85b7123e01826d2c82f1b4a2c1a7b1c129024e029407c4da58f8a36da271c7631b4903be1fb88a6812b026404984e301de285c00d80951b4a25dc57985c109621dcc2864977803628fa04ac89d0b7e026404a807500f225da077c89d0b7e026404a807500f203bc4bbc5dd0bc6179c57b8b0315e620bc5838f630db6018438440ef8b7e414c8248097012a2194418882d10660ce457b8b1715c603bc4bb8aeea0a71cb404c809300f21d343aa904d15e5138e34f8b03012a1a5404c84e30e1141462c886eaa09f03142db504d8a1a3e6c287504b80e625a410b5049917a23146b88b02a08f1ef424d879b0b0a122a822c417208605a4627504386c60c4a820c301104540fe1eb83ac9eaf31147ab503d96ee2e9c75d8ba0a07705dc68d80150195299e1fc8a6720733c941cd503785121e82817c315062205d48175035862240ce1e983d500d540c618a83110e4a1c9c0ba855b205f0aec035502d875e0ed40bc82ad00d540ae64f8734a0530df41bf8046925b24b451d50278aba05e40354683a0461a0c6f38cdb204b0f644494d178c7a18cc0c3815d1a2d408e44a889107b6336a810cc5507d2225280fc5bb0e420c5a80ec26f0f29406e2d286110e0d4066573800f001a00445074ff982f23fe41568c6aa02f23b4180882aa02b19a47d95013914a349401582c7189140468078bbb118e30aa807c8bf119a) (ReplayFast.packedGroup 6 0x225289ecfbb1912193a89dc6731de222443dd8cf902d605d489ccfbb0c9e32242dd5137904e208416982a90eea0c0a89ace6b1c763d5a807d00f1772230c6145133892614242a5848aa26301ac87690f29b83079c6e04ce98b4a33a2897c775213d44b634b85e30b8144ae308911ea253181482751278c0a448c06285b70ab237a464e912583e20c62891c0c5200d317e0978c5ea2432354871511f8eca418a88ec199076a38fc156828ca23722541f28cf8819316e455580c8a23316ec08785b2a22f1bdc37885b2a22b0bd412e51138a621e6a26ac4d5007944461e3844ea21f06b4606510b8542442a886c2d7104d3dde44890d91eed442e0cf858705ca0bb6006801113b90a862c3819f05ca003a124c2a105da092287cc82910420ad418147f18fe243e2884c1710389441e008800d001e0062882c8d10129440e5d688d117cd038e04e80e28acb13b42b284f0a20301ac25285b29a5f0d7c02088651a5e041a4abc35f0082255c43250ff9fe616ea2bbc57709ad43f630a908f0b6d43ee0f78314a1f3238445d50f783ee40bc39450478d76411a87ac7ef05ee2092664ccc90dd13fee3ef8ffaa1e31f5c57d488f911e43c2879c0c1062543c618980c119b543be40d880f057943b61ef83dd00d543ae2ad806aa1d3192c32381430a5201aa873c6990bca359271cc3d91c7143968728b25068e2c82872c35d069a2de27c8c7111f221c1a871cd3721b2438644988910d0a32726b3c7d71ace355286fc39b04d21e7286ec1e70621436e44a889121b31f2c64e50d7907a2fa2142c285001d298e33e8a62a1ab206438550d38766065c0a750d1879e0f3403550cf913243361ed90cb87b201aa864c89511220f6c67c50c78ef632ea862c51318c539c667c8e70a187235485f8d3721830f646f450bf91aa408a832c3111b520c5a341c8eb0d053fbe152906485430a847f750bd8686081469150bb829e01ac0cb83d9217309f41d650b7906a20e45b550b586720c541a050b38fda1fbc00650b1a1622d3c3ab8c0ea1631d3c3ae8b509ff3302432a8bfc80bb01747fc502780ba409a814c05d205140b602e902ca05f0174817503580ba40d2341c05d0d05408e02e9022a0630174818400780ba001a7d0c05d1f413e8e02e8fa29933017464c4c9d80ba327267cc05d19f13ec602e8fb09abf01746af4e9980ba3a624a4c05d1291340e02e8d02996701746594ef180ba3bc2587c05d161d39ce02e8e729a3b017468e4e6d80ba39b2745c05d1d1539ae02e8e6a801f0174007400d80ba0032008c05d002137a602e8de892df01744b74de780ba379a6fec05d1bf938ee02e8e3a988f01746234c5780ba315a69bc05d1a6d336e02e8cda99eb017467a43e380ba0f8a670c05d19c1343602e8d0c98df01746374c9b80ba326a648c05d1921325e02e8c96808f0174023404980ba0122035c05d00d531ae02e8c6a98ab017462a4c6d80ba31b26e6c3b3075a065c6e650af8f6a1e7a856c05d0cea19c403550ab8d2e28fa854c1711f59429e1ae85eb10c924fe2f3893ea14b017464e889321470ae418b4f0d80ba00447864da180ba1b343678da0a1431a5c6b4509f80ba07d47c987270ab640ba84ecb83041a301284dc405064540ce02e9032a13305e41f8509785760ae418c509580ba31543ce4f0f80ba0044787509380ba32743e28dfe9c7f067c71f509189761634277508f80ba19ec33f806aa11b19c4327508b880a22a2844c7a10f360b7c145508780ba003c00680111339421645a879aa1070b74145502180ba40844485011a022309a838c05d0f8a37fc4a4506380ba128c77c87230e4e2aac2ae82b900d5417610687590e7100961c188f3004936766ce85c6891315f42448532a0ab005c296828ca08f0174294806b0cde04f43254fd1802a03ca6b9c1951ae53f0638588130e113ed60a183b29f4f0a043ce4f858f023a3a7bfc7d716dd3cc63c08cae9e3b322c0294f198f0220aa78bc2f3104d3c560cd80aa9e0b3c14774c05d04b6011a76dc3871c913b1e2ba8f189cf3103c1944e6781ca01ea732c53f0b21370611082629aaf0adc1d649558fae355a3f2ccd712aa229c4518633059e15b43f24da380ba1df42d2861d1ffe1c1c1c28383008e3e7c28684851a0936462a785349ae702a40a64d53868a0fe4571466180ba00347c2465d8cc22f5c32e8bf49a9705d41fa4d4180ba003c008800d13e5137e26f8cfb8a1614342a984ac997f01141334caf808a099258dc2e300f3017403c44478bd2111a58bc4431f692c1e1ad8b0696270d146bd49858bf62612585c33f18e91a3602e816900d51a2634480670d19111e1a18446961300d467d4b078bf63992581c0331d8d2bee3aa905c95ef147c8234af38bd23e9a577c8c91e392bae4648f1495c7233c78b41af811a06ba53eca7d161126161ae898495bf1f1c7bf4a4191923cc232fc5ed0cbd27d62c38e6693a71d8473c436b86d63f424dec5ff1edd24be42089bc89b30b6c77444458afa13621aac1d71f8103c605480f0812f0174007800d002226ba04ac05d001e00340088a12801702a4005409380ba290203cc00f1db501de00b81f880eb0f4444a4061894616ea02fc40f06410176030805f160e017457984a31a82017c583805d1cd22bca030c0611b222c4a030c05f160e024c82a405d93a6))) (q (q (ReplayFast.packedGroup 6 0x2edc3eb8bb4a3e31bd437b8826a3df20d45ce8bb3182e2d3c6018b3115df2bbc79c51ed810a322432351eb890a135a8f4cc230fae30728ebc331227a065c8eb86cd117222c435c91df221a479e008800d23cb35048f1c835135947861bd8312a3bf13f42a985a6a3af116489e8197236a191c2a68487235e12a28e8c7d71d5530f62f68be688b311641f7864f074e22645ec4c3398662e2c19d8bb8986730cc61e445987de46b48ce91d717b2474421e91df152a191c2c388ed23ba116444d51d187de46b46288a9523a219228efc3ef0c9d2a56008800d152a12b28ebd19d05ca0b5c5ec91d723bb23b441351db9fb622628ebc08107de2f6432391d108720b5c1728085233a475a8ecc83b1062304a8ebc82711d6475642986d8a3a322c444851b5814e46d28cec4fd0aa612ba26dc82f23850cc619891c9001e136c8e891c52339474638f91c6a33b0cc48e4800f05ae0b948e8919ca3a7305c41e8b74a3a3005c43391cca39f07ac15e51cd8efa209c2a984a8a33b136c8ce913c89b70cc48e4800f09b61c7c049800f05ba076a8e5c83916e1172e2e584d6a393067c0cb864a89b7471426d4aef9d5a2bba8ddc83518551d16417883316d5136e04087450026136c27f85b7236a44f226dc3311912005c26d84a88e8b0cc400b91bb0e8a1c7c8e3800f0292067c3248c890a523bba8e3c2e1237f0a0c0ed4745a3760cc400b84ad07de12ac0348745033e003c141809317b2267c8df81da8e8b1d145ec51c3969e303c6088b85198e365475d51bba3761dcc8e151c585ca0b743ce51c3802e12b41f784dba35a019c26d51c191ee209a8dfc78104012f665ec8c1510762f828ddc017094e019c2a684db235b067c0cb864889b7004c0a6864e86630cc426d91ad09fe020c0098fbb0b6e46d60b4814ca35b020c1988085235a110421e84db236a1c7c2529171233e46ea8decc37179a2fbc2f08c08a3771dc48c2d185237320e44168b70a30345dc6149181185546de66b8cc6a36b020c1988017002612a4033814d1f7546ce5b488c116e946c66158c231ace30728d6c4db0662021404180130d9a314c3238fbb0a4205340328169051e46b48d7c4ff0b6d46b600b84a90e3e1dd43b1864d83b6213411944db802e136c32685211ddd427684e8b4c8c9b136c3b8864ca33f338444c5171a1da35761b183108c9b020c19880851aba10f426d871f002e004c1fb874d0ee61d8c68684a700ce01a40a6864d0d2a1b1c35b8587185e45347c6828f22ee229c0ed8a37040603fc8b88d67179628fc5f65181919630326aec4db0662020c00b80131aba05340338eef8ee6129a26dc01709561df419884da9abb1b3432644db87de02140418c51087a34348c04331810a3eec1d584db0e3e1dd43b181db066208ca26dc4db1f760e9c44c801707ee1d348cf877d0efe1da425480690a9a154c81b8c510c8e1a5436386b71aba08047d78847234e3bbc5e78bf116ae2e3459c8c1d097a0d2421d4eef9dde46ae6c991a9906a468a8d3cc2b234b20d460b4d5d8c8e1b1c2c38695206e3eec1d388991aba4686730918e9ddf28dc45388ab11823bba6aec7690efe1df404283f70e9a0c0c41388bd10ea0c448d088a7146e364c85b8bcf17e2308c6ae8c1ca34730445f48c0f1aba2f1a8d0d0b71855467e7dd919d874e22648cdd19322ff20b48bf519988c6117c4135177a32e45dc6135197917e2314605519586ee3eb268ccd1910c940468079010a327304c41a8c26a31f42dc8b54f079e0e30828c4cc110fae303a8bcc8df0e0d136e00b84db0efa1dc425544db802e0fdc3a691790ee61c7c3ba8763094e153481b918909b61a5436386b7185e463c4cf8d0d113222441d288bd03b6080c7c68d1922e246446b38c20a3233a54432518f9f1a45c48678c2722c32f3c5f890f11845433e416883717bd3e36614873b90622f8a26dd1792312005c3b984a70a9a40dc03387630eea1c7c042801307ee1d3486791610c9a136c1d583a70faa076c7c68233082e1cea8c6cc27230720c45f0473b8406462c8c18c830e7645c28c5cc29105a30aa8c4c7730d9a1fdc8b084daa2f3005c25683ef095601a42a9876b0f0245e28c3cc211ace306a8c0cbd92301460e51c9183230b309c4198b72a307403c45251798c9e191c1d386c70d6e1b342c39178a303309c8bfc82f182945f6614917b905e305a8bcc085113245d420b8854a2ef23046045175860645ce47c8826a2e3306c4188bdaa2df20cc5ba4f8d810a020c188831701963e341b3843ea1bb0df486e516d86fa0c428b5cc1522d320f45b9516798562fc434f8c0aa2b345645f45165980a1a7c5f5473b9aaa1cec5e584bd17d9458e3eb8d9ea2c31c7c042801710a6191c325884f0a420eac25381db0ef608ca8afcbef0d3e30228aecc311825456e3a181daa2b31a7c6014bd9906a20dc5ec5157a2ae456459485e517ad45662ec85df165d455e5f38bd30be22caa867c7450a42433a3a2c64d074e226226dc71f002e129c2a685530c9a16241d584db0e8a076a8aac3db00d5454e0a18175076545464168d40a29f20fc50a514d80d614a4735514b8f3a1edc71d8fb5a0663ed28a4c2e1087d451e0ca80a901f14516033806907e5450e205840d189145060fa8375063144fe10587db0e6d0bb600782ec9efb23dc7be50d9a1b2) (ReplayFast.packedGroup 6 0x4272bc19b032e02ac03d43c187820efc5af44598032116433490ad1e8a395c0cf91dd24521b6404285790b0e420c21e522ba1da0c4a914c84523b9489e21e88f9221b0b9488651e7a3ce302c4648bbaa3cf230c4608bb0a3bb006422c91d78ce6466a8d7c0150661420e4798f7a9f1b02142204f578baa35cc3284f458032116433986690ab2395c0cf88b111721b348ef919b221a0044777c77d0951395e00c8e57002a121c1984e5788b20064339855909521df48cd4c999816178c5f84c4191c21fdc7bd4af388ba322400683318662194222ec083032e3224328445980320fbc8ce8d05002a0cc45ec865108b2067c637845d002210f42c382ff23b911760cf866d010a0b9416b86d923ba214c21c4459833e22c445c86cd221a0042198c16d032e053200cc3310032117422c871f238a3104579849d2392395c912807f1931395e874864b05020e9c3ce880b0579310679183d907b60e94035854d0f412bce22c877315e6067c00c8459238a0cc4908879b0b0e004464c4af39dde116254ad033062d116622e8af308b2472422e8a951e8a489400c8331188212544d6883513e531067ac864f07561e8254ad1c908ba00641988d1318f2192c03e89ad00fe0e9c44c88351a81117600c833108ba1c7c8e28a95093a47242528c411f1a117454a849d0662472400c91c50e3e129462089f519331dc4649c00d23f131068e283f70c96191c72b812b029a14bc4ce806502d6420c44c879d13e61f543f5843d0882277464c8e291882257451a8c930ee2278254ac01908ba47141988f57033e27d40088a949f1b22448cf91ae9eaf006422e83311a262a563b98a949caf395c0064a95a4223e34253445d80320cc454a91c91e8a3d5c44c8891241211748d7c8b108793d5e7a2833100322a548e4920923ae00347dd8587236a46bc7ab51d79e8a0cc400c8a952392479c2209227092a01fc42391d6a44f3d64327814d00ca42228f3cf45066200648e48c5323cd3d5e7ab879aa413191c3258f59236a46ba7a2d1c500312a561f791ad1e8a2a544fa8646952b0fbc54a864e9f1b01a48444f4585ca1e6a00ccf8d00322bce44c83a707b20f6c7a2806a80330cc45798f8d0032127489e814b0ee247e674289f280332bcc3b880188dab3654663401986622bcc38f8f8d244e47e400c921f244a475436a849b0c9e0eac1d3814300d60bfc15e4019a41247e400c843ea44f021416e82d71912414c327807d074e050c24d920c803300648c25225801a15fc82940198e3e482490f869524461dcc429921120a627843b18018a447126c19590348033277400c89db13ae43c44d7521f98f2482e8ea8646a41347e421792090d9a3684008800d151d482621791f918f2475462891fa9f1b3e34904889108ba2262904caf30ee22bcc90484a5093a482c7c691f90e3e0cc490f844100fa4614910d0ed1b55487e5799209094a3e3438f921da30a32661b18c99062124466108bcd18362d545f78b370fae12f40208910a4032f2c5a98c1917da480459a478b8f160e6a904caf30ee2482290dcc23171a307475d8b56a42f485c5f0883f16e5485e41c883716c5482690591f9241211040428c891f1a2bcc38f92170c9d486645f8c2317e230748788bcea42f46d490ac457230940f65cf903d168148268fc8af30e3e211c195877324224822909c5e70bba2efa901d20317c548462a68487094d482e7c68af30662482c252913d116a22dc4578647191215d48ea81411ef601aa905c8b71ddf191c2a684871ddd29465bf8a51169147b68768316a35720dc50a4f8da3f20fdc8d58439087a021464491ed0d2a482c44888990c9e22f41db812b236a214c43386d90dee247c7c688a7146a25749078831073a2e52907c39d1745483615e806aa41747e48d5843d010a322421c8af30e3e211c19592098c9e46d418a9184a4072f442ed8bf29c6720c47195183949a480c8c15207817602aa901c82d1499480625e8f2aa2e71ad48ef9172a3db47e48d591ed087929366148c21179a2fbc60d8cc7097a36546ad401d803a29328fecb91172e2ddc5c98b9f1682111c59151ab916e46aa36ac6d5142947e60418c89235947d61dc839ca3cb2edc6638bb4a35721343258647032e322404284369cfb04841c84af3866211648e48e7d227a052c1d38143113247543238af3083210748d5919b23f22b1e36c8ac70b0e15e424c806b10ce3dea8d5c6c723c92bce22c8e7d066244f40a591d50c8e1a541d3889902860eac8e483f723ee47f421f8fe3010a0b5c03e8495093201ac15e92012336210c433874d0efe209c0fe858b1f5e469c90191ab17e22e345e78c1d16ae2ce41068af2a35746ac4618a3723e948163eb88aaa407229c51b898d23562eec5f88b8d16262ce2900c6b523be21148b951fd885e31448f251f98d6e479600891e4a3af45fc78651d59912121c03f4e7d88b2472473e8899227a22448da845d123e13fc7ac864711621bdc21e8439010a4752792c39d1e4a2baa73ed1f923ae11648e491fd11ee47dc22082e505ae47b441391f109fa154c25485b7236a39f27bfcf7f16d947fe6118b8d16e62fc460e8b390fae2c2c6cb88aaa3fb47e48eb91c923ee110404282e505ae477c41388f323352b4e5698a36a3f735044168f0ca3f3475c21c91f7908e466a8fac8ab23e7)) (q (ReplayFast.packedGroup 6 0x94436688ba9a5734ac5be4b09842a037458440a5814a00e2695c3f9175529fe1c78a7e9a0b1e7c29492770f3a09ec939479f8f360b7c3d044578ff609ec3ce43ef828e01ea199c1f106210a4622b913d24d616da128c581191102a600c82912336341463283ef24961e04033854d0956495c327927112b6226467a8695025634ac0548e9d076e378c8598251117a1e7c134917d066637b46ef8ecb073d0fbe148925b09fe466c6828e9d1a1a226440383ef093e247c64e817525070fac1569094a503304c93fc83d16e149f65c8840516ed0fbe1f7879aa4f706ec80552799d960e6a93bc2850f3949d613f87a0a46b04f40a3923500d535665de8bad1ab22ec2939c06b051602f403e52718c8e49ac327525b9eb21e143f4879aa46b3b8403d4fb7a36a0c5a541cbf1183a28fc5e7450187f22e32256cbed180e49340294291a336341466182908757103c5be4291a336341492d8a8309fe49b4256806907de193c0338d2b00260a443b592350f02140400c8fb7046221540cc86c72446224440383aa9f6f341493683ef0c9e12b40338d2b014e004c0cc8d730d2a45f442986d9010a08bc19b83391122343444c88bd1f6e0edc6168121174630245dc8b371e7249be7568aeaa4db44f448f926b833246d2541d19b1a0a496c34a923500321d347ac84a90956193c033889919ea04ac6958d7311220edc6f180a7117a247c2eb825115061db42e6885495072a0c19c917d15ae28dc51a8d1f12ba21945d192699bf22e2a128c8510f0a0d945798251066d499e59585e7164d49966048b370be22f7a931c40f171549865d2840f17193b8e0948a831dc6049292fcba5179e30746138b8d17e22ce42078a6d069a321463a44fd89fe13f4383525d974a30746118b8d0fae313292dc64708ae0fba92ccb9d07fe2eca92bcf59095215643235255974a0ffc5dd52518fae360a926cba107fe2eda91ad19b18ca34163398d04a44f0be44135223801a0532777c6691a09115e3239209010632221d5c81b05cd0cce5d1882f173907f61fc8bb280330ccc3b8845706663bbc00c9223108e42b42d886691e8a117400b877f1082489c21f83cd075607f4563c37906250eae00c9223215a115c1998eef108e3d1422e8487090a21043349227087e211433a8017002a2b1c1d5522790ce489a911c333003215648ebc77d095d3bbe19980190ab21bc63b88eee866748d422b8f4508ba0ccc38f80190de231bc1ec91d700223bc445e849d092e121424383f70e9a1d8c6868c69075610fc3639223246229328ebc2dd05ae0af2378c3330e3e115c91a8f4508ba121424380190ab2475c337806b0de20eae32883ab074e0af440e9250a3af0ccc00c855908ae48d424e871f0d2605dc54a92169e8b121c3d091c5188a0eac328819f1e890cce00c91d7246a121c22b8019233631bc19984db85021e82199d19b08ae006463786790cda156425787810ed6140427f919d246a1214243845d1a1a0f64926874d09b610fc00a842b03920cac199812701960c4c929cc2d245b48b45ef44db87ee10a488688bd09b6304c6148c2116aa306c5c589551771136e26d917aa4a343bc15e910d1016493e2c48010a49b10bc21880110d9a1fdc2c4524b8eea1e042545249887e11760cf845ca44f021491340f181e21752535ca6b1359490e91b8c0b184e23445dd523588ae006491a92430b62156438f8a95248f19cc8c2524597e22dcc5c68b0b1671490e00c91d7246948de91b8bb9119e302291bc8cb119a2ec291ac019242b48cc682445998de0f6477844578032116422b91c5246a1dc490a500397362ddc5a08ba716ba2e4c5cf8b971646083434f85e1200548d600b833113ea067c0085215a46a116438f8019246616c43399237242a10e291fca1d172d48d622b8459003248fc3b89234a47f18fc45c879aa47b19a491952358032115c19892350ce6461400c8457066248d485685b108b2115c38f87eb0f3a0ab418b4331802a14c4198445788b21dc422b521d91d20f8a8c1cbe322e720fc5ba4457a47a116490e849d092e005c22b819f00321c7c2ac923f22e6460c637866d0db2021421e829307c6338423382bca3070fdc3a6924323064612378c6b70de21bbc8868010a487067c21c8f8d08821b6417282d70dde47028b9c459243a115c0cf80190e3e1b1c35a801123be0b7416b917318de0af4446910ca2e7461400c8459243a12742ac84570d6a1a4c0bc8177033e1b1c00882d705ca477c91e871f063246648b952418cde01aa913d1df2219487622c8771247a006491a867308b219a422b819f0e3e156491386d9010a3e3490e843ca44f48f400c92350cd219cc2d8845908ae1c7c36391df033e4854913523f8ec6116291ec8b708ad48ee5ee923b17c546be18b831106ce032a22bc457090e46bc00c5183a2e240448c1523b998e2f6a91cc17702f20c5a7c6c0831f192bce1b2831488af2bcc00c92350ce616c422c871f0ee2461491c8457087148e633985b1246f46141958314988343b48a04af38032116491a884d08ba19cc2d886690e3e1dc457991df010a485421b4af3a15a48dc2128c4115e548de22e843705ca0b5c4578826a46b116400c92338ee6346a918c83310622d8a230c46108c61c3a917c5f50bba2caa916c83f16e148a646c83e2a3bb0d9c18a4f458b0e) (ReplayFast.packedGroup 6 0x42ce149840d0ab202a438f874d0ee61dd468d85b1215a19a48598ba3183630a45aa918523da2ee41ff90f1062e0ab44298b8b041a376c4c78c830e6e1f543ce8d55184143c66048bcd185246f45f7920d00a632ac51f50b38cd242b48c2918b105a47b45d28c1d16ae302c5e78bbb24aa0c5c2fb835b055a219450b8cd71b06331c3ea879d184540564188baa852710342ac80a90e3e006480a92330b6242b487892430eea42cc95a8292a1e3006420680a9202a48cc251884b215a16c42ac871f21e22e8c5e68c2718362fbc25e877516aa21345c59279177242cc14990ed239549e66ed9291131d376e1068ddaa1e3103405490152466128c42591bd0e9a1dd41e3429385fe238423b8473057a47b44268293036e0e32859c8e11ef622ec2bc91de85271fe43f587f7001e0a4a1e3c82d109a30745f88b57171a2f3c94990b287830f041e38b5ca02b103491e80a889d320c45a3440d81521d8c2069015015213a44488773117a43c46148c2118361f5c5d1874d0eea34345aa8bb92542360c51b8d931d76497e4298b8aa1e3103480a80a909d2224444c83b7117a43c492f84a5227a3274670812b22de20cc5ae8b5f1efe0ffc7668d82a4bf1dcc45e874d0eea343439d8831172a2efc5a38bd717560ffc1ad85f711fa48ea7b5cbad176a3dac5d450f1998613a2533c26914cd4056054840d09d21dd444888990ee60edc45e871f0e9a34344038ac30f3a15349088269055a3274739816b02ea192c48f8695202a2e8c6148bb907fe49e479c50158bae1a548c88a1719ae20cc744cb7519272d7479c8b5e89d31034054848d0e9a324c95287730ec61dd4744918d09d240548c0918b256e123427490152302462c4168e85a436365492e44e9a31613a48bb90f11d0913a68c5925f174630845e68b5518362e2c5f78e85097a1f5c20788bd20223744274833d0692175c5b8904f166d497e8c59185105a498c60e8c230fae497a95bcba318422d5460d8b8b0fae4ab675d8d9518993a264298e88a4a330145cd925117613a2620680a90ec61dcc649871f0e9a46342528e89255a460495b92b9a54230a295bd18b21e320b46058c1d17e22f3c6118f6b8d3e43c2274cc2118362fbc5e684bd1ab628044d9891109d218540e18f6a9d131d3438f87730ec612947449184a567207423c4e89a2e240448c592a124c620b45dd8c1d17e22f3c6118b39214e1f5c7445267a4ce3e0c2f58bc0a4c71854827524d914e498c92652b180f2198419b52638fae498a80ad015236a44f2957d12921ca2a944324cd5a1da3352953c33906314a9664980831912256a773cee7174d4a865d18a4d07fe2ee2931cb9f07fe2ed2906d15f185142ce416886516ae0d2c5c64e859746498c5264c9381521c7c8c684a5059648346498e8524ee4a848c24e858fde42cc0078e851a81324e90680a9231a0b2c206871f1926477c957520da54e02a48c682cb094a10343b1871f00324a948ef92b1241a48d4959520d92b6202c403920d0c96064c95a8476a41b483495ad0ed23094ac63ba8763010208cc952895b11f24aac3cc92b12567192c3658854a563051c0ed807aa54f02a48c682cb094a103438f92a72562477c95692afa55e23e495552b1a55a324a682c6fd08ed324e16592af0f3a49dc958864b256616dc6828c92a5671bdc37a92aaa5634a14739827b24454abe3f790b323f54a9e054918d05961294206871f10a64a948ef92a7255b45c48c252a7a54a1d8c3b9874d11f24a9c955d1370f394a9e80891bd12b61f543cc92a70c961a548c58d59146e03fc6c98a83105a2f3460d92a994da2fba953d011028e01ec0ed82032316356451b8d930e6e306c91fc82d183935666ac8d83174a48fc5cd52a58d76192c91a818d100e202438652a382f601aa950d22123f1483691a813d0f32483294fc0c321f90b2e29782caa53b0ffc5cd869f172d421e04a90871e720bb294dc36506214a6687e838ea52f14bc35b8646881b319420652958c96193c3668c88a51b2fac6ba8b32881b3f7c206522fa45e2fbc5ef85df166d48be9178bd30bd62ca2943c13d00d53f7e36780831fbe192c2a68c890fd648d2206c019081a1ae4939864688af00340a0845700d50f1e1e38b90a4e71ae446f924b20571fac45d4e89897a40ac50b440da31a103462991df01521c7c3f592770f3a3a2432588ad104e44dc17f82f905153a263f5879d24ee4a149438e729c8f05ac723440d8032103445e92432496191c36691df1166209c17c928d1b411036054918d09461dd4025913d236a16dc38f8019081a1b24366862923be213445688b3228e209c939816b1d1246548c25293897a287c948cc8320b949ce73982f324453a260b58167062e29861c5811e881b128c3ba804b0ec644f48da85b70bae04ac38f874d0c8e3224925884d109602144709147046618a49398e73029a0724009811f05260ce487783b7081a21944168a19174a2eec5c6895d1d1110365d18bcd16aa306c5f78bb9171612f41fc905d073a252c501440b873a0e841fc840b081a09c45308aa9189529465cb8b7f175a0fe4528528f96f628fc5c3528d9f1e4a2e4658d40a5132f6c5e98bd715b62efa69fc1751a7d4a1e22b9222a50b01940a0807d05153a7e74f8b00a31b433c8c65273991202140328141051e076c8ea524b9912))))) (q (q (q (ReplayFast.packedGroup 6 0x19b478b80a91a1a4b9a054ca4d1caa4bbc78b8019040219049788c6f015213a48ed8c8d057e0a543368a4d0d2a194c3a684970ec6343478f8a85159a2c446048bdf1852306c5e68bb9249a17b46c48a3b1b7e197c33189050dcd3c7e3b192f11a1a1dd4054849725de0064100864118de13a48ed8c8d0cda293434a874d1e3e493451b88311a3e2d1c5df8bd7175617dc6a84f1f9e2e293439d4c8d87b23232274cf1704024bc43368c6f149a4bbc05486410ab2006427488bd25ce338417f847720963c7a78bc20125e219b463780a90d9a1b3c46a91df00221fe478b44e99caa30bc34a874d092e1dd43b18d0d1f2a480c50b92b909d24052979c121071d4bc6526918ca5df02a400b82010c7e1564630879f233a2934977908900ca0ab497886929cab476472a52f19586224a977c28118de4632526c0a9040219cc24e919a815308043208559003240b40544201840229342438646a5db186c82752eb8c261c228edc6c70d9600428cec6b70d760042759c3cb06f2390e1d682d308e529365268eb3149a1dc45ec8a4d10da2934100848712e6390c3b882909c8729347598a4d0ee2390c5ec50cba3ce30ac60688cf1779390e10084870c9e050c24c806b149a256c4208e430ee2006442286d9231e40cc43383ad0552412a721ca4d11e222441008a4d1c86432a86ac8351765432e243877117b2184c9604fdb8bb6177c5934e4384021aec35b8011149a121c327814300321dc47218bd9093201ac13c8fdb038a498c8c74fdba1a20eb2721c4870c9e050c35d86b7002223c43b88e43233a21b43884e0791461f5c7034e4391e21da43bf80170c261264423871100d608c440e88091c853ede7ed8fb68e1343543844a4d8402121c00a90cb149a193c4ad91daa43348646108c1b179a2f7c5f787d724a54ba65df85f717ad480e66b801b249a2f445f98c1f240628fa6a3cb7d1a8e2ca20fec1fd1739493692688a2a5cf4b8c6148bb911923022971d2e3118e23145d852e3981a23445de5253897a176c6cf50cb8402121c3278143149a4b8c4cf90cb0932494a972c83b17bd432e10084870c9e050c8658a4ca5c7126c865d0cb11314b865c5840517714b7e5d985691709489e2f98bc4a3f307845aa4a4d840229348cd4c3b9876461e1a3834b1685412e2bc8587104d381e5db85691711293624e918c92e7256c165879f002112ae4608c07213a3554602420184023acc100877123f108064b980a90402381c25549739c0e22648c244ab8956153486691848957193c1d487a085ab1b3c0a58fd72449080610088bd11224b7a100c201230e25cc0e682d50152381c00c874d244e1a54767864f12b64b7c97082370f0212ac44c8cf51f460ea4403881b25c6003c2b086c722fa1d145668b1118422ee460d8a4d080e1024202904b1acd4b8e10e82e6a5c34b7c05492271d9e193c0a1820105aa381c3c2889907b201ac24f9252a5bf0b548fc5227815225cc16a8e0700324b7413e83ad07b2463a8c3c2d51c0e31948c751838ff2238491342d5840202a4703874d0e3e25cc3ba877305aa3f7c4488899117a0f641ed8e7325ba484432783a903b6080c34a91832462461a7efce0723090b560548fdf25be1b3435c88ad23be0b5296fc64725ba322413e80850c994b76323864b0a9a050c035525b971210145db49738152381c90f8ecf20a625ca100c2010ec61dac3b6925aa2b70f6444c42018152381c3b1876b0eda3d64254913d20a601a41008973242a22641d4915aa5b723548cd51bfa37e08ac00752d984fa076a96bcc1f16b22f445f98b8f177a111c59d51f99c0e463a8e6cbb5080a2e1a73ac1ad166539be14483b49c0f02a400c8e6f1c0e15642d890ad1c1740cc7058a949c0f47e443691f9108a47e40548e6f25ae4b6482780190b6e1df492b8f591082031c73a84a900d2256c36c80850b0e381a8e1cb85176610148e14e078efe219c43791cd1c0e0c0a96cce6f23f2184c4f480c70032498c05492d70efa3d64254925712b601a42a986b725b21dfc47881fb1cc23e4296cc00f05060eb41e588f11f214b5e38f84a510de40d296ac3cb23294b4e5d987a7176d47e673780a923f216bc969899f23354b4e38f84a5152948563b1919aa17342e403551f99cde02a44cf80190b6e466c05f80c7094a40cc03583ad04fa47e2737d2151cdd4b462e68646a5930c5c08d83109cdf4b24054899f17b10b5600791bf1cde0b5441351758ffa45d2967cbeb16922eb45f6895516fd4b263b892c8a59b2df441b8b8ca59730ac41b8be2a37f46fc00752c98152267c8c652c797162ee42028a4ca2f31ae48bc52c38fd64532759c8e5112102a60548eb3187a4b0a962ca371b2640f2565c08515954b0e3be8f590de2156443692c0a57f20d460144ada3ce4afc6ac84ad15ae1f5c8b252c1a4e216da95ec86f257a0adc18952bf9d0a28dc6c9903d106a2e1420791c2a57b21bc18a52bb8e0e15d464452b590722dd2952c5e920094a4e938913d191248f604191b49ae30d246b85233981e42ce41e8b6c9d6702a461e877d0955071e2398477070a071a61ec771015110367598bc1187a2f4a149c31706220dfc06540a9815210341498673246513a66a884e89e3b2d1c6ed8b7c852702a43b1829294df30248de8bef1e3a29ba149c40d01520a4c859923d2301) (q (ReplayFast.packedGroup 6 0x480c01480cd0e5246140f78d9d085e10c4628922518f1314662891fa9b3b0334394918503de07dc901877300524be481983cb1b3a20642af92fb115a192a97dd0330a4207bc0a5814907524bea6cec02925fa0ed46ce854b0c9d4bf60a581490752314497dc84d0eea08c48fd87f900fa0b9c292881d1f114be633183ad0296050c1468c5100d601f4292848b109613728bac7f905f20b9a628d17518a14bde5e784bd17e14ba63fb8826a4070334394918503ee480a014c0cd00524ba439492b908b24bd63ba880725e328cc3ce445988b22242977c42b0852003a974d2e9005230a40668729257245ba974c029019a1ca495c86831a1a4b9c3b987750e9a4ba460d8c2116aa2f345dc8b710fae3d9c5488b8b10a6457c5f78ad395a6228a548c20d15223aea974c775019a00a439492b914661a0c97481ed03aa31bc44888991032201c40d83db00d6157c29092ef074e192c0cf86d90b9a16cc91852ef876a0b9c0a4800ea5d31dd401480cd0e524ae40fc82b7113219cc91852b9933e07dc637524fa0660eba920d0ad0b7548fe325864702861494035522d829631e47ca83af0ca242b48d781790a9e1a4a913c3cd1c264b62281c70d0a061c2a014c0291f9e3fac3ba80cd244e48b47868149033e06743658e6f045e46141d7923f0e510afe51982bf03f148b691380291f9e1dd406691850e5207bc117922d033e06743658e3f247f0c2419b8854a2630ddc8984f0d801a3c32913c029019a461439481f7244d48b67e78feb22a1489e8749203a15a46328f7c00f0022003488385e713ad3f3e3f78fce9c3f471470f51af8cd649026abcd5703f13fae29787ed0f3500a68c580290d2a1dcc066874d235e46148f78c1b179a30845f787d714da320c51c88a3115622f48c0901124320fdc33486b70d760f2c62785b302961be47f58f0ca40310647f551ef8d2a48fc8b0c82d22c1476e33485b2a35f00a434a87730eea03343a686b5230246148c69123154a46bc60d8b551842359c106925ea35f448c34a86f1142e335c45191af0fae48fa8d7c82d18451bc6432882d16ae0d7c59c4029a31600a48c68773019a1bc48c291af149f16cc2dd80c50c511bc68c680cd230a1bc48d791db0c96191c2dd8a4f1aa91bc6009814b18f202fc378867123bf07dc54a51dba35e192c32385bb0e5207dc0f7868d0a4a26ba8d7d0ad187b07dc3944a4f805246043b9918d019a46148918aa50e9a214c3ba8e7f10ca293c5e58b5317122cd4106895703ba1ca2527ca1719ae46140149181198e0fdc5278013029631e47ca86f0949f4634066912300521dd439481f7215a192c32385bb0286381461e830d061e293a2b3cf9521590bbe492897d05dd03ce15b90ac80534634066866919ce31e432385b30b76052428885d70c2a17fc0798f271aaa462c05687730eea1d342b388bd117e30746118b57179e2fc459c87d7097a0d7c0208a6d140234b44d980289aab1ca40fb81ef0d1a14944f045678dba1dcc3ba874d10aa20b460e8b57179e2ce42b3835f139d159e5108d2d142e335c50f8c83132e02b46aa8b0d15922f2c5f68b5324022cd435784bd0082243427785430ace27241af8107031624943f187349aab285c66b8a1f1906286450287d71aaa331c3ca820307ee09a419b830b075945d6295807e9eaf14ac0084f1fa5d217bc9134e7d969a301c75d8b829b3b37ac89b4c3d83ee07bc03585210a4a152c03e91748de319442a790330cc70ebc1d982dd051918ae45f921a895f0adc1fa42bf856e0ec2066c0190ed20332100c01102921942066c201095e19cc00c8559019a0afa257c0cd23350afe3b584ae819b1d8c00cc0cd057e006472a44ad8ff222ea00cc019019b08042ac82bf1b39006615f84ad0032235400392312459006615f8201095a19b43788c3d092e18ac31285590e3e005c24380150cf2198c328814d010234340c68d7300321dd4025822f10aa0cdc78f80cd1cf93c7e64e91ae8c5708042ac871f0de230f42438497095a005433c86630ca20534686818d1ae619b424282bf1eae214c3158f1f019a1dd45304ded9bda3b9a841cba1174e2e7c5c88e1116ed29860258a609e3f32749644e7596922fac6cc8b7e920b40cc14946f18ee21c7c15f8663040215643b99211094e1214328816d029201ac25683d91de220644038f1f21dd12b615f918c86332d1c1068b7c857f39d44208e750cc608042ac8771108a1bc400a877d0efe3d643348673215a16c433a80190e9a194415f8319029a020c04091df0ffa420c8d3884709590c66705918e857f39d43b8877d1eb2198c32882010ab221143bf804b0de219a433990ad0b6219d42d5865300321d346228c610f3e136c3ea87ed10160ab415580111ae6063448281212196463c423831906720afc8f7883522b24b5a15fd0cb18162fc4615869f057d14062808ba4a3af1fac6225015979617dc6034fdf8f4e2eca78fc279249d3c5e01e80390ba939d6100867323360804339849d1fbd371e17f90d1057936763b891d69ab30ab43d04c8d94da12f46ce4a4d9b8e2d8c41d8b6a920b11dc43a84708cc7080405487710ab21df42578673215a16c495e918e857f356451b8a3b131a364c6df8a5109d20afc32fd2bf181513a65c98b4517922dec6ed8ba8857f178453686e71cea2ed2054c20125e2) (ReplayFast.packedGroup 6 0x303c5e38c111c1228dc6c98d1f234630b435a867319ea300c5d985f710ca1d141ae9129166149fe87b8f6900464c7c417918924fe2e746168cf50c962ecc92c8cb30256360c4078a35113225741db839ca4ff408c407899f0e8943de7b480232616304c972927f0f6a03349209021103243da972c67325c94c866868bb8a6173da43da80cd00464c7c448881921ee4c2a98fc6731ca94c768298a14a2273a2c88989e10f7238ec29890ad1f394c6e048808b15f212f4277531986f62cda4c1c7b913054c5e2ad87d2a62b0f4c19952f58702070c23d4ccb91ee06ec665515f8a5240da82cc17700d53c569168f15001940f62988feb1f9e08027dacfb500d5260e1e982fd050207c415e41e18046416460981e1101e3da43e687cb18de20f45b88c9d1129078682c8b551836008c3c280cd1ed24bd461087d703c22e8c4c188a3147a244c72a867319ea22642d98bb921060edc30c8c09166e0d6457549839caa19cc8418f4b2419078682c8c1b25ea30843eb8f69019a2d540118c130f0a4bfc3398cf5133e420c7a58b7122be07847b388a3130640f2982c9cb26094bd67b480cd20b2008c609878525ea4bfc339924124fd4c4e786931182923e548fd51139d16444c4f0530f885610a47865305989216440d286e8a0b3008c82c9305261b1ed48cd530580461e1482c92ff260a3da4339930ba4821d12984d0ad21d1473e13f91cea60f40cc8ed53058f6e14a42d0849f0ce2157a981c08d011e114a97fc0231ca93c3e0068f0ea5eb1ed429485a10cee157a957c5a10abd45568ed8e3922a9490664e8898a3b70ebc1d6814323b5489671c9160a433082c3f18736a3b70a040355187806a00cc39c516198de43a287bc5290abd420e30891daa0fb0aac83e5059a0b2008c3c2917f1caa20bc6868f770ce6438c8c48b4f1766300c407835b019a22644cf8911076e2e74598926f1b053dde33688eb1eed41660118744a07b19cc2dd8899015a416280ec8eb113540560c68f6b82ce07127b4c02323353d1e334901a9aab132c01e4c5d80d243da505c35b06ba2c72504c7d7176d0f8e5cf87d7174100a605f85ba804700a461483e3004527064e08a0887c745bc3e2801907c62264394830f0b761cea1f1c7c5003230f46374029804600a445e83e313624b9a504c1f718de3c8a4e0c2b70f7607bc64e85292111258e0fb8c6f1131085e5048a388053008c00c87c50052270410b872903ee07bc63790891e4614a464e42179382008c4d887c5005234343b9877500321d3480e8831202a31747b482170fae2f743398853149d085e3a687750ee634346aa831b13621f1443d80190e263d1c43288530e5207dc63788911132206464e853d1f12144410b8b5306b62eda10bd03d146e28d46c98a050e6e1e443ca829904de09c43d88a0b12c6085c1ad8f6b176140f69268d8324a21a7c5d64d5596822e4497f8d5098bb31746aa501597b619cc44c8e759a1216ea62ece750fae2d4c5c48bb7202a461c6ed8c5d10c939d66fb8a37131a364c68f84e914da1cdc73a83190ce64aba80ec0230f8a00a468687730eea1d3460d8ba316aa2ee461092a107fe331c51b898d1bb6497a7b4c85323793d1e50b8cd71b0649345d8869f10a62eb26aad03d1b2a420a4e0c02313621f140148d0d0ee61dd400c874d1382355460d8ba317722dc46108c0925420ffc41f87d7114a2f7c51e86730b6618144898a41166d355674a9231106619cc2d98b5d16be3dfc2eb88fd1b0527063e2872925ea224477882b718dd26c63e2866d1985244630c8c4281cf039c01c462b82da1942011c019230a008c3d9872903ee48940f790890a5201ac8c68543818e4902091c909139a048a0c1c18b030511fe1058f46804748948c28d5523024044011918a8307060c084412389da13bc2a18592804722f43b9877500321d340118c1d184e2e946118bcf0fae048c1b1885317e2179c53689fb140225744958e33150619a434a889f0c9616ec09591b5073a065c0c68f6882472d5c60e862b171a4984501834b041a264c19040238dba1dcc3ba80190e261d3431688bf183630845e68ba30fae048c4298bef14da320c51c89111362008c455918d0d624c0423f49b1979a244460d8c210fae2fbc5368a0112563f0a488cbef1f06176c59b930117bd11fe5e68c1b18421f5c5f78a6d140226cc4fd8a05097a2d545888acd166e244402084ef0a86164c4e489c1124a11fc80e4023917e2f3460d8c210fae2fbc5368a01125627ec5028ba316222b3444f8f21243226c42d486690b76498c2d992710bae14444888f4f0f221eb4011412397462d546108c1b17163aec106840f1406264c190832906720d240678b370386048c8c64d559aaa462a742c5e701ae34ba0d3c1a718c535568c292250ee61dd43a68d55183a309c6118bcf1d0a1f5c4298bf114da179c6419161143e38cc8b386f1260319a493152b799b2273a6aad185244a1dcc3ba80190e9a4adc4168c1b18422f343eb885325422fbc1b18a6d190628e4451869522be46343348e8319ce16ec323896f017e355297fca1f19062e4c5cf8ba10fae29b44298b96a56f20b495b40198e36006297ec64125f717342d952f9879a0abc1d652e1940a1e42912c0290e3a1f1c4b79185152a031c8c65203a5c230a28fdd0ad0c953676106832698a3))) (q (q (ReplayFast.packedGroup 6 0x1dfc025838503861884093870f1ec6066c959535b8bb617a45945357838618840938f63033611d29aac1d500750d5e25e8356a69320ec5ca5343897a4cf634f8e80a67320d45f852eb8cd2339c30992eb267a16da1d5c3ab17294c8e7bf8b74a63f2f2c3eb8bd0a457462460b520997ba1f5c5f14cb3981e20d460e4c51974a2f3c5ab8bbb26962e32487c4590ee22f62465cbab177e2df49a58b468afb22f445d9243269a4c7c628800f001a00444f388cb1e1911661e388bd08b21ffc2be87731ca915f601183c7117a11643ff857d0f0a006477887c5268631923ffc673196516263e78677112115f63ba8e5488b3243c22c44f5a45622ea22cc0230e9a306c4258bef26ae2d548c693230f0a304c4268b8b041a20f45b884590faa1ffc6cc80cd140624444c9935488b3008c1e388bd0f0a1164921934d24124c7c786858909ea13e42be93490b714c8e5aa8023078e22f44258bef183600643b98bcd097a4c8c40487ff26714c8e42688bb17160fdc991820d20ba42b450187c913261ca419081f726b30cf45b853578eea466a9aacb3726a703641a48324a6a310942138f0ca69f1f440f68728a69346d432853478b0214d2579ccf911321ca415b83ea858307d45794275889a113c160817f04e94b6e41f8b5aa4ef07c494d522b8cd24c8a914d1af0c95140e8d790470c8d115e93b845700f913f633a90ad1f623b4c155879c88b319a467384fd0a06063422c4c6b98d60ab41f851cb8322066c093508586ea48aa628c425084e35022dac2fb08e111663348ce70c2246d42da43c780464b6c1e3845918a24b6c01183c708b242121e3d2db0ee60f1c5e68c1b0046472c3648bef097a1ae48de86950eea2d544268b8b245241729a2c739245328044958a3ea3970f1c5d192db0ee62f343ba8b551836008c8e592292689472e8e5918ca6674ccc60d51cb8046472c99fc8d521ed472e1e38c1b00464b6c00c8ba30ee62f343ba8b55184e4d244268b8b268e212c5f784bd24f22ee49a68f0d263e1ffc404933f23954d363fc842511754d2e25e9278a6930f1c613802325b600643b9808310964b0c334867512de472e394933723954d1e01183c718364b6c5d18773179a1dd45aa88e1268b2ee44258bef097a213493c8b8a878f4b6c01183c708b24d14628d18d00461ae436484590ee61dd400c934718a21f244b790ad155616ec061862888b31f1422c5345a5b60f1c842d18d00464aac842845991aa1162842c0232556421462852ab8f9225bc0a191faa10b1fac3d9879d05024c221e3d2db00460f1c3e288d521ee31946348c6f07ce48c21e3c023268a4b6c3b987750e9a0f1a77fc7eb0f66421477f879d24ee4aac7bd918305150f1e35c86c9186e0f1a654cc8319510fce23c847505fe0fca9a3c6b90d921fac3d9879d1516293c5495345a5b60064011890f0f8a3194634934398de4cee15b8728921f4b6c3b980190046243c425933b11761ffc404933923194d06325870d244706340b39222a6731ca499c933f8cd2339c2dd870d267b06348da533ba31a4b6c00c8023101e1ca446f884b0ee64ce68c2933783ee42b452752218fd61ecc910490f8046212c1fb92db0ee61dd44168c1d16ae2f3c5f884bd109a2e34106834b121e4172991c64b0b76065c8da5221a38a1e7488cc3550e51444e46a90bf18de1f3481250ef822a046c23c42d59b421fe421791130ace0b52315c52f266a18ac6294c9187a643ba326c7b52645162678687850b36008c47093350fee36842c491191eae148441387d319220ae4326922100fd4cd671d8feaa667376c5c55331801e00444d645678c82159a96dd2db233643dc72a4437909a10da997cc0f147e2fa221bc083010a1fdc21b88baa5b74b6c011532d969e2ecc6ed8b84a65701040f1532983821c3227fc023109634fc2dd85b709fe18a43c281bd070211e2904c67524114c9e2718d40a64b10bc745807ca413192c09e92092587192c8da85ba9dff3bfc36685a6a10b019c03492c29dff1fac45d90851fd63bfa991d32318de31924b9c53112e54c8e03287eb212a0ab4634454380ca150a8bac42522e94c8606091e0a63f109c36788ba81d303a401c530b8ce6225444883d7193a156c2a892ffa4e216ea97dc9ab198d31b663688948beb17ec2fa8bd6a5cb2da42fd8b1e85b70b6c0ec8234a58f0adc159825c86a72ed41a98b6ca54307c40355115981617ec59c421d843a445293fc28903b5167e0b7817106250786335859f0e0d008e01181e122f949b662b8890a4d323b444d847b037a336a8d1c619209d457e3db915ea1df09f40f590ee9dbb067c76e513985ba0eba88cc80b05f20bfc786806b0a4216227b4c993064d07860f088bd25fe3da487bc6731a6e3a744488cdb18ae05ac89c4f8f8a2230b61348794874f00447c741e18e9a07843c08f6921ee30b460d8bcd18421f5c97f8673074e1a547048a371b2629b45f7911925f6173493651198ce6408c40780cd25f50e9e7b492ff19ea19cc87b8c2d1842306c0f0878100461d343258647196604ac7ac880f11320edc1d38ba32542468c51a895d10a649a21d3c6730c9616ec05388990b66191c4cf814907b243341d38f27247e148430291190236278478692c7043a0cda8d1cba30fae360c9904c2d804643dc7b481e10f021d3493f8695105e) (ReplayFast.packedGroup 6 0x377e6ba8d8b19d10bc6260884126c6211c865869526fa4f0c178883718562eec5c68b571bbe365c6ed53c39bda432c41b8bf1181630ac1ab8bcea6fb455c41b8bf118562eec5c68d6516714d8e9ae939314993bfe6288bf095c74dac5b1884126ba13044238be117562f8c34a93631e7228dc4c68ae316fa376c5a382f126f93bae3fd88e105f21ecc7758efea6d736c49b553c187061e0c43c4a5d8c3a23c43be88790b4a29744158725001e0ac412c81f8a70f1dfc9c3438990f2211c1c44cc18c3a33029dfc61d0b4a00949dec04720994eee497887894bb23c43be85a514b94ec617b93b09bbb20a46ee8822a77320e46a053b79a1a485a9d9c00d00224eca178c623008a1e0c74786d9033a064c17853b5801a004400789d6a767003c50a4db1907e36c29cbd39717e547163d991c49b634ecc5f08db1272723943b89392a76721ec1829216a7631dfc411536b907e2f7a77ac0131de934be2fe8d2e92af1d844ab511d833e4472838c77320e1424e3b99092a2771d44536512786f6449a822c3d52089347689d8d1c9a6723ac65c8de721b50b2647782c91a663382148c2910b653bfe9d08efe9e2b052c78a5013811e404a85dc37726d50d5e2f0835695df23045774ef5a176054a261c4c31de94ace9598d4285df023c1774a91869e2a42742c7611d09390e20c8e429a5f1d8469749578bfa255a88ec0812239429603490a48c571b34315443791aa10da759c4191d6548663a992189b8f01a46e34e0b80d2382a949c5b125252b9e4608ae6962f0e4c58b53af8bb628fa992c7fb26494a160a1928486630cc468950ab8bc242aa6f6c3931bd94e062219380a69b23849a652678ce616ca619c3051865333e1b18ccea217215c93345cb8b06172a82ac08520a940ee2d8903a917322e48854fe1890e3f82813c2bb204d32fe1c08cbe88ab02340478454a75b1eec39253ab8d424ea60d286e68423084439b53a78fb64e9610a8736a7471a7c70453a18f663faa9bcc7bb0e464de4392539f8f762704392539d87fe360c76591f4a51b4a345c3539b85664e664158e4d0b4d130626088e508b24e4c9ae8a4ca72f2eb44648be69f931a7c7e453959e5e249c585514f801a453a9c9c5890f8a25229c8c94d026d383e7078bd289832114260536d97ae23045f152c5921e07d4133826305ea08d2914cb8d1bb62d5a5d0cb831bb62d32349cba1174e2e7c9c68b77168210143ac92c5198d13065ec84590982485c1bc869311ea350c43c861d245243b4335864724221544391522986220c4c0fb80cb24513da65ed8bd317c62ca45be83ab177e2d1c18c84bd1ed140c60fa929a921f07bc818469388b22f64260921706f221049b6890f12de1a4c8fec5590e453b6e3118eda89832f6422c84c123fa485c4208bbb17e230744788f1d108e4e245e78b8d16724e342238b56a71f18849c351fd89822f6490b884108b223c478e884727124e348fe88cb908e4e3441b8bdb11962f4a9c6c1f506fa40c29c5c26704c60bdc11a53898c420dfc43c4f6b8e1a3dac3244f338f661c8c39292111e654e1e1c38878a70b192c32891af24224e0e3e48722a7034dc41a28b1e9e3b23c430e85a510f21c3c3838f05037e46bc523cc9712de0ac441544c197b2116478e8ba5183a2f846058bf11776176490b8841219630ac8b392551e720d5c51b8bcf131a03fc2e084c10986211c5c68b1515a22a247e48ddb148e2ce45ab833903ea131c0228267102a1cba78ecf1d26ff20dc5ed537da19610345eb8bd317562f8c5df83ff06ad4dee3d987230e4a48440fb81ef21114de690893618f3e0d543d04f1d88b22f644209217106e432c5ca8bd717a62eac5f183ff00a628dc4c6936106fe211c84f8f1ca6c3432c5eb8b9515c64d849bbc369213d3bbe756805295c734ac5be8bab16520d145eb8bd317562df45948ae31d4f249c6744da391ea368a242c8f10c3a21e42428f049a8723d43108ea699d30d146a1448591e216946748707023a3e7c28684851ddd3c1647885a50e1e1c1c0b991af038a020c0408f0526eb20ac41487b90ff94dce180826504ce075411a82e305c220a43828478a6e30cec19f8b24a6df0adc035536d91e611641bc884510f2192c323936f26d643b429485510a964db29b7c62701960c4c87685290aa216849b6c521104220ac16c87fc8197029c0b480caa6d70c4c08a91b5032e11d24aacc03181a2d345d88c0712aa2e0a9b0cbe117c62d1c5e98b2926c22eaa9a4d34917394d7e41d8b84921f0f7c0bb831290e71d645a7445988b2243c9af8b0f0ce621cc2db864b0b6605a40668c5525254d7e22c877126bd4da6778858919394d9e41f8b5ea6cb3ab4520535fa6be29329b1cbe317ae23245d5535f88b2243c9aec8e5197231bc86d509783ee425c39453318cd2184c2d9459fa1da167c23a4fa59f4a1cd2975c2b105660c5a7f6c5290cd6191a659c00d2661243e22c8771121e32ca6b8ca03069203647f6490f88b21dc442091a708b21dfc3b8877d26be2f3c48792eb108a302c5f884bd231e2d5c423935d171a49846b88b38a6c31a7c5774ee3818a0dfc30d8ee2a6bf11643be890f108a4bac3bf8771106a2f1c5ce8b4f18062fa425e918f108e4d745c28b31081e35c29aec0c50c36413c95e90ac9ed337bc06c83491ed22762959c8f10efa)) (q (ReplayFast.packedGroup 6 0x241641c8bf08dff40b432544af925e2dd2223c3a511e21dc442386ff0d6e1aec48289e7088e12bc52c8fe305ae0b7468a88230f923ed252ccc790286032c4b78e0b00d6168c52c8d1498f30ebc1da903305a63452257c6bb0ee223c41c486f5095e3f8c52dc2d71051279e48283a50dfe1aec35b8695108e1dc447893891e66279c2578fe305ae20a468a88230dde25bc0a1864f242214d400b8ebe895f1a0c52d8143192e12bc4bb4a5b9f2e0ed433782830c9e484475f49e7a20e4ed49d985db13cd24161d286831c32485a37fc8470ee20e9447893d70dfe02142ce843f14b6385c482866f235e25bc7268b1b85520acc1d64a5b8b3a1dc4478938f120a19bc8d7896f05fa3932482c70d202a192a37fc3a527ae3dac42386831636385c37f844714b619ac33791af1ac2241252dc8f118f2296c93f81ef03ee44329c2cc79050609e4886d23f00f9296e81983d50b46296a223c095220e4ed404b90191386111c78746ff9c2e1dc434188f1207a0e249c2814312de325c39184af146648441d686470dfe443270bc04b0ee21a0c478862127124e140a191471c2e25bc64b81210e4612bc5199211075a191c7f1843f05ae1c0c4144b1b874a1dc4478938f009240f417b8d15163619bc0a1864a96370bdc3b8896f00d64ec40f98b1b04c140f66a0883727653dae47893c70f66484481e8d1b094e168c38386211ed54f5e3b883a502924e124f3c2ed002200340079107276a025c78789e713b54f566a18385038618847b1877900954dfe1c281c326fd4d5e47a838526ad4f4e9c1872327a31544035490583ee24129c9cbf1183a2f3c59c8b57088e2e32916c201029248b4737807a840302040418200a6fb07dc18b4c63983a2d5c5c6820d23612a065408ac9161a318a9b4ca7915822c1463152b1887a4ac298ec22304c92e865cd8ba1176148a65d29229177549fe1498143227344e41d9521d8aaa46b6415882105b20c0a73ecc05169a1d6473e516d9076300a0ffc1ff27150e9642283a4a2bf381c8e688a6a29725bc39150e990722d6a830c83f16d136465758b1e9ab719446c8864a8dab1b546ad4fbf86760d0c59e4f459132157c8664eb386760c8a645c6eb19163822693c1f30e490fd615d83f48937126c39148cb906e2f4a43acd2711490e961d288751a1a2f621d2c87510ae0bc490e88cb1cc20f2c1bc81ef03ee1dc442388f310823acc1d286631f7e052c3e38d350e46208424d807f0ff90e960fb81ef27424f1c3d98f4520c220dc50a83a5276541864f983a51a81232e46588749de307d48b6487590ea2f4c778935d26f93d1624d8f45260d3c5614490e922961fb400781490766457c81948759de24d7443a8bd8874b052c04191ad1e2a0c3c8308e3f07493c560a580ab1c363c528d6c0b701ca02aa874c7ef050e452a82ccbbd035a2cea1d2c14b21d248b432883a50a5241641894875908221d24eec7c71bfd26be0f7927e90eb215c1788ef110ea26bc3b8884720a6277400b81ef192e019c91c83d502863ed41d78283087e020c29a91ac93bb414c4ee8fbea0a701940fb8c969f7f40cc03581430cc527763e387231f7e1f1c4ee4fbf8a9a126c2ac931c942712f482e49e78fae1d6475549dd8e46153424d855920a63efa4ebc5a10a1126be9c9885705e23bc443a88470ee24e849e387b31f9e1c940f781f7135e4c1c819806b1e8a10fc71f807b01763c524d7c4a10a52126c2ac90531426279c50789dd13ae26bc2028356a5730dfc63d4e198ef24e3263dd033206a0c4c0fb80c100d5234e1bf8e1890eb4da41eb88d3279e211c63d88890cee19e463792b9052640d40a5906110ea342c13c92490e5531ee1eb899f19f21f3c3e881431f6a342c71a828318f610fa9e7c7bb25724f3639480cd0e494f2e41f8b64a7933e541465393a726432a845c69f21154f1e3b88f369de34f1c526434f968e0d3c5be83191a45234e46985899de2162486653c7a726485a992c1a90dcd3f5e01a8031006617123fdc7fb02963f5a100c53104011fee3fd8287264a14c43d14b098676263407f840320120c8c58485c0a78b229c45183f70faa3a2a9e1cd41001a004400791e2a6f718743bb88788b3f130435d86b7108e0de447a86b90ee22b8c43c937b0df21bd42cf82f908f20b94414459f8ffa11042cf537f8c423d8a9a4ca4d0d26232e90e92168d27232c5ae8693172143661a18d228d27130435c8ba726924f0c5d288c30d6e1dc4571884717264dec3494ae38efa4daa465cae321b24f0c465937f18394f0e4739368a76f1de47c948cb89821adc3b8884726d6232c9c68efea6d723c430e85a510f240a482650d995c6424e9ae8bd895c729344d8921685e30bc45718d0d23192b8e178936b17462b8c5b88bb91852008c60d8bdf25ce0ffc8788837184e39544b1c7c50e4a424c4b149c18f7627049cf80190e512b8e178936b16e22b8c65c8c26a19f06b41a28ce91312009a65cc8d5197231bc86c8c6495c7433c178c2f1276e211c571537d906e2fc2571d35d0982210457186d90af2161c565844117b2167e3b888f306f220843e3859f12dd2b8e479935d06f213040cf819308ea0f7c8768bd90ee225bc39184a1242215644ad42f1a6d60bc45b68bdb26ba20dc60e42f1a6d60bc45ae8b9526ba20dc5d242f185e22b8a9b1cb31170a) (ReplayFast.packedGroup 6 0x191c3258a4f27624a4c2a68f59191209442db80830aea3edc314514b908246146e5c01911aa1ffa148c84b052110b617e81f104cd0a464248291215a19cc1d8801908b2372c829917e876321041488671215a006442483b1083a0f1c47082ff11761fdc2d392f910550ec61488671215a19d442083b10b5616c46e590331c1649fc54a8313086210b48a381f10392012c9794dcb8522210492343b190820a44339801910920f1c1d8919b25564cdc39543b190824612148c84b109221041e383b10032192c3238dcb052223844268cefa28e452c9498c89249633bc2db845f06021194314804b023d452e00c864b1082293c1f9819725850fce470933f0c9622ec3fb9223258616ec2d9813d1e4e046c1f942919b96212442083c707620064325864705224a4c7ac82511912153404185750b6e18a48758fb7a0a64ef40358303028220943908fb6a1d7210499f91849b97212442083c70032192c32381431b960a42458c8bb27a622c26e5cf59243e4b744b78d3f83da1c92148c841267e0a42459c74f0eaa2f1a458c7f727851e1667c806b11320adc39243b19096210499f80190c8e02146448291949e461200cc84910821b3436786b9267e006433a90ad0ce2169c14888bd24861f4c17f8f33084a460c813896f055e11cc3c2825722e90a4635c86cd003219c42d390ad0cea194c99f884110921b2436783c707623c345e68bef184e306c3fc8f3305e60a4425e8bb91bba20945d183bf11621e944b782af110e304c1738a2f0ea2372a1d8c84910820f1c35c86cd003219c42d390ad0cea4cfc1d887f905e62094456c96f23350ec636786cd22a10a4635c86cd0ff210bc1d84019a67e1ae436786cd108222b43e9933f0d7221044569243117a006436686c910921fe479982f9084a3eac14893b312de34fc2dd42918f0a13fc1488629070211e42398115057643ac2dd48ad80324cfc35c86cf0d9a1b244248841078e22cc786919322964a4c89e84a50b4e22b44b7872102d60c5c8c250ef9e664542459c84910820f1c00c933f0d921ae48de86cf0d9a1a549ca88b3252644f425285a7230a20b45418c1d179e35044958755115a28844b7872110ca05ac95348ad8ff222b441048b38b7616cc938862901864f4a00cd33f0d721b3c3668841116600643e9d22d1b41006699f86b9108222cc921841d117a1b3436488491e6643bc06692f90ab600643e9522da5160e9a877c41d10820be42dd85b321de18a2459d33f1082466c4208849078e22ca8a5c5bb0b6618a4061914a9e671fe447082f91bb922ce45988ad0d721b3475e88210f8e25bc0a18f330d9a050c0ba864f227248b429a50bba1da42ea9dec37b213d4d263269348828f051c6ad53b38e3603329d8c647010a020464492c291af235c3ff5395a67e4d229c7cb831bb22ec29b9ccb326af20bc78653499082466a98fcc2118261e9c6134f058eb61d745a243b1a15a19c4320827905e6169c78283b0a52b06ac227527f952a0f4c15583b2a4b706b45984f63a35e3d8a916c6cd0d9e00428d7c1c902de05cc2db5111817216e2753cea71aa544365d28bbb18162e3459c8b73272a2fc2867c543231d424e1be9314924f0c8c4939110a11735c4787503d907a2da27efcc0316622e145ce90cf17d13eae6ee8827019a169c2dd854b24e13e865da8b25175a2ea45a18d7116f13bfe77f8c1c9ed73e849334f33a52a16ea78ec54300d535c625e905d041a35c2782d027104939864c68eb29c2f02046d14db1977610145c64da3a7920ed26b0c8430b3d351e5f48b8516162cc2657cbf316ea2e3c5858b3a98f3351c5e94a5d85021ee43ce431d97660c746014a5b84fa0eca10bc791042e22924bbcbd317ae2eac44b8b7c8d2702140418f570c8d0c765f48c17170a1a7c18e908a8b3f21041fa44c18f060e1c6574461a63e2f22223c8f10efe4e3a1fac84503c30e9422381e11b6213049a486b715c507861d284470c3a0fd47ff90010efa16941bc93bf0d6e368c23081e0890b23d430e93c11a864ef20f0c61d11ea1ddc9e081e121a21bfc2cf83ad0286125c519806b25f23d0a1fac3a5088e1874478877d0b4a21e4423848507ea4dac9c486b71e09121652d86bb03221c3a1fac693074a111c30e877d11e221e434185a512ee121435b86bb209a35843be825b207a20a441582df1f560fd41d649778efa23c478e86b70d7629743e4896f235e050c6608171075d1a4e1d284470efa23c442385a50d2625dc24286bb14b73f8c52d843e92ef1df478e86bb12ed1a4e1d284470c3a1df447888790d0616943498977090a1adc8268c791ac30e2408e8cc10cd619048164c798efa096c81e87ef105125de9d087b314b91a4e35d922c8b3f25dc3934447874a111c6d886932692167c8494447874a23c42238d611cc20f2c1bc83131c2e105c7998f6b0092032c1d9907d0efe31e27b5cd4326ae1dfc0254f3391e20de470b841708360f2c73093d503de07dc06591af0cc6193c90893c69c2f0f2c62784750386032a6b0c3a50d06485a679c59d0d6e20a417f8465235e1c32439ccf310e62f1a509cbe9178e303c5c28a13169d31e6478838326e60092223c3a50d06111c5ec487390e6303a58dcbb31186470a52cce7b24b610147ef492f9c523c3c04a8011012e24bc80c49e796360c0a497ca9113b5)))) (q (q (ReplayFast.packedGroup 6 0x213c07c40e58ede0e040228dc1021e03940cd81b700f6392426680c10a1a142c2a990ed0b6a01aa112c22505ea0992087c10f0f02044211ac2e304690cbe237826508e20cbc11a446f810a020417a8265012611c219ac381008a3924286850b037a154c876912500d500e601c80f904c7079c10f826282230e040228cad07020c540f38313210a011412581111c920cd411287470e9244cc7f28fdf00f21654284855b1d0d0cd60228381023e0cd418a81e70ba2020411a411187020c5412581e70626421402281c3036e116c23784c7022204943078edb1fda021411182e310aa006436988ba9fdb01e42ca8fed0a1216147134fed8ab620aa76dc381210a0c54125831308de1d1c7134111808a044476d82250e9201e42ca850c9db70cd411a82e31c4d17461c080451db6047c72485d1066a187c42a823500320214369934c9fcb0e04022803926aa385423582649fbf03940db8e149ebb0bac1fd8f5c8af715ec2c3870e9fbb0de47414fb78eee185c8314fab818e0dfc30d90a902513d4e421884525ad13ee18182d305ae0eb216ccf330e46021416c84fb10413cce3918e4d105613ee27d8ebc9dd723940034dbb87c223a4449468191ce224c4488681193925961899035018e0ae4035469d8dba16fc6008e930cb236ea25fcd371002226210cc21912ca25a447f80730d3a12fc2e04caf96ea32bc59d898d134e396a770cfb10e5207dc0f790890a9e01aa769c7672779006642080189cbf0d1459b4aa78f722a9c41141b183ee1c920bfc7671f25055e0bf8157036139660f98c9699ab1eb43d7891c93b70044006800f13b5235e5a1835f1649006666a88d7003226c472a4dcb8ee6169a6d5cf0d220a0e9a46bc84111ad0a4e91c82929ab705246ad4da18f9220922fac5f5165217bc5974d4784063f742294d13835a0ba42294ba19742301246bc84b11ad33de2138cf391c240aa677c1d50469335600c918c91af006446b918c99730aac14648d79092006446b911305e1235e00c88d698a7325c0f9806a8d431a847f24c39868e30e2628c3bb1235235e65c9230916722cc5e4875b181d22b658e8ddf167d1ffe9c78b9a8ff730145eb8bc5275e2f9a3e9cba322ea2ee21e3c76b078d006600c87d309464e523e9d0eb0a8600649ca86cf92de27fa16ad28723f507f60fe8b6a829b01ac16a814c8d9b409c851464d986630d45b8462b9fbe2eca2bec765270513e61c08e5889eb07bc3944027835a0d14013445989f23a8222bc82d17e22ce472f8b8c8663133424541fd970a07f46a342918e4a2094169835480330a4400c88491082193445e87ff0fd622ec31586b90afa11647f684f5066219a467392572392115a326c29100322124420864d0cd2339c6298d130c8e14a43f583c70fa61ae436784578f66115c36646c9979e33dc5f8464d8522006442488410fd60f1c364864d115a1fec3d993a11e6e414c72087250f3a475c8fd845706a922b604187d30cea42b43388e3b1dc2169c41282a905660ac46308dab00f51fee9a480188fa7344c323864b0a5204f471d92348d9f344c92b92c28c9b210400c864d23091b3639283550f391b2600c82910fd61ae652e930889ff07dc76944ad9ea6192a1f9cbe72276300a16ac6730f86456a148c01910821b3436786b905220b541f987d300320fcc42082910fd622f435c86cf0d9a21243fd84251dd63ccc17c8a8b1f5613fc71d43f385221ae4366884910820fcc6d083c71e650fce00c829105aa210435c88490d9e1b341e390ee85ab236474c42918d7200644208291117a490c3398e9c8523210436486b9237a1a5400c8849267e0f1c1488bcd05aa306c5f78bb9174646148cd8a3f0f663e4c4ec884d16aa264c99942918032212442083c7267e1b24875829122fe20b43d98f93076330745f8884d18a10a4636786cd0ff6454200cc84b00320a4445e8849115a0ec4334864719ce4d34256845907e512b69a686691eda191c673841d029222ec9398f570fee4d1c00785bb00d20a347ea8f268763006445686690c8e0a4445e87ff109221041d884ad0b3a116464484f510061c8c8cd48b183e20982456c8411092006414888bd0ffe490c4588dcb115922c600c8291117a1ffc4209243109222c4456c45911ae19d4856867105fe22b49cc48d79092006422c8291117a1ffc4209243109a4d343238cef0c9522c645e87ff1082490c9a6841d11761fdc988922c85230a4466a88e3003219a432388d719ce212442083c7269a22c41f9ccf30fee094491193412586168c406813d084e01ac23b83dd07e533ce47186690c8e13d445d8cf319113db630a8f6c91634d34471841d0292050c93988b099ab006414886690c8e235c424884119aa11647db83b10b4616746448543232601aa7dbccd500320a44334864719ce237c1d8859d191213d43fc92230e1618547a94cd580320a44256cce7029219a432388df0762168c2ce85351eae10bc25643b191be339c33491790e1a185480a429190962104148884918362f3400c8bef078e0ec4470884d1716372c8a58fb7215a19c417f83dd2732465415c8b3719aa35c45aa4fb78c8e192c52792930a9a16dc85d86289b972104470934d083a22ec3fb9312876321244208dcb078e0ec48a58fb7215a464e829919aa2eb2e2c9998ce926322d527dbc0191082) (q (ReplayFast.packedGroup 6 0x18243778aa113860dfc7148387001a003c00885d913c223c4421892f107227cc67dc67d1d391bbe55089c30c1217644f085d70022003c00680370cc2210c0938125018a1bbc0b789f3039223ac33e84471d3a24ba550c00d001e00442eb8609108a441c01e80370bd2179455046ef8bb2175c008800f001a00dc3308125018a138a2ecc6090bae003c008800d007a00dc50a86ef220e17642ed8aa1874e4ed4379c77d14e91bbe4228608837f030c0df81208c133c340078011001a2a3c78685d721d6182478685d70022003c00680a50dde2a8478b884b0dad1bbe0078011001a1bbc4e185fd19f64ed2377c6f30ddd33ee3b98ff68de719f48a846ef8bae1bca304cf0d0bae003c008800d006e198467d93b523de17cc2fb85fd1e2e213c50a83a713861afc42986ef0c121bce82790668c131bcc30446ef8b6616e488b86f3211e1bbc093937505fa0bfc6d44cfb9e1a175c0078011001a00f401b850b0a1a16941d385ef142a128c9b949e18bae003c008800d007a00dc3a689e1012e33ec8778f0c99f7211488293b50bae003c008800d007a00dc3a6911119f6278404b89ad0ea6268442380250a1a16941d391071e6217944e15111a20a4ed42eb800f0022003401e874d006e14342d283a70a16278433084a31082167c50a86d70bb21754883510593c2025c008800f001a1d644d08845220e17842f483a7088e270a4f0c00f00220034882884313c144162eb90eb909e43aa877c74f0eaa32cc9da850b0a1a128c2d28a150bde0e9a875c00f0022003401e803723de2a842d2876b0a19350e6a188f51e4e0de443c50bb80f601fc03e88c7119a0bb44f98fa78f8a31923dfc011001a003c5078aff0cc201e430188a307ee1f5419b87bf0f661e6c7f085331e6e1ca40338775029e07e418483ae8f7f1efc7d350a98d062672851c82d1e1941360298853220d18fe7868095068e00641768405074e232433987c511320edc22781ad138644a483345f18b6618fc245421da196302c10e85f09e63186c02284c7070e3d8c0418081209a207c7988cef99de099a6fbcbf1219637da844c1790d2141d62a985590e1926f666d80c71379416e4d18cd7114e45f2815c375213d405e063901ea02b0f843e288ed11253fe62ac8317247216c43454fed908a211c9594e8f8bbe377a0e2d04d01063a3c383870f02e607127f2c845108618743bb85a511e24dac9bd808506f240a487c85850a19356681381790e5215642438d5900d53f8e57e801916313f7e34f8697171e00645c04f8598723cfe2fb88649d6f3adc51d4f2fa7664cc2773c19d024d3b963b890809db7416c5364ed38ab21a3a4f4c61313d13ab66128019148939ee137839a98a30ef46284e6198561a645ff4df79bee2ce2724cbb117062cbc6748b9a9bef2eec6fb8b8c97cb2f9c5f8865917c937de61591671bed34ee69d88969c8b4ce45f44e15912e365c6744dff966220d459c4df79a7615a26f6cb3916ae302c5dd8b8d17fe2f3c5f881ad0926010406c8f749a7728dc4c68b128be32ce45dd8b8d17c230ac5ff81ad0be21a6469d8d869b832fa441d8bd29aab3cfc2764d4b87660eb40cb8fe299d70fdc1d68cbf9dce37b493e4cb1906a2e92656ce7b171930966128c2a948b2fdc5ff87a717f528be5958be71b362eb23b7cbf111862eb236ccded06411b4e04283028cbb0efc443460f8272481a2e8cf951a960eba2ccc6b70b321c1a2dac171031a07222caca2f13be2d7c18d8ad70cb218dc095882d106e20d45dc8bab17663b942ca83b72066221c25287a50e45165618d8ad7114e13e61fb83ae89bf15a42028e61146d13262648b82899f37dc93e88a489932d6c5908b7914822dda25dc33300d512de7568f2e892703642f2851a88df186c888438183ee01aa1b5cddf171d0cd63e289fe865f12dc25d8c4a85f7196c99242f59ff22f7a10ec65d17fe302c32a8be0834f409c8704111974e2e5c5bb8b9b16ba3914591410f889a113c17581a681cb0674076403b80d633e46ff403981ca0f8401c803b0c32187c1c083010f02343466d9269202e155434540e58076188c30c918c807300e41c080c1037a385201dc0390702011409280e509f202dc0db810f0076087408882f505f60bd401d803909f206dc0228381024a03143b78ed3044a004467d42fb8f0241342858553085a01aa17ac781007213e40228381024a02dc072810f007606dc10e8111007a1334008836b209a4e2c0f885a100d504462ea84cb1e2d00ee01c80450702049405b878107020114180859b04ca32fc28681d5099200ea087c0451f0a00e427c81b7008a0e0409280b719d603b410e8d55008a0e0401c84f9036e33ac07680e5021e044210ec1e7043a003a088c045070200e409280c5109e214c3c092c519f5043e076801700220dac427884b108a1b5c011938b22664a82076c6d300321b62072c381018206f472440398f0200e2052c019004500e6072810f0702011401c808301da03ac0db92c520ea029400b84de814b043c1c08039036e392407280eb008a066c9c5830f196100e608880e5021e0e0402280c5016e03040868039014a0bec28584c90996198407c82f5263900e600b81e7121e29140078039099e33ea17dc0a5092643b403582fb065d03960878381008a1dbc11280e50cc2134419a80b710a2) (ReplayFast.packedGroup 6 0x219450b8cd7114a1f8c6928011001e00340168087114e295c507904d1542441c3588cc713b6180c4cc83a70d2a287c4cb80370cc229d44e18831142a339c33493010c2a191c71481bf0a5220e40a689f295430044006800f14ae214c5074a758082048a52bc0991e1a0dbc78786d7012a0d6c3ab85d9119a0bb44638865142e316c1068d22935b0d2c106805e9343184453a48cd81323c34008800f001a23347fb493f8f763cd2466c0991e1a003c008800d151e02647869151119a0dbc78780991e1a1d5c2ec8011001e003467a809506b6219450b8c5b127e376c861899c927f0044007800d15412336466892f8dae0252466c0991e1a0044007800d088623346d589f32176268433e923086df24bc57f800f002200344d68a1514ae32cc1b782ed01323c342ec8e2903ea310c80c8c591092212c6de8097220e270c06c893f218e4ed249fc7551ade24fa62cc6d71341310e1b7884d05d92bfe1b782ed0dae025404c8f0d0022003c0068347154321345074a5781324d5a4d6c09910623c324d0c09501323c34008800f001a23346d58d3313e524be04c88331e1924563548d170b82120428e436f86de24ba40fc3ff21510dbe1b783a701323c34699906686df026478686d7012a231c2ec800f0022003401e8079103e1f541b7882d13e624541a3883110ca20bc50a874d19661d2c19a80970eaa4ed21b7ca1719ae0264786889d0dae025446389a1210e24bc5108dbf00361b742ec8011001e0034043802d0cc201e42b488a7141e0fdc2048407066e214c428836f220e03b404b89c327461abc0d689db124a15143758e39139216448b090ab15fd268636b881f125e285c66b87d501323c3404a88c7113a0044007800d006e01e434f86991142441c4cc904d109e008c80c843f012e38444ed87b50f361e74294915505160d541548260925f1bcc6a0481f81323c348a886d70c7e02647868095118e1764008800f001a00dc03c881f146e28f468f8913122a0d1c202883110ca20bc4198a150e9a32cc71481f51b7a098468989c2922b026478686d7113a0044007800d141e2454958882f196620cc71483d72061245604c8f0d06ca419a40fc0991e1a025446388a28c7f02647868095118e2274008800f001a1a5434f8699220e2664429884f203210fc04b86f313e618fc6c18e11133a48944ed463f81323c3436e8011001e003451e8913106220bc50a863f19651bce04c90a28ddf315444c46d781323c34008800f001a20b441989f318b238a2260c76d14ad129e49585c287eb292c3548eb0813321140078011001a00f401b84a7276a18241d3877d07ea02544239019220e03b404c86171082142c176843f093e13044cc91af0dde1b5c90546ef8022003c00680370cc216c47f38d3b13851b5e006864b0b6e05a48da814d260e4c9a260c011001e003404c84a7276a1df401b803d0c2e142c25189ad0c120e9c1fa809510820bb488384c1108e40646c38a3701fe124c37789c28133211c80c9107001e0044006803d006e129c9da860907ea02541d38a150132188c48a89c28133003c008800d142a00f401b84a7276a18241d3877d07ea025442390190bb21434421858b0b3e210457f82ed0caa232404c8d868983129c9da877d001e0044006803d006e01e437986d7220e24bc4e18623098e130440f850c8daf129c9da800f0022003401e80370c121984427860d0b3e175442086d6925f003c008800d0de6285401e8037094e4ed430483a707ea02544239019122b3f2449746f3801e0044006803d006e129c9da8609074e1df41fa8095108e40642ec86171082211428682ed220e162c20288c90d3e138c4e181ad1a1e36da271c77d10863cc2253c3f5108e0044007800d006e129c42284e31386186c37989a1088e2a82379c4a709c6270c30d800d001e004442291070de632cc4218097097a211c80c83f5012a21041768405041a49e482e899d1406264c8048e291886129495c44e39086025c4229107108e4064271908a8de72114883884720321bcc4e184e31e1e35c4421809689c7210417684a707ea025442390190bb20044007800d01b2138c4f988e521ee2bfc3548a4b1bbe03fc4ce8a370d06361c1d344e38efe210417684a707ea025442390191a760e9c478861310f20df427146f38e26129c1fa88470022003c00680370c36211437988e511e2350448a8aa1870e3d8a48ac00d001e00442538845108e00dc77184e28de700340078011094e186c4228713108e00dc9c386ef9dc64122253c011001e003450a8fb9001e00440068a1509c20fd43778e290ee24e3425388371a81129e3b888e50f8a1c8c253855300d246b21fac8410022003c00686f31c5231646a083f50ee2478a1fac91507ea4ed248ac011001e00343798e2906f223cc43c8c591a82185c8d543f580f20044007800d006e27843798e29108a441c1bc88f310f2210c04b82ed1e1e211c80c85d90eb212f448a8a01125635fc4cc83f50c36184c4e1933d074d27863bf8ce48de71bbc67a93b88ddf003c008914e8c13187437945d98c12211c30486ef0bb224be42082ec8ddf2a844e1800d001e00443048845220e00dc800937f276a17841d345d9801a003c00885d70c12176442291071542270c01e80370dde0dfc714892f074e17849da877d0a16128c41e89ac925f))) (q (q (ReplayFast.packedGroup 6 0x245e3ce85810f4123a62148ffc8dcb030c0bc85b68d1343344728685204518d630d837f018a049221ec61b2101100e041808508790e466b0868911ca009a19dc3b3075a065c21f40279ac21a2401b802720c2009c6b08689006e23a4422884706764b6c6b08689006e4d9c9e58d610d1200dc41f8b1f1f9221045ba433b804e3584344803711d23394422877f108e131c421840d10824d9c19d8f3d171e4d7c5bf928f11920e4407f8a371c0d0cee8b98ccb026b361c51b80ff107e32f45b640279ac2194c344803711d23394422877f108e08dc1c98b6317562f5c5ea8b7d004e131c421884125122f8c07f8043946e361a013cbd306762f5c57a8ab122ae2ca47078d75035a35944e889d901fe4eec4af8931132627bc3138027021235342018f8b0dca13840578043122e253449281350ac618d2217c431085e0032672cd6119ca2f5c5ea869719cf21145e94ce590823584344803722e63584344803719961a648304ccb907e2d9a474cd610d120e0c1e88e1d11d21574345817319d932f65b093af16c932ce33a859e995f0ebc97c8c5982da01aa62ac61314d616dc66f80bd817a01ea621cc1f177a2e3c5ac8ddb174d2e1e14483b295ff2e0c5678b9a954323dc99446d7884e109436b4a8f88b64422266c4cd0a0b12542824a87a2162fbc59b85e9179917d62fa85d715be1d8c829806b223e1cec5524a6ba11e440250ac7250e4607dc252806a8e77031c33f85b68beb213c91744d58bea4992269cc1718061a645fb44bb88360eb2112c41b001901f66148bef07ea2ff2014c07f0ab61574014837500fa08840f3876d197901f603e807f0ab615441ba807b06621cec062830f00921db47e5407d86ea0c4c18880bf03ce01ec3b6822480f701ec03e422586ea0c440f38313017e3eb403f855b0aba1544198848b0b66012426984d5044a00344218ccb0c5101fe1ba8e8321da12ea03ec07f00fa00324f9cc29166e2ff45c58ba317de1aa47068ace8e770dd41899085204e156c2dd4259942a09648c544898a961e6a12cc7e90eda096441182fd10424104244885113e630a43cd854b00d6213c39d4259a3161ed43f4879b09121db46148a6b1d8e2094543916f00ce3274920923902ee09641894a87a3161ed43f4876d09121e6c5358ec7104a0bf40358e4122f929ae244884f10a230a48c588ed0f6a1fa43ce876d13e61cec53582ab1be645f2535c03b22f91cee606806514d62a1c44c8de90e752a1e0338bbd076e0fa48668cbf195d29ae8b78a5780ce32749904489891223ac8c544c1827a193a244c76d0fd2295c17b8489001a167450a88208913295c17e87e90eda2a1c53584c1091228543cd4a878f6e168c4104a6b94ae0bf43b687e923161ed46f3879d0f36208444d84d90a96433252bc76d0fd2208c50ac7b3261927ce4f9918a941f434420d84768913411c24449f3917a30a43f4876d0f6a2a9c82092e31bce3a723fac77f0c36211c0248cef04c91fce3fa87f30019279e04c8b310bbe2fa24edcb9f176a2e1c6748b329387365c30149a18c223be235fc8df0d7e22ea4ceccd91b85266606c8c751b16292a497c7c50e5d08b60ea822c91eb031430a8f6e919b180c6558a4a914342b48d1481f9d7632144d647bf905e2eca3cbc365262a37a44cf46ff977a00645d746f38ef64ef2376d0ad25fd0b3e45182cf114d19862f186e68c7f1dec4b345d98d52458a21ac37911ea21e21d3d38924c6031495e908e87231eec1b7c8910e460bb62ac8948852710d4006414d907a2fda04ccbe917664d8c5ce40978ab616ca01bc8e5006d0256042843e810f0f5c1d9866300ca01a4157868b133d01e60638c54807b16cc2db855b0d1900de1eb8895007a00dc3398d60807b0f5c44988950aba008c009803d1abe01ac71a80a7214900f60328177150d00de1eb8893112a15740118dcd055e37a4035829302ee075c543402d87ae434c81f402387ae224c44a839919f21f440b6923903de198a008cb9317822c9c5df8e8f16f5003e0d685f90dd9003600682ed0046212404b400d81323c3400688c7125d003604c8f0d22a224bc0068079001e0044011809701323c341b78f0f06b600dc50b8cd7007a00b43ea874b0ec629aa01bc36f1e1e026478685d90022003c006882f1b8632cc9da8831066a2852016c8a5080a214450740238022003c00688cd05da1b5c04a8023005a00dc31f83a70de6207c4f94037805a0264786836f1e1e1b5c04a835b0eae176446682ed118e3604432402d802200340078a57141e008c36b8095119a0bb41ff899d10a6441c04c8f0d06de3c3c1ad87570bb2231c4328a1719ae1f5c45089db005a1efc7fb402d80f20044006800f14ae283c01183f70cc21b5c04a88cd05da0ffc4ce87d713b61f5452e8dfd06de279c4298337013200dc8a68067250a4c1c8aa91db0ba240b437f864f072205c4076879723e20482011c011001a003c52b8a0f01323c341b78f0f0dae02541ad87570bb2233417688c710ca285c66b872d007a00dc82683a71542441c3018999004600b425e8086805b1cb44668099001a003c0088f0d06de3c3c36b809506b61d5c2ec82ed118e219450b8cd714ae283c8268aa1220e180c4cc8023074e00f401b802d010f4ed44d08a8e805b233417680991e1a0dbc78786d7012a0d6c3ab85d9118e) (ReplayFast.packedGroup 6 0x2e8c51a83ff1d690c661fc8ddb24f2262c4c7898d12ba320c4cd839b274e1a6c138832e807700ec01388571caa38cc918833d0e9a02945ea83ab17ae0c645f18699118a12841eb83e1172a2eac79c8a371a3e1dd43b98b471e3e3542306c6530c6d128601383ab067a215c72a87731e3e2efc3ba8b4717ae0c645f188c5007602945ea8e33246240546fd8bab0ca60d6c6e18a19142e257c66b8cdd1fb22e5218cc33d004e215c72a8e3324620c6446a8893112a33e438e92388633009c71983ab17ae0cf401d8bdb10ae395491883b707ae0f841f48c9d172a2eac67c88d106321f545d5877518ca23545a38555104e0ba4516884d16f90c6601383ab17ae38cc91883e11756234419e874d00762f6c42b8e5509422efc78f8775168e0d6c6e18a1f19061cdc42683188943009c42b8e550ee60cf21d5c027246234cc719433d804e215c72a8e330f8a0cf21a7c0c10d010cf61a78bab00762f6c01388571caa38cc91883ab1f261c8c5a387570d862f8c4bb8bd709422e541eb899f0ca631bc2ac8bd500d61a640bb816d130a0c4c6858b2907ee0d9c6788d97067912860138e3300762f6c5d5923110ae39547c98b4707561b0c4bb8be306b61d5c39281ef0e460e4c1ff84a1273e4de49b089dd092e14cc2c0808514a512865d5802717c6231c01d88571caa38cc918860d2476490451b84a11a3e3c7c432497791d6379c8d6889b0b463272361cc6918ca235464e85590aaa1cac0fa91ac8d030d9c18946239ff22262307c12f18be016c28c8a0d0f62085a306cbd700762f6c5ee87d71756009c4638e33246220b44178a6915ea2ac43298c6f17aa1a644518a3512ba257c50286330c6e144c0958087172a0ffc7968d3907361e4c1dd805b098f28343d8439980461eec8108399000e05e477040bb817601ea1d5c7d1036100ee01388571caa38cc91887630f8a24bc829803b11d6379c44d83e1193a0da669a91ac8077009c42b8e5524621d8c71987c50e4a07bc4978b470e46414c5eb834f17560d6c424884f10a22f8c5e98c2f12ee2df434f8a37131a03fc68f909b1a4617041b480cf040612c45df874b092e00ec3f9860f00f50da646887611f090d3e01388571caa48c480a8e32804f2f7c4218026867f1b0c6774027804e2f7a12dc58701d9009e013859f17aa2f6c1b48bdd04b622f446d88f311e22f8c5d58bd70d32382451b898d108e0cf65a38b7d0632436212dc02717b60da412d884716fa0c6419e921717c22f643b8887910820ce41bc8be324122eac20288c310e90cf612d8847004e0d3c19e83791ffe33b219ec25b108e0d3c0138bdb06322df44228bd3168e167c5ea8369149a2d8c3b887c5067a4eec42090811c3a31e41d5833e869f2eac4228bd304b6009c2cf8bd517b60da45be84c7149a2d8c3b893bb10820d3c202833f9b2e0cfa263cbab004e2d1c5be834317b60c644228bd30b3e2f541b48037172a34ac6ec898d146e210419fcbe324121aa4455425b908a0da45ee859f17aa175c5e98027168e2f6c12d8bbf0eb212f42ec884117c5096e013859f17aa2f6c30e86230c1a2f5c4238b291b562d1a013c59f17aa2f6c1b4802717b229341be8037108e2df43bf88e5108221e45f19209108a0eac6998bd31d262f5c4558a3701fe4a242498e5c804f211c3bc8e19242e0cfc3e288e5004e0c041c18fff144a3cca013c33f1c32485c47284c7108a1f145be87790b3e2f545d580270c3a16949bd882b04b60712013cb2917a623945eb91570d2e439c6ef8be3172a009c632433f9c322efc340921716fa2d8c594833f16522efc5be859f17aa2f6c420884517c62f4c35484bd26b610ec6b287c5075638745d546819c32485c3bc83871a821de44228bd30b3e2f545ed8e19242e12f44208be30d52175c43486210b8203fc51b89770f8a0c0479943699a26485c340836921da2eac8198b9517b22f8470c8b4710822114421884717c632fc5e9859f17b62df44618bd51386376a1b4cd1317b2485c77883689a1f07d4188436986d2344c5ec8d0f1fca485a6b0c3810621343e6898bd9242e1ecc68743699a262f6490b8d6103ea210c6768d13242e1a045ec8d6103ee01ac0f793c71ade210c2cf8bd517b607d45eb849700f602ec189833906d20c644228d809b570c645be83491b032df45948bd318f2362c2494d6f86fe43ca6b0cd1317b235663d98ea89a271a044728d13149a32747284d4d8d2e377a689c7bb073222440bc806b056e35647a147bda19a3c8a340c7bd11ca344c4208be31086167c5ea884517a61aa442386810f7a1f040348891191e224c6f383910f420edc9448b95075609a44e8895d0735344e34087bd108633b44728a4d0f8222446478559127d1a063de87c100d2019c6898a4d006e36ec3408b9517562f5c3be8841108a211c5f18dc116fa3854594862306fe350647288789a271ddc01d47bd97b21ef468984a10eee1c8a689cbd9242e1ef4687d3b7108633b2677c6c5001933b60258bbf168e167c5ea8bdb108221144238be317a62df418c84bd0d5235c482e8b291402280c1bf892b132635fc2e492890bae033c09381c321b22eaa672d0ab17ad332e5368d951fe132f63d987230e4a4d845198fe10b021e7234ec8cf0bca1a7204ec109021602740594c858fda1fbc0064095810602524a6cc851b31)) (q (ReplayFast.packedGroup 6 0x319465f91d3107a3dfc4554135978e026641e8b6080bb07f43b488e521ee167a008c1fd0efe1da43be86c311ca02644208f5300221a2465f8135096e1c7402e8a37131a39242f084e880bb239469b88ab111e1f5402e8e9c8e3b258c4bb41359a6e19f49368f6e8023234c38e80110d0628c44e08135177e2ca45a38d7117b504d69b3813520c1004638e80111fb63da204cc1fd0efa1da43bf86c30bae254c3138683002302640088ba8813302644e0871d115a20ec59448ada46635c47d088ad1681254e2eb86c30c261a2404c89c10132254c41e89508d1323943448d36938320f45ad44b7997e2e5c5f38b2b272e2d945d68b7f096e15a21b5cba716760dac5de4977967a2d945ad8b5d05a22c7a469cb67107e2f5238ed0d716c90f962078c74874b020c04087fc83ff2da45ae8d9116bd07f60ff83a519b62394469889518ae0f9486d90230f6a1b0c4208843108e211465f800721ee16dc30b86130c363d4c801888f146e26340fe871c83ff0e9447288d3112a315c86d87cd0d86211c00388430b6e185c2dd88710c3601247f9801703fd02ae055807a92c720f404c495396ba20f45ce495196ca2da474b8b5f1bbe2c7a0fec1fd107a2d945af8ce9163d24b641e8b649207109c23b48d3874a1f346f48006911f21044228e93108e210c455888f0fae2ed479e8c051b0e2fe2447cb89176e301c6c38bfa8d17103c90243a591ca22441d28685000d0e964728891112605e40358c9d19c2433415983a5099319f400343a591ca208c3ea8847108232fc42288430d864e641d2868b1d26185c43c8339095e22ac51b8a3d131a244c44784e303fa132441e8b1f16be2c4c5b2488fa4661c746398b3d107a2d3a38ecb5b107a2e121d2c84311ca43dc1d246c38f8a1dc4472836e85db0bb444846818c26001a043cf33010e1c92307c77313b917b65a987a7169d12862ae9027195d0eae3548f38873319f480e426b91de226a09bc39d07363bdc09b895112a60014135890287233adc79c433d96ca3a5c34f801916e90b4606c83491aea362c752421d81823c4a105c92d0c6d00ee0cf80ec800f00ec41d8831000e304c5ec8a4d26ba23941058c03043a1df44228dc11d360b444698b3085a320ec4188c13108e2e1401b8b9d26ba2fdc07d849313ce03fc42082d1108628dc60b922b1b1d0b463da8dba843b087401d883b178e082c6018bd9149a20c46098037173a239442088451086211c43890db182e37043138c0f170a223c20783571b7623245d9421d807620ec1058c03178e17b45ec8a4d1062304c01b8b9d26ba211c4218b85181e21044228c1709a63704207932f06ae27544648c8317660094509420b97b234cc5264007807620dc4188007184e485c421877104160874478884526f6169430e938906f240a40e2421d841600ec41b92171062309c421859f17fe307460582d1259a087442290011c322fc459c8b5705eb03642498349041a2afa10ec03b106e20c4613884104390bc606c8abf0925087601d883717760b449668c0b0416485c4188c271086167c5ff8c1d0ee24b2c10e8d87146e38644c689dd257248a2168c03b106e20c44238c26841700ec41b8831184e210c60e8bcf041622f447888f311b6302c42392cb007620dc5dd8831184e4b34202884506ae2fc2105c03b106e2f3c90b8831184e210c60e859f0ee2211c966820b167238645ab8d71108a2fc2105c84527122fc44208e191d264ebc25e8b5725222752003c007007620fc4188b710ee223943e288911126082c8fe8ce084171f14472889311221dc4105868307b243341c8921c84171f1447287711bc62522043c2d905620c0a011c20b05d60b42003c7c5000e1dc47758722800f1f1401d8831000e008c43b8c1a80471cb401d8831067a07bc0fa8b55000e0bc46109015177234cc6048acd150a2c440ee87c50e461d34052877317fa0bd45e6808711aa31a401183b7174621349998b8b13160fe418c895d02660e72043c03b10622ee461492e7010d0bc680a803b106234cc60483991e6e22f446a8763014a1dcc5618c2918362ff417a8bcd0a220eac34c85ed0c66277c07f8d7f1e01001e19e81f703ea00ec418871f000e306c17887e90d010bc601d88310f8a40540fb871f0d8630a40fa8b55177234cc610896310a22e2c90182f118de49042a9884f12b6191c3f98acb09410bc61a1803b106230245668a8516222ff417a86991b0e28dc51a898d12be42f469183230c6618dc10481850142146428b8c4a800f00ec41887c5202a0cf40fb871f0d8630a400388bd03ea2d545dc8d33181207bc0ee872d07561c740438c6f10a6267c1784087807620c461087d718122b345428b11107620dc5fe82f50d32382451a895d12be18cc31b85130a32145c095808717460ffc69c813302620e6c58183bb03a6183a4b1c54d2422121c4b185388e3b1c7c0fb81f50f8a1a043f6871d273e3f849b0471d87ae267c98783af0ab23162340d0150f8a3904622879b2482346c6378fe1010a166c250c30310490eae3968c2917722e2c901820d0686348c43a898d0fae28dc6108d8717fa4f3c4e0433d867a1f143b98724867b1f1453b92110e4a00ec41887c514ee3bac00388d5185222f46f98c1b202a2ee46998c09159a2a1458880a515862ff417a862318421a641db83d71c12) (ReplayFast.packedGroup 6 0x36ee4228bec9b6f21ec4168841263d284e41a8a129b6b23dc18085a51e311e9e6d887a69b2316746c84db190f620b4421931e884f1b142134dad8292313a35ec6bd0d8200326d5c7f301261d2a6c8c8e125d1363e003896312a5362e36586c7001930664118e4d0ff91e9e60787a7183136061f28cfb9b2e25c258dccab1439284e421800710f6138c3098025008e17b44238cad166a303c47987a5108a2fb46b88bcb0efa169430484850b0a2082271c85710f64c7c271837f216d271e30d800689c721ec98f800710f6186c42188471082309427188f1088e344c43c874d1635138e4228bed10862104915887b184a211c607861b1ade230450e8a37131a364c4e3802509c629641ab8bca938f21ec6568c0f19f617b4509820d1ffe348c5d947f191ee1fcc4e38d80884f109c3f84d8591ee1af43608d818fe6003417c88229adf35bc6014cfb99f6466a6b7c7a7180d357e30f900a97db2fb43d38be899f736046af8cfb2002211c6b74d81a16e36025e5cbcb0f4e2f1a6c0d18f16ae357c67d91f7195a0d2c98f90011adf063c0034421883e10840064d5f9ade2d5c6af8bba9adf17b441a8bb31abf0d6c1a1931f108e32b26a0cedb17d133ee67d8cad1abe2cd46a085ec9abf33ec6568b57167235061af8847263d33ee67d8b5706922ce267dc5ed06922cd659a87a7166132c647b90ed08ea11cc0e082ff00d52e7e19f88ba920706ec4814b9383d60c5a4f8c6e30dce151c4f84b7791d633ea5a0c76701491ab63568409114d236e3928a1503ee07bc5be41119086044400347778eee259a088c8471a822d746588b9f02222d045bb88451f6e2e5c5c9818f1ae22c8a088c11106fa35045ae4111908e32c45cf8fb71726044445e8845172e236c47988f1174e32fc1ab8b9a822332c47db8b93108e2ddc3bc8b9f10f221144208e190bae184c30d8b97174e2e6c5918049097a34ec0888b911aa3080c4f04d41802220e45d24d358cb234ae34b8d852155069e51881a72041344e30980252002012c2374cb1973a00446584cef91e221e2676d3612799339e079859e88f3070c1b684788ae315c416389248d4b10246f8402b8d4a00ac3734ce596e22e2c26f8bb899bb3ec450a4caf8c02418a63cc0291f2523fe00288ff1252450c73d4c6f9ede19f40618cdf19f229ac69f80b898b318542db8cdf01710c663ac8318821f0d6408745958d3e16525fdcab71bd92f8e8008f30972b16fc5ca46838bca1a0a1c8c8c90721138e22384e28d3b34ec34e4bdf91a23e1236cc31b0db1207e3ab881e95c7232466e4503828a385a0f0c84315c5054e35d8502817f00640f0407b817e01ea09fc13f00f504e609c807a828b051403d40b5816a01ea05cc0b900f502de05b807a8297052c03d40a7814e01ea04dc09b00f5005600a8152829f00540a740f5802a03d2009c013029d03e600980f892af2d5c4ab8bce97bb237c38646558caa4ea25eccbff18161a5c5f844a78d52129a5ebcdb118551b0e3618b5a977f302c5dd81ad16712ede9c98bba9757030c30d8120972b4a3494785c3147e03645934b7d8cfe315255bcab7164a2d0c1a48b7896a707bc0ed4b4798562e945c68bf116ae0b4459c4b29a4c249120a0c14100f502ee48780bb06252c863a588549607006489c8b87249129de30c9062805b05dc6f48673017e0aac0164a698a8a414231ac0c30cea16da237c845070a070c9bf8ee71fd9063e062837f00963eac0c788451dc612947d6936f0629063e31a837f0c3636d40c7846f224603e2529c0c523b9293651a88a6946322543438d5e944b42b42d985b7227a127c34649dd8032167c4ee804b1ea63eac30d930113cf03147e349dd802200646158e192349270e00891ba91cb1cb400c922b002223948dd49c18022469a4bbc9771809258e3bf80070c2623c443c8007070e0df44b149779dda30324b1c9e9266219a4793913c92a71dfc1c1802511e60c0430b87f5010a3772496c1ab0dd5239600c88430022234a079c37d0c36031482791e101e60c52469d1e9106a48aa456c7f30e95223e008918e829b05345908b5b06a22de2361cb5f080a2dd20a3cb831fbe2dfa064c1470ca24754064450d8b3614320a3c0150106051a344c47b08e606446e743eb82ea0adc18783ea8d071bac6d68d7485c343246f487d1204907f61708232829b4e049b88b5e826b1a6470440998a2e4312008c8470021017625e934480231c7434181fd0efe1b0c3be804b01322114771801100ba239409a884123a61aa40a646838e3a1a240df805d03fa1df43bf8bbf17aa2d1c5be8bab19ce12f482e927914022e54495868319c91c7667a80068d1306fc0fe876917b61df43618c0f01321dfc02588451dc642ca04cc09911ca12de871800681331a240fe876921661a244e081fd0d121dfc25b81fd0efa1a2404c88450e3a2c7c41dcd7116c91c7641e868983fa1df43b4877f0d862d3c5e38c0f170a2cc44228d7117d106fe2d48006826b2fa441e90e316c9004642281fd0efa1b0c09a80070d1207f43b4877f0d8600445a78b9d17d22e145d9934b181d004649681fd0ed21b0c91989c111ca1b0c0fe877f0ed21df4025805d0022001c30d8689037e12f482e84b7907a2cf20a6c14d16cd06fe6418a391406264c500892b097a2b6c2e48ba1019e19f40df8e9d19b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229c0c1810f1ec2285c62d8a1f1a0201043b0805900ae0bbc6248925121201cc09189d3048e25844e489b512d2073c39985650042086c24783e5098905863b08865143e3404020841307fe104479082ef12c2274c12381cf105e00820afc15f02c2042a774cb6510a62d6a773c01710093b8633988989d6f0adc0ba806a9d6b07a40f9806b028247ea73bc7ef0f3a09ec8a649fd880a180a450d2190fc6101c4fe461d8c3a10d22aac355010a3f8227bc4f70241142e73b89c11f6e001a1b5c4b10a15000e1bf859f114203140018fac806f2cec5f98b8f177a3034749869d06d600dc61545078aaa141a756c8d3000d39de7568b3b17a221145ac8843183e1d644238e769d5b001c423818f1cb93aa600890ca9d2f03145bc4e8f835a0d640844e7b817216da73bcbf30bd22fcc5c780d9097a08342e24a0f8376283a72ecb751cab00447cc48058f3a1e842c085328b0b3dac2cf41c5875a10ac214800c823b01a42ae91ac822f001c0e2861d0efa23c443c85a5023a16e408b8f9e823b23c43be88451086071430e88790b4a210424a849f0b0a182408b811d13d243f43878805010a020436d4805a1f215ec29993750ffa201415487a08b0b3e6c042858521f107162d288f10efa18740238843108a0712728c89d06362d7c5b68b6516ce1b0c59e88c30c06365c6394e338ab6327206bc0d701a6312a717c08523d50dae59d85e506d538a62c1874a9c3b033c09580aa9c2b4d9457146a58d4a32ac8364e0f9eea292a706c61b235e02e40904e0781b237c62f488cc9bdb1fa43ce42598e26215c73b874f04b2307a63ecc7d2272192c327857f001931f60a48c7c9bbb17a46bf4dcd9e4e17425bcc31503ee340c1894b03905a20bc4198bbb176636dc5af46ff8d2e1a7c37f4a098d4e1aac49441e183c2211c5bc41e18636078451b8a09108a2eb20f0c01100322ef42cf8ddd117a479c4228f470d6e0782504c019177a167c07f8a0926622ec434f8b0312222c942f28d74941303fc00c8bbd0b3e2824334867317622eec34f8b0309464352581c31b0b3e2ed45d48d9d164a339c0c74a0981fe2ed400c8bbd0b3e4bb45928a090d2a1a7c5d88b03175212f46f74b0391e23d1a504c0ff1606364c4c6831b00322ef459280d91b3a2ea424f8617092a01ac2db807b141207ac5c88dcd07ca39e4188902f156e080c15980cd04bd367625e85e91d012c0e00c8bbd018e19d42db89e90bae186c30b8bb1164a4d0c5d44a09863600645de8a09206636740a18b03075d28262ad854d1bda40dc5044d9d863640cc0358faf21ba09f45928b43156e33ac06c8d9c9bdb127c2528ba922762eca6f3c4bd1751373e9838f151b9d37768af8ad7114e4f141fb93071b9f14a43db86710c9e25cc0a54dcd86720dfc1f28b249b6f36dc5b5cde907ce2daa6dbcdb71b7733e406383e9203d36de6db8db10e520c3c44c4db78b7636c6252924096d737a40fb8b6b062d32b624e872896d737a40fb868719f216c4394462385c22dac6f48673111207dc311872896d71f144cf49519b6e36c46a08b7116b6001c3a28b6b16ea2dcc5b888d50f8a0b845318b5d25ca212c4a84c2591aa34725b5c0071b6e2d9c6d88b73195a35045b88b1f16b62d7c7df8b3d184a2dac7bf8b7716d136de6d88b73195a35045b88b5b16be3efc59e8019014a2dd46128f7f0faa1ed43a292f1275936c66a091b8995b32b46a08b71163e2d7c5ad884f16ca17ac06c884916ea1b0c46388cc96d72d7c4638b3d0bf620c46c38b63146e347c8c8882f16d635be3e28f1a995b35045b88b1f16b62d7c7df8b3d16ce00645ba88c7195a17ac69d8b691ade264c511882f1062370c5b58b631eca2d826b7cb5b163e00645ba8b1316bd3506003884316da00448c78fb7108a20ea612cb1f113a1b0c5af8b5b118e30945b688a5146e263463a8cad909e2d92612c20d10e92fb6035908f0e0e154c2d9483b96b62d8458f883b16792f2e0dd800c966b20d452ccc0f24562f1c60b8d411805233e478861310f121f641a8b84801321ec416931f119e21ec416931f108a21ec416931f108200244788d6f10fa4b4c6128b3517d9002643d882d263e00245e58841184a03ec43e92d31b621e944228a5917da35bc59ac8471a7632b252cc77d0b4a187441588791dd20712522c6ab01ae170a4f3c37b13cd284e2048e2e8a0b132c282400990f600248cd42cd8e720b3439a47a786ce3eb2004c0091b7517b603385a30ab23e42271c0cd26610026270887d25a61e9c43d84bd108e32b40048a450032309452c8a13146e364c82e85ed12c635bc69d88e5166a44ec2714a1390fa4b4c43d8019184a230c6d8859f112e229c6b78695266219a47ac8646801321ec4238cad0f4e00242f68d71119f2cd441a84e2801300246b7887b108e32b43d384bd088e2cd46f780ff146e36dc43e92d314b2230c301400990f6211c65687a7097a21f496985e1119e284c00480ff146e15a46dbc8411849284e34f86971d5921f685b800710f620b498f837910fa2f2c469c6171ffd21f643d882d263e001c4228bed09c2370459a85e910f620b498f8a1310fa36c46db80ff146e210461288d311453706423843d0efe063a6dbc87b105a4c7c4228bed142628fc3d34a1390f620b498f8db7142635ba6dbc87b105a4c7c6db8c250d3e) (q (ReplayFast.packedGroup 6 0x40c06c8e688c3b24bc58889c306e22bf42cf8b0d162a3f8c0798b7d15f2249c0478add160218742f28e9f13d6335c50e87d512a62bb469d8e6886e303cc5be8af9124e24bc588808d01220dc4580861d0d0639a21b8c92f16221a041b845df925e2c440478ad915b90dc64978b110bbe023c56e837115ea2b66467837d161d177e4978b11011e1dfc56e4371925e2c440478add0bbe2b941b88cee8bbf03cc5be8af90bbe24bc58888411632249c06c883f119a2b84202843515d903ce56c80f315ea2c3441b8b1481e724bc588861b011e2b745868c5511e203cc5874c55925e2c4430d808f270e2b725bec92f108a2c42493c92f162239744978b1116fa2c04460892696fb24bc588808f15ba3964576877f0706233c0034b0f95c22c3c586c92f1ca92c163e28ce107312ba633d8f7c9503185463749e196d616ec2528c9d062d24be0478add10662b84416882f162a24bc58248b9827e01aa3bcc61521fa030c535461d8d2e1a7c7f1445586ca1dec84f42438eea345211fc0c51b7a07c487e408f847e2c44047835b15da20c457a882d19ea2c52047c23f162233f430e8ae11a6a1874570824300da01bc0278071009a01444e18a7d047e2c443ab88c5011e340450f882f10ca001c58285d70bee2dac77d408f848608fc58888c50c3a2b84036806f009e01c40268051138629f43ab808f0116091c650820d03ba2b943bc8aed117211541eb89a315d2335c1ff882f15c6331c5828afd18962c3245cc06d00de013c038804d00a2270c53e808f011608fc5888757048e08345728ca103ba090c462808d06220c5c1b380ad15b217ec69888648ef30f846ae461d847e2df2121c23f1622352458c8243162a12de46a84b68487315411fce5d13c208fc5768237108e2b9430e8af10096090c2eb8779108a11bc57c85e915b1090e036806f009e01c40268051138629f411f8aed108e2b9430e8af1041a22e4036806f009e01c40268051138629f43ac808f01160244420884516322be498d8733137e2c3446e8d5903ba090a30ec08d01221df430e9001108a21045808ad915f22c6434f88c10d0508fe11f83431cd108fe72c823f2606211c5728405124d08fe72c806d00de013c038804d00a2270c53e808f0116269c4d1805519ae3a9c3a98b0510822c64540884703ba2b94106823e950301b4037804f00e2013402889c314fa356454088471a8a2b92753c05500da01bc0278071009a01444e18a7d011e022c123820d1cd3211c5724d4990662b824e1c04f00a201b40378071009a35249b489c3009e0144036806f00e201346a49369106a39726a4cd49000e20b44198adf162a2b843e28b6b248139760088b149173013c028806d00de01c402688b89cb3230c4934e5580222c426a4c843162111561db83e108aa2bb269acd331601342624f85bc99fb20b458a4c55905a2c425bec83316212c3e41c8b1493c320e457049dd8f6637b24e1c82f162122e641a93688ef32c042f0884515f1015e1f780568dcb0a041d9450b86ea3342260c7b30982259a257c06b211e348201bc037000d0e1e3918725094a07a40f98b7d00d500de01b850b1386305c3bc84af119d07960f481f318a900de003850b13c200446158037256a03ce1c380c51f5a413c079803f8b721b947694037807e142c4f08025177a00446158c0d16763974421837d108a211c01b8bf3171e27747538a25262a2e9a01fc03f03ca00fc45c80110a16278461583870b6e16e42ac868f0dca20e41898b749173004461581e5018a4ad20f2c01118564ad401bc50b13c200944228847006d00fe28589e103ca16dc45c92c10a5239545ba80c700d6210c1be8847007e10b245cc1e513c216dc2858011185620e45ba80c72126373c98488b92299057e0af8b0e93c3210c00386170c3601242858cfd07060c044f0895305c61fd267ece5d002230ac285877f19fa4ddc8d24cfd8a16001c30b861b06fa30342eb85a919fa2f447548b3b177a06b460f8d3513ba3002636c96f0f924a7a399c7590e65312e3d993cc94631e9439246558d3619548fc8c1288f323dc23c47f78ff20cfc3fb800d0e4a28c43944be3959a2a1462546d791be22ec36b8d910b3a0bfc232908f0e19109e21387f09463237c0dd90750032202c40489030e1a1c3c2d5908893831dd482049b58afe3f84394492790822c62399c4bd0fae3e92348c0191571125e03480650d21099e24b8e6883cb006439989c0807f0064008850b0c2e00948658bbd181a0bf4615877f171e21145f98be31676179406c83451d4e06b45d3909316ea249c1fb8f971e4e16e424a814b03ca4b641338203007e3524192442d8efe03cc024842c895f142c1be84ae92d3052c1d94733803228c44b489b50e6630aa4b4c019014a25a428549b590f60064518918b0032142c4da859e9463210c3998019231526d685686751cb125a63bc80a492c316c42d58b788e6719cc003469b8ec6029232ac76d0149141e30091231e9616e4555804700f601ac26585068acb3ad49e644c592b603b432344c18eca029210dcb6b20f5073e2518b6b030716ec0638cf91a12226a0b0c69b0ca9057e0af90c11461057e6368890821f05e40ba84c10a6202aa02cc6690292015e35d864a80431d844328a231226285c66b8a1f1a020104696815f1366016402b8161114a) (ReplayFast.packedGroup 6 0x54e00b8ff2828f211c4228153028e2e0c0038841006e2dfc79e8fb716f617843368b890f6606c47f587ed17021e6c6bf86590a2241cc4e841b1908e19b45c487b3278e001c7db8b7b0ee2054c5c1884516fe3cf442080371d7a1a0c3408e190c4206c406386751fba46b443485b68d0717845c08a271afe1f5458d4681908e43a22b2c56503e607a4072864500d602f4055466d908e054c5c1884516fe001c7db8b7b1e7a210401b87d71db61d6459f8e1921d1054e423866d21d1015e4228843100a1e7430e8c8500ae34fc0a9437f908e210c1bf8c848cdb211c00386130e7621f4310c7710be725bc50a45d19082211c19d91c7075915ee2239001022d125e3ac8a6c823b00dc65f846f21d2047441c8b6088df20e459e411d823a0dce41c8b6c823b1d641068dd110ea12f43b7407791e21dc41c4837f108a210408e857b0db601da08ec70302e60474523806a80ef23c43b8838906fe21e4008857b0e1e003440182df0e461c941b9849700ee346a1b9c841006e174407d8339108a1f5484782b719d60dcc5ab8b8d183a4bdc6e94373867220e4728837286ff188402588f1108a004442087d501060e940dc837f0be60ce4437846f0e1e1c2c401861d111e35643918a331fc21e8230ec669017d17465b08839179d11be42a8621009611bc0dc80370d2a1aec0cf819d033204842e88cbf022222ac51b898d1b2629442748cbd246644ec99645f3837223c431081270be621e21bfc1b911e218841bf9389024e17ce404819d0e1d17261e584ba8b8f175c617904f153916667828ec9169d13b61068b5688e3423c7d943718d520b420e7c011171904ee1e58e428273001c30c80c5232a43b424f85b8820710641d682d308e103ce0e18d5e806b3b74387402f82762b340178598806702f409c817a805f00bc554800701e62b140818033006a3d444768adf0ec633840c1d39911360bfc6f440358f8a040a019c103005e2aa400388ef0cfa32d4081800701e62b140178aa915be3382018c0c719b500be09d8acd0b32001c01a813b159a073c551834701e62b14019802f006220bc5608d8d066a077455687611a5100d6003837115a22a6c01a8a9702762b340e78aa3068e03cc5628033005e00c4419882f064a2a7c56089910bea07d46968107015a278201ac13b159a16640c18ad500322ae42768a9f02762b340e78aa3068e001c0198031006a23d48938abd156a2afc8964183800e13b454f80c5039e2a8c09d8acd006600c4202906f132226344958a370b8e2af46c38ab906e22b44893891f156a175c0c1437182760dc22e3c13b000e13b454f80c506f6185447a8b792335167e1eb87a689db04ec2cf41cf81e6214456241038276040c5664183806200d42e3851b0d3e1a4456a413b81e6210c56240f3827617240798ab5005e00d45668007105a20cc4178ad1153e2b045b581cf22522ab454b87550bfa461c50089b309da12340c145c982762b342e488ed0b31177e1ba8d0f0bbb1dd40fa83df192d17262e48a9f02762b342ee8ad1105e2b042ef874d0eaa1d5c5568a9b0f8a07d477e80068bbf2aa409d8acd0bbe2a8c1a38033006200d46d787388bbf03cc4298ab48bbb04ec1b845c98276167e4198acc827703cc4228ab481e703cc09d884115a903ce566859901e61d3c5608755155a04ec56a88d520e1130677e81f31bd104ee079813b157200cc01880350d5217244ea8c830e7a2b242608acd0eaa1d3c5568ac10a3b1ecc275c9ff000d13060088ad1106a04ec55c8031006a1aa42e489d51906004456880330e7a2b240798ac10f66001c41c8777153e2ab49db8759153503ce09d8ab9006600c401a80f3159a13047d485c889831aa4420803681e720c45588fd70bce2ab408185d701e6418a09dc13b159a13ac55e85e31fae04ec56684eb157a178c00c8ad5006a00c434f85c7105e2b0401989d519061cf45648755155a130400344eb82762b34275851d0b3320b456844eb89d6175c7eb44eb82762b342758ad10a3a166455685e71fad166609d8acd09d62b4428e866d006600d447585a521ee1c1c39c8ab10d2a28042ee85859256170228ec74f13622b02275c13b06e320b4566413b81e61cb41b8813a890b167c30988e70b090dc62cf866900222b441b8926310722a7a1b8c59f108e2a8c467833913d202b42df8033005e00c454b833d254a2ab219ec8f10b3e19a44f486130b4a33042cc816f090a3e4209dc72d0b3e006456a80f3006600d455e869f027627544ec80ff1906264c51b873d15920044568833d11822a5c02985e507ee0dc44238aa286e3006456a8033006200d47128e79153e373c088433d8c36211c5519081112e2aa209dc01915aa2af434f8031006a1722079c0f3159a04ec5608011106a2b4209dc0f30ee22b32079c74d006600c401a85c501e6040e4178ac081e7179c3b98aac81230504055408fa4262f042f98bd2811b0cf45b4408b85120a040a2813b0a4e01aa038c0810106071419d406f91da3a64003406d822201b451b898d10722ca2036cc4d028e228a028c9c50a39013e34b85e51c4901360478add125e2c444e1837115fa167c30e804d15e21e0c2ef404d86e22bf44978b111386167c30e9331091a27a405680f316fa2be4036806f009e01c4026805114fa022c0468091097a17a427589bf1262))) (q (ReplayFast.packedGroup 6 0x22f44228843017e21044238fb700f23aa43b8843d010e21c401d85bb227a1294702811d12de325c03582b1273104760b58143027a391c23d82d7088100ee04388710006210403c8771108a210c05f8ea9087a22f42d7872327061c9c3e3896f023a3adc346816f095a3eec01d8474810f000c42080790ee2211442180bf1d5210f445e85b30b6e21e489e83791e4d01e64228843017e27a499886131e5e44f4043816912dd000e4228843017e210442380030c3a27a4998861300f244f49498149029a00f415d82b9055e0eb40f08f2f19be350c053914903b507869988485006e258c0fe92d90296487c24a919d0d2a21cc20c8c63106a470a0a6c845108602fc00193310c3a01e489e861313d212144208037108e138c6a1808712c6045c7ac88730c8e470c34a883518c5021e0b48cdf14d634fc05340798006015e4228843017e184c998861d00f21ecc7978cdf094a35641c388db1466015a03cc845108602fc3098079088e1dfc467833d06fa29ca03cc845108602fc309933100f218d42bd837f226901e64228843017e4cc430e92971f36184c023860914e63d6439d895b00db321473540039086211403681ed017e3edc30b814d03fe01e47228843108a01b404381ed03c2210405f8fb70006185c0a681ff00f2211c6fb82d9036107860a981e085b3051c4218845108200dc05f806d1f6e021c0f680030c2e05340ff8079108e37dc69d92be836320d459840798ce6490403c891e810f211442180bf00da021c0d842d59f6e463a0ffc6711a41021e4218845017e01b430b8086829b211442180bf00da185c0f6808700da210c0f68003108a02fc7db814d0012185c5128011028e210401b884703fe194c16a837d21260ccc1db88871452335c8af84cf11ca459216acab705aa28dc4c688351c8a2ecc6bd8b3085ab457c8b2915902a6255444b92ce83ff211442180bf0c2e289403485b30b6e44f424a9293014e40cc13e81eb0ba107b64228843017e01b40d8cfb7111d054e5d886ff1759053603681258022211442180bf0c2e3edc420884701cb30548b480031bee021e1bc8ffe80db054c04387c902a63e04072808702a64f340f9804b03da0ac40fb806900da211442180bf108e4ecc24e85ab0b620494055939910d6053470d80c901ed053642288471cce10f47b1412581ca211442180bf0b6216ac0a9849d2766021c9e681f3009607b415881f700d200444208847228e0fbc0a68e0d070a04920a6d39911e637dc41c8d4081cb021c0a993cd03da0ac40368845108602fc07293b3227a127405385b710d23cca043c06d02a6211442180bf1082211c856814d279a03949d9913d094a1274035868d0282050c09e85b703d221a443882d9010e1104723414d82a601b408e8845108602fc8568011036244f4252849d0e4200f4035886910e2186c0a08143029a3224262414d828e210401b8111081e211c4228843010a3e341478e4703b637dc0a6820310724c8c43a41b182a601b408e8845108602fc8568011108200dc42385bb0b6621a443688710c361c9c2568f270d2a2b2c3278fbb001a154429a819f03263adc00b8da308ea32fc886924d029a0f0451e8839122607fa08ec845108602fc856811d0362193c89e85511e3906c64228843017e42b401e886d10e2243c0d885430b764f4c05384c51cc6191a0d8c4a50e4240ba08ec845108602fc9e681ef01ca4ecc89e849d02822852072c97b0e4501b60a98845108602fc3d993cd023a42b44b982cb098a14a4035806d018e07bc048814101ca47ea036c845108602fc0a987b3023a42b416584c50a5225cc9e6856500d621044238a3303f21e740d8806d05aa3212036c0370faa012c07680e5032600445d5806d10762db20d8d309028600ec737411d82a6211442180bf0f664f340a38841108e07cc0fb82b1055607b415b879d0f42318477087d51d8e25a43808eff08de20e408e834316bd054e4228843017e211c008838302a61fb426e81b100d21ee42d3842d098a136c3d0927526c20b6c15682a90d06012c8c78ee3062e40ec524807a8d071dfc415886b04bd1a061e9918e8cbf365489d442d8706054c3cc8f590a621fb40d880690b4e1ee43f78011108a210c05f865f0b72463c4228843017e211c03d81eb03b608cc1be842c8cbf21a4436887110560ac41598311231d06c61c18153190a1f540088845108602fc0a38841006e211c856895b0a523d643cc81b100d60b542a180c322a61a54088806d159e2d945b08b6d0d2228da0a9c383108a210c05f865f0d0242b434184c50c8e1e6c376815313e91a0e1c18681229a211442180bf00223d6486746818f72290c3ce8ec70552209c43388248cbf211442180bf0d722974545914d0286193c63e817503610e0e00886810706197a340c845002239121c1c011028e210401b884510861a7c1c18c1d182a2f3c8f48c2325ee17843a88c8d1ace0c7c36a4383908200dc34f88430022211405f8147108e0e0c43981cf22be28dc07f868119ce463a340c7030bc21a043414703975234ec59346919b2603fc6ce913b16611a0e599875116611a0634f8d3b1d02379c5da43839082210c4228b34839f1dfc0128d8f07060c0421e87f5009229920a3c847039e211c0a3887c8cdb254c012838306021fbc30b87f4836316ec2db86171eb1) (q (ReplayFast.packedGroup 6 0x14447358fdd000d04ee47983791082000c422804d1d26051c01b8adb06ae27441fb840f12be0444627813b19a20f2c0958e47075a18f40eb82ab051a1444735415f9082000c0088845009a3a4c0a3803710862dcc5b48b6d236619640af8b6115b60d5c4e880ff081e257c51b81110c6604d450e8fd90a222dbc3ea83cf1cd5057e32c84e120022c7c06c84930bca274407f83f5119a130c4af89ef0fc610540f6863315ce273473241259c922f9a08bc9db17d5039656d8b60817f0f1494a4087810e1a146f48ce10fa2224a043d11b112101de14d82ee809b0134003405783fe0532026c003108e210c30988f1009a3edc3b88057017e021c2238c6d0ef21c8c3928d3f093a0ac405c882300ee16da043c0bf010e015c0268771119e0ce47db88f10022184c0018147108200dc4228847108601241c483870f6625bc33f85b703ca05d40b787111f82167440b86950db6098471f8203197e0c848ff8991107224ac07240bf810e01347db80110c26051c42288471a26009405f803b80762d5a072cb6516ce2c7c6ee8b60817f184c01288471a26021c02b804d1f6e211441c883a810f015c008884306e6307202bc04d0c261cec310404d91e200440018147108200dc42288471086223c1d3808700ae30745f58bf9166603640268117176a47345e488c31be10136421888f010e015c5a8814711e20e9c5998349108a2fac06c800317f2184c4208037086a01343be8ac7179202b42f480411ee6292a02bc88f010e00443098057086a1df405f8bc7106a2f3a05fc88f010e015c05f8613086a1d3447883a7002221140728e44809b184c39d88f10006210442290ed07ba2ba45f6804d037611ac82586da81cb051c6ff84bd041a03642f485c4817f223c0438011169e20d45ab40878efe0df4467405791e2223c1d380110006051c4208037108a045c02b8b4316922d2c5ab8b45163a10144618e0680af045c478888f074e051c422805717d22cc46b88bc680af210c08b884711e2223c1d38011108a20d45db404da11e025c035403b97e22f3c6b88b38800700ec02b8003117a211442180bf0076057c42080371d5219b403c804d0c360e1421e90010c6a012c99a8e3b1cee033400685b3036e472c78590ac80f32d5c4608b4c809b210c42280bf000621047548037009a23045978079178a3edc30b8fff18060de481e4079828e21145f388431ae23012026c841000622f44228843017e00ec0af8147183a2fc48b38b39041a04945e787591b3a275464186c88077000c4228843017e051c4208037108e004401d861d1d520134012807917e2302c8b38b57038e2ce42f280871f6e0392043cc1d179e1d6404341c7804a211c21e90010ee2063c8b5407980062104421884500761874754804d004a02fc0a38037108e23045f38b4d213a01e45018993038e227c1938b2f087a40043a6877114b2370481e432781b20d2419341c780f2320c51c8843108a00ec30e8003108200dc4608c0712ee301405f90ad1d520bfc3388cb3117a051c455868b07ee04448168149079a071a03cc003108200dc4608843108a00ec30e8ea9009a00945a68c05017e211c2558e7d0ea62f147db8c02809b000c4208843108a00ec30e80bf215a3aa417f8671117a21b4438861b0c2e4e6481386888077004400188bd108a210c05f8841006e211c01d8079219627a4998861312c64a4c89e811702923d6443986470d2a1adc006918f260217b43468279206633ac02688ab146e364c8d4921a809b47a446191f2805f01345f14021805e013401045d1805e013450440d7805e013406b4597805e01344f8457b805e013447f4099809a00bc04c4571809a00bc2b84565809a314209bc02f009a04da197c02f009a0cba18cc02f009a0c62290c04d005e245210cc02f009a0862271c02f009a29d20abc02f009a055a262c04d19a912b60268b0885df00bc1774485805e0134982446f809a00bc3594123809a00bc091440b809a102a220c02f009a317a216c02f009a3fea1f7c02f009a1f921e4c04d07910f06017804d1a2d0e0e0179012854f013401782a6835f00bc0d7437f809a00bc4cd4005805e001219ec02f11f50b66017804d18910b5e017804d125107fe026802f124907b6017804d121101ce017804d00e50786026892080b7013402d41cf809a24720c9c04d123505360268918823b00bc0268d38820701346404079800622f44228843017e01e42d985b7227a040c066887906f20e147934103908a210c05f80790b6616dc949913d0076004401e82b9234101e601d8011000622f44228843017e2104309886d10e2185c03c85bb02063eec325864f159603b40c9819f1d8e1ff423a882102ea0aec9e84103908a210c05f8003117a004401d861310da185c42080790b76186c43888471c0a0474793814d039e05241e58103001a11ec17f806b0a42165c2af41cf908a210c05f8003117a004401d861310da185c42080790b7649c48da8ec7074a20820a6c845108602fc30d8003117a004401d861310da185c03c85bb1e4e21c40a68069057240ba0a6c845108602fc30d8003117a004401d86130c2e210442388711c0a04740e788730bae051c01b806b0aa2191c34a8b35010f30745f88bcf23d22ce406c8c8c80f33d64262895b0c8e15e412d8e4f10420ad498b403b8006) (ReplayFast.packedGroup 6 0x1372100c6450a4a0796819913883b317342e985f0836f2b7c03541b18e9a22c42cc419f803223e40cf8e2705be352a0cfc2f709f5046e2c3882480b3000c02c811b036242b4321819e836348fc34983d3001a4e140e2411b8236191c856819fa336067624e93831d421d04052411b80b2050c0018f570a56190c2928c89270a48fc81985bb075a10648cd8c5d27a62d046d44059800647ec32883d322723d5a001c08102920324001801700b2368c0cf864b0ce6043e00f919a80b3000c100853112b642b414084db05763f32001c0c90292006400180590c9647ec3398f950502106c340807080b3000c0cf819d0ace043c4ad40038006016203ac76b014901660418d5b033e159c4ad853500ce05241da850303b209a489e8e3f033a1b2c00c85bb0b6601643ea80751b72046c30c833709ae21540d8874a80eb03240a48d0b2335016600c805900ea052489e85bb0d96256c288819d033e1a540db81e51b5a342c062830b066e20b46fb41e58032016403a895b0a221a5406481e480eb22f49738075230107963a281b79852308448588a283631a543b68149227a0edc02c81b107a246120d8c03f0e9a16cc2eb801925ce06c45b886c31a322dd20d8c5b30bae16ec0568019036228dc0db88a71066480a0dbc833185106c63a689871a3e0c1c4328654819305240418003019206c47ca83b5215a47ec4ad819d021e14d4281855103ae4f32087c149075e3e542948e6f021e01aa0d8c1b10f6631844b98281215906c600b80030192052470b40c98292067c8fd80c903ca4e0c052819f029247ec06481e527062d042dc842b0836192c0d8819b03220164427857d14c206da0f2c149033e47ec0cd93b308ba12743d98d3f015506de2d5857d0c5103260a4842b0836067c32591fb036216b42d89383014a1d940648b4100960e2c8e540c9829247ec32585b1270616b433a8db901921cfc27e41b18ce249fc0fb90351b5216c45a0872682bf057c003418f8296193a0afc69b0b12222c0a3d0cd094a1c8a09dc0071dc2461208ac7af0f5a053203ecc0917de483434b801917f901e67968098809b2fbc5428b37153a035c03e403f86822d549ac8b8a80772cdc4278bef01b22c2c4c8892b0926292c604912b150d00960d581a52722053200fc007002200fc4218c1d009a302c00f8841006e0094865884717ae0d5c5e7803b05a900fe026803f000e00ec0af403f800e009401f803b022900fe00f88410022051c01b8843112e28dc07f8007007600fc41c8b6d21560b545b0403f8076000c41c8b66807700fc30d8011009a000c01d403f800e211c0268841004a21140088df7003e000c0a38079007e04ec0afc83916d104ee34e811590722d7a03cc847009a21040128845002237dc00f90cb028e00dc4218b2516662cbc20283570e063edc0d8403f860a007c0268841002200948658003028e00dc06c803f00f2045434e85e50a3603fc51b8594822b03645d88bc5080a37c203cc01f1082051c0268025006e3edc41a804f976634ec601403f97ea1a745d7401f809a210400880252196000c4228e93028e00dc5f38be5175a15a451d8dbf003e2cac51791570bf22f047db8e44803f21140088bf10006013441c8b6501f6001c00f803b9f5e031401f92ec804b00ec4228011004a2fc48008007107237045b2403b908a00940088bf1009e00ec30b88ca8077013c422802500762d94008804d0c4e3f743108e44809f23cc422802500762d941bc801110f21dc4722403b804a21140088904804b0044422804d028e210c03c8115027630746058025138e2ce40af92f7009200ec6a8804e804b004409d8079108a051c4218025179e057e0088305107e0b545f04025983a138441e8c151dca009401d413b907201e208ac0790006004441c8bfe80f300444208845000601347498147006e210c03c8bff16ce0de408a8fdd0c422fdc4698bf917ea2f0c6e085e1097a1d445968e811db627543ea8c8312a641745a54115800601e45ea8011106e2ffa03cc07902bd014602d805080f30de475688f306f221040018011108a01347498037108e210c09d818f118230745e78adb13aa03fc6418a3700f244ec4558c1507ee49843b883cb075e21e45638475022a381203cc841108a000c0268e931086004401b818f118230745e78adb13aa320c0a391e9036e01e43ac820d0d9106de421804d0cda001a0c7c01110822114001804d1d26051c01b8843181630145e284bd031e275464181b712ee07943368e1922da4db20f2cc05097a417403c41c7800a0b5a0dbc04d108630140088841006e211442383f31c3201e484e8ef2831f2f140db8c04827721040018845009a3a4c0a38037108604ec6028bc5031e228c51b80ff036f36743fd8dc1165d063e47983791082000c422804d1d26051c01b884710861f544bb818f01fe28dc57f88a7079629749e283f7158e0ebc23a816f0d1a029c2938e6a831f2f146028d9d0ff62cbc336818e827704ec4218011183a20d441b8c0f17b63f74310413b9082000c422804d1d26051c01b813b114628dc07f8adb09262c9c6e08006827723cc1bc884100060044422804d1d26051c01b88430faa04ec5e784610cb206dc4e889ed146a124c4b88053164e04441fb92d5079611d42068fbc836f19644208003108a0134749895f0c66)))) (q (q (ReplayFast.packedGroup 6 0x29e43a280751066215c00385190a2e144c6238cdb19ea34cc0aa92e7176649640db8c0318622b8c1dd819f119a28dc51a814d166226344ae834f01b62e140988441068e1b6410781fe83b7001c06291a30b760c5c8f08ff30572005c0fd40db829a0a9c1d1826f04e207fc06d833c836f20bc5ce8bb3118e3ce451a895f12ba496453c8075036e07661cd862f0239067e46280750a26145c4178b9d14f22ecc92c835d035a2b8c51b8a35147628f468f895d1b7e244c43286e70dd6113c229862f077615941d1897f139609bc0f187610b21024e03a862d105e024c0cf8c6509a5067e6998744812720bc3a2889907c2267c42b819f24b2024a0e3c6190b79067e03a882f0e8a22641f08bb3076e224445e899f173a29e42888c65182e3ce40db8a350c5e25744af839b04d204743d08c10815306b41ae894f139d024e632917c80eb20cc4178511000e01d404980a9003219cc77086471122193c1db8695117a04ac0cf8745182e267c1f081b7973a2ecc92c839d1d963ce20cfc0070ce6193c09586470d2a256c448818f033e12942af8fe924ce445c2bc8f270c0a03b20cfc01916ea001c3398891117a3b841db919f219a2d7c6498b5d033b0ffc766418f800e4904252811a8153024c03a8833105e14445b38bf70152046e0038b6b0b76031c50a872903ee0c3c035889b1032157a054c07510662d9c0498007105e2fdc5b58db0812701d4419882f000e024c0548b6717ee03365b58dba81931c842dd40a98f8a001c28886730c9e04ac323869512b60064417874514f2305c985888b0f9a1f2c6868cdb11d61ed425f8815007a1a345d98143180630442eb8b9d24b23ce451b8a35131a03fc68f895d074609a43c7826f04e202a45c28439068e348c84d820305ce362c0068be9063a158435080dd0902071a054c5d706260ce41b2886510a242c2049c007105e22f487b8f7880eb20bc41688570a22001c8c28c1517fe006404980c900ea40444b785430e761c8464d4075905a215c8c280c9105e30542888075012602a43d98c230f4a00648c580cd114a28dc51a8a3d01fe347c50289130f2609a4416800710ae46149808b39105e305405489a1179e17f436e87b3184600648c5896f0f921f1c06385430e763ed43908061174a0c547e1906d04de09b418b91ed067207fc1db8bbb1b8625f40f1844c819b1ecc6118511019a001a064c51100ea024c054882d105e30543d98c2310ae00648c59185000e465c06480cd8f1e25bc3e380c70a861c8454a8317174a0edc0b5839b0c92257434a8a4c8193215c00c918b232e20b460580a9105e30543d98c230f4a001c8c288a5146e28d451e8d1f140a244c3c9826912de1f243e380c70a863ed42db84a30e422e942eb8bcf062a0c5c8f68339076e2eec6e18aeb16ae36cc59c40a9905a20bc60a80070cea25ba049c0930c8e01d4416882f182a215c8c280070d2a024c05493cd03ea2d5c064811b018e033208dc8570032462c003882d105e30548c285b70b76175c25184a5179e01ac74190111776229c1ad899c819307bc003830d061216dc2dd84a3094a12740358141012205ec2e781130df218a2054c857105a20bc60a918500ca0332049c857105a20bc60a91850126001a03ac8570032462c416882f182a461400383f700ea02a4064925524c20d8c74180cd800e1a6c50a40c9800603242b3879f05960032054c0070c8e024e85681f7279901d600c882d105e305442b9185231625bc0038067018e150c3908a9523da4952030cbf10bfe302a02cc77b09820182005c7c70e55000e03a8003206612948cd400380b201d40c7913d0296000c18881d50199000e02c8075031e44f40a5819d033e002c04980a90286000c1b281b7075a214413e8283014a01ac181800d0ab6154c08d41b780b201d40c7913d029606740cf809306ca006400580a9054210a497786b70af223e442880a521f1033602c8075031e44f40a5819d033e002c04980a906260c4419b88510b5e07ac0f382a108524bbc0528303007a15e441240a9882e0d8c70983368127016403a818f227a052c0a18003012606dc0ec80cd237e0c5c18880850b0e160c2d780a90e96369422f84631c9d02a6054874325b200f2066c1d503d6075c03583ad0ab60a8420c80cd1c5200320ecc1e70a1506de0ce801910a9024e02c8075031e44f40a5819d0032050c0ec8283075a352c04280030126006442a91c703d601ac24f855b09ae06da0ecc0030032003421f833b0b0e160c709827d00d6156c42a81b7819a1d2a0cfc01925aa031498087a7062e2b2c0eb833a833b362c02c8075031e44f40a58283075a106436381c50d6a050c42791c7014a07ac0cf806a831f42b4338864107a6063a03ac059000606740db86b70d8e161c2bc857f03b201d485686710c82063e93f8a5b00f501d602c80190b76293c0c780c500ea142402381e706224a6c12a8b2083b300640db86b7230215fc363800300b206741e99033079642b484688f90b76293c0c783a9061e076c2bc8587010a0f1c727850904a643e20dbc003001a06dc97e85cd227216cc1e990ac836f000c006805900322b2c33485bb00f60a0c0db8b53233506de114822b10a9067600c85830ba6003426b90831595016600c800300b2466c24e85431cc600340ec8acb1eca0804245819d036e) (q (ReplayFast.packedGroup 6 0xc36416800700c216e2185c12f0131027e416882f00a23054003809f05df1844173409f905a20bc0288c15013e0b9e3b9820e85ab2ce42fd86f0841f418c003409f80a220b4107882f182a001c2518857230a027c165c2cb0b75061e0fa8b56813f01d43168051105a001c3008bd917e218642eb8c0b05aa083c4178c1510ae461428886530aba16b4813868f02aa05b40c39141208639fc04f4187905a302c4178c1510ae46140038bbf0cc227bc07f8317225a146c0f7829a813f20b40288b3917e220bc60a8857230a01d441980070b5245045ab9043171a115c06c89d113b203fc495895f1262264c4f78a210c6e0c8c7c583250dc621940c3823d0ac6041c16c809f1ea90b56107882d105e014460a80070946215c8c280750c5a217416a85bb0b72194c2ae90270c02184430c918124862f6434787b3228205b46118b570c0e146428b8ba5208620b459c8bf115122e3422b80d913a227644ae895f132618dc1918325026204cc1ca82050af50b568c280070597031c4b742b9818e30f4035429b8962033c75080aa841f20b40288007105e27fc60a409383ea1dec77e405181260144072c0070a220392049c0510f8a20cc00380931f8a2da2049c0511066215c28880070dba024c2f185f7041e46f455d8b6116d644a2107c0070bae20cc2518ef90b7237a45b5934f25ca2d9414d80b8812701444198511000e024c08d8b65041e18043b990628537132c750420f853620cc288807500a2046c107869911aa2dd2107c8330a220144049811b16c2083c14d88bd16ca0ae45b7879b0faa235447682cb0fd22dd45b688a30eaa23f215cc8330a220144049811b05362d9415c88ed10662dd45b088bd05960b544278b6c85ab1d5447e8e088597215c429864c8573235414dc0510f8a224c41980930a22014408d8b65000e0a6c2528ce116be23444488833000e3e8c5ae8051094a33841db8d1d16de194c4a4874d10a620cc5af8a5500ea2d6c61a83f910ca286468f895d06fe0a9e318839c8537001c448933b1bd1063e1f5872882370394003409380a21444003809301cb2dac0c780cd819a001a049c00719ea20cc02880750d2e024c07f8d1f041e0a6c5ba88c50a22001c2e084b11d42039444c8de902362db456d8b610ee6130459e8d6f2321046e41980071be6046c0f98f1b167903964198b75118a01d434b80510a22001c15382b9094a157c56f85a101ca2db215cc3b710662d7c5ba8a5500ea18b48668b5d1d120ffc51a895d12be0e741cd862f04d204744028b6e854f0edc5af8b7514aa001c3298685111a433468e8b5d1d122dbc1ff8a3512ba257c150c11d07350a6e419800718d231946f482b71be62db456d8b6105071dcc77e4255800e2364669889304031a14670411b90ae2194428864c8127001c049871d1605024e0288511000e08040498c9d094a1f3c08d4093840201d4049865311a2110c51b869700a220cc2888007041e31947448b75219a228c56f87d50f364c8a129c4a30c7e24fa114c56d0ad6367a107c7c500a10806049865300a206de3e28898812723444f789df00ea1a5c02888330a22001c31b86e70dc604ac0d181ad0b1614fc2b18093163e2dac0778c9d113233e4063817a81df12943e7855e812723444f786970dc6162c37381ab0346277c31b812b275620cc04980ef036e1f140038de9088628dc1008b75192643342528f448403001c6f48c64836f0edc52a829505760f64156819316ba0b641fd837f0f422dba077c83313de234437381a301262954371858b03564eac51b800701de0a543e8819305b20b3c6348b7481df37a40778cf900d6067e252855e81df030c0bd4093800e2dac10d80c5094a278464e81f7254501463a28007036e031441780930cfa300c38e8bb311a2083c61880750c5a3a6c5f48de9052a1a1464e865314f2448460b819f182203bc5ce8201072228dc51a853f0ac603fc4af85c11e5a120402841b7905e001c049867d18061c745d988d1041e01d43168e9b0e8a1a1464e8653036e27b44f5895f19ae448460b8fd915c62e72107c82f000e024c33e8c030e8a1a1464e8de90ca601d431685112242305c26988c50e3a2ecc0cf8c1101de2e7479c8a37147626346df81b7000e03145ce885323c20c5c99682ab192a303a0dbc1b7180503be4178c03118a083c0778e38833f20bc5d98c03118a0a543a28075000e145c289819f041e4b7c1678fd90d5a1e9c4af936916622acc4f682fa841f20bc6018745000e28d451d895f1b7e18dc095927f018a06de5988ab31b35067e03a8513105e2ecc53c882d173a06dc79c83bd146a053402d895f140a283431b811d0f62036e098842d0f25024e0038cf5105e08a45c2820f0e8a001c06d912916622ecc1ae809314f201d4419882d10ae336c3da89bd224205546088c0315664b9c60b8513035a067c202839320b6113c229822b853a0f22114c85301b5083e049820f0e8a01d4316882f112a235469984d2841f20bc4198c4681b71d1403a862d105e036c6998e9a81b7001c67a80db01261d141eb8895105e2fa400387cb19b623546998965018e305c54a820f1662013c5c2836520fa0cac81f420f83b61d1206dc745000e438c42b80db11aa45f206dc82f0126036c3da8c1084032e744538acf24b2333c5c240db913a20bc5ce8be90126) (ReplayFast.packedGroup 6 0x361c8c5837310922a0a1bcc857230a001c062882d105e305480386052252129424e8b790d1e0dec91c8173009607bc074812086e720b4316884b17b106064268180868303141b3860516f10606028882d013e2f3c0028c0b0bee055c03a81811776001c42b9185105e305412b8b5706b621945108dbf1a5a285c00d8cd70c5a20cc2d4918b1cc21ab41678ae311462e942b681ff12660d041b3800710a631ec56f8a828683302c59c8bbf00820bec04e430d86ca427a0c0c857230a20b45e78c0b0bee20bc60a862d000e110c1b18e83063a1294186904307962e945bc85bb0ca62b7c426918b1cc206040d7c8530c5106065e78c1d1b12001c07d912317e22a0c6658d2b06ae27443f1818112be3cb40d7431d870245c2186c82d18162f3c316882d10ae461400380c5105e30541b18e8312de2b7c3978c1d05aa285c42688530036398456d8bf082af0014028885723022134002885700a220b404f8bcf181617dc4178c1500ea18b40ab8b8d248646045e79185000e212c5f88bd9061a08d42dd868f15be30742ef84ed00b908d611a8006861b2fc45c6924323022f3c8c2806700ca31045ab9131167221246b88c1c85d7019403380070b7244c43144235894a43b49be806a82af20b40288b8d000a215c8c0809f179e20bc60a9185000e03140638b3912de1cbc4248b57183a35c4010c84b17e10016028882d013e2f3c4178c1510ae461403a80070042216c42e823516ae055c5c682eb094a127418680ad018a031c03d8b3900d60734020800517e2212c80890ed06390016416805116722e3406c8005020d0c7642b9185105a20bc60a81ef23160bfc4b791cf057a37cc611827d183a207c5d2430d861a4614003849d094a2e345ab8bcf1f662fc418e91ed21da07dc0f7919500d62ce40e0817b1ae204fc60e884923161aa45a3431d861a001c7d991852022498c4248bb6861b461400384a50b62423c36681f7152a47b48088df310963bfa175c23510ba216c36e882d105e014460a8857230a1444175831d03460c3218ec051105a215c8c28007171a2d5c04f8bcf068202b4062831d167100164a1800512810d0642b9185105a20bc60a8007211e07dc33d85b9212e1854195d1ed071d0bae4168051046a2d5c42e885b00a21b74175882d171a027c5e78857230a001c93185bb167202b418ec04101b2041c802894312820814002cc5b003600120abc85700a246144168021046a2d5c42d809f105e30542888007063a0cac1b18e8300d612940ab432b90ae0144010884d20210c9e00381a30b750c768c288bd179e001c034806503ee1f2452991711be62ce48088c1d00821ca4246831d064e209c97585b10b5e3e42193cbcf0b16167427889b700360a4c35f88bb0d2a2a0a149c43305250c7659c87d510962f3c5f892f7092e27e47954235905a20bc0288c1510ae461411a825786ca44ba11ac85700a24614416882f182a07d442d809f00ea001c5c680a3211e08fc59c8d4f094a01ac03f80c717760c5c7d98a95076e2fc45d283271bbe0fe44c586311d81028e032918503ea22f4003823f00921dd44b782fd1be634fc13082351045008636e8051105a027c5e7882f182a215c8c28007004207d418e84a5093a01fc5dd823f167201242fe835d10ca286450b895d18b6006c19580610e7629ac05182c1152a4bac80682030eea0982051c29500a220b442b9185000e01fc5dd882f182a07d4544807500f607340518b8d0682095c5a992d904d209fc5d28c2307f2146428984410745095e12b9052868340d4199900d04064b1a195c051105a215c8c2800700fe2eec59c835d013e01244178c1503ea0c9c05680c700f601ac0e6800501474a6c1b2821f258d00162df8051105a027c5e78b390bfa2a2403a8b8d08ae03643188f8b096a028c00285d0864f07d41608a95171a33a45d2431d80a220b442b9185105e30546a7802085d720b400380610b650086028882d105e305442b91850a22001c01081a305d61f2484785ba85d7001c4168857230a20bc60a85bb187a423a0abc7c70cf6055a0d1c007018e25bc39481f7211e01ac0abc5a30abd0086416805116ae027c5e7882f182a215c8c28511000e1234252849d02ae008405680c50b62031c2d7807b16721bc44b7806b142a07bc020835f143e285c5108df3132e335c6968c1d1da23cac08592f70b16068c42588530e22462c5618c9124b900860ab885700a24614416882f182a001c252848d013e012c5ab86dd179e2a2403a883305d62ce4378804106be287c50b8a21144634044cb801b12263b44795853f0ac6164c4e489cb139a24d418e8a9523da2e945dd8327052a1f240c98df3004230748c5884b25ed0c9e544800708e201ac5f88155148a016c0ff83fb04910c76416882f182a001c24e84a516ae2f3c42b9185106616a40ee81f703de255c4e9847100d6026c1618bf102aa02cc74281fe85d720b44178c1510ae4614003861505d607dc87e42eb905a2d5c42b9185000e294c54a831723da2e3485a8ba5076e2eec6e183f9142e288c62d8913128e3dc4227415790ae01448c2882d105e305400384a516ae1b7404f8bcf0bae218c2fe8b39209e3a5c0628c6d06ce0ddc8478b8d177607dc6f98a95062e30745d283b7245249e41fc8a2d131626342b582eb12ba269c1ce8157089d))) (q (q (ReplayFast.packedGroup 6 0x16ec77e8091a04e0c5a03ac051003e46e43a680070122042453b8074821303141bd81f5062901d6002801f179a01448dc8007012203143a68b550eb2306c56f905321fa01d489880f7109223e207bd1ad27321b4c2d34075800e02443a68005003e2f345aa805123721d6460d9053018a03dc87e8adf00d6012c5c587210f6601d42a191231842175c5fe8bef00fa146428b810917464b5463d8849246e0ce48c59203005e365c4534109800e46e4891807d17de03142dd81730a863a445fe8c09179a2e2c08483f905d62ee2084d1b9000e03145428109132226344958dbf06fe170443f84e6821300bc19c823b023e033c194402f86420c8c102820901ba037c01740f7979a2d543ac8c1b000e2b7c3a691b920a601ac0aa80c517162a143938df3152a0c5424e87a517460ce41bb8bb920ca48e41fc83bf02d603dc6049237209e175c302811317de01f405581090642080c11c8a6716a504261df83f913162644515895d125636fc32e86a11e9e199432c813681ef43f40034091800a007c5c58051237220e43a68007166e091c5aa8109179a1d6460d8adf20a601ac063803306560c52019d1b9000e2b7c829806b018e17d4002851103de08f424e8721033616dc0d485ff1092462c048895b036a00cc1ef9033201e27ca048cb8b166e2fbc06c87f101ee480c8078091119a2ff20cdc00703de08f424e8adf20a601ac06385f50cfe42b40b680ab1092460442780f713e6066c927423d800e2b7c829806b018e01d42dd867f0353213c314410986920014542874d0a22001c2d484a3041e180430885d717de302403e80d91aea2764498899318ea0c947c5820d040a08f460d8f110212041c2be8727066206a405681ef0b76026c85680b317fa24cc0ff85150679091e028801f23721d3400381f51976014400f91b903ea001459b8b8b0e9a14440038049048e37142fa8c79094a2ee44278bef0302414c64b8a95062e42640b58ba3076e0fe46ef8ce90d2a262c324895d054e2ff2123c005003e2f3402891b903ea2e2c3a680071836427c19c83751772002c0c08a9517460fe40c48bef030e48dc0518470830f00145c58bcd183646e484f833906ea2ee400381f50016060454a8ba307f206245f781571812061c3298fb2831312f421d4187800a46e484f83751772001c0fa800b03022a545d18b8b07f20ce40c48e8d05d209841018321030e262a0c4cba323720dd45dc89a5145619743d2872e82af00145dc8007001646e40c08a9517462e2c36e81ad02ae354c4d28187945628c432e4181800e031c64b400b894a002a0abcbb91d22221400c8c4b2316480c97d8c20820b06b46fa86e70a7e158c2fc81930909027e6c38d971a4501d60038aab0be501460028021803e309a002c00710ae20b4417807500a2461460a809f179e00143a6885910c2217c3b0875516ae30740fa825715be37cc3e487b31b8a2e344b78029184612740638bbb0a32145c2898db3152a0c5c59c8049174a0edc1fc8021089a113c1748bbf04c211c4101822117e2403404d8ddf131618c44ae840a80432e345dd8ba507f22a244d389a5131a2574806839b073a09b40e88440800b0144416882f182a215c8c280070312031c0108b57000a25bc0bf4005905a01440108b57031202b40028c0b030e2ce40c08b8d013e2f3c2fb8157069a21945108d2d105e305442b9185183a041406a8246820b2ce408285df177d091e416805103022e340c38b39069a027c5e78005181617dc0ab8865143e320c50b8c5b063e06244178c151512215c8c28511000e034412380770ada1cd218fce312749091e416805103022e340c38b3901a2062404f8bcf000a302c2fb8157069a219450b8cd7143e320c4178c151512215c8c280750a22001c0398a1100ee1ce439a831f020633c428c87e680ef12c403b4021831202b4028882d013e2f3c0028c0b0bee055c0c08b8d030e2ce41a68865144234b450f899700ea01046978381021606b401040779d420cbc0e6807a804303544168c0b179e17dc1a68865142e006c2498cd710ae01dc010831f19e2462a03bc82d179e010411b85f7069a219450b8c5b143e34044ab82471c4201da0c4c07500a220b40028c0b030e2ce40c08b8d013e2f3c2fb8157069a219450b801b09260dcc1bc837d16ae062460e884f17e10e062b5856309dd0df6416882f182a215c8c2800703ea0dd45dd89850ca616ec2528a95174a0c5c1fc83b701510626028882d013e2f3c0028c0b0bee055c0c08b8d030e2ce41a68865142e316c50f89971a02215c11b8041041a31cc1c7909112ae0c94123818908fe110c03b437980a220b403a80051816061c59c8181171a027c5e785f702ae0d344328a170036124c5f8862d109639821b9c051105a01d40028c0b030e2ce40c08b8d013e2f3c2fb8157069a219450b801b09262fc44178c1510ae461418a81dd03ea255c5ab820d109e30720e7c937039d061e416805103022e344178c1510ae461400380c506e60ce41a5818706290dce00280750c5a0144416809f06f22f645f88857230a001c0628157179e302c2fb882f182a14444328a19142e257c00d851b225a0dcc06784b116063a841bb8e8321f608d405585bb025618321b9c051105a027c5e78005181617dc0ab8865142e006c66b80750c5a0de40c08b8d10ae) (ReplayFast.packedGroup 6 0x7cc0258cf524060e2c7e3803a80f3001400f88511716213c5f7884918522a1428880072502036c32986850ce637a433e8c9d17fa0a54604815b0e3a2ee469d8d87166e28dc51a80c51f5a26344af91e103360c5c19c8d230c6e2d5483e909b041204ac0c287a124fe308403c8ba281b7001400f928110a22e2c4278bef109230a400380e5026e036a0a3c5690c061a543238bfc826f001c06281db1c6616ea072c00525022e2c5f78c29000e490444c899f076e0f845d180e516aa091c06d40e5800a4a04003924117de30a42888d33047a056c0e44051800a007c4288b8b109e2fbc4248c29000e01445aa80e5026e4a040a380db000e43840028bef1852144406288f502b607648d181c98b8e07245e641d9800e37a44468b928393001c87088bd171630a444c899f07c22b5c5dc9203146e0d0c4c680ff03533f0c017cf4f005d051e002801f2502005c0038147018a066c8d190fe8337001c3668de8828f001400f928117162fbc614800701b7036c59b413781ca1f1428880e50236014400f8005109e2fbc4248c2910a2001c7a887231a7e012c25282ed1bd201ac45e8899219a33840ba816b02e2340c901838b0c9e175c5fe89f30e2e2332072c051003e00144278bef109230a44288511000e309c8c2919b03de243c3938725094612943d28bcd01ca03141bb8317152a2ee480782bb21320fc40b58ba321fa193c6048e91162e240432e40e5867207bc00f8b5510a22e2c4278bef000e2cdc2fa838f01b201048f680ad018e40140358203055e2d4a028c01f000a001c1108051230a466c6e2817f03de04245a984a3094a0abc024826103021ecc1698a95051d014600f8851109e2fbc424800700a24a040f38dbd166e007c0038c2917164a0406dcd3319ea302469d8bb880a307a46c6401180a2036c3e280510e9a036c1b780050022066c5d1800700a2051c33e8c090ce62ff444680e516e2036c3a685110e4a4d846108cf518d22ee461483b9026d066e003874d01b601440a38de91a7e0014008867317fa223433e868701ca2dc44b387250e462f340f982ab093a16ac2d88b5500960ecc1d68759028a0fdc4578c1b1852214467a8b8b07160724094803a828f036c028874d000e066c0a388988337036c028874d0a22066c9b093ac8337001c02880050022308444c83b701b61d3439184a50f0a33840b5913d17fa066c4758c08833700140088bb900a204dc46a8c28826f00140088ba3150a0ffc5718699146a25744af81d9241d039606d80e500a10046008805081b7014400280db00224a0206dc051000a001c00880db020b448461440db80a20044002819b17de304c5428511000e22740d48bb9026e2d543a9875f18362f3411e82a70ca619cc6f4867d17fa0a5460492e700fa036c1058ba31e7228d451d8a3d12be36fc4898f2d020a244459b41059eba0412105c00517fa3274288820b025618dc4af8a35112e21445c5420b800e296c93f833100f5036e0cd800500a2004400382a70cfa01f40d4889d25ce30246f48295026e1a1c66d867317fa194c2888c1316aa1d7c5e6823d193a1d4c60d8bb917de1c5454285b11ff241f46f68c210a26036c5d1903f24fe0fdc095820b00a5036e79c8a3512be28147968637023a036c0a642a780a2001c2888005002204dc6098b550ebe2f3411e8c9d0ea6306c3a682a71132001c3e68cdb018e0c5c4dd84bf000e1d2c27985b6854f001c44c829b99b6031c2dd423d8d0a1f2c24f92ae826f001402880110352066c11e83b707ae32745d1853d048e04dc6998050826f001459b8bb907fe22745f78a8518124b9c03e8a9d035a014c3528a37146a28ec07f895d1b7e17041ce86e7090218bc0ae8136848f001c0628bb907fe1a1444e8bef11ea171c2dd8c0925ce01f424c8053146e28d46de80ff12ba079c2e18e1d073908f60028051002206a45dc819b1826001c0da800517de014459b823b179a2a1c3a88c1b10a22e2c69d8d6518121aa47bb8bfc847700142888007047618446048d3b17160d9419983131bd2031c2d78cdb255e01aa11dc00704560e646048d3b171608e61b283331bd22262115c0070f9a336c6f4820f818e16da102c007036b03148f041a98e3a01420cdc00500a200446098007224245f40cd8bcd0ebe1d445aa8c1b21c601440039127000a2cdc5e69121150a0c1443d8511117a23ac4768c0902b62a945dc81ad10a22e2c90183450ad228dc51d8a3d131a36fc4898ff506421b9c6b1854508a6113c161816305b21594115419b80a200440038005224245f4609819b16aa1d4c4278c1a8337001c3008051000a44842888237224e2cdc4278c1b1a6630240ad885321c633d45c59203117a01d45dc83450ad2031c0d68a37147a336c4c689131fea0c84229844f0e62085414e83b703c622644be865303fe158c664415b98121a5434c8d6d17f9044e082815b089d01d600385b71bd222340f88316809f013c5c24051821e01443a6801f237201d4186801f00ea00145aa8113179a1d644288c1a8227007c02891b90e9a001c08980c712de259a089c005003e001c02891b90e9a083c30c8b370c22180403e8bef0bae128c03a85bb022607dc0f790ad0e4605ce3298005181246e42888007204e1574821868f177248dc0b681ad0dce27bc07f85c10536170a089c0070946)) (q (ReplayFast.packedGroup 6 0x226048800500062ff40178c1b0022001c0fb81f503de039425184a5093a02240b9804b00d6039c1b387a702e2047a072c0e5000e07bc0fb809100f214442dd85b302e601ec22c872281cb001c03c87210595024603c800500062ff40178c1b0022144400380911342498c193808983ea2d5459b8bcd00820222048c00705de095c0028bcd00f200bc60d80110a22001c5aa80911daa1ca43938c21034625bc408880f0b7a0c5c7d981710e1a21342eb8bef0d2a47446144091800a2f340038a53166e01040018bfd005e306c0088089891a2f34426885318522fbc5438d7f097a355203cc0790122022403c8511023600140018bfd005e306c008800703ee07bc8478c0901ca2f340b985b90bae06bc30287a717de01f481390ab1d5603fc3ea8a37109a1e6c61491811c1230820b9c007000a000c5fe802f1836004428880c5018e01ec552806b109a3a844298c29096213745f785d915ee3082072c00703ee0394063860f00d5039600381f7211e00140fa81ef00f2141c03e8bef0112144408d8c27000616e42eb8619166e05cc275408980f200140018bfd005e306c0038b8b01122f340728b55041a02440fb81ef211e141c6048bef033a16e430c8b3706920bc20cec00517de00442888007018a01ec59b8a9d1d42036425885c48123001c048815f818e25bc394409181221ca2072c77b187d02260028b8b00f2000c5fe802f183602240728d4f16a9039625e80071ae2417459b8a01018a24ac8558c090c2a16e2044c005171601e4288802f18362a14008800717de448c59b80890bbe2d541a4820d0082039476a81dd1a52091406a80d112d6327c62d905d1b320c7c3ea832f0f4609a449140e58a2200bc03c80e5000a001c8918b3716aa046c0018c1b150a308409d81dd24721a3c2ae8728827701041068349002234a412280d501a225b44b58c9f18b641746cc831f0f1e074c19740e582be001a044c00500f2001c5f7912301ca19ec2ae8c09011200145c58b3717720d14288811b00062ff40178c1b16aa083404f8d692315039603c8d4f00f200140728c2109fe01ac0bc8007018e448c1c7831281cb00145dc8079000e448c59b8b8b0a2203945aa838f0276057e2ff81a30b7104ee0208005005e306c1068787068a194c288811b184e000c5fe8a850022001c604868f00ca031c0b68179062a43ec33181dd174634a41df80d1063103966a78079800a001c25184a5093a16c44b08bcd067201e491c8a9523da0c5c0358ba3076e409c15682950067144408d800500062ff40178c1b0022201461085190a2600cc5c5884d10a630a48088bef0fae332a019cbb9150a0fe40528d691852404466387d7146a21d44ae82130065029625e800707f2062493c8b3702122d5203cc00712c20ce424e800509462f342d884a500062ff40178c1b002207740fb81f503de423c0358b55181205b405580cf065a2e2c10683251a522644020892b166e42ac0748bee800700bc00380a500f246148cd80030cea25bc50a8006800701e48cd9185000a0064614802f014a001c60d80110a22191c34a8003258249c42eb85bb09462f340728c210fae3aac9688bee81cb1ecc67640038c8e3e7466e800280f3001400385110ce601e494080e5133e3e7466d40e5800e001403c9281261622f428886730c8e1a54327812b003230a45d180e511320edc1f08bb9033a3ce2072c7b5000e001403c92812616222c3d286730a2249c42dd848d0c8e22f46098695003230a40178c1b002230847048a3713ee1c640ee831680f3144400386730c9e00bc052811b00f216ec25287c5000e19cc09d816b0f0901e6339864f24e205a40af8cf91dc100be002802f00f203943b192808337001c44982011121061612481cf013904de1bd912480f304dc288811b00f1051e03d85b6826f039490a802e81cb1da401740db91320af46f440519cce02aa01dccf5177100ce220839c805f0014003801f1092213c4288c2917de2e2c01d8c27230a466c019802f20562d54028807d01b646541bb902712c21c8a06dc007166e17d41a482d11aea2e8c4ec899318ea0fdc62784a102da2852028c007211e19fc9c185b1046900be002801f10a22e2c4278bef109230a40038bb9201e480c0178b370bea036469d88cd181219a45fe402f8ca6007c0028007021229dc5aa8051237a00ba028c007018a43f433f86cd142900be1a18005179a2fbc604807d14de225c2b18a37131a03fc0174033803e00ec8cd9185000a309c4288b8b109e2fbc4248c290a22001c0198bb9201e480c0a38a37131a03fc5898b37021229dc9318b55179a46f403e8343035100ce00f803b233646140028c2700a2214400380db01ca04dc0c284a3093a01ec0198316830b001c3919383202e01aa09bc01f0076466c56f800681cb001c87684a50e4e0c3c2dd40db800e03148ca85bb094a43b201dc00719ea01e4002801f10a22e2c4278bef109230a40038bb900762cdc69d8cc5181100ee002801f177200ec288805100f2046c5b888511716213c5f788491852001c53b8a81237a30240ad92e7112e339451b80cf131a03fc50d85c1040612c4750874b017202ac3ea85bb025612949ce8785027e2e8a01dc005003e144403c811b16e221445c588491852001c33986871bd219f45fe8cf927063d4439285ab0b62) (ReplayFast.packedGroup 6 0xedc02c8ba2805f0014019918500764a046128006802300ec0028033250246140018bfd005e306c54280110a22001c04f8ba300ca03243438de919f20a5403a80788193001401d803325023e9c8c2409f807600140199281230a001c46a82e080cb00ec019918511aa019203ccc2104a61e6c5e687d510964aa2032c005174600ec0198b71250246140018bfd01122ee403c80650c6e194c66640998f8a298a044c00700ff095467c868719fd01e64f1894b000a47d41fc884d17150196003803b006646140328a63000a302400190a117f901d62898519002204c4220812f01321f6c108405980b20e6c1d083fd07f60c2a02cc95f2142047201dc00500664a048c2803b0f8a22f40038891033619f4973403b800a30a4019918500062ff40178c1b00221444003803b00b22f34032807519962fbc03c8c831472228c7e2815a80f300145aa802f183600446cc925e80cb001401992810f8a461202cc00500664a048c28335000d00ee002803325024614288800700761f14032877b00b23bf411e8eb680cb00cc8c280071f8a1444002802f183600cc9408c2900ea00ec1db918500062ff4542800718121a644518a3512ba257c03286530d0a223467090cd1a3a2ee45d18c2107fe0a82032c511000a00bc60d8033250230a403a8c09007646144488775002200140178c1b00062ff434c88a3146e364c39b8203000e00cc940918500ca2ee4670846908da129413285b30b76046402440758faa1f5c3cd8c2080cb00140018bfd0d322f340198b71250246140178c1b002214440038ccb11462fbc51d8dbf00ca01d425280ef0b66162c2eb86050dd606b459b4075800e43340358ba302ea38546818605166d019603480650f09010e3428de9111a4e6a01dc00500664a048c2800700761a1c6f481f30eea325a01dc00500664a040db9184806700140018bfd005e306c5428511000e00cc8cd803b224234cc8718cf51852302445e8bb90d32010c11e8c9d040a2cdc11d81ad17de1804429807504562e2c90180c71132361c1a2806b0ca628d451e809f052a01fc4af8913042a044c31b4043800a000c5fe80070066466c8908c291a66302434c8cf51772438c45e803b00860edc1eb888d11162e8c03c83ff1e72449c51a8a3b166e2a944ae8dbf035a0e7431786e68087001c01d81b5002200140018bfd000e00cc8cd9121185234cc604869921c622f40178c1b179a362467a8bb900762cdc55280c91716022402140c9800e0d9493b83131bd2029606380a399b62262044cd93131a00145dc81ad18521a6454280111716480c6c38345063e28ec51e8ff51b7e244c16c854505f6113c229829d032501de0628de9111a04da026c20d013d00ee0028b550066466c0018bfd000e00ec4268c2910a62fbc354804d0ca61a1433e8c9d18121e9c59b8a9d00ee2ee497381ad0dce01fe4f689eb12be335c7ec8f39174501de003803319ea466a026c0332336001c67a8005177230a40018bfd17de1aa40198c13233600bc60d8011000e34cc87185c725ce08a44508077040e01e444587b503b6308428c87d7009901e6019919b1a660014614802f183614440039241133e08f45d183ff21e101de002800317fa1aa4019919b005e306c0088511000e01746b38bcd184208f43da9240807700145aa80332336001c01d8005005e306c019919b171634cc604820d00062ff40038343013e0412019c005005e306c0088511000e01e40448b8b00ee02445e69263166e01fc5aa820d1ae20d245f78fb30bfe031c66f8a6b00f607dc4258c290066028c501899318e6017c1fb92271745028e6cc8ebb0faa290c610403380ee001c03c8005005e306c0448b8b24c62cdc0488bcd00fe2d546b88bef1f66031c2ff8a6b03ee0a542d984a519be0d241c79065205e40d41db82ad00662e8a03fc005005e01e40448b8b00ee02445e68c1b000e07d403f85bb062a3ecc252833906ea2fbc54a8bb9014a2e8a03fc02f00f2001404480770122001c9318049166e144408d8c27018e01fc5f785ff14d6028c3ba818680ff001c06381f5000a498c59b8b8b01222f3460d8011097a03642f48def0b8a2764101899301921294035849d00f601fc5a9827d055a1f4c18840c98a220c9a048c2ef000d01de0028089171601e40178c1b000e02440fa81ef16aa083403b8bcd09463d2c0ce85ba80ef00140448b8b012207d45aa802f183601e4003820d01ca2cdc1a481dd150a0044288813b00823084694824501aa03444b58c9f18b641746cc831f0faa01dc064879a81cb004400280072346413c5e685d70c0a2fbc03e805c812300140448b8b00f200bc60d80070122128c2528bcd01ca031418a91ed152a0ce45dc8ba3014a3d245f740e5800e024400284a3179a12940448b8b0a22046c0178c1b166e03945f78d7116aa1dd40ab40e5800e024400284a50a22046c044802f183603940abc0051812309c0c0831523da0ce4921815681cb001c048849d000a12940018511023630240448b8b17fa00bc60d80110e36212c61491810d321dd45aa820d0692359c04f8c2117721e6c8f690ed1016031c03d91cf00d5024603c815e8113001401780030a22046c03c8091011203940afc00702be16ea072c00714a62cdc6138e9118122ff460d84a3094a2f3455291711772490c0d68d2b1e01))))) (q (q (q (ReplayFast.packedGroup 6 0x49e3d9812681f31fac3d9879b0652006407c8773024f1c942aa8f3681f31fac3d9879b06523b1c14887eb0f661e6c763832d10960ca43ba804b066633cc470884d230633dc7bd9199104e0d5414584650e5203e409392110b5e047a199c7750fd61ecc3cd884b10923b1c0378329226e235441683b0865b212c3f587b30f360ca400c857f01aa3f8488c406f8a3a1fac3d9879b1d8e01bc425801f179a30242888bef00fa212460d8adb01120caa037c3290f661fac46a806f226d0cae00f8019001e01f46138e910c650ca63d98c66864f007c8c243258f3a022c3cd40b5816a02aa191cc0b177e29a218fc01f230a095c8bf4319803e2ee45818006861707a407342f187ae188a176c01f17de3e0c6ba42eb8ea2017210cc0ff095a086216bc3ff1d5d0b46220863c8597006400742c7a4b62eca159c4bd03510abe0208f5e855b1f5c12941d783ae32e2153c23113a242aa13fc04b1f8d094e34c82311d45025e2ae8096846b1e6c6228527155601aa119c5b3155e15742a7879a8463257c32c8204830317e40c041a98352180a115ce3700d508860d28409089d04460888ba2806f00dc614421d9c3e1e843ce833b0b02071210dc2fd0579085e2dd89e1094a1c8492042159d1637f43d982650f36022c1d741cf8326417a066c7b30f3a27fc3cd8ec7226d003e11a800f1732007c5fe825304620f5c00386230441003e00f8bfd04362ebc10a8b67001e0d6c1ae8b4b165a03346de8006819b007c5fe821516ce07d4110400f843a2ffc00f8bfd04a62fd410a8b67001e17bc2fb85fb17aa2f0c59691a316d60882007c00f000d02761ff83830892064c14b839a80570d9c64e834f1ac1003e04e821d17fe086c5d7801f17fa094c5fa88d1042a2d9c10b83ff113a29c441780cd17ee21945b58a171442288c0158cd71b7e244c6c18f391a4a3a4c7a6912917862cb40d6800f08a6073c16382d8813b08745ff821b175e007c5fe825317ea234410a8b67042e0ffc44e8653000e20c44178bf704fe03344328a171442288c66b8d2d1226284c6c18f391d261b7c894844f08a62cb41dd83bd058e15c4499897d04660272066c01f17fa20bc5fb80cd000e1d341158f93169508ce7a6932b1785085e00f8bfd042e08ca150c6011e81085e10b8c00804b0fe450c8a171446257462d8913128e0e6c1ce844f089a0a5c0508024853b22641d682811bd10a56647879a84d71fac46a87b518d243341ed8c8f1cd508ee3f588d51176209c825823b0b4d086e00f8bfd04d6086a03fc8d900fd0a3e763882484ff094c5fa801f17fa17dc0778f4d178500be017849084d708c4476801f17fa20bc2258bf6823b1a1c08e4265a066129473a42558c2a0d9c74b4253843a2ffc10a8d3316cd092618b831303ea4a62123c8230df62092121c8f71c7a01e2081c301048503467528ff501a2040a122c5a50ee62082045c2870502022c006852320aa22e211dc557091108d610a8b66844b10641124233905a2ffa118c21d17fd08be47b859d0b460034876934d084a0be4682422b803e2ff43b087570eba2f0c5fc820b17ed08a6180837508e508864178bf6828f24ec0a340458386185457490ed232900e601c8619008a468a10ec01f105a2ff210dc83316cd085e10a84b716cd085600f883317f90846003820b8422128c6e28765041508463b290630c2e128c39389670f8a08440f79184842321443b289670f6625bc3e290630c32185c2eb912b195e128c75f80c70a8616ec813816d06260ce442491811c6a27cc4168b8d17e22ce406c8b8d17e2302c61581871749082e4b387c510864612104c75514d9081e4af8205800618ca0fec4a50435041645e924325ce001c08281ed1f4e22f4871813a83db438c0f68ba31bc604846f482b3056e080442681fc8403412c21b41fd9772438c424813b0506306c5c593990b4e1d343ba882716aa1f544a6933283db430485f41db917a438a0ecca0b11ad074e10a84010641073e2c786e10aca113a0e4c611211e3be2015ca211b7e285c66b802a83730d8c2d1859d084232c20dbc30125e906be6e685b70b721564347816d18fd06a66558e2a81d706e40758126834708c411981fd05c63a2a083c3231312041a0a2c145075d06760f689cc830f33ec752418383aa08ba0c0c0411d1d05ce24387228227000c10b403b80823d74089803a82bf20bc5e34157978a0fcc602413b8e8a4a02090c68719b504763428de90ce6433477a8a5a82371a146f4867304fe3b9a082c8bd1a6e490a077c857020a215c54e8c2f018a175c2dc80ef0bc6215c61b8c2f094604664178c0281df215c54e8c2f186e175c4198a99018a16e425180ee808b01141bd821d13cd044e49e82d682171344286410590662a62077c82f17d103968e0859d0b46283c00640e39466355a06ac085010203b2064cb5517162cdc6b48d711799027e0dc8e670241019619a80648113257c4e8407999c209aa03ac9bd073101963e288ed15be1d8c6708b050305016625e85d8807706b41ac8e8f01c6042a019cfd100f500160028b950bc22c9a017c90705ad000e00f8002800b17945ca4003800a00cc8c292810076000c7d3401191b20222001c00500062ff40178c210066461401d9281000e1a1c67c8255177219f46048de9052a194c00889fb12ba2a1446a8d3705c2) (q (ReplayFast.packedGroup 6 0x9ac168897d029a196c0d583c502b218cc4ef89e3130e244c6be82c482630d1401b8699020a1e944538a35147a257c4898131196e267a098c333067a09ac09882d184d621441d041318d3202fc0c982d9042e35ac319412f868a116401b8333091e000c22c803706660ffc1a28699020a0cf419687a90f5604bc4548a37140a257c4ae8713079a1e943ca863304de09c4329865b05a218f444c819308fa04c41cb82d909da120c2b08c9d052a135411e412f92be1a643ee87df0f1204bc32d819305b204c431e412f8fba1f7c3c48639026204bc02b448f946a2b8a241c7a90f56064c1cd839d0f1a09bc138813108820b6424784b3090513b6389813a88b31c4c1e687a511aa11640138cf51a6e07b463244598e260e2a219c6010b6d023e07783f304aa023a100c8df173d05e622c8b38802321240084043840e27b2008c13b16da10cc021801082671f64652409983e6086a021c00701320c9a008cb5d00de2dbc165801116be09ac52a801916d223440038003064e23543e28ce31f4e0d4c6f1865302f237a46e482b704020a0c5b080430b4e1d543ba882710ca2cf43ea87f91432287c006895f190605f431d913f0e6a3d6c099832e88670c9c861800686a72da413585ef0bee10ca008c327002204ea1a1cc3905ba0d0c1a7432586e60d4a129c8c104a508fe83c8324807308fc01c44eb8c5a1a3a00ac62d0029004e3168012829f18b40a744e98c5a14e2273c62d0a6d135e316853289ab18b429d41518c5a0542269c62d0da1003e327800e89a3191c00744c18c96003a0a5c14b001d05060a0800e897719c400744b78cea003a25ac679001d04f609e800e895f190400741438286003a0a4c149001d12b6339800e8957149400744a18cee003a249c6cb001d124635d800e89131adc00744878d6a003a242c66f001d1206335800e88db19a4007446b8a5e003a234c6c7001d118e298800e88c314a4007445f91923aba22ec2c90fed0d4e1a98a2e87470e8c315420191aa0802026c343009902a646880a885ab0b54010445992ae008222bc611095d08863ba8c52842f232411040d796d6085a038c4bb00e1000600080d688972324509444980d249fa085c76b0215111e4718902850f1804282426386ca098a093c127050d10fe88a8020887b1a147c3425984b200da21bcc9900410d4e881828a86172acc0d7419183222a3a00cc8330031089e324800e80332d7c1ae8b1f003210dc5b04019887a2d94113808d16d2001c3a2832706162dd400c800f10920d4c56d89d112be08143298fa686172d7c1ae8b1f11a23a542058339087e21441a98f7f06ae1dd41fb8f37275a0cdc24e830a887f2bec4288b6c887b214c20542278b7e02340778e950816080c1138353087a2d843aa805c887b2d7c1ae8437163d10ee328800e886f04ec21ac425000d10ce5b1842993fe2d82212c9ff09461864555896e882b031c08b40b581d202d2206c83904d5007e00f8f06820b007c08241ed803e07b2124c01f0491102e00f864c807f007c01f413b803e04ea03ec01f00f9056e00f815a8803007c53f40c9803e03221f9c01f150d0fc600f85f487b3007c26a43d1803e416a1e6c01f263d0f2600f9332878f007c9a843bb803e29821d8c01f24050ea600f8a4e874f007c97343a3803e45721d0c01f18650e5600f9180871f007c907438d803e45f21c5c01f23b10e2600f91b8870f007c8324385803e490a1c1c01f22ed0e0600f91bc86ff007c808437d803e3d9a1bcc01f1e050dd600f8aa486e7007c54e436f803e0e3a1a7c01f16a90d1600f8c08867b007c5424333803e2ee2196c01f18410ca600f838a8613007c1c642dd803e2e2a15fc01f11f10a5600f8bcc8523007c314428b803e2fba143c01f185d09ae00f8b708477007c59b4235803e2152119c01f183506be00f8c12824f007c54e80392379045e2db85bb0c023fca037c01f00de466c3f588d50f6a31a408b829519c1045e46a8e9d022e09ac3f581792505045e3da88d50fd6224c14a8c9c81f3144431c408b803e43945c58e5f177101be3f580190f660ca43cd806f11be022c4e080f919e62e7c2bf86c523063f841178a9281f31fac03788df0116045c3d9879b048a488445b86d72421022e03788df0fd61ecc3cd8329003244dc2ce8fe10116471400684312441022e03788df0fd61ecc19491370b3a1e6c00c85a30a6622ec5cf86f504f608d4003406f80de045c19482870fd61ecc3cd808b086200342ba88af226d022e00f806f022e03e419487eb0f6641e43cd808b1096049c79b87290ee61dd402582bf075e0c2481983d5061e153c7e382150c49049e00f806f04d60ca43f587b320f21e6c045854d249e461208bc3290fd61ecc83c879b0116006420e88e11382181c67982bf136903e6003801f06521fac3d9806f20f21e6c045826b109600644ff80cd0c5222bc11983af035e1534819406f803e0cb43f587b30f360ca400c81270ee63b1c11d83550e521534908806f19e623847bd919900fe01ac741918480df1fac3d9879b00320ca411d83550e523f8409387731d8e1dd43b1874d01f20cb4037884b01de003c89b8437117a1bc450b8c5b0036213487284e91742045c8558a5084771fac3d9879b00320ca409387731d8e03e4425877500de03bc16e884d05a6460c11d882d17f5) (ReplayFast.packedGroup 6 0xa6414a80a110a60e02050c0a10a8e163402d815d0b2d028649683910a92016a04cc105066606bc44e8345067a1e9416e83b1013204446ed834f021209ac205939d20123acc05f83b903a63fbc76f80a1042611341cd878d13fe016c0f182950a8e25f419781ff0d4615ca04cc89d07620b740108105066606bc1a2833d0f4a0bc4135840b017e3fbc639805b069e14f476c90cd04d2226404c8de880c702bc11d812d0042015c0d7889d065a1e94105806310a2363456f8763219a1c8c44c849d1bd2213c15882ab06760e5c1d68d79010a36aa031c0b104161e9403186850d0e1d8c1108723009616c42d58fc710a20ca2031c333022202c413583b907fe082c0828345067a1e9444c8de31b1a1d8c75b87851e9205c4145807d0702214402982dd081628dc51a8a3d09be037c06e898d12ba244c067900907360eec0318271046e0862097c295068a0cf414583811e9e3b0c22040b1818a035a057c12d0042041402b81af068a0cb43d280fb015e09ac1788b6b02220f64058823315be4902058c1af09ca0ccc1ff81ad25f6331c1de8a3b054a36fc6d340af815e0ccc1a281ad025a0084082832d113a015c19e8351042e04440b1829f0546396c1fb83b1025e214451a8a3d003e2814183805b016205940958003185a0ed2183c53d09663b62151c12d042e0444196805706660d140d68105067a0c1c1e14163865a015c0d7812d06660d140d680fb020a0cf44d189a919ae36fc0978cc702c608cc1e1820b06ea369a097c105113a04bc1d8416386a206b422f8162842f0cb41998351068a06b408283ff07720b5c0b1d2fb0516213c11940af8666015c196812d02c609ac1a88549068a06b401081050b5206bc19e87a50786085c02d8299053e0a8c4d289a3015e257c5028cd70006112c3ca87df0fba10b44f286670d322b8c1e088a6842f0ccc13583510ca60d140d680fb020a0cb444e815502ba196c44c8217219a129456f85bb04663c9c6dc92fb0982003c1d8911d0afe214c076421784d6044452083ff042e26920b1c54900420ccc0d7834505e204441ff84e5054a05740b18f24854b0cf41a082a500b50d0619983ff035e0cf4272805b15d60a6481c412d9102015c0d787a5025a08ec1a08388878b331c704840506f10d064ff8295113a21ec15f8333068a04241e2834f0466007c3ac8edb05160d0416e83b106863752096c32d00ae06bc3d2842307121394441812c89cb03ec199808b06b2095c1a7412d913a21ec15f83c504660ccc1a281ad020a04b497d44c790a60a2a1e2c20b02fe0f12096c333068a06b444e81050762131c37389eb19ae382409644c7913a0ec4429807c884703ec4ff8374878b37cc56f8763098d0f0e1e183c500b50c1e3d2853d0a8e15242a087ad0042433444c84ad0d321ba479d863285470a8c152829f08460c1a015c1fd005513569d18cab15b5131e0fb80f6896709a486683ac80b7016c263427d897612dc03581f71b8e09f454a8493995a01ea22cc74d0ec61162247c3631d060c7425285b313fe120e429829087b3175c1ec8ef906e911a61d9913903ad116675d8232872f02040eb8070871723b41cb40578e260e2c02b43a1892611a40064397912622442508ce080af1c4c1e6802719ea015a0d2c19902a1015e38983cd004e0cb422c80370f4a0ccc0828057095a22641db81a502220ffc1288233198e28d44ae837d0b7616dc0f0800f02560e3a1bec037066604441ff8105065a08cc6638a3512ba0edc16882c50b660df4260857f0b9a1a542eb803707fe0cb41198cc7147a244c1a2828b01aa05343fe82950c3208ec0d68aeb08a2322c1ac82e90b160d3c3c0882486fb04441db812b0739094601b833302220ffc2568899076e0414389834502b60b441be84c10256213c145825100a50df62bf837d109e03b21bec037066604441ff81050e260d14249828b00a628f4489837d018a04ea1bec3b7066608ec575885101150b46268926b001d0b167678c89247a13020adc037066612b444c83b7020a16ec2db81e1095a003c095815b02220ffc4538251946a085e4ae838e83c33b3c2a68f5904a213049208e8702d637220d2c4ad133e056641e826a829b0cb4119801f0cbe4e8a098c6191a4104be4298345065a0a2c9d1812d90a208ca02bc1050e260f340138459068a1e94097813100ae00dc34c8333080e22a451a895f040a0444389814c80af04c438983cd004e04bc088834508b200dc08287a500ae04b40a6c653133e04ea096c32d0d32228c51a895f0a2e18ca02bc131004e04bc088834508b200dc34c810506661c4c1e6832d0f561ea419e87a5029a08cc7048a37146a28ec51e8d9312be36fc48981590b2e015c66481e1039e16444e481ff025a18da02bc1ab034a015a0f0c75109ca1cd20acc333067a194c32d8899133e07840c983b704d6260416c8409034a085c228837d03c5053638983cd025e04441a28459006e041419687ab0f521e940ac814d068a00dc34c81051152081e1038a3482b31a64199833d0ca6196c44c899f03260edc16c8409034a22a416889aa82630d1422c80370d320cb400f87890262053431e83450d3204144af8a4c829b21441d84131865a1e2422c80370fbe007c3ee8713079a009c0978111068a1a6408283330f561ea419e812b02620fdc2048d0b085a))) (q (q (ReplayFast.packedGroup 6 0x1e9482b803f079a015c82b809f064d039617c82e3104d03263b187f081770be416f8826816720dc013409f882e23dc1b183cb19a211cc0fb81ef05f20a347ea407f85520bcc19d400980ae23dc004832d067a1e943ea801f0ec61fc4411882102fa0bfc2d1842d00d6055408a403f807e001a02fc695098100fe16e8057065a0cf43d285a900fe0a54096803f06663f14010805f060a027c56f87631be605fc0508a1520a607bc1a7834300f6055404d8471049243f4262828b07e640cc11d893701b2044402080b307f2041a04fc32d00be1e9402b812d007e3f14010833300fe0a5404f8111077e1cbc16e83f904660d3c1a183c90eb208344c58c8712ba1e2a04fc23306660a5416e872f069e0d0c3ac820d013e032493180c50ef219ec8ef409f84660b7401b83b1003e321a02fc7a500ae3f14193403f825a015c02f803f00ce01a4535403f80be1e94096803f00ae2c142dc82b9064d017e3d2812d007e21dc03f829505ba015c2ff8615051608ec02f8399046635c41a785df064d017e30a823b0bfe0a2c47b817315be08cc6b88103069d00fe096807f00ae0cb43d284a5160a00843d787ad007e05742d784a5160a0a5402f91ed064d017e30a823b0bfe0a2c2d585af0bae129416e833d0e3e017c18082ff069e01ac1a4804102aa07040bd819312b2027c01b81591ae208ca04fc1550e3e0b7406c84430dba02ec3f8817d027a06cc707405f81b2175c47b8e4d104620ac64486f50e0a11dc23d83c7044a0b9419c8037022200341f281971322129c113403f825a129402b88f700fe1e940e9803f006e027c6c8844700be003438f87f91045027e47b82ff05f2423c035833f03821c2a02fc8f71b22111c1e3800d08ba11dc45d86fd230500fe252809f046623dc14a82dd065a227400f80bb036e0d3c3ac820d1d76280c641899314721c940f181ff00d60af402f85b123da00fc63983f708ee11cc0e1830880bf23dc0f681bb038608ec1a4805f022209e4072800d1012412c38341ff838219fc0f6c4770e160fdc69e41e391ee0bfc40e908f1ce6070438841b791ee06dc3ba83011382012460c82e304c102ee44e84a511ee1c7c05d83011382088460c82e51c4502ee38f81dd113a08cc252849d11ee0b74196834f0eb2083475d8a0311ba02ec4118c1905ca11dc23981c10386285418440bb85d20bfc120806b067202ec01f409f894a127447b87631be61fc40dd81e30cfe423c2d88221142a0bfc69f804b08f6027c18441e38fe206ec04088f70e161c4476e8d85101a0c042bb822d0e95074e02b812d094a05ce582802121da10320aed0ed064d05663b18426825b015c3d28fc5079901fe02b87a50c2201fc1e681af0cfa0e642d9849f193a056203fc2ef00ad018e1f585ba80af001c096805700c600dc0ae8233035e1e9403f800313fe0a54425808985960d14145832b011242aa096c15d0466018c01b82cb00ae06bc1a287a5000e058c010865902e60a2c03e8345040a277c07f90ab025905ce031884b006d05c63198f3b0dcd02d6891849d0c0a448c827855909d648e40b681ef01690596189831703ea0dba0b1c8d51f4e07b4671415d80c6212401b406380c6001a057c0af0eea375c0ae86950742382417b8a35140a058c0b284b50942223403581f304f2086a0b2c899001e4334288854b0f2a209413482e50769058e257814b1132126c866415d8eea375c0ae8143029605cc39182210ab213420aec775098210ec25a84a102e614d49a3806b0aea0bf46d04065869e227416e83b1041a0192057d0c911261284866406585ba0ccc082834310e9018e02b81af068a0cb43d2806300ca00841c180af02220574119801f13fe059414a874d0eea058c1a7828b255a02c20b2c233004227fc14a8165069e0c9c3ac8a151d060ce40b8836305b905c62078dd482cb177c206416384663b6c3ac8839069e177c135415d9be605740f7832682bb1d8c0508adf02220e0c1a2884f05160c9c50a905300f643b4741913120860ce411d8d8105b902be032802100c6015c0d787a5015e213c05f8e01081902fe1058adf0ec6028442890d11be602fc20d84190fe608b445685771af2119c41040bf8ec637cc71680a101c60ebc09f8a14815f0194010838300c6015c0d78345065a1e94119801f015e02fc14593a3146e26341c492d51c0209f411d834f01be123c16e40df841a4d4a05fc23300421e9406f834f017e04b64ff829481bf177c1c440bf8eb202fc4fd8c83140a28e466383f700060c9c3ca82691fa902fe6cc80b190a60b72057c23307060084156834481431274391406580c6015c0d7806511da0b82032c06300ae06bc03280a0810f0a2c03e84d480cb0cb4032811110f6018c02b8345067a1e94043838b00b7016c51a8134810f22f4448405b8d32000c3eb895f140a081479687950a920a6402d406580c6015c0d7832d00ca08cc05788bd010d02be1a284ad0d32194c1038e088143019411940998ece349a031c057065a04b405780630466007c1a28333020a0f1451e8913147636fc51a8a0512be257451b80ff131a08ec01081af0f4a026418d8379014204444ff82950162226486684a51d8a135414540b1852a12b485584c6814300840508653040a12b2050c33307fe008408281af068a0cf43d28899076e0e741cd89ff04de) (ReplayFast.packedGroup 6 0x8cc08082b30079056e015823b06b20d3c16081f52062031c7388c9c824f0ccc01c815b024e0d3c1ac823b14a603143d38619056e32746f48d08824f056c0d7833300720ce40b98de92346448401b885110a6067c14580c708ae01ac1b981270f9608f444c879708c20df20cfc3130b76127c64e415ba24200e40ad84c6833712ac03d419390a600e20c1c397029d05ce1f3927682d3007c089415b806e0ccc01c83390b7e00f4093838111ea0fca093c3f5119a0fdc1ff811107ae0ebc189831102d200b442886ef003d00f62df83330672049c062823b06b20d3c69980c5095a0a441d48f5905a2003c98a803d133d049e25685bf06720c4c2db85bb07ae32747ac855b001e134444881990dee096c3cd815a80730ce40458db7018a0564893803911ea060c09381371bd216ec7ac81db02e60ccc16e828b0222066c1fc9121006e064c4669147001d05ce6db81728337022c06788f5020a064c0cbd121006d04de1f3813682e705cc18c41938672022c0c1815911ea449c0628db702ba05cc16e807d0ad228d44ae81111f5a06461db8c9d1bf21a1409585bb09320c540f380aa83070f5c7d6417f807203143f481a718e201dc0964173868e20bc5c2415d8f7e0cca0acc34318760cca0a5c06b1bd216dc0ba8898827b1254198412d9eb216ea091c46b09a1045612e825f0f020122083c4610f41039611f8c4e8173050c0598e6d029502ce231879a813f1a54268407988d61224268405794d6030c238403f8286003a019ca35004f000c970402380f61cec5a9827714d5002601f88530f4a015c01f8009006601e40838023013e009c096828b04660bbc14a8695198600841968333003e230c7048a371b26125c059834e813f1e9402b8033013d008e03c832d0f4a015c01f80090066041c66180210f5e08cc1998023117a237c01b801f022a0d3c072800702220a2c1778295097a1d6436a812302b20fdc2eb83f30b6616dc66f84a5018642e405c40e5851608cc6c18a371b26125c072411584ae0c9a059c77510723e4c135402380f20cb43d28057007e00240198107198600843d780230166044408a812d909a00da08ac28b04660ccc00f88c31b0628dc6c9883904d640c41a78497022a0a52059c0230516330c010832d0466213401b837f003e024414a84bd016604b43548ff1146e03fc6c993af14da04f4013412d865a13440968615257616ca096c4c10286134414a84bd004e48442ed81590e9a1d64395834f03e607a403584ab025902ce1458295097a0fcc0ac813d0165056639a86d50bb227ec1fb8a05075a3e3c26840238516330c1198023109a00dc1bf801f02b212f414a85a5048a1c3438383a50c3e44220acc11105160084199832d0246001c09ec74d05160bbc05082950eb20d3c6eb812d0d523fc451d85850bae39ec1f9412d82961302091c1110e6a1b544fd8c83080e10245028a390d5e3fc441b82d909a2130401389750a2205ac3ca8273039a052c255936f1959008e1458cc3065a08cc19986dd07260fb404f802705de095c9318295069e08ec1f984bd0eb21394020812d059604f445d87d5092e367c5008a030d561a9c4d988dd024609bc23f8022827b0a4c0c8859d17b904b6199803706fe0ffc36a409f9986027a08ac72f0b4a1dcc82991ac820f04b4003410385163fc46ca849681cb024414a407990a200fa019c057099200fc428803300120f3401b803f00ae08cc00f807881930d9c63d407980420dfc01b800708da0bbc429829505163fc43548a3701fe28fc41c83f304aa09aa019c84d007d00260df802700ae002433e83cd007e19fc33d831d064d00260df80270012015c01f87a5020600cc20f842108b611942ce839923820f342c0819f020d00ce02b81bf004e1e947e2803f10a601e402b8103037623dc01f8033001a0be423980e506c609aa019c0790f4a015c1e68103037603240df8027001223dc7b6803f010a039413583631aba08a4821818303de00cc19b4079807e214c03c4103837e009c004805711ee00fc3d2870b048617fc1e6807911ee1c342ce84210b4611dc17c810681d71204242806a813f20dc0104079837e0a2c004805711ee00fc1968027109a00dc04f807907c206e402290ed07ba0f340e483f30cf6177456f84a5052a1c341a7823303761d642dd8059236a130203cc02700ae09ac03c867d01c901e61358027013e1e9402b80eb00f20392075cfc52289027e02b90d10cf6027a072c8390041002602b88f70f4a00240cd83cc8013015c164803f109a00fc01081150e9a1dcc3b182330eea0d3c02580eb10a600dc004829500ae00fc20f82f908f208ec020832d0d2a23dc3d2828b07e61ccc646858b019e0394081833681d70cb414a869500ae23dc01f87a5067e1af401b828b0012494c01380eb001a167424485871ef6016484785d71ca60fca075c49100b2175c1f9836d01d5045602b88f7007e0cb43d28851046604f421081150faa1f5c123803705f2080208ac03f0f4a015c47b813d10a2045400682f9105606e4193413d8b3a161c4104115865a08cc34a88f701021b1424886c1074a306401b828b1382091417f834f052a1d6402c925307e61de4013410791ee226c0108107022a1082083c8f711360084083800d022b1674550831d0819041e47b81bb08ea040e1b1840c813f)) (q (ReplayFast.packedGroup 6 0x30340aa863680ff229c6064005805e19f45b58de9000a49dc256807f10a6001203fc03906ea00ac2cc8865142e006c50f8c8310a20534417809e800b00bc5b58de9000a16c401f4005805e2dac6f48005007f0c5c0f580ac800b00e4015802f0cfa12b45b5800500fe213c01f407f805e00e4015867d095a2dac1ba8121009237a4329807f005a049c06d803d05b6285c0d88cd70232005c8af8bbd130a2cea00bc69922f500160178b6b0d0a37a400285b10952005c056c31703e21002002c039005600bc329867d095a2dac0028291009216e40568127026100161ba803d143e285c5108c83003636fc0a68155000a0c920aac6970d322fca0a6c97702ad04c641783a2824f04846f4867d023a01fc016807b070e1db413087490e8e0a3c245409f978e2fa48558c0e805f3ca4890802e80631a64926402f805e214c44c802f0f4e34cc018809e805f34cc017411790ca045650b8cd7020345ec07dccf10c062f9a070c82f238500be0178db71132336c063809f0f9a038204fc2910b6d00be03a802e80870dd408c8cbf19e21a6451b8a3514760f444a2898d12be36fc00e882f040a2cc45e38b85058e2e7432b8d631bb23fd422784530aca0b0c16c403f86ea00f450b8cd7071a32fc6788977099d00be01591291b6e0dd401c88990536336c3e587cd1eb212a400b884f023245ec0178cbf007a285c66b924d19e2027a01ec8b310c900be331803f02561a648af8a3512be000c31e402b80720ccc01e802b005e0f5c0219121193a069c44680ed047610f414583d702220edc01b80f916ee0d1207cc3ff24de014a076c0c501f5010e8908b77022200dc1ff834510a60a2c14a885106ae08ca017c02b16ee448401e87a704760ccc1a281ad005600dc3da88990ca612b434c885306e6010a015c02b0cfa0d14199803d1bd20f9c3d3823b035a0cb42568653224200dc34c80ed09c203e414583730d4a1b9c0b889ef13d6146428b80ff19ae38ac09a82cf005d03e6429803c81db0d141ba804380861b9a06ecc9d07ae1f3c2528097831e16ea015cd33007a025c06287a700563d2464e828b01f60a540d78345007a448401b88510299025e11d8345066600e48908037012e03741db83d7193a044421e83ff15d63bbc14540dd812e36dc0d784e1224200dc1a28333047606b4196803d067a22643e68cdb0f960554063831706260d941a781fb20fa005c08b828b00fa0dcc0768111204612fc40980dc81db3ce451b8a39147603fc0ef8dbf0a8a1bac6f281ce81bb07141d9903f02860fdc27484d318ee06a204bc32d224200dc1a28333047606b401c8097076e0f5c64e81110f960ffc57592fb134608cc66b8adf035e2b8c1284097812e0a4444c820f19b5025e6db803d11321f3466d80c7082a0c5c189801714f501de23082d0807b00f40d3878705ba0ccc01c8b7722421ed41a280370762025c06280dd0ca612b46f48687111a01dc6c38699069e28dc51a898d12be03b408883c90fd24254155838681db0a042248d4b025603e485740dd818a0d1416e899f248222647a4811101f60edc145807d162e061c51b8a35147628f406e898d01fe25746df8913064237e41cd844f089a07440d58297025e09d204bd121076200dc01e8b77068a1ed416e8333007208ec04b80ec81fb1ed408d81a7111a37a44c18387005a1002076c2dd133e490444c8111076e2bac4d289a312ba335c1ce8d8702561184007403d832e34cc16e8333068a00f404bc653095a361c34c8206807b0ccc16e8345007a0a2c69d823b1b6e436c04b87cd19b6222c8d180e1818a413c2dd8ff3002e295c0fd92c8812f0cb419982dd068a00f41458897146a257451b80ff131a34ec11d80c500fa101444e8db7035e0cf401c899f24822264088853d01f60edc6918295070237e41cd814d1e9e0744136844104a100f619982dd080a0024196884f02d100e601c88530079019e64290ae807b0ce401c803d00ce076469980e1012e1154076835d063103b64178b3081cf0ffc46640978d0a01241488147012e087c0f3826304ba206c870406781c21a14699806700720ce452980c50b3e1e9c89480fd03ce16ec2a6849901ce02ac2da811f049e0cdc4268e570806054407684d081fb038401e81fd06320d6c4178b4e81f7127c0e340e1807a00e419c8c9d0f4e0c4c18880c700d607c40ec409ba2420e9a01ec03d1a66041201ec0390666056c19c8127019e03f452980c50f4e0adc64e8de91e920a2c01e89bb066e214442683f724c604c41198037068a0d5c14a403d81fa031401c87a714a60adc6f48f4905160fa464e859f01f60ccc0ad8127019e0c6c18282372346079c1b085bb132a126449c809b015603840be8151059600f207ec33300720ce411d8359069e05cc07e8c9d00d6031c18940fd867200e4199823b06b20d3c0b98de901fa0c4c0cf85bb0b6e0f5c2ad81110326298c24140fd80ce03f411d8cdb00720ccc1ac8239069d03f601c823b07ae044462b80fd093e21340c940fd87ae04441f583b700ce0ce401c833304760d641a7815b024e21440b98de901fa0404426803703260ffc21e828b08ae0d1403e8053147628f46df89130dd611442c582e90abe1e0408a88250446087c2c0807b0a4e1ff20c9c333006e0ffc0d98193051506ce01b829500720ccc0ad812710a2) (ReplayFast.packedGroup 6 0x19c26885b51ae603546f0811f066e093c025401d800a3274342800101da00ac8948017070203741eb8039197e00740128115007a21940bf8598804b1f04342846109a2003c0cc8c850f35007600283d7197e3274342800101da00ac89480170702031406e8039003a0e3407d8a37146a03fc68f895d10ca1664417837b18062fa45c28b9d0a36033c0c8401d800a3274342800101da00ac89480170702031406e853d07ae0edc01c80150b761f2c0f080670932154c26881990d2a172c12d801d007a21943a68599104a22b41258db2803b32fc50b8cd700fe2b5c5468b8f004a2e9a00bc8f5000344846998005193a000421e868501ba0f5c1db802b00720c64417838d1662300c5f480f91739000600b88531a660dd400b8005193a1a1406e853d07ae0edc01580390522051c0e68015007e285c66b801b00861e1c00e8ba9177a2c945d88b91175a054c07d841120fe34447a78000803b285c00d8cd71432257c1ba802f005a013c05183ff003a15bc7158b968087285c66b806d00862ef2036ca170036335c0e68375005e00b4021804f974e2f445f98c0d07f61a5c896907f1e9e12e4000404390a2020a01fc851007900be50b8a2319ae244c01680fb221e113a00ac685002a01dc2db402d96562c8c1d58b3a803b102420383ff05b22e5c4bc8a4b01a6148200bd121000a327434280dd005634cc01680171a6600141eb8cbf193a1a1406e83b7005600e4017801d181a2f445de8c1716760964054402f802e001464e868507d21184268800f033201b200bc005193a1a1406e802b1a66005c016c43d009d00760218318802f00e4015800507ae327434280dd1a66013c29e83b7109e22cc1ba803d144234b400e8a231226285c66b8a1912ba32fc08c801717a22ef40548b3a802f22948f283e3089a113c0d5809c802b00542db4005a24200fc00281b5005a031406b831720fa18643d381a7005600e403a802f0cfa12b46f486870d0a22240f585b9002e12546f690b1014a03a405581a502a217540c684f6814b03bc4328a1719ae316c07d8c42807f448401c802b005e19f45b5802d007e21446f4927701b628846df8a1719ae28644af84ad0ca6214c06880f50d52028c31987d50a2231c201fd121005a00bc5b584ad0cfa194c01580fd197e20bc6018c17020233c2017cf29005b4484002802b005a03143d3802f036a41dc6db907d007e194c2568075014a213c1c690b101c102968bd810101f501d61fb903f197d00fe01691a3000900b60168db700ea37a40528853007d029603a8de9095a194c002802d005e36dc01580a524ee03d41b98003105e300c8ac82c702e10296027802a80eb00b4002843300e9028e7f888a30d322f9a03ac005005a00bc03a8db7005600e425f8dfb01460c4c1b2885101b604648bd882f142e05548c48e4a814716dc2dd84f3062e0c4c1b7824d0e9608d203ac005005a00bc6db802b0072225444c80a30b6e16ec4078801092a13cc18b8067028605040f381d50e96036c8bd882f142e304492c91b7181d019e0078ecf098100be33e86110b6d00b60178853000a019c6db802f014a194c256802b005a0e344278075020328d44af882f040a1a64601402d8b6212b421e811d005a0e1c03d878109960a1c2cd84e70915036e8588865105e0c2a03ac03124a2301a033c075005f001401580391a660dcc0338db7014a194c2568de90b6216b493b804701ea00bc06d88650e9a20bc18c850f180645645ce858b0721036e1b98a171442335c00d8dbf010603443b5836b1c5500be0158d33000a36dc0528653095a019c6f4927701ea0dcc34285ad0072047403d80db10ca1d3401790b081b7286450b8a2112be335c6df80db01a103d66068bbd182e2cec5ac8155160d036e07d86a914bd03465f381550649020e92680fb253a054a033cd3306e6031c015803900ce21943a6804f19f22852033cd3306e600ac50b8a2119ae316c6df80a50ca612b40338125197e055407d80d080cf029425685ad0d0a001408e802d00f60e1c3c0802f0469013e417838d1662013c5f4402f899a04f42cd84e6802b0b4416285b2800b44840178de9000a1f0c5b586850d0e12b433e802b0072005406287a7026e166400b806722463d649b0907680cf32fc1c08116802f38e4140844900e202540a784d700cd0056002802f002a005c429802f002a2dac01f8de8802f37a43e18b6b0cfa0a442dc8f5909b64d8418b4015800a00bc00a8853005e001400a8de90f86046c03d847d0cfa0dd45b584ad0ca600ac01c80fd109e32fc01e8a171442335c62d8d2d1b7e0074041801719e2034682c86e6810732fc6068b2f17062e6c3ff8c051a4a034200acde90d0e19f43e1811b00f60404041903b06ea1e1c5b584ad0ca600ac01c80db02aa0054428803d09ba2864245895f0a2218ca00ac67d095a134c6f486870202072c5b580fd01ea10e400a81a08203321473590950a5a09ec00640db86ea30345e28bb117ce2cbc601875b214e1aa43528a17003635fc1f74005a2420012056c431029d00160178b6b0d0a1a1c6f484ad0cfa194c0158039000a03143d381370b3202b489184a901b60464080815d17be057a080ccbf142e335c678838c81b72a540c18448815b16641c088651432285c4af8cd7015a32fc08040ad8892382c09583f701f6)))) (q (q (ReplayFast.packedGroup 6 0x1ca42dd82b900f6168c2558f88806702ac23681c107be031c0bd85bb20d600ca092c5f30155048e05581b906c63a0c236896f063a129427a855f033616ea090c0ab06c63a0c4b7831d094a12ec4ff83a8804702ac2ff873b14d601a418e83dd03ee23dc4b782ff195a0af416d91ed00460ae435e8c970b62328c5e58708823f02ac08d83631d0625bc18e84bb091d047603d91ec823702ac1bb86051d2d01e618280aa8033006403c800c82331ac420988a6820b1dcc30082a109463d340bb850f0b42041204ac8310129018e45f8062822f02bc301807680c7020c05c88bf00ee025c4cc809a805b023403f807701a2082200bc02d002e08d2016c46d05de214c2ff8fb3090e00b408b84d10232015c2228d3f00c61752016c46d10a617fc243802c823325bc0b78fc0822f11b42ff848718b200b208ac7e900c9043e25b806a821b033c04680d31c12027a044ca5d0455005e2368019003a01e400b40018002022205ac0010169042e0008178820b000427541018002140207ec001087d03ee000832281f3000418f40618002018207ac00105a903ce00092f681e300045df40ed800237da074c00117ad038e000843681c300048d840dd80023bfa06dc0012451035e0008c6a81a700048b340d1800247a2067c0010729030e0008a82817b000490d40b980024982058c001070902be00092548157000419340a980020e0a052c00106fd028e000900c81430004544409f8002308a04ec001057d026e0008b8c80430004010409980022eea04bc001167102560008be0811b000460e40878002302a041c001185501fe0008bce80ef00045f8407580022d5a038c0011749009625d87b7004901b600e83af227208941d0846b0875017e2ff846d090e3db480d88530059014e000810e806b18443b585a500a6017c84782bb056a20a43f981bb006901963ce8aa710460b4c1814063821a1c2202fc8f70ed6014c2d28f09211d00fe0e0803e80a71dac30880f324f6011c3f9810b1c06013e17c800c803b050c71d801c807f0f3c01f40438eb20162000c00719ea000201fc22508ed00e61bb81bd018204a2019c49d028100c61d0812309820524006402d89a2130422280f080030004003402b8762229200cc1490922130200bc8e9001900560a084c080230a240a24001802e000400c8011002a20cc0824019802e00541d34017802a005c00c8163002e0cd400c8037002a0d14000826b0666005c01987bb1a3a00ac08883b907fe00b45718a3512ba0e6c13487a10f3a245c40380a10e46129426b402d800200641358333005604441dc8015002e00cc3dd8037095a00c479182331bc6025c24e802d0072214c1a7823306660ffc1e48065007b262c3ea895d21bd00e63dd877504424eb46eb814126c2130476390f5074100b601b811107fe0a541a28357051500ae00a801700661eec00c8037068a0ccc01c8233005600b442982dd009a0d3c3ba93ad0e4607cc2528de90f7900b600a8019068a00dc019802b0d32005c01c82330f760a54000828b070212f485581a901fe0fdc51b80a3005a4f1471c87d5219a0f6c73981f90eea3902019c019006e0ccc004832d006604441ff8169109e006401b8333006604441ff800104d60ee41968015068a005c145807d00a60b5c51b8a35147608ec07f895d1b7e0e3c1cd812b04da09c409784ad00ce16ec0618af28067006401b8015002e00e400f8009065a08cc1a282950f8a00f40198134807b005400b80190466007c01e832d000209ac19980af069e1d6454880b0807b0cb404383448033000400c88330021006618c8833003100be095805e8033005c3e2802f0002005400c8b7516d22db41a9803d16ba00fc5718a371a3e21943aa8428807f00f400a801700021f141a9802f095a22641db803f0946018c141403f96ea2d741ff8b6d16d200645b0875510ca02a450b8b1f19ae3a2434a808d098213443028f49236a065422285d4807b005400b80010f8a0d4c5b4802f003200f42148b7516da1d544328a1719ae006c6c390ab1dd100f600a801700021f141a9802f16da0064015932308522dd43aa8865143e285c6418cd7041222945b288530d8500be419802e8073005c3b187c50142363456f820b0002214486688991bd2047404c82b10556213c07180711af202546d5402f802e082c3e2887715be000400a801916ea2d845b48353005e2d741ff80310d3233c451b8a35131a347c4af8dc300062cf431e812b10a21d8c3e28dd701422b7c11080bd00022d745ba8b5b1d4a033c05540318ec61f140508d8d15be082c25688990f0a0adc002816b029637b43f484c10b9613643a5402f802e082c00a800110a2433444c8de90d0e16ac2d8809912a20ca413f402d914e0fdc14e402b895a1ed444c90cd004b1184007801d817205246424017800204ea00ac67d11d60004666813a800b05d40b580670b7500060008d33013500068908319000a3274342800101da031406e83d7003a294c00a87c1025a4d8200ac0390056001464e868501ba00040769129002e0e0400e803f142e006c66b836707ae005408a83f7004a05540168bf31e722e5a016c1550a36033c19b8851040600c404f8c1f05d62f42012cc0d07fe2e6a00ac001003a0d9c5298017000a3274342912901da031406e83e907ae00542dd87cb03c2) (q (ReplayFast.packedGroup 6 0x2b7c819824880af02ac30580c52246015c25291de814302ac3d9896f07aa050c060906b1c6901b605580c90f4e12ec1324063815e02aa007c0eb001d0146055809d0de601b43d98063003a099c02280b700a23212036c0ab0ee6183c829903300d6050c060906b0cc50066055846d24c5003e055801d001e006423081e480c702ac00e8289170e40cc3db8106802b005411a405b8156003496a8006802b02ac1e5806c801b003400a806303b2022c02d80528127124c0554063801a00540938062802b041400a800d105a213405040718bfe29aa00ac093002a01c400640158126003400a882d014301d41a5809a802b005401d80528127214400a406580ea0d7c04b4015801a00540328071905a02641a3809a80cb005400680f900c720b402fc09906b601d2022c79b0f3a0194230846b1b9644da00ac00d105a005404b835f069a01d407c809a802b02ac416800d002a026c1a580e300e900560558045105a005400380ab00fe021c2fb88530f4e034c87680530006030c09084a513a20ea44af8cb6803723dc02f400d814202ac038882d001a029404180cf012601dc00d807f0bce014c06d80dd008a018a00dc071014a033c45e800d0036001a050c849001901c6006884900e1024e427800c80e320b4041800d00a6028403f80f101b6026c05c8093000e02ac416809900e200344278077022e179c07380d9146e025c68f81091b8601d2049c07f007601d40258761012a1d8c0148adf012601ac50b803910c903c602980a1000e02ac00680350ec600a456f806b018e12dc2dd849d00ce001483540dd8066001a06dc8510019028602982110019024e66b8603109e01da048c09d06d203da033c14100cd01e605583770c2a3a5a024c0ab09fe0ae408785ba807702ac3b1902a807302ac2eb803907e100ce0558adf21da1d8c014806b018e41ac01984b7062616dc1bb884f052100d63b180290fd2277476b8f3709b20d544278e2f0e9500a682980aa803702ac01a80291b690036006882d0126006c01d80530122213442580dc8077006c4168093013202340068127012e014c02d809b0202024403f884b031201da00dc079105a024c04c800d00de027c038808d01420b2c0588087009201d43ab80db012e03c407e80f5143e285c5108a231a02320c62d801b1a5a36fc489913f1bb6014c07d807f008204cc85581810076062c0b083fd1d860bec0c240fb81fa03c404b8087016213843b98007195e01dc34b8a451bca067407d40db905a012403a8087012602c4046800d0596018403f85f71b86285c62d801b01b642ac051c85300ed018621a8052809302ac4168087012602c404c808d001a049c04b80f101fa014c0fa877500c201fc0248755139e285c5118c5b1226016c0808d47014501863ba8097013201c416580610136001c6578d4d00ed049e0558053015f04240034093905a02340068093109a026c0578097020a01d4029809100fe35c40038119804601da082c0ab01c7177c02940af815601160228006812702ac416808d001a021c049807f00a6177c03a80af012e213404d8d710167212c03b40af80fe17dc3aa82cb109a026c1068007023601dc34b805c812702ac043808d0596005404b80530bbe01d4023884d0136001c08282f500ed018618680aa80b7095c0554015827202aa006c0ab105a020c07180af013201c404680a500a60034003805b00fe1d5400a809b012601d406d80dd041a207c02689930b7e21d404f808700c2288c3ea873b14d6273c0fb8097018a035c18b40938156014c071882d011a003400380a500e2020c057805b00fe00543aa8ca70212034404b92b7099d00560558257002a01d202dc007011a0284389877305de128c0438f3701a2027c02d8112802b02ac3ab8083014a00544e7812304aa025a00aca1719ae214c08b400d815620b404680e300a6001c00a800d0e9a1d543ab807f00ea0bbc65786f301d90036055882d002a026c003808301c602bc038808d014a014c00680d1013e133c40f8113146e01d43d28d1f0212024c093400d81560054003882d0106038c057808d014a014c3d98ca713fe036c03f80dd131a264c51b8a23001a048a00ac0ab000e20b404180e3015e0264038808d014a014c12b80750eae0054068809f1b061b5451b8d1f10ca175c173885301e50056055808d04ae01d43ab87b310a627fc03b807f01e6023c1ab8dc30986021c50f8a1704aa265c6418cd7012e0b3408c84e2801b121c2df86dd099e2b5c69287d50fc602cc3ce879b08de1184235817d001a0a1413d80eb002a01aa093c07f139e025a08ec0870d32228c51b8d1f02522192071c007015620b402985df00ea0234071802305de0114027807700fe025c6b8809a81c702ac41680530bbe01d4093808300e2023406780870d32038c04d89ad1b2e2b3a071c0ab105a020c09380870d32033c04680530bbe01d43ab885301c604744328d77018504a6071811b01f9049e416807100a6001c055808d0bbe01d43ab8083023e026c4d6881f1326027c51187b313fe01fc09180230469048e0678f3f010d047e091811f0241013e05588f706c606e4741896f063a129433d84f50b76157c03d851f0e521084187847508e606ec027411d81560d8c74186ce806700cc092896f024e02ac252849d0e3e0472093c0ab08da) (ReplayFast.packedGroup 6 0x2c1a7801700360cb40048025052a125c01389fa804b1dcc251801300b9006e0298019002a03bc0128234802f00340298019002a03bc01b87d5003e005c00e4019800e003401b811100360ccc1ff80a5002a0a2c02982330032360c51b8d93005600b61968009022500ae00687b3025627fc1a7849705290066007800d006e044400d833307fe0efc00a828b00a608cc3ea801f0f6604ac3ce879b13fe0d3c1348461052a01243ac84bd091a007400c846d04760fcc79589b9136e2574486802f073d007604e80cc8037001c02980ef002b001c006803700a6005400d801d003e0cb4052823300160d3c429802b05ba28dc6c9802d1d75006e0068015014a0ccc01b811107fe006c196800902d1006e007800d006e0054199811107fe0efc052805304661ecc0958853069e0b740ac83c9041a00f443a4015800e00340298105069e00dc119811f0036046c16e8345019e08ec10680030042044400a832d0012007c3c88a071b261cdc016c4590eb232bc14a4021801a014c082834f069208cc1068443006e103c1908875131e263400f87e10fc6340451b87b31fa627fc039829513021d64157400f804200360298007105a00b4007800d0416002c03f876100e900b6029800f001a20b4046875700ea002c04a401381720492007c007001e014c016884d002601c2016c007105a003c0598053001a004c016800b007e031c252882d011a003c426809b00ea08340228047012e17ac06c8d710b8a01fc258877313ad00fe0068053001e2134022836f00b60b2c09780db0172017c01f8469015a029a01fc2cb075a0ebc14680a70102053a016c06f001d004e006800f083a048407b806d00a60114037884b11c2004c0658107015e039c6f581d71176021417c920101aa1bf401f896f2305004e00788e100de003420e812101ee0b2c0298045005a059c0c68e0512de004c0a7812701760a3403d80e6805b01b423b920105fe075c05780b91ce5003e0038053001e00b40388053001e0034060806d041601143b18adf005201ac42780b9017e02bc39085b90b7619fc148402d90a2003e03280a5105a0264046808300a60114006800b001e026c1b78063011a003400580750136083402287b3034627fc074810b03ba024c07d400f801e0114416809700ca02641ae80a5011a020c029802d013e01dc177807f0bfa01640514077905a020c02280fd010e219466c8134805b003c416805300ca029404c808d0106011404b87b310a627fc03b80f3011e429c3548eb8801f0034029800b105a019404c808d010600b404d800f00c7027c05e8d951c21003e022800d00c6003c076402d801a014c03280a5105a02640418045012e00944298077214e287c50b8c8319ae00b4177810c80cb20b40468083008a025c029800d018201d403280a9009e0bbc011809b00fe35c403b4065905a0114029800d0182019403a808d01060284055809b041a02dc06880e1023a1aa408c40b7811a003406080750136083403680450f66068c4ff80e90216077404980ae81570284416804500a6003406080650106105c062804f12de04743ea80e501a10286416804500a6003406080650106047c0778063004602f407e8ca880e30114006876300162b7c014836f018e01ac05c80a080631d8c09587b3001e027408a401d8f663f3c095801d001e02dc01883a10876153c06340698bfe03c4038405b80d2018407a400b80b61dd4055800b12de02e406e4025803a003c012809d019a03ac2158c8481f317fc07880f90126018403840ef823e08d202ec05d0b75003e0078091003a1b940074063804a00740639139076600c4140810e802301b4080841b0021015e02b80b480bb12ec25b80dd00c201aa022c00d008a0174028800680bb20b4022805d1092023202ec045059620b40988077010e1a5c077805300c601d4426809b0eae083402e843500fd04c6425804481571cbc05540e581ca02aa097c165015502d605a80aa811f023c055412d842a02aa095cca7015504a612480aa824f08bc055412384aa02aa084c109015504867ea80aa822f410c0554107a0d602aa082c5df015504062e480aa81f70c5405540f996f202aa07bc607015501ee03d80aa81eb40d405540f18e7602aa075d24f015503a64d780aa81cf382c05540e3a5aa02aa06eca950155036e1c380aa81a743b405540c9a26202aa063d0330155031682280aa81873a0c05540c19c0202aa05cc0c7015502be18b80aa81430c4c055409187a602aa036c3cb015501860fb80aa80bf07bc055405b83ea02aa028c0ab11be031493190fd0d9a382c975842f116a341a022c05b001a014c416804500a202bc04a405181560144022882d0106014c02d80a5011a018403f805f00ee03cc2f3800703520954074405f808a00340298057000d01460228019000d0116055882d01060034029806300b6017c03a80a5010e011434c8051011a1d8c014806100fe02443b081230f8e285c0648cd701d2229a028c0ab010e1d5c0038425016a01fc03b81231aee42aa022c00d00a6018c02d8051014201143b1802901210116006805300c6016c416805f00ea014403f87610246285c66b8a1f19060284022806d000d011604e8083014a03a405e88a50faa011205bc09d003a3f3c022821d07421e6421d40af815621443b19053018a))) (q (q (ReplayFast.packedGroup 5 0x1a484781c104760a2c2dd817b06e2127409f811080070034000805304161d8c0098adf01a6212401b811705ba00a4035803b009600e41a78033019e032411d800305160a4406c83710b6e2334088816d09f1000e4278001800e003402980110516000c000833304660bbc14a801505ba002411d808b1ae206241a783f900150026006801505ba08cc008828b0006014c1778295097a0004199800900a204240889279069d002e0058110802b21340044003801a003c000833300120b2c1198345016219640298011051601f411889d113da42ac14a8435001a01f41a2823b06e6366a000c00d0466014c082834f0002002442682dd00060a2c003800d00f20bbc11d8d710529000e00080530046001a000c007001a00240088053020a0d3c119884d05ba003c006807d05160b2c1a286590006081400089df052a263421280df047500464258009800e003c00680150012014c01b823300160d3c00880a5002e007c129834505de0a54081800f001a014c01b8009002e007c12983450022005400580690122018442980da802f003400880a5002a014c005834f001200dc11987b313fe0a543ac801705161aa425e801900361f54569401b801a0a2c3d989ff14ba41e48478c59025a0fcc1fb81a88033003401b86a90f6627fc14a80a5068a007485587d51d61005e0068233002a014c005834f0f6600441998009006e015c42982dd03460dbc07480f9009a0d12008c00f001a0054029800b069e002401b823301c60044196801f04a60d141778023052a00841454011801a0024029803704661ecc4ff8017001a0054029800b069e038c11d87b313fe0a5402082330eb2002401b802310a60d1406782dd0d3208341a480190faa32144518011146e32b402a906880331e6c0728ec7044a46640618088802b001c006811100a600dc119801b002a0ccc0528d83146e26346c98025005600641454025801a00dc1ff802c80330034199805302560d3c42983c8802b003c006801b0012014c01b8233020a005400c834f05160cb4129834505de01e414a802187e6010a00dc00d0222002402980370466007c3d9812b13fe0d3c14a8019066602941ff801b051612f430181a9146e0e041f9898d02460f2200dc00d006e007c00c833300a604ac1a787d50222002400d85ff00d203c4030885301ae036a00dc00f001a0d1405a869915de08ea00cc00d00a61ecc4ff8009006e08cc00a80178516005c00687b313fe0a54095834f00f2013c11d8d7105b9005e006800f05161aa414a82a706890056006811100a6214c011811b05ba0d14067802104750026003800d0032005414580530466) (ReplayFast.packedGroup 2 0x3e0008849001a003c0018345066600dc00482dd0022361c34c823114690046000805315be1d8c014806b002612dc2dd849d0016019c00281068017000c0008053041600c401a400990a20002001c00d0002014c56f8763005201ac009820b007600cc069834f0096041c08b803910920b7401b800300f2)) (q (ReplayFast.packedGroup 1 0xc199820b052a004c01b80a50d52002416e89fd146e03fc17690fd0475001602980010ec600a4007908f00062b7c03580130596002400580050251) (ReplayFast.packedGroup 0 0x1c0008849001a014c00087630052003c034828b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457641 : (runProg 6 (evenMask 217) (s2457641,get4 s2457641 0) p2457641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h120 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457641 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2887 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z3791,Z897,Z897⟩,⟨Z1539,Z4139,Z1539,Z1539⟩,Z2251⟩,⟨⟨(R u71 Z311 71),(R u58 Z3175 58),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3929,Z1039,Z1039⟩,(R u1 Z1653 1),Z2369⟩,⟨⟨Z537,Z3320,Z537,Z537⟩,⟨(R u120 Z1207 120),Z3999,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1841,Z2473⟩,⟨⟨(R u7 Z694 7),Z3550,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1418,Z4068,Z1418,Z1418⟩,(R u71 Z2000 71),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2906 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3863,Z928,Z928⟩,⟨Z1566,Z4159,Z1566,Z1566⟩,Z2268⟩,⟨⟨(R u1 Z379 1),Z3231,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z3948,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2389⟩,⟨⟨Z575,Z3378,Z575,Z575⟩,⟨(R (R Z1344 u25 25) u59 59),Z4017,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1880,Z2586⟩,⟨⟨Z735,Z3613,Z735,Z735⟩,⟨(R (R Z1453 u25 25) u61 61),Z4085,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u120 Z2049 120),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z161,(R u123 (R u121 Z3026 121) 123),Z161,Z161⟩,⟨Z973,Z3896,Z973,Z973⟩,Z1586,Z2306⟩,⟨⟨Z459,Z3267,Z459,Z459⟩,⟨(R u7 Z1113 7),Z3965,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,Z2415⟩,⟨⟨Z613,Z3432,Z613,Z613⟩,⟨Z1379,Z4034,Z1379,Z1379⟩,(R u6 Z1915 6),(R u123 Z2628 123)⟩,⟨⟨Z781,Z3661,Z781,Z781⟩,⟨Z1488,Z4103,Z1488,Z1488⟩,(R (R Z2191 u41 41) u59 59),Z2787⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u58 Z3067 58),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z3913,Z1000,Z1000⟩,Z1619,Z2341⟩,⟨⟨Z495,(R u120 Z3299 120),Z495,Z495⟩,⟨(R u71 Z1153 71),Z3983,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,Z2444⟩,⟨⟨(R u6 Z650 6),Z3489,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1399,Z4051,Z1399,Z1399⟩,Z1958,Z2667⟩,⟨⟨Z860,Z3739,Z860,Z860⟩,⟨Z1520,Z4121,Z1520,Z1520⟩,Z2228,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2891 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z3806,Z903,Z903⟩,⟨Z1544,Z4144,Z1544,Z1544⟩,Z2255⟩,⟨⟨Z315,Z3198,Z315,Z315⟩,⟨Z1048,Z3935,Z1048,Z1048⟩,(R u65 Z1679 65),Z2376⟩,⟨⟨Z552,Z3328,Z552,Z552⟩,⟨Z1306,Z4003,Z1306,Z1306⟩,Z1848,Z2483⟩,⟨⟨(R u7 Z703 7),Z3572,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1422,Z4072,Z1422,Z1422⟩,Z2005,Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2910 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z3873,Z935,Z935⟩,⟨Z1571,Z4166,Z1571,Z1571⟩,Z2274⟩,⟨⟨(R u65 Z405 65),(R Z3236 u59 59),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z3953,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1742,Z2394⟩,⟨⟨Z579,Z3385,Z579,Z579⟩,⟨(R (R Z1348 u25 25) u59 59),Z4021,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1886,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z752,Z3618,Z752,Z752⟩,⟨Z1462,Z4090,Z1462,Z1462⟩,Z2117,Z2759⟩⟩,⟨⟨⟨Z189,(R u123 (R u121 Z3036 121) 123),Z189,Z189⟩,⟨Z977,Z3901,Z977,Z977⟩,Z1601,(R Z2324 u105 105)⟩,⟨⟨Z468,Z3274,Z468,Z468⟩,⟨(R u7 Z1122 7),Z3969,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,Z2420⟩,⟨⟨Z622,Z3437,Z622,Z622⟩,⟨Z1383,Z4038,Z1383,Z1383⟩,(R u6 Z1925 6),(R u123 Z2640 123)⟩,⟨⟨Z789,Z3689,Z789,Z789⟩,⟨Z1506,Z4107,Z1506,Z1506⟩,(R (R Z2196 u41 41) u59 59),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u123 Z3084 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3917,Z1004,Z1004⟩,Z1626,Z2356⟩,⟨⟨Z504,Z3303,Z504,Z504⟩,⟨Z1163,Z3987,Z1163,Z1163⟩,Z1820,Z2459⟩,⟨⟨(R u70 Z664 70),Z3505,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1405,Z4055,Z1405,Z1405⟩,(R u7 Z1968 7),(R u120 Z2678 120)⟩,⟨⟨Z875,Z3757,Z875,Z875⟩,⟨Z1526,Z4125,Z1526,Z1526⟩,Z2232,(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2897 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3824,Z911,Z911⟩,⟨Z1549,Z4148,Z1549,Z1549⟩,Z2260⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z3940,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1718,Z2380⟩,⟨⟨Z560,Z3337,Z560,Z560⟩,⟨(R (R Z1317 u89 89) u122 122),Z4009,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1852,Z2487⟩,⟨⟨(R u71 Z720 71),Z3578,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1427,Z4077,Z1427,Z1427⟩,(R Z2034 u56 56),(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u58 (R u57 Z2949 57) 58),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z948,Z3880,Z948,Z948⟩,Z1576,Z2291⟩,⟨⟨Z433,Z3247,Z433,Z433⟩,⟨(R u70 Z1095 70),Z3957,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2401⟩,⟨⟨Z596,Z3403,Z596,Z596⟩,⟨(R u123 Z1366 123),Z4025,(R u123 Z1366 123),(R u123 Z1366 123)⟩,Z1895,Z2601⟩,⟨⟨Z761,Z3633,Z761,Z761⟩,⟨(R Z1478 u125 125),Z4094,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2161,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 (R u121 Z3040 121) 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3905,Z981,Z981⟩,Z1611,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z477,Z3283,Z477,Z477⟩,⟨Z1132,Z3975,Z1132,Z1132⟩,Z1778,Z2429⟩,⟨⟨(R Z630 u69 69),Z3445,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1387,Z4042,Z1387,Z1387⟩,(R u70 Z1941 70),Z2650⟩,⟨⟨(R u1 Z804 1),Z3718,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1511,Z4112,Z1511,Z1511⟩,(R u123 Z2206 123),Z2797⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u123 Z3088 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,Z3921,Z1022,Z1022⟩,Z1634,Z2360⟩,⟨⟨Z521,(R u120 Z3307 120),Z521,Z521⟩,⟨(R Z1187 u56 56),Z3991,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1825,Z2464⟩,⟨⟨(R u70 Z673 70),Z3512,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1410,Z4060,Z1410,Z1410⟩,(R u7 Z1978 7),(R u120 Z2684 120)⟩,⟨⟨Z882,Z3762,Z882,Z882⟩,⟨Z1531,Z4130,Z1531,Z1531⟩,Z2236,(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2902 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z3859,Z921,Z921⟩,⟨Z1562,Z4153,Z1562,Z1562⟩,Z2264⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z3944,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1724,Z2385⟩,⟨⟨Z568,Z3372,Z568,Z568⟩,⟨(R Z1321 u122 122),Z4013,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1869,(R Z2564 u49 49)⟩,⟨⟨(R u71 Z727 71),Z3591,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1442,Z4081,Z1442,Z1442⟩,Z2042,Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u58 (R u57 Z2953 57) 58),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z3884,Z958,Z958⟩,Z1582,(R Z2300 u61 61)⟩,⟨⟨Z451,Z3257,Z451,Z451⟩,⟨(R u70 Z1102 70),Z3961,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,Z2411⟩,⟨⟨Z607,Z3422,Z607,Z607⟩,⟨Z1375,Z4030,Z1375,Z1375⟩,(R Z1903 u69 69),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z772,Z3653,Z772,Z772⟩,⟨Z1482,Z4099,Z1482,Z1482⟩,(R (R Z2167 u105 105) u122 122),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u58 Z3063 58),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z988,Z3909,Z988,Z988⟩,Z1615,Z2332⟩,⟨⟨Z484,Z3294,Z484,Z484⟩,⟨(R u71 Z1146 71),Z3979,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1795,Z2433⟩,⟨⟨(R u6 Z638 6),Z3470,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1392,Z4047,Z1392,Z1392⟩,(R u70 Z1949 70),Z2657⟩,⟨⟨(R u65 Z830 65),Z3724,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1516,Z4116,Z1516,Z1516⟩,Z2224,Z2818⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3104 u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3925,Z1032,Z1032⟩,Z1638,Z2365⟩,⟨⟨Z526,Z3313,Z526,Z526⟩,⟨(R u120 Z1198 120),Z3995,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1833,Z2468⟩,⟨⟨(R u70 Z679 70),Z3531,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1414,Z4064,Z1414,Z1414⟩,(R u71 Z1993 71),Z2688⟩,⟨⟨Z892,Z3784,Z892,Z892⟩,⟨Z1535,Z4134,Z1535,Z1535⟩,Z2241,(R u120 Z2841 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2888 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z3792,Z898,Z898⟩,⟨Z1540,Z4140,Z1540,Z1540⟩,Z2252⟩,⟨⟨(R u71 Z312 71),(R u58 Z3176 58),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3930,Z1041,Z1041⟩,(R (R Z1661 u41 41) u49 49),Z2371⟩,⟨⟨Z549,Z3321,Z549,Z549⟩,⟨Z1210,Z4000,Z1210,Z1210⟩,Z1842,Z2476⟩,⟨⟨(R u7 Z695 7),Z3563,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1419,Z4069,Z1419,Z1419⟩,(R u71 Z2002 71),Z2693⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2907 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z3864,Z929,Z929⟩,⟨Z1567,Z4160,Z1567,Z1567⟩,Z2269⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R (R Z3232 u59 59) u61 61),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1076 6),Z3949,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,Z2390⟩,⟨⟨Z576,Z3380,Z576,Z576⟩,⟨(R (R Z1345 u25 25) u59 59),Z4018,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1881,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z739,Z3614,Z739,Z739⟩,⟨(R (R Z1454 u25 25) u61 61),Z4087,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u120 Z2051 120),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z164,(R u123 (R u121 Z3027 121) 123),Z164,Z164⟩,⟨Z974,Z3897,Z974,Z974⟩,Z1587,Z2311⟩,⟨⟨Z460,Z3268,Z460,Z460⟩,⟨(R u7 Z1116 7),Z3966,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2416⟩,⟨⟨Z616,Z3433,Z616,Z616⟩,⟨Z1380,Z4035,Z1380,Z1380⟩,(R u6 Z1918 6),(R u123 Z2629 123)⟩,⟨⟨Z784,Z3663,Z784,Z784⟩,⟨Z1492,Z4104,Z1492,Z1492⟩,(R (R Z2193 u41 41) u59 59),Z2788⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u58 Z3068 58),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z3914,Z1001,Z1001⟩,Z1620,Z2342⟩,⟨⟨Z500,Z3300,Z500,Z500⟩,⟨(R u71 Z1155 71),Z3984,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,Z2456⟩,⟨⟨(R u6 Z653 6),Z3498,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1402,Z4052,Z1402,Z1402⟩,(R u7 Z1962 7),(R u120 Z2674 120)⟩,⟨⟨Z870,Z3741,Z870,Z870⟩,⟨Z1522,Z4122,Z1522,Z1522⟩,Z2229,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2892 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3810,Z905,Z905⟩,⟨Z1545,Z4145,Z1545,Z1545⟩,Z2256⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3199,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z3936,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2377⟩,⟨⟨Z553,Z3331,Z553,Z553⟩,⟨Z1307,Z4004,Z1307,Z1307⟩,Z1849,Z2484⟩,⟨⟨(R u7 Z704 7),Z3574,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1423,Z4074,Z1423,Z1423⟩,Z2011,Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2911 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3874,Z937,Z937⟩,⟨Z1572,Z4167,Z1572,Z1572⟩,Z2275⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3237 u59 59) u61 61),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z3954,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1743,Z2395⟩,⟨⟨Z580,Z3386,Z580,Z580⟩,⟨(R u123 Z1355 123),Z4022,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z1889,(R Z2593 u122 122)⟩,⟨⟨Z755,Z3619,Z755,Z755⟩,⟨Z1468,Z4091,Z1468,Z1468⟩,Z2154,Z2760⟩⟩,⟨⟨⟨Z190,(R u123 (R u121 Z3037 121) 123),Z190,Z190⟩,⟨Z978,Z3902,Z978,Z978⟩,Z1607,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z469,Z3276,Z469,Z469⟩,⟨(R u7 Z1127 7),Z3970,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1774,Z2421⟩,⟨⟨Z625,Z3439,Z625,Z625⟩,⟨Z1384,Z4039,Z1384,Z1384⟩,(R u70 Z1935 70),(R Z2643 u113 113)⟩,⟨⟨Z791,Z3690,Z791,Z791⟩,⟨Z1508,Z4108,Z1508,Z1508⟩,Z2201,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u123 Z3085 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1009,Z3918,Z1009,Z1009⟩,Z1627,Z2357⟩,⟨⟨Z506,(R u120 Z3304 120),Z506,Z506⟩,⟨Z1168,Z3988,Z1168,Z1168⟩,Z1821,Z2460⟩,⟨⟨(R u70 Z667 70),Z3508,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1406,Z4056,Z1406,Z1406⟩,(R u7 Z1971 7),(R u120 Z2679 120)⟩,⟨⟨Z876,Z3758,Z876,Z876⟩,⟨Z1528,Z4126,Z1528,Z1528⟩,Z2233,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2899 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z3830,Z913,Z913⟩,⟨Z1550,Z4150,Z1550,Z1550⟩,Z2261⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z3941,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1720,Z2381⟩,⟨⟨Z563,Z3339,Z563,Z563⟩,⟨(R (R Z1318 u89 89) u122 122),Z4010,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1860,Z2541⟩,⟨⟨(R u71 Z721 71),Z3579,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1428,Z4078,Z1428,Z1428⟩,(R Z2035 u56 56),(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u58 (R u57 Z2950 57) 58),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,Z3881,Z949,Z949⟩,Z1578,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z446,(R u123 Z3254 123),Z446,Z446⟩,⟨(R u70 Z1097 70),Z3958,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1747,Z2404⟩,⟨⟨Z599,Z3412,Z599,Z599⟩,⟨(R u123 Z1367 123),Z4026,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R Z1900 u69 69),Z2613⟩,⟨⟨Z763,Z3645,Z763,Z763⟩,⟨(R (R Z1479 u89 89) u125 125),Z4095,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2164 u105 105) u122 122),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u123 (R u121 Z3041 121) 123),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z983,Z3906,Z983,Z983⟩,Z1612,Z2329⟩,⟨⟨Z478,Z3291,Z478,Z478⟩,⟨(R u71 Z1139 71),Z3976,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2430⟩,⟨⟨(R Z631 u69 69),Z3446,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1388,Z4043,Z1388,Z1388⟩,(R u70 Z1944 70),Z2651⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3719,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1512,Z4113,Z1512,Z1512⟩,(R u123 Z2213 123),Z2804⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3095,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z3922,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,Z2361⟩,⟨⟨Z522,(R u120 Z3308 120),Z522,Z522⟩,⟨(R u120 Z1193 120),Z3992,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1827,Z2465⟩,⟨⟨(R u70 Z674 70),Z3515,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1411,Z4061,Z1411,Z1411⟩,Z1979,(R u120 Z2685 120)⟩,⟨⟨Z884,Z3763,Z884,Z884⟩,⟨Z1532,Z4131,Z1532,Z1532⟩,Z2237,(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z2903 120),Z35,Z35⟩,⟨Z924,Z3860,Z924,Z924⟩,⟨Z1563,Z4155,Z1563,Z1563⟩,Z2265⟩,⟨⟨Z368,(R Z3210 u122 122),Z368,Z368⟩,⟨(R u6 Z1069 6),Z3945,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,Z2386⟩,⟨⟨Z569,Z3373,Z569,Z569⟩,⟨Z1322,Z4014,Z1322,Z1322⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨(R u71 Z729 71),Z3593,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4082,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u120 Z2043 120),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u58 (R u57 Z2954 57) 58),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z960,Z3885,Z960,Z960⟩,Z1583,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z453,(R Z3261 u125 125),Z453,Z453⟩,⟨(R u70 Z1103 70),Z3962,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,Z2412⟩,⟨⟨Z609,Z3424,Z609,Z609⟩,⟨Z1376,Z4031,Z1376,Z1376⟩,(R Z1904 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z775,Z3656,Z775,Z775⟩,⟨Z1483,Z4100,Z1483,Z1483⟩,(R (R Z2168 u105 105) u122 122),Z2784⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u58 Z3064 58),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z994,Z3910,Z994,Z994⟩,Z1616,Z2333⟩,⟨⟨Z487,(R u120 Z3295 120),Z487,Z487⟩,⟨(R u71 Z1148 71),Z3980,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1796,Z2434⟩,⟨⟨(R u6 Z641 6),Z3472,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1393,Z4048,Z1393,Z1393⟩,(R u70 Z1950 70),Z2661⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3733,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1517,Z4117,Z1517,Z1517⟩,Z2225,Z2819⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3158,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3926,Z1034,Z1034⟩,Z1639,Z2366⟩,⟨⟨Z527,Z3317,Z527,Z527⟩,⟨Z1200,Z3996,Z1200,Z1200⟩,Z1836,Z2469⟩,⟨⟨Z682,Z3543,Z682,Z682⟩,⟨Z1415,Z4065,Z1415,Z1415⟩,(R u71 Z1994 71),Z2689⟩,⟨⟨Z894,Z3786,Z894,Z894⟩,⟨Z1536,Z4135,Z1536,Z1536⟩,Z2242,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2889 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z3803,Z900,Z900⟩,⟨Z1541,Z4141,Z1541,Z1541⟩,Z2253⟩,⟨⟨(R u71 Z313 71),(R u58 Z3177 58),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3933,Z1043,Z1043⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨Z550,Z3322,Z550,Z550⟩,⟨Z1269,Z4001,Z1269,Z1269⟩,Z1846,Z2479⟩,⟨⟨(R u7 Z697 7),Z3564,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1420,Z4070,Z1420,Z1420⟩,(R u71 Z2003 71),Z2697⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2908 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3866,Z931,Z931⟩,⟨Z1569,Z4161,Z1569,Z1569⟩,Z2270⟩,⟨⟨(R u65 Z396 65),(R (R Z3233 u59 59) u61 61),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z3950,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,Z2392⟩,⟨⟨Z577,Z3382,Z577,Z577⟩,⟨(R (R Z1346 u25 25) u59 59),Z4019,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1883,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z749,Z3615,Z749,Z749⟩,⟨Z1456,Z4088,Z1456,Z1456⟩,(R u120 Z2054 120),Z2753⟩⟩,⟨⟨⟨Z187,(R u123 (R u121 Z3028 121) 123),Z187,Z187⟩,⟨Z975,Z3899,Z975,Z975⟩,Z1593,Z2317⟩,⟨⟨Z463,Z3270,Z463,Z463⟩,⟨(R u7 Z1118 7),Z3967,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1769,Z2418⟩,⟨⟨Z618,Z3434,Z618,Z618⟩,⟨Z1381,Z4036,Z1381,Z1381⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨Z786,Z3670,Z786,Z786⟩,⟨Z1493,Z4105,Z1493,Z1493⟩,(R (R Z2194 u41 41) u59 59),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3077 u59 59),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z3915,Z1002,Z1002⟩,Z1621,Z2343⟩,⟨⟨Z501,(R u120 Z3301 120),Z501,Z501⟩,⟨(R u71 Z1156 71),Z3985,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1804,Z2457⟩,⟨⟨Z656,Z3500,Z656,Z656⟩,⟨Z1403,Z4053,Z1403,Z1403⟩,(R u7 Z1965 7),Z2676⟩,⟨⟨Z872,Z3742,Z872,Z872⟩,⟨Z1523,Z4123,Z1523,Z1523⟩,Z2230,(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2895 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3817,Z907,Z907⟩,⟨Z1546,Z4146,Z1546,Z1546⟩,Z2257⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3200,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z3937,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,Z2378⟩,⟨⟨Z554,Z3333,Z554,Z554⟩,⟨Z1309,Z4005,Z1309,Z1309⟩,Z1850,Z2485⟩,⟨⟨(R u71 Z714 71),Z3575,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1425,Z4075,Z1425,Z1425⟩,Z2016,Z2710⟩⟩,⟨⟨⟨Z88,(R u58 (R u57 Z2947 57) 58),Z88,Z88⟩,⟨Z945,Z3875,Z945,Z945⟩,Z1573,Z2276⟩,⟨⟨Z421,(R u123 Z3243 123),Z421,Z421⟩,⟨(R u70 Z1091 70),Z3955,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,Z2398⟩,⟨⟨Z584,Z3388,Z584,Z584⟩,⟨(R u123 Z1358 123),Z4023,(R u123 Z1358 123),(R u123 Z1358 123)⟩,Z1890,Z2594⟩,⟨⟨Z758,Z3620,Z758,Z758⟩,⟨(R (R Z1476 u89 89) u125 125),Z4092,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2156,Z2761⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u123 (R u121 Z3038 121) 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z3903,Z979,Z979⟩,Z1609,(R Z2326 u125 125)⟩,⟨⟨Z472,Z3277,Z472,Z472⟩,⟨(R u7 Z1129 7),Z3973,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,Z2422⟩,⟨⟨(R Z627 u69 69),Z3441,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1385,Z4040,Z1385,Z1385⟩,(R u70 Z1938 70),Z2647⟩,⟨⟨Z792,Z3696,Z792,Z792⟩,⟨Z1509,Z4110,Z1509,Z1509⟩,(R u123 Z2202 123),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u123 Z3086 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z3919,Z1013,Z1013⟩,Z1628,Z2358⟩,⟨⟨Z507,(R u120 Z3305 120),Z507,Z507⟩,⟨Z1174,Z3989,Z1174,Z1174⟩,Z1823,Z2461⟩,⟨⟨(R u70 Z668 70),Z3509,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1407,Z4057,Z1407,Z1407⟩,(R u7 Z1974 7),(R u120 Z2680 120)⟩,⟨⟨Z878,Z3759,Z878,Z878⟩,⟨Z1529,Z4127,Z1529,Z1529⟩,Z2234,(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2900 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z3854,Z916,Z916⟩,⟨Z1553,Z4151,Z1553,Z1553⟩,Z2262⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z3942,Z1057,Z1057⟩,Z1721,Z2382⟩,⟨⟨Z566,Z3341,Z566,Z566⟩,⟨(R (R Z1319 u89 89) u122 122),Z4011,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1863,(R u58 Z2552 58)⟩,⟨⟨(R u71 Z723 71),Z3581,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1431,Z4079,Z1431,Z1431⟩,Z2038,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u58 (R u57 Z2951 57) 58),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z3882,Z950,Z950⟩,Z1579,(R Z2298 u41 41)⟩,⟨⟨Z448,(R u123 Z3255 123),Z448,Z448⟩,⟨(R u70 Z1099 70),Z3959,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,Z2409⟩,⟨⟨(R Z601 u5 5),Z3413,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u123 Z1368 123),Z4027,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R Z1901 u69 69),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z769,Z3651,Z769,Z769⟩,⟨(R (R Z1480 u89 89) u125 125),Z4096,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2165 u105 105),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u123 Z3050 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z985,Z3907,Z985,Z985⟩,Z1613,Z2330⟩,⟨⟨Z480,(R u120 Z3292 120),Z480,Z480⟩,⟨(R u71 Z1142 71),Z3977,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,Z2431⟩,⟨⟨Z633,Z3458,Z633,Z633⟩,⟨Z1390,Z4045,Z1390,Z1390⟩,(R u70 Z1946 70),Z2655⟩,⟨⟨(R u65 Z821 65),Z3721,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1513,Z4114,Z1513,Z1513⟩,(R Z2218 u105 105),Z2806⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3096,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z3923,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,Z2362⟩,⟨⟨Z524,Z3309,Z524,Z524⟩,⟨Z1194,Z3993,Z1194,Z1194⟩,Z1828,Z2466⟩,⟨⟨(R u70 Z676 70),Z3519,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1412,Z4062,Z1412,Z1412⟩,(R u71 Z1988 71),(R u120 Z2686 120)⟩,⟨⟨Z886,Z3776,Z886,Z886⟩,⟨Z1533,Z4132,Z1533,Z1533⟩,Z2239,(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2904 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3861,Z925,Z925⟩,⟨Z1564,Z4156,Z1564,Z1564⟩,Z2266⟩,⟨⟨(R u1 Z370 1),Z3211,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z3946,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2387⟩,⟨⟨Z570,Z3375,Z570,Z570⟩,⟨Z1330,Z4015,Z1330,Z1330⟩,(R Z1875 u5 5),Z2580⟩,⟨⟨(R u71 Z730 71),Z3596,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4083,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u120 Z2045 120),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u58 (R u57 Z2955 57) 58),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,Z3886,Z961,Z961⟩,Z1584,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z454,Z3264,Z454,Z454⟩,⟨Z1105,Z3963,Z1105,Z1105⟩,Z1754,Z2413⟩,⟨⟨Z610,Z3425,Z610,Z610⟩,⟨Z1377,Z4032,Z1377,Z1377⟩,Z1905,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z777,Z3658,Z777,Z777⟩,⟨Z1484,Z4101,Z1484,Z1484⟩,(R Z2169 u122 122),Z2785⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u58 Z3065 58),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z3911,Z998,Z998⟩,Z1617,Z2335⟩,⟨⟨Z490,Z3297,Z490,Z490⟩,⟨(R u71 Z1150 71),Z3981,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1797,Z2435⟩,⟨⟨(R u6 Z642 6),Z3477,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1394,Z4049,Z1394,Z1394⟩,(R u70 Z1951 70),Z2662⟩,⟨⟨Z845,Z3735,Z845,Z845⟩,⟨Z1518,Z4118,Z1518,Z1518⟩,Z2226,Z2820⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u58 Z3169 58),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3927,Z1035,Z1035⟩,Z1640,Z2367⟩,⟨⟨Z533,Z3318,Z533,Z533⟩,⟨(R u120 Z1202 120),Z3997,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1837,Z2470⟩,⟨⟨Z686,Z3545,Z686,Z686⟩,⟨Z1416,Z4066,Z1416,Z1416⟩,(R u71 Z1997 71),(R u120 Z2690 120)⟩,⟨⟨Z895,Z3787,Z895,Z895⟩,⟨Z1537,Z4137,Z1537,Z1537⟩,Z2243,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2890 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z3805,Z902,Z902⟩,⟨Z1543,Z4142,Z1543,Z1543⟩,Z2254⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3182 u61 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3934,Z1045,Z1045⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨Z551,Z3324,Z551,Z551⟩,⟨(R Z1290 u25 25),Z4002,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1847,Z2482⟩,⟨⟨(R u7 Z700 7),Z3566,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1421,Z4071,Z1421,Z1421⟩,(R u71 Z2004 71),Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2909 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z3868,Z933,Z933⟩,⟨Z1570,Z4165,Z1570,Z1570⟩,Z2271⟩,⟨⟨(R u65 Z399 65),(R (R Z3234 u59 59) u61 61),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z3952,Z1079,Z1079⟩,Z1741,Z2393⟩,⟨⟨Z578,Z3384,Z578,Z578⟩,⟨(R Z1347 u59 59),Z4020,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1884,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z751,Z3616,Z751,Z751⟩,⟨Z1457,Z4089,Z1457,Z1457⟩,Z2059,Z2758⟩⟩,⟨⟨⟨Z188,(R u123 (R u121 Z3029 121) 123),Z188,Z188⟩,⟨Z976,Z3900,Z976,Z976⟩,Z1595,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z466,Z3271,Z466,Z466⟩,⟨(R u7 Z1120 7),Z3968,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1772,Z2419⟩,⟨⟨Z619,Z3436,Z619,Z619⟩,⟨Z1382,Z4037,Z1382,Z1382⟩,(R u6 Z1921 6),(R u123 Z2638 123)⟩,⟨⟨Z787,Z3686,Z787,Z787⟩,⟨Z1494,Z4106,Z1494,Z1494⟩,(R Z2195 u59 59),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 Z3083 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z3916,Z1003,Z1003⟩,Z1622,Z2354⟩,⟨⟨Z503,Z3302,Z503,Z503⟩,⟨Z1158,Z3986,Z1158,Z1158⟩,Z1805,Z2458⟩,⟨⟨(R u70 Z661 70),Z3501,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1404,Z4054,Z1404,Z1404⟩,(R u7 Z1967 7),Z2677⟩,⟨⟨Z873,Z3756,Z873,Z873⟩,⟨Z1525,Z4124,Z1525,Z1525⟩,Z2231,(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2896 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z3823,Z909,Z909⟩,⟨Z1547,Z4147,Z1547,Z1547⟩,Z2258⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3204,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z3938,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1696,Z2379⟩,⟨⟨Z557,Z3335,Z557,Z557⟩,⟨Z1312,Z4006,Z1312,Z1312⟩,Z1851,Z2486⟩,⟨⟨(R u71 Z717 71),Z3577,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1426,Z4076,Z1426,Z1426⟩,Z2022,Z2716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u58 (R u57 Z2948 57) 58),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z3876,Z947,Z947⟩,Z1575,Z2285⟩,⟨⟨Z424,(R u123 Z3244 123),Z424,Z424⟩,⟨(R u70 Z1093 70),Z3956,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1745,Z2399⟩,⟨⟨Z590,Z3390,Z590,Z590⟩,⟨Z1365,Z4024,Z1365,Z1365⟩,Z1892,Z2600⟩,⟨⟨Z760,Z3625,Z760,Z760⟩,⟨(R (R Z1477 u89 89) u125 125),Z4093,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2158,Z2762⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u123 (R u121 Z3039 121) 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z3904,Z980,Z980⟩,Z1610,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z474,Z3280,Z474,Z474⟩,⟨(R u7 Z1130 7),Z3974,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,Z2424⟩,⟨⟨(R Z628 u69 69),Z3443,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1386,Z4041,Z1386,Z1386⟩,(R u70 Z1940 70),Z2649⟩,⟨⟨(R u1 Z795 1),Z3716,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1510,Z4111,Z1510,Z1510⟩,Z2203,Z2796⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u123 Z3087 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z3920,Z1019,Z1019⟩,Z1629,Z2359⟩,⟨⟨Z510,Z3306,Z510,Z510⟩,⟨(R Z1186 u56 56),Z3990,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1824,Z2463⟩,⟨⟨(R u70 Z670 70),Z3510,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1409,Z4058,Z1409,Z1409⟩,(R u7 Z1977 7),Z2683⟩,⟨⟨Z880,Z3760,Z880,Z880⟩,⟨Z1530,Z4129,Z1530,Z1530⟩,Z2235,(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2901 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,Z3858,Z919,Z919⟩,⟨Z1561,Z4152,Z1561,Z1561⟩,Z2263⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3208 u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z3943,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1722,Z2383⟩,⟨⟨Z567,Z3351,Z567,Z567⟩,⟨(R (R Z1320 u89 89) u122 122),Z4012,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1866,(R u58 Z2561 58)⟩,⟨⟨(R u71 Z726 71),Z3589,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1436,Z4080,Z1436,Z1436⟩,(R u120 Z2040 120),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u58 (R u57 Z2952 57) 58),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,Z3883,Z951,Z951⟩,Z1581,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z450,(R u123 Z3256 123),Z450,Z450⟩,⟨(R u70 Z1100 70),Z3960,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,Z2410⟩,⟨⟨(R Z602 u5 5),Z3415,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1369 u89 89),Z4029,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R Z1902 u69 69),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z771,Z3652,Z771,Z771⟩,⟨Z1481,Z4097,Z1481,Z1481⟩,(R (R Z2166 u105 105) u122 122),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3052,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3908,Z986,Z986⟩,Z1614,Z2331⟩,⟨⟨Z481,Z3293,Z481,Z481⟩,⟨(R u71 Z1144 71),Z3978,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1794,Z2432⟩,⟨⟨(R u6 Z635 6),Z3469,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1391,Z4046,Z1391,Z1391⟩,(R u70 Z1947 70),Z2656⟩,⟨⟨(R u65 Z824 65),Z3722,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1514,Z4115,Z1514,Z1514⟩,Z2223,Z2817⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3098,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1031,Z3924,Z1031,Z1031⟩,Z1637,Z2363⟩,⟨⟨Z525,(R u120 Z3310 120),Z525,Z525⟩,⟨(R u120 Z1196 120),Z3994,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1829,Z2467⟩,⟨⟨(R u70 Z677 70),Z3522,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1413,Z4063,Z1413,Z1413⟩,(R u71 Z1991 71),Z2687⟩,⟨⟨Z889,Z3778,Z889,Z889⟩,⟨Z1534,Z4133,Z1534,Z1534⟩,Z2240,(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2905 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,Z3862,Z926,Z926⟩,⟨Z1565,Z4157,Z1565,Z1565⟩,Z2267⟩,⟨⟨(R u1 Z373 1),Z3221,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z3947,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,Z2388⟩,⟨⟨Z574,Z3376,Z574,Z574⟩,⟨Z1339,Z4016,Z1339,Z1339⟩,Z1879,Z2583⟩,⟨⟨(R u71 Z732 71),Z3602,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1452 u61 61),Z4084,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2048,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z141,(R u58 (R u57 Z2956 57) 58),Z141,Z141⟩,⟨Z972,Z3895,Z972,Z972⟩,Z1585,Z2304⟩,⟨⟨Z457,Z3265,Z457,Z457⟩,⟨Z1110,Z3964,Z1110,Z1110⟩,Z1757,Z2414⟩,⟨⟨Z612,Z3427,Z612,Z612⟩,⟨Z1378,Z4033,Z1378,Z1378⟩,(R u6 Z1909 6),(R u123 Z2625 123)⟩,⟨⟨Z778,Z3660,Z778,Z778⟩,⟨Z1485,Z4102,Z1485,Z1485⟩,Z2170,Z2786⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u58 Z3066 58),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z3912,Z999,Z999⟩,Z1618,Z2340⟩,⟨⟨Z493,(R u120 Z3298 120),Z493,Z493⟩,⟨(R u71 Z1152 71),Z3982,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1798,Z2439⟩,⟨⟨(R u6 Z647 6),Z3479,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1395,Z4050,Z1395,Z1395⟩,Z1952,Z2663⟩,⟨⟨Z858,Z3737,Z858,Z858⟩,⟨Z1519,Z4120,Z1519,Z1519⟩,Z2227,Z2821⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u58 Z3171 58),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3928,Z1037,Z1037⟩,(R u1 Z1647 1),Z2368⟩,⟨⟨Z534,Z3319,Z534,Z534⟩,⟨(R u120 Z1204 120),Z3998,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1839,Z2472⟩,⟨⟨(R u7 Z688 7),Z3546,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1417,Z4067,Z1417,Z1417⟩,(R u71 Z1999 71),(R u120 Z2691 120)⟩,⟨⟨Z896,Z3789,Z896,Z896⟩,⟨Z1538,Z4138,Z1538,Z1538⟩,Z2250,(R u120 Z2886 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457641 ok2457641)
