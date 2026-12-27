import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2467601 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 14228185172) (lf 548899) (lf 548899)) (lf 105015911211163) (lf 6510288983) (lf 132507192074449)) (node (node (lf 954848892909928580) (lf 16644522042) (lf 954848892909928580) (lf 954848892909928580)) (lf 1153027620231151776) (lf 53332690034775) (lf 140754468831452)) (node (node (lf 1318945) (lf 16644882534) (lf 1318945) (lf 1318945)) (lf 128107668971721) (lf 129757943210180) (lf 3326221)) (node (lf 7315234853) (lf 16040845519) (lf 68726792478765) (lf 3506535))) (node (node (node (lf 1351813) (lf 1490961) (lf 1351813) (lf 1351813)) (lf 103916399665309) (lf 1117015867454570708) (lf 958563)) (node (node (lf 50031738707987) (lf 117661166649416) (lf 50031738707987) (lf 50031738707987)) (lf 55531042021443) (lf 123710025162911) (lf 17249067199)) (node (lf 6778363941) (lf 120410282221763) (lf 1071984270166769830) (lf 3277117)) (node (lf 4228243499) (lf 132506252353741) (lf 139104396091621) (lf 3506547))) (node (node (node (lf 647199) (lf 14362771542) (lf 647199) (lf 647199)) (lf 69823216705583) (lf 53332555817045) (lf 2089191)) (node (node (lf 4093911069) (lf 16644735060) (lf 4093911069) (lf 4093911069)) (lf 7822338331541218279556) (lf 123710025212065) (lf 141304358904001)) (node (lf 1035923583015338118) (lf 7315529805) (lf 132506789404873) (lf 3178833)) (node (lf 106114751783085) (lf 51133264076883) (lf 69826572574823) (lf 3473791))) (node (node (node (lf 3422724115) (lf 15033876576) (lf 3422724115) (lf 3422724115)) (lf 140200551866527) (lf 139103053766869) (lf 8523833435)) (node (node (lf 4228128799) (lf 139652607492186) (lf 4228128799) (lf 4228128799)) (lf 8486466154191170060422) (lf 9445746396616225063072) (lf 3162371)) (node (lf 129205167038635) (lf 6376005711) (lf 109412288176133265261609002) (lf 3490139)) (node (lf 12819292327) (lf 118761551593620) (lf 131407411994831) (lf 15435874309)))) (node (node (node (node (lf 1597573) (lf 15301640199) (lf 1597573) (lf 1597573)) (lf 103366643761306) (lf 5973385289) (lf 132507057856721)) (node (node (lf 5838659603) (lf 14228652116) (lf 5838659603) (lf 5838659603)) (lf 1597507) (lf 69825498701855) (lf 139104060407996)) (node (node (lf 123708011454621) (lf 16644915306) (lf 123708011454621) (lf 123708011454621)) (lf 8560262138234951729288) (lf 1892455) (lf 3260687)) (node (lf 12684992683) (lf 62128917192783) (lf 68726792429645) (lf 3457387))) (node (node (node (lf 581639) (lf 15033171985) (lf 581639) (lf 581639)) (lf 106115557138605) (lf 104576584825608357357961290) (lf 1007667)) (node (node (lf 102814874558611) (lf 128656283091016) (lf 102814874558611) (lf 102814874558611)) (lf 55531042086981) (lf 140202699612375) (lf 17114587327)) (node (lf 125906229502117) (lf 129206509461699) (lf 7047274597) (lf 3547567)) (node (lf 11879702695) (lf 8855446076609906966672) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 1695879) (lf 15436513382) (lf 1695879) (lf 1695879)) (lf 106115691405487) (lf 53332555767885) (lf 1892535)) (node (node (lf 10537361557) (lf 123159664394326) (lf 10537361557) (lf 10537361557)) (lf 8412670172896167501956) (lf 141302345490641) (lf 141304224751809)) (node (lf 401447) (lf 13758980293) (lf 136904835899593) (lf 3391829)) (node (lf 864788446912544912) (lf 102762974726248130400632900) (lf 69826438324303) (lf 1491077))) (node (node (node (lf 82814444134824463330082835) (lf 16107618416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9371810785588751548590) (lf 123709890928845) (lf 8255135803)) (node (node (lf 6375858207) (lf 131956428636256) (lf 6375858207) (lf 6375858207)) (lf 44535120453701) (lf 6913024067) (lf 3227907)) (node (lf 129205167022243) (lf 7449731147) (lf 130857723322570) (lf 3440993)) (node (lf 34638710399019) (lf 12617996333166656897094) (lf 9372026984762366017710) (lf 16107217008)))) (node (node (node (node (lf 1335443) (lf 15704580202) (lf 1335443) (lf 1335443)) (lf 68723570860061) (lf 136903762043093) (lf 141303419314353)) (node (node (lf 963870385950048390) (lf 15302393956) (lf 963870385950048390) (lf 963870385950048390)) (lf 13356277955) (lf 69825364451407) (lf 69826438225983)) (node (node (lf 3422904355) (lf 138554572243056) (lf 3422904355) (lf 3422904355)) (lf 58829979623499) (lf 13208364209916567371814) (lf 3195163)) (node (lf 15906250925) (lf 62128917192777) (lf 139104396091627) (lf 3408241))) (node (node (node (lf 1630343) (lf 15704342545) (lf 1630343) (lf 1630343)) (lf 139101174472861) (lf 121510733373595) (lf 13651140117477859147826)) (node (node (lf 120407194820755) (lf 139651399532616) (lf 120407194820755) (lf 120407194820755)) (lf 125907571876035) (lf 9371954918370892693662) (lf 70927023841393)) (node (lf 1026919682631049348) (lf 1053955576194228418) (lf 62129454227529) (lf 3375433)) (node (lf 12819226795) (lf 5704933443) (lf 9298240007368016167084) (lf 3416479))) (node (node (node (lf 927837191354318982) (lf 16912908412) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115691372703) (lf 68725987057693) (lf 17249018073)) (node (node (lf 12684894365) (lf 131955757547606) (lf 12684894365) (lf 12684894365)) (lf 56630687899719) (lf 123709890961569) (lf 141303956250849)) (node (lf 58827831894059) (lf 14832771277) (lf 1080992019110461640) (lf 3359063)) (node (lf 3959840803) (lf 102762974726248130400518164) (lf 132507192090855) (lf 14227767301))) (node (node (node (lf 84672462880915) (lf 109963645616186) (lf 84672462880915) (lf 84672462880915)) (lf 9371806279240076607646) (lf 139103322218653) (lf 114852675792889672658419804)) (node (node (lf 14966595743) (lf 126459138850916) (lf 14966595743) (lf 14966595743)) (lf 99135754527527676485877768) (lf 107598678076773038304280612) (lf 3482023)) (node (lf 1053944578930204834) (lf 14027448519) (lf 130857655943338) (lf 3391845)) (node (lf 34638576115755) (lf 14967054551) (lf 111225898279995991999184976) (lf 17046741118)))) (node (node (node (node (lf 303109) (lf 16912539772) (lf 303109) (lf 303109)) (lf 106115557187757) (lf 136904298930389) (lf 9445818464107209818288)) (node (node (lf 1269787) (lf 2031808) (lf 1269787) (lf 1269787)) (lf 1613893) (lf 123710025195727) (lf 14093889002892771967038)) (node (node (lf 11476983971) (lf 139654889193596) (lf 11476983971) (lf 11476983971)) (lf 12175328513094859710530) (lf 131407277777063) (lf 3309867)) (node (lf 8707709976289488486564) (lf 114912858317001) (lf 130307900350669) (lf 3359091))) (node (node (node (lf 1417373) (lf 12483723322) (lf 1417373) (lf 1417373)) (lf 9298023808194401632412) (lf 999920078253801626) (lf 2089209)) (node (node (lf 981871590655615122) (lf 125358553464916) (lf 981871590655615122) (lf 981871590655615122)) (lf 117111747322053) (lf 106390194929471084095537184) (lf 141304359002361)) (node (lf 100617059360931) (lf 6241755211) (lf 132506789404901) (lf 3162443)) (node (lf 16040583343) (lf 5839151123) (lf 9298240007367613317292) (lf 3359103))) (node (node (node (lf 663569) (lf 13423263816) (lf 663569) (lf 663569)) (lf 105015911309487) (lf 123709890977997) (lf 8389615723)) (node (node (lf 14832607389) (lf 123159932829786) (lf 14832607389) (lf 14832607389)) (lf 113812943986883) (lf 8302034753247350751392) (lf 9482770506747171700960)) (node (lf 102816082665643) (lf 15906611405) (lf 1925227) (lf 3490135)) (node (lf 12617949332) (lf 121510330671253) (lf 132507192058063) (lf 15033171973))) (node (node (node (lf 117108525670547) (lf 123157785346106) (lf 117108525670547) (lf 117108525670547)) (lf 141300197744801) (lf 9298167940976811278492) (lf 114852565098911132447113276)) (node (node (lf 12819095703) (lf 138553766936676) (lf 12819095703) (lf 12819095703)) (lf 128107668906183) (lf 130307766132933) (lf 3195149)) (node (lf 4094009387) (lf 14966972619) (lf 62129722712141) (lf 3359079)) (node (lf 94905178124558541550600218) (lf 53332287348821) (lf 132507192107241) (lf 1490951))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001415) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 104466222637226) (lf 5973401673) (lf 132507192074417)) (node (node (lf 954862087049461892) (lf 138550948364346) (lf 954862087049461892) (lf 954862087049461892)) (lf 9445602264933595480224) (lf 69825498701915) (lf 140754468831420)) (node (node (lf 6509830175) (lf 138553901154406) (lf 6509830175) (lf 6509830175)) (lf 8560262142083443769540) (lf 129757943210148) (lf 3162383)) (node (lf 7315365933) (lf 8781650092566125297862) (lf 68727060930661) (lf 3359083))) (node (node (node (lf 1613957) (lf 1491089) (lf 1613957) (lf 1613957)) (lf 139100906021045) (lf 1117012018962530504) (lf 958547)) (node (node (lf 10404224882845128286226) (lf 123158724870216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 46734412161093) (lf 140202833862863) (lf 141304358756543)) (node (lf 99517413499043) (lf 129206375243971) (lf 1908841) (lf 3309885)) (node (lf 4228243495) (lf 132506252353737) (lf 132507057823949) (lf 3539315))) (node (node (node (lf 9961593105864873607174) (lf 14631207002) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 69823216705567) (lf 68725987057755) (lf 2089175)) (node (node (lf 4093878293) (lf 138552693194836) (lf 4093878293) (lf 4093878293)) (lf 8412634141899923931268) (lf 123710025179345) (lf 141304358772929)) (node (lf 1035927981061849222) (lf 6241755205) (lf 136904835915977) (lf 3211601)) (node (lf 132503030849709) (lf 48933972369429) (lf 69826572574767) (lf 3506559))) (node (node (node (lf 1812127763) (lf 15302312036) (lf 1812127763) (lf 1812127763)) (lf 140200551833775) (lf 121510733455517) (lf 8523833403)) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (lf 8486466157489772093574) (lf 6913040483) (lf 3187075)) (node (lf 102816082649251) (lf 7449747535) (lf 109412288176132714901618730) (lf 3318163)) (node (lf 104465886920854) (lf 120960574849172) (lf 140203773485263) (lf 15436128358)))) (node (node (node (node (lf 1204359) (lf 15301927012) (lf 1204359) (lf 1204359)) (lf 104466155389082) (lf 6510288969) (lf 132507057856689)) (node (node (lf 5838725143) (lf 14362869846) (lf 5838725143) (lf 5838725143)) (lf 4765294659) (lf 52232909938767) (lf 2089087)) (node (node (lf 864779649745649808) (lf 138554169589866) (lf 864779649745649808) (lf 864779649745649808)) (lf 8560262142083443769480) (lf 61029942616135) (lf 3326223)) (node (lf 15906218155) (lf 53331750395977) (lf 68726792429613) (lf 3342701))) (node (node (node (lf 1122439) (lf 15033573472) (lf 1122439) (lf 1122439)) (lf 106115557138589) (lf 104576584825608357357961242) (lf 811091)) (node (node (lf 120407060603027) (lf 131954818023496) (lf 120407060603027) (lf 120407060603027)) (lf 97926681115943859833552900) (lf 122610245099679) (lf 140203773386943)) (node (lf 810742502000967812) (lf 129207314800843) (lf 62129454243913) (lf 3195205)) (node (lf 12819243183) (lf 8855446076609906933904) (lf 139104127590605) (lf 3219847))) (node (node (node (lf 1433759) (lf 15704948842) (lf 1433759) (lf 1433759)) (lf 106115691405471) (lf 68725987057749) (lf 1761463)) (node (node (lf 12684861595) (lf 125358687682646) (lf 12684861595) (lf 12684861595)) (lf 1630279) (lf 123710025113761) (lf 141304224686305)) (node (lf 401445) (lf 14832738507) (lf 136905372803273) (lf 3424597)) (node (lf 1080961229026328720) (lf 102762089264516544363790356) (lf 69826438324271) (lf 1572869))) (node (node (node (lf 10134659219) (lf 2031798) (lf 10134659219) (lf 10134659219)) (lf 9371810785588751548574) (lf 139103322218709) (lf 2072701)) (node (node (lf 10805829787) (lf 16644833376) (lf 10805829787) (lf 10805829787)) (lf 48933166964805) (lf 6913024035) (lf 3326211)) (node (lf 837765199746654370) (lf 6375989319) (lf 130857723322538) (lf 3490145)) (node (lf 34638710399003) (lf 12617996333166656897046) (lf 9372026984762097385646) (lf 2031621)))) (node (node (node (node (lf 1597587) (lf 16107233392) (lf 1597587) (lf 1597587)) (lf 1423171021246398492) (lf 123709622509769) (lf 132506789224625)) (node (node (lf 963870386419851398) (lf 15436611686) (lf 963870386419851398) (lf 963870386419851398)) (lf 13624713411) (lf 69825364418639) (lf 14093889002893577404510)) (node (node (lf 87650737709102135901454371) (lf 139654083887216) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 58829979639883) (lf 13208337187768711561254) (lf 3522851)) (node (lf 12684992677) (lf 101553310987325458780586000) (lf 132507057873101) (lf 3441009))) (node (node (node (lf 598025) (lf 2031633) (lf 598025) (lf 598025)) (lf 139100905971885) (lf 122610245001371) (lf 8389566565)) (node (node (lf 120409073901723) (lf 117661971955796) (lf 120409073901723) (lf 120409073901723)) (lf 117111747289283) (lf 1843297) (lf 70927023841377)) (node (lf 1368103) (lf 1679437) (lf 7584161893) (lf 3408201)) (node (lf 16040452267) (lf 5704933395) (lf 8855504637150434525356) (lf 3441021))) (node (node (node (lf 139273) (lf 17047126142) (lf 139273) (lf 139273)) (lf 140200686117047) (lf 68725718556749) (lf 16712016089)) (node (node (lf 14832378013) (lf 16644751446) (lf 14832378013) (lf 14832378013)) (lf 56630687883331) (lf 123709890896033) (lf 141303956250817)) (node (lf 58827831861283) (lf 15906513101) (lf 1117020816129425608) (lf 3408215)) (node (lf 3959840787) (lf 121510599237829) (lf 140203907735787) (lf 14228168788))) (node (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (lf 106115691421857) (lf 139103053717709) (lf 114852675792889672658419772)) (node (node (lf 10671579287) (lf 128658162139236) (lf 10671579287) (lf 10671579287)) (lf 99135754527527676485861384) (lf 107598382910851810972958756) (lf 3514795)) (node (lf 1053944579064422562) (lf 14966989007) (lf 1941613) (lf 3424613)) (node (lf 34638576115739) (lf 14967038151) (lf 111225898279995991999184944) (lf 139271)))) (node (node (node (node (lf 565253) (lf 17046757502) (lf 565253) (lf 565253)) (lf 106115557187741) (lf 136903762026697) (lf 9445818464106941382832)) (node (node (lf 50031738724379) (lf 16913006716) (lf 50031738724379) (lf 50031738724379)) (lf 46734143692867) (lf 140202833862875) (lf 14093884496544365527102)) (node (lf 93469629776035) (lf 113813212455107) (lf 15638257863) (lf 3326251)) (node (lf 3288719403) (lf 132506252353743) (lf 130307900350637) (lf 3391859))) (node (node (node (lf 1679517) (lf 1573044) (lf 1679517) (lf 1679517)) (lf 9298010295745849426076) (lf 120960977551514) (lf 2040039)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 125907840344261) (lf 106390194929471084095471648) (lf 141304359002353)) (node (lf 127005338427555) (lf 7315497035) (lf 136904835916005) (lf 3195211)) (node (lf 8781505959783715651750) (lf 6107586627) (lf 1957999) (lf 3383707))) (node (node (node (lf 1319057) (lf 14228570196) (lf 1319057) (lf 1319057)) (lf 105015911309471) (lf 139103322218715) (lf 8389615707)) (node (node (lf 8117414157133615939732) (lf 128657491050586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 118210990497987) (lf 9445746397716005191840) (lf 9482770506747171700928)) (node (lf 129204361732267) (lf 8707854109071898132676) (lf 61030211084387) (lf 3359067)) (node (lf 12148048020) (lf 120960776315076) (lf 132507192058031) (lf 15033475168))) (node (node (node (lf 117110136283283) (lf 125356808634426) (lf 117110136283283) (lf 117110136283283)) (lf 106115557105825) (lf 9298154428528259072156) (lf 114852675792886373586534460)) (node (node (lf 14966579351) (lf 139653278580836) (lf 14966579351) (lf 14966579351)) (lf 119311039013061) (lf 130307766132901) (lf 3244301)) (node (lf 7315234859) (lf 16040714443) (lf 62129722712109) (lf 3408231)) (node (lf 105016045559979) (lf 48934106603593) (lf 141303419363565) (lf 1491079))))) (node (node (node (node (node (lf 1204357) (lf 14362402902) (lf 1204357) (lf 1204357)) (lf 104466222637210) (lf 53332287332425) (lf 132507191877809)) (node (node (lf 954862087519248516) (lf 139650460008506) (lf 954862087519248516) (lf 954862087519248516)) (lf 1153027620231053472) (lf 69825498701911) (lf 140754468700348)) (node (node (lf 6509830173) (lf 139653412798566) (lf 6509830173) (lf 6509830173)) (lf 7969930299079227113608) (lf 127558718357668) (lf 3211535)) (node (lf 11879686315) (lf 1712209) (lf 68727060930637) (lf 3391851))) (node (node (node (lf 188423) (lf 13422362641) (lf 188423) (lf 188423)) (lf 139100906021037) (lf 1117015867454570696) (lf 958515)) (node (node (lf 102815008792731) (lf 125357748158536) (lf 102815008792731) (lf 102815008792731)) (lf 55530505183301) (lf 140202833862815) (lf 17114718431)) (node (lf 125905692565667) (lf 129207314784459) (lf 62129454243941) (lf 3277119)) (node (lf 7449600047) (lf 8265082710607389065360) (lf 132507057823917) (lf 3252619))) (node (node (node (lf 1302663) (lf 15033860192) (lf 1302663) (lf 1302663)) (lf 1432179320012783646) (lf 53332555816989) (lf 2089143)) (node (node (lf 6241624093) (lf 139652204838996) (lf 6241624093) (lf 6241624093)) (lf 8412670170696942895236) (lf 141302345490649) (lf 141304224751857)) (node (lf 1035927981531652230) (lf 7315628109) (lf 136905372803301) (lf 3342673)) (node (lf 132504104607919) (lf 51132995625029) (lf 69826438324327) (lf 1474693))) (node (node (node (lf 3422740499) (lf 15436529766) (lf 3422740499) (lf 3422740499)) (lf 140200551833759) (lf 139103053766861) (lf 8255266907)) (node (node (lf 4228112411) (lf 126458870415456) (lf 4228112411) (lf 4228112411)) (lf 8486466157489704943750) (lf 7181475939) (lf 3195139)) (node (lf 129204361715875) (lf 5302214727) (lf 130307900137643) (lf 3375457)) (node (lf 1531963) (lf 1761367) (lf 140203773485231) (lf 15704342533)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 1548349) (lf 123709622509781) (lf 132507057660081)) (node (node (lf 819742003734659206) (lf 14631305306) (lf 819742003734659206) (lf 819742003734659206)) (lf 5033730115) (lf 69825364451415) (lf 70927023726687)) (node (node (lf 1008894837821505680) (lf 139653681234026) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8560262142083443753096) (lf 61029808365639) (lf 3490067)) (node (lf 11879686309) (lf 62127843418185) (lf 110016382146554406048989228) (lf 3285391))) (node (node (node (lf 1237127) (lf 15301640209) (lf 1237127) (lf 1237127)) (lf 139101174472885) (lf 122610379350219) (lf 811059)) (node (node (lf 120409073885339) (lf 16644636744) (lf 120409073885339) (lf 120409073885339)) (lf 112713432342723) (lf 140202699612367) (lf 1153061708313116862)) (node (lf 1026915284114751620) (lf 129207314768067) (lf 7584161895) (lf 3227975)) (node (lf 16040468655) (lf 5839167571) (lf 139104127590573) (lf 3375485))) (node (node (node (lf 1695903) (lf 16107602032) (lf 1695903) (lf 1695903)) (lf 140200686117051) (lf 53332555767837) (lf 1144050660230742198)) (node (node (lf 14832345243) (lf 126458199326806) (lf 14832345243) (lf 14832345243)) (lf 47833655337027) (lf 141302345490593) (lf 141304224686273)) (node (lf 1400875) (lf 15906480331) (lf 9150666052579048063176) (lf 3473749)) (node (lf 1080969475564880016) (lf 102762974726248130400632852) (lf 69826438291535) (lf 1572997))) (node (node (node (lf 10403094675) (lf 16912924796) (lf 10403094675) (lf 10403094675)) (lf 9371810785588751483038) (lf 123709890928797) (lf 70926889492573)) (node (node (lf 10805829783) (lf 138553498501216) (lf 10805829783) (lf 10805829783)) (lf 99135754527527676485877828) (lf 1876069) (lf 3350935)) (node (lf 1053937981860438178) (lf 7449862223) (lf 1071986469458493610) (lf 3514795)) (node (lf 33539064487979) (lf 12617969311018801217558) (lf 9372022478413690945710) (lf 2031749)))) (node (node (node (node (lf 1597603) (lf 2031623) (lf 1597603) (lf 1597603)) (lf 1423205656064000028) (lf 136904298930391) (lf 9445818464107210014928)) (node (node (lf 2214780949) (lf 15705047146) (lf 2214780949) (lf 2214780949)) (lf 13624729795) (lf 69825364418591) (lf 14093889002893577404478)) (node (node (lf 11208532131) (lf 16913465468) (lf 11208532131) (lf 11208532131)) (lf 58829979607107) (lf 13208364209916567142438) (lf 3195179)) (node (lf 15906218149) (lf 101553901283135817486237712) (lf 132507057873069) (lf 3457393))) (node (node (node (lf 79174032212100) (lf 2031761) (lf 79174032212100) (lf 79174032212100)) (lf 139100905971869) (lf 122060556427466) (lf 8389566549)) (node (node (lf 120409073868947) (lf 119860995244116) (lf 120409073868947) (lf 120409073868947)) (lf 125907840311491) (lf 53332690051153) (lf 70927023743073)) (node (lf 6912532515) (lf 5436448843) (lf 7047258185) (lf 3424585)) (node (lf 12819226791) (lf 6107619411) (lf 9298240007368015970476) (lf 3473789))) (node (node (node (lf 270353) (lf 12483739706) (lf 270353) (lf 270353)) (lf 140200686117039) (lf 68725718556701) (lf 140754200363224)) (node (node (lf 12684861589) (lf 138552827412566) (lf 12684861589) (lf 12684861589)) (lf 56630687948871) (lf 141302345441489) (lf 141303956119745)) (node (lf 10994520702001000833058) (lf 14832738501) (lf 1117024664621465800) (lf 3424599)) (node (lf 103915996881045) (lf 121510599237781) (lf 132507192090831) (lf 14362001413))) (node (node (node (lf 5704491029) (lf 117660227125306) (lf 5704491029) (lf 5704491029)) (lf 141300197744829) (lf 139103053717661) (lf 114852675792889672658288700)) (node (node (lf 12819095707) (lf 131956697071716) (lf 12819095707) (lf 12819095707)) (lf 128106595147973) (lf 107598678058756990325784612) (lf 3383707)) (node (lf 1417261) (lf 16040730831) (lf 62129722712165) (lf 3457381)) (node (lf 94905178124558541550665770) (lf 999917878962077846) (lf 111225898279995991730552880) (lf 1474567)))) (node (node (node (node (lf 1122437) (lf 1474577) (lf 1122437) (lf 1122437)) (lf 139101174472891) (lf 136904298930377) (lf 9445818463007429755056)) (node (node (lf 32437673615379) (lf 17047224446) (lf 32437673615379) (lf 32437673615379)) (lf 55530236715075) (lf 123710025195679) (lf 17249067247)) (node (lf 1351717) (lf 120410416455883) (lf 15638257831) (lf 3359035)) (node (lf 3288719399) (lf 123709085556937) (lf 139104127639757) (lf 3424627))) (node (node (node (lf 1679533) (lf 13423247432) (lf 1679533) (lf 1679533)) (lf 9298023808193998979228) (lf 122060489179290) (lf 2040023)) (node (node (lf 1946378261) (lf 128657088397396) (lf 1946378261) (lf 1946378261)) (lf 125908377215173) (lf 106390194929471083827036192) (lf 141304359002305)) (node (lf 127005875298467) (lf 5436448837) (lf 128108608659657) (lf 3244363)) (node (lf 1450033) (lf 6107586579) (lf 62129856929895) (lf 3408255))) (node (node (node (lf 1450129) (lf 14362787926) (lf 1450129) (lf 1450129)) (lf 140200551866551) (lf 123709890977949) (lf 8389615675)) (node (node (lf 1302559) (lf 16644784218) (lf 1302559) (lf 1302559)) (lf 7896134315035445444742) (lf 9445746397716005126304) (lf 9482770506747171569856)) (node (lf 102815948431523) (lf 1695823) (lf 59930565173323) (lf 3391835)) (node (lf 103366241058964) (lf 990910679573102740) (lf 140203907735759) (lf 15301640197))) (node (node (node (lf 117110136348821) (lf 128655343566906) (lf 117110136348821) (lf 117110136348821)) (lf 869299194305052832) (lf 9298167940976408625308) (lf 141304224653533)) (node (node (lf 14966841503) (lf 128658296356966) (lf 14966841503) (lf 14966841503)) (lf 128107132035269) (lf 128108474179749) (lf 3260685)) (node (lf 4094042157) (lf 14966972615) (lf 68726792478821) (lf 3424615)) (node (lf 105016045559963) (lf 5973401685) (lf 132507192107217) (lf 1572999))))) (node (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (lf 855787295844155546) (lf 6510288981) (lf 141303419347177)) (node (node (lf 1237015) (lf 13423345736) (lf 1237015) (lf 1237015)) (lf 1153027620096835744) (lf 69825498701903) (lf 1153060608667254972)) (node (node (lf 123708011454623) (lf 131957099724906) (lf 123708011454623) (lf 123708011454623)) (lf 8560226109437932765320) (lf 129757741613220) (lf 3244303)) (node (lf 11611234469) (lf 53331750412361) (lf 68727060930605) (lf 3441003))) (node (node (node (lf 319495) (lf 14362001425) (lf 319495) (lf 319495)) (lf 139100906021021) (lf 1794139) (lf 1007699)) (node (node (lf 120407194837147) (lf 126457259802696) (lf 120407194837147) (lf 120407194837147)) (lf 55531042054213) (lf 122610245099727) (lf 17114718399)) (node (lf 125906229436579) (lf 120410416439491) (lf 57731273498697) (lf 3350935)) (node (lf 11879702699) (lf 8855378520966094717072) (lf 139104396091597) (lf 3449251))) (node (node (node (lf 1433735) (lf 15302295652) (lf 1433735) (lf 1433735)) (lf 106115691405495) (lf 68725718605909) (lf 1892567)) (node (node (lf 10805813403) (lf 119861129461846) (lf 10805813403) (lf 10805813403)) (lf 8412670172895966150788) (lf 123710025179297) (lf 141304224751841)) (node (lf 3288653861) (lf 14027432139) (lf 132506789388489) (lf 3375445)) (node (lf 132504104607917) (lf 51133264076821) (lf 61030076833839) (lf 1490949))) (node (node (node (lf 3422773267) (lf 15704965226) (lf 3422773267) (lf 3422773267)) (lf 7084410014100092207262) (lf 139103053766813) (lf 8255266875)) (node (node (lf 6375596059) (lf 128657893703776) (lf 6375596059) (lf 6375596059)) (lf 1646665) (lf 7181492323) (lf 3219847)) (node (lf 129205167055019) (lf 6375989323) (lf 131407411765419) (lf 3408225)) (node (lf 34638710399027) (lf 48934106488855) (lf 9372026984762366017742) (lf 15704563818)))) (node (node (node (node (lf 1597575) (lf 15704342535) (lf 1597575) (lf 1597575)) (lf 68723570860077) (lf 119311441764553) (lf 141303419314385)) (node (node (lf 963857191810515078) (lf 15033958496) (lf 963857191810515078) (lf 963857191810515078)) (lf 5033746499) (lf 52232909938719) (lf 70927023595583)) (node (node (lf 3422871587) (lf 16644964464) (lf 3422871587) (lf 3422871587)) (lf 1663051) (lf 13208364209916567371846) (lf 3162395)) (node (lf 12685025453) (lf 62128917192781) (lf 132507057873125) (lf 3375473))) (node (node (node (lf 1368199) (lf 15435874321) (lf 1368199) (lf 1368199)) (lf 139101174472877) (lf 122610379350171) (lf 679987)) (node (node (lf 102815008776339) (lf 138551887888456) (lf 102815008776339) (lf 102815008776339)) (lf 117111478853827) (lf 140202699612319) (lf 2105473)) (node (lf 1026919682161262724) (lf 981897982156300482) (lf 7047274569) (lf 3342663)) (node (lf 11745452199) (lf 6107603027) (lf 9298240007368016167116) (lf 3391869))) (node (node (node (lf 1695919) (lf 2031796) (lf 1695919) (lf 1695919)) (lf 106115691372719) (lf 68725987057741) (lf 17249018089)) (node (node (lf 10805813397) (lf 128657222615126) (lf 10805813397) (lf 10805813397)) (lf 56630151028807) (lf 123709890961617) (lf 141304224555201)) (node (lf 58827831877675) (lf 14027432133) (lf 1117024664621465828) (lf 3490133)) (node (lf 1080969475564863632) (lf 102762974708232082422267924) (lf 69826438291503) (lf 13422362629))) (node (node (node (lf 10403111059) (lf 17047142526) (lf 10403111059) (lf 10403111059)) (lf 9371810785588483047582) (lf 139103322218701) (lf 68726792364093)) (node (node (lf 12819112095) (lf 139653010145376) (lf 12819112095) (lf 12819112095)) (lf 99135754527523827993837576) (lf 107598678076773038304280644) (lf 3449251)) (node (lf 1053944579064430763) (lf 14027448523) (lf 129758144315562) (lf 3375461)) (node (lf 33539064487963) (lf 12617996333166656798742) (lf 1974385) (lf 16912523388)))) (node (node (node (node (lf 873787397950718084) (lf 2031751) (lf 873787397950718084) (lf 873787397950718084)) (lf 106115557187765) (lf 123709622493385) (lf 9445818464107210014896)) (node (node (lf 270359) (lf 16107700336) (lf 270359) (lf 270359)) (lf 111063963566275) (lf 123710025195735) (lf 14093889002893577273406)) (node (node (lf 11476967587) (lf 17047683198) (lf 11476967587) (lf 11476967587)) (lf 12175256455500821782594) (lf 16040927463) (lf 3244331)) (node (lf 15906349229) (lf 101553901350691461298487312) (lf 139104127639781) (lf 3482023))) (node (node (node (lf 9887797121271134814212) (lf 1491124) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7084401006900703232156) (lf 122060556427418) (lf 7852564565)) (node (node (lf 837756402579759250) (lf 123159530176596) (lf 837756402579759250) (lf 837756402579759250)) (lf 125908377182403) (lf 106390194929471084095537232) (lf 70926889525345)) (node (lf 6912598055) (lf 5167996997) (lf 7584161865) (lf 3490121)) (node (lf 16040452263) (lf 5839151171) (lf 9298226494919463764140) (lf 3506557))) (node (node (node (lf 401425) (lf 1573046) (lf 401425) (lf 401425)) (lf 140200686117023) (lf 123709890978005) (lf 8523849851)) (node (node (lf 14832345237) (lf 139652339056726) (lf 14832345237) (lf 14832345237)) (lf 98530627489893313900199942) (lf 9445746397716005191888) (lf 141303419248833)) (node (lf 10994736874783114616866) (lf 15906480325) (lf 1117024664621449416) (lf 3473751)) (node (lf 12617949348) (lf 119311307415701) (lf 132507192090799) (lf 14362386518))) (node (node (node (lf 99516339626131) (lf 119859250413626) (lf 99516339626131) (lf 99516339626131)) (lf 106115691323553) (lf 8265136760400524181660) (lf 114852675792889672121417788)) (node (node (lf 14966579355) (lf 16644866148) (lf 14966579355) (lf 14966579355)) (lf 128107132035271) (lf 107598678076773038304034852) (lf 3178765)) (node (lf 3288703019) (lf 13893198023) (lf 68727060930667) (lf 3506533)) (node (lf 94905178124558541550665754) (lf 1777753) (lf 111225898279994892218925104) (lf 1474695)))) (node (node (node (node (lf 1220741) (lf 1474705) (lf 1220741) (lf 1220741)) (lf 103916399665325) (lf 1008925627905638600) (lf 1007733)) (node (node (lf 50031738740763) (lf 116561655005256) (lf 50031738740763) (lf 50031738740763)) (lf 46734412128323) (lf 123710025162959) (lf 17249067231)) (node (lf 6778298403) (lf 129206509478091) (lf 128108608413863) (lf 3391803)) (node (lf 4228259887) (lf 132505178579145) (lf 139104127639725) (lf 3473779))) (node (node (node (lf 918828892453732484) (lf 14228553812) (lf 918828892453732484) (lf 918828892453732484)) (lf 1564735) (lf 1810525) (lf 2039991)) (node (node (lf 4093878299) (lf 131955623329876) (lf 4093878299) (lf 4093878299)) (lf 125908377247941) (lf 141302345490653) (lf 141304358904033)) (node (lf 819750800901554310) (lf 6241787981) (lf 136905372803303) (lf 3342667)) (node (lf 7583703087) (lf 1744981) (lf 69826572574827) (lf 3441023))) (node (node (node (lf 1712273) (lf 14631223386) (lf 1712273) (lf 1712273)) (lf 140200551866543) (lf 121510733455565) (lf 8523833451)) (node (node (lf 2214846487) (lf 138553095848026) (lf 2214846487) (lf 2214846487)) (lf 8486430125394151096454) (lf 9445746397715736690848) (lf 9482770504547611443392)) (node (lf 129204227498147) (lf 5436465227) (lf 109412288176133265261609034) (lf 3440987)) (node (lf 103366241058964) (lf 120960776315028) (lf 140203907735727) (lf 15301910628))) (node (node (node (lf 810733704834072708) (lf 131953878499386) (lf 810733704834072708) (lf 810733704834072708)) (lf 1153027620231151792) (lf 1826911) (lf 141304224653501)) (node (node (lf 8191210140627843104918) (lf 131956831289446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128107668906181) (lf 130307497435301) (lf 3293453)) (node (lf 4094009381) (lf 16040714439) (lf 68726792478797) (lf 3457383)) (node (lf 103916399583387) (lf 53332287348809) (lf 141303419363561) (lf 14227767303))))))
set_option maxRecDepth 524288 in
private def p2467601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc3b349f58b7a27ce273850e93e301ec0ee49e58cbe27920a3c1470be527be29d85ea93db10141c884b693d71efc3bec7a70ef927a63a987b10f3524ae1d682d1054e0fa449583c89347268c4f149e7875a0f224f2c5bf0d25278e1d683cc93c3040c25e49df88b61a124eec33108791aee35d868093b7171428749d9890a1a4a377c6ef0ee5275e2e28510906b0a9427746f98df220d24eac57d0ce5274e03981da8e371b1434046f98c7e208a372c7ab0dc91bde37c80428ddb1c6c18b86ed0e7d1b8e37b80368dc31b8c37049d185a20fa24e7c2a709de1dd41e449cd829e054c21584290136028418a831112651ce63d4873893970a4c1a482c692fb1b344e4874f0b4e25f24e4c6850d0611d44c349938742264a3a7c2310e9d271e1a9834f0a01270e4e189c588de16ac34049c392fe1a0434184710e9d27061ac803f08e216da4dfc355058126f61aa82c6937326dc2d585ad137126ee4db85a90b4e26e649f803f04621a124dbc6810d0608bc49f45358a5214d4453493f88ce24fa4dac22d03b126ce2b985009363064c01f496d92da143a4d7c76f0b821bd637a87b90d3526b633889ab92ea1eb24d4c96707d11d563d38754934724ac1f447518f761d423f0c95f0edd1c26291853f0a8a1c243f0472593461faa384c9710fb9091602182450e121e3439249a785a2143a1b1c36106c5269610b81d68e17010c376870a934718fc3e349a18ef21eec398499f876a1204215499d8b9a1a4a4cdc5a3007d2666116868492ef25d43b7495b92ee256a4b8c01b003225c24cbc2bd0a0126562d3861c9327168c30e49878b4e261a4b6c96d0f012646377874a931f170427bc4e30a1d13ce279862109ed26362428696931706d4028494d929a1ee21b1c3630d25262639987718f621dc24c3c5a9007d1c3e15c83da87a31ea438743cb8796188c1e847118f561c424c2c21d0409260e111820493030afc01f497f8b5a00fa4bec4730d011ebe3d887ae92f70cb421e497988ae10da3a7c22f007d1bce379874e92ef0f3c3bac7750f2e1d323a4c7b10e9125d63dd87b892e7110c33a497189c613d238ec6f50e3925be35e868092db0bbc39bc6f30e6d25ae2cb868292d30b541f4836d0a1d259e3aa87a70f7d1cb63d2872c89170ed424582d507d1259621f842892c71af44b0c22d0d05257e3dd877892bb0d5401f495b8c6e0a9c27a495989c613c24abc07b07bd24ee114803e83370d2c49d4155833605524a9c5050a060d5c2d2803e92a305a42b8494989ca15d42b0493189ca15f42af47838f761e0a382c7051262239a49ec34d087524ee1a686808eff1e5c3bf49239246000a49cc07307991c16382893b11dd1c164a488ed0e0a24f40b3816902c220ac40387db0cc224e446c832d06560c9400b8051007e02d4233895092772524476893b129223b449e87050aca1a2449e87050aca2524476816110561f6c1a5803f019a254a4a4c705127a059c0b481611056201c3ed86570cb623bc46c832d06560c9400b8051007e252405a826112ab036410249538d061a841024951840a253e07e843692931c1449e816702d220ac40387db0cae196c47788d9065a253c00b892f816a10da496c2a109dd1bc63788774925725343a84705927a059c0b0882b100e1f6c495870511de195c33088ed11b202cc05680510b3e00fc2b48465070210d2382c92b127a059c0b0882b100e1f6c49688ed0cb6236405980ad129e1c1401f843506b215a2496c949125e24ac4a4882b0fb603342cf892d128b1a74341492d90561f6c066859f0ad124ae4a98949128a10f446c866111de196c4768951125a19f449586ac925b25244a2843d11b21984477865b11da24b43414953900e20ac4a48945087a236433088ef0e0a09841024951840a1a843424945927a059c0b0894511b21984477892b129208124a2c82b100e1f6c21d894f11de195c476894508ce00fa4a4c93d02ce20ac40381ff129223bc49d88ed0cb6236421e894f895e12b4028494d8dea1d1a4a5c12b0a0d252649e81ff02c220ac3ed86570cc223b446c8227007e2516232843a927f119401f493d927a0824403882b127e23bc4a287050ae215ac49e87db128623b432d88d9065601444a3c25f0415251649f88ef127a09841054943844e167a49fc93d10561f6c32b88ed127e082449cc65711da089c49c493f8ade167c1138208927b20ac40387db127e032c49e80b312821c144778657127223b42cf856e928315ac2b88197069a00fa49ec93d127f24fc05a88d90406198449588ee927f23ac3ed88071056080c07a893f0ad615c41a68941002e250c056832b007e01440ca81b50235250e46c80b90cc2196c06688ef11da1ae434249419056201c196832911b20144330825f11dd24fe07a882b100e1f6c0dc80510bc60dec477856f0cae198447688d9015a167a49ec8d90cb623b449dc21d111d24e641587db0cae198447688d9044a0c9401f47058bca178c02846f98e0a1b9e01b86e70df124de2de85108dc31b840014935865a15ba499c003006e1b843d486f69263197c477863911d524be342892d8d7a223a495c25d10c1167e2cf859d007d24a61958927895a10d2492c2170409248e02186e50f561c12490c70500851bbe37787b2923f0a4c2b4491d91ee2404292890e9237230446983f911d5) (q (ReplayFast.packedGroup 6 0x2aa62738aa785a2285a552c53b0a92229a551c7bd0d252a8615b8296953f090c12086f6897b0284499405580b2015425e4a9d9536213a388c71101452a6e31f883695331a0434282310b3d2a5e22482a907911c463888920952b0ed41f54a938cc6198443b4a9195222a4c46c848d11912a4e2418485118d2a4647788d709022382547c16912812a361c783890ded2a2e03e822b03b12a26433857d10c52a1e078810c950b16c401f82bf0a0d29560d981b70235294653485688ae3013c1bc85710fa605aa51bc65d0cb221f2515c37d06f20a5a4ecc0fb0125275e1b9805e93ab0df417149cf8cb6196446d49c389ce275a40dc81b137724342be88fa931f21a44f28866930b16f42af492b81ee02da40dc90d102623ea40cc7a9102f15f4277481389ca13ba3fbc7f7120e15f447a4811870217ac406c04b0961202e02480450961201e2ff86070ad1201632e86571109200607d808e8ffb23ac20588ac8ff70ae418245338a6623da3fbc5770b0623ca3f8c3e101ae0f6a3f1c6f908be1f8a3f7c65b0cba21da3f6c05d032206142b547df80221f7a3f4c8eb0802234a3f3c03b016d04ae08b812a8fc710b423187d3007d1f7e03d87db83b607640c9812c8faf0cb414b47d38ad2062c2b8412b830e04aa3e6c91f057e0cbc2b44121824225623e4c63713751f1636789c28f770fec49547b18d6627623d5c525131d0ea632c83a8802f1fa400b47a78fae1eaa3d2c7d30f4d1e8e3e687a48f431f243d1479f8fde1e823cec7db0f3d1e6e3f6879c8f331fc43cd478d8fce1e623b6c7c50f191c9e3f1876c80a31f7c393402b848e261200ec01d0055003e0078050801b0034028400b8016014200bc813002d1eae40280168f4f200400b47a58ffa005a3d1c7fb002d1e8640c80168f3f201c00b479d902e005a3cdc81b002d1e6640880168f1b1fdc00b476d901a005a393c80b002d011e0238016808b011400b40318062005a017c02f002d01260248016805b00b400b40378e4e00da001c72700051bae3c686ea8dd31e94374473b8f561cea38ac7ab0e291c363d3870c8ebb1ec43cd475b8f621d7238fc7b10e3d1c063dd87008e531eec3ad41138e52044a034c76d00d11d863b687608eb31db43ac46318f4618c2389c7a10c611c363ce86308e031e6431846fd8f3e18c2089c713022501a63868068806f1c0401b46fb8df600da375c6fd006d000e37580028dd31ba400149cd8cce27324dfc6b314a11dd631b8774937b138c51549bb8a4e273a495c637125524c636689ba87571adc51b43a98c662752135c52504d50b5e01482d68557006c155439380b20e4a1cbc059072d0e5602c8394874f196449843a58d922952011c023137d0b9601189bc80bf017c1d542e380620b9216ec03105b90b8601882e085bf00c417142c580620b7a0e7c0230589073602f83a48397017c1d441c980be0e9a03fc01f00fd020e00f80828103007c040405d80ba072a0bbc05d0391042e02e81cc80b701740e7403580b6042a015c02b006905560bb8154821b016c086408d805a0232047c02d011d024e0168092812300b40484145805e051209fc02f027d0b0601182c0810b007c0424131804204c20a1c02f028505060178140858f008c16342c380460b0a164c023059104b6010812c825f0084097412b804204aa522c05b148928b61a48a2c9397008c4e54a83865610d2540c32b0add29fe10e89de94fb108c26b4a7b87020dcc30d4a798c2e0dd430e4a7785d217c22f0c32b0bc215a23cbc32b07051e263cb878894eb25d43494a738e720c5a538c56508751e163d8878494df05640dd4a6d81ee0812535c3a109b929a62c98595007d1c0e0b0820280871c0c0214a67863e15a2532c18b02d927ce16889f28ec7122434b46ff806e1d8c37f4a638cb229862bb8672916b110c45a4a5f8c2e0d4c30d4a5d8f5e1d4a52dc9e51356282a52cc1090505295e32b86728dcb1b94001472b8f561caa52ac21d0d05294e08c820294a327643dcc7b90be5293e32d84430ce129360c38202949717143494a4982d2080a523c2170501291607580c7021903fe08380b301fd27fe2f8877993fe1de2521c3b5116929062f986730f5e1e4251fc2bb0a01266e099808703c525061058203019625022d8c5a5133516be2d7803d0b6109ae27185c10a2109a6135804b04d128f63d9876908a219d406084b8947711d4239803e947311bc238803e846f00ec01e8236946f0e442de852b0aee17c251ac3f913cd28ce0ed81d701aa02024e7c4e3139d1e6e3cd8630931700bc4c54a3188220f7a517c81700a11ea627184e511f91c0e3d48702945b0a4c1984a2b8a1e1f842774a29803e03544c349e98c6227a41f4477587921dd427a4a27812a12e2512c6590afa19c24ecc65713b1288e32b8670944300cc17749918ce226441e4474b8f4e1d2a50fc77509dd1dce3d387729437286c3e047358f4e1cd250ec07b03b1286e3bf850e9433197c34a4a1787d2143c50ac77f0ead284e4f586928f2b1e5c3ca44f785a214a427b4a118b820b444d48692941f151c30e47078e0e010a506c5390a011dae3b6876a941719642bb86709413004c05a89dc940f083433a4a058d4a15a2501c7510ec928064af87ac8f731ee44ffc7bb0f1d27f62f5856893f726ac33a49f993561a4a4fbc4b90cea) (ReplayFast.packedGroup 6 0x122018c005006128ee0028a3a8b6300142d84a39800a28e24a0c005128129a60028a689467001451949c9800a27224e0c0051381261e002898692fb00144be49b9800a26e23e2c0050f891d3e002874e92630014498493f800a24fa4a9c00512a5252e002894a807f001401f459f800a167a4a1c00512852e8e1ab82c2974319842468692865f0d241974b9f819602da5cec46b17371b2c3404b998b0625625cbc18702d52e560c381dc9727063402e4b91819e0a0a5c7c0d302192e3606680b897171e6c5c4c63f0f4108be002822e9267121425b412192b20484499422f8d9e08ba499c11f12652e1e20e8b6c970b03cc04745fd8bfa13725c1c3b509020fa25c0c52905a20a9c5104b7f892626725bec147002d06be0a081b7035d2dee140827d0c221b6200fc3b5091a0faa004c39b0c29001e1da848107d500160048007000a007c3b640218896279a00fc01f0042076a1f6c3ad07d92de621a80e3870215a2070c0e101c61a5a5bbc0e904892dd631a84470cb619d20d7c1af0ad52dce0dc826e928f059c4a34b7182da08225b7c5bf14312b362048acc96db1b4c2a586548b9317240214b6b86c60e4a5b4c4830cc21a5c215823f16cf0264102431788a619c2146c28d062d084e375872104252d96257843496c7085c10147638cc6090c3b14b618d9e1a125afc1670ad52d7607e80f7040d2d6e32b85c1148127d616889f494070eb44e88a0313d92d66289808b15692d5e38087ac968b139c50b4b3186f210ea53bc40d07bd29962cd8599007d26c61f689a1942a144a4b8c9a105e125762a5830c90570b4c16a89228fb308cc11a803e8f971a0c3408233046a25723c7c6830d02140c06c89b08ef302b421d472f87460c2a25ac29105c508f6102820b031208f21c6c2050312082a19fc205041206c4532428b8ee21e420d1c0f1006905f659884ee829720ac006800b0f39051e35885830c66138c29285c1028e143c3bd877d0ee21e4c0a58958828f1ac42e08657028e1a540d186930a4a138c2c1863302fa1e4c3c887730f5e256427789710ce219cc1a180c502fe0a2c174c8330c7e2082145c02905d105f632b86b10b82051c349836b02fa00a434a81a301d2149427185830c66015c2f880430e161d04397828b09de1bc43da8671067e12d41c9428b86d60a2c19e82d7090a0e4a0a3c5c10a4a1ac431987bf0f821dcc3be8795028d05f62e0852509c61ac432b85830c6605f434987bf0f821dcc3ca8a7709dd05f6168817d104e18f4419417d88fe0b442e085250d62195c2c18633071a17c40be8385072225c43ec87d50de21ed433887eb087e1f2c20a8b44871b00a42e0852509c61ac432b85830c661e4c3c8878f0ee61ebc4ba895909de25c433886730d2a05fc15280c503460ba63738b5482fb00a42e0852509c61ac432b85830c6617c42f9838d05d213bc3b786f112ea1ed434a86710ce6068c5aa80c502fa1b9a0d1c5c10a4a1ac42c181a3033e09ac3bc85f2811b03cc0464b5586d603a4490498187be0f8406c898092772a2c49d493789ce24da5a9c4fb09fa0d6a5a8c2b916152d3e006800f00592d3620188d296970afc5064b49875e10aa5a3c1c70c312d1636a84d6968711542298a9e96831eb43948428967f1bcc3894b3d85ea0a441614b3b88ae0f7a59cc4710d092cde34989e50b8223f2117ca9908e208ba59ac97713c92cce0f4869496631bc437e405780b2015c2fa4b2f8cc60904596c5c30d2925fe2d5897e9657033c270422f95322b041178a3896530e4c593c0370e892c962728b238aea13ba590c5730d112c7e20b845715b92c761ff82d11637143c31583e8963311441088674962f083c2c3867295931d543a58ac9012a278a0a3c26b0b06051c4ac4a278e961d543b589e3144e2b2258ac6c9107513ae27581350a212c4e1498b1186920b0a587c76b09752c3616882ec96070ebc1e442cd859a2c0a585c40f07b52c2623083de960f0d2421d4b058a06141c2a482c0943717341678a1b13392c0e1db83e8951b01645464b018ea21cc257fc63b15fb18fc4324afb875a0fa257cc92b08752bde20d8adc95db2bb421a4af58b1e1402579c507025615ba577c44515dd2bc648484e511ed2bbe04d842a95db03dc21d4aeb819201b403f4ae98b2e1a22573c24304822482572c23f05012b462c58120916b1a5c12082430cea19c425b8ad1041e0d0437b481f903e002c007800d0ed91fce22588b48e7f26ac34b400386321cfc01b87f300052b8e271852909e92b86006879a8717113c1c54adf8b8a240256ec2bd07b5018e1dc806307d52b6e15b83da9353124c4d4899c95a3121c568429f80860a7c490414b829617ca56cc6850d0616b449f429f8dc60a7c3724ad7890a2b221d9c8e50b8a239a1d8c3b107661b9256ac3ad11ad2b4e2df8908853f0ec414f83c895a30d8c25b4acf8b82224a566c2a707952b2e0af856a95930eb41f54ac7875a1c32017c00f001600ba562c58f0aa90cee2b0833b0ac52b0e2cd850685e700cc1794ac18b3e1a0a55fc37914592af622684490dcd2aee1d883b30dc12ae61c8840b096d0ef61de86e8956f0e442df85f085d70bac17484b6956b04dc09a892287170e2c25b4ab3938e0732558c907072222a2557c7390dc52ab655688b707f6228a556c3f907fe227a555c9670d25))) (q (ReplayFast.packedGroup 6 0x2ebe37c8bae96b31be45ac422f8df208ba002c6f9000924ee37c893a8fb31be43ec497f8df225fa532c6f914c92b0637c8ac08f1f1be43c749818df2260256cc6f915b126de37c89b6950b1be45424a998df22a62547c6f9151d294637c8a50801b1be4006400b8df2002a007c6f9001d28ee37c8a3a8b631be42d84a398df228e24a0c6f9128129a637c8a6894531be451449c98df227224e0c6f91381261e37c898692fb1be44be49b98df226e23e2c6f90f891d3e37c874e92631be4498493f8df224fa4a9c6f912a500fe37c803e8b3f1be42cf49438df2250a63bc18304252e36104820301ea2e3263ac6f908c6117c01f4481876a12044e84bdb89ca2f6a637c6f90fb231bc3414ae18df2003c5704a2f8df212b42578a2e98e71be451d85b4976f1be45db4c71832e31be0ca81de8bfb112c51245fb8bf617f2636c6350d662fda635c8eb0d6e243a536c0fd14d931a637c846908da00fa633c3ff13a1238663389190cb62382633c6570cc2237a632c56f0ad206cc0b54c638d4e15a2630c1b102d52eb637c8bad0d01317e06b81d898bb1be415e8add0a0214143f88359032a00fa5e3c77f0f821e043ac85c107fe1ad42428bc713a1285650a83ee98b70054194816c98b31be4192803f08ba029c21b408f8026023a079c4db09ba104c0e4406f81e601ba62bc0cf006931562238a2298a702b41044c518b8a212a627c6f90c2e18540e383a114721d3c3434b2781f201c2061c44b090a1eec1fc83ad0cae1efc3de87c30e961d543d7876b13ce278c1f48a230cea24cc15480c305aa162c5934c4d8daa1952625c2cb142d31260c28176988f1be4265810914d21862622c14d0ac1310e2a586d1186d31063ae87bd0d3527e632c89f9144930fe36a883a822304440ab4c3d87f620f261dc2d10b8a26f261cc1c504fd30de20e8654986b1074358883b16da2132336c2a707f60eb427189d10cda1d4a40bc4e5102d30ce35888528d1b0a9c1fd83ad09c60b44293866d0ea61dec4e8868d0a1d19b63b8874909de19b41e44c3185a215f44de4c2f854e30b61688527137930ae1a5833098530fe424084b696af2d5c3384c2781f2099a612c30d003b1be400e4b4f807211f2037c06f016d236637c800b169d1fce3f988b7088e2362611c163040530861b783470395307e4e5843d086a03341aa847c983b1be4006800f00161e7a60dc1b7005f1be401747c98a4e1f2240cc5591031302e35a8c0a973314945cc45e98df2032401f45e78bce013c2f449918cb226425e6c633179920ae014882a96b71ac45ad4ac987fa2b2255ac02715692f8e2de8be297870c6c5e14b8187fa2e0240cc63310312ef62728bbc973318cc5cc4b198cba2c625a5c5a316952c5e32e8b1695df19a45774571870215c24edc4e713b52b462948ad0944b18cc51249f58a5627d250cc5c514312d560148b54852b0ddc14a4b97822e2e5a046c06f0119306637c800d0016003c3934c178df20034005800f0f452e160378b8493171be44c5402f801a00ba60ac21d0d09304e03981d89823112c51a4c0f8022049c5194c0d8d921a02095c12b0405302e24289e49813004403f4a278f66289c3db4ab78a6e2ada603c6b314453016243899c8f93138c3e44c03822e04b2600c2230d112ffe0b4856a97fb1d6c2144bfb8c7e09c25fccac909712fde2258a2294bb12141d6844b07d229745114bf589c614425f9c13102352b5e1fc8ad6858b18cc2be84e5075213c4106811d03ad0a5614a82c497e316443404bef876a12344e84bed85a20edc3984beb8c7e09ba5f4c08b092a0faa5f3c6350f7e1ef43a587af079226ce338829913650db604081dc86c30d841b685f097cb0cb421a4be38a56139c5d84be1820612e25efc6cd13312f7605a820897b715f42784b27964e0e525ecc74307292f362c18bcd09dd26462bb863513212f5e3bf87c10f612f561d68aa697a702d421d4bd18c6a0eac22587910f5e282a5e7c9eb0d291f262258405054e18cc3e484ef0c4e2f3637887b50ce12f2e1d68bb0979327640384bc78c4e1a4a5e2c30b096a0c325e1c599056a15a41bf82969783091c0ec80c912492efe1118202977b15d42af4b11923e2c425ddc1690add2cb60ed81d701aa2cb25dcc1d7176f087c110803e96b3076c0eb85030a0a03541ab8b2d832e00fa0cfc19f16592c6e102820b01b2062401f43b792be1d4458d83e907de173431583b707722d6258dc95f0ea22c6a5dac41f003a0c1a5d9c7610f852ec62018aa6882310441ed43bd86b2036401f43bb87760ef25d7cbaf08e228e44c382250d052ebe3428681044e261a5d6c59f046a1a122bcc6210c3e15e4188855e8ac705442b14bab8746105c26b48358c66162441a4ad18c662b425d4c1c704fd0e1e1c584b709720e1c06086f69047208c006800b001e1e823c5c01b003213ca2c6c0370f161632598cb31086d0e3e1c7844912652e9e06a807e974b20f442688410a560b4450b85bd10951f2e17f8022800b00143e5493b800a24ea3ecc0050fb12d3e0028b4e92ff00144bf4a65800a2992560c00515811e3e002878e930300144c04ad9800a2b624dbc005136d00be002802e950b00145424a99800a2a62547c005151d011e0028046901700144054a51800a29423f1c0050fc501160028044805b00140164049800a) (q (ReplayFast.packedGroup 6 0xfc1ef8aeb02462ee228fc3cf002a147c2a58545039d147e1e780150a46338c2a384fd0a720b0401e8349069e2eec28f8cbb08fe129c24c838119ee1a2434081fb0d5e046c0998cfd122d33de027874d048e193265dc3cf19c600542a382c1069214e427e804f0872080467b451f8a8e12b42ee8cbb0a3d338e1e780150532148c16389cb039e00f41a7854119c533f64848ce1120133ee34a87bf0ee633e627a88f699ef046c0a28cf3848e2262671cbbb087610d40fe847f093212b41c0804f047e1a243a6824710da146448b8ce319d31acc4754ce38d2e1efc3b98cd99212206447b474d82ee1b7430c41e18236078432643cf809e0f3c59882010c761d3465ec4fd15a51d361e7874d0c762cc40fe8689015a080465e80110532148c679847f06f212645dd855105fe0ae41ef803f19d20474091863f10da21a43fb851910a633646718b36998b22bc662891087571ea43fb851919ea33641458b370f7e1dcc3be8c7909de23cc46588f113ea2292145c8fb0c6623bc458890d120a206c14583aa99eb1fdc48988ff120e23d44688ce50b8a18cc4de4cf38e9a2cc40fe80ad040200540088435063a0b0c01f82ff07be33a4091807e99e333ac678891911aa12144764cf190a633be6768147199f333c4654ced91ca12144664ceb9226234424288e899d3013c0cc810b134a01fa3a6c3cf009e00543a6854909fa14ec16083491995339e16888ce97c72f8c46b4cc59232235448588ed12062f1c4fa4b4591a2244c47f890719ca17145a24cbf99be100411f8519198a2f8c34b87bf0f821d543ca83e919ce091c65f4ce790920b444434ce591fe0b444554be39162244c4868be31209332e21d820115a718fc569474d879e32f400a82990a460b1c4e581cf007a0d3c17a85430e9a332a670c65f14253046488891911aa242c47c88c311da15d431b84ef12ee302a3d4c7a911e6139c478474d8932129c23f8bbb047e10ec1008ce1023a04c4600863f10da1fdc66f8519198e1d34608869719c71efc3b984f310c533860278cda99bf336448986b311d133663588cd899bb23bc46283f911ad336e08d81e10289336635b88ee99ab2cdc608cc1111ad146632b865912190f3e1e784fd0a322cc415e8201023614742aa4519879e13f465e8519094e0de4669ccd519a610ea66bc217109d335621d851d0402046a28cc3cf09fa32f465d85190a7a3352661c91b1986243a608c8ef18222312661c9091182330c4754cd5886e334e326820103c2046a665cbbb0bce0e0a28cccbb09fa32f400a82c10a3e0d245dd84390bce080428c811a997713f4027864b086e191c1008ad3828a046a1e7ccbd002a2cc41e7831d08660dbc16182ff15a6135c26c827919752b4e65e8b31040207f41e7831d015a00fc66a832b0d120a642a78c6b19962b4c48a4cd191a612144754ad38fee243c63c823f0a462b4c28e811b023a334c66888d299ab191c2a743cf879e2cc40fe8689015a080465e8299177610d424c8557057200fc48a8c6b121e153c3fb847f047e148c6658c7915a72b4c08e8cd309e623da569c199037a334c40d86570d2e1f043ca8ad30be5332e0918cca99a71dbc4ba890916de245a1e7ccbd002a0a6416389cb007a0f3a668c81b09e6333e24288e2879f2eec21a843b094e126410081fd079e153a666c44b11c50f3e23f823f0a46332c0988c0118d6245448d88c1198e1d341e78c13875a234a1e7cc13079d332e28e811a8e9b1d1c3a689750de2206c32b8696997b18e465e4cc98d6e223a663c6330c6a22e2200ccc707fa100445b4cc79192101c4594cc5919222cc46888cf1987112c4c84cc1857a19042aa4cbd997a13f4256825d009e19040a2811b040210da65fc85910d2219c43283ab10c1147e27e801505820d241a7843907060804170851f023532f6320854e98d731ac48a4cbb886e07f4344864f0db50bee17d834f058132e605680d5041132de22b8bab082e0e8c36b8b3b18ae136265ac0ad0c9610dc255882296fb2df40284cb3807e0c945284cb18ad6164c5348c53976e314a11dc03b007a08ea657c547132d2ce63c2877a8f8b1b3c59c87c48b8f04dc2e385109937003464d4cad869e0d542704cab846616a43414ca9966228b421d4ca7966210ec51683e2989318640d38c48994b29445348b10897b074c3804265813612f2131c26304ca003a651c3e10fe201fa650c4c5097e0f6a64fc247040932760d586189937002c007879899330e0407e81b90019325e30d8615032205da64ac32d18c9311662282029927034401a4c91801e002c00687a6964310fc5904c8f807e0afc1ed4b5383b607643ed8b53191531660948b2d0a0d27a624e8c588b970eb44f441a9835201722e4c5cb0b91323630886070331322e1158229007d322621b8435015a0c9401f4703844a1c0a0d1c4e10346135a43bc6670cca21da643c22d03ae1a0c4cc819506b216ca509c5c51426270a642c6850d02169c3ec4c8395722282640c7bf0f7a1e1438681ed0ac105960b2800c827b04f42aa4c7f8c1e136a05cc20901ea02e210dc21b043200fa63ec227044a00fa188c3110ded2ebe3658bae98f705741014c798c66211a4b9c5d50bae002a3f7c4270fde25ca37cc8eb088223721dec6f907792c6e37c8b1a965b1be45964bb98df22ee25dac6f91769) (ReplayFast.packedGroup 6 0x97c0d881ab04b210ec21a80b503fa02b402386891a320a642918d61055a00fc0cc811d09ea22642a18d2889eb14642a5854109e9358659188991abf18ec2a84b238c32193c44c451f827a2c8c4e583b31a32357c136851f18262d4c54e4d5f9396249c3f3c43b001e002c3f382c69abb23e448584e51821172e16885ca9ab71acc45188e511c619b44644d59801e355e005879a9a8311fc24c891719d21a5c3de87af118223dc48489150bfa23aa591cd41164626dc6a8c2750d11351e36686189647272c21a8d411a8e09a431f804b1396350434086af086a351c1348d5308fe06ac0dc804f1a3208fc14c85231aa2230432487a91aaa245c34b87bf0ee623dc4848b23121d355631b88f69aa7354c331865f10f9354e44286671219354630c86cb1a9b192c2584d478d461a026a0c04b139604f421d8c131a6e0bfc21a847f1a3208fc14c8523198e35043548d47049e35342a18d2d1a4a1abc66f84e104e6076461a886c9a9f245c358890e9a9b012c60987db109d304e0368c129a97191c67d4d47939610d4354804b009e351c6a4c63f04d1351e13489cb087634dc17f84351a321b6c32584b109c235160638034946f28dc44186671215350e0ee884e9a83012c69b81ab0372346411f82990a46186435786a30a82152c67d4d3f91f6231445889050cda235a66fccdf1232244435a88ec9a7b23e44858b2312211fde3fb86728f9323ec46288b1123224144dd87c911dd34ee0a3890e9a73206c48c4d37839e0b2400987e69a330bf41a782c89a2b0d3c30c4239807600f411c416f85ea0a440e7413d827a34c40068d151a32346c0b74d1989fa34aa0b7cd15027a05bc698800d04be32a40fe8689145a10d423f80ad04b209240d581b10372005411f82991a3218ec69b8d390d5e34cc44d8d2710a534e6291851910da214c34b88630f7e1dcc4bb4d378c7600543278d330aa20ae401f8d3582460662699c54b0c320d3c1614d199a2a04f46988d189a2b04f4698800d0362262c68a84fd023534c607e8d1e9a5f10642584d2d913a093c4374d238fee348c47c4bdb8c662f6a68acd1b009605bc00a8011195202dc609803b17e733dc161416f827a00540b78bf309fa3454695800d016603f421c8a2d064a05a4160856b0a7a151c2f54d2b836a34860b1811a9a2b097c130800c97e705bc09e8015047e0a6429182c71396073c01e8bbb086a03f4006898b02c6092412f82591a2a34842a58bf31a5311fc663886f1a4a226c693c6b1112d349628c87a910de218c34b87bf0ee613bc3fb8d23921615d44884d2181fa3466006824911312fce6008bf29a2b150c44c45198a3234520b7c13d1a3213f40b78a2d1a36003407e8d1b001a347e07a84369a3b230431a891499db2014331888299d71a5c34a8ceb0b8233b268dc1b9036215aa0b7c16f1a3a03f468d4d1d8872029c68dc00d131606c408d4d19802a0b1c4e5803b02dd345e30c854e9a2b33fc48c4d1381020762671c6d70c3113d63d48cc708fe148c2a786190d5e338c27a876f12ea1a5c44e4ce3998e338c47d4ccb84aa215a663ccc711f218dc461416f82de0ece07e80f5087105be0088cca827b0ecc09e816f05fe01340088b3118260f7a682cd0700fa048c01f4c13819202da0b7c04d0766013c0b7826d027a304c27e82bf1a0e3412688c5451a1d3416026804f04e21924682863f0aa9343e4248841108a214c426883d178e330a686c8ad11a60ffc4754d058a8a213a609c04d0766005400882c3007602dc598416f827a0ecc027804d002212b4494843516620c7405b8039019205bc6098cf785fe0f7a609c015058613f460986410c721552661c8491082212c4fa883c982714e44b7c11b0c8a051209ec3b3009e013400a829919ee13f409e831d06560dbc1bc8b0505820bfc2a3896f1a1209b213cc4d704f213624b7c64312de135c361889892df30344b78898981b31ac48a8cc31826230211dc8bf075a234209eccf709fa0ecc027804d002a249c136813d160a303411d8cdb83ae2a7209ec3b319ee0134027892704e209b427e8cdb1a0a0e042b4813d1a170aec684ca9d1a0f322c0eb4d0390ea0eb4439413d802a0b0409e8d029a0b013c0268015002210e405b803b0072032c06382c105fe0bf426c805d0d121b641434d03823600f40b74cdb809a0ecc67b80150022151c66d82c09a0333a448b423b981e08ea666cccd117133de1d9804d1396004400a82c719b700ec665c0b70875147e4e5843a879f245c6748cf68767013c1e78b3104020ecc27e853919b50ece59881fd0d120f3c00a823f0532148c28f854b0a7e0b0c1a48bbb124e10d423f84a70932332c08e863f10de33fc43683b319fb1ea43b9877d15d618cc27a4ccb8a7e013c66543b38f7e1a5c34d86b30765334e3b9877d12ee2bae47988cb11e2229416889da92ef2064425451f8a3e2cc40fe868919fa0de45dd852315d6129c24c891719d208fc669811d12ed33fe32b865f121533a6674891492ef242447b891511a623ac32f863317b625dc4c64cfd879e147c59881fd15d602b400a8523086a0c74195837b06de0b0c2a0803f0d1208fc14c89171132071c30c86af19ed33ee48b8cf7921223dc4808915143225dc40c4ce38f5233ec56fcadf121132ee47985c511e12bae59880ad002a249c18e82c305fe)))) (q (q (ReplayFast.packedGroup 6 0x4f4698823b1a3613f415f8a830ae234ec6938d3104761f9c09e84fd057e1aa4541cd1b086e10d454180b7065600e4630856b0d4e34ee1368d4d103d27be2a289ee9a4f08ec3f38d1b027a349c07e8571001e189c2a48d2981fa358a693c23b0fce346c09e8be50c4e152468f879b15072a0c00546279ad2189c1604b1197ca13f421a8325160a1e6a3f3cc83027a08ec3f38d31197e349c0058b310702304c67b8b109a4f320c09e823b0fce34c469382711a520abc024863f15c134a6589843b016e00e46324d27827a08ec3f38d310d5232fa588cb110ad132fe21a84371626304c67b4c839a3608ea583c8f7122e245469d89008fcf272c1d984f50fce15c421a47e793961f9a313c03d18c913d60dc8568847713d411d82798d1207f41128227160e00fa11dc13d04f213d411d82b71952147e05a8b8a847704f413c84fd09ea349c28f823f053235642a2853b0a9235a45e98d290c7e09bc4d28d650f42003c6b9849908fe129c66f8bd10c4e33143a3876510c232fc42d84010042112c641823a9aeb27ac50c4d59827a09e427e84f51a4e147c14c88991ab235cc6a882f30f36003c15a843b093208040fe80ad007e06640e38c0c9ab335cc2538d589ae724bc17984349a4f013c0d881ab145a2f4c21d804703fa02b415a8d269aa3002c1bc8bd29a170ad45dc44f589ea342c6a8868093e3322c4f84d4d9276075a4b6c909115a240446984e70b8a0b44019896c92af22a447e8957119d342e6a6851f04f213f46858271009e28b46b9843a97a3337c4868919118a22c4489890517a223ba6b9cc1303b620da6b8c8690d6221b26b2c8510c6a20fa685cd4d09ea147c13c84fd027a08fc291824f0c7e19243258d651a16205c6b7cd01093235626b2c51f09fa359454e4a21944223126a7cd4f122935a61a4829305813596683834903b6304c21c4d4d89ea09e409e8d4d057a0afc65486410d4e18e435486a1086a28b41b782f3015600fc5a385549a9b0a6432186390d521a8421a8a2d06920a4c1b782c105fe151c26b8c0c9a9712b44114d27833200fa27ac51f09ea09b40278a2d04d209e427e863f0876304c67ec1db109d2fce693889c944322c41fd88d693132434458891311ae241416883ad09ce16f450b495785a2288240bc917121222b4469890114320b443c6c9eb13b51bd64868577122513d635484f48d47222c443889313ea225a28fc04d145a0eca27ac645086e10d407a8a2d009e099a13cc13d047e0a6429184f51a6209e465480b503fa02b434482f3086a11fc3518249048e093428c88170a3e249c24c8c9b001e30743c680510c76206460c876f0b8a1bd2493c4b110160e041b982af056600fc31d864f168e154228fc51f09322b8228fc51908fe147a40bc4a710451a8e27a8279027a32a405a82f3086a11fc0fe8689015a0804698823f0532148c351881704de2dcc02781ab008e0abc159803f0332249c44c863b023a1464291886f10da33f43df8d70924f125c3238d610c7a1b7430c854c902f097c49346a384b209743518499182d1a8e31f851908fe08fc28fc299102d0bce5168293009109e627a8d3104f21a246548681182609d458482ff162610d435184c504da3534134427989ea34c409e8bf31ae635bc13c82711ad20bcc6ba855705fe0abc0238957109d0bce698827904e2013c258863d05e50a2e48c828b12250bce698827904e2013c2588cdf047e0a642918d4a84f334c4127827905e618fc28f42f384f211fc11f82990a46192c6b282ff07ae337c6918a3705e61a5c3df87c10ee61e544c4811d1adb076c54e4d659a6235b263ccc7910a1262627988a511e6238c55b88f485e723ec48c863311ae23bc45889131a720e441ff898905e533ee291881684f333ec31f8d65086a28b41b7827899f708fc14c85231aee18fc66f8cfa9aef35e42a18d769af310d4516829300921f7c4274c5198a221226b7c4f51a622fcc6be8271037235a46bc81ab1ade35b26bfc8f71212245445688d3120230ee2be8c3a9afb35e46b98d31049e18fc28f84f51ae635e436b8bab1aed26ee47d891911ae22c44dd890505a226f26bccd7317e634c46bc8271009e06e40d58d610c321b4c4354d7997e608fc14c8d789af7076454e48179a02205a6bcc6490c7e148c1e74817922e1a5c3df877311ee242448a8633102d35de58984349aeb10646b6cd6d07bd35360278d4c9ae72fcc134863f113135c634d88950b8a224a6b7c4c3098a18626b6cc13195135a60278d67945a10d26b2c2ff0aad2fce3548bf29993332444b4d6185fa0d3c0e64bf389ea32a407a8c13086a0d241498bf28a3f12646b144f58a3e272c27a843b03fa1a22313c9750ea21a5c31387050cbe22a447e8c67119d13d627a851f13960ecc09e823f0532148c6638d611aca359c6b4847f1ada35bc007849919be18ec6924d6f88fe331c14c8523039e150c692886f19be21b424c86b10016005a6b6c63f1ac935ae20288c89ad3272c21a4d67827a147c27a8d651ac2146466389cb0766346411f82990a46152c29f81cf0592003c01e8435094e12641c0812d08fe193c30c8177048e2694436886f19a61efc34b8d5b8d66356c45b4d659ac214644e583b3047e10d46a08d6380162b826b0c9cb076634a612e8927924e208a27ac51f139604f411f81b90492) (q (ReplayFast.packedGroup 6 0x15142a582c299e706c40d581989323230448488ad121e234c48a83fb1321318e685884e83fb10f410081fd0332184c6314b7184b22dc212bc2930ade346c48f8201087a03f412b4b25918235541e788f712122c94487426391ee24242728262998713bc37887710f6a1e442f98911144a241a65ac1610add318e6468199193a180c613c383001d1cfe07e873e97f7013c6b08c9c950302d43cd408d811a0fd23cbcbb703b1178e25685e30f2d1aae355808493df346c0b0856b0ade0cac2f546ab99e621aa134c8670aee21a20f0c15d0f35021609e835503c213f40428d1b04d21aac58283d91ad909a600a82690ae203f400746a9885a15a41c085ea84d3004c19689ee810b078427e813d06aa10fc14c808501fa309c15882b70d52318c2a2853b0c7a2fec24c845d08b6003c01f81b103560664540863f191609a25fdc0fd17f526e636489b89907227444786b5112d318e0f0813d09fa0d543e54c57922e243c35a88ea987b117401f4c27827a078427e8c2708ae0af41ec86a90d5614ec31e81db1a211aae09e8c2707b21aac0f046a98d520212613c13d03c213f41aa8b050f952fce24d8c0c9657011c6b14085827a32d40424a8397e6226a540cd65107e2a0461e8840950321044f3874712be1a9a4c8c3ad132127c64268a0b10951f2e42782679a0e226211dc0d704cd02160f0813d06aa021411d87cb09fa2a746a68d488fc7013469347cb87b21aae27e8cfc8477021411d86390c82078415e85548d4f330c42646a1921622bc46a890313ea244211dc1e10c8a1514435408583c213f409e835500461f2c58282fd0a8e08ec042889909eb1d3c13ac1d7109d02161aa8cfd01ae11f413a8d07010909d636d84df01de315a136c11b008d099e06c81dc84ab1af44dc423b86aa2c1443582531131078609e823b03c203f421684f504aa247c12bc381001d095611d813d03c210b427a80fd04aa31d413a84570d420d5412b84b104da202c1c0856d172e27c454e42578d561f8a12ac2e5002a15c400741e18d4208ec09e8a8305fa2cac1ec82af04aa07841338c7504ae33ea133c63f04cd095e026804b04ae320c565427582be2a0400642678c92153a0f0cc7508c2115c2a585410c9a099c2eb85d503c2094400687db153907866a0825702be07840918a9c84cf2b2c12b8d41168e09d46bd425781f203d46a34255827a08ec5418b2b055e31d41ec82fd06aa2cf4133825704aa18e435385e3001a355a353c7971596355a133c64518ea1a9c5658c631a3610c41338c271a8f01c40224d2d8cba138c5e646a18c8608ec09e86a101fa10b427a864b04e11a8611d813d06aa2cf435082ff0c960fd407c8cfb9a3609c2350c35505922c4c23183d31a3d08ee09e823b08ae1a8469680fd19f62fec31e8cfb9a5a11fc350813d0476118451b8457047e0a6467d4d4184da1b7464ec1b9193934ee44d86b3111d34b6696813d06aa08ec35083d9153a34ec64581d89a771cfc1364a8386aa2c4c54182c29a631b4c5a34d2d827a08ec0278a2d08c6012c21e8a9d0fbe02da693c04f04e1347e1fa806f08791a86354813d0d4232d6009829313dd1a8611d813d18ea118422b835505320b0c17e86a1196a18e451b843f0a46226468b8d1f0c821ea268fcc6b04c50976691825c9a2f1b042ee8b46999723dc3198914996b1cfc516800b13dd1cfe02680f5145a10f2350c2fd037206ac35086410c72345a131c8f7122a2f34487423b827a0d544e58d1905ca004c11d826308b610f407e86a90e7e18f45fdc4b1009e2fea39fc6a901fa119c009873f04da1d3c6898a9c935f071c6a3473f81fa116c02781b9035612c4323854f1a8e192c13443cf8eee1bcc46089e711a5098e09e835505920b9468c89cb087e08fc14c8523198e28dc1318cb501fa0f3c0078d410932129c2a5854319be357469187e6879f11fc51b8cc7087e08fc29183cf0a96150c69687a90e7e244469e89af12051cfe6918a37198e08fc3f38bf30d62093c43443cf922a06ac0dc804f01fa11fc663843f047e0f3c25884bf0c32348c6a786710e7e245a1e7c23f0a46125c32383ce996b04f4595c9cb05ca2a0e00989ef847610f23f3c7a90ce21ecc3d6877312ea34e42778cbb0d29098e009823b087a03f4256800f04c6332a12ec7710f5e19c469e423b819a03d405b413d827a08ec3f3825d09fa346c4f782b71a620af415f8a831a3e35440248d630a8a14ec0e485eb0ad6058401f864f196a194c2588b2b07bd347e5418d1b125e322421b804902c207f42b581990c06320e28b85ea95071aa464481610d4e15aa4f7c23b04ba346c3f3813d190603f46a889ef0a920ac43cd49ef990603f411d825d1a362a0c6b48569070227bc6b14c838476097468d84fd0fce04f45f2892f086a347c0248325160a2b82541c6a91a7509e65db81dc84bb1f9c13c825d150634c43f38d271906354411d813d1a960abc02880490f321e7c6ac854b0a86005c0a38c189ab301245704d4b962610ec100856e84bb34c43f38d27190609746a54d279a621f9c11d813d17ca24bc644843502c22c4c69d856b008e349a69dc13d04761f9c4978be5008e0124698825d10452a0e3f3823b027a272c1d98bd3086a2a0c2b486ab0702003c0e78d2780922b84630c54b0a8617aa541c1b9123e011a3f3c7e71a4e) (ReplayFast.packedGroup 6 0x178407b84fd04e9178607b889912de14f42f04a85887203c414245e18bc22a1415f8928950b35a45768d5892df155444c80f7057624a6645884e8bcb0cac24c843484db15ac60d826d0bd50bb606881a284ab23f44548ab119ce0bb20adc0f702b6095444c45d391a60ff446045679a0e213a0adc15b095e03dc2e98641009613f45b28437069202c458480450ace25ba2e9c4af009a359a0adc0f709fa02142f282bf0ba6126c21b8b0d12522a1400580ab02b600fa586c49b086a304c5ca86c303b620ea542cd2d15c1174e2e985e5198203da352c85910c221741c886a48ba7179458689291ac203dc27e85d319b215ac54284370d3e186462481c7038a05aa542c5d30ad633646ae8b7115092c3607b85e5057a32a460983df0c861092502c85913a22192352c859161a21922f2c5e5093610d421b8d6905fe0bf465b84d90d8635122f2c0f7010a190c6ab89291ab20aec3228a050bca1a7c352843319b215ac595800b02b6069c01f889917921a7606a8b908bcb24a46ac82bb086e179434e8cd90ad6357401f8b7182b62dc26aec0390156011c0b5482980aa20a2588c8c9089622ca2f2c929010a1ab42f2800b001a2c42502ca05086935666b486271a8200326abc6430532355c6064b2b895a2caa5caca2d172a12b43564d5781ee151c6b482c1086a10ec01d834f095a2dc42ef869f0c32071444c4d4d845a213a035c06b0059352e1168a9c9a9312746884d47889623926a0c569036615ba60cc8650b8221a25bec00b183a30640068b7d193534b62f28cd9008d080621a832b07be32fc100804b0bd5056e2f2815b0ad5349e44088f7122a2404696890e9a2310e426c80eb016d07f614c81fc97e7218c5cdc14710d125ce2778ccc81ef03dc4b946ab8d5632a467983de972b0dec51649738a9e2006324886a83fb272c5f9843481ef22640fe8a9d06aa322c1728c75038e03dc04288010bfe09fa400c35505ca31d41ec856b19162e520fec89901ee2004576832513962c4c17f81fd0c06159c54e83df00fa01ec645803f1a6a01120fec0f710022bb458982ff064a272c1ef8a9d00fa01ec0fe480181ee20042eb89730baa00343cd480181ee174417f8b9b057215ac1ef86e50656200466cc1650ad52e6e4e585689613029c05881fd83fa00fa400c80102b6358a400c03f02d601e402346e5886a33cc21d45d19626154c2e88568840310dc65f85e900da07f6565804481ef1b945008b9b0dca28044008cd905fe2c24163803d139610ec01d892b002205c42a081fd010a34440a1864d01ee129c5b886810bfe0802688ca011a4e2c266548b0919e703dc6094cd98dca28044008b130586073c21d803b0d1225f449587df046d200621a86ab13951b960fe852319e6200468885410f52125c23f8ccb1aa60a6448b87eb102a20cc44088f71212245448088d319b215f42e2876f137a25d44af878305a60b5434d84eb0ac22b9c0f886e5077205f269cc5db038a338a400ccf303fa0214688854110d634e43258a9d0fbe202c40081e3022a076c1ec807d125632a269cc2e51a4f0b1c4e5843b007624ac03780f70022192c258804f1a4b05040f14d1190d619242a94d0b91d6101c4604cf391321aec67986d7124e32da67ec8fb121a246469c86ef144933ce35d8c1f05722a7464586ab07b2076265bc2ff05fa135a60bc86310ce2a2440943a5886a0e9465b46bb96260b0c1aa843483fb07f435d8a0188c20b920fec1fd05fe0bf4500808511321b0460b8a2f0bbe33ae0e28618982f1b0460f86ad0bbe177430186ab145a118c21e8b7117f703ac1424b71801602da500c49b0d7e135c493c45705c91aae21a8cbf074b0134516425f8ee6093640c8908840318440dd41fd8c82154a09ec891144a2252042c523047e04f41aa80850d560934149829104ae1cfc0fe84fd05620adc2a2853b0c7e18e42f3825f0072249c007826f074a08644d2847d0a32126421e838304020e140cc81bd0c7a214c6b889f10d2a27ac50049f193e217042df88fc94031a543e087950bea23fc45588d113e6241a4f8c8ff0b8a241a353c6a7140227c2493c63f087e0924679820d176e08946b28519150618f443686750f66178e3be86a684bf10fc11f893f007e146405680d708ba10f413c8bd119be11fc6b286970f7a1ebc4f8886c83fb0934355825f055e357c04286ab049a04f412f863f18ea0f6422b82570e7e005431c85e304de08640fe81d9025d07f609e825f18ea0214355824d0c7e095c39f8293052218e422b85e304de18f423180150026249c0fe45e38c9e2fea12fc085049a095c39f829105261aac09e835505320b2468c854b0a86148c00a863904be00e42f3843f047e18fc1308cc708fa178c5418249001e1e5e24c83828bc714646918cfc84c30894327868284bf08fc49f803f198e02b422e80d9087a2dc466f847f1a4909363558085027a0d5467d8797049a13f429d8b0518ea18e44f7424d8f2e04f41aa86ab19f6021459e82c7058631d417e854313de097c12682610bc6305a3cbc13d06aa1aac67d80850f2e13f429d8549160a115c1ec82790c721f9e31e8d0e8f2f04f41aa86ab19f6021421f82990a460b1c161845707b211842a187970c72337c28c87a91a4608fc63c825d0f7a342c3258ceb0fce2462685cc790a3233f63f3886c99f7))) (q (q (ReplayFast.packedGroup 6 0x152c5898bd3002e1db2699cd4f093631aa696c21b11313306677843300b6082c0b08167007e03543cd8cc11aa134865008d1188660812677c43b03fe15ba660c0fb00e1251e25780b5128e354260cc8fb121a33bc48c4bed894e12646064a7d8f661eb43b98975103629364f88692948f2264519c5df0d8233aa50fc47f094e126446cc8d9122d244621a8437069202b401f47a7893a207a3a6c9e50b7e1ee2393cc1902760032382c15d02351aee36b8a7c87af005c4274201922222fa0f0c7850ac1016e0b4820a802f00bc042801700b60d541ec8c7502df2edc526827880b705bc329816f0c7605bc31e816f005e005c600805b040202141ef81e10d762c4c31c855100fa2a1c161803d15da12c4027838107ad19ee418880f115223f43f28bed12ad0f5e3278d33148e05da0f0c07b00fa016c31c81e0840305bc31d801702de106459d807b00fa021431c802f00b630040f08b1305861aec576803d069e12641008b530da204b44d281a2840300340b18203042e068c368855083c30ae42a58bb7007e31ec5a9416f805e005c0b782ff07ae0784589820100a21092100c01702de0bfc01783d703c21aec161834f16262bb410085570fb612640068d3911310b962be88948403005c017816f05fe0f5c2a981e189fa0afc13c416f805e300400b808507be01f403d82e502de016c0f08b1305861aec576803d069e2a1c10086410c8e145c258804f0e9a085c5bd416f802e0f7c03d807d005e021402d816f0572154a172c01707be01ec03e802f010a016c17282010a822c4c16186bb15da0d3c3cd84991a22003430881c503450806042802f002e016c100855685cb016c2a9820187be01ec03e81e1857205be5db803f03c2080a02dc4fd057e2ee200bc02f002e0d541728bb709fa075a028c3f10869005e017808504022f4c60082990a4628cc16381cf1a3205bc663803d1982152c2a1805b00a22d4c321801680a32eec33d820d042e1ea46918cc71622224427786f10f6a014444d467b8406045c0eb40518fee0ea433d8705089622f200bccc70f4a1c9c02880170f3e1e743d384e30b060fe450f802080b72f4c600863918922d4c5dd87a90a32179c3cb8b7d02c6080c1068217113a016c54189f1112606ec099851111361dec3d787f69a23003409d81630a2e06ea673cce70405097e12f88f699df206437783a899cf23dc106825f9212245412f87b30751330651982c7007a00bc0428cc1025a045c1018cc9842e2262660c02f010a08045e98a33058e00ec1b68898989302cc24e8438946700bc042820117a613f45194c1b90b618d44364c199a4200321b6c21706d92fee5dd8049140315a46a085ea84030d244e58bb709fa080c1028279016a17a40b0815d05e500be0178b650402280411cc64f0d010806017863b005e08e45b282010a9633ec58983550ca62caa406c04f10192de6359886084032d94100855087570a2c6628cf519de0eaa595c6e507bd080654e8b7904720ae45b28b2b19161f7c10083d918ea077c0918b53808e01240228b7c840308e417f83df04022e42405c1db03260762339c14710f5080611c82b9005e0bfc1ef807d007e01ec3398b651656080431e880b10222b2a339c02f04722d944938419167619cc2a18b528ce700bc11c841916762d9449386730a962d4e58986e48ce72d942a8802f153608e415c802f08322cec042807d007e19cc64586d504fe06340eb4673805e08e420c8b3b00fa2d9449382fd0c9e068a11cc239153600ba11cc02f16ca073c2a1854b05ca2cac29182390532272c31f8b5319be19cc5e4c6e503b119ce6768cc7041a27f4691886d0ce62e563d98773182d2d4e66f88fb1232241448988c511de138c402844b179908e60178b65039e150c2a582ff058e00ec4e58d1905ca2cac04282390daa32dc372843b16a60044495423985ca272c163803d007608e402d81d7025a045c08a80110ade352468885e7093206ec5be46a58f7e224c12ac7350efa218412a89db0d4a339446846a58e6a1a924c4c98911892d965b28a9c97231b946548a2d009a304a5b2cb65057e13f46838b79805e2dc631f885693fb35044b789fc96cb00bc2a48023153615246b484fd0dca076a595c639005d1dd61d683f90ee92c46664889a955b2ab44508d6b11652c3658888d49223244422588e884eb351c48140f7900a19d2017c02f06aa09d407b47cb946e1f2c3504a858c8a21aa3e5c671112a15dc44b42ed8aaa099e498889882cb125c21a402f805e1a246a68898805f21ac325802e82b70afc133402f81ee13f401782bf0f9500be0ad80f705da14e42a381650a4600bc52ac91715aa23666868901121222b446088d30b8a139c5ea406b9216233c4738021117900be07b82ed0a8e0b041a78d69150a13f4042884f03b6304c21c8499113200bc0e28ce31836295403581e2805f00bc46c81e285db0bb443545678aee17ca176c64b05da19242aa42ed82b6059407b84fd05320bfc17e82bd0576159c36d8c0d09c2213c17681d69613220c43c844b10e52a160b28a8495ab334448b4ab195aa2312542c04d145a2bb2313cc190d25059607b8165057e09d627e87ca82cb03dc13a8547010a35a431385690ade201c30185d502ca22645fd8a8492df0cac5bc45e183820662136c16504d9038e19580e284eb) (ReplayFast.packedGroup 6 0x222c449866d110d0f0666384cb0a321b4423f81c5134a18642dd89bb0c7e331c3d4886d078218bc1e18977113e1dbc3a885cb07fa102445045cb90ba18bc50243c3914a232c5d888f08783331c3d485cb122225dc3b787770e021bcc44f83ad07820f0c56688a0913f227c45e4911914a102445c45cb998e1ea42e589770ede1ddc380873712ae227c1d6885c8b97229445c88cb0b9623c2300c6d112220acc300492b80fe127424c800f03fa0a4c21d80ad010a18e46a0853f0a8a125c2a5847f002a0a6429184d9099624ac164803d025a00d466385190da207144d286190b7626ec34987bf19a62142495c2b3007e0564300ca4900691366149843b015a127424c800f0da2151426c8d190ca6138226cc6d10a7e005420c82b30c7e138401f81430c26180453741fd80fe0a4c0fe8434843331fc26c41fd80fe0a4c009821903fa10ec5768b9f0d111e0e4848901115a230446984e70edb17145e541fd83fa34cc10c807f0526004c042843b15da24ac5cf8989018e34043c1889883fb01fc14981cf0eda28c424d84a903fa0a6415b8c0c94631db424d84ad1ac201fc1498aed148e003a3b6c07f052608640e7876d146211fc14c8523199608f2518c08500fe0864149843b002624ac0638aed173e22645bd87838dae126414181c5001d1db6009829308762bb45cf84fd0dca350a12fc899038a09f211ec917121223dc48785750f05086610c8c01109d086603f8293039e10ec0568aed002a021412f86af1a66262468088991ade071410c8d39069e132c10d828284331db466589891a02125c00a8d6f1a6622640e286af0532148c5188d190c3216ec11e82ad043226ea11ecd331ade1abc44c81c5047a0214524c21b040528c650f876d9312005427e82b50eda00fa4c4cd33095a126c516476d913235bc10d85e084bf01fc14981cf087602b4576825f095a12a424d800f1ac21db451881fd931207f2518c07f0526097c24d8aed095a28b60078d61148d287e15785528edb0a6415b82b5007e303434fc5df03861a7c30c425f80fe0a4c0e7843b015a2bb412f876d143e28b414c8bed001e021401f8159109e2edc1014a2d855a155a50fc76d13130abc2ab4783921223dc4878b3510251db627e8c628c2322544f288688bc305642f0425f80fe0a4c0e78aed08761db430785ff0c22097c42782171645097e12f8539015a0054042884f04061e0c01e812d03ad1e0e01f8727830e075a12fc0ad010a0a642918783041a07fc12f86110bfe146423f852305620adc15a8a1f176e003c39381ba8f07021448b8203029a26243d485190532148c48a8909120223dc40c857d0b8a1dbc3c18560913f230c459889f187622ea510c3ad13a1262629184fd05620adc15a8a1f007e003c0ac8c8c8edb01fc14981cf087602b45768085109e33243b6496f801e05dc1d5476d84061db4488c1a704791db600a816d001e1a961d5818504050eae1b983810c3108f60ac81b31a2a00fa10ccccb1afd08063df84e70efa269a0e7caed12de3504007407f805e0f5c10086af0d0201fc497843512220d2467d863919be073c65b8d73145a2c4c31d815d009e32f20e7c02f02c20d2467d80851506318410c8a4880ff0f5c31c802f07ae08043578681047a2afc5768bd308fe005c042876d0c7601fc5418cdf0bce126424b800d02c6080c10d81cf0aa20bfc656827b037604e44368c3510dd073e2918549057e18fc426886d0d6204c6510898880ff00bc1eb801704021abc340823d157e2f4c3b6863b087602b457685450a9633ec0e7803d026201fc0b1800d0c7e1264436826d96f221ba100c3d7005e09b410086a5086a10dc6b98911145a07fc31d819307551a961eb82390d49251e46588a511ea23ec5758bc711c5241e47e890d1152233c473890713e22f1c4d346a587ae18e401783d7040209b455f843b002e08344a3863b03fe11fc14c85230d4a28c463c87f78a321ea460c89f10d261efc3de87730f5e1fdc69e4a318a3211fc29184fd0a76046c393c13310a62124509884a8d4b09b4017801707ae08044a38abf087607fc0568aed17a615142a5853f19f6073c01e813100ff01fc1d5c04f15a501fe03f83df146234ba100c26d07ae00bc00b80850d1208046b98c7b1221080655f8bd315da0804256876d18460032100cabf087602b4576847f0532148c28c8727128e080c0ae8163007e003425384990c761a9463c8d2307561ea415c8c1114fa19c4666820112ee1dbc3bb89750de63352352c64f007e146414c85230a920afc31f805d17a22ab44f8827f0d4a1a4a4a3cabf17a61db2393cabf15da0a6429185450a9614fc393820302c6003431f84a710da212463c884710a620f4425884118a230c2393cbd3171109b61eb802f128e33bc4978435086e322405981ff032618e41a48cfb065600bc630872704d931861a48cfb0656011c630856a99df0f5c11c823d928e00bc6778d11010a00bc00b83490866272c589821b05fe0f7c06a823c9a23021401783d7002e15246778d69069210cc105821b02c2194c11e80d51301251e0178017010a29243448947125e1db2630c5eb18c214ec5894947810a00bc52480171a22251c3b64d119a8a02140178a4907ae351c6888bd30c762d4a6a3cd45010a00bc1eb853b1a2227f26a2c085005e29241eb8545005e)) (q (ReplayFast.packedGroup 6 0x12b64f982d1142908e60e18239153a193c00244a9823a21843d4886310b61dd4445428b907e18dc42342558d9226da11ec1990fb2343a11cc239038601ac23f8355047a12b4406828b058e0b242a186a904a90a2e0e1863b095a01ac63a84a9055e08f411c847f087e0a642918811095e1ea4662828b120e27c44fc84bf928e23c2254c06b085e021425444af80d610b448f856d02c200ba256c23d0472070c035842d08fe0d5421f82990a46249c22b82750592331c6a0854319fa1ea428c8a4d04ba1ef211ec239038601ac216847f06aa14ec2a4823d102215a42568255058112b6035842f010a0adc63a84a9871a00ba11ec1c30a9214ec11c806b085a11fc1aa843f010a148c22b845d0932127425f84c1058200fc500800f002a04c428c85e7149a1efc3de877d0f5e1a8411e824d0f9618fc12fc63510b509360e0863f0506050c0c481ba847b1aac308423980d6070c2a283550a960b2463a83d910162a720fec1df1539070e0e184ad0472097c25481fd049a1a7c14c8523095e11fc3fb823c895f0ac4323855484bf070c12f84ad8d5e26dc44c425f80d6070c22d869f1236093411c843f0532148c592824d00d6070c22d869f03fa11fc21f82b104be190448d88eb1182234c480890f140622b212fc06b0386116c126825f0dbe098e002884e84bf01ac0e1835509fa13d2126c26703871a7c11c806b06aa10fc14c8523038611f406b80d9049a34cc60684a90a32201c131424d838609340fe85e100d60d5434f847d01b2034c042825e849b01ac1aa869f038608e40fe847f087e093425684af1459201e27e8d42849b246c68e82990a46245440382c911ee0f3c2a0824c900f148c158853911b1070e11c806b087e0a64291849b0a32070c6998263053201ac21f84970d3e070c69981fd04720ac44c841c380d60d5422e803f098212fc0fe8275010a070c14288988d3f07f415b82af0d3e155a3e4c64b10d51a7e035846108ae31d42318355010a1f242568a2f1ac21a7a3e4c899153a322c5438b7a8ba310bc1c68c74847307f400a806b085a0d540428299123e24d40718d410b7609d42f0800f095e03c411c85d118ca00e40c4818508fa1a8c42787c900091fde6aa88c08f9309f436f46a3900e1a0a2e8c4af08fe10fc0b0893f1a02245c68e89150cae1a4c3df874b11d6230451a88d2847307f4035842d1a82038c00784af01e209d449a808507b231d42308189030a061c11c86d905060ab60ef883a847307f415782b70ba107f60358085005e0d542178b1a80ff0574105406b80fe0a4c0fe823900d610d210cc419043101ae03582ad00fd178e2f187be855b0a4c00982ac8bc3129c255800e84ab337c12a42ad88762bb43728b9f1af509d624c849d001d01ae035807f0526021421d8aed015a178413a86af19be2c4425682ac84eb07f431c82748c031a8c44a42ad801e1bcc320812f8d5600540978551055a1a9213ac5e100fe0a4c576806b039e07f43008275009e18f4258477790c2112c42d427588fe003c25382558c7e18ec43785190532148c52687bf0f7a1f0c3b987af0ed621b412a8d23198e1ea44b98a2284ab148c430829905622ab412a88ff154a22ec13a89ec8c0301fc035860103f9178603f8293087602b4576806b03fa021431c8499001e178454186af0de61ddc54146f3842e1bca3bbc6ab002a04bc35282ad1abd178603f829315da126400781cf010a07f431c843b015a01ac2f0860105262bb424c800f0c72125c21d80ad08fe184431f863b10de224c38dc8631736226a308c0150a460ac429d82b50c7e179c0988143007e18444f881590f7e1f040dd877d0f2a06f435088690be615dc4334601856e0abc6af45e18c021782379c203034e09fa2f0c6ab002a004c2f0821706da080c0c3812c8bc31aac663847f002a04bc31d85e08de3131c14045e18d560a6429185510fee0ab410685e08d5713f415a86a5843617862f0803e8c030acc5248159007d0f060e2828280d701fc149806b03fa152c2a28013078207f432981fd00fe0a4c0e7806b0a8a1aaa1e0c2c900762be2035c1fd0e3607f431c83c100d61804336cd3b1139180603586af03fa15143008cc700fe0a4c0e78aed0c7214641e0853f0a9611fc04282990a461a94462890d123222c447788fb120a206c2be844b0cda1bc446b87b5094e19e4007820d18711a960fe85450a96180403583c10a7e148c31e8cc708fe356c2fe406b83fa15142a58601059200f403f829315da18e41e0806b0c7a12c4027864f12dd01ae1e081fd0a7e152c2a2807f0526073c3008639002a0b2401e812d0532148c4d2863d0f92146423f806b0bfb18fc436406b955a331c66987b30f7e1a4c65d889f12ee1ddc379806b0b8a17f4472460180fe0a4c21d80ad056600fc0fe863f15da18e40e783c1010a0a6431e860110de34ec345853f0a96151423f852309621db45db864f0d491db667f886d19a61efc62886928c0300fc2e5c6d30787086c5d443c183fa1b44340807f03fa0f041e144d98c7e21ba1e1c293093a152c2a283c31a6e10ea1e1c41916550f0603f8293093a12640078d41092e02140fe86390a7e152c2a2847f002a0a64291843b015a24ac26c8601198e0b2401e812d07820f0c69f89188787331c3d483c3121622bc46189030eda23521e1c8911112) (ReplayFast.packedGroup 6 0x8f403f8437086a042c1f1423d802202d4497807b027a117c094827880ff01fc63a410b8a0e04a4093810b0bd102162a38523010a1f2452a42398b8a285a0ccc327001d05ce01e8b4e827b10f41a58bb7025f081410481b102d902162a38085125e226409786bb074210dc056803f109e04a41b6412f810a24bc0178165086e02b442785070252049c01f810b86421e6a042c02f08b2117401f884f00ff04a4283406f82522ee2035c90113b62422017c0170c7600ba018c00f016610f2017c801002f00c431c802f0062095411c801700d60d5403f82c70c7a14fc4e5843d08b6119c49f8015002610fc14c852300de02dc026804b1402042c0b98a9d0fb218fc254819880df01ac018802f04c224fa018c07f0a9e005c03f89cb00d60d541638239005e10f40098467006202dc025845b167a0b2417f8d1f127e10fc037893503121a8a037c91b0fee0b1c00a82990a461ea40b983cf109e00143ec8c8d023a33e2018c07f0a9e005c03f89cb00d60d541638239005e10f4059893f044a346459e808504c617fc0188202805f00bc31c812f002e01ac1aa807f059200bc29f8cc7058e005400982ff1a32272c11c843f010a0a642918c1f087a117403780b7009a012c0758a010282137c35786d503c621b45ca813c825f005c035835500fe00bc29f8cc7058e34644e58b3d047210fc04282990a46307c21e845d016600fc65a85e70706003c0ac823d0daa1bcc097423d8bce348c28c87a9150633f412e89f111261dec3c88511026606ec0de8cc30be623d2017c01700fe01ac1aa82c700260b2417f8d19139608e421f82990a46307c21e845d005e08f405b80eb09be1abc35f8d26847b02140358355002e01fc1638239183e2cf401789cb087a02cc2a785430d7e003c2ef86ac805f01ac1aa801700fe0b1c11c8c1f08ba272c21e801305920bfc68c802f016e03ac26f854f0dae2262017c07f160e01ac1aa801700fe08e460f845d005d061636b827e80ff061431c806b049a116c00b807f16ca0ac411c818508ce0a4c21e863d06aa14fc12a8013016e012c0858015009a24fc27e8a0102e608f2126c06b06aa08e400b807f16ca0a4c0c28013010a10f406680b7007e11f40758b710daa093414042758efa18020c2c18500fe2d9415882ec849b063c142418580fe2d94158855500fe2d941498239002601ac00b8085087a033405b80eb06aa11f401f88990dae071c142407f849a18e40358085030a24fc381808500d6061449f838d08620934161818505fa0bd4035893f044a08e41aa8085128a080c1c1815900fd06161268275002e01ac1aa80850532190c0c2829108fa02b458d429188ba0fd401f41859132303410d845d007e1b0c101818504fd093613a84fd002e08e40358355010a0a641268549160a35a4148863f087a0334059803f196a2ee41e182250c9e2b621e1c0cd0bce10fc291847d0c7a35941e1821b0d4a003c1c1838509a609f443481bd10a230cc25f85f50bee27c437a44bf8f261e4439a87af141622a446788bd07f6255a1e1c43f1aca21b454186a680ff0ac4504807e849b01ac1aa8085049a00fc0568954849b09d411c806b010a0b0c17a82fd07ea179c1e1824d07050f0e042806b05860ac41fa803909fa08e41aa8a0911321a9403fcae1016601fc02242c384ea1552156c4d3050509d62a284fd002e08e403583550a8e35a41608291087a0334059803f04ea089456c860f0bfe00c46464275802e01ac1aa85471ad208e421e80cd08fa00be01f8085005e22620b7c39b0f2d00be36b83c2802f0b0c31c82c3047201ac00b863d08ae0ab42b6846108c610fc14c852302de00bc0098293055e10f405b804d14021ea428c8cc519ea2f3425f416f858601ac1aa80170c7a115c156856d08c231d41ec843f010a0a64291816f18f209d43d4851919fa09743de8cf11499005e161806b08ae0ab463a80850a920adc017801707ea1f9a156c2c3047201ac1aa85450c7a33ec009854b1626115c2308c7507b2118c21f80850532148c21e82ad0a9a02dc026804b1ac217b46988b708a9b18fc2e5866d02de21bc431888b10da334c3b687b3090a289447343d7843609fa156c2c30a8a152c5898239087a01ac1aa8cfb18ea0f64042891f126a35042ea86030312061c00780eb04fa0ab21d5c4e3134d0b0e1d582c30a9a0abc1eb42c38756287c16145438bba1ab430783828587150c042806b06aa0eac63a802f05862c6c17e80b5016622645198d1715c10fd61268cb480630564613402d806200b41fa45438756287c03584610756115c6808c75010a0a64291802f04ea0e3405a879b02ba339a13acc7502c209d21d5c2b707ad09d663a856f049b10c41c6423980d60d540e183ab047214ec2a182c88473070c31c806b06aa070c1d5853f04721abc042856d08b611742608a83007e0934163827503820a12126c1c3047201ac1aa83ab0a7e15b404284fd049a2c122b6ccdf04aa320a126c0150d5e10b422d845d0932130413a8a83007e28042f3824c8a7f15142a582c8875708e40e1806b08c2115c29f863d075514fe29f864119bd0eae0e1863900d6115c2308c7504721abc0e1842d010a19b466f880d038e0eac6b084b11a6203c42f6828309eb06242b74239838618f411c42078436081a11cc1c30c7208e2257cba51091))))) (q (q (q (ReplayFast.packedGroup 6 0x24042a985231182226439586ef110207e447581110cae20cc3f582e70bde1f2446980c3133a138c47585ff0896195c41988150fd61a4c34b85cf0d4a1ecc3db84070ee61dac35541f980fe154c44c872b02af1f2456a40018cae138c00085cf179e1a7a000c9210e0e1cb4000411195a2162c08840018e2a156437380bb1632084423e87b30f5a10dc3be871d013200040ab81f88ddf085c39a86c3124a080c19286ef0166059c131800e8e6b098c124824b1ac51cae1d186d70e56127424c8d630bae33aa395c3a30c82322c36b871985ea1a3c0e385d50bae358c08382868deb096c12c8d628ddf2eec54045ff8b1217fc088c6ef17ed039e3b8871f15a21bfc37387191242039c0fc811103ed1bc60af8d3486db0cb41b646ed98ea0aac03e8cf68d872edc32146bf8b260c941cf82b908be0d6a355c4b9096e03840218741072a0aa41a084ee8d4f1f64344450d8a1a0fa2352cb19153d1a8e3a083948d43175c0e28249188e0a0a321c205040602b432146418b2600bc320469f826e173c5fa468f87461b5c17a8595168d0bd601f810905e9190e0b0803e8c83164c192861188b20d6a013c029004e144a300c44f0b1219c212ec41704b90e960c38c0285af105c22b83a48003000409a82d70a2517fe154858909dd0d9e1b3828c82ff197c34987bd0f0a1ebc3df877313f22f6c40c83a9074e0d0c0bf80c506ca2abc14642c58ee21ebc16243a5874a0f6a2fbc21d0d0d17d63658686878b115c5d541ed8afa1dc43d7878512ee28941d4883f041a15841e2814d0eba07b441c85e1848e080a2efc7850f5e289417f83a685db1ef464082ec8b9700f462c456380f60f8a1e1c3c3025224fc57443c38326165c09387d9064a319203fc07f1132213c11681d709f604a449f8688859b127421b407f80fe245a085c32d07ea2f9421e80cd14c901fe085807f109e0f0c2a6839707ea141c094812718ca1e6c19282cd007d0f0e085890f122a24242bb890109ce21ac2e0807f10661fac6768d4f0a4615541e186231a3a2c7c475864b11a62b543f487b1137e284c50b87bf037e04d43aa8be907d6022441543c39102213c2aa890f121215dc48084e70b82148c32583c30f7a1ebc3c28a0b14c2157c21f820d061e2f221e1c8d305ce243c48485771202139c2e08833102a1fac5268695165e302c5bf8cd1092a2c7c38588c10e8a0eb40f4877b0f2213ac03585f110562dac0e9845316ad07a63d7878503d229821cbc4fb0b322cb21b0c4e90a1d0cee1b0836b0f261df44ed410b8216163c03f854d109e141c094812718ca0c94196803f0f360b3603b81d904562262155c07d0785042e03f884f0676340444c8917122a151c2f7854d09da148c435864b055622b448089090b8a234c4f9877f0f821abc51b84930d361e0c11f8a8b08ae16c41f183db0dca01ec0858507086e075437842ab915a2d3448089090b8a234c4f9877f0f82220451b82ab059a0d1624a869a859b12cc21388ad120224242e288d313e61e0439b877b0f0a0b442738833102a25b401982f1067a0e5c3a0873900860a342b142ab915a240448485c511a627cc3c087590ef61e1427388811066205451b868f15ce1e0c39583bf08ae0f8c1ed86e507ee0c3c4b682cd0abe15fc155433b922e2454427807f146e151c2a6852310d61fac40a88331202242445688810b8a139c3258899102e234c4f9877b0efe1ebc3c287c10d262dfc23f8cd103d20d1468e8457151625e41f184350b620cea1a2c881106620543f580f714ae10fc2b983450b022a7c22a88c112f20f8c21a833b80f6042a0f4c20f042207a419d8a9e8adb08fc4cd454d89f2005a2a1c21b193d14fe538820889fb13f432b886c89fb1a4c567886880ff01fc27d884f134a226226fc42f07e20f6a25fcc75086d12a64e883cf875a216a163c225127d01fe03f802f0a0e213c09ecc01025224fa03fc02f00fe04f41e782c701c612a468d8d28879f2eec0b483cf064a0cac2b58125007e17ac0568d1b00b50b1e1fa82c70f3512a60718a01065a10b41928cc11a410b1e05a82fd125e10f44f78d1b064a0cac01f82c700150fd619682970ad20dfc50043cf977605a408d832b0ad606dc2f5413d827a245a1e0c9ad0d2904f603f89f10a32353c0f28523084e04f423f8a4d0f7e1ef43e0877d0f0a1e54480890f122a242403584eb0aee139c3a6855f0ac217c40aa835f066a0a3c376413d909e00bc28381270252146403f8d4f0a46243c48a89090aee24541e0879b064e31d468e83c10f3610fc09e84310ce20a5c3d982cb0efa01aa1e1cc7507c50f0605a813d125d0db616d8296864f10dc21a80ad064200fa17fc43f061e10d217ec0b5125e0e34102843d18ea0a4406c834b08f90bd614882c885db1ebc53042c989ba0c0426d407f80fe0b0c13182c91ac602cc07e80fb0956016c0a081e30c990b2603f82c304c600bc6b180b3109e141c0948127086e10f44f48c75064a0cb458d847d0f360b1e07c80d700e10b0e2eb8b5e8523116461e4263865617542b4407f922e01fc23f85190a8e00bc29187c9109e2404456890911a617144f9877f0f821a4c34d86af1a0222643c1823f08ae126424e8217124a0f6c05a84c707822b82130c2490781097622b83da849b0fec553423d884a0f6a042c5cf008501fe042802f109e) (q (ReplayFast.packedGroup 6 0x151410c88190c7a206c412c6b30c7e218240dc5c5153a0b1431f877b0756217240cc63f10c5205e24287ba90271f3c42e4807854e25da10cc7970e3a15142a585230c7a03ac10c87e78c7e217210cc7e715f903ae22b89790832086407583de8fcf18fc3e7ccc70f5221bc3e7885910da269c3bd8771182e216c15388628fa718fc38e47cf8b8a219a3e5cc5110a51e6e65d88fa8f2f18e438e47938b561194340478d958e234a3c1c291086d1db614884348e870c3c39cc4e713091cd62318c7514ca2b0c0c3856a8e5b0cac3e946bf997e1afa075c0eb18251cae2b58b970a0d1c7654280008e33094c435471594d2098a029c82f00a62092377c8f11172288446546ed8212137235fc43718260f8a0e7c32d039d0aae01c82aa8d571184342868104461f641ab834d0dca0f8a33cc59f08ce250c34243759842072c1ba85688a9f05845ee407f815a29c4016400180fe00042a7464198ea0f6a25ec14711d10f1606780d103b10bfe22c839d09ad0b2645f814711850006000891684cf2aec25e86e08203164c08041b1825a045c01b415f82be326c3cc816717b900061338000802f06c4102400180fe23dc0008ccb1a02226448a801705fe154c24b847f041a240429182c91212335c44083c5109e322c15c825c878b17142be88d30cae138c41988150fd623042e983ad0c82285c3c387b30f7e0b542b086790d36053c5a142ff8002226403f86af11ee332c68080170aa6083448a8657120220cc3f58523078a230416489090afa171466b88810f92234c2e986410f0e1ecc1d382ff0cf119061d684e30ee61d543be870d102625a45f489c303a60a8455a45df863a1aac1ad42c986d624a200bc0011132340435782c9002d0e0e0e285d7188d005e0008d01002e01fc35783c50aa5005e00088991a021abc00b82c9893212746b181c510d6093c13f401780fe154c4278001113234041d186af00fe332c32087c910d6005c1648109020e135c17c83830bbe09fa1c1c603038a071c6b1803f063a0e0a2efc0011a020e8c357807f1996226432087c910d6005c26b82f90592041c0848277049e358c35f803f0bbe0c7435546bf807a10d41bd8ce300d70654596401791a610fc14881c7050e1344083801d0ba6213c0e383a31182148c13f824f1ac601ac182801713961aae2fc838280d7071c165837f00d6338c3bd8c710e921a9603989e28d1f04740ef46418002226468086af0c82126424e8d63038a175c62382868c830004680889900fe1abc2a9836b0e31180623089c917e21a044c38a290196329a2efc3a1005e0d6c6718c9d063a17b20a5c00f0295171e10d8249050514fe0088080890f33443dd88d28717197c525417f9142121445141758f9e209445485c50d2605fc3c640df85a210fc63a817507161efc3de87c30eaa1df43d7876b163a0fbc07b84b90b9e037c1c3438b8cae138c50d8697090e1d9c1c584b9020a2a7a243c7710f5e20d41b6405380b2014c41382d105e1113e10d864286db07e4352436b8742190216bc44f0b12288a042c657090e122458c86a50dc6021434a41f98b16083c52b415f84c6057c00641ed802a32520afc5d719b104061928bba81d3035c01f40e185fa2c9c0054037805a0c942b7402d98a600fa000c26700fe23dc2a98523084e24540748037122a01fc665802d0bf2182c303857311ee240441987eb0aa60b9c2f785230b2a29a42c980bb000222640af88eb153a038408081ed0dda23020f6c65709c62fdc22585ff02221eb43db86e712ea1dac3a184bb133a0e520afc8990212213c070c22b050d000605d80010dda2a72000c47f110224542718833102a1fac1738523118203844758485090e12242ff8111153e0002070c47f0d1e226201bc91500fe23dc29180e1005a01fc2a985ef0b2a29a42c980370dda213a01bc07f0aa6240447b8ccb122a057c05d86570ae6138c41988150fd60b9c29188c103da23ac5fb844b0bfe04443d987ad0f6e1b9c3be89750ed61d0c34f899d006d07b60568291109e2edc29f415f815a02ec2b984e3106620543f5852308fe12fc460815711d6121c2448bf70bfe04443d986e70efa1a7c490415785223222016c26700fe23dc2a98523084e245401680e982be03a423f82d702ad0386213815f08fe240448485c509c607942ef80e082bf240448485c50cae20cc3f5817f0d2627ac03540e9918201fc47b89151996148c0af8881109e1fac40a883312022424435857d0b8a195c2718427058a1dec3de806b0b8e13ac50c8b55076203a439d864b11a620ac0e9817d0e1a0aa41b38787074d057e44c8901121221ac2e2865709c6079407082c503d903864848901106620543bd87bd00d6171c50c836b16ed00b6016884e806f24841ca80e1097500b648a865700fe332c01788f71202138c41988150fd6154c17385ef0a4607e435f825d11d61aac440802d1132057c46987e906da1efc3de87c30ee61df43d7876b15a21a7c58c86f10c0200dc37387450ddd1bc62e682d50a1d1bbe490839513c10db648a88991916195c34b823f10d62a2c5bd81d9021a03b4682804b1a49057e35f8c8b081e0db458583e118ea01ec0e386f10f3500b612e847f15aa103c1b68b0b07c231d403d802d02be048c565811b0bae192c0a246ab8d7e1b0c39a889883f3245403f8ccb11ee) (ReplayFast.packedGroup 6 0x140a00cc63f0032095612a8836839b187453c81cc876f1e4c2d0878e803318f400c40598a5e14b4455401980b200645b88a9b076e1b5432a841d08fa322c22c84351ad20d34280447d83ae076409480810f050ede2fe87e70c7e02dc1db841f0c6a18e466f83ee816f18fc05b44558c7e306a20fc63f10b510560938b5887df219420088690b820fbc3df87c30ed621843bb848517f10ede00c805916e22a6c31c83b7075616c423e840986aa14021f7c7b110c10f3e2c785010a0635a4094812718c90a966a08b970add01662fe88190c7e016443241f98daa30da02cc63f00b221a40a380b78c7221ba02ccb710c7e21944318019016e1b4432a841d082a18e46638529102620dc1e78058816f18e405b417591da238c47284bd11dd02de57e8a9d0c7a17f405b81f902ea0a92164c2c9117102de5b880b7153a0ede36980190c7a195421b8435083e02040ec8c8b064a0d341cf831d0c2a18740d685ec810301b4064808086eb18bc0f6c93903b102de05b86d316e102de05b8b7082e721bc42c885d102e218a05bca9d003205cc1d5847d06b20d2c1a8843d0c2a18740d685ed009a304c05b80110fb505ce54e801902e618f432a8c1f06ea00741d58a6908fa1c540f6839f05c60c1a1d5c22b18bd0dd631e841e86df119449f87d9032a1a0a1a3cad90f261f6217fcb3f0791006654e871d00321f4c12ac857031b0954364899906b22cb40ca893e81d71b14655893f190900660758019153905fe36a827e810b0d642dc401980321534042871d0ca6172c32040198e3a18e4042871d0032154420d87d302fe16bc01782ab059e0f6c22f8c7505fe322c32781d7031a09fc14380ef02190bfe38d889c85eb27c42de890c82ff00642a8817f005e0ae403585b882ff00640bf871d0aa2106c16783db07c2007422f8c7500f60bd40eb8b2d03120dd41fa856f060a0cac17142f5832a048c1fa8b52859f115c134c41907b502163cb817f0109097e645810b878a0a02049c9710a1d0216049871d010a15242a68019021609a4662410b812628dc38e80850a92006431f886f04be2164085885484d3152432786530b960a4421a821989ae0dbc1a381c8821727c4434826910ba219c35884e713ea1dec3bf87af0f0a1f045308b330ac1024e38e863d010a006438e863f0a9a042c2e583970a0e049c632832b064a086401f804b008e01dc055809300e108662f5872a810b05fc042871d0f2e206400c82cf04321c742a887d30756107436a82ff05ea322c01c880b03ae063413f82870fc6041c0408c1300262772167c2190e3a0edc31c80190e3a15441678890879f0c9422c8434876f1c7431c871d043200642a882cf076d07e60fc8884876f18fc1d5cb9b11390b3e20e86d505fe0bd464581d70246061c0ca818d126a15ac2b7827f050e2d4c0dc832b020e002a10cc71d043217f2152ccc7054a23ea10cc219059e22143228854859f086416788fb0c8a218a167c0190432331c38e8639054b19744898cdf118a2ac44778cdd0b06112c33887b30ee61d2c5cc83cd023a274a10cc01902ea1c720fcc67310fd05d631f8bf280330064075cafd0e39006638e863909b20064042c5fd0e39006638e8b710e3a151440c871d003203ac412871d0a9618f4042863f10b1021638e808501bf18fc42a40858e3a1b4c0ba801901d618e42a28a9d0c7e217420186330a461f1c41087f910c2121406f84370d7e10d452280f5064a24ec14040198e3a151466380190e3a021438e863d0c7e152c42c885d0d1a216a00cc71d003202162a2881880331c742a28175003218fc31c8ced198e021442b40e78eb21c4a042c4e30e3a152c31e836b0a46021443a88731a0621c41fd883900a7322c02940858e3a152c31e836b0ab2148c02c883d10820b44201883f075a26a41d682a709c6148c5c087330e621dc43a4895f0ea21c2441a84ef13ce1fd440e83ab0d3e274422a866f0d22039a02ccc8b0c7e216402c8403081222ca02cc85d079e138c42d8053854e07640eb8073023a256a00cc71d0a8a331c2a5821900321acc45188b70d1a18f446440198e3a152c10c817f00a618e4676863f0031014e43a887310e221e458488168033152c42c854b155a218402980190f661d54167885c8033151466388610a962ab429180590ea61ef41678b0d003101662a28cc709c6218458c81f90a962ab429187710e1220d415240538a8a331c27188610a962ab4291877b0f021dfc3b887af0e6e1dac3e08709106a014c0198777163207e402c802901090b3e24284a880332c640fc84e314461624167801b00321f543ba87d0854b0b3c3df8755054a1224254885c859f1d8c152c4e3004e1a7c15282d1059e209c37b42a5804e143c41085cd0ded016658c81f905e20bbc02c82a70ffe021604288b484331c742a28cc70c7233b42a587dd1012229441688b910f6238c66684050d6605fc66786ef0ea61d543d787690f7e28f445a417f8c7a1c720bac71d15fa1c742fe87970e3a1364291871d0a96151410c88190f5228dc213863d02ea05fc43e88cf11ce12143598a1b0d66233c24283ff05a220c440787e50c6619ec1db82a50ede1eb4568836d1632263437187bf0eaa1df41f7869f0116010a0bfc4270a461c742a58a370432151440c863d103605d6451817f0d6605d240dc5230e3a))) (q (ReplayFast.packedGroup 6 0x214075813d000218fc00783f5090e002c026849b00e610046638bb903ae0c941068bd3087e12f4444400f800220ec04284870c7e03ac09e8cc70f460cb40078aed009a10fc018847f14da2edc1aa87d705961f6c0398889098614361fc888e89870eb44d144bd8cda278c3a587b3113621bc32b8674801702d4137800b0b9608141de826283f7013424d81d517ba29b40fd449b816a01c44ec80e0890f175c0b38cb0801f003c137871500761b0a042c63901090fd61d2812d03262f720d8c2230362153c3818047008a2faa0d8c93f1802167403f4085827a00041fa8169010a046c31f8145036a06dc4a0410b821622ea042c001107604f41fa848702d2048c0d8802d010a0d344a888111911121e0b48223177e0824056859f03ae27bc0d843f5800220ec24384bd03ae2edc10f832507ea2d4c05a849b087a038c50044bd800204b41d28195032627bc101449b8b72021449e41fb816a322417e843d03f60c94074c0e903b10fd619683f50b7202141ab8be515da28ac25843f5865a27f41fa8d410d52307a243c22303ae04b40ca89ef0e050fbe2d18a3e827b18e409e425f84be221a1a3c0390252254a161cbb7007e02b4097413d907604f41a3863f0a8a000420a82c3079f2edc5dc81d902520ede040812e8587168c16143618f7a0d2631a8776858714041a482b506aa2f4c3d0413d800220ec09e863f068e15142a882c70b1e0b0c281812702520d843618bb7007e095c1378a6d008a01dc0704361864a0ad41aa8bd30f450d1e41d8001027a18fc1b08346872316641928d41140227f43548bc3087a02d45fd434790da216c432886110de21a42258657075a0fe42428a1109fa21642a48be6854f1664016413d868e088c15383910c7e0edc33e813d03ad0ede1118c0112fe16ac2d680ad005a260c19f8163129e09ba1c8c597027a0e0e283802f0a050dae1c6816c86c319b41db8c8285930b4c1b042c78a8a2bd2153c6b915b20a163c98c7c84db041425c425f8b7a0e444fa852b13fd06e634082c70d0506be1968030831b10742a4865481ef006424e84990c7e1b5424d8545188619541e784c7098603dc0e282850372186a07bc5ed04e203da029c0190c7e126c0298865031a21bc0b9cbf310d9042e16488c480a718fc432863f083e006424c8c43031a126c36a849d00a6232c64888a10a4e204c0e285d707060a1c645836b14bd014e00c849918860634663849d08fe014c271886280a70eb44368863104621640e285fd054e149c1fd875300a62f543b8803b074216ec60b8a6919c503c632e86631231000607888c111a62404440884f11d6246c1d6817304da245c0008ad50cc60fbc0d7862109c6139c47b890902162454225825f17ce1d4c2868692835f03c4136891711a6240444086631236213c0b983ef15aa00044758487035e24c411684bd121e242452687bd0f0a26d40eb8129127e1a2437285730e8506be33188c1075a240468e8915089621ac20a87770ea61ef456b86930d2e156404385c1047e24240f1890f0b1e06ba243c66311a623041d6891b120223dc3fb8487122a24c411689b5121e24740eb80730b82047434987bf0ee61d2c4ac8b210799121e46983ad0cc61bdc475881510661fac2258147090e030c34987630d2e173c02187410a9a1d4c3b383e91266142c2ff83948a9b1d243d7868d06d90fbe48b88eb1a021ad4498890e84db03c4542425f88961d243d789b3004105ce07888988217165c1e184bd0a9a141a078cb7115fa2a7431f818d10da217431c80f1031a337c42d863507de21ba078c63f10ba0634078886c81ef151436986150b46097c2d840f181e2006431c880d04e212c41c0837306fa107c369847f0216151407b410b883e18e4085854b10c2112c0b9410b883e03c400c8639101a09c4258838106e60df4369847f01ef195453d8615038e0fdc1368bb501ee0d5c106810b007d03c620f86d30c72063400c80fd01e218fc1408285041a08ac64582290f2e21743c5886c8f2f15142d88501057635a41aa8aec8f17006423f878b0a46152c3018cb30f9d1e2e369865507ee09b407bc8610c6a112c51380f68f071efc3aa8ad68eef1d243d7875d140e0dd20a0c11502811dd62fe88ae8e67235c35888d08e63002c007800d0f490ede3628545076d1cae1a981ca8e370e7c4ca40558d6601520f4c6b103d10db6319836c824314a409042ed8aee0bb2061c633018517fe31985fe82231acc08847098c6a1c221c7c6b5071d00861fc802085eb17bc17a422184422f02365c6cb195628e464246678d9e1f144e2874e80ab015445a41e98cae07a21c3c055070d0db6359836c80a718dc02941218f160482176c66705d9030e35980c280ff01fc01f40e1816a03821bac62506e917fe35985fe822318d408841578072055a384c6b314b91bde16a89a88de7003c5be46ef8d6a2ada35fc03d18dd0e3e1fc838e899b18dc6174383899a0e0a34fc2490de51a46294869e8d1b18dc54b467b87b22e42010c635004119ce31a8c548cdf110461446418dae313a2fec3fb14410bd628482f48b5316a44d745cb9aa224ba2d9c35918e512061ff848086cf11841ed4337866e0d9a2c1c04f18b50a3619b828c865f0a4c19743bd832e0ef22acc485071515462c78262897b165c1e1850289530d342d9447d8252) (q (ReplayFast.packedGroup 6 0x36e0e286d114be186c048c21b0b8e132c2698019040500d60e2800b0da2151406d899303662922016c00d00162ebc5b886d1006a04ac016881f07360dec04885f90c0600bc30883d6812300340058baf006a2dc4368812b005a207c1bd804514f209fc1de8434808b071c3b64035801a002c5d78b710da2011431f812b05fa024407f881f0286182c1eb803d08b200d20a1c39b0da234c40178291064e137417081090bbe00fa022c00b01b62ebc368863f02560bf4022809101fe207c1cd861b0c2a071c14885b7006b0c9c18e8034808b04ac022881f073600c430a412b89321e9a06dc00b0da215140a183a10436036c095815681b70e8410d85a50b6218341488109015a1a7406d41578a8a140a0a1c6150b4616c410d8109050104c629788f080b3059c2b58a69015a082a024c4cf0ca9011e10483a503ad00d6170816e8063055c534402d809a01142f64019925e058c0ac8327008d0036005800d16e22a6c31f805300162dc454d86d50032127424c847f1372303c02c885b005a354c10389f1006a21b40188049037a05fc11f869b0f7e1d5410c4049840e012446888cf0e6615dc3a64049840e27c41d683fd168a1ac459b87bf0f821d543ca856704ad00c642d8635040e27c42f38d5300b2050c106822902e200c40de81bb047e1a6c3df87bd0eaa1ebc42e83ad07fa095c5a286b114c500c631a82070062233446888cf0aee2d6a018c635040e27c41d683fd168a1ac459b8a410f7e15dc3aa8256805b00b401880490356346c143810914c90126140827f021206b40d38a650ad500c613885eb0fda09fa016cc8b04520c942cc8c64801b002c0168499093a00c436a863f001a130422c8291104607042e3400d801600c431f86d5182a05dc00580310daa3054016863f08fe003401a869f040e1464436884d0d62178c59b4035893a1264411400d801600c436a8391043600344d2869f02522e4c0ec803f001f033c143400d806200b41c8821b0016127424c800f089e35a42198249041200340b081b88063002c0168499006210bc22d8291006a05dc024838c806b002c018845b052200b422e842d08fe04c40b08a650add00c601a863f02ee00b423f81a30c7e00d4005803102ed068e10389f1006a1ea400586c70d0a1a04113822318fa0d4c0d183f700b2221c445888917aa2122018c6c7006100d6016847f001600d40fd813084af22f447e85fd115107ee31f800b006a00b424e847f0722003c6b4843303f609bc68d80170ae608345db8d65113a2a0c27e87bf0f7a1d543d78a5711aa230c3ba8902843321741fe83ad140904c628c8130840f2ac45f14131950601640988257149900d636382850d0900b60058035040e00b40058b710daa086422c82e31535086621b8435015a35a4172865304310b960d78501069a00fa171cc0f079d0b0659c855e856b195c1e0402d801600d401682078c7e05da016c00b16e21b541c8820717ca0b04016832b0392137426b81090ca606bc01f402d97ca24bc5fd802d0871081e1c8845d052229940b089ef196a10c4103427593e21a5212bc2750f7d0216295808483f7016c361838d041606e62b2894a835f14140ca850082ef21bc0b98864808b05d405982fd00b601120bac04b009a06ba0afc12903b900d6363845b13be06e460a822718fa0d4c0cd84dd189200d200bc0170411052e1a8813d8c3a18540d68176825b1f844e1410b86160c241a781ca801718f4005405980b223fc29b88a6820310f4615843681d715cc33f8c44810b35d44ed404984b2096c37940318cf206e2007c9fd005a10ea005c7e71536002c000821703b22694007802181020e94104400f801600044dc8a9b134a085c09381290062151431f86d30c721a7c007812f058602d42d189c70a02185415a80490bd9003e2a286550252049c2a882c70b1e0a6400782fb0c2a16ec04280eb02021ec43df874b00421e940fd873082031e740fd814a81d71e640fd815e810b1e7c0fd8c1c806318e40058a9b0002085c0ec89a50252049c4dc83b719be01cc10b83910c8600fc2f4823f0496092420080d70062307464d814b0e6218d432b844b090a1a5c4a689e280630cac21d402d815a2992005c00b1115003e15a82570d85002e4448639027a20ec00780eb198e002c449888f0a3219b41d687a907f200b4018889b08960d2433887bd0f661dcc3a589e300e6076c08e84f1010a2272018c66d07f200c2042c7090a161ec2018c02d05ca226a016c519075a1ea447188fb11f21e6c22583610f61003e31c800b027a320c00781750216146444e8d2313e2121434987bd0f5e31b444d400f810a000441d8223005a003c44e402d927e048c0eb400f827a021441d8001044618fc43084851906002c42d83f910c618dc00a87a9180215cc0eb811d0246045c01684a9177e0d5c1a9823f076609bc007804f0f7e0b8c3b98755006213c42918bb506050216641800b027a02146638d2302ea042c28c863f1136112c33887ad12ea227424284fc810b320c005813d000220ec11181d7074a04b45df8195047e300421f88890a1a18fc43188610c6e1f6c03989e30e8e25d4437800f890a003a018c3ad0c6e0fa42788ce50a4a14c4453400f93e21a62005c0011076021400786390015003e0b484871962175400680b3041204045db400b9076) (ReplayFast.packedGroup 6 0x206447b414b8296107c31a84551229052e0fa884f0a8a1b142d086810d06052c204874e8297168436286830d0215141138225029631f2113c5a10d8a151411b878e83eb16840fa8545044e14020fac3c1113107063738ae70dfe1c8c312861f042a07dc04f81c0829f188430f857b029e15820e0c6250c3e1b8c37f8a9f00861c8c0a8821503e900162278597175a25ac00280d9038113e634186850b5a28e203bc077171513d62d6847c8947128c27a441f883e2302222cb8b00ee076202ec281050e06ac02e429398be2b020c9c59712d61a0406c803f03260a4c582419b8b3a1a040cd835508890b962a482e489eb12941fa4319890610a45d9836683ff17542eb83f482ab2d04338410f8836195202bc56b06f615ba013c63d0801006e27182a10552006c3be83af0cc209ac2e087ab0e1a009c349810f0f7a1f043ad87850f2a2d24214805700ce0d9437487170e7a0c642ba874d129227340aa406d975a07fc03640f58412080c07a826e899f17045d044cd8832126c1ef8adb00f22e2a265c21d040513065f2892f171504361e2810c897b05a410444b58dae1bb2258c273192512a646984031159126e6348c8e890f140c2808129057e00fa22dc07d08da0f7a208c24b07e9101e48b88d3085a23721b3ca930d250d162df890e814f029c21d427180fa0f8a126c21b04960a0a11cc5db0bb20fd20fdc4dd09b60e8c21141cb95ce0d1449041b1922a038448b41a5882e2b72085c693034a1a5a074c3af091a093205cc48d047101b634284711581011e31c81d900fa01b4026810d008d01b628481d900fa01b401e81cb03ae065400e86830c9e2f12036ca3b007e1a241ab83da808f008c3f1804f03ae2e4c13e8856804709c40fd850901d2011c009801101721b1435c86c90d8e088c0d8801d0c7a01b400b820506ce2ba42cb863f0c9e19441378501009a042c011406d8446011c03681d886cf088c104812f007200f40c58477180107ee05c86c90c76224a0d8c04704462872074c0470026004405c86b90d92016407f892f17a6158c0d88abe808f02e4023822303b203a460085ad0b2e088c0fd8081181e04ba0fdc0e91802088c13885ab03f509c602380b883db0f6c1ef83570bd103a611180ff171a03a43938a3a81d3317c68940b984461a1407480b901ff118402c40e984461a0c34283590022317c560803f067e01b435f40b984461a0c3428359171a062c07440478d921ae444e86c7111e088c02380ff0446075c0ec87df074a01f405c8bbe81ff088c36486c7111e1ae444e86c5008e118460085730d5e101c0f682710836167c31d80fe83db1184600822303da0d9a203c4611802088c20881ed86ae07ea023c89100b2222444684410c6e101c24183af0cc207b43a3872908560264023444f84461a0c342896b12fe16b4066823b024e04ba0b8c171079111162cb8af28867167c34443f587ea358a216c01f091a2aaa20ec3b50cc2123450843f58c7e208a1f6c41d0a961cba1ebc39d0ff50f3e03a83cc879713fc61243c1845a16843668682876f0dfc1854293877a03642838355052613d401f43b3890a0e4e099886e8723195c2e086b70a560ffc1a984850c5628421b5c131059d0d8601f834b07b50d4e5eb89a6869f106459d4343841a0382177cb0105dd0c5e104820301ea2dca142c317050a22ca19eca8910d90c5e1428a4286130ed442f4303887e104217ec129007d09b6222826c85f71be446042f98fe6237c476844111850b9601f897f147d0b8e09984b085c3243c480893712110b0616c8304850b0ebc1d688c684f314f4280427180fa097e01d87d903b1095e2a4841b18b9089e3628004843308b43648682840f1b1c341868103ff11bc3ec41fb83b22ee403e8195007d070653285070252049c632834b007d06f61c985f08377161418b410181660402014c29907950096014802507da200a0dcc533121d06ce2a0871c835b14f40d741a3824e141a0bfc2f9154105de0818a8c82e30d0c19e84b682df0074183415782522b0a0a1c4e70cb216f42bb82c113e904ce31c8a84824b049428140b181620402098c4f9005d04b648488f70afa2452095c279043e061c104410b896a042a07fc897112a224c447825f111503de02580da81c3195c4fd869281b70dac105409182c216542b540598c7600b2029c15d0411011600b80e0806b1b2460a4031809e01340cc8434805b18e431e800d801600340168b7115361b540c68052805b002c006841d16e22db40058b710daa29fc006863f02ee1b540c6402189ce1582006c00b001a00845b88a9b01ee014a010c00b001a2dc401689a5042e07640108217134a049c0948081052204bc21d8d69058d00b65b8800d00162ebc368802d0496091c124804510da207c095885b00b2175401881430069016606d87cb0121011600586d10a8a207c24c803506f6011453c85a50b620a4408485fa806b0e6c24c861b038e09dc14884dc805b00340058baf16e200b401a88510c7e216c02c85bb0bae024406dc53502622292048c7a9107a211c42488070ede257c4d3885c80b300345b8802d006a002c5d7863f10b621440e286d101b6148c02c809104fe214c2b9821b077a0d3407f81bb02661f2c41e8157108e2124096880682af23f446784cd11e503fe0ff843a8123071467183a10121)))) (q (q (ReplayFast.packedGroup 6 0x3c61fd841c81c71b1c643401b890611041d785250d6a133c3df874b00360f22066c2a50705031e2448be08187299424340558cae015205cc5bf03d102d60a380c2815f139c05c4027877e009a054c1331add027603c80f6801b04cc006407b80f62e2a03fc0a9171501e60578b8a80d3100c20e400b8c7e002a022c6af031a337a005c00b106d0046093811a801718e4532800b077a317a005c00114ca16642cb858f072e2cb427f8271078a18fc31e8b711916002c36a84010d5e21b443782f915220a14470862717ce216a005c28702d60a02000ca6500222a74000804500160aac03e84ff03b5011631d800190d619242cb891500222a74435864b0b1e00dc532813312020004487891711d6234c15582bd072222b2008c011109e01145328599055613fc59640458022163c487800500f2004409980450e3a165c2c78d4f0b360a44259803700fe299405d85990ae6245440a89170fd620cc44088c11202234c2e083ad109e2264645852d018e032c05a86930f7a1f043e187af0f2a2c5c2f885f3029203343bf81bb0ce21bec28a8511078e0b2427586e70dd20b541f3862d1242027403440cd875a1bdc5f384531651032e59781bf0f71031e46983ad0266245c5a68a11016b11fc5f2808280f3166c1488a6502ca125c03c8437065a02ae0558b8a81071054222407f81e220144414079802201142cd8291026629942cc85970b1e059424b85e50aca10dc06580c701e61b6c3258079023605140d4827c80f3049c4274045900200462cd8291008a004403c40458b360a440228079899a0162022c599008a049c59640458c7600b41a78a65019e166c14885e50b32163c0418af70832072461f84e0806f166c53280ad006e01fc02c8c75008a0d3c2668079174e12f203fc037109d01160228a65015a166c63a843b166215941058209197203f44c083f105c5011653280ad008a12f42cd84bf00b21664696404594ca02b44bd859b0b2e130405a8b8b077a035c022403794ca02b42cd80370aca10f42cd8a65015a16645db801714da01fc1fa4037854e00da03fc0e30b3229945db8c5f00fd02d6260832b087a033405a803f17862e2a0afc3d902be31d20c8c22d13321a0c06b836f12fe06542cf8359138216cc23b40d386b20a0413f80d3032200fa0b5c1ab172502c643083b310b9004e009843d05e6328a009c013009a02c207fc28704fe03bc5c7403582d604cc28c8d5301fe00d444a865f113905ae0b5819b004606d4332884a836b05ac0cd80231085066e4e7819b121505160da81448337199446f419386260c42024c2d113422742007c63f106e01245b886c5001d063e237874e82ef0c2442e410f809a012c2f640498092261c362810f0d0a08c45b8407180e22e2a0b5c87710fa19a446d410f8092261c1de8c5f153501263628681009200f41a88a9b043204f2024c6c50d021a0c06c803f031e187402486c5039a05ac087847682d718ec36286010015053e2a383ee804b11ac2fa4005800a3474427802502ee00ae11681d6804b0094322802a829708b444c402b800a21aa012c02b000a1fdc20f884f024e04a401288eb1a3a052c311861f122e1ad40a785bb0b8216fc48089090b2e0f0c152856b11ba0bec187816b090610a4027875b065e1d9c13c89ed1159053e0a58005004a23ac48b86b50056213c68e87f70c46187c0a789090b2e0f0c15288dd05f60c3c18c414f800a245c0a78177800a22620a7c005004a053c3e48cd0829f0014012841f109e1fdc0948d1d045a00ac0c988dd127e1a24685897f017615cc0a588eb0d6a220440a87eb106618d431286210c3e27943df87bd0f821f0c3aa871f0f0a1e543b5814f0abe1584377830f02a222b40bb8449157a1bac390821503362b9c0fb80990875066e1878005004a342c3fb84fb109e04a468e893f029617bc311835d06ca1cac1f483cb00a301444694177897205dc25b41938296001420f802511d61ad444088150fd620cc31a86230c3e109c2208483046e0d9a015c0050fee213c09381291a3a088c01585970b560cfc2f481d88057001444c80050fee3474427844f02521af448b8193005621aa0c9c005004a23ac68e884f180224fc46e8483087e1fdc22786af0296188c30f8099019a10ac01f875b06961ef434989e5016f16ec2b48908812b08b4014c6cf0d0d00960028d1d0fee199c44c4005800a107c31b8891000a0a2c66380250d9208b41498a98804b00141458cc70d92052c2f78c86800b18f40028d6500522c5401240298c72107c002819b108a07040c9884b003a21041fe8d650296188c42986b5181602dc3df87c30e961d543b583e905960e2442184410cde2ae425c8385107a02540148306871326e441d41c1908212140998852833700146b286671075064e20f800510820ff40a585ef0c46188429d8549095d02de3c18c0a804b066c0c9400588aa18f431f885710ba081c05b80230d9226e400288610d162a44200814b0bde107c31a86230d6a263c3df87bd0f861d5438f875b0f0a1dac0128855071e20a4392885f15de19bc1c4863b13e2219c0a781c0846f1ef438f875b0f0a2bbc214814f0af20c4c0e042078d8e081c27c823512fd089e31c89128297052c112c90f0c7e21a20a5c14b0449003e1168683045a261c305800f03b1089620f863703eb) (q (ReplayFast.packedGroup 6 0x217c31e885d001621b4007863909b2123431d800d01be0be43df875515fe12041668858801b18fc005886d004620da005c63f0c7a217457f863909b2195c013800d10d200d443080b10d66002c43181210c66138c01680cf10be05dc22180e5061e0cbc214875f0eb61d843aa870d0f7a1edc240898d0f6219d442c81e70b76106c06f80910fe20d82072c63f006a2184067885f0886002c4318633004e003443481210c721364359863d0162215c54e80e5151629a42b740e58c72136454e83a5151629440eb85bb0685033e31f8027001a21a400580cf0c7a217443185bb15fe00d4430863909b21ec43df877d09ee216420d8b6d10ad033e072863f0016009c0068869024215ac2b48325065a033c01f8acb030e06240fe807b106d039631f800b004e0034434812114d2033e31f802710ae019e5458a9c805b18fc013800d10d2002c09085d5005a098c38a872d0656164c231843b086a17a405681ed07c615c420d8015174500b617481690c7e009c0068869001604842ea835d15fe218c27186330c72136401a88610d6618f4058865710ba217c0bb8443005a29442b480bb0ae6301c5ab87ad12ea1ca44c6810b085607cc03380e50e2100b60b482e90c7e00d4430885f088618f40bb8027001a21a400581210baa0d7443186330c72136435980b10cae21743e3830f06520c7c21481550eb61d842c487bd0f6e263433a823f06da083406f809105e60b6a005c63f0c7a00d40588861001a21a4013863909b2195c42e8aff0c76095c42c83ff019e219c005802d04c6175442f81770ad22fbc221830f17fa1d4a016c63b0c7e033c433800b001a21a4163802704ae21642a2803510c218f442e8aff0c7213645598165153600b423e807d08c62a2c09e865107bd05961ff885f0f9a2fbc2dd818c819f18fc01a88610c7a2174013825710b22bfc31c84d909ce171405ec52f06a500d631f88370c7e00344348027083218e426c86570c7a217457f845b005a218c09084e314d200d4291854b036a216442f8177080612345f78bb10ea616ec3ad8a51194a0c3c4b28268806b18fc0068869039a009a016c5450b62121a006c0270cd618fc31e885d15fe18e426c863b0bde1ac40b9825710b20e444308419106e116c24d812900d2217c006834f059e0dac1c18adb018631340cb818b00f619ec31c863f01ea34ac10140278c721364335863f15fe02f442c8027006a05ca013c63f106e18fc42b82e902d218fc05e88590a9618f431c84d90c7600b40c1885d10be123442d8447050a001432b87c715fe07e443080270dee033c43184e3016a0d240b2869702161d9c045826d0972091456487b300a9033e369854b03f2009c31c84d90cae053c1a38be7191600fc34b81d9019e2b920c1c6b110ae1acc4348b8710c102f631f863d10ba18e426c863b005a217c246885b088e0a1400286570f8e2bfc16883fb0f7617f417d823710c61d4c3aa807305320a8c3d7875b0f7e10ac05e81830d62215c43488370a8a076428085a31915060e174848d0cae107433a86710716060a17dc2d107f6130a006c45700190be6331862685eb127c25083f485e717545474183830616320b4c8150c7e1fe203cc16902c201e40528323007d0b96025804d04a203d2171c1ab07c60afc3ec81dc85b7081403fc07f007d0b3612b8034855f0abc1ed42ab820e134c0ff8ce2854f00fc634870e812714bc2738092853b20543f5892281270b442e28092852704cc148c4d9122d08561ec83d3042909662078b0b07c21fc400e807b007e0b6c12c42358a0206bc2da40d58a7a1c72053c07d12fd016606c80d5014e0cb4038404588ae02cc166403589b2152411a8b71052200d431e80590c7601140fc863f15220be44368005149a1ef43d788691416219a148cb71153a152420a863b0016140c280812905760a2e1588c8b088a00fa138c9ab0ce509ae15d830c846b2a742a484f505ca08d40eb854909ea0b9411a8b710d9206440ec425986a20c12126c10704990946101825b04b20fd211cc08b0112248a11bcafb0ea61d244f3423186fa1482113c087013201c20b2c44702ca007a111c63b044e27c4111863905e9089e4f88226844718e448242198cbe16fc5de421583b604a44c081d883ef133c4f5826a835728ec11981aa83d301f411a83e309fe07720d5ca3b0252077451d812908ea25fc1ec8506824300d40cd886310ce18cc42b81210c761064432801d0a5218e443785c5035621641d183ed12ba0b2c14c89bc8357048431d88650a52007431981ab0c7a21720d5c63b10ca171420181e9185a1e0414c8759059e2fbc42f41218c762194294886510c2048431c886f0d6607da090c86110ca06ac42c81210d660e4a0fbc7bd0c7a156442e412190c2139431987f910421dc43d781f709de20d4338885d01620a74228812102660ee443785c5176107de31987710f5e13bc3388299060507a62e289db13e60b2c1f68858839b1b4420c865483931ef42ac41c1876e17b20dfc3b5091e022c1f541bb86fe17b20dac02f059d06ae20d8b6c8353041c36b8605074209320cdc66b028d065625584a707e906364b387b080131b5c11c800904720fd40e2861682d7093c12883f482cb0d243a94147867a18fc09641458dae322c140827f0212071c01f40f381be2202036c6c700d9) (ReplayFast.packedGroup 6 0x52c34440f5800a118418786e5109e1aac21a80f5098a04cc07c8591136a1b7a07cc00501f2213c355867f0ae6118418786e507c60a6421a86af11ee11fc099891701b62404022890907161efc3b9868f09e503e61878031109d03de03d83de81eb00142308b2a81b7002c40040c5845a2d82022c00b109e036c062830f006300140d580450061036e0058899018a0014005853312fa243a06ac9870d0e28ec0e380fe818b027431980c510c618fc66540c5801602a406288ad0a5e0352062c00b0152213c2918005018a01f44cb85b1121e14b406ac6491201031600580050a460af41f180b10a0102ce311861f0ed21d9c3aa875b07d6089c21540b1909e0ef40ec40a9801621aa04ec00b122901c61b2835f05e101be17e8d0680d700141f1805f800a01f42d88507025231a401f83a106b5016e00282bd07c2105c6578c6a80b32a840384045800a06ac02240538c4618841b48365142d01164bf81e9000900de15f835a8063001435382bf000a06ac1ed83e300fa121c2838129024e075401f807b0d0e0d6c550860f05ee13541b8805e805f0d5c27f8d068033139c32f85c106761a4c3df87bd0efa1e1428783650e71005e273865f0b82005c3e08b6f033e06840e68566802f17043ca877f0be606744e140138446016a008ccc90032004400b8ca90a3e00c45c280131132091c52981e28027006400880171952147c0568013006e01140eb81150246045c01f820306ae3264124802f04620fd2022c0310266193201bc0190022005c654851f006204cc056804502c6080c18b804f0026262c099864d1a56048c01f82b906ae0b7401b4045802604cc1fa826f01ea0e041be8a5302ba00fc1ab864d006f00bc2904031832a006400880171952147c0b182030492129c1288856802f31d422f842f043e0112008c019002600c40088499094e0dcc1bc8017006e31d422f842f008b04ac029807a806f013c00c8b3107c608f40fc803702de1c742a0851d0b5e07f40da85e8806f049c01b40178266004424c837906e6129c10f8bb7042e31d41ad86dd07c608f40ea80170b5e00de06a8504802f0dcc1c0804f0366325a008c01307ea004426f83f1002e0f6c10f8c748023004c1fa8019006204cc406845704ba32841f1807b02c600dc008811b03aa094432680450d3e0c5c2ab8520808b04cc406845707b6131c650826110ad00de09c813b0c9900c6099837d07e60fd416e825d10190066009801900620adc51583f5006e2262018c0450062215a022c031003200540998013006e0fd40ca8a2b07020df432682b3058604fc290806b038500de10b81330492005c2e88203015a05640d3803f0566137c1ed880d098a131c14140318512006423f8013002a00dc32487a902661464484812d0062240201bc6af01521a7c44c40318266245c2e2891511ee1fac213838b13f21ef43d78785006e15841d3820d018a05340bc833904a2003c1ae8a728033004c02c886b0032115c63a843100de011200cc3270062087c1fa801904a10116324864b026610fc48a8ccb1a02146402287ad12ea245c475890911a61564480406f856e06bc550851b0e39016600984bf087a087c00b81988027012c0598013002a016454e80db01fa12fc10f8727041101660098175065a2bb463a8161196a065c5ae4045833619c2009c0b300b212fc1c6825b10d602cc02c843708c2004c25f8133071a092c037816105ca087c63c820d008a19b412d823f087e136431e889b0cae19d43d6897501621a5a02cc06f01fa03ec2e8805915d901be005804d020203f4059820b013a046407d81e310d5016e1a28908806f24541d488f6802702cc026800b002600dc1c6820b18ea12fc57680fb00b20cc404e834d022e0e0a02cc0b3040a0e34192805b00b200fa01bc06f006e24d40e7816118e901be00a800b002602cc07b4013816603f425f801301f206bc38e80fd016612fc00980f907c210dc022864700dd03e605980fd097e03e4098873f056e00dc092807080df0f4c0d68424802702cc07e8437097e01bc1ec81af0e3a02cc25f843707b206bc1ea84631812004c28b873480df117c03741fd886a2bb41ad83f50732275a0fcc51f087507b636082530d59079e2c0857f001d07860998ad4831b2bbc0c641cd83c21e420e5c02d001d06d6091870483270ba414e416982d20ba411c418d85d205a40c9418b85d205a40e5418982d2099a0c3c2e902d20db20c1c2e9042502e61748169017105de0b482e904c905ce0b482e90b9102d617480b482cb0ba463b415582d20eea09ec169070d0486174882a81cb05a41d840e382d20ba457340df85d205a454f40cf82d20ba414f405582d20152036c1690dd1011e0b486e0808705a41748920806b05a41748706805b0ba40b48042804f05a4174870a80470ba437d401b85d21b9a007c2e90dc500361748ab4801718fc005886d04aa18e426c863f001621b40078869001a215c35a8861045e199c0718836801b18fc0068861001621b400d8207106d006e31f88370c7e002c436800f001a218403680e310ad003631f800b10da003c31e885d0c72136442f848d0c76003406f82f90f7e1d544348aff0966120442c802310c620dc013800510b60fe400d40278c7e002c436800f15fe18f4013841b04661f6451d870e804f106c02340238c7e))) (q (q (ReplayFast.packedGroup 6 0x33cc059409b8136072a10ac2d3054208da109c119044a15d40fa420f8a72051a105c1190aee0892104c5dd03d9035e35980d680f32ffc03c4207884e11e2102c42708f5080e2138476816710ec05941fd886a02ca0fdc437016507e628f80b2815702ac05941f788be02ca0f4c467016502b605680b283c3118405941dd864202ca0e7c4650165073624e80b28387126405941b9892e02ca0dac45d016506ce22c80b28363115c05941af865602ca0d6c31d0165069e19680b2830f0c940594045808a061a06bc65b01ad01661078058801f0ed4007418b8cc6062a0d0c417054d034632d80d0818b06ac06241698e4a05a20cfc41707ad033630f80cc833b166c23e40ef81de12c20ccc4390165065e33186968017002c56f4195801606e20c9c00b03c100a6005802882ff002c0c9417980162bc20bac00b03f5058e00581b082bf002c254415d8016342a0adc00b0f19056600586ba8297002c665413f8016353a09ec00b160d04ee0058d008273002c62b41378016174a098c00b19d104b60058d0c8257002c3fe412580161fa2090c00b11d5046e00584208233002c484411780161b6208ac00b1159043600584248203002c46940ff8016193207ec00b0aa903ee005855280cb2a541da806500c61c4c3b0842a81f3002c48040f78016226207ac00b084503b61ce830680f315ac03c856881d704cc04e86570521039e5348614818f031c09e40d78906034455140d3876a039c1f540d18f5e1d6c2218a4f019b188c00084288197299c01f40c587c60b8c15f84ff0d4d02de00d8bd88167002c46e40b1855e03da008c6d714d60042057c3a30a8e185203fc6d700fe1d3c23783a10b4e137413d861880ff1b5c03f80af130e183452c40af87421b5c32080110c260ab203fc6d700d61a1c25a898680f3059c0b0807907ea0c7c2c1807e8133092420840978b12006a025c16b04fa0434076804b03c619240a0408f84f6077a02ac6570ed21ecc3df8a3d096e19c433a805506820592044c547057a105c1d18c2480db0e841cd816b028901ae2d48a3880d301b439e405f81ae138202dc9750e522da202cc21101bd00b61b1802d0d45014e2d1840880a3170c065404799c60e6c1d0824d07e90116359863305ad00c602381e680531af434286830e321af4069401781ae097a008c74f0051003e16880ae800f023c03d40018016213c43586450c96003c44c864b000a001c665846b08e61fa4322891700022374469848d01b62404022830f0c4618844be89b51a0a243c1ec807b0b82312c14b400f922e000446e88d3091a001c47b8ccb01b624043f58045000a188c310861f113225f40628999121e1fa435785c100a6101c50b81f701160224147800c800f21ac06d8001061e00c40038051001e0164002891511ba24043f580450c46187c1f183db00fa0fdc32585070c8a234c0f085730b62299448b8d01121e24244f8842d015e005c670808b011204d4090400f8002237406d8901008a001400782bd0021003e02d8005024e04a40288007061e0f8c1ed800f00f605fc280405b800a049c028800701b62404022830f0c46188427d84ff07c60f6c325864500fa01ec1fb88d303c2245c06185b1154227c46254051800e000446e80db120201141878005034a00441ed805b081a01444694011915a00cc14c801080b700140d2806b0aaa1402028c007000a01440d288ad061e00c400088dd01b6240427f806b0c8a243c48b8d4f00d101460038005034a22b400380db12020114187800500b2014428385051212155402f85b10c12181c1ee81dd14ee034426e864507ee234c23f89170b8a03d202cc15b0009004645686450c96245c46984a917de0b441774007861e00c400080050022001c11d805908d201bc44c4059847611e41ac8506800f21ac00880050252049c6348007001e0f843258424801f001400088dd01b62404022830f0c4601f403d87fd007e1914550864b122e0b2c16f88d3015e2f0c4844007800a049c0948c6910d6004406d8901008a0c3c311862104b2234c0f0800700fa01ec3f4803f0c8a053c5508917121e0b2c2e08a16800f00140948c69024e004412c81e111a60b9c475843f061e00c448a800111ba036c48087eb008a187c1f083f700a60074058805b00b204d409b8097000e1d4c3aa87af0ed209b425b84b9066a040c01681d90e82003c10683950b0e19da04bc0db12020114029800111ba1fac18786230c42022c044816902420c5405b8a1680b300141f083f70002237406d8901061e0334043805917060b2c55080b3012e12e202cc005008a0c3c31186210c3e1d4c3ab875b0efe10ac289809905960162066c00111ba036c4808045061e188c310800713621d5c3aa82cb0efe1da428884b70b760e1418385470ad20b82028c507158a1412008c2150009000606d80050e3a03ac4278ccb0022118c63a845f0252000402885b1077a057c11a4051890e0012000c001070500460758ccb109e04cc48b80db0e3a00144808045061e10d423f801116561b941fb83e3057a22b406689090b8a014407ac6230c422a9a066c0010199004621a877901860042075c133122e001406d830f0c42187c230843508fe213c35586af01ea30043bc859f130e24244f8886b149a1ef43c280eb048e1bd424c86de81eb0014427846101ea) (ReplayFast.packedGroup 6 0x2eac08a80a904f6006c26b861d19c60fdc2068523020201d4104837b0522003c0fe401b802602a41cd864b00e90046004841f010e004c36b80a90ae6137426d8011073610340a380750dae13741cd816b07420a0c0e281808013021c00986d70152002400d81cf09b9006e026857300261b5c0048687028e021c0548109077e2a74036806f0c96053c0ac40098026024c02680130dae02a42b98147003601ac29c800902d605ea00dc147009a021c00980a90ae6006c08a864b023203e408083fb00fe019429180bb0c0606141298291001e06cc0da818881771b5c0f68b470522003c051c1b3036a00fa03fc6d707420e6c269816b0506071c302852f007e07b40da800f0521019607c810107f6046427386d70c3a18540e285bb0a5e01941048291031a003c0da40658c8a17b200dc0f9028e01341df808700261b5c05481190ae60e8c2a380af003a01fc080813701b2134400d816b0501006e2dd85730746139c04e857f0b0203ac21f83bf000a1c941ae820906fe0a440b7818d053202ec0da89e703ce006c246874707a225d43a887290d3606fc0328b4901c6028a06cc30b06fe2f1203fc5470dae0e8c30e81c5003a02bc322841303810136054864b077e021c00986d70ae601d41cd804d025e056426e814701de09ec3a7871b00fe32dc1bd835a809b15cc009808700ea013408780a904120a4408080d900d603e4005818d01d2063c0a3418d87361b5c53c8615038e0dfc01f81b306aa12340b781150a5e2f2a074c5230a8e045407481b30227322c54e406b80260e6c36b85730bb201ac1078614821f04640bc84e7023603e203ac101021e0eb403a410f8202021c00986d70152046420f86450522043c54e822d00da322c0a3808902be11a45a582bf022a137407c81070a5e0f8c0078c1303f5043e009821b08d2044a03ac0a90c8a0efc08080870152004c2b98291153a08b40368c8b028e027403a812f026e043a097c6d709ba056413d8a0e821f0a4436b811903660d542468a0d031a264c30a81c50bd9021e0098087028e024e3658a9c810f004c33380a90c8a02a404e810f0a46151c29c80f90336192c1488075022a004c054824f0066046423f86d70ae604040af8093095a0e14043812f03c5066e08c81150026128c17a8291020206dc1fa819b038506de0cd81cc821f02a42b980130dae06dc324810f07ea071430e81cf80da2a720dbc39b07021852087c11901f21b5c25281cd0942043c1488101015e05ca0cdc15f001d063629185390a8e03e45548114830306040c6816a830306041fa818d873612d40c4c06f1539060636b817b820e0a020b9c11502be05b6297800e825f07140db8618823714e40044113802602a42b98231028e2a7412386d7042e269413f8129024e07140b68b6281bb020429f812e817b0e6c0e184dc81430e8c50740758416004c36b819b02321c942b985bb001614e400486170c2a03740e383a102e600fc05d81e680270a4c10f80130232046c20f80a1153a05ec0fa815d000a1a2c0c08225027201d432381210ae6040405e83ad02260a643b2827913da04520c0c21f0026046408d841f01422a740bd857303ea057400285390a020a643238193017b197c345857302020eb44f382ff0e8e15743948113085202f407b417b824215cc21f844b013a1a2411680f68227197c4ba87010ab61a4a05ec6af045e04ea050c0f7014203cc08c80f909ce002c345811b083e00140098573017a1abc09d821d045d02f608c80f90236107c0028013031202a2050c0a902320484009811b000a107c07c800b014215cc05e80f7045e1abc0e740a189ce197c39283af090611043868631188206343af8243048206040bd8b490852028418a8313001a044c0bf41cf81f20626273865f03121efc1c5864b03250626325815a817b002c10f81f5024204642b9809d153a082c07b81890a0202f408a82bb0562322c041806e8313151c08a80bd817a04ae32581008237087c0fa8121023215cc07b811b013a082c095800b195e045405e8101026b192c05440bd81f2139c05e412b8a722a7454584868237046c07b85731a961a2208dc21f03ea06ac54e40758c8e064a030c1e90465012620782bd1616068c3f881ab04b200f4103401381ee004c054403189060152009c62f0c5a18a410f81f5023215cc009809d04162a74018843f0092107c0ae81330c920a4409d80f90692192c3de819307150126545806f0c9604040928b4b01f207dc0298645195e148c148800f022900c604e8573039e04ac31686250c521c9432480f9003a043420f8c0f0c9600c40378c8b017608840ec837503ce03cc03b874703a20a240c44031883e1c940808193023600c408a8547073e09aa018c62f0c5a1894297804905f60b4409a807500c200c411b41cf8242112c20f810d951601bc15f83db195e192c086412b87ee057456e812a80630a6c0184013843e07d42b98a9d12c60a4411686290242089c0e58689002610fc0d58017083e05740378375039e1d1c2418a748467073c01f421d8cbe048424183af08823104386823f01ee1d7c10e8b67169108c636685f6845f1a0c34081cf0e9d087e27681470ae6087c10942278d5e258407b418d8cbe0ebc220870d18821d7c1208243031a10a2111c44d079d087e07b8a9d03971b344b040b383fa)) (q (ReplayFast.packedGroup 6 0x544038828d0e761f040c54037817a06c401b816b01660512025c14d004100f601e803f830a02a201ec0a9012e1c94079813b024203e40fa84e3028e0a4401e841f0896044432581010802064c1d680b500aa045c093876302161d2c0e981d10446033a01ec13b052203e40fa852900ce04843258101007a046453480b30226342401f83a5038e015c02540b383ee02ca01ec097018a072200dc03d0036048a07fc07f01fd021e08f8155021d010e0438042830b01bc2f083a519b5059e12481670309017e02f8a9c830f068c54e404980922a72035c06b153901960328a9c811f023c54e404b80962a720abc157153900be0178a9c830b2d8c54e4175924a2a720a7c19d153905160a28a9c8187030c54e407780ee2a72091cbb9153903d61d58a9c818b0b1454e40b184422a72046c415153901be10b8a9c80732a740378c8b007206d40ec85e9018a01da03dc1ff14d21862027c771125a013a036c4e3142e0b54169804f0ea61dec3de83eb17ea15b406c404f8ee21e1407a84ef011a074c0e8804e802b2a740368417002a31a42348229028a341c0ec816b02460f64160807a802b2a7436b8bab016200544ea819f191634140ec4095953a02f436b81c5038e0254051803f02ea043413d83f5035a066404081d882972a740d8841701620f6c1ef82b91a0902560e1809480fb1b5c03e4069953a163c0b0822b07560764034807681672a745348187054a02cc0ed410d8dae041c0e68174821300f40d040c9953a02b4645806f03b206d406481fa81432a7454580a100dd01fe03f810c814300f42cc81a10141031606281a7016503160a5847f03f501a654e81a700d1028654e80fd090d020e54e82bf03ee0f8c1ed899703460c04062807a80772a740368547003a028401d822b01060514158816b05b20c1a050ca9d003a151c03686d70b6201bc05780a1057607141838af50375018654e86d700da2a2c2d8806f057e11a40d183e306b601ec18d850702d60754140827f020e0182076c0ed017b2a7436b803b021206d40a280bd02d503b654e801d029e151c03686d70b6201bc05080af03660aec0e280ed06b60ddc2f6407f953a01b454581b10b6201bc15f81a306b601fc1f14161953a0584037414f953a151c20a819d15ea053c14540ab834e02aa02eca9d007208ac1e2805c82c300f4532818718c9043654e8a8b0b6201bc0fb810c82b311fc0ac40b1953a105c058410383ee2d42018c4430061029e10d80a702c21782056c1b30b3202b2065c4950486065a053c0a70a8502de13880ee80eb024406540418082040c05b84ba805700ac03a41818056267a00bc017040900b6015802c82fb00ac4fb417b805630120bcc02b1881058e00b8162821700ac0854021805600820b8c02b04e905be01582fe82b700ac0ad414b805629320a3c017029504fe00b813e827b005c09e413b802e04ea098c017026105060158b56827300ac508412f80562d22094c02b02f9049e01586f6823700ac37e411780561c32087c02b0e0103d6015875c81df00ac34940eb805610a206cc02b0d3503560158696813b005c08b4097802e0272049c02b0ac10236015855e810f162c04b407d881a06c40dc8bab0c960232039c6d70d420bd2030c1c507e9003e0fe81a7001d00ae0758017802e2a7403080f70d9e26d40c8802a80c3024c00b4029813205ec1fa4017815200a454e806101ee1b3406c8bdf0396005c1ac820280c303dc11686cd15160352014c0610232001c54e8029052204e411286490c9603e40c9852d19c205243a64061953a00a4148813900fa03dc0158129024e26d4039822d02422ba4043843f00c2001420f80f5075e016c325874708020f3203ec07d00522a7203ec1f5032a048411280f705222a74015811d00fa001c08c817901de302c09540ef8f7e1ef43b9878509e2000410c407d85222a7407b802b074a03bc0798663023a26d409c81f5032a089432480f90b8204ac271807301ee08b409083e5090a1a4c3df87730e961d543be869109d60b24378810f00fa04940b4801e821f0f940028401083e256459089e2805303dc116802881a7198424680d281eb03dc116859715d2319400b834b0405021e0d580f7045a021c344407d81ee08b403e81e1086503be07b82470995016e1d7844100b502360fe81fb052a0232074c44902e103666428cab00c103160ee835a815b0e7415d80ac817719842488365085102b60c3835a814f02b401f4095839a0fd2043c0a7018901fe0ee807a80f3002c27b80f880eb18bc0f9842a80bf00fc0ec80f500bd01ae0d980a31916071c2ca82ab050d01a615280b303bd019603c8924809f01a4146404d891a111c52d4037835e070c0fe402583620692009cba10a560802003c0070026082c04e8025000e082c04e8213002611bc238818901ed00962b98a9d012a03da00dc129153900466078a9c801f07e40fd4009891a17f2003c0f70012107c009800708d6051c23684690311001e004841f010e004c05485730022001c127816b04e609dc1cd802519c6051c1bd80370301001e0098009083e15cc5ce80a90c96003c0098011020e1b5c0038c3907e9001e00785730026051c00881070236002420f80a9009e2a740eb81d90282049c00381e2801f04642b98013028e0044083811b01f2002420f80870dae) (ReplayFast.packedGroup 6 0xdb01ee04cc054800700120004001811501f20a442e0813f000a046432580130201001600380090002000c08a813d027e0a4407c80fd000a107c32580f10201001603380c2800302a404b80070012001408c820b0006045407c82910b8204fc325810113ea00043bd80f30f0a01bc02585e08003001c04b80090e4a082c29581190032139c16889f5028602143bd8001017100160548097000e002409e800301fa053c08a813f052203e4325808d02020e4409080a30142107c1d683fb027211fc00781fb03fa02ac0b040038152002404b80070016000c148813d027e003408c8011000a107c026812a8023019c0848188801b001c04b80090016000c07c82910b8204f409f80a1000a107c29684470c9604042468ba1016e03843df87bd0b0e16143be875b09d60032005c0a9000e002c09e8003004a004403780b1003603746bd4011800e025c3928009027a000c0128011052200540058119027e03e4296801909ce107c09a8101075a001425982e70b8203cc176805102e200e4065802701720ccc3a287910379002e003813d000602a400380ad004a03240c48d090016017400e84fb005e1314264830c802b001c04b813d000600942b9820b015a02a4005c1131af6062468480a700220a940d380768007001c00480970e4a03e414885c1027a04fc090800b0906110c06b80ef0ae615dc2c385850f7e1ef43e187550efa1d6c3b580cd0a5a0384275800d083e01240808125076a122c164818104da03ac0318002801b002439280cd0b820ebc09780bf030607ac0bb81ef09d205e2005c0a90012001c04b8725013a048409e80f90522170409f805d0312002c002841f0896192c08081930802058c02a820d0e961a946bd400b812e001c004813d024203e414885c1027e020c081852d0ae616640808193137e04640a48ce080130894003c0a90c9204cc07b8021083e005414880f90012046409a8101003e025c00a82910012001c00580d7024200ac0064009801201bc0108015001a059c01186d7002e00b42ea8028805b1b5c0b3858f00de15a40488065008e02bc04c827707360c7c02f4017801a0054004802100461b5c2c7806f00e600b40ff824b020e06a40ba828309ba02943018053002d00b636b816700ca011c04c8277073601d407a84dc8047025c392806f083e111c1d7800503ca0a44090813b0046120c02d81150e8e1eb43b2840501d231b45ba84b901820592004c0f7012e008420f8015001a0a4407c81350202002408c80070016035c05481210076007e08a83fb02d9002604b8015052204d4080848d001a008420f8447075e001407c858f003e04541fd800905a21d4c11b875b053203ac0ab8187061e319200fc0f9001a00540108135003e00ae01d80a8803f0a4409d801f0047025c3928121083e111c002854715ea0a640ae80231605008607b809700560054006829101f204d401081010232001c06b8121011205ca015c291001603dc010c00d0b1e32bc00a829101f204d4010813b003d008603080a8803f025c3928101091a0ed408a8121025a110c63387530eaa1d6c0668030802b03dc00f80330029007e09a800d01fe03da00ac0f7052203e401081190016139c00a801f005604c200fc01501f2008408c84e70522002c00380f3003e0484015c0a9026a040420f83ad001a03e405e80ed039e062408a81b30a5e05645d84021802a00340088068803f1c9404b84e7083e00142258c6d056a1ed43d6878912ea024c0bd815303e2038c0728140802b003403f80a8801b03dc01086d7001a0054054806f048e178464f827f05020e94040808e801b00340798015026a025c1488101091a03e40fa8529083e0ebc22384e3028e04dc10a802b142e0b54016801f0236034c3bf84eb02d100b6120869113d60362015c0970e4a03e40808291091a07d40a38447042a0ebc27185cd0b9e007c0ad810f01a605bc3af876f01160aa40978ad10135007e04b848d088e074c0e8816902fe007c04f87530eb604ba00ac021001a0a4409a8101076a123405480f903ea14a400e81010dae138c0e78067002a045407d8bb10b76039c0054021807e0082011c74b0061008600685ef0522048409d80f9012e1c940fa852901e6120c22184e3028e00ac06b80ef01c2162c2c487bf0f7a1f0c10682110ee61df43ad876b19b6008c34884eb0a1e04740aa80bb15c60bac010402b8e4a025c0798483088607d40a385cd0b9e00ac2c585890042102c01681970f7a1f0c3d7876b018e1fba016c725012e037c02c810502f900ae04b87250b9e17340fa85290906110c2718147149e03443d987ad0f7a1dcc394876301aa256401580870069008604b872503ea051c2c5858900421ef43e187af0ed62c6402080428043025c39285890b161d8c06a802d008a037c3db8105161d0036010800d006702a40378c9f010235ea006c0a90e4a025c0798021083e00f407c81f509c6051c14880330232001c00585290c96040409b83ad00da1254249804f0ef61ef434889c30592062c006873b03a6056c0948787066e0e9a019c1cf017a1b5c035864b021a025403d4021807e00f414880a9012e03cc03e810103ea051c07c814b02be045429a8033006e0464003800b00f230b43bd87810efe1e1439b8021074e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467601 : (runProg 6 (evenMask 217) (s2467601,get4 s2467601 0) p2467601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h12 h20 h28 h123 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u76 := (R u12 Z527 12)
  have u84 := (R u20 Z951 20)
  have u92 := (R u28 Z1375 28)
  have u27 := (R u28 (R u20 (R u12 Z1383 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1389 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1392 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1395 12) 20) 28)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467601 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3958,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1468,(R u12 Z2230 12),Z2891⟩,⟨⟨(R Z469 u76 76),(R Z4087 u60 60),(R Z469 u76 76),(R Z469 u76 76)⟩,(R Z1636 u92 92),Z2383,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z739,(R Z4155 u60 60),Z739,Z739⟩,Z1842,(R (R Z2588 u113 113) u122 122),Z3380⟩,⟨(R u6 Z1076 6),(R u71 Z2004 71),Z2762,Z3791⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3985 u27 27),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1513,(R Z2272 u76 76),(R u57 Z2916 57)⟩,⟨⟨Z599,Z4103,Z599,Z599⟩,Z1701,Z2415,(R u123 Z3244 123)⟩,⟨(R u20 Z858 20),Z1883,(R Z2643 u113 113),Z3602⟩,⟨(R u7 Z1124 7),Z2051,Z2790,Z3840⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4053 u26 26),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1549,Z2330,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u6 Z647 6),(R Z4120 u60 60),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1741,Z2465,Z3299⟩,⟨(R Z947 u84 84),(R u6 Z1921 6),Z2679,Z3689⟩,⟨Z1191,Z2118,Z2811,Z3884⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z4069 u27 27),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1576,Z2361,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z694 7),Z4139,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1796,Z2487,Z3317⟩,⟨Z1039,(R u7 Z1967 7),Z2722,Z3739⟩,⟨(R u123 Z1366 123),(R (R Z2167 u105 105) u122 122),Z2844,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1479 u89 89) u125 125),(R u12 Z2238 12),Z2897⟩,⟨⟨(R u12 Z478 12),(R Z4091 u32 32),(R u12 Z478 12),(R u12 Z478 12)⟩,Z1640,Z2392,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z781,(R Z4159 u60 60),Z781,Z781⟩,Z1849,Z2594,Z3386⟩,⟨(R u70 Z1091 70),Z2019,Z2770,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3999,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1518,Z2297,(R u57 Z2925 57)⟩,⟨⟨Z612,Z4108,Z612,Z612⟩,Z1710,Z2420,(R u123 Z3256 123)⟩,⟨Z889,Z1890,(R u20 Z2651 20),Z3620⟩,⟨(R u71 Z1142 71),Z2061,Z2794,Z3866⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4057 u26 26),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1562,Z2340,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u70 Z664 70),Z4124,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1745,Z2469,Z3303⟩,⟨(R u28 (R u20 Z956 20) 28),(R u70 Z1938 70),Z2687,Z3708⟩,⟨(R Z1210 u84 84),Z2138,Z2820,(R Z3910 u27 27)⟩⟩,⟨⟨⟨Z391,(R Z4073 u27 27),Z391,Z391⟩,Z1582,Z2366,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z706 7),Z4143,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1800,(R u57 Z2502 57),Z3321⟩,⟨Z1048,(R u7 Z1974 7),(R (R Z2747 u113 113) u125 125),Z3760⟩,⟨Z1430,(R Z2191 u59 59),Z2854,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1491,Z2252,Z2903⟩,⟨⟨(R Z524 u76 76),(R Z4095 u32 32),(R Z524 u76 76),(R Z524 u76 76)⟩,(R u65 Z1670 65),Z2396,Z3231⟩,⟨⟨(R u1 Z809 1),Z4163,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1860,(R Z2616 u59 59),Z3443⟩,⟨(R u70 Z1099 70),Z2028,Z2781,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4005,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1523,Z2311,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z619,Z4112,Z619,Z619⟩,Z1722,Z2433,Z3266⟩,⟨(R Z897 u84 84),(R Z1901 u69 69),Z2659,Z3652⟩,⟨(R u71 Z1150 71),(R u57 Z2072 57),Z2801,Z3875⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4061 u26 26),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1566,Z2345,(R u123 Z3084 123)⟩,⟨⟨(R u70 Z673 70),Z4128,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1754,Z2474,Z3307⟩,⟨Z1019,(R u70 Z1946 70),(R Z2696 u84 84),Z3716⟩,⟨(R u57 Z1234 57),Z2143,Z2833,Z3917⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4078,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1586,Z2371,Z3179⟩,⟨⟨(R u71 Z721 71),Z4147,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1824,Z2563,Z3335⟩,⟨(R Z1055 u69 69),(R u71 Z1991 71),(R (R Z2752 u113 113) u125 125),Z3776⟩,⟨Z1439,(R u123 Z2202 123),Z2880,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3976,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1509,Z2261,Z2909⟩,⟨⟨Z580,(R (R Z4099 u32 32) u60 60),Z580,Z580⟩,Z1693,Z2410,(R Z3236 u59 59)⟩,⟨⟨(R u65 Z830 65),Z4167,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1875 u5 5),Z2627,Z3524⟩,⟨Z1105,Z2038,Z2785,Z3833⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4049 u26 26),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1531,(R Z2326 u125 125),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R Z628 u69 69),Z4116,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1730,Z2458,Z3291⟩,⟨Z935,(R u6 Z1914 6),Z2674,Z3661⟩,⟨(R u71 Z1156 71),(R u57 Z2080 57),Z2805,Z3880⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4065 u27 27),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1571,Z2357,(R u57 Z3110 57)⟩,⟨⟨(R u70 Z679 70),Z4132,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1773,Z2483,Z3311⟩,⟨Z1032,(R u70 Z1951 70),Z2700,Z3722⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z2161,Z2838,Z3923⟩⟩,⟨⟨⟨Z454,Z4082,Z454,Z454⟩,Z1623,Z2379,Z3183⟩,⟨⟨(R u71 Z729 71),Z4151,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1833,Z2579,Z3373⟩,⟨(R u6 Z1065 6),(R u71 Z1999 71),Z2756,Z3784⟩,⟨Z1452,Z2224,Z2886,(R Z3949 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3959,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1476 u89 89) u125 125),(R u12 Z2232 12),Z2892⟩,⟨⟨(R Z471 u76 76),Z4088,(R Z471 u76 76),(R Z471 u76 76)⟩,Z1637,Z2385,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u12 Z746 12),Z4156,(R u12 Z746 12),(R u12 Z746 12)⟩,Z1846,(R (R Z2589 u113 113) u122 122),Z3382⟩,⟨(R u6 Z1077 6),Z2005,Z2764,Z3801⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3986 u27 27),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1514,(R Z2273 u76 76),(R u57 Z2917 57)⟩,⟨⟨(R Z601 u5 5),Z4105,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1704,Z2416,Z3247⟩,⟨Z876,Z1884,Z2647,Z3603⟩,⟨(R u7 Z1127 7),Z2054,Z2791,Z3841⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4054 u26 26),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1550,Z2332,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u6 Z650 6),Z4121,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1742,Z2466,Z3300⟩,⟨(R Z948 u84 84),(R u6 Z1923 6),Z2681,Z3690⟩,⟨Z1193,Z2121,Z2815,Z3885⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z4070 u27 27),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1578,Z2362,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z695 7),Z4140,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1797,(R u57 Z2490 57),Z3318⟩,⟨Z1041,(R u7 Z1968 7),Z2726,Z3756⟩,⟨(R (R Z1369 u89 89) u92 92),(R (R Z2168 u105 105) u122 122),Z2846,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1480 u89 89) u125 125),(R u12 Z2241 12),Z2898⟩,⟨⟨(R u12 Z481 12),(R Z4092 u32 32),(R u12 Z481 12),(R u12 Z481 12)⟩,(R u1 Z1644 1),Z2393,Z3211⟩,⟨⟨(R Z786 u76 76),Z4160,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1850,Z2600,Z3390⟩,⟨(R u70 Z1093 70),Z2022,Z2771,Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4000,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1519,Z2299,(R u57 Z2926 57)⟩,⟨⟨Z613,Z4109,Z613,Z613⟩,Z1718,Z2421,Z3257⟩,⟨(R Z892 u84 84),Z1892,Z2653,Z3633⟩,⟨(R u71 Z1144 71),Z2062,Z2796,Z3868⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4058 u26 26),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1563,Z2341,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u70 Z667 70),Z4125,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1746,Z2470,Z3304⟩,⟨(R u28 (R u20 Z962 20) 28),(R u70 Z1940 70),Z2690,Z3710⟩,⟨(R Z1212 u84 84),Z2139,Z2821,(R Z3913 u32 32)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4074 u27 27) u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1583,Z2367,Z3158⟩,⟨⟨(R u71 Z714 71),(R Z4144 u60 60),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1801,(R u57 Z2503 57),Z3327⟩,⟨(R Z1051 u69 69),(R u7 Z1976 7),(R (R Z2748 u113 113) u125 125),Z3762⟩,⟨Z1431,(R Z2193 u59 59),Z2857,(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1502 u26 26) u32 32),Z2254,Z2904⟩,⟨⟨(R Z525 u76 76),(R Z4096 u32 32),(R Z525 u76 76),(R Z525 u76 76)⟩,(R u65 Z1673 65),Z2399,(R Z3232 u59 59)⟩,⟨⟨Z814,Z4164,Z814,Z814⟩,Z1866,(R Z2618 u59 59),Z3486⟩,⟨(R u70 Z1100 70),Z2033,Z2782,Z3828⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4009 u60 60),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,Z1525,Z2317,(R u57 Z2951 57)⟩,⟨⟨Z622,Z4113,Z622,Z622⟩,Z1724,Z2435,Z3267⟩,⟨Z898,Z1905,(R u20 Z2660 20),Z3653⟩,⟨(R u71 Z1152 71),(R u57 Z2074 57),Z2802,Z3876⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4062 u26 26),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1567,Z2346,(R u123 Z3086 123)⟩,⟨⟨(R u70 Z674 70),(R Z4129 u60 60),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1760,Z2476,Z3308⟩,⟨Z1022,(R u70 Z1947 70),(R Z2697 u84 84),Z3718⟩,⟨(R u57 Z1235 57),Z2154,Z2834,Z3918⟩⟩,⟨⟨⟨Z421,Z4079,Z421,Z421⟩,Z1616,Z2372,Z3180⟩,⟨⟨(R u71 Z723 71),Z4148,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1825,Z2564,Z3337⟩,⟨(R Z1056 u69 69),(R u71 Z1993 71),Z2753,Z3778⟩,⟨Z1440,(R u123 Z2213 123),Z2881,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3978,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1510,Z2263,Z2910⟩,⟨⟨Z590,(R Z4100 u32 32),Z590,Z590⟩,Z1695,Z2411,(R Z3237 u59 59)⟩,⟨(R (R Z840 u89 89) u113 113),Z1879,(R u123 Z2628 123),Z3525⟩,⟨(R u7 Z1113 7),Z2045,Z2786,Z3835⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4050 u26 26) u32 32),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1532,(R (R Z2327 u105 105) u125 125),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z633,Z4117,Z633,Z633⟩,Z1731,Z2459,Z3292⟩,⟨Z937,(R u6 Z1915 6),Z2675,Z3663⟩,⟨Z1158,(R u57 Z2081 57),Z2806,Z3881⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4066 u27 27),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1572,Z2358,(R u57 Z3111 57)⟩,⟨⟨Z682,Z4135,Z682,Z682⟩,Z1774,Z2484,Z3312⟩,⟨Z1034,Z1952,Z2701,Z3733⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R Z2164 u105 105) u122 122),Z2839,Z3924⟩⟩,⟨⟨⟨Z457,Z4083,Z457,Z457⟩,Z1627,Z2380,Z3184⟩,⟨⟨(R u71 Z730 71),Z4152,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1836,Z2580,Z3375⟩,⟨(R u6 Z1067 6),(R u71 Z2000 71),Z2757,Z3786⟩,⟨Z1456,Z2225,Z2887,(R Z3950 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3960,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1477 u89 89) u125 125),Z2234,Z2895⟩,⟨⟨(R Z473 u76 76),Z4089,(R Z473 u76 76),(R Z473 u76 76)⟩,(R Z1638 u92 92),Z2388,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u12 Z752 12),Z4157,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1847,(R (R Z2591 u113 113) u122 122),Z3384⟩,⟨(R u70 Z1086 70),Z2011,Z2767,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3991,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1516,(R Z2274 u76 76),(R u57 Z2918 57)⟩,⟨⟨Z609,Z4106,Z609,Z609⟩,Z1705,Z2418,(R u123 Z3254 123)⟩,⟨Z878,Z1886,Z2648,Z3610⟩,⟨(R u7 Z1130 7),Z2059,Z2792,Z3854⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4055 u26 26),(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1555 u27 27) u32 32),Z2333,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u6 Z653 6),Z4122,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1743,Z2467,Z3301⟩,⟨(R Z949 u84 84),(R u6 Z1925 6),Z2684,Z3696⟩,⟨Z1198,Z2122,Z2817,(R Z3908 u26 26)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z4071 u27 27),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1579,Z2363,(R u57 Z3122 57)⟩,⟨⟨(R u7 Z700 7),Z4141,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1798,(R u57 Z2493 57),Z3319⟩,⟨Z1043,(R u7 Z1971 7),Z2736,Z3758⟩,⟨Z1428,Z2170,Z2847,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3968,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1481,Z2250,Z2901⟩,⟨⟨(R Z521 u76 76),(R Z4093 u32 32),(R Z521 u76 76),(R Z521 u76 76)⟩,(R u1 Z1647 1),Z2394,Z3219⟩,⟨⟨(R Z787 u76 76),Z4161,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1851,Z2606,Z3408⟩,⟨(R u70 Z1095 70),Z2023,Z2776,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4001,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1520,Z2304,(R u57 Z2927 57)⟩,⟨⟨Z616,(R Z4110 u60 60),Z616,Z616⟩,Z1720,Z2422,(R Z3261 u125 125)⟩,⟨(R Z894 u84 84),Z1895,(R u20 Z2654 20),Z3645⟩,⟨(R u71 Z1146 71),(R u57 Z2067 57),Z2797,Z3873⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4059 u26 26),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1564,Z2342,(R u123 Z3050 123)⟩,⟨⟨(R u70 Z668 70),Z4126,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1748,Z2471,Z3305⟩,⟨Z1004,(R u70 Z1941 70),Z2694,Z3712⟩,⟨(R Z1214 u84 84),Z2140,Z2823,(R Z3914 u32 32)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z4075 u27 27),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1584,Z2368,Z3172⟩,⟨⟨(R u71 Z717 71),Z4145,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1820,Z2541,Z3328⟩,⟨(R Z1053 u69 69),(R u7 Z1978 7),(R Z2750 u125 125),Z3763⟩,⟨Z1433,(R Z2194 u59 59),Z2858,(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3973 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1507 u26 26) u32 32),Z2255,Z2906⟩,⟨⟨(R u12 Z528 12),(R Z4097 u32 32),(R u12 Z528 12),(R u12 Z528 12)⟩,(R u65 Z1679 65),Z2401,(R Z3233 u59 59)⟩,⟨⟨(R u65 Z821 65),(R Z4165 u60 60),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1869,(R Z2619 u59 59),Z3519⟩,⟨(R u70 Z1102 70),Z2034,Z2783,Z3829⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4010 u60 60),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1526,(R (R Z2323 u105 105) u125 125),(R u57 Z2952 57)⟩,⟨⟨Z625,Z4114,Z625,Z625⟩,Z1725,Z2437,Z3272⟩,⟨(R u20 Z902 20),(R u6 Z1909 6),(R u20 Z2663 20),Z3654⟩,⟨(R u71 Z1153 71),(R u57 Z2076 57),Z2803,Z3877⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4063 u27 27),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1569,Z2348,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u70 Z676 70),Z4130,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1763,Z2478,Z3309⟩,⟨(R Z1025 u5 5),(R u70 Z1949 70),(R Z2698 u84 84),Z3719⟩,⟨Z1312,Z2156,Z2835,Z3919⟩⟩,⟨⟨⟨(R u12 Z434 12),Z4080,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1617,Z2374,Z3181⟩,⟨⟨(R u71 Z726 71),Z4149,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1828,Z2565,Z3341⟩,⟨Z1057,(R u71 Z1994 71),Z2754,Z3780⟩,⟨Z1450,(R Z2218 u105 105),Z2884,(R Z3947 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3983 u26 26),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1511,Z2266,Z2911⟩,⟨⟨Z592,(R Z4101 u32 32),Z592,Z592⟩,Z1696,Z2412,(R u123 Z3242 123)⟩,⟨Z845,Z1880,(R u123 Z2629 123),Z3589⟩,⟨(R u7 Z1116 7),Z2048,Z2787,Z3837⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4051 u26 26),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1533,(R (R Z2328 u105 105) u125 125),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u6 Z638 6),Z4118,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1733,Z2460,Z3294⟩,⟨Z939,(R u6 Z1918 6),Z2676,Z3665⟩,⟨Z1163,(R u57 Z2083 57),Z2807,Z3882⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4067 u27 27),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1573,Z2359,(R u57 Z3112 57)⟩,⟨⟨Z686,(R Z4137 u60 60),Z686,Z686⟩,Z1794,Z2485,Z3313⟩,⟨Z1035,Z1958,Z2706,Z3735⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z2165 u105 105),Z2840,Z3925⟩⟩,⟨⟨⟨Z466,Z4085,Z466,Z466⟩,(R Z1634 u92 92),Z2381,Z3198⟩,⟨⟨(R u71 Z732 71),Z4153,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1837,Z2583,Z3376⟩,⟨(R u6 Z1071 6),(R u71 Z2002 71),Z2758,Z3787⟩,⟨Z1457,(R u12 Z2227 12),Z2888,(R Z3954 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1478 u125 125),(R u12 Z2236 12),Z2896⟩,⟨⟨Z474,(R Z4090 u32 32),Z474,Z474⟩,(R Z1639 u92 92),Z2390,(R Z3208 u125 125)⟩,⟨⟨Z775,Z4158,Z775,Z775⟩,Z1848,(R (R Z2592 u113 113) u122 122),Z3385⟩,⟨(R u70 Z1089 70),Z2016,Z2768,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3995,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1517,Z2276,(R u57 Z2924 57)⟩,⟨⟨Z610,Z4107,Z610,Z610⟩,Z1707,Z2419,(R u123 Z3255 123)⟩,⟨Z880,Z1889,Z2650,Z3613⟩,⟨(R u71 Z1139 71),Z2060,Z2793,Z3861⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4056 u26 26),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1561,Z2335,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u70 Z661 70),Z4123,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1744,Z2468,Z3302⟩,⟨(R u20 Z952 20),(R u70 Z1935 70),Z2685,Z3707⟩,⟨Z1204,Z2130,Z2819,(R Z3909 u27 27)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z4072 u27 27),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1581,Z2365,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z701 7),Z4142,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1799,(R u57 Z2499 57),Z3320⟩,⟨Z1045,(R u7 Z1973 7),Z2742,Z3759⟩,⟨Z1429,Z2179,Z2853,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3969,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1490,Z2251,Z2902⟩,⟨⟨(R Z522 u76 76),(R Z4094 u32 32),(R Z522 u76 76),(R Z522 u76 76)⟩,(R u1 Z1653 1),Z2395,Z3221⟩,⟨⟨(R u1 Z806 1),(R Z4162 u60 60),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1852,(R Z2615 u59 59),Z3441⟩,⟨(R u70 Z1097 70),Z2025,Z2780,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4003,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1522,Z2306,(R u57 Z2928 57)⟩,⟨⟨Z618,Z4111,Z618,Z618⟩,Z1721,Z2424,Z3264⟩,⟨(R Z895 u84 84),(R Z1900 u69 69),(R u20 Z2657 20),Z3651⟩,⟨(R u71 Z1148 71),(R u57 Z2070 57),Z2800,Z3874⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4060 u26 26) u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1565,Z2343,(R u123 Z3083 123)⟩,⟨⟨(R u70 Z670 70),Z4127,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1752,Z2472,Z3306⟩,⟨Z1013,(R u70 Z1944 70),(R Z2695 u84 84),Z3713⟩,⟨(R Z1215 u84 84),Z2141,Z2824,Z3915⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4076 u27 27),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1585,Z2369,Z3178⟩,⟨⟨(R u71 Z720 71),Z4146,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1823,Z2562,Z3333⟩,⟨(R Z1054 u69 69),(R u71 Z1988 71),(R (R Z2751 u113 113) u125 125),Z3775⟩,⟨Z1434,(R Z2195 u59 59),Z2859,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3974 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1508,Z2260,Z2907⟩,⟨⟨(R u28 (R u12 Z533 12) 28),(R Z4098 u32 32),(R u28 (R u12 Z533 12) 28),(R u28 (R u12 Z533 12) 28)⟩,(R (R Z1687 u105 105) u113 113),Z2409,(R Z3234 u59 59)⟩,⟨⟨(R u65 Z824 65),(R Z4166 u60 60),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1874 u5 5),(R u123 Z2625 123),Z3521⟩,⟨(R u70 Z1103 70),Z2035,Z2784,Z3830⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z4048 u26 26) u27 27),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1528,(R (R Z2325 u105 105) u125 125),(R u57 Z2954 57)⟩,⟨⟨(R Z627 u69 69),Z4115,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1727,Z2456,Z3278⟩,⟨(R u20 Z905 20),(R u6 Z1912 6),(R u20 Z2666 20),Z3658⟩,⟨(R u71 Z1155 71),(R u57 Z2078 57),Z2804,Z3878⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z4064 u27 27) u32 32),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1570,Z2356,(R u57 Z3106 57)⟩,⟨⟨(R u70 Z677 70),Z4131,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1768,Z2482,Z3310⟩,⟨(R Z1027 u5 5),(R u70 Z1950 70),(R Z2699 u84 84),Z3721⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z2158,Z2836,Z3920⟩⟩,⟨⟨⟨Z453,Z4081,Z453,Z453⟩,Z1621,Z2377,Z3182⟩,⟨⟨(R u71 Z727 71),(R Z4150 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1831,Z2567,Z3372⟩,⟨(R u6 Z1060 6),(R u71 Z1997 71),Z2755,Z3782⟩,⟨Z1451,Z2223,Z2885,(R Z3948 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3984 u26 26),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1512,(R Z2271 u76 76),(R u57 Z2915 57)⟩,⟨⟨Z596,Z4102,Z596,Z596⟩,Z1698,Z2413,(R u123 Z3243 123)⟩,⟨(R u20 Z849 20),Z1881,Z2630,Z3591⟩,⟨(R u7 Z1118 7),Z2049,Z2788,Z3839⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4052 u26 26),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1534,Z2329,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u6 Z641 6),Z4119,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1736,Z2464,Z3298⟩,⟨(R Z945 u84 84),(R u6 Z1920 6),Z2678,Z3670⟩,⟨(R u20 Z1170 20),Z2117,Z2808,Z3883⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4068 u27 27),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1575,Z2360,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z691 7),Z4138,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1795,Z2486,Z3315⟩,⟨Z1037,(R u7 Z1962 7),Z2721,Z3737⟩,⟨(R (R Z1321 u92 92) u122 122),(R (R Z2166 u105 105) u122 122),Z2841,Z3926⟩⟩,⟨⟨⟨(R Z468 u76 76),Z4086,(R Z468 u76 76),(R Z468 u76 76)⟩,(R Z1635 u92 92),Z2382,Z3199⟩,⟨⟨Z735,Z4154,Z735,Z735⟩,Z1839,Z2586,Z3378⟩,⟨(R u6 Z1074 6),(R u71 Z2003 71),Z2761,Z3789⟩,⟨Z1462,Z2228,Z2890,Z3957⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467601 ok2467601)
