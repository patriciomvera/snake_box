import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2314775 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303956119745) (lf 286739) (lf 286739)) (node (lf 12684992683) (lf 15302008932) (lf 12684992683) (lf 12684992683)) (lf 14832738501) (lf 1071984270166769830)) (node (node (lf 1187977) (lf 3473717) (lf 1187977) (lf 1187977)) (node (lf 35737953558569) (lf 15301640246) (lf 35737953558569) (lf 35737953558569)) (lf 122060287959238) (lf 1941613)) (node (node (lf 4093878293) (lf 3506539) (lf 4093878293) (lf 4093878293)) (node (lf 17114325167) (lf 126459138850916) (lf 17114325167) (lf 17114325167)) (lf 53332555817045) (lf 131407411994799)) (node (node (lf 55528894308389) (lf 16643981317) (lf 55528894308389) (lf 55528894308389)) (lf 127008023060679) (lf 122610245099679) (lf 1711438235534327868))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 105563317338136) (lf 11879702695) (lf 11879702695)) (lf 14966972619) (lf 62129454227497)) (node (node (lf 85772108734596) (lf 3178821) (lf 85772108734596) (lf 85772108734596)) (node (lf 136902151184553) (lf 136352327729216) (lf 136902151184553) (lf 136902151184553)) (lf 66526963769429) (lf 68726792429613)) (node (node (lf 2214846491) (lf 3506553) (lf 2214846491) (lf 2214846491)) (node (lf 7121298999747529801888) (lf 138554572243056) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 105180088500219139439820828) (lf 111225898279995991999184976)) (node (node (lf 127005338443943) (lf 1105974) (lf 127005338443943) (lf 127005338443943)) (lf 99135754527523827993837576) (lf 53332555735073) (lf 141304358887647))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 62126769446953) (lf 109962437656616) (lf 62126769446953) (lf 62126769446953)) (lf 123709085573321) (lf 136904835915977)) (node (node (lf 31338296188951) (lf 3391829) (lf 31338296188951) (lf 31338296188951)) (node (lf 104466222497946) (lf 123159530176596) (lf 104466222497946) (lf 104466222497946)) (lf 136903762043081) (lf 139104127590605)) (node (node (lf 14966579351) (lf 1106053) (lf 14966579351) (lf 14966579351)) (lf 46734412128323) (lf 139103053717661) (lf 9445818464107210014928)) (node (node (lf 101716705222823) (lf 15436144742) (lf 101716705222823) (lf 101716705222823)) (lf 8560262138234951729288) (lf 9445746397716005191888) (lf 70927023808609))) (node (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 33538930286629) (lf 14362001460) (lf 33538930286629) (lf 33538930286629)) (lf 12544200349672429617172) (lf 9150666052578913616040)) (node (node (lf 7969822186296669536392) (lf 3473761) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 139101174472877) (lf 139652339056726) (lf 139101174472877) (lf 139101174472877)) (lf 1794139) (lf 69826572574767)) (node (node (lf 123708011454617) (lf 14227767301) (lf 123708011454617) (lf 123708011454617)) (lf 125907840344261) (lf 69825498701855) (lf 2039929)) (node (node (lf 58826892337187) (lf 1187892) (lf 58826892337187) (lf 58826892337187)) (lf 981897982156300482) (lf 130307497435301) (lf 141304359002353)))) (node (node (node (node (lf 1597575) (lf 9482761497348356702400) (lf 1597575) (lf 1597575)) (node (lf 15906250925) (lf 15704662122) (lf 15906250925) (lf 15906250925)) (lf 1695823) (lf 1908841)) (node (node (lf 1812111379) (lf 3424567) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136297) (lf 16643981366) (lf 66524279136297) (lf 66524279136297)) (lf 122060220711062) (lf 62129722712109)) (node (node (lf 10805813403) (lf 3408241) (lf 10805813403) (lf 10805813403)) (node (lf 35738221944865) (lf 138553766936676) (lf 35738221944865) (lf 35738221944865)) (lf 51133398294605) (lf 140203773452463)) (node (node (lf 94569275629700) (lf 17046683653) (lf 94569275629700) (lf 94569275629700)) (lf 127008023109831) (lf 140202699579551) (lf 141304224522429))) (node (node (node (lf 1237127) (lf 3227913) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 119856968712216) (lf 12819226795) (lf 12819226795)) (lf 16040845519) (lf 66528037642313)) (node (node (lf 30238247673875) (lf 3457353) (lf 30238247673875) (lf 30238247673875)) (node (lf 136352328261800) (lf 117661166649416) (lf 136352328261800) (lf 136352328261800)) (lf 66526426865689) (lf 132507057873101)) (node (node (lf 4228112411) (lf 3375485) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 139654889193596) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 123709890977949) (lf 111225898279995991730552880)) (node (node (lf 1384489) (lf 13422878792) (lf 1384489) (lf 1384489)) (lf 119310502125765) (lf 106390194929471084095537184) (lf 140754603065566))) (node (node (node (lf 1286289) (lf 3424537) (lf 1286289) (lf 1286289)) (node (lf 106114751783085) (lf 123156577386536) (lf 106114751783085) (lf 106114751783085)) (lf 132506252353737) (lf 132506789388457)) (node (node (lf 84628054252200188107194376) (lf 3539285) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723839311925) (lf 131955623329876) (lf 68723839311925) (lf 68723839311925)) (lf 136904298930389) (lf 8855504637150434525356)) (node (node (lf 53328528793625) (lf 10200743941) (lf 53328528793625) (lf 53328528793625)) (lf 55531042054213) (lf 9298167940976811278492) (lf 9445818464106941382832)) (node (node (lf 101716168319113) (lf 16107233392) (lf 101716168319113) (lf 101716168319113)) (lf 58829979623499) (lf 9445746397715736690848) (lf 70927023611969))) (node (node (node (lf 1302663) (lf 3424553) (lf 1302663) (lf 1302663)) (node (lf 11363464596172608667668) (lf 15435874356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 121510330671253) (lf 1630363545496281130)) (node (node (lf 50029859676187) (lf 3375461) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356211759) (lf 128657491050586) (lf 35738356211759) (lf 35738356211759)) (lf 12765570287955624935450) (lf 110621361574202983892762670)) (node (node (lf 8265006124671624741008) (lf 14630469637) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8412634141899923931268) (lf 105785658223678075989245982) (lf 141303956054201)) (node (node (lf 15772000427) (lf 12886089792) (lf 15772000427) (lf 15772000427)) (lf 5167996997) (lf 127558718357668) (lf 141304358969569)))) (node (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 8707709976289488486564) (lf 16644186232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449731147) (lf 57731273498665)) (node (node (lf 46730922074131) (lf 3309887) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023605) (lf 116561118134336) (lf 66524816023605) (lf 66524816023605)) (lf 66526426882133) (lf 68726792478797)) (node (node (lf 10805813397) (lf 3506545) (lf 10805813397) (lf 10805813397)) (node (lf 96718788228420168508112928) (lf 136354877866086) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 68725718605853) (lf 9372026984762365821102)) (node (node (lf 30239321546787) (lf 1187975) (lf 30239321546787) (lf 30239321546787)) (lf 1646665) (lf 9371954918371161129118) (lf 140754468700348))) (node (node (node (lf 40134926082057) (lf 3260685) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040583343) (lf 128653061865496) (lf 16040583343) (lf 16040583343)) (lf 53331750412361) (lf 108807751488355205487591464)) (node (node (lf 47832447000599) (lf 3342667) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819341483) (lf 126457259802696) (lf 12819341483) (lf 12819341483)) (lf 66526426767385) (lf 130307900350637)) (node (node (lf 10805829787) (lf 3473789) (lf 10805829787) (lf 10805829787)) (lf 5033730115) (lf 139103053766861) (lf 132507192107217)) (node (node (lf 89464347826477860678582308) (lf 14362402902) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 119310502125705) (lf 141302345490653) (lf 1153061708313116862))) (node (node (node (lf 1679493) (lf 3162395) (lf 1679493) (lf 1679493)) (node (lf 132503030833321) (lf 131952670539816) (lf 132503030833321) (lf 132503030833321)) (lf 8855446076609906933904) (lf 136905372803273)) (node (node (lf 119309428007063) (lf 3473755) (lf 119309428007063) (lf 119309428007063)) (node (lf 68723570810909) (lf 119861129461846) (lf 68723570810909) (lf 68723570810909)) (lf 136903762026649) (lf 1957999)) (node (node (lf 53330676293661) (lf 425989) (lf 53330676293661) (lf 53330676293661)) (lf 97926681115943859833552900) (lf 53332690034775) (lf 991319)) (node (node (lf 8560118009301034123428) (lf 16912539772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12175328513094859710530) (lf 59930162274341) (lf 70926889525345))) (node (node (node (lf 1695903) (lf 3162411) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 16912449588) (lf 34638307581975) (lf 34638307581975)) (lf 118761551593620) (lf 131407546245291)) (node (node (lf 14698143899) (lf 3506533) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956063) (lf 139652607492186) (lf 69823350956063) (lf 69823350956063)) (lf 121510733373595) (lf 132507192090799)) (node (node (lf 1306066984232058915) (lf 15301640197) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1630279) (lf 123710025195679) (lf 140754200232120)) (node (node (lf 3020251173) (lf 14228267092) (lf 3020251173) (lf 3020251173)) (lf 6241755205) (lf 61029808136231) (lf 141304358772929)))) (node (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 7449485359) (lf 17046839422) (lf 7449485359) (lf 7449485359)) (lf 14027448519) (lf 66527500754985)) (node (node (lf 46731190542357) (lf 3473729) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 125357211287616) (lf 35737953443865) (lf 35737953443865)) (lf 53332287348761) (lf 62129722662957)) (node (node (lf 14832345237) (lf 3408249) (lf 14832345237) (lf 14832345237)) (node (lf 141300197744825) (lf 136355146301546) (lf 141300197744825) (lf 141300197744825)) (lf 68725987057741) (lf 70926084202605)) (node (node (lf 56628540153895) (lf 11275395112) (lf 56628540153895) (lf 56628540153895)) (lf 48933703852041) (lf 53332689952801) (lf 8658083935))) (node (node (node (lf 110512261243017) (lf 3211535) (lf 110512261243017) (lf 110512261243017)) (node (lf 62125695688745) (lf 139648178307096) (lf 62125695688745) (lf 62125695688745)) (lf 62128917192781) (lf 128108608659625)) (node (node (lf 117657945956486) (lf 3178833) (lf 117657945956486) (lf 117657945956486)) (node (lf 1564843) (lf 138551887888456) (lf 1564843) (lf 1564843)) (lf 119311441764505) (lf 132507057823949)) (node (node (lf 10671579287) (lf 3383707) (lf 10671579287) (lf 10671579287)) (lf 111063963566275) (lf 123709890928797) (lf 141303419363537)) (node (node (lf 97318121824421) (lf 15033491552) (lf 97318121824421) (lf 97318121824421)) (lf 128106595131529) (lf 141302345490641) (lf 70927023841393))) (node (node (node (lf 918828892453732484) (lf 3178785) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8855234388183685070992) (lf 442420) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1531274456747122756) (lf 9150666052579048063176)) (node (node (lf 119307817394313) (lf 3342687) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953559197) (lf 128657222615126) (lf 12953559197) (lf 12953559197)) (lf 136903761928345) (lf 62129856929839)) (node (node (lf 88521357631641) (lf 12885426181) (lf 88521357631641) (lf 88521357631641)) (lf 117111747289283) (lf 53332690001999) (lf 1040439)) (node (node (lf 8560118009301034107016) (lf 10201735192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 120410416439491) (lf 1603340847750348836) (lf 70926621089857))) (node (node (node (lf 139273) (lf 3178801) (lf 139273) (lf 139273)) (node (lf 35737953558581) (lf 14227767350) (lf 35737953558581) (lf 35737953558581)) (lf 5839052823) (lf 130857723322538)) (node (node (lf 1946378261) (lf 3359083) (lf 1946378261) (lf 1946378261)) (node (lf 12953575583) (lf 131956428636256) (lf 12953575583) (lf 12953575583)) (lf 122060556427418) (lf 140203907735759)) (node (node (lf 29140078338083) (lf 15704342533) (lf 29140078338083) (lf 29140078338083)) (lf 118210990497987) (lf 140202833862863) (lf 2072701)) (node (node (lf 7315365933) (lf 14630920282) (lf 7315365933) (lf 7315365933)) (lf 15906480331) (lf 128108608413863) (lf 141304224686305))))) (node (node (node (node (node (lf 548899) (lf 141303419248833) (lf 548899) (lf 548899)) (node (lf 15906218155) (lf 15435874321) (lf 15906218155) (lf 15906218155)) (lf 15906480325) (lf 127558852591782)) (node (node (lf 1319057) (lf 3506485) (lf 1319057) (lf 1319057)) (node (lf 35737953558553) (lf 15435874358) (lf 35737953558553) (lf 35737953558553)) (lf 122060287959190) (lf 62129722712165)) (node (node (lf 6241361941) (lf 3342701) (lf 6241361941) (lf 6241361941)) (node (lf 17114325151) (lf 128658162139236) (lf 17114325151) (lf 17114325151)) (lf 53332555817037) (lf 140203773485263)) (node (node (lf 55528894341157) (lf 16644087928) (lf 55528894341157) (lf 55528894341157)) (lf 118211393151171) (lf 140202699612367) (lf 1711436585126035516))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 109961363914776) (lf 12819243183) (lf 12819243183)) (lf 16040714443) (lf 66527500738633)) (node (node (lf 116558702747780) (lf 3342661) (lf 116558702747780) (lf 116558702747780)) (node (lf 136902151184537) (lf 138551351017536) (lf 136902151184537) (lf 136902151184537)) (lf 53332287332377) (lf 110016382146554406048989228)) (node (node (lf 2214846487) (lf 3539321) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545776) (lf 139654083887216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 123709890978005) (lf 111225898279995991999184944)) (node (node (lf 95668787273862) (lf 12885426183) (lf 95668787273862) (lf 95668787273862)) (lf 99135754527527676485877768) (lf 53332287299617) (lf 141304358887615))) (node (node (node (lf 368657) (lf 3211543) (lf 368657) (lf 368657)) (node (lf 91880723694654925561987088) (lf 116559507521576) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 132505178595529) (lf 136904835915945)) (node (node (lf 84628054252200188107210772) (lf 3424597) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 125358553464916) (lf 1548349) (lf 1548349)) (lf 119311441666201) (lf 139104127590573)) (node (node (lf 14966841503) (lf 1187845) (lf 14966841503) (lf 14966841503)) (lf 55531042021443) (lf 9298167940976811344076) (lf 9445818464107210014896)) (node (node (lf 101716168335497) (lf 15704342535) (lf 101716168335497) (lf 101716168335497)) (lf 8560262142083443769480) (lf 8302034753247350751392) (lf 70927023808577))) (node (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (node (lf 33538930286613) (lf 14630469684) (lf 33538930286613) (lf 33538930286613)) (lf 121510599237829) (lf 1925227)) (node (node (lf 7969822190145161576584) (lf 3490145) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 139101174472861) (lf 123159932829786) (lf 139101174472861) (lf 139101174472861)) (lf 52233044189259) (lf 69826438324327)) (node (node (lf 7084274890716363292816) (lf 14228168788) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125908377215173) (lf 52232909938767) (lf 13872528070709319761976)) (node (node (lf 58827026554915) (lf 442385) (lf 58827026554915) (lf 58827026554915)) (lf 1053955576194228418) (lf 129757943210180) (lf 141304359002337)))) (node (node (node (node (lf 13020217476) (lf 3162371) (lf 13020217476) (lf 13020217476)) (node (lf 12684992677) (lf 16107044881) (lf 12684992677) (lf 12684992677)) (lf 5436465227) (lf 62129454243941)) (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 16912449590) (lf 66524279136281) (lf 66524279136281)) (lf 1777753) (lf 68726792478821)) (node (node (lf 10537361557) (lf 3441009) (lf 10537361557) (lf 10537361557)) (node (lf 96718788228421268288241712) (lf 139653278580836) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 68725718605909) (lf 9372026984762366017742)) (node (node (lf 125355601207428) (lf 17046741118) (lf 125355601207428) (lf 125355601207428)) (lf 7896134315035445444742) (lf 9371954918371161194702) (lf 139104127525053))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 123155503644696) (lf 16040452267) (lf 16040452267)) (lf 8781650092566125297862) (lf 66528037642281)) (node (node (lf 47830433718291) (lf 3490121) (lf 47830433718291) (lf 47830433718291)) (node (lf 136352328261784) (lf 119860189937736) (lf 136352328261784) (lf 136352328261784)) (lf 66526963769417) (lf 132507057873069)) (node (node (lf 6375596059) (lf 3391869) (lf 6375596059) (lf 6375596059)) (lf 9445602263833815416992) (lf 121510733455565) (lf 111225898279994892218925104)) (node (node (lf 26940786663461) (lf 14227767303) (lf 26940786663461) (lf 26940786663461)) (lf 128106595147973) (lf 106390194929471084095471648) (lf 140754603065534))) (node (node (node (lf 1417361) (lf 3473689) (lf 1417361) (lf 1417361)) (node (lf 106114751783081) (lf 125355600674856) (lf 106114751783081) (lf 106114751783081)) (lf 8265082710607389065360) (lf 136904835899593)) (node (node (lf 88520954929301) (lf 3359067) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723839311917) (lf 136353669906516) (lf 68723839311917) (lf 68723839311917)) (lf 123709622493337) (lf 9298240007368015970476)) (node (node (lf 53330676293663) (lf 10201636888) (lf 53330676293663) (lf 53330676293663)) (lf 55531042086981) (lf 9298154428528259072156) (lf 9445818463007429755056)) (node (node (lf 128105521160357) (lf 16643981319) (lf 128105521160357) (lf 128105521160357)) (lf 58829979639883) (lf 9445746396616225063072) (lf 70926889590897))) (node (node (node (lf 1433735) (lf 3457321) (lf 1433735) (lf 1433735)) (node (lf 1387141674337476644) (lf 15704342580) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 120960776315076) (lf 13355938164705535279146)) (node (node (lf 1270031589472165906) (lf 3391845) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 35738356211743) (lf 131956025983066) (lf 35738356211743) (lf 35738356211743)) (lf 1558296054712582170) (lf 132507192090855)) (node (node (lf 8265006124671490523280) (lf 14630821978) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8412670170696942895236) (lf 123710025195735) (lf 136904835801273)) (node (node (lf 15772016811) (lf 13422362641) (lf 15772016811) (lf 15772016811)) (lf 7315497035) (lf 129757741613220) (lf 141304358969537)))) (node (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 16912449553) (lf 1433647) (lf 1433647)) (lf 6375989319) (lf 66528037642343)) (node (node (lf 29139004465171) (lf 3350935) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638497305) (lf 117660629778496) (lf 31339638497305) (lf 31339638497305)) (lf 48934106603545) (lf 68726792478765)) (node (node (lf 12684894365) (lf 3539313) (lf 12684894365) (lf 12684894365)) (node (lf 106115691421881) (lf 138553901154406) (lf 106115691421881) (lf 106115691421881)) (lf 53332555767885) (lf 9372026984762097385646)) (node (node (lf 56627600613411) (lf 10200743943) (lf 56627600613411) (lf 56627600613411)) (lf 40136939708425) (lf 9371954918370892693662) (lf 139104060407996))) (node (node (node (lf 79790579942186610048679940) (lf 3293453) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8781505959783715651750) (lf 131951596797976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 62128917192783) (lf 132506789404901)) (node (node (lf 84023517438318590189256710) (lf 3440973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548459) (lf 128656283091016) (lf 1548459) (lf 1548459)) (lf 123709622509781) (lf 139104127639757)) (node (node (lf 10805829783) (lf 3506557) (lf 10805829783) (lf 10805829783)) (lf 13356277955) (lf 139103053766813) (lf 132507192107185)) (node (node (lf 89464347826474012186542088) (lf 14630469639) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 128107132035269) (lf 123710025212065) (lf 140203706269886))) (node (node (node (lf 1417373) (lf 3195163) (lf 1417373) (lf 1417373)) (node (lf 132504104607917) (lf 136350717116456) (lf 132504104607917) (lf 132504104607917)) (lf 8855446076609772716176) (lf 136905372803241)) (node (node (lf 88520954912905) (lf 3490139) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658900736126696652828) (lf 123159664394326) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 136904298930377) (lf 62129856929895)) (node (node (lf 53330676293657) (lf 1089588) (lf 53330676293657) (lf 53330676293657)) (lf 112713432342723) (lf 53332690034767) (lf 991287)) (node (node (lf 8560081976655523119240) (lf 17046683655) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 120410282221763) (lf 1603340847951945796) (lf 70926889525313))) (node (node (node (lf 1695919) (lf 3309867) (lf 1695919) (lf 1695919)) (node (lf 4228309031) (lf 17046683700) (lf 4228309031) (lf 4228309031)) (lf 120960574849172) (lf 130307900137643)) (node (node (lf 119857371906203) (lf 3539301) (lf 119857371906203) (lf 119857371906203)) (node (lf 96114251527134608588390430) (lf 125359358771296) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 122610245001371) (lf 140203907735783)) (node (node (lf 1351717) (lf 15301910628) (lf 1351717) (lf 1351717)) (lf 47833655337027) (lf 123710025162959) (lf 136904768684216)) (node (node (lf 3288703013) (lf 14362001425) (lf 3288703013) (lf 3288703013)) (lf 100344827939109294114947140) (lf 13208364209916567142438) (lf 141304224751857)))) (node (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 4228243495) (lf 92369177608216) (lf 4228243495) (lf 4228243495)) (lf 14966989007) (lf 57731273269289)) (node (node (lf 46732801155093) (lf 3506497) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023593) (lf 126456722931776) (lf 66524816023593) (lf 66524816023593)) (lf 66526426882121) (lf 68727060930637)) (node (node (lf 14832607389) (lf 3424633) (lf 14832607389) (lf 14832607389)) (node (lf 106115557171377) (lf 138554169589866) (lf 106115557171377) (lf 106115557171377)) (lf 68725987057693) (lf 62129856946257)) (node (node (lf 30239724199971) (lf 425991) (lf 30239724199971) (lf 30239724199971)) (lf 57729796874249) (lf 53332555800657) (lf 8523735135))) (node (node (node (lf 6198790635083801870468) (lf 3244303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62126769446959) (lf 11274715176) (lf 62126769446959) (lf 62126769446959)) (lf 62128917192777) (lf 136905372803303)) (node (node (lf 963857191877664902) (lf 3211601) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564827) (lf 139651399532616) (lf 1564827) (lf 1564827)) (lf 123709622509769) (lf 132507057823917)) (node (node (lf 12819095707) (lf 3408255) (lf 12819095707) (lf 12819095707)) (lf 1613893) (lf 139103322218701) (lf 141303419347177)) (node (node (lf 101716168335525) (lf 15301640199) (lf 101716168335525) (lf 101716168335525)) (lf 8560262142083443769540) (lf 123710025113761) (lf 70927023841377))) (node (node (node (lf 253969) (lf 3277089) (lf 253969) (lf 253969)) (node (lf 8855301943827497320592) (lf 12885426228) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1531274456747122708) (lf 9150666052579048063144)) (node (node (lf 6789122479188201341064) (lf 3375457) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980123837) (lf 131955757547606) (lf 16980123837) (lf 16980123837)) (lf 8265118743802991411352) (lf 69826572574823)) (node (node (lf 106113677910169) (lf 12885991488) (lf 106113677910169) (lf 106113677910169)) (lf 125907840311491) (lf 69825498701911) (lf 843863)) (node (node (lf 1400875) (lf 11274616849) (lf 1400875) (lf 1400875)) (lf 129206509461699) (lf 13134568226422339960868) (lf 70926620958785))) (node (node (node (lf 270353) (lf 3211569) (lf 270353) (lf 270353)) (node (lf 31339772813353) (lf 14362001462) (lf 31339772813353) (lf 31339772813353)) (lf 122610110881991) (lf 1071986469458493610)) (node (node (lf 4093878299) (lf 3391851) (lf 4093878299) (lf 4093878299)) (node (lf 17114341567) (lf 136354475212896) (lf 17114341567) (lf 17114341567)) (lf 120960977551514) (lf 140203907735727)) (node (node (lf 55528894275619) (lf 15704563818) (lf 55528894275619) (lf 55528894275619)) (lf 127007083520195) (lf 140202833862815) (lf 68726792364093)) (node (node (lf 90673421238059478307651620) (lf 15033171985) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14027432133) (lf 131407143297191) (lf 141304224555201))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9482770506746634698944) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11879686309) (lf 15436226662) (lf 11879686309) (lf 11879686309)) (lf 15906611405) (lf 1071984270166769830)) (node (node (lf 1450129) (lf 3522869) (lf 1450129) (lf 1450129)) (node (lf 66524816023607) (lf 15704342582) (lf 66524816023607) (lf 66524816023607)) (lf 118761685827734) (lf 68727060930667)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (node (lf 1144019871287591070) (lf 131956697071716) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 68725987057755) (lf 140203773485231)) (node (node (lf 88255274378863047984037892) (lf 16912449541) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 127007486173379) (lf 140202699612319) (lf 14020102025498287898684))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 116558433779736) (lf 16040468655) (lf 16040468655)) (lf 14966972615) (lf 66527500738601)) (node (node (lf 954848893111279748) (lf 3408201) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 136901614182553) (lf 139650862661696) (lf 136901614182553) (lf 136901614182553)) (lf 66526426865737) (lf 132507057873125)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545760) (lf 138555109113976) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 123709890977997) (lf 111225344864161882050265136)) (node (node (lf 126455112851590) (lf 12886007872) (lf 126455112851590) (lf 126455112851590)) (lf 99135754527527676485861384) (lf 106390194929471084095537232) (lf 141304358756543))) (node (node (node (lf 630801) (lf 3375385) (lf 630801) (lf 630801)) (node (lf 91882494582086001678942224) (lf 117659019165736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 132505178579145) (lf 128108608430249)) (node (node (lf 84628054252196339615170568) (lf 3473749) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738221977645) (lf 126458065109076) (lf 35738221977645) (lf 35738221977645)) (lf 136903762043033) (lf 9298240007368016167116)) (node (node (lf 8191210140627843104918) (lf 1089553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734412161093) (lf 8265136760400524181660) (lf 8892402629997261095088)) (node (node (lf 128105521160359) (lf 15704580202) (lf 128105521160359) (lf 128105521160359)) (lf 8560262142083443753096) (lf 9445746397716005191840) (lf 70927023743073))) (node (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (node (lf 31339638464533) (lf 15033172020) (lf 31339638464533) (lf 31339638464533)) (lf 121510599237781) (lf 61030211084363)) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1135012671898615964) (lf 125358956118106) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 1558297154291458122) (lf 69826438324303)) (node (node (lf 8264866511433774596240) (lf 14362001413) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125908377247941) (lf 69825364451415) (lf 141303956185305)) (node (node (lf 1342097980676988962) (lf 1187894) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1053962173398221003) (lf 129757943210148) (lf 141304359002305)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 15906218149) (lf 16107315312) (lf 15906218149) (lf 15906218149)) (lf 6376005711) (lf 66527500755045)) (node (node (lf 1220629) (lf 3309885) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 17046683702) (lf 35737953542185) (lf 35737953542185)) (lf 53332287348821) (lf 59930565189709)) (node (node (lf 12684861595) (lf 3457393) (lf 12684861595) (lf 12684861595)) (node (lf 96718788228421268288241696) (lf 128658296356966) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 51133398294557) (lf 9372026984762366017710)) (node (node (lf 125355869642884) (lf 1187847) (lf 125355869642884) (lf 125355869642884)) (lf 8486430125394151096454) (lf 8265145767599913156766) (lf 140754468831452))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 125354526933016) (lf 12819226791) (lf 12819226791)) (lf 1712209) (lf 62129453998121)) (node (node (lf 30238650343447) (lf 3539273) (lf 30238650343447) (lf 30238650343447)) (node (lf 136351858360472) (lf 123158724870216) (lf 136351858360472) (lf 136351858360472)) (lf 53332287234073) (lf 139104127639781)) (node (node (lf 6375596055) (lf 3416479) (lf 6375596055) (lf 6375596055)) (lf 1597507) (lf 139103053766869) (lf 132507192107241)) (node (node (lf 57727112241189) (lf 14228185172) (lf 57727112241189) (lf 57727112241189)) (lf 119311039013063) (lf 106390194929471083827036192) (lf 140754602934462))) (node (node (node (lf 1679505) (lf 3490073) (lf 1679505) (lf 1679505)) (node (lf 132504104607919) (lf 126455112319016) (lf 132504104607919) (lf 132504104607919)) (lf 8855378520966094717072) (lf 136904835899561)) (node (node (lf 101715094462613) (lf 3391835) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723839311901) (lf 138552693194836) (lf 68723839311901) (lf 68723839311901)) (lf 136903762026697) (lf 9298226494919463764140)) (node (node (lf 35736342732825) (lf 11274616837) (lf 35736342732825) (lf 35736342732825)) (lf 97926090784102505085681668) (lf 9298167940976408625308) (lf 1040505)) (node (node (lf 128104984289417) (lf 16644104312) (lf 128104984289417) (lf 128104984289417)) (lf 58829979607107) (lf 1876069) (lf 70926889590881))) (node (node (node (lf 1695879) (lf 3506473) (lf 1695879) (lf 1695879)) (node (lf 1387141674337476628) (lf 16107044916) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 990910679573102740) (lf 1630362445917274154)) (node (node (lf 10671595675) (lf 3424613) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956087) (lf 136354072559706) (lf 69823350956087) (lf 69823350956087)) (lf 122610379350219) (lf 140203907735787)) (node (node (lf 2885984291) (lf 15033171973) (lf 2885984291) (lf 2885984291)) (lf 8412670172895966150788) (lf 123710025195727) (lf 140754200363224)) (node (node (lf 128654538801323) (lf 13422960712) (lf 128654538801323) (lf 128654538801323)) (lf 5436448837) (lf 1892455) (lf 141304358904033)))) (node (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 3288719403) (lf 16912621692) (lf 3288719403) (lf 3288719403)) (lf 7449862223) (lf 62129454243913)) (node (node (lf 46732801122323) (lf 3408193) (lf 46732801122323) (lf 46732801122323)) (node (lf 66524279119913) (lf 119859653066816) (lf 66524279119913) (lf 66524279119913)) (lf 53332287348809) (lf 68727060930661)) (node (node (lf 14832378013) (lf 3252619) (lf 14832378013) (lf 14832378013)) (node (lf 106115691389105) (lf 139653412798566) (lf 106115691389105) (lf 106115691389105)) (lf 68725987057749) (lf 9372022478413690945710)) (node (node (lf 30239724216359) (lf 10201653272) (lf 30239724216359) (lf 30239724216359)) (lf 44535120437257) (lf 1843297) (lf 1153060608667254972))) (node (node (node (lf 79791760533807327459983364) (lf 3326221) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 136349643374616) (lf 1450033) (lf 1450033)) (lf 53331750395977) (lf 136904835916005)) (node (node (lf 118208171548823) (lf 3457357) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548443) (lf 131954818023496) (lf 1548443) (lf 1548443)) (lf 119311441764553) (lf 139104127639725)) (node (node (lf 12819112095) (lf 3539325) (lf 12819112095) (lf 12819112095)) (lf 13624713411) (lf 123709890928845) (lf 141303419363561)) (node (node (lf 89464347826477860678582280) (lf 14630838362) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 128107668906181) (lf 123710025179345) (lf 2105473))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (node (lf 132504104607913) (lf 138549740404776) (lf 132504104607913) (lf 132504104607913)) (lf 1744981) (lf 132506789159081)) (node (node (lf 101715631349909) (lf 3277149) (lf 101715631349909) (lf 101715631349909)) (node (lf 11658900734476825231388) (lf 125358687682646) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 123709622395033) (lf 69826572574827)) (node (node (lf 87045020344130017658339344) (lf 442373) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 117111478853827) (lf 69825498701915) (lf 1040487)) (node (node (lf 8560118005452542083208) (lf 17046757502) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 129206375243971) (lf 1603340847951945764) (lf 70926889394241))) (node (node (node (lf 927837191354318982) (lf 3440941) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11437260579666835849238) (lf 12885426230) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 990910679573102740) (lf 131407411765419)) (node (node (lf 1286173) (lf 3424615) (lf 1286173) (lf 1286173)) (node (lf 11732696719070564040734) (lf 126458870415456) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 122060556427466) (lf 132507192058063)) (node (node (lf 29139809902627) (lf 15435874309) (lf 29139809902627) (lf 29139809902627)) (lf 56630687899719) (lf 140202833862871) (lf 1153058409375531192)) (node (node (lf 4094042157) (lf 14362484822) (lf 4094042157) (lf 4094042157)) (lf 13758980293) (lf 131407277777095) (lf 141304224751841)))) (node (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 7449600047) (lf 10200973336) (lf 7449600047) (lf 7449600047)) (lf 16040730831) (lf 66528037642341)) (node (node (lf 46732801187861) (lf 3522881) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023577) (lf 128655746220096) (lf 66524816023577) (lf 66524816023577)) (lf 48934106505241) (lf 68727060930605)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 139653681234026) (lf 106115557171361) (lf 106115557171361)) (lf 68725718556749) (lf 62129856946225)) (node (node (lf 56628540203047) (lf 1105972) (lf 56628540203047) (lf 56628540203047)) (lf 99135754527527676485877828) (lf 53332555800609) (lf 69826438225983))) (node (node (node (lf 7379382255801213173892) (lf 3260687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62125695672361) (lf 11274731560) (lf 62125695672361) (lf 62125695672361)) (lf 101553310987325458780586000) (lf 132506789404873)) (node (node (lf 117658348609670) (lf 3244369) (lf 117658348609670) (lf 117658348609670)) (node (lf 12819194011) (lf 117661971955796) (lf 12819194011) (lf 12819194011)) (lf 136904298930391) (lf 139104396091597)) (node (node (lf 14966579355) (lf 3441023) (lf 14966579355) (lf 14966579355)) (lf 46734143692867) (lf 139103322218653) (lf 141303419347153)) (node (node (lf 92919941079177) (lf 15301927012) (lf 92919941079177) (lf 92919941079177)) (lf 7969930299079227113608) (lf 141302345474265) (lf 70927023841345))) (node (node (node (lf 385041) (lf 3391779) (lf 385041) (lf 385041)) (node (lf 8855301943827497287824) (lf 13422362676) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1531272257522401300) (lf 8855486620552901755048)) (node (node (lf 7969714099905612644488) (lf 3408225) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980091053) (lf 136353804124246) (lf 16980091053) (lf 16980091053)) (lf 9150593986187843141784) (lf 62129856897103)) (node (node (lf 123705863954585) (lf 13422362629) (lf 123705863954585) (lf 123705863954585)) (lf 125908377182403) (lf 53332690001951) (lf 843831)) (node (node (lf 25841543503907) (lf 11275477032) (lf 25841543503907) (lf 25841543503907)) (lf 129207314800843) (lf 130307766132933) (lf 70926084087873))) (node (node (node (lf 401425) (lf 3391797) (lf 401425) (lf 401425)) (node (lf 31339772813337) (lf 14630469686) (lf 31339772813337) (lf 31339772813337)) (lf 119311441649815) (lf 129758144315562)) (node (node (lf 2214830101) (lf 3441003) (lf 2214830101) (lf 2214830101)) (node (lf 140200686117039) (lf 138553498501216) (lf 140200686117039) (lf 140200686117039)) (lf 122060489179290) (lf 140203773485287)) (node (node (lf 29140078370853) (lf 16107044869) (lf 29140078370853) (lf 29140078370853)) (lf 118211393167559) (lf 122610245099727) (lf 1711438235534458972)) (node (node (lf 11879686315) (lf 15033573472) (lf 11879686315) (lf 11879686315)) (lf 14832771277) (lf 130857454854342) (lf 141303956250849))))) (node (node (node (node (node (lf 1597573) (lf 9482770504547611443392) (lf 1597573) (lf 1597573)) (node (lf 12685025453) (lf 15704342545) (lf 12685025453) (lf 12685025453)) (lf 8707854109071898132676) (lf 130857387475110)) (node (node (lf 1712273) (lf 3408183) (lf 1712273) (lf 1712273)) (node (lf 31339772715033) (lf 16107044918) (lf 31339772715033) (lf 31339772715033)) (lf 999917878962077846) (lf 62129722712141)) (node (node (lf 85837127663781805736280084) (lf 3342703) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 136354743648356) (lf 1581121) (lf 1581121)) (lf 53332555816989) (lf 140203773452495)) (node (node (lf 125905692598437) (lf 16912523388) (lf 125905692598437) (lf 125905692598437)) (lf 127008023044291) (lf 140202699579599) (lf 141304224653533))) (node (node (node (lf 1122439) (lf 3211529) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 117657945423896) (lf 11745452199) (lf 11745452199)) (lf 16040714439) (lf 57731139051561)) (node (node (lf 1237015) (lf 3424585) (lf 1237015) (lf 1237015)) (node (lf 105565532782744) (lf 116561655005256) (lf 105565532782744) (lf 105565532782744)) (lf 48933972287513) (lf 139104396091627)) (node (node (lf 6375612447) (lf 3219847) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595480224) (lf 139654620758136) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 139103322218715) (lf 111225898279995991998988336)) (node (node (lf 126455515504774) (lf 13422362631) (lf 126455515504774) (lf 126455515504774)) (lf 114912455614661) (lf 106389051217826615441096736) (lf 140203773386943))) (node (node (node (lf 9887797121271134814212) (lf 3408153) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318524526761) (lf 119858042454056) (lf 97318524526761) (lf 97318524526761)) (lf 132506252353741) (lf 136905372803301)) (node (node (lf 84628054252200188107210760) (lf 3490133) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738221977629) (lf 128657088397396) (lf 35738221977629) (lf 35738221977629)) (lf 123709622493385) (lf 9298240007368016167084)) (node (node (lf 1318945) (lf 1187973) (lf 1318945) (lf 1318945)) (lf 55530505183301) (lf 9298167940976811344028) (lf 9445818464107209818288)) (node (node (lf 128104447402121) (lf 16107044871) (lf 128104447402121) (lf 128104447402121)) (lf 1663051) (lf 9445746397716005126304) (lf 70927023743041))) (node (node (node (lf 1695889) (lf 3408169) (lf 1695889) (lf 1695889)) (node (lf 33538661720085) (lf 15301640244) (lf 33538661720085) (lf 33538661720085)) (lf 119311307415701) (lf 1630363545496281162)) (node (node (lf 1269787) (lf 3539297) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 126458467762266) (lf 1564735) (lf 1564735)) (lf 1558297154291458074) (lf 69826438324271)) (node (node (lf 8265006124671624773776) (lf 14362386518) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7822338331541218279556) (lf 52232909938719) (lf 141303956185273)) (node (node (lf 11745468587) (lf 12885426193) (lf 11745468587) (lf 11745468587)) (lf 5436448843) (lf 1062977070777794724) (lf 141304358969585)))) (node (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 15906349229) (lf 16643981329) (lf 15906349229) (lf 15906349229)) (lf 6375989323) (lf 57731273498697)) (node (node (lf 29138736029715) (lf 3277119) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737953542169) (lf 109964048269376) (lf 35737953542169) (lf 35737953542169)) (lf 48934106603593) (lf 59930565189677)) (node (node (lf 14832345243) (lf 3482023) (lf 14832345243) (lf 14832345243)) (node (lf 96718788228421268019740704) (lf 131956831289446) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 68725718605901) (lf 8855513644349823500462)) (node (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 8486466157489772093574) (lf 9371954918371161194654) (lf 140754468831420))) (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 126454038577176) (lf 16040452263) (lf 16040452263)) (lf 53331750412365) (lf 66527500509225)) (node (node (lf 47830836387863) (lf 3162443) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 125357748158536) (lf 1564861) (lf 1564861)) (lf 66526963769369) (lf 130307900350669)) (node (node (lf 6375858207) (lf 3441021) (lf 6375858207) (lf 6375858207)) (lf 4765294659) (lf 121510733455517) (lf 141303419363565)) (node (node (lf 57727649128485) (lf 14362001415) (lf 57727649128485) (lf 57727649128485)) (lf 128107668906183) (lf 106390194929469984315408416) (lf 1153061708313116862))) (node (node (node (lf 1286277) (lf 3522841) (lf 1286277) (lf 1286277)) (node (lf 106114751766697) (lf 128654135607336) (lf 106114751766697) (lf 106114751766697)) (lf 8855446076609906966672) (lf 128108474212521)) (node (node (lf 101715094462601) (lf 3440987) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570810925) (lf 139652204838996) (lf 68723570810925) (lf 68723570810925)) (lf 119311307448473) (lf 9298240007367613317292)) (node (node (lf 53328528777241) (lf 11275378728) (lf 53328528777241) (lf 53328528777241)) (lf 97926681079912863791333380) (lf 1826911) (lf 991335)) (node (node (lf 6789194545579406164104) (lf 16912449543) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12175256455500821782594) (lf 57731139018789) (lf 70926889590849))) (node (node (node (lf 1433759) (lf 3522857) (lf 1433759) (lf 1433759)) (node (lf 1387139475112755220) (lf 16643981364) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 120960776315028) (lf 131407546245323)) (node (node (lf 14698127515) (lf 3457381) (lf 14698127515) (lf 14698127515)) (node (lf 69823350956079) (lf 138553095848026) (lf 69823350956079) (lf 69823350956079)) (lf 122610379350171) (lf 132507192090831)) (node (node (lf 2886000675) (lf 15033475168) (lf 2886000675) (lf 2886000675)) (lf 8412670172896167501956) (lf 140202833862875) (lf 140754200363192)) (node (node (lf 3288703019) (lf 14227767313) (lf 3288703019) (lf 3288703019)) (lf 6241787981) (lf 7449944167) (lf 141304358904001)))) (node (node (node (node (lf 1122437) (lf 3326211) (lf 1122437) (lf 1122437)) (node (lf 4228259887) (lf 17046683665) (lf 4228259887) (lf 4228259887)) (lf 14027448523) (lf 62129454243881)) (node (node (lf 29139004497941) (lf 3440961) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 123158187999296) (lf 66524279119897) (lf 66524279119897)) (lf 66526963769431) (lf 62129722662989)) (node (node (lf 12684861589) (lf 3375481) (lf 12684861589) (lf 12684861589)) (node (lf 106115691389089) (lf 131957099724906) (lf 106115691389089) (lf 106115691389089)) (lf 53332555767837) (lf 1974385)) (node (node (lf 56628003282983) (lf 11274616839) (lf 56628003282983) (lf 56628003282983)) (lf 48933166948361) (lf 53332690051153) (lf 2089087))) (node (node (node (lf 79791760605864921497911300) (lf 3162383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695688749) (lf 138548666662936) (lf 62125695688749) (lf 62125695688749)) (lf 62127843418185) (lf 128108608659657)) (node (node (lf 86871620378758) (lf 3490125) (lf 86871620378758) (lf 86871620378758)) (node (lf 12684976283) (lf 136352864600136) (lf 12684976283) (lf 12684976283)) (lf 136903762043093) (lf 139104396091621)) (node (node (lf 14966595743) (lf 3359103) (lf 14966595743) (lf 14966595743)) (lf 13624729795) (lf 139103322218709) (lf 132507192074449)) (node (node (lf 89464347826477860678565896) (lf 15033171975) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 119310502109321) (lf 123710025179297) (lf 70927023841401))) (node (node (node (lf 1679533) (lf 3490077) (lf 1679533) (lf 1679533)) (node (lf 7084346957107568115856) (lf 139649252048936) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 48933972254741) (lf 136904835670185)) (node (node (lf 101715094446217) (lf 3318163) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 126458199326806) (lf 12953559213) (lf 12953559213)) (lf 136904298930329) (lf 62129856929871)) (node (node (lf 87046200935750735069642768) (lf 1089590) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 125907571876035) (lf 53332690034719) (lf 1040471)) (node (node (lf 8560118009301034123400) (lf 10200743953) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 129207314784459) (lf 1603338648727093284) (lf 70926621089889))) (node (node (node (lf 1187857) (lf 3457325) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 13422362678) (lf 1515577) (lf 1515577)) (lf 1761367) (lf 130857723322570)) (node (node (lf 2214830107) (lf 3178857) (lf 2214830107) (lf 2214830107)) (node (lf 12953575599) (lf 128657893703776) (lf 12953575599) (lf 12953575599)) (lf 999920078253801626) (lf 132507192058031)) (node (node (lf 55528088969251) (lf 15436128358) (lf 55528088969251) (lf 55528088969251)) (lf 113812943986883) (lf 123710025162911) (lf 1153058409375531192)) (node (node (lf 4094009381) (lf 14630469649) (lf 4094009381) (lf 4094009381)) (lf 14832738507) (lf 131407277777063) (lf 141304224751809)))) (node (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 10200989720) (lf 11879702699) (lf 11879702699)) (lf 13893198023) (lf 62129454227529)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288604825) (lf 131954281152576) (lf 106115288604825) (lf 106115288604825)) (lf 53332287332425) (lf 68726792429645)) (node (node (lf 1302559) (lf 3473785) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 136355548954736) (lf 141300197630113) (lf 141300197630113)) (lf 68725718556701) (lf 62129856716849)) (node (node (lf 88858040197222780681601030) (lf 442375) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 99135164195684672269221896) (lf 70925010313297) (lf 14093889002892771967038))) (node (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62126769446957) (lf 105564391079976) (lf 62126769446957) (lf 62126769446957)) (lf 101553901283135817486237712) (lf 132506789404841)) (node (node (lf 1253401) (lf 3375445) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 119860995244116) (lf 1400987) (lf 1400987)) (lf 123709622509721) (lf 139104396091565)) (node (node (lf 12819095703) (lf 1105925) (lf 12819095703) (lf 12819095703)) (lf 55530236715075) (lf 139103053717709) (lf 141303419314353)) (node (node (lf 128104447402149) (lf 15435874311) (lf 128104447402149) (lf 128104447402149)) (lf 8560226109437932765320) (lf 123709622460577) (lf 70927023808625))) (node (node (node (lf 647185) (lf 3424547) (lf 647185) (lf 647185)) (node (lf 8855301943827363070096) (lf 14227767348) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1531274456545656852) (lf 9150666052579047833768)) (node (node (lf 7969822190145161576596) (lf 3440993) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091037) (lf 138552827412566) (lf 16980091037) (lf 16980091037)) (lf 9150593986187708924056) (lf 62129856897071)) (node (node (lf 123708011454623) (lf 13422862408) (lf 123708011454623) (lf 123708011454623)) (lf 117111747322053) (lf 69825498701903) (lf 712759)) (node (node (lf 58827026571307) (lf 426001) (lf 58827026571307) (lf 58827026571307)) (lf 129207314768067) (lf 128108474179749) (lf 141304359002361))) (node (node (node (lf 663569) (lf 3424565) (lf 663569) (lf 663569)) (node (lf 66524279136309) (lf 15033172022) (lf 66524279136309) (lf 66524279136309)) (lf 122609976533143) (lf 130857655943338)) (node (node (lf 6241394717) (lf 3457387) (lf 6241394717) (lf 6241394717)) (node (lf 140200686117023) (lf 139653010145376) (lf 140200686117023) (lf 140200686117023)) (lf 1810525) (lf 131407411994831)) (node (node (lf 55528357437477) (lf 16107217008) (lf 55528357437477) (lf 55528357437477)) (lf 127007486189767) (lf 140202699612375) (lf 1711438235534458940)) (node (node (lf 11611234469) (lf 15301640209) (lf 11611234469) (lf 11611234469)) (lf 15906513101) (lf 130857454854310) (lf 141303956250817))))))
set_option maxRecDepth 524288 in
private def p2314775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a5c7c3710c0d2596105805892bb231c2ec882111e12566262877292a31bb45ba494d8bc61e1c235488f833206ca435c241036d210641e8905111d03064aa80c10ea6260240cc06110322102060cbad01810e7e21d85ac8183259460380a7073e030443589590982257425e896d04ee0054007876f0c122544149894d0ca619344be8971087630b460a83a492b309dc3b8486b971e12f425b84c112da25844ae8bd110d625625e8c7b5002a00443fb87ff130a25f428a843b176730742304ba3918224b446e4b8f8f6a0054008886b12b220043fb87ff12da26144be8b8f12c2145423088c1103623745f085a8971f09dc00a800f171612142a7877306e218245c7895d08760e842d68c1b114d2e3e32b894d050e2552435c28312a90e7e4b28c07014e0054008800f180221ac25e84b712da25841cf82e7171e25640a98c3901922f444c4439f8982257425b8961097a25b41cf8959171f00540088c3f09fe14544c2859f85b61e421cfc0150022003c0a98b8f01921f24423884b1312206c40f88c111521184280859f12d20e7c2bf8bb290d730044b28c07014e21ac40f888117452f46423881b118211842808bd112d12e3e00a8011001e054c06488471092206c40e88c1112e118418684ff0a2a0b0c3c8898490d71db4304848506e20054007886b11520e844ae8bff171e255261bc333071930064b28c07014e0054008800f0f6a300461b84bd096e13044b6896112ba30ec4ac87f70ffe261461e897c98770054008800f02a60324423881b1182118428a89850fbe30e44c44c3792ca301c0538015002230ec4ac88010fee25b44c28c3712c2145461fc461118e20844418ba2986f1ffc4be87eb131220044b687b5002a003c5c584850a9e0dc461b895d08760e7c453881d11be169427f846b0666003261dc7b512ca301c05380150022003c61d89890fd21f7c4b6898502a6032442388491036207446088df187e2e2c4b0851508c130fe2a7857f0b5214144b44c3b9872300660089590fd630ec4c44c3d8a2a10ec23088c11036229446e839f0b4a153c5d94c018f6a301c008800f187626243f487df12da26140a98c01019130de61b848498771d644aa4c37870230da603cbad180d24fe35c8058801b24fc006800a98730bb44aa486f904621ba61bc75512e9301e6038954986b24744344c0792ca029c3ac8989180e1d744ba4c3398561e02618cbc5171930be1c08484985b005400985d698230d8c2f146bd8d7a3042615cb3310fd30a659988c2984f304c4334c258b0e308e38387a898430e042fe4c1f845a01d260ec8c30b5e306e40e88de983318ec3b64c17981e22525ffc013001e182432b8bfe981f24b443e4b8f89822e3a603c48b181e122c5ef848512da0e046034c15914a304e49688ea98231afc02c484d91ca2132607c9610946129c4b6895d0aea302a606c6510ed9302e1c08486971f2e3c3b64c07895a25725c7c18f171e301a48dc81d1235214649288509813246c48e8896980f25d432b81991299301627f82c30f21300e2ba87ac9803212440e8897061a0b244a84853924e214a5ffc1b312992ff640f886a97f715f41ee84fc97f31b0c02c4bf78fd62fd63218bf385421dba5f8c6f30f552fbe48c8bed925a24aa5f5c4bd17d320043b64be7896e1dca5f2c4b70ee12f8e25b876c97bb12f45ee4be18a9e120a5efc4b317bb15d42414bdb8b0212225ecc6d10bfd2f5e1ef84fc97ab148c27c4885904622125e9c4bd17212f462bf87ac979f1bcc3d44bcd85c201625e5c92d10fa09ba5e4c821118d2f1e3fb8770978b11745e1c8ef121e23125e0c26f177f231c5dec8e511052eee4528bb9925a23025dbcb5911012ed61ae846a97670dc42444937927224da5d8c91b123a242a5d7c57f0911219648a8864975b02c44aa4bab8fca1e325d4c381172d2e9e1b183c4974b22ac4364ba3802600441378950974318d43b648ab904222aa5cfc6ad0f1d2e76266876c97370e043014b9986e2180a5cbc4b509092e563798748972718ec5c8c7fd0ed92e3e1c086410c052e361a485d696db0fdc5b64b8b896e120a10ac21503c92e26457892511412e1e2f485e508061aec02c4b858bd21794201836696ef109c5bb4b838e12109c03a4b818d0619a25bfc6eb0cfd2df6345866696f71a2c5b9866716f324a447cc93911f12dde118807496eb1f9c3d44b7385921ef43bf4b718da62bd25b7c2b509f52db61fc878c96d70ad427c4b6983ce0b025b3c303060201d25b2c6f90fc21ea25b1ca2b0136299259bcb3700092d8613581730bd52d7e18185890f652d76159879296b702341374b59903e23ba5abc5eb0bc619340c44b4b800a060c5a54b558a6201625a9c2df168d2d463ef87ac907320e4416c04710232044416480b901600125a7c3df0cf92d360028b4b808e202c492882a96931f7c3d54b478d6a1acc02c4b458b0613d25a1c69516830b243bf4b3f8702120259ec34915592cee1bb8b3987b20ce259bc061101e249c41c4b3590720182599c81d125d126e19a867685230a4453a4497892e2b4c2558aa8892f125c24d8aac96632cac597ca75165b0a4452c4b2b84fe0a1452d46138c262c1c588860b163d184e5958b010c262c12595c60d0c3a2c3a248cb2b09222af424b8ac0892312842488ad296572b2c56e848d15f5) (ReplayFast.packedGroup 6 0x19a2678c3df169e0afc27e4cef86ba33b62f185f5067133ae02580490f12279417287eb19d31d4c5084ce794121bb43a34ce5810a020c6344397872e3252671c35d001533860318991019a02da66ec935110a09aa66bc7130ced0e5e1cb8c9a999b16a43c08caf97da23721cbcccd09fe013402485750afe152466b89e50ea61d745088a050fbe12dc1cb876d11d7190c4ee487d8fae10ec25585a490d30b0c340878e872f1f7c25b876d0c121dc413b8a0d0aea27f42a78049128e331431a89ed140210ec1cb89e9054627844ec8181095a00c4434887d103622941d2833b014211c2434c08501060134025894704d609bc161808d0f1e0c9c23886c90f4e0da419a8cae903f0234669439793da10ec50087df0eda18243ee824119ba2424485890d1036207440f887d11d621a447085a5048228044f6876d0c121dc413b89e1030209ac0db82c3072e1e3c34085da99bb1f7c39587290d021a0c3688cdc904320844714cdf85ce336c3914cdd8562282266dc6d10f5533665ca8a1099af012402685750afe15243f08ccd172a284425b876d0c76183266ac6f30c19334e19d847099a306042ea4ccf85f61eaa666c04d0092325464d85750afe1512665c63b0e91332631a8712998f1a042e94cc5810e0204661c3810c8213041e14cc189821dca65fc4a3197b054c2d44cbb813609ba65cc49f196f10ec2d24cb58eaa2812444c91d111123d648e88f4996706041358bb7171932c613784570bad32be3d582b90cfd208664b8821122132b60258947031132ae46e85a8995309040da42b18f561e3c1588678994f021c04286ed0d4e1d1a650c2410e45319e3e8877c98630d2422c495d8f1a2852477c757143122760488a090916023444e89d912ba285465089f1186213644f6834908ba231440f88ef0bb22e343418609141a1fcc6334c319422024444e89d9194227c4046848b194a27d426189ed0c460d246184ca58ea22842651c2c30f252576345895d13e2328626884b9142231b63a889f492bb122c4ae8a11194227f426a8c6d13d9328624587cd0a2a1df44978b33903a230c22d495d89162ccc26c89fd13da14541a4895d08b5327e2938790873f054c1cf4c9d8fc21e3a644c7e10f1931b663683491789227605f8c849047208c44e4c858092251c0504c6985f60ca2599c48b09a613244f689f106922f142ec46cd88761f443954091972a28440b98085010202444f489e10302277415081d90c861836502875d13c911e659988ec812332145ca8a110c1a206c48488a5108e05cc50486cd141a1a0c0488c890916021404081d9054a27944f089d90ebe27d425b8c8718d227c2048c68308f227b404889dd0c8628143ad86d313ea12f44fe87dd02ef10ec390409182fe05dc0484479898219044fa83738eb62812048c2410916325c4fe84bd0992135c4fa89f113b20d2401883a1074a0dcc23c843701220a640624c978fba10ec39546cd972a2844366865319111b362e689e50eba1d6450286cd143132165ca8a110b9a182464b8a0d190a27d426089ed0c1e28143668c9b943232663ac89e4992f187c4f684c1192b02644fa4c93850a2792648c1ab0615323e1a385d286e70cfc1b983a0991b13fc19d847299171a2c3bf468d8d1a0d2c2e9460d8c1a32264ee818113c1319e04380850d021a0c63340998ebe2792048c98d128601dc0488099169932163ab875b1432281431d86cc91831f7c3c6460d82e6282404280810c1a28145ca8a110c86076415289e513c227646428a0d0d062304643875f13e9321e26084b713da0d244f848c191d6230424585d30c3e27b42668c7b13e132162e686cd19071d6450c4c818da217f2493c6830c3a174a407c927101d20e641c8060972b1d4c4f246cd810e0214026804b0de62e54366874498ff07dc0f9831098e71d3450c460d94121834506868318e531d616d878e98e7182c47581730ba631e42f68c7313da0d2463b89f098e7021404080651322195c639460d82e6183463a876918f131f60a582eb061d31d6042808103b21d9463c460d9182021c042860d18ea1a043a5865318f11836245860d0c1e173c50889ed099a13644f089f113b231ee04d845c98eb23ac2e9817318ea27b41a489f118ee31e63a78a1098ef12dc3ad89f498eb17b4042808100ca264432a8c73834e074a5cac087010a1f845ca4c718a021162415c82b008d31be04d845a98db188c635c3490ba531a604d880d978a174a405c80d1015319e3a58a0c98cb0bec1934c6385921f3c3c04c61813609b262fc34918bb174c62dcbc308b131660c08c59176e175262cc09b03020a4c13748af924a22ba62bc33507ea0db262ac7910f1e150435e4bcd85c62f32629c3ff07f6178a628cb6d07c12f861c48be0989f101402c853d0d993136200836698970e1c2fe86030dee068a624c40106d9307660e8c47148218845574c478c5a187c5254c458dee1d22621c083010e27d44fe84bd0b91310655d86271615307660e8b04987f182400d801d12be189c2f48972987b0b8c3c84c3b8f1a1e3c1708b5498730a4c01880c8985b2b8425b8ace983b2ad43138a509837306c55886271499306e307861114812d562998b548f630bf437d87b0980f0dfc2fe4c01897212125ffc013002209ba454c90f11512f8637a85fc97a31a042f14bad870e)) (q (ReplayFast.packedGroup 6 0xe8c1d2832f06a1366e28d82d10f012d9e53c8b671b35372e04b82d104d9372634087929067011c46b88329b8f1a143bf4dc58a0a2afa2dfc5bf0e95370e3a183ff0e912436486890f11c1370609b832896cf29e45b38dbf8ebe2af26ddc6530edd2d9e53c8db91b760a844d689f116ce36f626287709b0336043904dbb94f21fac6dcc759159d36de5e887209b6b19343b94db38ad61202420c84100c1203e40780049b63090c408c047102221ea6d7c1a10c0536b608580a29b5700e406d4da98da2369e1b885fc9b4b14143be4da386f617f26d0c4d90ee5367e37e87b29b3b1b443d94d9b8ea62b2a6ccc1ed05812d9e3d587ad085216242ba8b6704960c8c19482d902c9365e0f482c09b2b0de42424d938cae1dca6c8c54f0901363e2bf87b29b1b195c6604d8b826204240b24d898c9a1dba6c3c6570ee936161ed83389b071c8c6c0c77f127f2fb448446c78d7624fa362c6c500ae1b1a6bfc27f14f135f63108ca09af735e43ac875f15c135e653d8d778eae2a326bac7510ea629ea6b9cb150eae2b5a6b8c05500a61b226b7c4f5041e04345b680589adb04fc0a18b8a9ad7150429f8058839714ec29e80588393072c0e483c49ad310ec36986150d0a1c826b3c48d08b12e165c28d61803a17a26afc3ff089531763ea8d128c0b127c62e45d99abe35842ec87e70de6206c60c863b0f56162423d8605183f00ac60f4d5f9ac21f9c2ec8d5f1acb1bec6b1c3010f55357e6af8b669ac3161c5b24d5f93821d744d04d5d803200742384d09893e30c2653c4c11819321e25b846e8bb31f9c23b83130f220b0c64486811a12280465382db13d227846ae872d0ede1db413b84b7098a321c04889f113b2176404d88f3110a09b26aecd091402021c04287e70e92182432989e513ba09e46ad4b6780ea2d9c2c487ac9ab706046aa8cd09ab3273403a4d57984e06ca41bc925106d35565db826a9aa70cd41f14d5195da13345554d4f8032045c35e4d4d8de628326a5c7b30f520bec4044d4982fa0b141354d4788b22f0c2eb4d45857613f26a1c60b06920e745dd84589a831f7c3d44d3f8fce1db269ec68b0ef934ee120872a99df021c040837106ea33ba69cc60b0ba523b648e833b11da174a5d3c4cd174d34de34a83491a6b1df4699cc2908b1230e48e88c29a631c84495c92b121134a63f38c9a99c71f4430f877d08f2175263cc91d11d9264604c8313872e018c4c889f5172a284469484c518f20c4c1cb89e51a5e13f415d8ce3190534be4a38991066e002a424c91d109134ae3f587709a5327941cb89f50902251c4c8800b070e34563ae8a049a1b1ffc60c4cf7854e1dca453c91d114d33ae25a8b3e99c70e5c6754cd5870e31e605b848898db1bf43d44c438d2a31aa5d6c29f064124ae496892a8a971f9467e4313872e021c0418049009a310c18985450a96343468a8cf714310c4e1898a1118da0e5c62189471322120463c8bad140931e61898c78979f0604137481b8fc22f3a189cce30a6e27f440d8c43072e34a464c8a190f5233543d487ad0ee21db43068a0d0da218241738a010096013432086fd13da2824364843b0d061e3c161831313d21f7469587211a5b345c44c4d2b84ee0c3418581530482276415289dc996f125465b4d2999c6349e3ef8c9a9a4b021c04286810d161d143758a0899c70e5c0438c430106012402685490b922e5450887e919352fbe5f787629037310c6718049009a206c2a44d23870e34864a389910015347e31a85fe9037326c1cb80870106206c2e44d1d89621d8a68dc7510eae28443f48a18974f192c5d3492b92561df2689c2c90f01338e6718cd8974f021c0408ba699c7338c1cb8d130c6a281468d87a91a31346e3ef8d198eaa286268bc90f121934563fa85c89a27338c621804b128e1dcc3b687df0f0e286465a85ff0bca06ec0c44cff88760e72671cc43072e019402489471322019c0268cff172a28446898d150e2618d42f1876d0fea338c2a24d158fbe1e3c15787ac9a27019403387870d5a2e843874d118c6e3042687c9471322338a686c7e30b9133fe67f86ed0dd6342e65a8a189a131adc04380850fe6341e323874a99ff1adc043808519fe18cc379874b14321fcc67b4cff8d6e021c042806500ce281438a87e10e96191c63c4c43872e33fc2ca85bd0132310c66c4bbd88b6231e4638bbd04d9341631c85e2907720ec0304d0381f203aa680c6330bc533fe024804d0a8a2e5450884b7192933f617d87ac99f70bec4f44cf98e9e281267bc74d142133ae67587ac91c72394471481b93ca0134024881b19ee152240dc9e5103633de3f48ce8903b1a143be481b942a33ac4f282fb13d20b9c3da839709fe26440268049128e27f42a6800b0576278427e82c904f20cd43c0892b125e206c40e889510fe0c341368153011a276423884d119d133be1de89ec99d71ed41cb806700ca0134025804919d633643ef87e70fd61fa450a8a0d0f6627a42a4854d19ee1b2c3878a090d0a13fc03289910096251c00589e503da278413c82c1059213c43c2892f103a21fc476826d04d602346778a01012211c419d83550ba6187c4f64cf7942a0e5c27f8991009a012c4a3800b13ca33c44f082790d021b3c164835d0f6a1e14497881d10fe09b4135808d02e611c43b285e899eb1a0c2ea4cf396f2) (q (ReplayFast.packedGroup 6 0x17a42f1820d031139ae629844a98a31ab46288d6b0f1939a658b843b15653146361878f041608042f586790cfa0d742118c509ccf18d43238e5708762c3a732cba308b1398e19d8e6182e617a272fc6ad0f1a1e3c2f184011cbb046c2a24e5b9cb62b042478aac9cb7123424a8aa69cb3191c2f24e578c6a192c558477785461dda72ac6350bf9394e1ae83389ca308e43944e4f8c761dba726c4d10245392e4c58a19163a390c5524e4988760e8a723c6410ed9391603f807b0b59390e17185410a7e2d1c720cbcd0f1d38fe5798ad50aa22b924fcc9f90012224a002c34f000a228a091c2a30ee1022e091808b01ee03aa171c78d0f220b8c5a34e3d96da0ce420184010f1938ee0aa881710b538e6289834b08b138de531855114c10a2671b8289052a296271bca3b04fe28f271ace351c6e2b8c2b28ad29c6f15542ad8ad09c6b2bfc570855115e138ce2388333090938c657d850515d938be2c38589001138b620d8425078538ae21c8433107138a64728e278ea62452712ca850d162a02711caff0a0a2bc2710c13702c9387e31e85fc9c3b109421083389c3701a4036858c9c3300b401484849c2f054c2d54e15946634ec50d4e1395ee14145744e1180e21094707c0b7090938367038e0b963a1a2c5854e098da6199a703c5d31615227644e8a009c0b1a2c2e94e038ba622ca4e0c9c1162e1a2c5824d6180363582700c43b00620e8a6ffcb151bfb1d745464d5b8b1610a42c8806f02821c4c2fa84848b1f01bc2c9458b8b1e01c42c54b7180da01a42c940bb828202ea5a1cb4316e212ac2588a2a96e32ab42578a2296872bec51a84ad156d27561af83bc93a3050405e49cd96e22bda4e4c6210c562c1a01fc081007d27164e28a3d0506286a4e2c2990502287a4e0c6850d2a2c0a4dec4990b5126e64da854908d526d6238811908d526c60fe8678935b0cd41ac89a4935300b40158606934b19dc4b586ce9343182c526499d899a26663208772932b0a344c7c18104d5261e1ef8338930713344bdc64b0ee525ae33b82030cfd25160a98299062107fe0ff8188928318446ad49398fa62d0a005c97f001524b64b3892c924b258c492491d92b6247248ac9571229243e4c3890e920b25bc48248e59306239246bc98b11ad234e4bd88d2919b257c46648cb92a6232a45bc94b116d22d64bb88b4916725cc459489f929e227a449c96b112501d64a3807490ef251443b4027802e009a01fc017007d00ee00b803a807b005c01e403580f200d2019c079006500de03c8036806b007c01a4033803e00ca01bc01f006d01d64a080748013002403a400b9392002a496c9b1001524964d6800a923b269400549159342002a487c9d1001524164dc800a91cb273400548d793aa002a469c9c5001523364d4800a9197267400548b7932a002a45ac9c1001522ce4de800a913f26640054893936a002a43bc98f001501ae035800a80d301a4005402d805a002a015c02b0015009e013800a80db01b400540298052002a023c893008d0016449800480c3235c0304831920a20c240bc905102d20564828814902724544094861922a2182414c915105121c64928870906b247441a4171925a05c243ac92d1199217e49c88ca909f227c427485791ca215a083c8e5020d217647288d287e7243c1f941fb921e07ea1f9c8b507e5215e45b83f2907f22cc1f941fb90ee07ea41ec87503f505c642e8170906b217c0b8410790ae041a030c83f00c120c641e8060808f20d4023482f905e011a40bc831008d001640b8004902b2054002481390260012659c6271965338e34a8ce298bf183c62f4c4b8012312a621c615188533560048cd49ad31f446b442b18fbe0ac26fdc61119a11ec63f787b0970700b45c140b3804202ca122c07d0489055603d815482af01ec0ab424380fa090a0c2c0130309067e011819e869f00541a7434d802a0d3221ec07f087900d600780348067003c019443f80fe10fa01bc00f006d37e63258cc09abf1fdc63a4c4d810e357a61bc02d186d312600e8c4c88a700746244451810e11421c5c02d07150e3e016838e871b00b41c6436b803a0daa01fc027007d113e04384528897021c225444d810e113a12fc0870899028600c80a0814700640514259810a096212bc08504ad0976042825c842b021412f41638106058a0b4c08302d100ee013803a82d7020c0b5403d804e00f20f7c1ef04290596041816496ef00b45bb40b7805202da05dc029017502e601480b8834700ac0d140bd805202f21b3c01d06cd029600c80a484b7021412d41678106059a0d2c02b0349069e01581a686db00741b64369803a0da21b7c01d06dd063600d818c8317006c0c54189803606226c5c0831b1536b600c8dac9aa70fd46a94c57803a315a6fbc153051e0c326fac11b0a9a015c1724df38712181a6ddc2a11b7537c6214841b0e9137be3a1841d0e9535fe6bf8a5e9bdb0f7427a4db987ba1bfc33b4b6796ce29e417d8db89bd70df42404de983d219f26f3c3330c0523fe48788fe9bcb06f41df4b99831e2e626f1c18703b1378653c8ddf8eba2b126eec2a11b11376e135887f923a21fa47dc92d11f53766567875914f1375e357867707ea178a6eac6a90d5601626e9cb470f1d20de41b80609ba3080c0f64dcf8ade1eb26e6c54f0f590d4637687aa865f) (ReplayFast.packedGroup 6 0x7430489671aba258c003848b09821d9426284bd12be22dc4b7809b0a2a3ed44b986350c8e22d4005843b00ea2ccc48540758fa2001c00d805112ce357478086811f161c8448e86d10db6262c3d487ab0b12161c17e80749f6b001c1a48461118a23245ac888504de06044a786530c86002c62188b491ab235413b801d12ce001c3b88fbd1296255c13c827b123a253c7b18fb49f7b001c1478293123a253c3f58fb58c863eba46ac967000e235200ec967000e007413b877311ab13147d688b6803b259c00e8017000e235426083c107023ea67d488b49f671d7448a48d59ac225cc4b38d5d12c6257c1a48fb31102220c5ac8bc91f6a23544a78fbb0ee6122c25e84610a2a25ba7ddc9671aba258c00382a5116e129c23084ff0a161454449896f0ad613e425e8f5f090523566b0897312ce35744b1895f0692001c0d48181187e3a2c46a86810d2a1a2c4bb897f11a63ee637586790bfe3ede11381a29f6b257c6b0897312ce35744b180070136252c262877305460a944ad889f059232ca7d9cd6112e6259c6ae8963000e3ecc04d894b098a1dcc15182a512b6227c164898e9f6735844b989671aba258c1a48017000e006c136826f0592060448e894f17d60a840ec896f046a095428a849f0016118434a861f118a345c3664fb18c763e42764cec904dd3ebe4c5875511693eb613e89149f57391c7c84fa98eba255a7d3c75f12293e962468fa382a631bc5d185a89f430d247cfc1811a8d3e7611582c09f371bf43d54f998fd624727cbc1531f2b0b242d78caf0f093e4e17d87eb0f593e463ad88b49f1f1a540054f8b803a006c2f48f8b0c8e25fa7c6c0070ca6194444f8cb312bd2d361a5834316993e2e00e800700a2006c78085e90c961a04304864d12be1b34120889e9f131fdc2cf4f8782ce04c47c184f89f0b108427d496792ce1d7c4ab4d5d896e35727c1c13702cd3e063ee8cb69eff060c2ea4f7d8d621abc02c49658f1e1e342f2811b12c93dee16e82df1ad60164201878c9ef314b43c8878d05ba0b7c20180589eef124c63d4f7581de13ea7b9c08d08dd3dc6249809b118e11727b7c2410c561ca27b6c2c9051a06046ed4f6b9afa0b366098908829b0b340a68310863b14dc3c68791041e3dac02c83ff0b82172c18e813702c53dae08b8f2e869b0fa41a64b4b82f62d2a7b4c2cf0d421dfa7aec0251eb93d9e25b84809ebb20b47ae4f658b0e1c1c3d94f638fd636f27b0c7f118053d7e09c80b69ebb104c0978b34811f023c1364f5b801200a27acc16101c93d5e37585fe9eab12142128c369ea7109c61b4d0186ca34027a8c07f00f20e944f54f4f84a61d1a7a6c61d14953d2e4008e4c9e931a543904f479252217c2724c61851e31827a2c3ab1e870ccc1b44f418a4611ba79fc6211e753cf619b841f07153cee0c08cf49e73134c75142e185c614f41704f37803e008c4dd818103653cd603f807d0e513cce04180870626171a5fcc6c117f13cc6757818113fd3cae7958083010e0e5c2e54f2f8a6e11ba796c9090e410b861718dd305c2072a795c083010e1722794c34b0d2e3a2a793c6830ba53c9626385231d8d3c8e31d87729df310ec2568e7b086a16b428d8ef89e431a743bf4f1f8676359a651c4ff19453c7614c8153061d3c6e19a83f506d13c6677084729e2f32bc2d54f15995e16ba789c64b06c617a2788c829105d3c3e1888f0d9046239a093c5a5024e16ba785c08d08e53c2625a846a9e0f12e423748318a5a11ba0abc83102ad3c1626c897a9e0710ec5204f018bca17ac32583669dff30ac1364efd847a1a743914e2b80fe38aa77dc6411841266626c8998967f130459f4ef9829220e277bc41908993bd62668ec69de7321c77084f89dcf3b9c27a4ef18bd63bbe0ff867c81ff125421d8cb701fe16b2776c4370d0e1c82775c03107413ba677084fa9dcf04f427d4ee582aa20c6418885a9dc70cec7484ee18216028276fc10b08e53926012801f1c92269a76ec63718413b6e35687929db30dc41d14ed78d5a17aa76ac9e10012232a6e2c5151b89235630885d68a43148440b88d49da724cc47185a8886b146421a4ed1886216b2767c08d190d3b3625b84d1144d0306008800f01820312765c3630bcd3b26441884d01893b1e1b1846a9d8b05d45a64ec3812a116a75dc8371d762cd2760ca6b0daa29b275fc7910f1e1b0c5aa4ebd8c7a308275dc82b1d5a203a75ccaf90daa2bda61cce851cf11686441884d17922204454809b094600c41a48c31187216841d24eb7867617a275ace55070e2e12759c867036130f661e8b4718753ac626c8ea2985f130c6174eaf80f201f40db4ead86821162755c3490bb53aa62608e469d4f2c1436a8b029d4b0d242304ea38c961db2750c4c5129530f62998c3c9d3f026c74ec967129636f61518dbc9d3713647234c17813637dc60b826c9d3302741364e97826e0c9a74ac00900553a4e35885ea9d2300c41d24e8f8c661792746c69708721c82745c1810bb535be3c8878d1ade13e2744c4211aa53a1e37585fc9d0b145c289882c9d072edc1374e8181362f0473c4e7f953218d454d4e7d893e2a3a73dc43b095a169273cc4a318dd39de21d86d50e4139d650189bf107139ce6098c0f0bae207c1374e71811a11c20cbc19703262cda21ac4350b4939be0b985e49cdb)))) (q (q (ReplayFast.packedGroup 6 0x14b444984ff001600a401680270aa23fac4668465099a0f0c32b889f0482037445b815309320a642d488e710460c4478e82c31fc61e3c3ef88d69c83001c3fb8e409fd7001c7f2852d112614dc482855109fe3224005802b005a348421d8cb711c2345c3ad88b50c06181c30486350c861b4439487211166227c341824111a624743fb8e429fcb001c6448029005a1e343c982db1c521f7c3fa88d71fca12243ab892c9fd30fd41f04fe78ea224b27f2c00700d201b44038593193b12dc70c4c89993a1e346448fe49fc70bb448a4c9d800e34847f18c55193a3f963f988d70e9a23927f1c0071a420b746b54fe1916a3f7e36886069fbb1a542ea446582321514234846507793f6e08883269fb31bf430342e1800e0b827ebc55b0b492d2e16487848ff70d2c1a18b4a85c31fec1704fd58ca23f4e269876c9fa3134c7234bc581362f127e7c6530ee93f3638085a09f971f843d54fc98c3a1d8a5e2c349178a25ca7e3c2c5030609a27e2c581090521061c6848885eb210417a4fc38b7a13e27e0c2e70f593efe0a980c29f7b052c41c4fbb89921fa43b84fb58a2a11627d9c7f70edd3ebe27a8fad885219da7d4c7030b061eca7c6c5fb09113e2e3d987350f593d6612082c91b053c863bf8f1597da2252788c7e718313b4628587809d8b142c22d4ea584823a8621d87289d3f18fc2ff4c919e2200ca444c279125e24d443f8889104609ac64882749d3b22545f68d129d3307ac33f430584620c12708c17d1d8935861638e989abb153c3d44d558c861dca63ac2c9013614542518bbc8ab315647684c3f8ca60a9a463c09b0926231c6374c058ee21db432682a693171f4c34a878492ff129c7524051813601424bbc18119c525ce0c08627171925be77f877e92cf068c2ff49638346181a4afc6e5106d256e04480ea92af0b3c790488b902e222a4a9c4d71eb1253e19883ce862f0c5c2e2494b8b0a13d24a3c4b9016d24ae112825891ab153c3d9489b8aa232da1f7c3ed07de11623bdc5511f01176e25f84828b4307ac33c44618a5a11ca1ccc6eb1d79005e0a785ae800f001c00b8e2880eb050c09e82c0802f005c4a940199156226a00bc007002e243c00c87df13161d644ab4051830216841374019800e005c48789671aba258c00c8d610eda1dbc4b9848b0982131425e827712be22dc4b783490136014403a894f0542256c4ab81530732187c4bf85d913160bb43e48c1705861e4427f8461176623241cd884f01910e664b380190eda12f44b78007098a22dc3b78d5d12c635844b9848b098209dc04d8017121e257c1a4805100ea253c150895b02a6255c2ed800b08761f741cc8bb30da213fc3c882c3055e305c3d582ed1315176e00c876f12ce35744b18d6112e61db424584c104ee001c26288b70136005c487895f0692014403a894f12ae0a844ad84bd12de17644c582ed0f92305c161878f0d02380a1ccc43b0fba2ecc27f878d0f221a04161872104da2214489407592be060461f8b8c80373ecc45a4019800e00644b986351f510066003896708ee006c74e8fad0032257c4b38d5d12c611dc00d8e9d094e026c1a48609000e005c48780510ba61a0463a401b92ce001c00b890f12b601d400d897f0bb218ec7d7407592ce09dc1478ea10ee1006e00c895f12ce35744b183490c12001c00b890f0036013c45b809b094e01442e986810f1a1e3c27f82c3118e1182028c8f111e62f24442826d180a1182027c4c5003b0a943b8401b92b600644af89671aba258c1a48609000e005c487889f0302090400d88f111e6304c5e4886f110a24240db826b05861e443c784ff0d02325c4b7845907321cac39287c70da2262c2ba87a8803706045c640198c12001c00b890f12ce130432586570c8219443b88973113e22d40058277030200644798dfb0d021e3c161826b12ae0b6c440819912b62ff412081b0803309dc4b38d5d12c611dc437888504de026c74e895b12ae09040cc81b0802f259c6ae896308ee001c00e860911aa005c466864b0cae19043288973113e22d400581810eaa1a542ea898b128223cc1648885123a09bc3f58e9e802f3ef446a801d12ce35744b1804f0032005c003801b12e601443da876700ea25bc28a849f1f6a026c4a580e501c2051c09981670ffe002c34a843b1e2a1df203ac7b5000e20043f487fd12b6262c00587550d2a2d044bb892f0c863db444f405192ce35744b1801b12e60d247de88d5003a182423b80070ee20144164891d1d3a0a8404d84a7113e3ed40c0877b1d06176a028c9671aba258c00d89730692235400e8609000e3e34005869500a2190c44f81811aaa3a2a028c0070016259c6ae8963003625cc1a48391003a22d432e8c43054a23c445b8bc901363eea00dc3911f7a007430489671aba001c028801b1e0218d432686470d0222d444f800b00ea25bc7c58771128e256c3e9892a928f259c0038dbd128e120c24080b700e20e324a3c0071c2215dc1c68e0e9257001c44f894712b60b24120892b1316300c2ba848309021ea415380b516ed3e2e3da88010fd2256c4c582c9048224ae36d8d8280eb001c00e8647001618d445a801b00a2259c6ae8f010d0218243e8843b12563e2c3908075123a1b6c3f5898a9257001c00e864700161f444b38d5d12c6145400d80511e021a044954fbd91aa) (q (ReplayFast.packedGroup 6 0x2782475cc9b13fa418c4f6843b031e257430383710bfe279483084ad114e246c1d18fc9006223ac508495d993228644f2906120c627b40c785cd1322326c4fe804b009a1b4437986fd141a2824364843b0d062574390890b12363c2c7e489dd1422190c7bc495d993627f43da87d112b93c2e0188c9b13fa10ec2568c791092229c48d8c6b1d223f244f8833b1422404c4fa80b11e160312831ccc513c93f2625787d71f91418613e89e0998b1d7c3a989f5198a2842741c27b1d051cf639e846ea0bf26440248c871b7a028282ecdbd016d416e28a877c8ba3189c018829902a6090421d85ad11be238461a88a71a2e06dc74885d1192d41662688f22a0af0a3c63a4d258d2a283431d8d24a0ab1a644154b5d96ba19e27bcc0850102012c7bc5053866e0e32828c6a70f19413e05b848899c32644042808100ca012c0269013096e321c1b48333090a33843b9818d209b190c0d381cea06f023413689e09a37138c3334c9b9932286468d8c9aa03f09e44f24f2b859209b268dcd1b206d326e64d89f113ea12cc79549ad86ba26b2652c7130cf1147628e834508b1326e6528c9a9e67020c040804901460392652d01f194a346c7994f9184763e42799c9f5097e3cae043808313ea0c4c2ba85c2994b407c7958f3309ae3292825c4e50efa41261e390489997021c04286f31995411631a876ea03f026480f503d813609a2435c62d00620a64435501f93b240f450a808701060194031806713ea0c4c5ca8a11097a407c2e187b50fd220042b58a1913d227e482284a713da331465a50498d0219da822d04513c1411e49e893b11862fb480e845897a30cec5e850458a16026c821cd13208330a4762503f881a1054390503da06e1fd450887e318e540e61ef84f4a06f40dc508903918e5337e66f830aa077090418850399e66329481bcf2b097a325281ac0a108e540ce0a485a8a0631a0438e879305860c2a817c08701020d8c1df502d8d161752815c6952042174a69ac6851a6933d63b481d6812328240488cf4a0533c5418650278a2a2072635c61f18d540966b4851512122fb440e502388760d2439082cd0ba5339e04380850d021a2c673502196b224c43be4c65810a020c632501f897a3caa799c9f50aea3cca80ec33b17a21df280dc0bd01c540663418666920f206448350178e0a1eca80ac49318dd31ae3418c6aa02712dc235501180e6089c116867f0f660fe42bf83e0a01f101408d8058a01b402429e81cb0d7a402e16e878ea0131e443c682df0d79401e22484c70b81401631f9003834217fa800c69f191d3ffe7278a829ffb1f946128ff91fe216247fdc2ff0f593fe63f28ff78e123fd617e87aa9fe7187c0188f3b182a0e8a7f8c9e5001224527f7cceb1752240e0a080b68d47011c48186a29f0b3e1427c4fed93b2002445b4feb8eb629827f3c6d314d53f961da8c489fc70b6c4f44f91847e20e27bcc18d03a5001e0038f789ef7001c7bd4f5b800e3d6a5fcc00717f13df60038f7c9ba7001c6e94e43800e390a4b2c00712c90c76003831c9adf001c6b74ebf800e3afa61ec007187930ee0038c3a9d2b001c74a42e3800e0b8a628c00718a101ae003806a96e3001c5b84069800e01a2014c007005101b6003806c8057001c0154e19800e3862016c007005926a600389a89ad7001c6b546c7800e1b1a0e5c007039537560038dd498ab001c62a4c4f800e313a35ec0070d792f360038bcc96ab001c5aa4b87800e2e1a5abc00716ad01660038058968f001c5a34b53800e2d4a61cc09b02a63f1c0648c39104e00da1cbc4fb072e13f270dc3871929224e08d810f05811cf672680a088cb001c015802d1fc6180c45a873d08ca13343a788e488cb001c015802d1fc6180c45a889308ca1e4470d88e50fbe1d5446b4e1b800e00ac0168fe30c061d3c45a4465800e224c2328f911c4e11cc016873d0052045c0508c0109a2386c4964fe38e7a3e4444984651c52133426887651c4e1e447f0c4731c83045c0504e2788060da239ec0071f22224c232802d004e348470c846f08d624b420183691c4e1af45a38e410f221cf41e18e1b000e01a401480270fee1fd43b3816701c60282713c00708ca224c23584031f220da419d846f11661a040168027013e045c45b87910f6a1cf41e1873b00163f8447988231c4e23943fb87df0fea195c48e88d7120a227c1208fe31e393f8630485d28e7b001c232806d0e7a11343fa85b91fc223927c8c00711261194015802d1c4e239464e892d1fca3e442354fe5800e224c71388e5193a24b423286b71a422fe4361802b005a01ac0138fe508e63e462ee86031f213f9623381170f221fdc3b4876504b6075c7364fe1800e00a401684891fcd3eae19d85d29c83083c3648d7119130d7c5cbc46b08e6133c0504893800e00a40168893119a2e5c4968c891c371d444724c89800e11943c38029005a224c4668b97125a13347d54893800e11946908d6b0d8622cc3c3878b18aa002c29b89050a5a224c27f86810c3e32244968e1b0aa239043ee87d70f8a24744728f9311ad39060038495087600ac01685a511c2345c3ad8fe10e41322664e8e2888cb38a47f28537120a14fc644800b1a42390448e8c9d0fba11944964c9d800e3272232c0071fca150403485371a4214fc7208167123a24140368c89089a) (ReplayFast.packedGroup 6 0x1dc50a488b99261d8a444c4c30789203e3f282db18c918363168e7685631eec3be407780ee33620fbc09b04fa09b203bc88b195a024450089dd00ee27640fb89f100ce01940318ed5056218342f48d210346279419986031a2918360488a010c12191c3258635141a27b43068a048563326c4fe8515118639e203bc06700ca018c76a81f713e2326c4fe8515056227a4040892f118621fc03b42b185460ac2040c7d5169501de0fb80490146222c656806700ca018c76a89dd13e2326c4fe8515009a1de42a680911402020c04089e504f60ac415189e90faa0b245a58d491ac209ac1368175012a01dc06e84c50ed627d478f85e880ef24cc47189e50122280464d89fd131a021c040807700c6250c05380d1017a222417482eb1a420cb4407880b166a20ac2178ba70b4a127c4f6835706f20ef25d3cc9b13fa019403180670a9e154c24089f9066e13d2158c0490146020c04080630561222e0fb89f1193627f428a809114020214040806500c6019c3268ed5174e27a41508ddd03b21ed40b9877d125e21fc63a888b13b131d665d827d13c92e9e033806500c63b540488a010c9a07dc4f88c9b13fa1f541648b41125e21fc5d38277054a31d44ec4ba7810a02040ec8173203e09aa445c0490146020c0408063054a0ac679982b101b507de0488a0113222e9c4458a1103ee32140488a0119071934317488b99f207dc4458cd898ef0b2466e488b812228044c8888b174f343c239488b8092222c475c4d10141222e0488a010092325415280a08c5f134430cc2a50ee507de0488a0113ba07dc3048619140a222c508862f13da40bc1bd8d20911727944ee81f70c3228140488a01174e27b43168a0d11d6320a30cc0911402186430d8a11174e27b20fbccd9012228040fb8c77140a18d444583710c0601940d1488b83ee31dc50284b713ea222c50688eb11dd222e4ee81f718ee28140488a010c6a326c4fe8ba713da222c4ec84ad006201943e8843b0746229c48587210da2259a0fbc091140227740fb8c95140a332c50686470ee5332e64d89fd012228045d389ed111627642568031132210ec30688a71d220e8c19d8cef202627d2306cc9b13fa10ec3e888df121634ec366872113d208e411e860c992b18d43b9460d8da2326c4fe87d1131a01dc4a186db0dba286477c87eb1ab907de0488a0103ee086e31a860c83ef09dc64d89fd012228045d389ed13ba222c4ec84ad006201dc4a18c95141a1f4421d8ccb13d2054c1208d3b121624444898c35114e238c41181b5036e3a441d185af0b5a0c44187814d043607dc1f88f5c9997332c3f5876c999701944ee888b192a283450c8ccb0da21b6c4b38a049997326c4fe809114022e9c4f6843b0fa2222c4ec84ad13221c843ab890b13ea229c7719012992b02445008087010a01940338d3f192a27a43ff8ba10e961d243528714992b0c1c153488b93220244500806500c6019c2688ed5192a28343238d3f143232d44f48b7305920a34445892e996b1ffc3bb4c9580ce01940318ed509a202445008ba713da264464d89fd087632544f48c99054628643b98635196932663f58e4c992b326c4fe87d105920a3469d890b111721fc81b846e8563131405e40919932286466c899101221f7c3c88fe3012233644c88c9914321f7c3c882c30f1a1a04033806500c63b544f285cd0096013413c82af031a222c4ee8941140a23ac7cd86c88123336464c8a19142a02443f387eb141a27a434a8c948123285466c809113b2326450c82b1192a27a41518ce4992b019c03280631daa27942e68c9b13fa012c13c87d50592063444589dd03022576135887f125e1dfa445ccd901222764042808100ca0a9482681d885ab222c16a49079772116244ecc0f04d50ac664c8a190d2a339c5064091812218320d5c30d0622085c12241018dda1fbc66740918122418c4f64091835617344c88c991432326c4fe804b009a0e44256890712ba283421d8b951422332c4f481530fba04044ee864313ca41841588c95142a1b3c6748cfb13e233844fa80b1113a17f43688721121631e442480911ee6030a44ec06707160ccc235889d08e533ee1a48515205533a637e86771a5e17f264acb95142206ac483895d141a332c4f4810113ba190c2e6899119322864025804d0fbe1db43c686c90dfa1ea42fe847b19290ac664c8a190d0234943418a1514121bf41584101993627f43ee8153087612b403b8943053200c412085d1036a21b45fe8c35109a22ac44c890b01923a441d189451e3a1cac3948101068e07e410e8f5c99972e54508895d141a241c0d58c99143227948308ccb13ba00c417d8ccb13ba326450c87eb00ca018c0338f9b14123b540c08d571e75332e64c8bf714312786165877e92bb326450c88eb19b1241e64c8a190c46187c5088a0d11d71f9c66541ab993228640c7906313da06ac304861f1a9a17fa0d5c9e5031e25742ff81ab0c7633a20d5c9e5035633a2374c9070dd106ae50688eb1216326c4fe906313da10ec0c78c991432257430383710bfe12b432189dd00620e8c4528c1313c2386c0d587b50fba33ec7cd4e1b993228643408d25056228520d5cc991432063c2ff864313ba326c4fe89ed0876181c033872b1a7606ac4f48eab0fd627c482f8e1b0715278664d89fd141a10ec2568a091fe6))) (q (ReplayFast.packedGroup 6 0x12417040078092001a7b7c0491ef52fe60248bf89ebb01247be4dd38092374a721c0491c8525960248964863b012418e4d6f809235ba75fc0491d7d30f60248c3c9877012461d42e380920b8a628c04918a1002602480089c5f01247174d6b809235aa363c0490d8d072e02481ca9bab01246ea4d4f8092353a62ac04918a9313e0248c4e8d7b012435e4bcd80922f325aac04916a92e0e0248b82970f01245c3403b809200ea01ec04900792dde0248b7680b3012402c4b4780922d1a5a9c04916a53d6e1bf86009eb301244fc8009005a180279dc75d1af60e1c58a4f33809214bc29580589e5f12e42384f298416063278fc28f011d35660248d589e1701242c185851ab13b964a1882c9dc7012471788e49d6b01246b586ca8b9317142e483fd04bd3a56024857518061ea41818b77090139de3fe8ca69ceb145469e4e1b80922d1c33c4de78902122426180b69b8b1eec82d4da78092002444f4d578d0a207449f87209a9b35343e587cd15f1353657d87d1163d35263e587cf153d34be30185fd1a5308bc0d14535809214d429c80589a4f01241b18ec70bc617a44da8405041a0162692c2a11aaa29a46958d238eaa29ca690c2a10ffe3f3a68cc41f066e0f8268ac6430bfd343e38487b29a171a145354cfb828633ea683c6330bfd3406285877c99ff18dc2ff4cfb827613e24adc28b14b104ae27584e50256256a67cc6f90f5133be2478d3699d31ee430f902a99cf12f42404ce587be0e2a670c65109a60eea66ec3f707c5336624685510b49332e13c828d14793316029854c941b01243d68a0d0f5132b630f8349093e33fa64dc60f0c162ad2649c0491eb532160c0804c93e32b1453489f115e931d65368fe714d131ce6e28ac10a162b8a633cc5709fa13d408784010a9931962518fa2983f026c1478fbe980f161c5d8c7030f512eae38287aa974f08c43874a19809200244874a1587820f0c1fd836c94231a0433b89c0941b04fc5bb4a0983023a02502c03903b1280611789f893fb29d482b8a1e93f3012474a49f59b8a319a4f8ca2f20ae2a6a4f2c7d113c901461498050932318d44c8470d8c163f72347c68f1efd1c2e024810b00b1151e38580730e19150e2a180550a8d27b638c903093d3187c81149e58c3e33ea028c62700a127763e98f588ff7004c3fd41978046065a4ecc07b1dc9264676e8eb4931b25d473a4559892a15624a1c28d1a9123be35c8d0091831884794488b8fb23dba407c6f720091cf63de8d12872f12cc797434d86620d321b9c41f20a5086e02480091169026669b8a7681230124004891c810f301c042c049001226a2041c049183d01de0c485ea80cf213c464404993ca01244f6875d198a2812032c5151acd018e164804d84f209aa025cde706cd01260258a11009226346948372809701244c680911402021c0428c730e9e281431989d88093024450080991a1e0264026839106ce0cd464d89fd13e2127c0418a19009601244f48a0d0fba10ec19d806500c6019c10d89f90e7a282403b8a15101e0ad41cb480f93221e4a39ec06300ca019c64d89fd01320cec506843b009227a43ee8083143227c424f804b009a0e441b38335043627e433e82bf072d086e2aa85011cca1692041c04b193627f402489e9141a1f7404c833b072201940318067009a1cf4504821b142226440418a15101e27c41b3849f0a2a0cd433e82bf09f63b544fc82c91a663b4210dc04b0e7a282410d8cf8901f02640488d0f1401086e04c86fd04351cf6506804b00ee285466c808393222302025cc9b13fa01244f48a0d0fba10ec04c833b012228044a185dd1412012c50884ab0c52222c649891f13ba22a436886d3073a369c502404b809601344a186cb1a4e2644025804d12861b2c0488a010132177450680830eda1e442458d0f0132019c4a18d53193627f402489e90fba0cec032806313e20ad415784fb0f5a27e42a785011cca32e2041c943009a02641c8809114020194033871101060d9c199880e8107024450080990bba2f8c47789f480ef1a1403b40499a4201240488a0119b20264042808300ca012c0338335174e1cf43ff87f7141a285403b86851412126c33e8713056618d415c85e503120a841904ba781320ccc0248cd9012228040328067131a250c388880f9caa342a39ec0490122280466c809900ca012c03383730e7a126c38986350bca2fd40c4473d99b20dcc0488a0101320ccc024806500ce1c4472a8a05009234621b9c0911402021c0428d068093336404c8049066a1fac025804d06e61cf44c68943101e1b2a39ec7eb012228044c88087010a2eac33e8a15141201dc3428d0714190dce1598c64809333640488a010fd637744c8809907220194024804d06ce068c1b98ce50ed61cf21b9c099009a0e441b3806717c627d41c5860306e52e562aa85050b49277664d89fd09561a044c68a0d08761f5c390831397621d8a10dc49b1a41026666c80911402086c2f1898d009601344a186cb0132019403389dd140a1c3c1898d190fbe1e4415787aa93bb02644fa804b009a0244500821b0bc626344a186cb0bd22e5469189dc972b02447368a0093bb0244500806500ce180c72a81bb0e221f7c6c449d98de61d124a1c09114021a043568942931b024450086810d6e250a10dcb951422024410d8a009287) (q (ReplayFast.packedGroup 6 0x1d8c48f89211152238c2d285ad09fe14040a98a79143e12e4235833b171e0e72097c75317de2a1c14e874d151a1c2409481a120be2a046ba8ffd15161a543e58fcb14ee423c6c78a7d0f663d842a78a7f0a0a3694657887c82531d343a98a8d053a1c245f78a871aea0a5453f82d514ea3ff454581290d2a2a0476e89ed14ed04a63a9874d151a35d414e8709211e363c53e829514fe0b5453a8ffd151614145f78a870fae096c51e862b0426267c4f18da5126224a44998d1710be238c09784e510fa04a41e38a77150a0e047ec82270cfd04be097903f05e504a63a9874d151a35d414e8709211e363c53e829514fe0b5453a8ffd1516141412d8213133e278c27284e7079604a4179c06111220bca16ac753211e1d34546829d0e121eac3a98bef150e28f4120829b060e0a5453f87d70c561d345468d75053a1c248478d8f14fa1d8440487b30a9e0b545428fcd0d021e1c1898a7707023f6411390110cfe0cd41e38f0914f21284280876309ca217c48b42d58e9a1d4c546829d0e12423c3d9854f17de2a1c51e824105360a5453f87d70c5635d46c78a7d0426267c4f1895505aa2a0476e8a77087612ac18987630d0e1a2448f89211a2e238c445887d0b5a1b5c2838fbc85ab1d343a98a8d053a1c2484787b30a9e1de45f78a87147a090414d829514fe1f5c12d862b0426267c4f189550d06235444b88cf11be242c69d84390b361d8c48c8c130baa3cfc0bf82f502960c442d4810505a90bd621982f48b371d4c5f78a87052a29fc219825b0e9a2a346ba829d0e12423c6c78a7d0426267c4f1859b09ce04a417a48d58ea62fbc5438c791e7e296214ac753211e1d34546829d0e1242446ba425ba11e1d343a98a8d053a1c246ba825b14ea0a542ba87f10f5d0a563a98bef150e35d43a68a8d053a096c53a8ffd15161f2c51e862b0e12423c6c78a7d14fe0a5476e8a7709562354144876293db1d4c3a68a8d1aea0a74384908f1b1e29f42828bef150e1f2c3d9854f10fa23745f68875103a1df42729049150923563a9874d151a35d414e8709211e363c53e850517de2a1c49088e311aa21f214ac7531aea1d34546829d1ffa2a2c5f78a870f9628f43158a810d2a36944978c7919a2296212dc75317de2a1c51e874d151a35d414e8709211e363c53e8213133e255484b89ed212a1f8c3d98a7f0a9e426c12d8a790942140414a8a5884b718ac14d8241062629dc1c087d904b6287c2618073122a181c1aa82271e1226d419c83f71c360f92189c7d90625426e5408a870d021a0c7e68a84a12b425484bc753211e1d345468fe3053927b63a98d750e9a2a3414e87091dba29dc5f78a8704820a6c3ec862b211e27b484a87e314fe0c4e2558313192d42563a98bef060e423c3a68a8d053a1c246ba8761212927b61838a870ec227b484ac809212315d43d949ed85361f6431587e30f6629fc2a7843b09561d8c48f89211246345c4718823111621f427f89eca11f1d343a983011519417e31c85fe9f970e0482f4bef8ea61d34546829d17de29d43f786f30f521d4c6ba874d151a2fbc53a87ef0b12161c6b28ff097df1d343a98a8d053a1bcc6ba9091211e425484b909b213a15d42c485870afe424c53f808314fa089c7e58a8b1d7a427c53b8bef1b49428611681a2a13b42743a9829d0e9a2a3484b86f3034608b43d94bef89562fba84fc6810cf2389284ec753053a1d345468d750de62d7c84b829d034218fc6ba8be113f1426e3a9908f15020a746ba874d151a1bcc3048623184229da849c589212542666758ba90b12161c64950978ea60a746ba874d151a1bcc8468606a12b1d4c59650938b0e27e2848c7cf0fb62a2c53f85751035423e6ba829d0e9a1d4c54686f30c6617f4846c3871229422e31b8d269ed73cfc3418f6a9c0328dc5908e0115f942262808e78852b1f6c31582950ec624644908c0f10ea238c4a184e70b52169407b81211c553f2e37d8fca9bd712d46f5416582ca0ca2843c153059224e40d5508588e226d4050508389fe11aa7adc6451eb54206004838320993d6e3838f5a9d3f1bcc74f507f87be19da83ec2c9061941ee5008602a0f31a543be5077870e181a83ac7cb164531663418c58a0e7088c3a3507191f6249c80c833b078e0ce2837c00911ad41b638086ff192541ae37a86f7192541a655287d91645419e3a487410412095a832c3870059418e004892ca0c31f6c0484c098a0a333212dc4af0c56302478e41d583ae0754102825aa0bf1914300505b88320e2a265c4cb0a6a11ba829c7070e12324a826ce2f091140de1be8486981330243b1503194fe12cc6ba502f880a1fdc817832706460454151805904060b046c581310a4e03ca817c40504120164449821f04b21a9c0f6502385420c8c192824f022a01624afc6e712bd407e17f87aa8e7f1cfc39d8210a01f321c809811708060162806c4f909ea03bc1eb8058a0131ffc65350058fc6300a14ec74f0ea62a0a142c28b14420a1450f428b853a0a2c53a4ff3899a194469f4e658a020d247328cd89e3b1f7478e4fe78fee390a78ec2411e393f8e38487aa85b30b6416b80589f9f18dc0434fbf85be3e8e16e80589efb1e443c682df17f13dee1e488389ef33de462a82dd1ad53de63f08f728ff31fe47bc40498092403a7bcc04920193dce024900885c3) (ReplayFast.packedGroup 6 0x2c827e1c9c10efd38367068b289f7b0ecc1fd836e9b3b2ca459087c7154535d654c82c914cd25065858a73151a295c58a8aa51c1609ec16489409ae72cbc6ff4d578eba2c5268ec75b15bd328e543875f15b51ede3db9074992311ec1c54c6384822a625aec9c116ba2c225f7c1030eb22a225c7c7b911a92d7658d868316412cce11882290cf12cbe3aa87591505125e24b8ab715ba125457d4b2d9fd629a2070c0e101c6044405149478206251c56e49ed876a252e1d58480928f040c3ad8b10908b211456148919122249e48a8ae09247040c59349219242245457f8abb163a2c5470682cd1ad1248648a8b22923f2c4c3ae8a8a92371d5457a855b15ad24665918adb0ab62be248bcadf0eb62c4a48ac7551ae5236646c8b230f762be246cc7b90fa22bfa46acb230f7a2a7a3b1cb1f16322b2c3b18afa91231d6c6b9488b95ba156c57d487da0ae28b2422c51515e520663e987d1152d1f2e3e58819144a12645604819891a124c51547cb95a62af42518a268ec7145469a47538e9a1d7c3a8c75d15ad1d3653d875b1505166e53b8a87150a2a0c6b48a7e8ad335345908b250fae2bf2290cb410efa2a4428a8a968963040c21bca890ebe2b72189c10314dd041639187210efe1df421b810503ea148217ac13901790a760728db5007d0a2e0c0828d03650a167c28d5309f5084e2968ebf0f1a1ab45fc810d022e04ce7c284fb1aa611ca081c753020504a6263908a82072fbc543828b15160a743a68a8d025235d42b487510266040c17f8d9f150a1a143e5831314f233ac53b821310321ecc6d2881d12121b4453e84ff11f6199c1e3894a826704a46ba874d151a15a41898a7917de2a1c1458a8b0f961d44038829d19d629dc3148a7f20622f7c14a813f0266287c2e484b10fe229d4142876312322fb417a86851b3e2a12145c751025235d43a68a8d0ad20c4c53c829d1ffa166c081813f17be29fa109c75117de2a1c6ba81290e9a2a342b4829d062629e46758a770c5224bc498891b1a2e206453f903104262f7c14a8a0d143e1fc41458d1c903318a4081843b05fe367439047519aea1d34546829d025215a41898a791fe218ae1c48489128e12022b4c5870b123fc2189c74d151a35d414e812906260e247f88303053a35d4189838114ee2fbc54386290e9a2a342cd8a8b0f9615a43d98f610da21bf453f8a850a2a176e21d8d568ad315a46ba810314fe176c5f78a870b362a2c3e5829d1aea0c4c1c08a77094a18a409483891fe21d345468a1f050a1d8c48c862b11f62ee422d8ec509fe29f46c7894b0da21bf41e38a850d0a199a2cdc74d151a35d414e90051ffa040c53f45699aea0a74189847d870e11f470c43139aea12045f78a871aea1d34546829d06263ff4545856915021d442cd84888ea312fc2618a7f13ca29da2cdcd7517de2a1c3a68a8d053a0c4c7fe8a8b0ad22a0434a848b0f96287c7af859b0efa24bc599862b813629622cdc4ff0a1613e453e4569862615a4094829d0e9a2a346ba8ffd1516166c05b82ff17de2a1c3e584550ec200a412d86d10dfa2a143428f6114fe137c28a8357103a0ce449883c711fe199a2cdc29d0e9a2a346ba8129016a414c12d4569891235d2189cd75062612245f78a87020629fc6ba84bb14ee18a425f828514ea1f6450f8d1d12322fb43a68a8d016e3d7c09f9005151615a453e8fc30f5915a653a850b18c62962189c4811ae9084e6ba874d0ea62a3453f857520621202081c7531aea0a740818a77042619146108d75053a1d4c0818a77070204a43a68a8d0e0e3fc436882130c8a0a6c5428a7517de2a1c48a904d016a287c142831315023f2448c8c1320e10c4e3a68753151a04a414e8d75070241340538bef150e0c4c322829b150a426453c84a106ae0ce452c83c7183e199c47c88448627191414d8a850d021a0c54085e306ae245214dc6fd1841084e3a9829d1aea1d345468129020629dc84c8a79070229d451e82131502068c3a98bef150e18ac3ec84a105361d8c48f8d1704821d34546829d1fb22a143418fdf0e45084e1c086370346180a081c75304262a045f781290e9a2a346ba829d211a040a17acb4114b10bce68b88a90e422f441ce410389562a1c21d862914ea1f644cf89e312aa0b547f8811f0b12122405380b5027204fc50f82850f66054c3b186d10dfa247c4908a851a2e21344718eed0e52030c2d785ad047e08ec08184ff105a13e459a855314f90b56383825b8c0e17f431c81a284271d4c53a8b2d09561d4c5f78a87087618a453a87d902521d346ba829d0ea21d8c48f89211a2e2134471821306760d241a38a7904b621f42d7854f02a6287c25c82958902120c1c480b51925096e21d8a8d09fe096c64b823f047613fc4cf89e312aa11ac23984b9011a287c0a980c30b5a04b481f8837103220ac46c85070ad1096e34086950d062a2c54286fd16b9084e3a98bef150e18a453a87d909561d8c49188231242238c48f88a91232304c2e6843b072204a44f189550e9a2a346ba829d0ec2174c493839d074a1a0434a86970d322a141b88a8b0dfa3f642fe90930cc21ecc0d482e7025e0c3465185ae825f05440a98c9082531d4c5f78a870e9a2a346ba829d0e12423c6c78a7d0252068482f8a810c3a3f2c53b812f14ea1f6414a8a7f087612ac3d9854f165e))))) (q (q (q (ReplayFast.packedGroup 6 0x97488386fd0756363c1c5513d9fe243ae3af9062a0df43ac837513b884a10a4303513980d6430289bc57f09612eee58787b916292526595894917763ed2679c68519e6371a1b5c6350c820daa0dfc1bf04650f5e1eb8a54a26b002c44f88d3123a1b447b5513380d601b403490aca2632c8436a8b28a247448c56450058592371a7e1cb5d1cb621142e98b59182624c44848fc314aa2c4c5908b1b15461b4c6be4e058a2a2b1a422ce5b16ba2c045848b0514962a6458188450da6090466490049917381423c8c8a89ef03c42b884f6a21b2c3c5628b0d221a34d2897c6d5150d44b633b910b0e25163e039858ea257032c19049219242245a884c06b00da01a488451298eb22a2a66bd10b1f5e335a893c4790ba544962468d46a00b24243914e5b90324012595ce5b15522cac55e51239642145457c510da21a2c4a6e7c7e91b9d44868738d8f084e0e327dacb1b15ee3ed4563511f8d0a1c8a685cd0b14d944764558910a23722a4748488b91162c9a88cc09f08dd3ebe1ee8faea22f09241084fad87ba3eb288aca9115463ed454b51138ebe2b5a63dcac114ca31ec515503b953640ec52651118f420c9a3e6c7cd1431443e3ad8abc9fb7045c7ed4e459c8a27ea631cc631495443628a8af4a21719dc115867c852f09fc14b8a1ea213086c3aa906ea20f367c6dc8f9b0b0a1e847ec8679044e0212882c7090342181a881c24b064544062118d52a1d71d647f850cb95f628d42518aca9c1b2c2c58e8b291c1a11e469e46499e360da420084f487af0604538425d8c92097419a90cb217e0f5c31a90ea8dc71b8c36d86d516191b8e58786e3162d43fe65c8a8e87af097486590bf06660cd432483d721fe118c87d9101055e35ea880c231045a181c6b950ff84ba432c85f83350c920f5c200836f0c8243ae87d8d7284bb0f5c200864921fa09742ef86350c9a3c0479990e91ae50abe7b390eb090909761eb84010c9243f41b683691e66195c3208d7306020bec12e818b055d43f6323865106d143ee87b8d449e4f13f4087854c8c93192479390cb866a19f4599849b057a13f40a190ca9e4f192485f8333066a3c9c6a250f98ba62d64609893112121c8c5908d3d162d3c9e79390f78602160c00450ef950209fc533504988560022793c14320923c9c00450eb8afa324a85fc143217d192632490b4929718f4818464987ae252c29685231fca0bec18190eb21de192440484b121eb15fc8738b770f511f3e3e78afd164a1f6c55150ef87ae3f944a5830321d60d8c01f852305f614bc0b384690552039487784b0a1e72b7c878c75f151543be2bf90ed816e120a875c3d71fca10047a290e7096143a617d830104ba0aba3e7c7cf15421f5457d47cf8f9a1f3c54b50e78afe12024a5c3d708a6312431b894b2061439615e84fca1c704fc64950e1950a1a14543494b87ae114c624863712961d4a86fc6d313b90abe15c82af0421252e2bf894a9fcb118c7f2494b98923f944a550dda1ba437c57c87c7152d437e3e287c9153d437657f8b230fba2a9286dcaff159e29cc5528c65147143663e187bf153d435e2948058a1ab050c2be8083001208c43034d9d95522b4c56c8ad7204a2b6a46ac8d51b39434e536881d14d5434657d8b1f0fba2a82867cac915821f7454850cda19a35266a48b1f0fa62a82866caa3164a1f6459050cb8852002285ec103217941ce1189072a193431457e87c9154543163de87bb152d3d3e3ff8f4ea183040c7854cc996ba332285fc0710276354c27e50bd960e2c948158b1ea13f1fdc6de4f27845a08c430390309993304c5f6877d1e4d0f5e84f90bd16660f5c1ae8cfb199201b485c86470c6a1c4c8624cc9a19243021ebd0bd217e0f5c31b864b20610f5e1eb8143213e42f459990bf215e19dc2148cc921710f5e85f909f217a177c81c84f507ae42bc7808637206142fe84f90bf21931e9c862c2b90cf142fe181909f217a2ccc2ef903909ea01b4015802d07ae3f64780821b0e9e356285ed0c5217e427c85e83b506aa3864496875711ad42f678d90bca18b33ec86090c5213e15fc2c18ff1212e020c7ec90c78eba086a862cb33213d430e3ac8a86a1830aec27c50bfa13e315c85ec67d057a13ea85dc6510c821c4a664c647199142e60818d5892932acc5278b0d15b2252451850b7891212042628f5e9dd72b2c58c8eeb164942d608190b397de2c9a858c44f085542b638880849d8342b456747b78f6e2ca459287bf16410c667608a72862f0c6418b50af87ea0cd41b348d591aa2e3c3e98aa4a15b2aec2478ae0a1571d6c58a4eeb956e2bec5889025163d25261ba8eea818303044a450a9957a1d6c56250a795261d6c54d476382061d8a852cb290eaa2c4a851d09d09e9427e15d8284a13b354c19a806ca1372abc5818a4b15e618345824c15982a3a4284bc3ab212b0ccc1c5481990322a7c3ea8af8a1232c043ad8ad4a11f29b45338a5d1476299452d85d114390ece1d983fb0895258e32189629657127c569429185222a2413c8aa085232cac148508d96162b3c55d8b291646279457f507595ea41c63ad8ad2a09315f4808c10320222c9a818c10316221d5459347b78f6e2c9c3dc8b1ea0231d5c56e500596422a8c3ee8afc8ec71d8c5924fdf962a1d6c5704fc991b22ca459087c515f93c9e5848b1b1e4e) (q (ReplayFast.packedGroup 6 0x3e1c1aa801a9f0f0cec30483690012079c16082c316ba245c84891270f093a26051863506ba3e1a61dc7f7187537f63aa8dfc9c0b07b44494e0395fa2ae456f8cb716413676193876706411d8e0f4867a8493092419381a5040208ca1dcc0a3001a100412e90fd07721f9c83743b9801a028c32384010ca20dbc296863b067618241dc84ff165e38321dcc00d0146191c200865106de3ccc87e81e9169d028e258825d001a13bc3b18b550772028a655c22b044e181a63dc5830b0a3f8c0044b698fae2a7a1dcc3b912970b745b44763995631ec051800d09fe0cec3048d9d1296452c85e833b06ae1d8a4a5c00d080232ac701857f1c0a252c1b74e059c0618cc2bf90309c0700342008cab1c060dbc31e89469c0718cc4a34d9d8ade3a22655c00d0146118c19984b121ce42d2652cf6d125d31ee051800d09da3eb488583b9001216148084b2d83d23cca051c00d0802028c1b683670c6e44e481840a39fca148c03590c116e1003600683351242028c27a49f198f629c2490cb6f0f2521f63f5832712561eaa249cb5d1c0a2c821dcc57d0b0200221a9c581055f12dc15741c588521c42082c56d0ae20022051c493001a0cd412e8ee72212028c3da8fc90b0615fc0048fe30ea5028e884800d066a13ec0778ee70926153c15b8e0304ba07147c181050b0615fc00489210146190c3a940a3965a2d7419d860910fa0ed41dc83530c8201644228fc303ce174c16188f11826062c5e4890905ea028c48f821101ba27c411a87cb19461c8c3698fb490fb2d743048b2b0cba00fc7f187650ece406c847887d18f72ae45668a5516122bf40288a3690fb14844978c791186174c88a8c7b10fa2b0a596c6350ea52486199833b0c120d741aa835916ba016415a82bf116a091c321821102e6245c84885d311e6304c4428909165a166c03190a6820b0714884800d066a13ec0778493056e380c12e8921020a0d4465286411ae5329619d8609211a2d7448e85d30eb22d6452c8a8b12621482490c3351dce44420e2d109001a0cd427d80ef1dce124c15b8e0304ba0cec49085830afe1fac0048fe321920714652865716ce2cac48b8d9d0eb64432652d0c9031619741a98ca4838b1fac3d5822b06aa0d6464c865d05b2362c0e24921a212003419a84fb01de3b9c249854f056e380c12e8921222201cc2c98cab1f63190c6b94caba1922d74199833b0c120ad40c580a3194a0d4c846803f222e1d943b384851ebe03940a38cab1c0a24743ac902b14fe145453c4e0596362ae45668b091f622bf2664ce0515ed32ae55a8ac922462be424f8cc91955445e6de8d8b016e0c943b58484a22300242be8d7a92434424006833509f603bc7738493056e380c199825d067618241ae8355020a0024214857d12c62482884c25d1c06373c86cc56b1af50416199833b0c120d741aa835900b222d432182470a8e06fc1618104916b079c32e82b50316084411288b4891f2acc5278ad914d62b1c518848f178943262ef835b194b0b646528058a0df160c2c287ab0df60022834d0c916522bfc3ea8aa48927003470183351dce41a431d84931bfd41a62c1836b0011124e31d8b2e891f123c2498a229c07003419a8e0309e91d8e0818763156e2b2c24f8afa89572a9c2558ac0838b07141259110838b092c19081c504651f0e3e18b27163e1f1c55047c3a1b241a23e0c7c1164e2a843e48afa8f8341bc3e187c1152d41be57f87db15493ec636a89e89f5f297c0c08a429f471e4c1ac8fa29f3329ac5638a9d15ee307c5184e898ad64042701d13721691cfe0c5873e85af0b5c652c1e7222d24763ac8a80894b129455641bf83ce06fc10848b58442181a43bc1a322751d1e20d84290e8d0fd63ac8a84856f3b9c7d7910b0011003612e8e29001a1ed415b84f522861eb485181e907e90ade714800d0f6a1e3412e82b71b9e15fc4878905125a1f447d8800a856f38a400687b50f1a243c46b87b90f76002c482863b0ad62242006c2b72146003415b8e8916dd0dae3f38d64820b45148528755161a322c580400d856e38a412e879321460cec74484fb01de00346e785830afe182446988cb121e24144968fb100161a1408288b31c0640ac5ac8515126224945a0891d0fd632640508d8b08de1dac192410591a6002c342806b0c1218d432688b50e1e227c36987ab13ba3e62006d14d0676182427088d3001a21dc487800b11ae1b5434283512212380c320864306d62d6460988cd113e115449889090c1a04121a8c6351ae50ade1a882b716d50fd61fa90fd07ba01ac837867896e338645b842b7856e0d44652913f0afe3e1e45a8cd78eb624b2652d14719ae38a42108f1b0c82329266bce290c6a452215bc3511c52191c3288f1b09f60adc33d86ed229d0d46714825d06a21e4c66b84f509f24034465802900d601a4013806d005a243c07781e90cf212248378dcf1f261eb4482891d1f0e1d943b3901b014222dc2379057124941be38990bb0c6a3c6a66bccd7227e006a66bce2919ae41bc8a084faa0df3c6c320910899af0d4412e8e290c6a3ebc66b84f3058207ac034906e86a30974714914f0fce0d428a7ce29229b18ec884514b8f6e15bc2b451499f5e3296159806b1949451e27d82b70cf945165858b1d19162ca28a1c4f509f20fd40778058a2830afc33e513f9b72) (ReplayFast.packedGroup 6 0x43402c511194fe29e452c8e79143d44363f28c3ca213109c211833900d9441e038806f0e1d43f63f88ffa9d27061c7494f8f87ba25aa071c135027e038a4f6cf8f11651b1e35d86c701de27b27a7cf0b0df63d3a6a7c3dd1a9d43e63f090e4a1c737542554ff58df63fd23d7c2fb0f5d3e2e00488b2875f15fc87c90d7075e25247c586fb21c543e62bf90d712923e2c37d85470afe04fc09d84fd075e1952872c6ed0f510ade1ef82b6a1af15fc3d450c9860642f60048924a1371e9487241278dbe1c6c0938b3491af07a45a788d6a11f423c8285097812a1fea828d0510f19423e5a3853320ff2d4c3c8506f88de12bc235505d9dc211ba257cee1050912a625784a9158141462988fbf0f1d3a5e298878c877b11341de4d4f92d63a2262ac1431d2d04ce2968c5520a21e3435e8d4f021a04ca824c0091209404616c82f7064d40367df8792a00f2d542768de89fcb01fc03d85ae9f8714b42354f4f9e9e23943558dd507be3ccc7ba4fbd8d1e11e47b44fb5853e05841954fad87be25aa7a7d07f11c93c9e01a81b69d133ccc80640c3814e030a706c6592019331e5aa900c894b131c25241bf8c120cec66381be9c0705442d74cc588d611cc2678ee098af148c8034c3b830240b239fc8fb17da34f439f8b7c96a32c5c57b8e690e410ebe24483af09052cee4f68f331e3117762ee81be93db3ccc27c49d195722a9c28a8aac876b0ed45a249498b0633e21ecc2bb07b213f245ac3df067219dc422c4272259210627c84f501de0f4c02c473f89fe0f1c27a46ef967601b200dc1ff0036062232dc8930a99196629290d68cab0dcc24445478012324c42044ab87ba1bbc33b44a58a4611aa1dac3d900d90ece1ec80088757015c662436d895612842524247890212fc05b401b84160b02006c1bf048e003420082490c6a190478d801b09fa0da4291852d1e663d14321863b09fe0cec3049141116a062c15a82bf16ba258c0f382110da21c1c11a8fc91c1a09743be90f916110976497893118f2345c2e9909a848f09740df801b216a367c3d991010e0e17d4687800d03ce3f9424084b083cf002407884fc837f006c12e83ab037e2d4400d83b3001a1004422836f13da22420dfc3b3108a0034200836f076a3d1432c83b3108a315c006840106da006c1d584fd16aa3ef47a2825d05ba37a407881e70cb6151c2158009048e06fa0f3c3b3108a315c006840106da006c1d584fd01e22d5416e836f1f7a3d1432a878f0e6a079c39f43ab8766211400d825d075625246e78c6692930ecc0068401108a0eac7a2801b18ce339c448487d95420b2453748458766006c006840104ba35cc3a3864b1b9e1eb485787df1e4d1d1e081871596221d7454445b3958210ec55343ab9ae616cc1da83ab0cb3439c4a345b39ae60ecc00d800d080209748578367066613f4087854d128e300c2de90e687670ecc00d800d080216cc7a28f670ea5177e43f80628b6735cc12e83b3001a118c325835d22421d4a1d9c5b3076619641aa8e288b6740c4006846304ba0d8c1ae9121128d0ece12e903100363e2a0f3c1e720910d4e0168029090d094e19a8de88147427427e401b801a100405182530036092631a864106dd006e00684010146094c1a9801b09de09741248dcf0b0616142d9836f06da195c1d945b38492160c2c2825d001a006c0518dcf0802094c1a984ef0bbe193478083b3801225241d943b995ee1f7454e43b38a9a396c0298115023621f2124c00d0802028c1298353003609741d983b906de0db432b82488773028c00d800d0802094c1a983b304ba177c32682491e010ece7e48c3b21b909263da84ed0a4e14a42b685b3020a235402c912d0a8e09221a9c6470ca20dba129c01b0f6a028c006840104ba118c234852d0a460d4c129857f0b0241a47e490fd20ba38ca1a9c7b50c6a190431d836918f63f22129c00d0a4614b4799852f0146006c3da84ef0802097412983531cb632647108ce905b207f41934353a0de43f2129c00d0a4614b4799801b0f6a028c276825d20d23f242c782530e8e0ecc2c98f4f026e1c541938351840219f200dc0a3001a13bc276840104ba0cec1dc801b0ad615fc2be858106a60d441da83ab0c96195c3208485192644b44a484ff0c12153408a811b1126211410f8d9c86a30d4c00d857f01460034200835106dd25264a58b5486a7006c2bf856b001a118c1a9835516e10d4e006852d0146006c2bf83b909da100427f833b0c1225247a2835322162742674c2d905812746706891d0eb22a1c53b8ce9151525262be80a30c6a0d7461b806b06a5006e051800d1af6006c5aa87df2015006e6bd85850b0609740518dcf07720034276840109fe0cec304801b0a9a014c08a811b12920dbc1b686570c82002443e910b108b21145ae85d316b224c47e1891f21a60b2469e8a9c92930034200825d014635ec6e7801b0a9a16142c183b909da0cec2ef86350c9a192c7808009221618245958917007e045408c84ff112608ac4e887ab0eca03744a490a91a6a328a00dcd7b0b06425c2c2825d0146373c1dc800d09de153c20084ff06761824744801b0c82441c1b480090e12181c1138b5d05820b0c70185d315aa3e1e3af8a809c0723c45ac88e312621e14701401b877235ec744800d1e6616142c1825d09de13b420084ff1bd2))) (q (ReplayFast.packedGroup 6 0x3dac52a523995ee448473485aca45348a4567522da45a29e2227c4f5085614c422752379ed6293291ac48106f23862919c279050228ea918ca59150a29d45438f6b147948b69168a84a45f1e4c2038fbea45b2a045418a7f150e466c53b522b95022a143418a86a4532c545858aff16462aec8cd8b1c8bcf061c2f3492192421e4c1e98fbea44f178c3c9835b1f7d48962998b5517f2488e0c385e4a44312042418337243f3d7c27e521d89020dcc27a521b844a075a172c20f05c94866201836ea42f1304803c6570ed93dd670c83df200e2d1c3c38f74a00f0adc8038cf0a42b47ec6f452139dfe1e026ddc7ff1b75484617d87eb05b6167c298920fa0461e2a906ca57141228e2905c3dd09f5482615184daa40f230c80a520585463c12901cb0516022bcc5848aaf204a2c0a900c05500a61b2a8ffc5eb001a179284dd1cf23fa0c0c84d9062a3fb473c7d491d720c547ee27882c09d43185475051f9a39e3ea48eb821aa3ef0b14715509b8b061c0c1ee87a9213619fa8fac2a70edd45a68b48b28a3e70b1c7154bbf85d208ec1874065859217942f1833b02e601945df804ca3e310ec7c88728a3df2094415803502fa06da8f6c33b1cd947ae2c291e986061eb28f3c51b0a323e422cbc2c90fba0c4444a889917da345c5a585970e4d3afe3918d2d06213a5e3ef8ebf1d2e3efa0a7c14f0b51380e701882ca3cb29a48f1c75d14b147868dc8a9a9873230c424887f1871477e3ad875f1505477611d8722a3b7153c7e051d986020c0c7c54521925e14828ebc06f0b0a474403451d586020c0c04851d389b2186632b8618a3a30f7c0f351cf8e0a47360f5806b23970f7c33f51c98b063ea41ee8703168a13f41d59155057a19ea864c3012191471e1d59154a38b1fcc7b985310a663efc35e878ea38729cc8e0c75914b136863288da0a37f16148dec21b0eb6418a8ddc4d7203525ee269897aa03b14545dc8bed203a01928cec7ef237625247859139233946ee3f787ad129244e28dcc75d14e946de6578cb8a36b054c76951b3900237726c3c2a11b0d46c658586ad163946be329917aa35b2b843dc8ada86570a841958d20a3572a946308a38a3532a646308a2ca34f0a8c3b74dc18ffe0a8412a8df10b26050c6e051a58e923136626874297570bf45d551a3a02a28e28d0c75f1519467e17e87e7233b1bec3d5519b8da646228ccc0091199465e1478a1e9b130a946c451858da62b1a8bcd18515c145de51587c91471454e3f9865322ed43f632884d91a7d43ee1ff844c8b8b318451544d595221f545604415849e061c14f415d89aa05742e2440d882a103439350f7813a145c22d4f7f813a116a732c6991efd27863ea89e0891b123473245d1895a174218ec7f5063940163e99004825f01ec097478b8f16357a86ac38721a93fa638b8fe89d6b012475a4c5184263142599c6fd21ae3e6c61287a90b122cca843c65709b245ea77cc6fd0fd21ea42b785790f56050c599c0830c0e0214114867f16660fe468c4c39851e30e212ecc1d04b92786147908690071f4477c46a18d422782195c8030655305e1478c1686eb127c1ba43bd804e0ef2775c5691dd540be18190fa8ba31f742e8431d89920c72662c52d198904be007812e853b3c1414e4c598c4231623c5c78b205d18363e2860c93db00244f64bc5894e2f1260fc4a3183d2e563dd8b9499b3140466c50258fa2409272fcc511cbd403e2bd90fc9fd317b48a94db3896636ca79dc14321ed3ad6107900e99c3101475a4c918eb23cea224c44919c12da618391788eef15ac3bb47db8fb62da25c7c797171d253e2128c9087d30fa44a749158f2e2452502c3351fd101261078048853f0a7c502519580f601f418851938d5a17928c8c14b0b51463e36e8b3489571a94255518d96022b1457a8b0f161a4624558518ba2262a0a463c8c714e545668ac8b0aa3131a0c4f451878f9231926f7c74b1bde112a8c2ca930f922b4a8c1ca6514b61f24539515fa2be29b28b8c7a90f5a252437d91708c37460c30d861514a1460e55a8617148146063f5876ea2ff135c8bd517da15e3bba8bdc2a50ee945e68b98283143945de152876ea2eb38ac2d750bfa20e1ecc09d90bf09f213f41d583f70d96178a794c2a51e091dde25e848319ce1fa450645bf9002135c3bb432b84aa0764794818d065608342df517384f209f451051718982151c09d813f0caa13f28b7c9e5156145b657a875515fd45ae5528a7322d3415c51c516795fe45963ac8a7ea2c710141fe874a9a87186c525437586ea10ec6a1516195ea1f7454d515f94b61f74532515d95aa29845498a451ed62b628adca67147635f452d515994e62aec52b8051147138063fb8c3c928b09ec1498a1e80332c841208afd146e380400c8944a2af13e427a8373216d455620286ce918f2b3c57088c714710ef6016806d0779454e37186d3163945461908804a29f148c264846aa29b0d2455d514995821f4456451478eae2b528a2c1530191449e8938e74a21b11dc44850f9a1f2451458f8afb0fba44345505145a1f21f6c8868b689adf14b46b747db8fb21f6c57c4b6996d22a5a74bc6c11d2d450e5b28d58a27f1f6c54d513b84f629ba84bc09d212d44e617e82ff1ab1448657b81531461445e57c8ac9153e29b460f8a32a22b2b5c3698ada821b) (q (ReplayFast.packedGroup 6 0x47ec377c337005913c694b86eb1baa26a40778bd6892747141d585470c76180c2fe86f7140207b4078825d9bea0b02051c54704ba028c038838905af120424484c5016d028e2a380a3254209742788635216e419427c92a3252509762a380a325420b5c12e8493253e151c8998c670cb70e1459c449380e60eac31a8493120a178c20081ed0cb5124e37f8e55070a26a212ed2950a8e028c95082d7075624149528b5d09fe3f24899925900124a9c32186411656423424991470efa24cc12e88e30dde0d2455e8ac1159216cc7eb52a796ba3f24949837b211a42ec24991471a7a1bbc4978c79031a4a9c60e825d205a0d247d752a78542068412581d0a54b18d42f19293066644ca94ac2d70a8e028c9508fc919ea4a8c8e392971f9a190494a52a38c6a4a5c7ae80ef112619cc27e52a18f1637b63fb8bf485af151c6f682d68ddf1d5c55442d78146151c27a84f901e21bbc85682d7226542ee3ab8ad885af3e244208337252636bc31a818b0d8a0b5a377c4f901e2028c7c48fc90a8e40e4015802d135201ac30190bb0c6a4a2a051c5470dde35ec95080a3238e319c9528db925454a962a38d7b01461bbc278cc672542471c27892a3875644cc832833907ee15344498cab03d913c667a8fcd089f002446640a38a8e35ec95086ef01460e2424084c1089d028e90a9133216e419405184f125254a8627c90b7a0ca42da298c3850059113e2a3929f00e601c4298836f226644241c283b3089d4a7e6dc9215238d37b66f6929b22654a767558ab2a53701cc03883b309e94a665678abb14e6295c51c8bc516154a5e67a8fcd25230024948529580124a2a949c6030bfa08bc3884daf8c8636ba948c02d20f626a2945cb2b13521c0485e9199209228647c5800b0a2a34da278cb55242a0ce4278894b25131c444b152518daa2b1a75cceb915fd48562988fbf16aa14cc5a381e924292dae6638b6b0d6a1e4a678cb4719e147ee3018a010bf91bbe2a386350dde233483286030bfa494469781a108460f7c38846ef8a8e18d48fd8805251201cc94686ef0a8e2e8426d8d8903454a262a3863523f620143b7928b1d620a9c8fd88050a8e4a2c31a929107564a4c48292890bc54a4e67a913d00d60dec1ab8986a523151c31a84f901e244f40d084f50c060cdc035528b8a8e18d45d084db1b124a2c7365227a072428a8fdc5470c6a47ec9468073244e068a947c423083e17f2946c5ff084e180a913d22509f213d407783dd213a499a8fdc5470c6a489c94791fb0c6a4a345aa915725130d5c89951fba11e1ab48c992890f1207fc8fd867ca51f4894946d28909f203bc5fc90a30bc54a263568edb0bc60d847df52278a8e18d494492270a8e18d45aa915725174254697517d8d5a464c8be85e2a513151c31a9225244f4a2442086c3244d4a261c5802b0c05465e3e9890b125e328440e8a4e8eef2da48cb45478a8e1ddc6b94d45884635123bbc7770ea54a1e3fe865322fd4a1620f83baa507185c6505281a2b629b293fca931a871d7c53a42e5a4020b92377c6ef06ae01b260dcc1b1a862aba93ec1db0465123e2478b0286571ff4329832b22fe00f26a1cd43160149de3fe9276a4f72b345848ab914e229545e28a36a4f33fb46d38f8b233242f45e28ed4a4ef1d242da876ca4eb08340c652738ca62e42938c75f15bd49be8d08ae0a2070a8488151bb854605848dd526d83d23d7433e526b89ae007432e876ca4d31fd48475267a2ae178c1fc8058a45b015c1fc8b56a4071d5456b518d8eaa28ba8b8c69518bd45be3aa8a9aa2af17a410685e2a20f2a34873c7551505414613c921299eb01a45d3c06f00e24742492c2a51b6913de3fa8527193e41442cf82df1f7e0ffc5b685c70b8213dc26b81628a8f1d4c6b9857f0a8e130487383791199151e3a98d730afe3e4c2a387e7075e45c43b645478ea635cc5d38547124a472472d922d19ea1d745628af5161e45bc58945478ea635cc2bf8ba7217e396c49285470602473c6c7922d0da21d748c650bf80e22d7c8eb910699eb480c5614ba78afe1f7c6a0908f0f5a47ac5d38b7708464942492c7531ae615fc74b9157075633d485f892524ce475c2a349258ea635cc2bf8e9722ae0eac49252679f520aec5fd526589060e0c01450bf9d2e473c4924cf58ea635cc2bf8e970c9a491c90f803d217e33d403981a703aa1da486b8423084e494267ac57f0a8e0c046c787ad1402089467a50bf80e2475c85f4d239a4629a2931c05500a61b3a930c4c50901497e4bc89c3140e20e24b8c971137627fc41c4925920a06242f285dd16ad241620286ca919b00b40148488916f0de41a9489f924a227c46688b3120a22dc02888caa4bb431c7f8525b84fa32ea92cc07100de03c403481e703da0fdc674478b8fee1e2c2cf52578ca6491a3a5c74b0e82089412b52558eb229da929c18118ed365670c80b71b29494685b84fca49f28b482b8a66a47b45ac59452218902120c910837d247949369268aa70946288a926c49f095a289290fc48109060dcc90f524b87860f041fd844ca493195c923c2a512b149165488a25050629e291cd2391539490e5798af9155a31ac57b524193f2075230dc61b161e29343168ab0a47f2a5c57c8afd15ee4014532523d9ebe337627e8cdd09f130e62518c38a4772c6c5388aa31642) (ReplayFast.packedGroup 6 0x2c50c88d30d0a1f443688bd70c1218d432086c52332003421d80311a621c8427f890b08e6212404680c4973b304c21d8f2c862f192c5ce42258a4613242b78dcf062e3eea0b2c6c50019044e08985831f25044e6e087eb02262eac004821b193a335a089cdc1193205941508d2b1f7612dc8de82a10fd60bf4881824b0f5a0ca40898e2082cb24b46e08c990fd6497417e806b1b9e1eb43d5857f0da208946e1838f02ca48446fa835d1cd937d648b8ca30c3642445ae8df51df329343ad8a449beb37d47f5875d1bf60b342cd4df595622c3457a8a6908761f4479f82cd0e41059632e8e530bba13b4239846b1fb61dac0b24dc399320d542669084925b37043f58949233e002401682af1f4e24b2247c63b091d37063f585851ff536b638090029b470e2c8fd4367970a39b40c4805706cd2f6e3fa876c93db4a3c19b91fa8b6f0e1c9308cd489ef1c0433f40e18a8e028c0708585060647ac7c98d9f1b9e1f7c249c0f10606161403784f909260eac6cc40e18146151c070863b0fce0dac4a4848f8de63d62070c0e10146151c3f582fb1f263f8c2bf8583227909765518a5515722bf42e88a3681c3028c2db857f017a151c12e86410c8600fc31a86090b06153c27b89ed0602473c7f187b50fbe1d943b380e1194649ec2478bdb15822a445218aa7158617445124bdb96ba368c6ba8bdb16b224c473a923e9b47371c4978c7910fe2f6c6fa8a6697b731ac5ed8a41030229724f6c009209227e485e80911f1646646d3800b005a10ec3ee8fd911a61a0c63582cd1a75097605185b70b06151c12e87df12974a442ddc3011fc5097627b80a30b6e15fc6d180bd0b06151c9488709060201ac2fe87ab066e17fc11381a1007e09744a585ba84bb097427d494b81de36b44a58f8313d9368e05185b70b06151c9488d0f8e12368c03545b78b6e151c320863509ee151c0518c9f1a1e00248248085217a02447c5919900161b4437e87dd2312234a687c0a30a8e1c1c036865b1a82319a64fc3011a1d2dbe49f8d3a80332a8c52a8019157127b63b480da929703bc6d6816701b916ee26d8cf68b6f028c2a3857197ae15b485b8d0f001115b638383850bf913de05185471df21fa42b78dcf0f52308c27b83010da243248ea8a190012234c00586850fa615b432186350c82369c8ec91991afa0b34635456d8146373c2a3856f0fd2308c180929089e7033c01d410593ca2a02051c547049213cc082806f014615c42c0863b1b8201a43ff863b0346180c1bd8c19049b48243b741058492151c279863b0ffe028c4909231020a1bdc1268c451b8616ec8084525974632da1b7c40106dd13ce05191a90a8e028c12484f31c0214942b68635239a19043048fc90b6e412404290bd143200248cc86d10a2a27b400585b9887634c22dbd1cd0c8621da2b6c921246114962a3856b0ada149432186350c82473401f91bb24f114962b691fb0b720412279c2490146151c27992a105ee42b40e2842512c62482279c5470a4a18d4362800d0492028c86c91330cb6002427990650b2513ce17b8cab067213cc1e98ce88a4b151c0518921216e42b42da91fb049200b491883371002149419385b70ed9149612482d90a4a2dba124c547014609248d4863b17ae18ec490800924621bdc2da92769243109421485fc8493471c8d180a323520922293cb231616187c55d42498a8e028c928824924d2423c2c987651ee909262a380a324a244cc85685270b26419486a8cab0492252c1608b5525123efa124c54709de13cc490833908060922293c7f50a4e327c7df82b525130f4c27d525197ae48c48fd87f50a4e0cdc5b78c9ea38f151c8d192510c12190c31a90d925164734944806907be3b9c8e38677001a17d44c3528980124a22945d0d90a8e4944320863511aa42342a386430c6a1d641fa85331239473638091cca513024476a80851432369c00586d113da2772928d0d92346028c2a392312352028a91dc7810d2a35d2918c59320ca47ea8d4c5811af516e638081eb0cfe0f7c0164105820a2f5a2dac225044217fa115c5b50b721db2113c227045617fa86cd0d90145468e2a380a3084a10a42fe807312c5457613d8a84a28f48ec584512fa2ba2b6a7ebd25115913a9e56791a315c137d68d48ac299eb07a4355867897b740b494e40a38146151c6bd906519cd13c67538b0a892737d427c40a38a8e124c31d84f10926028c2a3863b216e04fc07884fd00d20cdc5ed8d7a99e30a8c4cc44938146124c1ecc3d900d9124e05182bb0a8e028c67a849319e213f427c83f707c60cdc7eb92888927151c32086350926028c8a380f1057a44bc81c91c7169d44be7e4912ea28f151c320863509263f2427e83df00d244be466928a99eb028c2a390b719ea4a4c078854709fa0cdc89950b7a3f6020c5bb85fe8927028c249854699e308c43884533a25e48c2249c493057613e427e853319e244cc19b928904623f5e116860699e30ae47008cf11c3601a4182449397ae2ce415d853309fa33c419b92928147028c2a3863b092613c637a85310bf9124e24987ff238a151c31d84f117ae2ce41d5925923f600241bd824d0dee46922a6c0b902d60512249d1c50a8e18ec2788bd71672124c19b81e709fa1bdc07785ff0a9a088420283fd0e892f5e015802d0c052ce627a84f901e2)))) (q (q (ReplayFast.packedGroup 6 0x86c465c57f09f213d464f80f10766233245bd28f1aa6178c90092668c5318a455743b580e20ed23b5c61f160d196e3f18d6e82671f8409946498e12400a2edc5830b0a02122dcc65b0011080e005835d001247ac18180f11012006c67482030bd50ef66a586d102060ef22b8ca6514da325c52e454d8bc6455c670884117ad14ae0ad8bac877b2d742b48ab715f62c7c5838b250c3e16e210dc00b0961024658c8b070d162c92013c1a120bd002e00584cd043619043b687e91fe6024464f802700e21c1c0434027877a0d54013802d24950ef6235852b077a11341bd83ba8123086c00584cd0c821db42c185850f42343c7ac400b8016086c2bf8f67070e3272005c00b04361bf48e78fa71352176c8e8400b8016024410d86351d2e2f5c1ae91570bd2178c7368f330376320c2398e9f24020282048c21b0ae23c440488f1b0016086c003854d193e19242b681e68a9b002c04880070436160c2c2854c800f1d9c00680070d8915c610d809100161da43b5892d23d6153684a91fa8227068430040918436044c3f389490c761bcc8f580908227086c8a7800b04ee044c2a68c9f0ae23f0c235847116ba396c27f808d116e0a9460e88d303461d9c4658b2115462bf455c8a55161229c41eb843b1a7639cc48448cb91962a7c54b8f811531232e84d8bd918c522de2a68571210922ce7818a64903f054418645718436002c3b4876b23d615c22a6c21b229e002c13b81130a9a3f0c235847116ba396c27f808d210a0a9440f88b31e7622dc48748b398f61eac4599135119522de2c18f3b23aa3c0c465481f983a13bc27f81131cb62d742c285830a9e002c13b821b0ece1e943d08f59044e0b04161881f247e1e145908adf15722c2453883d7196e39cc46e481f925e24cc43f88e304da299453688b714b515362c2858304361da43b5894a8123358c7ac400b8436002c048863502cb0d745eb409180163c6c10d801902ca118c77384d1007a3eec08990a3168a39fc84a809082cb1dc43b987df02c9024610d811301221c24180806b18f61d942fe448f8c3e05da1dac7b30276337427e83370bf900663f38e4e8017086c089800b0c6a32548ab876f09a239b47998b3b0fce1e8401e905f076a16140d092408017086c00585830b0a00641b5848e8033153400590850226086c01e85830b0a39fc7dd821b0316122c2c2854f0226024438483011fc601ac3da87df0eca27b42fe85ff044e16d41b8818f00320846774847280331b145ae8c1d09fe3ccc10882c300321e144978931126631e461a8d1711c648e440f8a9f15f232f4519481f9b4e174c40f8a97151e39ec510481f938a207c69d82411e7e06d41ca8a5c9b4f2bcc5578e7b145902462c285830a9e176c7c58fed012241246d38eff233139fe321876f0fce1e849208d1583423452005c21b00162ce63798b748017153401e8b391f76086c0898b3b11a6014c050800b09fe11ca2a6cfbb0436044c2688e7f1aaa26d42c2803f1f06406a005c7df0d8a1ed4029818b21d22d7464f87b30da21c1c8a3854d00120244631800a91a7086c64f8113125a47ac6b787a91f1600240488da71daa396c36888d31ed6002a59cc21b193e3eec08986430ede1f9c0ea802b205e15b42978b38a05f15c4808c3030a9b03c42a64f038592404273fcfbb043617b408984d11e4635543b98fc308d611c45ae8e5b007e13fc0468f0301c61ecc36891471cfe426c54f4e7f98c62a5c73f8f81951e296c4bb8a3e98c730748cb8c7918c624245f68b4b21a53c0e64d901a9dff17440054c63983a2d44390872322b6318c79f8f03149122de5308f8114b9207e5248a451f0229022eec28d1435176e2c185850011086e10d87df123e1d4c2bf84b71ece22dc3a9857f1716086c3ef87e7217e3bfc7b384b70fd21ed4089921f243a0dcc27f881f124a386430d835d205e3cbc6c7808d019a1b442ee8a9f152e2a3c2ed8a9c8bbb426c8568b0d150629a434285dca15b478c1648ccb2425426e5438f2d14d9207e7b38b8b096e426c797808d019a207c30489589dff473c7d38c92903f2d7440f8a9b153e2a5c5478a9d08761b4c698481f903e3bfc5418a691e5b0b248284eff9e5a42b41648b4b04f23bfa856ca6514ce31d452e8a6b0e7e24246b44f2d94fe29dc52c8a8508760b24796509b8666192240fc81f14d94246266908f8c96349a831cb0f0c3634ec52645dd84f20b243b985dd08d611c427f808d20233bfc5a5500798f21c327f0cb0f1fb71d745434fa78b061c0c6a74f758012009a64dc1670222322e08a846e903f0b245878a87160a2c5c13c8c9b1916207c4b745598876237448485590b5a16bc366855d23cd3cb63698d809b831d6c53d43afa482280490d421b875e086c3d691f90afe1d6c8fe421b875e473c8f58dc10f521c0c5bb821b055e1d6c84d4e218eda1dbc6fac4d1054d351678d867e875f0ebc2c187ad1a8a1ea26e1c4d100390ebe6e183af0e1e1ea486b91be875f1d4c1d78be29b9f2bd43ea8a9a9b87358c11887ad1b8315fc3a94cd7800e3f0a50cce41058127e62968791000e3f82112c4cd200d044e3f58dc102263fdc496800913f208940168fd8925b160c61142258fd6044c7fb8bf7242208944968dc1193200247f690491b4e00b41578ff120c602c414389a9001200b415790630932) (q (ReplayFast.packedGroup 6 0x40c26782cd01be0af416a84ab16750b5608180df09620b548ce836f0df20f646c742d581be040c25882cd0016352c16a80710e0e109c6f38eea85ab0b346a584cf07561c3a15ec0df020612c4267800b05aa2cec5fd8fa9239203bc15e865b11c90b560818b0715f6002c56580df164a145425884cf059a2c6404882d5233a0dbc03883b30902122c2218b1118be152a221c2cd099e040c00580df160e2c6416a919d06de01c4633862887672c1c39f837d16222adc30783b286df040c267800b0926356216ac00b02062b2c06f8b2515f639d449888ff0962133c1668b1f1a9627943688ab716fa0f1c27e80f11ab2109c6f340df82062bec25884cf059a18941b780df05aa1c5206fc4b1059a133c08186250c92002c6ac80df01e2419447284fd175e12042218d53016a184a312c7e10c490dbe3248b19160e002c5658b1f0d061d8c5d7866b06de2c448cd854b9bce2ada1b7cd59014e152c550800b15960dbc51a8f5f09f213fc5378c1f108e2ee473c466b814e152c550800b15960c0c5af80f123d602d436884fd09f228d41e3878914de0b0460f81db108e23ec3354763963e192458c800b15961cfc58880df23360df455b473f87120e1c6ac80f119b91aee35d874489571c0c2558d4a87b30b341ec46c78c6617f2346c38300d9196e6ea8b4e8c5316e403644a995362ac47528a4c85ab0e2416a436f8712120403884c306dd04fe2548a25094228aa09dc13f027602f45d743ab89620b34267868d1b1e002c31483ab0cb51a36181844e8cb7324c5c18bae8c27184c26f46498c923564181865a8c931c0c32487a88cb748545b5464987ba2d1466387870ec50eae07884f907564962314c7b30f5a1bcc4044625a3d6450a06fc70f01be3562311ce3917861a3230ec6d91ca1170e09783a486df01b4005929b06de16e21e1c5c3163e0f0c58245c393923d3452945b3894a2c7c582862315691296252876b156d15365608b3d15e5133e00580e1098f0b3464f8746894b1874314444396aa2102215caf5161e2c4c8138b0c87d33bb48f843e384823c9a1dec63523f508b63218dac8453002c2a387050b0a160c2bf822d045242dc7ec867f0c8233921dac2d906450ece57d8ab7164a02441a4912716310b3600580e1226d084e1668c9683a33c3418741138c721922069c645022502162d98ac88057490c560400b810a034c005856f0fda315a005c02b001627b4069413380de01cc85b8d9e8017002c069802b02063d3a015c02b1296034c099800b00561f3c3da85830b0a46746b283bc805702145d6802a817b153427e402b87d2034c05e88cb005502f600580d3010a12943638c108057170c1f4800b01a602f4109852f0c4a00ac37c9011217100ae005808501a60fa410980bd0b86037c1558f33094a42e422181d1005642120e8c03b077e0ddc016402b888609441da87450762083421581d1076600aa05ec3e90016021406984a5099e02f4078830301be13f43d6854d0e720eea05ec3e901a6021400584a50b86133c1f1852f09fe04cc05e40df86061eca05ec4cf02ce42e422183c50072131c6f582a9011a02f406f44c78206131a1f1c4f509f203c41d9865b07c600b47ba844513a9196e22192848c4b021425a92208b87034c1f487cc898f29bc592809115420a44781421387d2084a252c63d0e8d1106379863d0c010fa600590c1010a286400590c107d213b4042800b00d6318c3a343f193be3cc44ed43e98b0602145cb8bd908e6042c27d83e3066e021406986fb0016387c3a343c38c4a294214bc69514d9034e0698fa701a6475c00580d3239e42e2109cc890109058e1488b3114dd042614b895b1439034e042800b01a61ed4084914b0ad2148c26384f50b8211046a984a48213084c1f840d3810a0fa4291856f098e2f54792865b09ea1b1439f8d53001a01c4220841f0b82170c1e187f10212058c0698f408e7f0fa425280848c2718dc8ab454d883e0cdc66e43e99712002c1f48747010a0d8c31b854c87d32e24042839100161154270810316322c7c57d8b070d0631ec5928b790c262c44369873f12121c8421983e909fe13d427c83c701de2df447e8c791f562e5a1f4c81d205624c447f83e916f9322627c80ef172d2de60058b25163e327c6a586d10e0e356407884f909fa13fc1e3881d16f22df263dc0850a5a13e48518cc4975b0d540058e289713002c89b43e9869a2e241f44a1986aa01aa364cee114310fc6296878d0f222eb410786c887db0fc41f685a498c70dec19c4bd980aa32225ebca7f143e451453a4bad86be0fe466284fa9677475c6ac49ed8dda33d474449a99e3213e24a5c7b51ade002c67e87ce810b002c042490f88761b4c39048d3849e378a466c75b15b1036e01f80da91971fbc67e47db97f201643c9820b0bc91f3637d83010f6518ae18087ac87a73c2c1dec7cd209102160428746876b09440ec820d0e89086e3ed90d084073dbc3c840858436080c37e857f193e353c5af80848407086c2bf83bd04061bcc3198d8f17c20ed485b4203877a086c31587070e12234c2bf9065119a12241ae81e707a6002405a854d167618e4465852d040518ae10d88d30afe002c6a5852d11950ef61de821b0de615fc64f8b5f0c5602121dec21b077a234e8328db2877b002c469852d043615fc27f83bc91a7) (ReplayFast.packedGroup 6 0x321c23883650a912dae0a880fb062117c61208615087600c40a985af11be238461a88a71a2e32a41d185f11d4111e63be84791d152d1670e8590967b39541c38edd0c6a26440dd8366967713247a0444b8896015c12b4b3180a6152250cd121153927b67118b2893c32b4c56f850515a127565b890a293932a2c3ac8b2893633894545494b9c162ca24a4cae515de1a2c574492d95720d24584480d86922032176ca7d05da2a52408ca2715a632f454946a18b6a311234fc067019110d63e68c3700e202da101c537040510c611381a2861b29fc2aa8a7c84db12dc136846f08e210041b48333129638ca136c4b704da153c7b38949210909b65f187b5096e1dcc15082770bce26c41368b2915fa28dc5458a711546054c176892d061909b6136887f125e220c47185e7096e1dcc13b82a117c61ed44d8869f1312274c50b8aa515fe2c2c55d8a3914e62a3416484ad02a637dc21a85ad0b520bac17484310a3620dc350882a8d3f2f8c3da84b70ee60a840d491c1123a251c7b4875916e6344c4aa89e3143e29fc34f851b10222782136c5e7096e1dcc13b82a1011a223c4a385e7096e1dcc13b82a1011a223c8e0892d04d926c6046889710fe223c8e0808d112e21fc447826d125a251e3ac8a74925b0b24894488f954a29cc7958b288bcf223c3ef87f5125a491c4a38fef0bce26c429f852d096e275449085910282272424249d5896e3d9c4e4c38706d242124d8c5e7125a491c25b89471fde404c643895b12930ccc4a4836892b712144a5c9030901252602a80a08bcf12dc2f3835d1c31179e496888f202635ac3c385e6928f12dc4969247210a24b4923884106aa3272420c4b7108124b6447864311cb1f7c6b948cb801a3f0a463c4ff20251dae3b587cd896e1f32447c4b7044a2f8c6e18643108342143b587cd9eaa2e2a3b5c0b70e2b01c40a08c371ecd0ab651c827d0b9a21fc61a8c7914ae0a9c1568181060e32ec1378acf011a1c5459186210ed61fdc594869519a63a2a3b5cf3f0c4206047258fdd16511c5631487ff1576310460c8031111e2c52387c6530ee51a3613c87d31e0500ce01989228cd71a5c82a40338722037c5678b0b11861c54019866b15fe1c3c0c0868c8e1f230c5858acf0722037c38a80330cd62bfc63c8b8d18821a363468a568e1b0384578468d88ba116404d85151472454c594466b80660e4406f8b0b0cd61a345528b15065618ec2df929880671c541c880df161631e4591852700662bfc3868b290d2a174a019cc79159e229c21d83a5171a31e40c08183151a174c43f88c3142e262434086951652116427f8e850f26209c16181f700651c3663c8acf161631ac58e87150722037c43f88c30fea0b84552870f0e1a135c546876d009a060422c8a5709fe190c3c68b150d0234e238ac39118f21f3438a85270ed62ca238acacf094e28e424f8aff07223b042458b0b10fe1fd438a8dbd0e1e2a923e6cacf094e28e424f8aff0722037c585866b0d1a2a9458a863b0b7d1dae56784a71472122c1c880df16162c8c6218695162a3a2c2558a568e2b1fd46de801d151a2a946428a568e1f2c2c5678103164e0e4406f8c7905860b24594870f1646149c6358b1d0e2a127c57f87638fea176c39fc7910d6a072a38ac2c3118631e422e845904ce13fc6e48eaa8e1f0b24594839101be2b3c461866b238a2bfc578849f18e119ae3358acf16160c1c43f870d250e265452b470d90fe46aa346cacf118631e43078b8d0302295c9438a390136129c22e466b85921fe4594465b8c82192c58a8b0b03021c32324c87f18c22b3a314c7ff1819053e283814e8c4b31cc5778afd0a022b32309d24d155a129c51545df8ae640da2edc7f50b7b1e3c3c682dd03951636321876e8b0b0dec016458388ba2b3a2bfc37b06ae0efa1bbc37906ee15be2c6800b0b25152e20285448a53161c24044f9801640c2267c6370bc5131e3c683ff0b9504be4628bb9115223741d2812f0b5d12ae1528d548893028c5398acf151a0a9451c809b05422a9413b8af109562bfc5ed8b290592142c63088c720a2220c3da88d51792301422f8d730676037c1c0844889571db4249c7b514e62a9451c8acf13a626242ca815320ae140484484a31652436c74088c917721fcc2ab8885104623745918d61177e31fc8ba444f859209043e98e9d0615110e3d087a302890eae01484848453002c85a413b83ca19b206fcacf229a2c2a005c00b01c204ec06f81030276473c59d41578d5626c43a140df8e06037c2b78f8f1c1904ee114813b00e2037c2b7815718060eac3d44157845204ec4968946827704ec25840f7824203dc0ab42298206131c6ac91eb098e040c6ac84b101e208a21e9c5290cb20ece0c38b868277037c2b784c7045203c4227868d02750eae5bb842321ea2ebc27e84bf1ebd091e38487a88453037c2b784f9017a16f4240413b81be15bc1238bae81bf002c06f87b502760eac2a38f9b0dfa1ea411485da87570ecc09d80df0f6a0eac2b483d321c90eae09d80df0f6a43e42c18585187a0eaa1d9d1cf0277037c3da800b076615fc3d487ad046204ec227894901c20bec10d43d381be160c2c283d287b3122c7238b2a8767002c07084b087573564830904881bf002c07080de86df177c49742d5866e0e2a166c75f14ed0af63af8a9281bf))) (q (ReplayFast.packedGroup 6 0x217c42788851a7e307c0648d6109b602a40568391006e209442880eb09cd0f9e41488bd09ca0f9c1e5843e888b1a9c376878f0e8211147df4de181c2150c8a9844c8f93038427f85431e9a0fa42268f5f072b17646ec86530eda122c3b782770bb2013c90b9167072a29d43ac8aa4872b15b47f6918322ee1f2404d815315e22aec84488c511922ee45ac884f110a237406481f70b4e0e541cd82c30f1e1a0435b8e068adb296450f9187151911361f48f4d09fe37841df844d009e15b45438a7514b2287c3ee8c648adb0efc53f444d877e29fc1df8de107d23d3427f856d089a190c2c6876d054a136a2b6d087143e2a1c53a8a5914f61f747d2444d877e2a0c6e083bf877e11340278752889b0efc6f083e91e9a13fc22692171ed207d47c08fe108a61f748f044539cf22ee446e8c6521fd11363a983bf81c2190c2c6876d054a3fbc26d8d7b20060efc3d587ad0e0e15bc2a1806906f6180c71e81c30a8a3efc226857f1ae21e3a1dfc303060231c43838f5b1846109420d856d04b6070c22983bea007190c37e8c6d045a3e6c0a180869fe31d7c5694fef8b1a0a941f48f4d09fe3f7486e8fed8eb2436a7eecc251f523f0e181830118e13ea66128fc29bc33ea46f086430b1a1db41528a7909b61d645678c2521923f0e3d68fe30b1231c27d5c7051c493ea690b8f5f9b7e29e27a7c90d0b490fa67a680e10a8613fc2a78f4f1356297c4f7896115222b0455f85530aaa155c2a88acf157a1ea43d690c9242e013c2ec8c25180e1b441738aa7144a2b248678ac5158e18547b788e111ce345c41183e9058e37da7a7c54f1e9a03842a184ff1e9e1ea43d6823105ce0c0c638870716ca1d4c90b8f55009e3d7c4648bb9109e208c46e8f8b1fc207d40608fa794fe3da63ae8af483eb3da450f40c1a3c21ddc60f81531ede1f740608021025a29dc1878df70b5e2efc0fa91f29f1b1d745874f6f8fba3dba7c5ca6d143a29948af8a5b1ede29727afd1111ebe3e063ae8a689ebf3d7c73c8f698eba28ba7a7c54f1e9a03842a18e351eaa3d3c5788aff14e6013c51c9089177223744648885109e2bfc5529217157613fc51c803d183e029c7ba8a8d24b607dc0b982c31ed21e3a7bacaff154a43745918f6f8876331a7b4c681242e2aec32986b70ede2c2c62f8b1517c23da40e08f8d23493da60e987330bfd3d3e0708f4e9ebf116c22c809b0a9a36245154f55a42e122c00e86129e9f1d641864f4d81c2150c16d8d5f0fee10148118bf505f635ca7a0c8e31cf53cee16c87f7241d3c9e2648f25976a01aa78cd03900d53c468208d00875f14147a38da483ab075403783ae9e1b0dec1aa83ba9e170e1c781c4810ae611fe242847f09013bfe51c86d5146104fe09f90ca90ef21dc6384ef1924247ea354c3f91a321aa2775c77d16513b565858af30aaa2b92769c70118e13af617c8c709d3b17f4884929289bf29f42808a7e89131224241838109bd01b636a8b1e80d701a4036806b18e11aa633785fc8a6314c463844478d52111c3a04e9785b20be41934e85959e295c51c8a73052632ea740c18104f632ec5db89729cff0a8c26287749ceb18ec8d34db989ae2e4a37bc50b15e11bd637b86f518e12fee1c09105213125ae5fd83dd0afa13d408786ff1b7225ac8718b4722a939465138a4515522af45e28ad49c972b943108a469c732bac56d8a6d14662be459084990aa2054c2828ed31a2538ce3f88ff69c5b161c2c4838101a631c20fec1fd04b138a6552800b152938962c4858718e138765498757154936ce6738db3090938361ae90849c1714dc3c84de78c9a46026f1c43b0fa214146984bb198e215e45d84dc985f61e2a6d9c577016d369e3fa853d8b7a2fe429e82df0f212e663168bfd115232a45cc83a09b1f1fa43b6404b8bca178c0dd84630802012a6c3c6ad1adf1e342f18965880225926b1ca871502182c54147198e321c741884d59897a2f6a630cc6103ee29d26abc7f50e7d354e8c28ac89a9f100c2354a238692288a6a5c75f150934a6235846f08061c2a670cce11971343e25b83810c8233ac672ce2d249533865d18d0899bb1f4434a8da4998f054c25685ae998b0fb422c4cbd8da64a0a658c6ad1de11cfe39f85bc992714047404c71801242e244fc6390c0521a6434826a8e7f2d4c39f402d830239ca004cff121d600240168c9d18e2130426284bd192649741de8643113d324e7f89291218d322626d876c8c5313343144c859826303c658408b8116139a63dc05303d2386a638c009005a324c24244ed88d613b419c4c67a0da472a62bcc7d177e47dc1884c45988a1dc2626c2a5003a31163b98653100930f62388401190d302e3758cf4897712ec6054c37959e14545944c15925a1162225d1a50896419a4e8ca8f14ba11543da85951446028c00587df15562ae44e8908918523172350c6a10b6a1bdc626447f88fe05048fd40a39576297454784551446028c55585010aaa3192606c3490c4e128c21d8c1518d5300e21d86210ba23a4445688a71046242c78e879d1d492f6655f8ae313ca2bba5eac38119863bec20e9292975f39546948602975b30bc75e80b520d52e5e40084d31b0d0d46024811b06a12e26024811b0bd60d46200833506a201625c1c2a320b2355a5bcc9f70016285a5bbc55b0aa22a340058a7c96e3) (q (ReplayFast.packedGroup 6 0x193492385e71ab2184c5cf8223080e151c1dc8b6501462bac4b489b313ee2a545148aab14c61f743698c1f02a610ec30a8f6f1d4216b477682f30a2e104c0968f908147101c326924703ea2e7c11184070c9a491c5dc88dd1ab214047c588c91046213c2f386130a8e124c8f08fe11ede1f7422980a323b603025b2ca9b145e2b9c5878ac515ea2ac4388850117463dba2b6cb6922e6296a249c7df0a02124c2aa856c8927179c3ef84929433485c3ef8c168773088c58b8a9d14322bdc5188ae914d60ee42518501211231945dc855511ba2c742d787df242e39a2388ca2f15ce2bd48448a68880f01ac4b285e70c9a3564054924704460e1c2fe90d10c0636bc203871092cb1f7c7ee4407a15a1ab41ad8c53245a101a388c9650e2201c466a4965a1260712481c3cb1ef50c76264831d0ee11fce42480c68d7f2c0435f8ab08e9711541a48a231556422452e474381362f0235fca69149a2f1451746a7920612122ecc75b149916d6540831b8eba2c02111c2230c760c6c2ec8d728637088c31d8752862b296451e8a79143e2f1453b42f99ca22982111c7f304463dca12bc1811925088e18d86bf0d4e1d0c3f98c4f1ad60be439985b50f561dbc18a82230152095a2dac31b0d7e35ac3a186a7189e02a43a5889106361afc17c87f31c9e25942da82568e970be43f9876f0e9636ec4b2c3150f151d2e18d86bf1ad61d0c3538c4f01521fcc3b684c523e90be618d86bf1ad61d0c3538c4f01520be2193c7ab02861ea217cc7f30ede1d0c18d86a70d7e313c17c85d90e96259487e83270d7b31c42b786fb16e90c9e35e811500920a9c17f832692cb1fcc17c874b06361afc3a186a7189e1af48d286fb18e21fcc8f481431c091d2e6f88b6485f30be46b943ada41a29ca17cc7f30ede1db418d86bd022a1afc6b587430d4e313c024874b054e0c9c1d684c105f225924c7caff22b22b3a4b2cbe123490eb626d82f90e920eb470f42f985f21bd23a5c76d098a3a6c697806b070a46943798d7a81b7036c26d453b94b22a044c78a3c86371fcc3c6878f1f7e1fcc3b7805722c614ec29f83fd063602a43a547438d6e191c3f98d6e845f25943c64221845e08843a150d1898219041c08b3f085211fa867c4c11d5219041c088050f421dcc2439053016a0a9a2b8c2410e2e29743168570a1971fac66750c99ed64702863ca5d18d6297a71bc7ad05fe31c2511ca23144920864108f6e92031dec4868ea490bb2174480454b8f22152c3c746b394c238dc2ad800b14e5046e359811aa1831f7c75850bf897a363a672cce50901330e260864b19860e0476e841d249539763c68e5d0f1d42f60d187348af715e42bd4f019cda1dbc1538e9b175e0d9c1c290949d7f063c39a4ea58c5a3a921d4c3a91cd93a8e2608ea29cb310a42b744e39ede054c27185ac973f1fdc6ee43bf954e2b1456486150a8e2afc0428755159e1f7c5128a911582054c8678ac914f2297c13e896113de26ac1df8f6f0b5a13fc28385030aae154c3c687911f221a041618ebe877f433c5648a7911c2345c3908681077e1e325c4c6a51cb1046e3568b9f0f1a046c02c820b17123c0285cc67d03fe3efc0548edaa15b18d48c986ad1f7e178c3c990af01523bba835c643248d1ace359878d16da1004658457b8af631c2830c35b00d5415631a9266a09313245c8503d9e2a0c4281bc7fd10022c8c4358aa4a0631334693502f940a108c33c4e0d9616408c585845519062a340358e0d0ebe30b2811ce6d0e6f0d740354735a51a180c84a8e6c8b831cdc39a85cb026e17025e5c28d03022f2a126c635049a2e827a3c7f50f190ede7a3877c87631d6453e41d3854a074c01e83b1076e0ce2808c679084619f26f9c6ff1be5400e33c867f07f20f827f7c7a90f5635947f6c14318e13f4e164903c9ed3027c08d846e9ebf090431081b09eb70e244908f669e9b134476ac2a30ee5381e1518bc69bc31c5c2ca8aa521ba3a926ecc50115e1305e60b8acf0bce35ea60bc65708aa305c22484c11af533860708e34982f36349374bd98fea3f4a4a3c7690891150e9268a6d14e23e2c46f88dd11862fb422c8bd113e9113657583e997b22b92054c0e10a8602a43ef91c301c20fa42a180a90fbe459a1f4c0e109fe150c7a680a90fe611341f487df0926305c2b6c9470eb215b2249caa515e228e414784931519305e3da855515d628a404d8555152a0a3c0a984a3136625a42b0830d05da305c16382c508b623245dc882311ba2efc8ba43e9889a0fa4070854301521f7c3f987b51e9a13fc0d482a5249213144ac8db51aaa18246708ed51bc215546ec4de1954a2c8c55d8b1501be342424f843b1a8e317c0c1812f8d2e04ba670c7b519c22c8c55d803311be32e26ecc75515cd33863da8755117b2c3c5588ce116011f263aa8ab08eef2ad46848b048b4f1d54562444d81c2150c05487df1bb111166328a26887f1d5c53043e981c2150c05483e78fbe35ea1cac3f71a3102a67a680e10a8613fc1f4844d072a02a4056cff114fd02a63e480e109fe150c7a683e9089a0e543298717035237843e5927f015229f452c8a1f0ada444404d877702a634fc45f88c91772136c42f884f11ba0e4422280c90b4e00dc1f38a84815313fc070927f0f962da43af8ad114c2289c844809b02a6319445f88c922f2) (ReplayFast.packedGroup 6 0xe1c23f4d8f89fe3b3a67dc387175d31de63b8d12985719047548c211b1e1f7c8674ba9828642da279c28509e63f824cac50505923174615899489e71e5c1c88103163e19042798ca309820a6c75490bf14321ed457c8b2114da33ec6cc908b16b913ce0818b1f0c823764266899d1b1e328c68784f3175137666518a6d1b33040c58f8ac91b3237bc3ef87eb0fd22c8454f8af920ae28cc7f086410536270479490cf1db936660818b1f098237643b692170c12192c6cc8a509bb3040c58f87b50fbe1fac3f48dd916422a7c57c892f10fe37c45288ca314da0b24146899504d62c140b98a870eba2c3c86789909be30e440818b1f19f629b26ccd0c3164637c46ec892f18f236626f8cca31bdf040c58f8ea91fc137660818b1f0f6a1f7c3f48b2122461df26cccb0519a229b2302c5010692189c3024d158bce335a67dcab51416271c4be81a900162bac2828da5125e24c449a88c310fe23fc4118d15162e33ec13b82a5054228cc54f8a87213642240a982c9009a025c564907d062205cc63f82eb05d20914789890310f22c14438817b03de19b267dc00b15d62ad46d2892f118633ec6c94d1580162bac55a8da5125e230c67d86570ee6002c32b85950ef20a941508a9f150e38e414d8f8c99f713642668a3321122b2259dc8a110e207ba32dc6571646348c32d8a56924f002c6b9490f895e19723e4c0e1099249cc257c9a901c207143628cfb095e182432b800d001607148a7916d16ba2cec8868927202613fc3be89311a2e1f2458e8b23162a243c55d47c996ba1b8c3e481770eaa2c3a257c0e11a2a0a9425781c51352002c6cc80e09a2b071407089a9001634546ccccd70016224268ac0e109921dca67dc00b0f6a3f2446a84c9229e0a84006877499af12dc5f1877316ef0a844024b3b838a002c85249f9a4ea063402b8dee935314c44d480e08adb15b450f8a59051e29d24eac4b71af526a625b89148ad729fc5bb8a7a8a630384298856b122b002c6bd4739954a29cc4a58b408a63245432180e10a621db40e2800b1aaa0a8440287391e1a01a437a49158a6203842558b3b229e148c770910109f514c63218531106316142fe453181c215ac68a85308ad712ac321800b04da15ac2918ef28a63038432184ab0bfa14c40389095210912be59d914f0a4612ba255c4d10955164e26280b51f89163e8688c208a6717fc0e08748838b071407043158eb20c545404461870e17f20e2c52d1f1207140058e1d0a5a3e2400581c5154a2a741118a9f14b627e43da85e7096e404c6438a3f08c2023404f8dd9153214cc0c08e831e7d07160e2800b07ea2c720e2c1c50446002c14244618a5a41ba142d0c3164507164fc87f50a5a002c4ea84b709a2071423089a91dc2163c7c2859319f6028472080531b3107164fc89d5099a1d9425b88310fea14b4111800b050a03bc0788dd91e3613d42c7856f038a10942fe891493ab27e4472852d08d60a140778dd901e227e43fa88310daa1ed400590a313aa0ccc778864319ae28ec8648a6699af335c3ac8a3c99af1b547b5891c906327e43fa852d001629cc57f8cd708d620c414280ef1dc237645858df114ae084c55d8e0586aa01aa6f8c5e7054a35547ef4cd7801627e42968455044613443b28c2d0eb6335c58a4dd986ca2fe48064cd780d6335c199909d244e3b9c7784cd780d6002c2308e9d066e3ba24fcc0e119ae13444fc458d854a1632123c7ad1846091c6afc30318e1084e31682410d06084c79f459f8fbe167c6af82fb080a3cea361cf7d1ad61b0c8054db78fba2acc7528a4e9a8f060424f83491a8d04163ac8a77150e04145454daf893e34da6cac6471a7d11e6316834908f1356e3ef8b3299f30a34929893888f31a5423c4cb194722fd452b9299052618d45c281731459324e6399042945b2bfc5678af1192628e2511ca2314593276038815f0aee172209ac1350b91313e8c68a388bbb313c51085dd1439313e6278293051e28fa627ca5b053228ea61fc76d187e1dc25e0c58719f12da66578ed093e32a4454b8e79144121865908aa3146e2bf47b78ab8892729b451d8a1d14ca17c452e446595922a445218a25154e49142f844538e061c1463840c196422a8c51b8a7115fa2b344f88ab90946026c060441394da431c53343bf9bb22b3a1dcc3930d5a0dcc6588f530ced0e4e24084850282356c2c884210ced0d6e1ae8c9c85e7028c6ac82f308ca45f2179c6ad0bc6464c1ae82f28147179c3268d59248e01ac0fa80a30d5a464c2f182f386b60cd485c41f589820de4240848502823652051c5e70446101c2a38b9f0c9a491c6ac8b6501462b046a9924d077d03060a987dd08763dbc5d988df11c2212417983930191028e32692470bce35643098b9f0446101c2a383b916ca028c060845303ea42242098a9488a7457c5368c7514c62974280843b0c2a3e2c22c88e10676345c6db4413a112026c1478aeb155611743ee86d30876185419d85e90bc605cc3408721121621fc65d40c18446179c3268d59248e2e7c203854716ca1d7453f40a38446179c3268d59248e2e7c2038547077206a42e688bf119223e444280a315f228ac54b896d13f62b8c4e68a65051e03040b985e50d022fe4334866703e205b40c2886101ea0f2441740c199762992051cbb911ba232442788c51a2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42b62608ea907022004672803b21530a846aa50a79bf2330c150803aa14b135c5ed50a3967a347a84ec4c917253f4e7b78f5388ba2382731c635099a0d8c1e083c506fe424a5f4c4c917d134460b98f1297331b842688d1087f70fec7e9486b8c5a34ea370c4cd1c8d19ae30f843b1f223d4c39586e1106e19aa22ec29900622ff45cc8e6310d5019e22e806701892e463238b90a12743ec608508199ba32be6578f6ea0db0cec8424e0789b2381a652cca51681414621d81770e5640fc10c8836920f127c30f83490d3208fc4838909192d12ee2bb80b5097540ce2b09032a0870d247bb5041812a09ba7f5c57b0f593f6e0a0906c9fa7097c20c857309013e5e5808ab116262b144f28af48d3f1a7c22d4f9595fa10ec5904e678c6a399c57a4559892a15627a9c7dd23e1300e3e28c0292031f7448045f18fba17c277cc7d51f29235e00588d6916b002c45a444f851a113a752c61721bd1e163c28568921f243c27c4e99851e3f4a1ecc3d9092139f63ee8ea49ccb182c7324e2fa4d2071270ac6fd0ced380670081c48be30a642f84c57a0823b421bec37d0986121a5d8c501232126165788a8d159e2a94285827918ed04b609687528d4b2bbc57e855115bd150e7768e38825b0d6c060864d01de3d7407a86ad0d4a491c5d887850a8618944c28b21139e284c5388aef159a2bf451b84a3211223245dc884f10462374852857115463dec1478c1f18ca16bc096855308722a2c7c88c568f0b1ed46ee8e5a8a87030432692470d021a9435680ef06b62ec46b98571180a396c3128b650926150c52f8a2515222b040428f968a8715b472d86250f0a150c72d86250ada1e143ae89fc980b07d40354bb18182193485f8d7293e3154421d889b0b5a14147bd46b18eb62b42309ca5908cb1d7c530432d8c9a40c210aceed146503066b980c10d5a03bc5d8835b1eba03d43528681042a1d4c2b8806b065a396c32586090c4a1194776891f0d6227c404086131cfa2a424f8c9b714ca25b44fd8af514fe292454b8ac11ea609ec164868d089e1b7436f8c33012a0bac0ba8b368d633bb430486b1136e29944b689fb15ea29fc5248a9715823d4c3be827b05921a3422786dd0dbe24bc619809505d6230c0ba817d1d751ac6776864b0c121ac4040c64b14d22a6c7338081127e418a358d1b90c271ac44988d170eba08ca232ce5b0c4a30142ee8b65092611945908a5515fa2ae455185f1146d124e9268613158111965b285dd1cb61894232878509263f6a3c2ca6514562a5c04d88b2892717744e8843b09262a5452d8da5185227c2249c4930102415c4988d171c291ac65a58da514c50dbe56b8617148909665318aef14fa2a541b78080846728f453b843b1a750856060876d0fd61ed435680ef17620d6c312868100d639b4199833b06ae08540d28b2b04662c4c5348ac5153634cc5a5423396561894887891708b2429c461892f16963faa0d2ce2f0901030635680ef17620d6c31286a50916402c30d8259098a15c472d8465034a1d9410a806b018202dc84040c18ae2177435286ad1cb603bc3128f5d0d022d7c18180ed1cda1b44338833b01820b041618d330f09085638283671cda0cd474c41a58d4a09642b886b1042a301c0d2875106021c140f582328ea338948f480088ae31fac5d5900d180e16240044259a0160d6c5d880ef0d621abc35686a50d02096477c89170ea2396c26d8eed0c361894853857105b31d6c57a42598fd62eac12c82d8a01b1fac5d587a90f5a1c0c17f800885b31fac7c990cb05b2315472c500b8c9639b47c6c35700d53be672d84db1dda186c85390750c4a2a2c2b8cf8d091636944978931126a230c68b88231df242a42b88241051a11641648cdf06761d947364fc5828e0c427c6ca4714c62aac1208b4b1efb24fc3664f7b95fa2a8c0a98a369ee705dc6508a8e9c73396c71c8a9e9ea72be45328a4913ba2a5a1adcf5d0ea612dc1ad89b49917134404f8c8a9e77027c26880dc8a7314e47934465958a11945604bb18fd23cec181830117613cee3f487ad0f561c142bd4f0d8c2e34ea61bcc3715fd3a2e28a8e7896ef35545bb8ba0923336b404340ef845203847ae80ef0d623ccc27dc4fb07be01aa043cc710dfe021a191c405064a0c8c08a820900b111de23b85950aa23a2c48c4f018da2432a779c8011b793bb62db8fe09dd31f7c3614ecf813e14bc2374e9d811a3cb2745c00b15d5394626887729bdf3c6c6f74e27801a26b47134def935a389c33b48458a920fdc2028677108a0e4a016c27b0c2200b26e9c2811bdd1e463c882dd16a635ac3c647918f2215046e94d119a220d8c3c38bf9013e11d2720c635204538765e18e8a98db1bf47cd8c6d064e0c0443b4df19742362431a84d11e01376626c86410ee9366626887708b6f328c543828500162bac2db86350c862c145288d99164237643da87eb0fd22a7c57c82810a0a29b46f7c18118ed37667ee82849b33259414245b7850a13142db8c678fbe1db22dbc4c50eda491c5368a87164213b4142800b15d61fac54f82790fd22be428287b5059230cc0b99051011a1314528803f03022c1467d8b85190e2dc408a802901b913b6320858e855f13141518773192a2f1c2c98e1920ca16dc24282af09da32ac0068c670d8930ce619826a8493092423fcf5b1c32) (ReplayFast.packedGroup 6 0x1b8c3048b5d0cba243c0d4859b060e0a8465786d31fd2270c4bc8a0716062ba409a89cd1c261f444f28cdd2056338c6a9834701fe2b6425b8d2a995f0c1c8248b15160225d450189bf15ce04d44e68f970fa2141466e902b19c634ac1a380ff096e2b5a2cdcb5d209240843718f25195e166c3698fe916062a745188135139a384c4f2902b1aa60cec3ad8ad91e5e023463a8f2d1509166e371902120922d747928caf162a2c045738a9b145e04d44e68f971b4a141449889332056345c471833b11362b5c797808d18ea3cb42cd4caf9bf62c545738a9b026a27346d28505195d37ee3698fe9026a37ec4e6504995621b4c5594dfb9606384c5749081153913ce6fd84f2a05b155c2d54dfb8c962d7432090210dc6195c8168b1d16062c34527800b026a2ba44e68cdd125e31e46fd8a6aa05b192c32090210dc6195c30486d3162a2c04526800b026a2b9c4e68cdd125e31e461d8c74a0432c4c59086d316353ffe7ff800b038a1b1400680e1202635ea7ffc00b16463fa458a8641157613c42578a57038a2ca436284ff01c2433c7f5ceb919c6060418c4fe396ba2c5c590902120593eee210867e99f718d467d4fb18c6a178a7bac8df0aaa39ec1424f6d9eea2aea792c81921993c8e25b90849e3f1cdc8424e298e421cac0f982191b6115762a8855b1c5103fe21d89311266345c47187210e5607cc10c8db1048603fc43c855d20a120663bc88d5026a206278ec3630c9613341e283c10832424a0a4c0c5018e025c0a489029de70d742f54e478702391a752ca3d14ee39f453a4e9f80ae1b0403b4e478c6e34ba617cc2f09860e0476e8637016a1204214907a88fb15d423e84829c7b18d467d806a88fb11f42404e2f989601aa6dbc7a90f560c047124db38fc21b0a6afc271062516ee3f185ba85df15ec17748e78c0e0e1c70c482180d612dc1c3895a84e3296c15391e514b228ec9198db314c2470c50e8a5b1abe2974018800b026a00645318a6514da054c25682410c5a208425b8a5f0a023e2c46f88e7109230d441180c7195209c478e4821803229b409a8a650016298c64a877114ce1f7c53886950a0a20826d9c75f14b1357e320877309821192463cd5f118d3666527861704822acc6db86cd0dba1b7c34d869d24bd357e3f4875d1479339e5948aa51616357c59145cb81aa0fec2e5873f866601aa2e5c4bd01aa42121fdc4bd1b650e5e5948b0b01be2bc4285902a81ab12f45b98ce70fea1dc493580d50fea12f42de8e2f24321cfc70c8387090238f419c857307c903563fa84bd072e14dc06a85cb07f6404a673c13519ce3bcc7d8813511aa2dcc77689c91b321d645408a75147a296434a8ca49b3304d45b989c91dda2a945858a731abf33e452b4b7396e6339e50684bd17bb3c2c0354b7b89fe3c925b9c635141b04d46b948c78eba2a123f4c6851d49170636f918e826b2dec5b985c10fd2283437987090e0e231c2bd8c7100e204d25bdc5c10fd2391c506c7530fd215d45ee8a0d19cd2dce3f484c78f561ea4180857a88eb3efc23a80d5098d257e31a86f31d3e39540dd90950bd117062e084bd0ea525064a28a1d050e29621ded0bd00e601bc6d183bd11ef0ccc73648c78fd221c67f18fea8b831fa42ddc2470b7615ea0d5c1ab0ffe170431d8be314f6333c6bb463197c637022e0ca8305e21d6c7788a7a85e31d5454641ab8b820bc40d582a687371d5c53d42ef9abe1eb210bcc1317da174c3be833b118d06ae178827705de29d42e08a1f133e25545428a810e2e1d040d4865314b204ec8248a7e82770b243ea81531f7a2d044978931126a31e443f8ddb11fe208c2e98f1f02f637dc0d5831110f2085c438880b066204ea178ca810e820bc4329839b0ee614c625b875287373c8c00c89d485e329d41cd82f114790e6e3ea87bd14fe3eec54642f1a1be29d2177c2ef0c120bc4266877285e30bbc3048a8114ee183c7ff87730fce2752177ca751502170450f874104ee0a9c52c82ef14ee183c541909d135229fc53e87d5095a054c2828da51df224bc499839b1092238c06385a9014e153c5c5856a85df17041538ff3099a2a341778c19165d0bbe3a08a5914ea2dcc49a88230f7a0e441648a1f0e2e1ff453f8df70eaa0bbc17881a9133e278c5428a810ec22a0c318853111ee29f44af883707962dea3c1c2a521c5170654084d10e82366415182a514ea28f452c8f6d0592329449787b50faa1ef43c190d714fe25043b684ff21a20dac2e086f918e13666540874120b22a0c86c8a751b321ed43ad8a7b24ae438e51e90df994a296286cc7ff1c9943565578a41151e329452e5029a0521e02778c7e706d62f043a847419de21d02867c00d229d09b6329925704d932ee0a385aa8e831d0486749c18eba2c324d8c18119751d063bc89b113821d0437990d4a1af134460c47418ef226c43a090d58eb2252a3a0c9c10ef2040c048863b0d021f9c3a090d38fce091c20d8feea1a31fb46b2857b0f5116063798b5e89eb1184035441f884a107c27a457d8b0215f463850cf96021a2c58650c981361a7a863c7ff1c9d3bc63bc875d1361380e2428481016a3bc2349c6930d1625c2667c7ef0de6333a110c221034504e609c80f28e3712cc1c48480824f1b7438d8e03024d1e563408794a17f0b2476850b98fea3f4285bc09b1925)) (q (ReplayFast.packedGroup 6 0x234646469d8c5a17f42ff8371031e1a724bec47924dd25e623c8d7a92ef11e47808d7a92c710946a0490f953a2acc57b8f6f1461233672d8bb911862374497877d10c1231e0a98ef8901b38b459f479b967a17fa3bbc50b0e191b8e04d880c8d3b0e8c5d28ca88a6f01bc0d144798d3a053e36a80c70da2243c0a790210fbe36dc36a84790da62b6436a84790da6352a23cc0c70daa243c368814f20421f7c6db918a829f1b54063890f0da2053c8658536829f1b5436980c7121e04d44e687d10016258c04086d121961e6c63a88cd0592344c518892f10fe11e472882a5149e25e45428cf9009a34440a744798da2031c36a890f21961e6c09a89cd0fa2002c4b18c750da6233451888c708f2474c55944798da2031c36a890f21961e6c0058c75118e1ddc3698135139a1f444b188cd146211e44f284c5124a053a29bcb0d0dc614dc8c546e38daa1e6c063890f026a27343e8800b12c631d468986e312660a94471897723a641224bbc0c70daa243c040800b15ce2c3409a89cd0fa2258c44d895922291b8e52686d5161a1b643cd80c7121e04d44e687d10016258c36882c91a26113c146892f125224d4173887f10be208c81d8151029629344df8a0312ea002c57389430dc61eca29bc6d50da628bc063890f00162b9c09a89cd0fa214da4b1c9cd1c2614143698ae68e3f344c8028e128d3b020434e453781021b4429b84f518e914de36a8505119a1b4c368881d125e24cc49a88c311c6208c844871f15362a4425b85371cf6153c3d984810712475238fc28f0e3d23365358a9d1a2620e61478933126a238c411871e8a6f02fc09a86d1107231d452e8ceb1c5a14da41cc08117ce09dc36a86d3017e1b4440e8933126a238c41182a70e3e2a6c5478e2d19d51c7e36882c902a641f418882e70e3e1ecc2a785aa8dab2c5c0638b230da21b545908a6d00162bac09a8af90a0a0854505897d138e2a1c13e90cb1e4a2a7c84d82c902a6344c04b8c33205224a449a82e705d20bac42f88230f6631fc371c54f1206139236ac83919451a7636884f48a6f00ec687447598762942063c0c721850fd61649212863b18b411e869d0d9908ce27f8f888103020411983f4840713243fa87710a6e080c705847506390fd61fa8080818f1b541fa40818dc61d4c04086d1018e20e63ef8db68f372a7c54e86d315351dde6a98ac48dcf14043bb46e381021b4406387df1b6e1b8a372c2cd15511b8e04080c70da21f7c1938d41026a15bc039842512c513ce3af8a7e89e31d7c51e44798da623320a7cb0116061b4c58240c79646243c31a86410c86031c0a78d7b01aa4a620a7cb23121e190418c40c7963a2c8c487863509e21a0c3208abb0c86295c04081c515e2182475c8605159e35ec55d843b14ae12dc5398f3f042623c455288ab213e28e44ad8031095a3b62040c0810c6a031c7ff814f04671b54861414f810218d406386c5029e2bdc86780e0829f031c0058b1d010218d42788b1b0c8613cc55986c5001a2d742ca814f09fe332480990ba829f2c5c0058b1d04661df449988e3029e3bfc3cd8e7a829f2c5c11989e5158e1df4497887f149e13445358471030202348ae826e818f020431a8b5d0c8613cc063814f162e2c6c5818ab3149e08cc3718a3108f204d464c8e1315ee36bc563447985462c5c1198b0315d2293c01f8b1d08f23ae47098e6905621554497893310fe238c5ca85ab0916051c0728a8514d6023413d8bce88f32c5c1198b03149e2acc7a58fd714d6142c23c46e3962e08cc5818ae915661b4453590cb163a1b8c57b86e708f21b92373c50b0dcb2b1c2e590ba8dc7141415885551e8224ca119c7d10f722bdc09a8b1c829f031c368814f219644c20bfcf3f14e1053e36880c72196020431a864309e6182427882330daa1b9c3728215156a2944575814f02fe2d6446288390a161b8c5644839956a08543718fd70692129c22c46e38b96328a0bfcc3b14d9053e505897d138e13c45ae8fc91d7214146d28555095a3dd47f1893318f205fc47190012066053c41c4233810218d427880c709e6190c01f8b2314ae2aec1198e231fd508ce5788abb09e208cc4788bc906322b3c06f850b0b37116422f84a7011a28e415189528633172c6bd423396463cfc18c40c7818e04d414280810c6a031c09a864304661b546738318846704d42788b171636293c54e8cf914d5031e040863516ba190c27986091cb6031c58b8b1b16062acc5278ae9153a2bdc66e843b16dd031e72d80810c6a2d7432184f30c12031c1198afd14922bcc54b8cf914c908ce2cd8a55148e29045258a3f147614146d289e5205624c44998a430676345c4718f6f0ef6286c5228f2f1d3a08ca2cdc59b12ee1b8c86a850515ca084c5314977952a1414551459b8b362a645518a8f12ee296a2cdc2410b361b8e5848ab9042629c22cdd0d501ff3df440e40c79cb608545908ab514a22c145758a9f15f20a640a98031095a18146d28505159224bc499884911c6031c2d480a70a9e11dc5c58ada810313cc37190211fc203fc326890f001604d42cd89cd1cb6281c5868ae70d0a14140404a078da62a747098a6b12f3293c1208c5d05920a3449889351a2e208c188815102963662487cfe91629166e7f086e30da2166c8658b148b371b448658fe881ff13cc7f090492042) (q (ReplayFast.packedGroup 6 0x4014552880106323f446ff4149829e2b3c1018002801b2e846b94003829e2b3c055800d0006035c55d85cd14722c745918b290d0a3f2457f8a171312020453989571b361df427f89ed0a32011c451814914ae193468a8ae1215622dc0b28210829312b421d862d006205dc88e832e81af0c5c4c18805054200ec78e4003963a2c8c0a780ab16521a147e48aff159e285c4c480811616337469e8af109fe146c28c84af14ae188406b8abb099a11ac19d85d311d2304c47c890916fa2e0477e911f0e4220cc023843310e622c41e7800303dd035e310868502ee1f6c485400d963a2c8c0a780ab16521a147e48aff0102035c52b800d157618b40bb890b18f205243c18b0a82930204591814f01562ca458e868501ae295c0068abb0c5a05241518aa513ba29ca0a4c14f159e134458e8b2301562ca47e48aff192a249c5018af0801b053c0558acf001a0c5c3258f4d100900360a78acf09a22c7459180ab16523f2457f8b0b0d8a337469e8af109fe11ac39c800d1da9035e0a780ab1f922ca457f8acf16460a9406b8983161612bc66e8af081af2c742558b1516461a1455d90ab1ad218545708909042e320c58540af8c960d8c5f380d71e5d02ae6ff81c515e22bfc5678a171312274c58e8b2301020eb430486430c8218d452b8abb161610ec34184f30fee393451c84ad0062253447e890b1702406439283cd079608e411e8a7305263cfc0c088f111e62134455886f02920e8c0d980a706e205bc0558ae1185a1212055c0af01562cda4a6ca5716461f6e63c87839e7e29ca279caff16460eb43208abb0c6a2c2c3218a57163a2a941098a72875b071458e8081075a13cc302cd1524dd166e4e6891089e743745918e211af62f9c25b8a57154a29cc1538f6b09da2c2c01f8cfb129a3d6c0148365096e2e2c2c8813701ba3cec23487da875b1fdc5f18d7a829f2c7422a814f15fe13cc30283bf0b36121c3da90dd1bfe2fd47d98a7304ee0a8c1d68b0b0f0625e4126477785423eca243cdff08aa2bfc1df8b1d164602043bb8b0b090e2aec24f926f014625dc52b8a391fa62a943fb8a7312f333ec658497788aa41ac41cccfb06cd1f4e19d8fb0890f02045918b1d08aa2bfc1df87771616305c3c187d309b226646bd8edd19860e0406792930852121a3e9caff077e00ec86d8cc31c691e0e8d08e07215a2b823bbcaff23122aec60b8a5714e63cfc7b588f1154a2f247038e791471166e57f8b230b362ca2302c14f15fe2c7459181c516de166e7e4902689e7053c22a859b09e607142a38641211913ce58e814f0b362c2c591868315fe2bc43bb8a570c0a13cc55d477788aa2bfc1df8b1d1646166c58586830c86195c58a92291fbe2aec62f87b51ea9053e0a78b2909e2369c3048b1d16462c2c3418a7309e62aec36a8a390dc703546bd46d5894e1b8a279c6411bfd13c66ac926e829f053c40c84f109e6166e31a8dfe89e72fac6bd44f188aa20642788b1d16462c2c27985bf1472166c55d80df18d6129c62d459b8b7e28e45cb8a5718b229ca279c81909e22c745918dff161611543218641157600fc06f8c6b11e22f242cd44f188aa1dda0a7cb1d16461a1422a87770ef9031e73690bd00e64252040c0c700ca04d44be406588f2053c06380810da2019457084f1140e2b7a278c06508f2031c57086d1219611e40328a9309e2291436a80c715c225dc0a786d114c233e43c18ad489e311e403280c70daa25dc8e98a9315c2289c569800b15a214143e88a6110721c7a032cbcf09e601944bc8479029e1b540058bf709e20a943af8a7514fa287c2828c3a89e3053c4bb8065001613cc4bc84790daa267463984f123a63232278c14f00ca2fdc6a1406580ca031c368875f151a432c53a406589e225e436a897708f2053c3688bcf00ca299467c8af30f0733fc63a81a280cb32bc4bc87790daa020467187830d021a145ae90e11a1601945634783995e053c4bb89790daa1e0c4bb814f0da22cf47c347838fa61e0c4cc4ce392f21b543e9877912ee053c4ce8a3b16ba3e1c3c1c75f0f0532be1838977029e32bc664c2a7133930ee24c8c3a995f2f3c4bc86d508f213cc0058c73191b1f2c3af8c3a98eb01cc037856f193d30ee3e98a850ad6287c8da881c979f031c8d04b6f8016071459449798da202040a7847921e2281c4bc4b3d8b0a3952581cd4117522d2251dc4cd211527c65548adf157a34dc56a497792ee1b4404086d5029e11e44bc8a071cb6002c4f88a7b14c22b4c554843b1526278456f8ad90e3e0b2413c8933186628ec471817316562af42d28d351a6e3adc71f49f18da202040a7847912f2281c87889f108f202b24f8c2cd0da21b540a7897712f2002c0408479140e396c6a189f1092a2c0c282877b11ba1d7c5f690e11b492c0e5748b030d0a189455f8d351a6e0cec57285e902e609624f8c9771a8625e423c86d10102053c50390f112ee1b4404086d5029e11e44bc8a071cb6002c16689f10e3e184a4f8c00b1266238c58b84f3092a27c258bc75f14f92c0e574868515c62aac21d84ab148e298c435893f0e3d28ee56c8aa915a62b7c4f08a9308761a1440e89311266345c471886b1ede29142558a26940f35045a48143124215ba07fc68501fd280e3428da4939b0a64018862d02a612b421d884d1156238c0648e911ede) (ReplayFast.packedGroup 6 0xdcc67d8e1886e70c1c3bc84c519ce18ec6258e18855b35cc156845506e62a9452b816f001a2a3414083b9084630dc594863519f62e141c9ca7302e631da1b9c3b902de13141518c9508aa36f43ff8003018200342a3895900d60e4c1b983331bd22d5a211c7b51b7a41a21dcca571882115400682ad186e037c5858aff1576127c7cf8a72874300cc49742ad88aa003457f82ad01c20efa156c16f001a11541118003098a0ab417986350a8e0bd617986350d5a088c1dc42ad801a115457f8abb093e037c22c82231646003457f816f213e2aec58590dd098a23145dc88a911ba32b465c83711b2105be0b7800d131e01ac67d8d7282df12dc0b79084850f325468682a682df1cdc25b82f502de295c6208a39151a0a1c55d8031001a108c7918371096e2bfc55d8a39095a0cec20083a1190e22b4454808d086a213c47080c50192029c0a98483154a153c6868b23055a000a211c4b709fe404c1998e1882df0df40b784ff1e86404a1bec4b705eb1a9c7b3416f94ae310451c8a8d050e12dc55d8031001a2bfc256837102de2c8c001843b074622b4454884f11c237fc7b6838706d211c404680c5014e120c2a782ad9cf61ed47218fc882df12dc0b782a71a1a37fa0b7c4b717ce3d14842401ba13a37fa006c00d16461ff400d8c191ae5006e25e926e801b0df455d8a5702de2c2c0068801154a006c24584bd0992135c3b28acf14723f7c22e88c515c229cc8f68f768037295c0068801154a09043da8717000605bc58582ad16520df455d862d14e60b2400d868101823d7431a853906ce39b46c183331901006e38b800302de2c2c1568b29090e006c24e82f515e1006e38b800302de2c2c156800d14ae20045528a73051a108c1be80d516520b243da803f0036023490942f581c2148c06ec2b700d5006e164828d04821ed42278d1305ce24d44118311028e039406e876705ea006c2f2449d8a161cdc56744878e2e0df40b78b0b084603547d8889088471c5c001816f16160ab4594800d10022a9453982c914ae0a341be8abb1472108c2f58173206e2274433442394721c5c001816f16160ab4594800d10022a9453982c90f6a0df455d8737079f2b3c070809b094e315c578400d82de2c2c93784bd00190eb61539044855b1fd4628811a82df1c5c001816f1aae2ca20b7c37d1576295c31687170d2a0ab40b785cb14ae29cc0c08abb159e3a145db8eaa82df295c38b816f103229cc0c0869506fa2aec316803f1e960a8c5678953151a3aac0468e82855b1c5c0b788190d2a17341be8abb14ae18b401f82ad1e960a8c06f8ec112a602342c18e1d14e50ab6570837d157628e424e8a5700621734539929903020a4c26483ad151a02c47388ec882df0df455d816f15c20ab456780e10dee33ba156c3cf0e2e1a5453984c90ef2173467388011e961dc454682ad125e420c3be416f8e2e2aec2e58695159e0384578850b0efa05bc49743cf86fa2aec52b862d0ef217341d68acf01c20e5a1d6c71700060df43bc85cd0b962b841d683cf1bfe000c0fe837d0b9637bc37f8a7303460ae4159909518e2339c301815f1b390f3e1be80030b9a172c57083ad1e3635143ad8b150dfe19f463884030d9e08245398ce71002057c74b43ad8b9a07ac6a2870121550df66ff8a7303de134c3208bdb16523f443da880119ce173470680e1130a05cc7c685e8865f088c6ab8002862f19e433e842307c108f63ae8a9a84232bbc54a8a470d2a27720f7c7fd1fa9053e26c908e8157000c0558b2e829333ec2628e18815713643258c951af60e045ea9293019e24841be400396462c74001892f18f2230c539814f038a2bc40f78abb182e295c79f8b0b0c962f6457f80ab029242243da8a3909b21db20f7c14f038a2bc453980031262345c49788c318f22c7459180810422295c79f862d161637fc31a81ef15fe02ac0a490891bc246843da8a391b7a2b82108c14f047a2e7c108423d829e29cc001892f18f22c745918b0b006631ac10180aa8423053c0e2864d03de43740a441ef89e2053e6bd81ef029e2c74001892f18f221fc2e58b29042220045f58fd10cb508465918a731652084451c84bd0d0a2a94164828f047a0894546888f009a02340b98c8708e23c4c2d8833b161633ac69c8b14847b2a945948b2314ae339c3f48129162908467a591d309da2a9452b87e9162907be0a784bd163a29cc001892f18f20384578816f157607bc1088b0b124a391c6ff4211897a2c8c79f861914ad07be5918b2914e6230c63c8a3903de2c2c79f8a57172e2a94164864883df2b3c594850b14e63ce44bd81ef10020a9a0b7ca7316e600ca0a7cb1d16462ca43428a73000624cc47189311a2e24bc461808115fe3f240b78abb029e35a4293862d162a295c5bb8211159e30dc65c8ce1098a28e4844870c842305bc04080031262345c58e8b2316521a1455d814f0c5a295c304823c82df05bc52b8657042208f668a8d7a842305bc52b8aff14e6000c49788c3159e30dc0f784af15e242248e98a3883df195c7948ea71b1a251c90b416f94e62c745918003125e230c63c8f3f161605bc61b8acf15fe2ca40f78aa5100a415c7588a3883df48145468ea70eba429c58a416f862e035c9028804829f2c8c57f8fc902ed052624380aa800705245948b1d1646053c567800314e6)))) (q (q (ReplayFast.packedGroup 6 0x121c016803301d2190c30240e991222c54019802d00062c8c1718aff090e34542f386090c9a195c5948fc916162aec34a80e9009611ac71381bf0da22e72074c02d16462bfc24380331a2a195c55d843b0c9a2c2c2f38b290d2a3f2430480030cc60b8c0d4898913a6285c57889ed19ba108c6f1902b042e24a436f86dd068e0cfc46e890910be1b3404b83071ede1cfa04bc1f31c52090c43c88af106e0f44074855709d100ce0168b2305c62bfc24381a9159e03841df8033054a025c58a8245124a2c2c305842f182e2f1c0b78abb01be2a9424f843b1a12317c483812e885f00b45918097162a0b8c2438033048a2494585860b054a03845678fc91b1a0e5a122cfdf012f121c01982a505c63552019ca3915fe121c04b8643086a00ca04bc2e3090e11243b9403394e600b459182e315fe121c32686570c862c2c55d854700662bc446f892f1eda33741508bc7165100b61718aff090e088c690802d159e234c91e402d890e0b8c6908223189a0b8c37b8a73005a012c837402d890e28e4546822316520b8c6908aa505920a3c57f81530dee2c740168717035226244e98a1715e227b446588b10a4e40a46198097126624d417482eb10460c4463f8471048a240c19d887910f620dc416842f0d22215a37bc48705c6194c38688cb08e21bdc6b948d38446121c1718d211899232e04688b1844627b424382e31a4200b45528b2914e63cb4546470d85c6121c69082230e1a1cfe6268a388e1b012c171846f017e012c45846f78e7e3a1a171c9d515fe121c56782e309b2305c91e848705c6305c61b8b2909b228e45678aff0dee2c2c5398e8b118624bc6b9870d16463f2483c470d890e1ffc5fa46f7890e0b8c60b86f716510b8e17184c524dd0b8e38684871196088c3fb800301520b8a465c03d090e1c345678b2911961bde37b8a7291972ca455d8aff090e2c2c3e989e516451f4e15087ff04aa194c4fc81d88e1b29cc0168aa5119613143e988df125e1c345948c371a251c36570802d15762b3c57f8223164610ec66c870c8fa72b8455d8acf09162bfc24388c3006642ac37b8b290446000c07086ad077e1f4c22c48cb954a2aec5678aff090e136c46588df0066028c8b448cb94722b3c57f916b1652088c07083bf1ed922c677084fa8def122c37b926e911f24bc61988c302e63adc22c46f7951a1de461b8acf111e19349238a39013609f437b8af1145a3b140b988c30bca24bc3408eea911f223c3da864d0eda227625e8d7a911f1de446c8dbb20d121363f88bab109922363f886fd05f921363f882fd201e1c0c63847839396260459b42fd8f561ea417e857a8e732b8c3e88aea8e1f194c355c4490ee917ae7cd900d0a5f24845d444f995ea1f4458743d3854236d21d9c4d3097a135c5478a93208628821c9c7d10f72083650b813513f5012e005848701c2012c2558d72830f3eb4035404b8016012c6b9413b899a364a025c00b147204ec591804b161603842968b290d2a148c57f848709fe190c68a8ae10932061c552880502a61b845398abb08763be20c3c04b0016121c09d84af01c2190c79982a1049e267401e81d9041a235a09dc0e10016121c0258f330276302c4d4413b8a5e04ec266800b090e061c152806b06aa028423841878016121c266870e8277002c0258b0b162a2aec307800b0a46121c0258aff1e66088c38b8a8d035213fc6dd8aa520d2061c13b82a5147229cc09d86ab03d209465a7806a82772ca4585898913a62c744a5813a830f002c2438dbb154a09441118b290ca6394451c803d05060e4c0ec40d7801613e43c184868097002c6b9800b01ae248c00584870c9a012c32c83d3030e17ac001404b8016121c326804b01c23ccc29783b28097002c57f84870c9a4894594880500062ddc822858d01de012c8b584cd159d035e00580d7124636ec24340d780161ce442686f70a5a3ccc49180d7090e1934150803d11a521360058103164e121c4008bf48e73002c39c800b0dee12ac49147db88aa03823c1c64d09f11ce624389228def002c07089228d4f10cc2a985a48cb7178c8ab86ca8bd703bc8ff45838aae2ec229cd07f0f190f8e40b882f10aa204c198812a85a720cc417888d10520f8c169452793da1e04594435790023f42060c64b01820d5a24ec4f101560a9c4bd880509390d8640e8af6815702ac3258585175d02ae055864b0182151c1abc5e50bc607fc1b08357062d13c632580e109e213cc6bd80ab054e37e228cc75715a113ce8c986ad03fe178c817867c888b111453044f18fee12767518d7a890f00346b9442388463372006c00d090719042c28d2e886b151c1df4423a00e24ba1b9c98700d50bd634a818111e21752179c7370bc50ab6237846b013e2d1c7d1400d801a35ea016c02d20d1066631a917c82df1ed42118dbd005b088c86e400d951a00fc0b782ad159e29cc2628abb001a295c1b98b290446427c5918003154a18b41208663086a2c540168b0b23620bcc46582f4805b066413d8181005a3aca21ac223000600341dcd09f098a1e4470c83871ece300469781410ece326c43b80e51f9a027c5a3437382de0ab45678a8d098a2aec0068aff0ef235cc1b98aa505463d345c18c950c122c8c0018b0b0d2a0abc70c8af1070e378c7b38c010da205044d68b4486e735cc0b78a73098a) (q (ReplayFast.packedGroup 6 0x1f7c2c6876f13ae277c13b807913c62f8c03f407b841a279c50b81bf0206283c09a89fb16f2141403e801900f501f613b89df01923c5462e407b94162de40818a0f142e04d44fd8505005a276c321807d00f627ac61081ca80ff1d7c4f9407b96f2040c5078a17026a27ec282825113de08344f381bf00f601fc24f85af11ba2fb462e89de84a3040c507802d13b6190c5f381ca80fb06fc0818a0f026a27ec01689db00fa017c02e805b008a010403f80430da21bf492f86850e4e24444718fe509163552106ca170206283c0168bf713b506fe0818a0f026a27ec01689db037e2fdc4f341bf8206283c0df87d5041908063ac89e283e71fb48688d650df20bba0c5c7e30b7901e603c807b13de140425190c881d31f7c3c840c985924652016c05b00ba010c02f8041008a00b4058c98d0eba278a016c05f00ba016c0228041008603a492f81f313be00b44f38103141e02c41118a1301920b2412891950402225c0b98dda8163040c507802d13ce282c0df8103141e03a40408a0b005a279c4ef804300be011402e804100b6497c0d48f6b13fe18d400d806a805b00b44ef81f30086017c022805d0082016c074925f00fa01fc1c989d7072a0e5c505808104ae18d405889f317d6163c4fd89eb031612b475781730bd2179419d86811ea2447439240b181621fac3ab8a16816301f403c807b00fe2e84170848b0e4a278c48580b10fe50e5e0d481cb0c7638ba1cac1a90c120e543ff839713d6189c4ff81cb17c6312c1b343978ffe329c0e543958352282c316862113d6402c4ff439381d20a8c67889eb218e282c040862d13be07cc021805f008a0174020805b01d2497c0d4807d00f2095c64a86350316131475f81b4861f34b4187432f86aa11aa196c38707f50b8634086830d0a27fc50986351add083650982231415062e31a807d00fe21b461a88ab12161ca439287b50d022e842f1848b03150326064820d13cd095e02f805d00b60114020804312e23cc46138f3e839727cc3af89e28193072c1c98a0b019227ec3dd8ccf142d032631d807900f616fc0f7909d13ae27ac4f7809b094e03244238bb91d8a03844fb425185920a34128820d8faa1ef410642519e424652100c05f00ba016c02280410d021a4c31a85e4837f1f1c3ee820c83170cec7a840e98402284c03e805f00ba016c022804100fe010c1288a0b01d225c434a862103161cac3dc87d1037e3c920c5c9df04a2282c021804500b6017402f804101d225c4310890b186a072c79840e984ae00b41288a0b0316080450989df01d201f403f82e10bca1b4437e868101de285c4fb87b90e4e24245f68b411a0236944f389ef17d227ea170c18b01d2179407786a90cfd095e07481a9044e259c0c580e90ce21792128c25101d206a42188f5684a303a474386ef16fd062e0d4818b035207fc12880e91cd909462f082510cf219f437f8a04840306a4074820113fe0916356919309e607fc12842018402282c12b824513ce1f643ee87c7041a283a122c2570402282c1228a0f0fae1efc0df424581d2091212bc0e90206283c12289e704ae0a344ef425781d2040c507824513ce080450586210b9a06a403e807f07e22ff461a8899121646543958f3505861a043688c7b0f2617f433b8b55072909167d98fe705c2380413b82a313de27ec4fb89df04ae275a100c223005903a607481f393be072e13d89e281d307cc0d48103141e190401f89eb0c76282c021804500b6017402f804101d225c430483f1186a242c1228a13065a0b843b189e7039604d43e38002839701f403f8f350e561b4434086791e8e08040e5432d835227ec24f84ad092a27bc4eb83b913e507ce0818a0f0c8227ac31d8a0b0086011402d805d00be010407489710c1206a403e807b07e221b45fe8c351156238c44c890b1ea20d244f7824514263f9c4f387911aae1ed43ef81f2848b01f403f86950e4a1cac36686d10f6a1ee44fd84c7142d07ce1878f351c8a1e7400141bf942e22344fd412f870e181c2408fdb090903a631a802d8206283a00dc8f71a5d000e016800309a6006c2438b97154a305c5948a73059206fc46a8acf01c22bc4768892f0c92186451c401b8006006c58a80df89da35ea00dca73090e00b40018b97154a305c594801b16460cb4585869511aa2d044978c79151a09e4164896f011a134c6698d38800729cc06f802d03e61ff4001880101d2121c32689470f6a04bc59482451472135c0708d55130a04b47374245805a07cc4008aa501be04bc59482c901d21ed41e78aba83e7037c243802d0c9a03a444e81f2825f121c326802d0fea088c6c3800281bf03a4567802d090e037c0978643048a09dc1528449054229cc51c84bd154a2b847b882c9065e2ca2122c487025e190c07480df159e00b41cb8b29048a2c8c94381bf147229cc19584bd151a09f45528ae105923dc21cbc7f50edd091653980e9159e2aec5948b0b0d2a091451c82e38c3e1b52122c487025e190c0748abb005a45fc2df87b5154a29cc1d08b40825f2c2c0748abb005a2c5430790ab15c212f40df8b23000604bc3b880e9159e2aec0168487054a29cc51c86d51aae1a5459441f38d56121a0dfc02d090e1ff4387412f96162aec58a860f01d2151c567802d0f6a1fd41cb40e9805a0c6400dc01b005900ce2918f26805b) (ReplayFast.packedGroup 6 0x3401683e285a700b41694127805a003409345c1801a00b42e0460f805a0034481460d801a00b4335460b805a00347084605805a003437445bd801a00b45a640f7801a00b407b4559805a00342ac4005801a00122c9c02d1b6115de01691ee8ae700b461c455d801a00b47c84537805a003484b4527805a3b92291c00d005a1fea27ac00d005a200a279c00d13b113a6006802d1d75130e0068e2a890f003440a4479801a204a224c00d101510d6006802d166910c6006802d107510be016800d106d0186006802d00c110860168816880f00b44194047805a011a1f8c02d105d0fae016882c87a300b44154197805a065a1e7ca970aba2a4a1dfcb51161a185455943a1894e317a1cbca7f14ea1f743ea8a8704462a2a1cacaf5227e2c421c9c76f0ee2130432e42ef8cfe1084801428b851632ac0d1428b8cfe108429b859084af191448c42519be63b4a062c7ef1782031210fc139090906760ca819d149907f610f81fc842b2afc2a88ac0841b15cc2bb8c7083f315cc38d40c58f6231c2033d0650d8d009632283810986380a006c00d0206272a011c2a31bb1008609a8d7a801b00344d7875f133d007e46e85a4801b07e44d1800d132600844cb8215137e009475489a7018a26ec3138023003e266c145886710da304c4b989ab096e30644e385cb139a26da010c1f9001a264c10a89bf004a3aa44d380c51376007c010864313362f8c2b689ab094e0d2404d806683f308544df802517ea00344c98215137e009475489a7018a26ec4cb81f9097a12dc4db89ab00a2266a0fcc99b133e031410a89bf004a3aa44d389bb0c4e00344c982931e6e219c0c08e811ce626aa006c215137e009475489a7018a26ec262899f133607d44cb800d04f6189c79b81811346219c7268c13171a26aa0fac64322f50036012899b042a26fc4cf82791d52269c06289bb132e189c79b818110ce303c3ac8063001a25944e7402583f209444db80c51376009425b84c50982264c4d389cf135627944e387ff1346415c4cd4025804a271c3f3820c804b094410a89bf0e2e00944cb864304ae26cc17789a707023304701848503ea0a84034880520a62032177c9cf04a226dc10a89bf0c8603144dd86950e2e187c6f189e508f226ac0228cd684af002c8548804804b1c5c4e780c5137608544df862104ae268c3f589d3052a269c1778993072626cc2c98395004a25ac7694395818a26ec31086950e2e09444db87b5138611e430691891212085c4d54393933e03144dd86210d2a09444db87b51b4a24bc61a899b04f63cda012c215137e269c3f589d30e2e09444db80c5137600941c9892f114e32b415789aa8727273c06289bb0d2a1c5c12889b70f6a1df46e284ff05c226aa177c9a7139e03144dd86950e2e09444db87b5095a392445288a717da242c3be8dc502ee13fc4d586d108f20b866f79012852b190467890ac84af03144dd8621139e1a5438b8251136e1ed410a89bf060e0904402800b136636944988d1719421b343688efb134d094609a820d93a61d644cf40c5818a09dc10a89bf0c6a008c00f820d139e088c2038d59138e265c67d89b704a23aa45d08be3134e122c5c2862d02e639245d281b284a308344e781f9933e1f7c0fc420d933e07e40628215137e18d410687e70de62f8c3cd420d826a26dc12889b3042a26fc4e3820d0fd637742b88f63214e265c4e18479134e1a143168de2841b04d44db89c70fa208344cf825113361de40628277042a26fc31a89a31a260b24796892f1866023461a887f02e617947ee876904ae265c9238045132648040fb8b711355095e4d189c7018a09dc10a89bf0046007c0d48ca9185618b44d34251933e002c0fcc75913a5031610a89bf0c6a2f9c06280e11365031610a89bf192a12f44db863512b2264c5f389ab0916007c01081f91192213c4cd809b018a09f44cf42158eba267a106c00b026a26cc28289b683f342244cd40fb805a1eec2828da50f02139427381f907d603ec35141bf8d662992058caeb04462bb204ccd19134901ee04c8a8a80bb48ec3be4045816201ec05f86430dfa0a9400c821517ee0174255805f001604d431285fd133206fc6eb8d191c2a1a040e5817321e6011412c8ae2839717a41998b84808b190c00581350dfa2fdc02e80b100f612ac02f8625054a26645958019017e08540df8dd70bfa346470a868103961df449988e30402011453f420191360b320e5cad3152629ec5688abd14c2369413c82c9111d06fe595800b0c4a43cc4f88b2b01931d7c53c809981322a02058c6430dfa017c5fb81350f6a396c727807fa1a614ca03dc6430dfa017c02e90f30c860174005807b00fb2c5c568407b80f604d43218bf700ba01f42b58a7514fe29ec2828153093216a446e8bed10ea13941e38da50d02385203ec64317ee017415e8135008a01ec09a86430dfa2fdc116805d0a0a1d7c03e807f1022153c6cf8b3915b63dbc5548303010d01fe282875f11ba2fb46898a6080fb190c2fe84ad0b0a2aa203dc64300ba01e6513875f143d017e2fe89631605017637e84f480b7389414a40458c8601ac3ac80030dfa11847f840438eb2000a020c7b5026a1de467e87ad0f523c9418186f90d7900b602d805d0086017c02080450162080401689db0206283c3218a1716f204d44fd807b1426))) (q (ReplayFast.packedGroup 6 0x1ed42ca8061152a0a843f583e917ce38d473d40618b2a036455f8a63076220dc5738643105624d4411893311c624c447f892f10fe12ac5148aeb15ca1a543bc87b512d20c1c164828f02a620146fb8311008a08ec11f8ae9010229f412c8cf316fa0bac0bd81e51b96130c4398e17081e0182226c3f70ced0fa63b08aab1aa2364a1bac4b7202607d64da854881b3298c1d886a314520fa4843882d06ea2bbc152844d000607d454a85190e7246bc3e9825501b231a228cc44d00060ec457286a314520fa48438aab069220b4571849f06ea2bbc2928ad108b2230c4978d3d0a322ba2292c1f5152a0ec457286a314520fa48438aab06920dd457784c51cfe46bc304902b15d507d64168ae30d4628a41f490871556127c1ba8aef07622b9429284c5235e07d4575917115cd14961ba8aef105a2b8c3ea844d00060ec457286a314520fa48438aab0692127c5688459118624bc5a589490a330114355444d87621a8c51483e9210e2aac416837508aa11348d784c50a310fa61f48aeb0fce000c3ff8a9506ea2bbc4168ae307622b942928aab093e298c1a48d330e7914961f48aeb0d4628a41528da087d31a8c51483e923a62aaa1f4c82d06ea11541d883e886eb20b457186a314520ec457287610162474c555849f06920dd43da87df00061d54573906b15a2116471a852486eb1a8c51491d315561d84058882d15c60ec4572858d009e2b9c1ba8ad0905b1a8c51481350006135c15287551aaa2b9a351ca630d46128c40bcae30eef04d440a46a381360ec457287610d462aac4bf88c517722d6446e8777152a205c57780b118d63dbc5748d5715c5205e461892f07622b9441682c90ca6262c575477787622b9404d86a3155625fc4628b591b762bac40b8aef105a310c3218ae68d47195c4228aef0eee2114577809b07622b9454a828f18de23245dc8885104623747e3807d152a0a3c3b080b10cae25a46ac921714322b8c3da903302a629f41768bbf0b5e1a8c26148458cae026c22d882d9192230c442892f105636ec54a82c903ee29f2415c77907622b9457586950efa1ed45f987be8b3b0cdc41643b190ca0ec454a87eb102913a631a806b176a0d7442281191e5e3c8a1e2c75500050f0628c8002876300a4531429da2ae178c1e2829d18a61b2a14ec5e3078a0f043578ef682eb068c68f40af9e1e16ba014c8650762000c3ef8aef05921f9c57581350f6a29f413c882b14522c5c56884c5124a291c12080af111a24bc49a887f10463cac188808d028e00a2057c0af10ca0ec400187e715d620ac5148b1715a213144928a47048229f413c87df15de0b2409a8ae30f6a25a455f86251a2630cc796844f125e24c4499893502e605d40be808d013a025417482eb1186345c471882309d2130c18885a5028e103414e86810ece1792057c8650762000c3f38aeb105628a458b8ad1098a2494523824114fa09e43ef8aef059204d457187b50b3a344c6198f2d126a05cc04688230622051c14e87670bd20ec4001813515c621943ef87e7105628a458b8ad114fa2bbc3da8aeb04f213144928a4704821674796808d0592344c49a88230622051c0148abf093e3e345554029898a24940578f2f16e200fc1ae80291e75167616481350c4a167481e888c905729f441583b1000604d457188650fbe2bbc53e9057157e09e416487e715d61ed425b888b11c62234497887f1e560134046817308de3c4c27f8f6f1555223625b82c916f61e02445c279059224cc44187811b1e3caa43dc2a71929075601e81d490cb205442bc83b048e29f441d86350a5e3ea4415483b905e29f241bc75d14f91d4660387050ea120ce67e86350a5e18d46ee8ff71f5242f2417c75d15cd20b61c1912c90571d7c568481f8c5a1a0c5ce8f3e902f167c40ac3b100051a4e628869290270ce4035406f80e601bc2b744378fca1d1c7fc8437184a3b8c89c87ac872b0e548b08223161d067e2188865033d20461508de6901b28a42a88a2a8f9b01a46384047808e228a38ac7150f99202e2008f4506f9030e6439013011a030c3e648038fce2dd4225841b20cd1fee32390228fe724340bb47ed83d235aa03ac0750b211f667528a8689c710ec27145878b0e37aa3ebc05716611f1e4708d171cf91cfe39f8a7e8f7f235409a8e5a8f3b39b41ae879d03451ec637f867e8f3b01cc0378da28f37419424247838f0e44645a3447788ee2b6a3b1c43b1e9e05da1cfca2715260e7c554473f950229d45438a1f147a15ac2e88a768e4b0a9c5f3471b8dee01aa387c4b900b518ae2b7862b18e11bbe3778a3e815f02bc78e470d8e1a18844d0470d94a2184458746f7870e394a377ca8f0c5a2a7a1fecaad149218b457c41c986c610141fe81c91d951aee00c87e70de6257c36384190a65081602986bb040a2e1a2bec3631cd90d7e04f811c8453052c2ae40f186be3c22036c08100d902f603780f10dde08a448a857d017a3d9a377c06b174e0f7c7738f3303d237a410780748dd32c64535827f1509034606880cd08e11b763a0877c80db01b458c42b7969e2cb415b46bd8dbe4772359cafb15ba222c2a8800b15d90a261448a5322762a22355c75b15cd1a8e163881e8d27397c326811a8d2311241e84097885e0f42016ca510f722952006c00d005a025a335c02d0f0519260168e3a87c7) (q (ReplayFast.packedGroup 6 0x77e3bc891513c238d41c687e701fa05b41d883cf0a9e1ecc173844f037d053648a8e35079e05b41d8838d0fce03f471f8cf9037d03de1c689151c6a1f9c07e816d076201841e7804101020e0c34280f71c7e35f44848bed11f6346c3be40fd88ee2be207bc383071a245471a87e7010205b41d88061079e1a1407b84ff18e614140df89dd1dea0ff207bc3830d0a0f3c0b683b104820e3448a8e350fce0204020881d1262345c393911f01ee16640df8241051a165a07bc16d076218b41e780410d0a20744988d170482103449a88231252217c43f88c3122a01841c68e350fce25b456983fd0ace053405f8f05037e15ac13b82c9089e3cb418882e9128603f407b860f09d5053648a806115a6159c0b683b1079e0104342881d1262345c65e8e670482103449a8823071a38d43f387790076203414c814d03be08561b184cd0539077e569896d042a1f2c22c83ef067610f42f488b9117605cc21783eb0596077c0fd416d82da0c5c1a6416d922a38d40228779071a1f9c2a183cf008201840df871f125e21fc2b5827917fe3cac0318935104624c447f82c907061a1404086430ebe199c6798ad307960f241e681f102da155c1e28abd0c5e289c0a98dcb0aba0c421e2c095013a1a421e0c5b900d50d3657a834d15ad0ec6524834d14890e3648a854f1c6a091c3a9438395ee2b641a6c55b0aa2000c0058060865f091c71a43178eba15aa020c31700821e640014041862e153c020431782061aca187cf7302ee2902176c43b02ee44741d2428b88762ac2141cd19071a109c33b423383d237a418b8d1907b601d424041e5870636120e1c32f00d502c63698e090cd21c8c59d834c80c30ec45728061148e205409a8ae303ca2bac1198a950fba02c457480811ed6298a058c81503862bbc3ef879114c6070c57788150fbe0a0c09a854b01ea1e3c3408abf03ca2bac0308a4704662a541208ae30fba02c41d88ae512d20604146828b058a29f41768c79186a21fc4608eab24b60b4a176c1c315de20543ef8283026a152c1198a9507622b9405881e515d62b8c3ee8061148e09043c7868103020a341458a7d058a03d44b48897121631f46508d3b09861b7c6368ae6850707945758061148e08cc54a8241102a04d457187dd03862bbc3ef80b107622b9416182830d02298c0c0828d0517376c44b890b19bd0a0e40a81c315de1f7c09a8e5d16da385441d4233902a070c29242118f1e35c42a541c3842220540e190cb0dfa20ea0e1c061148e0ec45728a9503ca070c575421194c607940408ae915d60ec45728695102a04d439c877901622b8c0308a471e7e084440f88e916b21fac55588f912622e046e389f50dba076c17d82c3099a393427f905d0581079640a813515c6018452383b115ca088c5778a6303ca2a543ea823312923292119c06103ca20543f386ed12a235947f7841b14fa419c31d882e83cb2054667883a8163298c1d880611c962bac40a8a4715ca189c555861115ce43f4514801904ee3fcc09a87610162189455f8a0915c5070e67c8a6281b317dc145407d89460d24601406180fa000c1f48061155614641e2864304461d5c56884c11b1a0e042428ce5090205040e1859108523f2a03ec3e900c201f4555406184662a543b083e90162146457187dd078a088c06c8abf00c213fc1d88ae505061f7c02281e5010227a2141c233152a146457183c50c860fa41e092471452054c001876101621f7406c8abf00c2144c28b83b115ca25a453e82ed05061a8c2af85610aba0c3c30646a3800608cc1768a950a322b8c1e2864307d20f049238a2902a6036455f849f0ec202c421d83b115ca1f742d688df11b6229c49b8cad1b521e7a28cc3c50c860fa409a8bdb097a0f021e2c3e915ce14641e28bdb097a1ac21e2cae707d22b8c3518aab078a01f63cb8a1900f91a8e1f486a315cd14661f48ae70cae2aac28c8ae30d471a8c3ef83c48a33146457346a384660fa43b083b115ca036455f80b1152a018427f87dd233614e4574423387d208cc03043e981b201843bb862481b3036451484ab15ce0fa45718519826a0f121f4c0d9145212ac57383c501b228a4317865315d60ec457284ab15ce182415283e91b861ed403084ff0fbe2bbc34a85190eb605dc568890b11da404a28cc0d9145218bc32983b11b861f7c03084ab15ce474c27f86d101020b8435841e587622b9434086950f1a2bba06cc83b01b2190c0f240d981b2298a207c76b2025036606c807c84b31d5c00140d9902e165403084ff0bce12dc8098c8715de0cec04680d915ce096457587e7102909661d88ae50d2a1d5469c800311e61fac4428a95051e3caa06cc7b51aaa29f413b82a1152a1d64795800310fe1f9c022892f0e3e2baa030c0d9157e01841128259081e190c573851915c6172c3584519881e190c57380d9157e018428c8a9505422f9435845258b3e2bba28cc0d9157e01846e18a29044a2aac256840f0c862b9c12c8aeb14c60ec41478f6f02a6237c42486b10c86370c11284b7210a202c061440f81b22afc03081e484b3036455f80610ca607965f1807c80c3298c06c8abf0f6a018411186530ffe1f9c3fe8aef152a000c57182c90e7a24d4411862f14520bb46fb406180c22bbc3ef881480c3205c06c8abf106e2b9c321882b1266238c2558a2915d6) (ReplayFast.packedGroup 6 0xd84778829d029241d214eca6500522be41b08ef10fce2a5c164907115ea16345798a65152e29241468cb3155905260148af902920a741b0d16500050a763f3817f1be105260148af908aa124c0a4817f09b636520a4ca2b14ca2a5c22a877920d2038485b806080532a5c38b877914ca0b240148af319f224e4524892f18f221fc1b0880522da16342e2402994ca2a5c22a8fa7029203840144149a2ca2bfc54b8a650e2e1de43df90bf125e31e41b0887f11860a74285836f029218d422a8b2b23da11621b7c635124a122c22c8a7f0676398403143618e2e2ab422a8af3005633e46218a49008a2bd214ec7170ef21efc8b2829d15fd0c5e15187eb1ec6411483a42e38fd63a8c056429d88aa124c0568a2b00162b8c22a8c7314ca2d8c85b845b152e230c2b8892f06c105ae088816a852b00dc14a85db0d02369c101829d04460b845438a591502287c53b82e314f10b8609a8042859746cc31a83bc853b04d411186e2852b00dc85c8a0c84bb0a544028ea8837f25645d082a3100903be035835d0c6a12dc27480ef116900de01b89c883670f4c80540c3854e330201bc91f018600dc14e87eb0fce09748e98299037e06ca14cc00b0dfa17fc2fe837f06f63edc8014037853a1fac09a8f7b146e2a8c3f38b210532030c53890f30982034c01b8c2a81a70e043f381351ece426468787a101a600ea14ec0c31d5243ca14cca8b0f6a0974061876d098249c2149c6d11b6d09760618641123d06ce3df8081228d030e06190f280df04d43798b3900de200a061c0c30fce06cc37c86fb03cf31c471291e88367030c3f38db682ff1f9c09a863b0de600645f085ff0d4246940e0844a82db1f9c5f840c3957204d457e800b02da28dc06184ad161205fc2f681b30fd6079c2b88b5d03ea189462f8acc83eb2f945f182a10cb9079e68e817e836705fc68e800b026a05b4061825d0f7e2a8c0bf85ed16422ae4584861f15fa28dc7ca81e703661c8448888e31ede13fc20741b3896e2d740d987030e0a31c438a908483672d7409a800b05c206cc25b81f484bb2bf455c8a37095a18945668861174630520f3c13500ca1b4425b82e103ce07d6200908483cf04d403286d1001606ce6f7837482ff06cc58981e716422ae40b680c31612187c09a8afd146e12b47ca800b00c205fc55187bf03ea2c6c0408b5d0e42242448888fb11c6138c80c41f5836613fc58981e702da030c5848b21026a002c02286fd04ba37bc80986a482ff1fac0bf8b1b0dfa07d20bfc13516423e545848bf714aa04d457e84ff0c3e28dc256817f11e222ac748833b202643ca0d9cb1316422ae40b680c31612187c09a8afd036602045ae829316b2345c0bb87b51cb62fd4584861f07ae1752149cb1303ce04d40b688e110c21fac86590f30e122f8c71285f51ecd07d67fb87a91c4a43ca0d9c16d018628dc55c81350dfa06cc47090cb10c106ce0228a5500622c84584861f026a2bf42568f9517fa22a41d183711fb2063c52a8a7107ae0a4c0d941e796422ae40b680c31612187c09a8afd146e12b47ca800b0c4a2b3460a892d118a2d644548c6b1d222c6c0228a5482db2c8455c813515fa002c0b68aa30fd632641518625159a127c0f38b13208a2c2460a88c516b231ac58d86fd2195079e0b68aa30fd617b46de891682db05b448f41df83be37bc38a845283bf04d400583752026015c1fb91550cee442c3818e2518e202d45c5416d826a2bf459087dd15723e54005816d0956077c2688a551612311c53883d704262c6c37e8def03ce34ec3408e1508d604d400583f703e9079e5908afd051a1f747ca890b122230d443f88e31ebe063c47386a515be12542d284ff16b611b20b6c13515fa2c843ee8ab9159a079c52a816d008a2c2458d80812311079e55c813515fa2b3424f800b0c4a2c843ee8f95035218b40f385a50a9e0a645848c15125a23145ac88a918d60e7458d83711fb242846cf4299957204d47ca8afd16421f740058625159a127c0f380610ef62b7c0d486351071079e55c862d11be23844618d1708b2305469d833b0d023ec2061cb2102da295455c813515fa002c51b84ad03ce2a8c7bd80c30c6a077c3128fd281870a6409a8afd157212b4590862d1f2a002c58985f10eb613fc3128adf0186404c425833b2235079e48f87eb1065077e31a81df02da1e7439a41df8c6a12dc23f416d8c9a43cc9238a3702da2b3409a800b0c4a204457e806114e242245dc88dd1de221820b6c64d03be079c35d8045116e05b20f3c91703bf193425b862f1e3d06fe9028a8b09b230ac9384037851e06a41c8813515fa002c0308625159a128c632809b2112154c2ab869f119200dc411882515162efc217416d8e3643ca0a6c38504b503f603787b2808301042a789151f2638d207bc0410a9e403400187971c6a153c0708e8903d2246c03583df0f6213dc0f34041922a01840a6850512da1de44f085630ace144428780f7125e225c1e7816d07620e3471a87e701fa090402081bf05920a344ab830b07a210bc174856a829b03dc49783cf0082344c0df40f783be153c48a8e3502da03dc0a681330eb60d32099c6350dfa04cc0ba41df81ee0f3c0b683b1071a245471a87e701fa0904020877915a627840ef86d10dfa0dbc0df82c9051a317449889351a2e208c39485990621))))) (q (q (q (ReplayFast.packedGroup 6 0x115403787cb008200a428a80fd24fe1f5492786dd125e24cc461887f11c6116c22c9111197e287429b806281fb2fdc015406f804600ac005802900de011407e874102662fdc0bf8455249a14543bc88cd037e11643a5924e82673aa4260838109021e8471640fd80de190c2c7806f005620440228643004600a428a84550ef249340bf8f25116e01ac230838706721c2419d904d08b2029c46488c3109e24bc88b90271f3101be015806f01c71fac7ee406f8056008c01d806f00160184014817f01c6020407e86350265038e0158023007601bc0bf85ed001601843cb802901c618d40df8167062e30a437341678cc61de479285dd08aa493428a8c1d037e01ec18b892f126224cc49a88c31a2e238c411845905c61a9c2c18605177e054c51140e380561bf4011803b00de038c23085fd129e059c6cf413381c600ac10081750dfa04cc23d85fc84031de40158023007601bc0bf8f2500521154926800b00c22a7c51990b704e105d60158023007601bc0bf808102ea1de4792800b00c200a410089d108aa493428a843b040e409c34289331bc6238c3168cc71435081e4878a311ea6293a100ca8f0dde041454e41759fba00aa07ec7791e4a14543a08c1d0dba233449886e71a2e0c3a071c02319ed01be3208ea909820e043f38ce4804700ac071864109b234fc011806f004a30aa037c0e323a601ba011c7eb004501be071802b0c8201bc07e87070e1231c4697837b00d103f607e896681c701bc01580e302da3bb2071c0290fa21c5c037802b0016018428a82010fd6038c31a8643053a06fc37e8d9f062e153c494893310be238c2728cb9078e284486a40e3805601bc00580e3008a1bf46cf85ff02ea1184712822705dd05d607e81a281c7080401487d10a2a05d4923804101c60a5c80e88dd19720b320bac717010200ac10087eb00521f44037800b00c21154158817512b2428c1984175805603f40ba8206856300ac38482b10056131402d42b1a17a081e01480e38fa2038a100c0290fa21c5c037802b0a2a11547cd87ab0b1a3ea43d68dcd19b62cac72c8137040e37c43a08c1d0401081e1518329064a081c49542018ec61b92071c515056101be015806f0f46038c32091d302cd038e015806f0fce3bb43da800b00c200a428a80e306c2491c1588297203a23741004297808200ac3f58a9315522984164829685631154595877905610d86071802b00de1e8c0b34331983a1d046f190d482cf42842ff40e3805601bc3f38eed0f4a1fac3da80290a2a1de431a86430ece1d9401f80e3053a327c638833124c6059c02d901a866338541ed806a862f145411042e3861e1a545578e7d14950a76321863501021b7449f829c80df00ac0378246853b1f443048635053901be2c68e9b00560b8c31d8d3f1c9e1314151806e85c700ac3d390cb00523bb43e88e9b0056145422a87791fba37c41ec82b180f61d7c4f8429d8e820c3a14cc5150fa22da465c42978056002c03080290a2a1ed43f38ed1236e3bb213dc5150fa23b44666892f125224cc461885f11c6116c22c84e509ce0fb465c833102420d3c450885104f508863bc8f251b4a1e0462e82971ae906fe54f8a9913ca2a3a082c6851bc503ee3138d468057115414c8105005600a400187bb0ef2115428a80fb1ae618d4823822109162cac0df924c844303ec49e88c3127604140158003005214541108459093e4952110c6470a2a000c5f68bd1056103ee6b980290056041407d822084f702246814221820a18d401480030aaa00ac3dd851508aa1d646bd8a77093e116419d85e30d02369449988e319722a1c88892571cd903ee00185550b9a1eec28a88bf1772230c42f88dd125e139427382b10f02039c34082c30eb22cbc4aa8a770c6a32e42f28a8701f6199406f879f1b760b9c0ff82c0820b35cc014800304f600ac28a8105044224bc4618759053729dc6848a8084431ffc31d87bb05621b743408dbb04423d5a082c0030ef2041213dc02b04f600a214cc0e1102909ee0018515123a495468488c3125e000c28a875901bd096605c814481bf296462e8a748057037c6b9402986c2299412c802b005211543bc800b18e609ec4088f290f0a2a5c5b18f2d14fd09ee13d8fa68183002c060427b805209643258a7f051e2bdc0158af90d0a0964524800b00c211546398a65005225b43bc827b0532136418b8a970f7e30ac34682c9089e010404e8c3305d20bac1db817d0c1d0a66005845518e6299412c802b15f200a45b182e30d1a2a5a12cc02904b219047d342599f4e2bcc22a87db18e60964056428f808a0a6212cc02b15f21a5401487791d5209743da87eb053633043be8a97010209dc4988d171afa29240128b63116500ae0148651015a130469f8360805300ac014916515fe1fac5d5900d051e0a8c7b1918120ea190c37e901f10ed00ae147802900560c5c1b0402b853a2b4c22a8b2b0ef2153483a836f005623c45e484590c4a002c12c436f80521ffc73a828e853b0a3c2628029054645946958afe851f2994515809b08aa124c014836100161fac0308c731d8a22fc464885f110a432c17d8cfd14fe153c0fb8ff109ce0b0c71280e71f3905260708060805311543bc8a9714ca00a4515849316c6052483480e108aa324c0304149851e0b2422a800b18e62ef2014c02915f2) (q (ReplayFast.packedGroup 6 0x169c011c023026a000c03487bd005a45bc0168023026a000c03487bd025a01bc52d8a99019e01e45478741147e01ec4788bc907662e4c5c7402d825a008c09a800300d21ee403c8123005a0cac651402d804604d40968079024600b426b800308aa1d5c17c402d8246008c09a88910ef2008c09a800300f201a43dc812d0059048e09680cf004604d400180690f7201e422a8779097a048c2a387c9005b34340164123804612f4067812d0e8204d400180690f7a1ee43da807900c2142c0938a5d14da299c69281231a1a1afc1d08a1c824f008c03c84bd019e04b43a08135000601a43dc87b50ef211540938157005a18ec2df831482af0a843218774824f12f43da812705420cac3ba8eed14662ad458286090da9049e3da8135000606fc093412d804604d400180690f7204b425e8b91050904b60118135000601a43da812d171e2e4432384d70ede0a9c0118135000601a43de8174825b008c09a8003165e01e40d98022819f055c0678023026a000c03487b9025a191c7768bbb0eb6072c8d6412d819e01a40ab812d08aa01e4011813500061ef43da876d0bc6179425e90af1dde05d68d9927e82af01e40678023026a000c03487bd0f6a2e8425e81b324fd033e0378023026a000c03487bd0f721ed403c8779005a033c0ab81bf22dd048e0918a5a82af008c09a800300f201bc3bc80690f7200b406781278eaa1afa016ca6d1dda28cc55a8b05178a00b207ed28f05a9033e03780690f6a008c22a86eb0c763d5c22385fd1f6e038468c8b7e80df008c09a800300d21ed4037864317ea05d45c7407b8692189c2e94069804601ec40081bf004601ec4008135000601a41508bf50ee2441c25e875f240501a607e802300f601a403c80cf17d61974196806a81fb01e40348455004604d4001807b06560c5203dc07908aa008c09a8003024e01ec3fe81bb187e12f407e80610a8e18ec72786eb1d0e0a9c0ab85330cb208ac81c905a8377008c0dd807b80d201e401181350dc6008c09a8455050a038403c8779004604d400180610a161d6453b8a1f094e01ea093c12700f2008c09a86e30046049c0ddc1351b7235ca093c455004604d4001812701fa0522093c0690046115425e8167024e142c0a44127804604d422a828500f201744978c79024e104c5354127804604d4142800300ba24bc43f812682cf1ff461f4069804604d46b98023019e12f45c8813508aa079c8d98db500f2193406a87db00c2000c7858f0302ce17ec0dd806904a106ee2b6875914b206ec50f41e780f2033c01184bd1722035403781b310f5072e25e8b91026a04b4035859d07f506fe26b81228377142c04d83f5151e2a7c54e8685094e3c420d9c63517d60b2a0bac13517a635ea0b3c63520be39540dd81ca80f311540a48023026a134c03c8b912016474c00181b3171e301407e41278eb229d450f82c918c103f621f80fd0eae289a07ec50b013649fc85f8f2d125e481c53d40cf8042008a060c0c114c101e6011813500f235ea060cad5148a33e45494079804639dc22a802301c201842858135000601e45cb80c11a4645bc39e82c9125e21fc924910703ee313a060c65709a62f7203cc455004604d403c8d7309a604d4320838106ae33047859293054e285406785de80f3008c037864107020d5c6608c210c060a9c37f84bb140101be50680228053102c2088d308047008c8f2807900de008c015800b00c21e5c014851501fa2a0c4ba81271b9e2a6c62e82c904f23cb482b8931126624d4619809d145e345c4718823098a36544928eed149a40ec227824102fa052c17484c302ce030458680810d0a1c9a0b3ca9b149a090428a8ab10c3612a424f80ff0d4e1812093c06f004600ac00587791ec615c438888c3125e3bc427c842a81fb01e4037802b00521d7407e87eb0ae23a8c5428a77204a3bc454340fd92aa01e40378023005600a428a839713fa037c53a84c5125e24c449982c91b2a2494461887f1a2e238c5438ccb147a09ac30b87e9048205f454280c114ee3a9424f851d024e325a03cc06f004600ac014807901fa059c3f585b502ea1d7454389fd14ea27942628cf914ee186451e4175804600a45878a9b13ca33e482b8ab1149a4924517416781fa01e403780230056002c030802902ce2c045878cdd13ca1a544978ab118f2485c3868cd11499059e015800b00c200a43ae8a81150e27942118a770302485c51e40fd80563bc403740c99aca2f040f3407980464792037c753004700ac00580610052145422a802300de1f2c03c80fd019209c493f87d5249e42dc50f8dd314350326037802b0fd6059c0648ccf1945032607e80c900560a3c3a0802308aa01bc0058061005214544fa892f118644443af8a27211229820b3c0c900de008c22a8c88819303f403c802308aa01bc3e580290a2a18ec3208ca305f21f4406440fd8c6a01e4037802b0052115407e87eb174209340b387d119461bcc1d48e1e82cf01bc07e845500561fac1268635004601e401d87cb0082002c03080290a2a059c5dc88dd0b4a10b42bf806a82cf184c22a8515222242240b340fd8b9a01e4011845500de1f2c020802b001601840148271054e49fc164801904f6328a03cc02308aa01bc3e5802b0016018401480fd102249fc3ea8613216e01e20b3c75f144d03f601580450046) (ReplayFast.packedGroup 6 0x28f43108a59030200cc3ef80e1052a137c1518a7504820e5c13b8a7f017e25541c88e9b150601b404485d7224a23c44798c1314f62f2443789091b6e117c0db86d1013a00d43918e8d104e1a641f540898c4206041208343069602244338895036e00d441288290892410404a888111062d6473283f116d60544163810681130d2c1a18c13179639941e2406d8c4206040c98f5f10ce304c60788690ba900ce53c80e114fa008c14a84df054629d45458223150e0a9451e839714b209dc53f80bf12aa2a34186815714ee13c454081810c4200cc820806d058a0b1c137808908ae0d2c1e882d310a2219c436887511c6139c2c180ea811329e40118a8b04460a9414a82a3072e0384546830d02ae29dc2788a81150e28f452c81810c42175c53c8023052a137c53f88f1179235cc6b384ed14f501b653c80231516088c278853a806729e4011829501c20c3426f82a5147a0a8c1cb8a5904ee03d4545402f854a28f41518a7514b213443b6802f151601b40058033100a04dc15287fa80671ff45438cf900662a02036c2a5147a29641518a75005e2a2c0448a8719f2408c540402f89a21db40368199005d01b62968174805f13443b682230ec229641518a75054a28f43da8c67151a2a04036819d033e35ec268876d0f120b0c1528a3d14b206046338a8d214a0a8c13b8f07011a09a44408b5917fa00ba0cfc4d118ce2a343b08a59054629d41528a3d0eda1ed41118a8100da067c3c9853f1ad6134463390a50465067e2688c671af101b65438a8500da3daa0cec4d10f0506662688c67151a0a947208b2e826f04dc540417589a207143c180dc82af2a343bc829508aa055c0b4c0e109bd055e22a839104462a1c3bc829514fe32e446f88e11186345c3ec80810db62a0c0cc829a829f0a9451e82a314ea088c5438779052a29fc21d814f0eda13442628a7914f6038453e84df091a24045408d870101053e3da91a7072d03d653f879704462a1c6b988811a2e2ff44418bc911c629d407a8b590352053c53c8cb914ee13c45408f5f0eae063c5cd8a7a829f29fc3cb82231ae61d840d4802f15022e64122806d0fb100be53a8223150e09043cb8d730352188479f81b7150a00bc1dc8d7a81eb29d41118a87048229fc0d486090c6a19040db829b14ee00fc3ec803114f232dc0408a1f077229ea044c2231516008c53c812d147a134453e8cb51ca21db469f8a7504ee1ed43fe8a8d14b229fc186850501be24a442f8c7701120604540408982e6088c5458a75059225545c48a85165e3a3c5c3868101ea25bc27384e501120f341e4860a826f088c545802314f2134469f8a8d1ca209dc65a8a7514b20b243b687b5025a28f40c0895d0d0217340d58fb921cd04b6329862e823f173453b8a75004629e43bc87170d2a187c08f8a83220e002c53e850519ba378c499808111c61d6c7b78a7b03be287a08fca770c3e1a5438b859514ea008c53c8955023e0184005812d143e054c09b8a3d0c86296468a8b4114f62fb42ac4137887627344888d3a825b008c53c84ab024a28f208fc43b0c3e1a5438b859514ea008c53c87790a0a33746f189311266020468b88e310d63dbc3bd8a3d143e3b341528045188902c653a8a1f026a29fc0a9800b14fa14141cb802314f22a047f98a8719ba24cc47180b10dc2034c2b589bd14f502c60058a7d026a29fc540802314f23fcc5438cdd126a208c49988e3126223fc68b892f11ea31e434a84cd072229d450f8153072e2a0c6b186bd084634e419d8127147a195c52c856d059241f40bd82e701622a1409686d10e0a1c0c6c08c71085a10cc08f83bb033e0dc42f9412d94ea287c09a8a7f02a6002c53e8505072e1ecc2a785a90932301453d4127804629e47f98a8714ea049667c8a5882470bec06740ff8c6614ba067c7c104361ed406484b080f70e04220406980c2040c57640658e3a170418581250621003e0078013036d013e3f1853c80831d4c562802316261f7c05f804116022c3c02784c5072629343868a8318ce09dc32e839100ca225c4858293153609045348ac500462c4c3ef8f6b161a35f4340878f05860c2c6db8fab1f8101965348a4d1602060454d897518f230d443f88c1009a250c6b082d280832a6c587813515ea002c573897500822b14096850116261f7c349808100ca28bc6c490c1149a186c55882411cfa127c4858911118630d443f88e308b611642c186a7150629a404a809d068a0cf413c85270c1610d40ce81b080cb04b4005813516261f7c349808115ce2bd42808b0f00ca3a8c0518ab1149a1f1c7b74065826a2bd40058ae70a020d346328a6880832a6c0328a2f1dd204d457a800b15ce2c4c282804080cb2a6c587813515ea002c5738797190629a452682411dd22c4c0a780650a0a31742278ab10c3624c449980ff0876345c47185a51cfa1a9c2ab821d0c09019654d8a691906293414684d1161e04d457a800b15ce2c4c2828c5d059224bc4988933126a21fc68b88e3104640ec2d1814f1562418c73e877b0d02019456b806916c1010609a8af51626008c5628041091612b45588e571a4d010609a8af502a62c3c0118ac500f616a42d78f6f0082399c55884b71a4d01ee46e8bed1a2629a203cc1371f06322c0b4406f87921424272406986ca0d741b1800b06b60a0c1d5402d8006))) (q (ReplayFast.packedGroup 6 0x19453f80f501be15ac53d849902362a1c1118dbb1516296453a80230592054c53c8ccd09fe141403080bd0dea04bc4d48a3b1caa0594013841f0b720e2a097c643045a3a1c03583330b71046e08d8a8b025e29dc09b82250fbe037c6bd413794b229e4019811b151637b453a80df14f601942b580f514fe00bc50f81691f4904be0328a7f005e287c019811b151637b453a815301be29ec24c856b01ea10ec2d688df118604bc53c8169222104be06f8a7b02362a2c09787df1aed04be08d8a8b0d86046c545812f0f222a0430f806501be15ac0178a1f14fe29ec24c80f5087600cc08d8a8b1bda29d40a985ad11c2345c38b8081245605da097c0df02360f9c545411b8e2e037c53d80f500ca29fc019811b150204bc08f8bf71aed04be0118a790ef20194017813b044a0a8405888048237008c53c80330c86046c8188a768237296438b806514fe037c53d843b1aee00bc50f806514fe037c53d84990066002c0228bf714fa438453a8505118d037e07a806514fe00cc0178a1f01be2a34005804502662fdc53e8a7702fe29d42568a8702a610ec08d8a8b21c2141477c8a58823700cc07a80df151a01145fb813302fe02045438a77150a019453f85e7014629e48c48a8081eb019401987b517ea0e5a06fc79700ca29fc0198643005e287c06f8a87044636ec5458a5914ea008c164815314f212dc07a908b14ee09242568a7d061a302207ac2231516008c53c8065006609b41cc81aa81bf1e5c03280330c861c5c68a8a7900462a2c06f8ded14e9037e3cb8a5900ca29fc0178a1f02a600cc32187171a2a29e40118a8b01462a04251809b01be29dc21d834902d22eca06fca7900462a2c0518a8100ca29fc01981a9005e287c4aa839109820e042b9848111be153c0b48cbe80cb00cc14a802314f2427403284ed0041019614a802314f204d418c4033806629fc09a910680672a0c03280331b81036608d806080cb1d4c03284ff0b2a036401785e7026e103a032c59501b203d409780df096e04dc53b80651ae504de06c84b7151600bc09d86571ae6002c0588ec706c607241ba40df805e287c0978a7502a601b407a8a8b0b2a15ac53d84990b5223745f680de825f00cc3a6411b80162a32019c0d9096e00ca032ca7501ea2a2c0178a1f14b2037c03289331a7e238c7b78a8681eb03642f3874c81b300bc50f8a790a8e008c53e8a8b052a29fc26f80d914ea01b407a8a7714b231942aa8a190ad503d653c854700460a5426f80d914ea2a2c1118a8714fe00bc50f8f6f01df237c461911081b329e40178a1f00460a5453f84a30a8e137c545822315060a845cf8bc71f662a0432b8d7314ee136c62f8571245502260118a7880cb195c53b8653150e19345408a83005e287c53a806d141a29fc08f8153095a10ec5458d73001637042f38a7901360d2426f8bb280670a846959106805f00cc2688089005e1d9c52c806514ea326406c8d55220d036606c802f01de18d45408a5900ca29d40198cf114ee28f47a58a7f01121ffc54387b5150a020440f40d9811229640328a750ffe00bc01980ef19322a341cd8f4b1932134470c82af070e04bc06c848081df00cc52c806514ea32648834065860e022401787670f6a00cc26880650c9a194c09d8d5515022a1c5418a0d14fe047c54587df05e10196044802f0ece00cc26880ef1306191c64a8a83141a23945438a7714fe10ec6658a3d060e1ed44aa8a8b100a0b240058a7d0a0a344c49889351a2e208c3ec831d1e1a1c64032869b02a20faa077ca3d005e022454080ef151633e454387e70c76441a017c03309a200bc3b940ef947a02243da82231502035c3ef8a8d0fea00cc077803f0cba0ee41cd40ef81121d9c3ef89991ae5022601984d11c9a370c3b68a75147a2964036808914ee19447588a871502035c67c87911515035e5438a8501023daa044c0f514fe00cc72684d114b2370c51e8a750eda02245458223150e035c31a8a8104261e4454240d784460e44361865c81130e4407a8a7f0066134452c8dc3147a393453a876d0ef20224541811b0c8e2a1c3f48a8501ae1e5c3ad80ef14f5035e3238a8700da28f453a8a8d01ae215c2828d13089e24c41738d1719b61f6208dc0f514fe00cc52c8dc3147a393453a8a8102362a34005899514f9046e87380898066134452c8dc3147a393453a80890ed903d601984d114b2370c51e8e4d14ea1db414a8a0d011318ec2db863519f22a02036ca75072e0a5409a87bd151900ce53c802315160a541118a7f150e00cc0368a8101121dc426c84c514ee03d43e28397020f167c54640f594f2008c5458223150e0a5453f843b14f612340a4408994f2008c54587df1ae629e40118a8b0fbe2a343da806d0066088c543829514fe266453b843b093e038426f830d0b4a2e8c14d406d806629e40118a8b00da1f7c5468d730c6a25641cd406d80661dc482284c50e9900ce53c80231516088c543829514fe255413b82a3054a296453a8397147a09040708a7d09be00cc3ef806d15023ac408d8a770102053c316849f0fb218d448589111506230c61a88e31d86116487b85830d4e0d1419e860b032e06c2036c5cd14f2008c54580330fbe038453e829505460e5c1528223150e29fc0368a770876053c246865d12ca29ea036ca7900462a2c1118a87054a) (q (ReplayFast.packedGroup 6 0x4be0018b2682530f341e48690824f35ac0e141258db2477207fc7b30da21c9a06bc81b01fe035a08fc7e11ef1041e3c88787020d046e3c981078fda19e2080c63d106103d617d8d9e81df3fe471240df8fca3fe46118e3681b30b3c32440c58fde03147fa8e24818b1fbc7fd80c481af1f845f840c783023d7a061c42904623fb2058c05506ca40d2044c2f71d79021e3f882fd1c66403c3838c7080fb1754130877e80db0bac21a40658af62022030c48710b501460118036807701ac31b8363007601842f4837b00a206f444f40618b0a00ec31b83630bd23044363889f0e62379202fc22703d9014609483630c6e30442bf8c63082e43ea01dc6370af900ce3f080c8806318fc5f0880f0b0231c2017c02702062a22013c031006614c402f8a8b00760144546813514fe002c53e803115062a040198027147a00bc52c818108462a1c08081aa805f0144546813514fe017c545803b004e28f4540802f00da049c08f8a870fce30fa02fc051151a1f7c019805f099a1dc4013802f0b3e0a9a02fc22300a22a343ef803b006600c454180270cba18c2028c03121cd00ee0188a831b8200c4019802f21222102019c0311ae629e40118a8b0066167c53a4033806629e40178a1f00460a5453f84a31516088c54380310a8e137c5418027147a1f742f88a770c9613c463384c10ad6035a019ca81007600cc53a403b80622a0c53c802315161d540834033804e00bc4e28031147a29e40118a1f052a151c26f8a59222206043a14031804e28f40178a1f007600cc53a805f14ee018454380310c6a2a040288a7900462a2c14a807d14fd014601d802f104100c60308a87004e28f40178a1f00be29dc01880330bba29d401d8a59054e2f9c3b98a79091612f404d8a7f17ae0144425845d15010186019803b004e00bc111863b1516008c3928a7880bf00cc01d8027005e19040614033807600bc0198641201242b2019c0330076017c53f8027147a00bc50f8a77006212b403287f70fd61ffc5458a8d150e008c316843b14f212dc030906d0749018645488e1172a0182032c03b00ca088c31d8a8b17c60222032c03b004e0194540863519f62f8c1b34065807600cc02f8a7f150e01943e887c515163ff45464065806600ec02f8a7f14ee009c51e802f143e29640288a79150e10ec31684ad01b20bd447180bd1fba29f45ca8a8c80bf2fac25e880106ae18ec64e403b806601c40138a3d005e00ec14a802314f242742648a8700be021c0af880106ae172452c8941036604f40a18a810d2a06044ae82c318aa07f4160403b804e00bc2b5803b00ca1c5c6bd800b018e29d40588a8b0fbe035c53c86e101be1cfa06bca7f005e287c26f8c6514b1031e6bd8065007600bc50f8a7b14fe12642b580c714f2008c2cf8a8a818f1c5c3f5803305fe336c7cd800b14fa009c51e86e114ee18b40638a8b0a0a43843b140c78fd61b843bc80d880c302f40304065950e35ec0198027005e1f9c00c86f3203e0a9a01dca7f00762a1c111863b1516008c3dd80c714f22a340d586f300c900ee53f87c5151a017c545859f00d900ce0198a87007601b402f8a8b052a29fc3e2810680bf1ee43e88a8d026a29fa01dc033150e00bc50f803b01ae29e40118a8b052a1fdc7008a7f09be128c02f8ea91ffa29dc546843b061a03bc2d2405f94b229ec06b8a7900460a542b5802f143e29fc01d8a8b1c02137c3fb8033150e009c51e8945202a23245dc888511ba32e453b864113622a04278862b0e0e017a06bc027090600cc06b8a7f0b96008453f40d7806600ec53b80d9004e28f40178a59150e03d4540862d143e00c42ca84ad08760bd445588e31d220e8c19d8371023615ac53d8e7b01ae14141b98060823712dc70740f5804e38f40198a8714ee00ec0d98a7f087600bc50f84ad0c6a03640138a3d12822964316803112aa15ac39a818f1cda0cec1ae83a51b46229445688a908122fb443788e112ae06d411c84f481b329645438027147a29dc316802f143e00c454582950fee390c53f8a85010212b440f8a810c6a2e84736833b08c60d941768bcd0f29035e5438a810d2a009c51e862d01021d5c6f180d8807700cc01d8087852a29d45438027147a021c31a81251501021e0178295004629e4264802719ed00ee013802f010e29e4664808714f200cc5438027147a00ec5408a7f14ea00bc50f8a770e7e174425b854f21d9021e01d8a81006602c45458a7f14ea2a1c0138a3d005e287c0438a770e7e01f6606807d150a356c54640878066190406b808700e616148fd40d7804e28f454080d714b100ee01980b1151629fc53a8a87005e009c01d8a3d143e18d412281c501be29e425184df1fa629dc24e8cc300be1f7c383862a81bf18d401380b1151609140408a87005e00ec7318a75005e287c53f8027147a037c53b40b194fe009c01785dd14ea2a1c01d8a3d143e1de40118a79016218d410a8a77006212b421d869d0da2037e2cd8ea48163008c53c877914fe2a1c0178a81023e02c440286e08067009c01782230c761bd4545802314f201940d580df054e2f9c0198a7a81bf18ec7ab8fb71d0e343431484b701fa2dfa063ca7f0f6a0e5c3dd85eb151901961118a8b004629e431d8027005e0a1c51d8e55096e031a019c027005e0a9c00c8d76804f00bc50f80330c86) (ReplayFast.packedGroup 6 0x36da00dc01b0012038401380551af61f7c8898e1516da397202ac75d004d006e5a3804b0a72043c3568b530446015433882c104620264050801b00e210a421382d6803719c4337806b0012038438980750035028602a8b47009614e40878b530ce20b046bd80998e06065a02ac04b02fe1eac6a082b91f76065a025c027003b1f7c021401b870e2cfc90c8338801301ac04c80c3057e002433e83350036224c76f401b81320afc004867d066a0f5415b80b90276015407485488013030c04c82bf0012224c5a38405004e0b842a487590095002604c800908e611ac08588ea80131a0404c82b500aa006c061835906aa0d74199927501962d1c6ea80590412030423780a1001200747a68f4b1b3a04c406880f2803b02640738055003600843da803701ee201400580690dfa055c494885f20ea141427340098142015400d80c30eda007432e86ff0e02002405e80cc8183026415a805500361b4406184c909a2362c06080cd017a034672c8f18819b03cc09e87ad1af5030601e80370ed21d9419081d91abe30746978ca323c203044ee85d88197006c04c805501da114c6bd40998036030c03580990ce219bc160820f00922d4c065835906ba016467486cf031a045c5bf86f10e5e1ccc396846f034e1dbc0e98df4819711cc235811711d50266061806b01320334065847108e6034426480dc81a303443c840cb86b2032c02c40dd899a0adc02a801b08c615241ea8813084e0e3c37e8d7a819b01ac15b8099004e023405080b90ebe015453080c309a2037401b801b004e278406686ed0dfa32643df819281bb1e4415680d18f12365c6b540b985c2009a04cc0c3003601ac02a80d1022e046404f8111058203743c980b903d619d4083833b06aa0d742338021006e01a46bd8e150132141416c89e0820f030c00d8055102626d421384c9099a0e3c63886fd02390346061801b00d6034419a8675112611ca068c055019a38543a940cd80aa35ea04cc03700d21b4470a84530dda110c3b8876d0c12197415085430f7e033404c892e819b48ec0ab409998f241d404c89311266345c47180cd1e921a5469c828a819b2a6456a877b155d026666e82211531015600d8055013201ac25b89b500a60cd4199837d221612142408ecf013e132c0d280b50852164204cc06b00aa026402c81750036009c1ac83d51026079488580a118e202d45c58fab1921026602a84b7013211ac065c25300d5026606184b700aa026416e81e900ae01ac6f48b4f06a20cdc2a4848509020fec06885b10ee102660f482c100d637a45a78337043d015625b801b0186009c03c86710cde3ad403582c100aa01645a38dd51eba082401b809909fe032c409847106f20e1c0468ee10b96077c3eb816f1a4613bc5c5819301a244aa065c4b706aa0ccc2e5848109de1f5a04cc4b708d6321c1aa83331dc2172c2428481019a032c7d591510ee1015602988931a51006e04c81e903d601ac00d84b700aa01e402c89b5066606940bf4079880a353a02ac67709360f544da80588037026415f806b018604e40f581e9003619dc24d83d5066e0f6c02c8009136a132426880b900aa162c0a28115022211ca02ac7ab0eca17f43a9401b81320afc03580c3027207ac0cf800900f20ccc00d82031692041c5a3858b08e606cc0888258803701ac03c8333013207ac0cf8009030e0afc061813903d204b4239846b09921334268838f017202840b5814500aa162c0b687ab008a006c367412d80d601e4199809903d6067c00482bf018604e40f48535080a05a402c84cd09a204541c780b9028a162c0b687ab008a455400dc765003501e604c81eb033e00243398187057e0acc03580c3027207a4729833906aa0d6402c819d1bde01e429a8463022a04b405c8c3f028a1f9c2c5412d804e04b401f8f3b028206aa03cc07902b20d7a03cc0b900f230fc0b3846f0fce044408ec58b028901e62648467023a01e40cc419d818606720d9c4d10559067e0618027033e10940d5c7b30085067e04c867300d6030c09c8e5306720d541ac819f0ef237bc6bd87e70f55067e01b829504462d242c590b0833b2d246bd41998f6635ea0c3d0cb1af505a623589b9080a113209cc1eb03d202f47998c71057e3e1204cc099239601aa04cc09902d2030c035867f066a11ac26886c8813305a404680c3004e13fc4498469033a016433c820f168e37547ae82c1006e152409c8ee1026a19fc04c8f4b1802000c46a819882d3061c0b4819d880a0fdc33d41698186061c4498168830f11bc23984cd0e6e35120b4c05900d6386c67a89ad08e611c4264854881870aec061818700d60ae40ce84b71ada05a433f8335066e0f6c80989b508e23d9c24280a1032e16442d880cd0ee103a60748d7a833b0ae40c3819d0cfe05a41818d7a833b01ac1ed81971af50666034843f078e2834796909d20aa2a6454f8a930d2a15941db419786060c0400441939e5a47820c3c2fb02ff000c3ac802682eb12dc61e416988a60c12061c1690112482c1ee8f3309fa030c7c74169817a002c18284fb030e3cca0afcbed1b49055e6d2877f14ca0b2454b414f9ba20b94160414995f22a5c5798a6515ee3dac524414380460a5457a850118ca28bc01b8223161e2c0445e8f6b23a6293209dc46b11d611ca09bc55d04f20c445df82c5012d)))) (q (q (ReplayFast.packedGroup 6 0x306c015803716ba18940118ac922920214698402b81c2002416d87f70421006e00c80030012006c3bc81c5213e0b6c3fb878b052a08446b6802a8037001c01380370046377c0038a0d000e006c6b9402b80d602dc24283332109006e00180070fd63e4c64c81f50b1201ac05b83770909006600c80071f02009a00cc00700323bc46b94019803212dc013801b054234ac021401b800600242578069010200642f38037004e001c5068741096e20648f0815704f20b24498817f12de345c47f808d02ea11c42378549022a006c03f8369248e370c1528eed066603941df8481034a071c0e686690f421e9493e401b9c0a006600c801a8043009c77880428033001c00480271382008c01b829501523e240048223010203840348003000e015457a8b01153629a458783952312050c55885551431000e00c800300422d9c05180508043000c0038021004600dc6e48d728043006400dc007003500760038135005a0a52001c019000e009c00180450529000e010801d0032001c03182231de200dc001802b0b4d018e0708007004e1d745b240218032001c01380210146017601b80458046377a010cdf9054e007600c801d098a249409a8b910156035200ec01d0032427c0038223004e1d741ca80410085007601b8019000e008c00dc0551589006600384b700d60d745da89b516e6006c00c88e50d85006e02b807916ad006600389270a91001e00386810032006c39b8fb08033006400386810012009c3a08037003a1e3a00cc009000e00643a080370d02006c7df853f00961e3200cc0070d02008431a85e504160622003c0210036390401380070086333c00c4007804200240138081008a001c031805d0b3e01d2031c01b00c61b8400380890fd635ea044c007008a00240408021004e01d63af912e80c700dc0038009010202e40108c1d00ba002c03480750dc901766bd8007808a002404080b90042006c04480690016071412e8c1d00ba0524402800717ca304c1538909061e3bb202ec01b017a12dc15780b70f35001e0448069001602e400481c504ba00dc02280810042006c402806317ca2f8c48482a7000e2fb4776901309fe0172044c0450012020405c802102fe2594071803702ae24bc4988c791a2e13b4031c149183a0c3c5a88a6d08ea2c12022c0b90042006c00487b500c6011425b8fdd02de43747e4878b12b60e240444063801607147e440458042006c3da86e1183a002404080b9004e1d8403486e5008a04bc0318dc9006e01d66518de30159018e65180ad0fba0af2022cca30f8a02b2010c643003600841508bf717ce35ea010c0450042018c276801b00ea42742e540758036190c5f184b7100a09b4477824902ca26e2031c01b0c8600845f187b5008a00dc255856d0012009c0058069026a0064069808100ea1d040ab892f126224cc43f8d1711c6018c03f808d011e3cac54b408f8a0a3cb454c8a8f091e2a7a03fc4b702ea11c41b4833306f9018e53285051f1500860228643003600243b080210eda132403f89a9011e04bc00c87bf00c5023e004807f1352006c32180210eda13240228037218a018a03fc07f003235ea03fc0450c8600846bd801b0eda13240048c75048e059429789210ade3ec409e814e8043008402286430036002403f800b017a26a44028165101e0f0203fc7b500fe018e00d84ab008a0024013803700d21d040ab893111fe24bc43f856d1af600640408e3908ca2ffc3af8ad915aa2a4c513866717020b240318dcb011e07c40bd812880ff01d43f38d7a80eb0114321801b095600240b28fb10cb6101405840458036179c1f38009038a088c040801b0bce080c2558643004e1b0c370876d0916011403a875f15b22b6c56a8a9315521f741cf86830c3e1fca03ac54f065d01167f880268037009c00d8023006e0a540bf859f12ca1f7c123854f008a16347f88023006e088c070802724fe01d43ee8ca280eb01a4280875f088901160bf801b004600dc3ef8247052a25942cf8009044603840348027008a084416f80751d361b9405685010ebe298456a80fb148901d67c182a7017602943b787710c82036a00dc0270036010a022cdf10759006e013801b006e25946df401b80362a440048ac701c201a4013804502fe04d456084d50032020456486851406378c4988aa71a2e328403a8a42803318ec3798b390fce0dac7f790d320ce00643a4842503821802022c0a1008a290c30480270ec21d6409786f300321f9c03f40a1804e297c0228a430c121de400d8a9100122b1c07080690ec22b248028759125e24cc097887f11c604d40318ac10c4a05cc0508ac30bd23e34553877b1ede2af48358a248143009c30f8aa700eb04cc6df404594be06a400d8a9100122b1c01380450c4e33e43458faf154e2b2403181ef10fe1354290404580362a441648027050218243bc800912c203843b08ac30eb204bc09a8ac10c4a135462e8c33126224d40b9817d035e345c41185e518fa0c44185868102a20b9c174816d01022b2426187268037009c03a80e30085002605c8009003600dc0118075008a009c2b88042813307ac7e686a909ed0116004801b006e008c0bf809909aa2a440708625004e297c16482791866377c0b980450dfa3ebc4c88ac28133006c01b8023001201d66df80268037006c0bf87df0ea2) (q (ReplayFast.packedGroup 6 0x4360ad852b016a083c086814481e7021413b810b020e01c4017805504fa014407080490156030487d80810d5e0fe4201810f007201d400980450226029c3e640398072193c4444073810a09dc085810700e200bc02a827d00a2038402480ab017a03043d680810d0200246d2893311c61414070854f1c4a16241258329028e16ac6db843b140201d401c864f03ad01260b087f1065201241258c710af605742e383ff04bd01c6340802f020e042c07980d3017209fc13e805101f601c42bc81610fe201cc3d785790e06107448285c680e7093c1078fb480e300bc05c827f010209f402880850152042c004840900e60c1c05580bd1b4a24cc47180710a0a01d444d80651c4a03e402e84b924ca14a207cc43b0a0a369449988e3125e230c498849f197243dc76284591d8614742d7855704ca098c19e84f302aa192442c8237089207740fd407180e601c401587071f9d03ce083810b04aa1ae406982770fde0bec1da40af897e3c2a053c3870671025e02980448007000c34080970102062c069409781a605340f9800280f709f4028405f81121d740224059815602940678cbe808f139427383cd069e03e402340538eb60192008c7e101921d4a001c02b0006010c03d812f0d0200443198e8f02321bcc2f186c700a610640a54053840a1d140dc8188802301ec097814d0102000c0218681002218e4053805f0c72178c0538f8d00a61e4c6b58c49080204b402c8fc31125014e8308fbe8023022403d812f029a020402a8003008600240558681002200ec31b84cf00ba04ec2f2833b045e14040b984590fca23240528885009a0b0c02987928023041c044807b025e053404080030086028434080750022020e04187931f7e0d9474f40838d8600242a0853f0f1201ac0968ef306ba3f0c09c81ff058233b4079813d0f650046056808500aa002402e813b01f602ac280843b0d0e1a2405480a5019e090400882eb05d2020c36b87c70d4d020e3438689010610bc05782c7012d004612085010c5a10ec0088e7d0c3a1b5c04181d10b5d00461208501121624244888913118621d4471882321ee3b0c22c845b0b061a9c18583d10022099c217819103c620d20a5c3a71cd504ee02e80ab01ce127c0318c2f00e9014e2f285e3080204ec029818881ef0d742f140a78c72488a04bc6890d0e0f42048c4550156014407b80a7183d008e09c806b06f2008a041c1510296025a03dc7590111000e06985cd02ae02443f080031ef20172001c5cd0122055c3f084550006032403140038b9a02440ab87e100060564064806480071f846ae87e101561a043d587a9064e000c06080090a021f845e08e250056020c839807b085a01d42d28ba3186105662e681570de6477a0abc0a1010a1a0c021414f8fc621c20a6c0a10d0a021200ecdad003905267db8fd8828315d40fc8b5f193e31c2093c5030281046e07884b51f7e049c35a811a8287142c5f6887520950506283855c801b003439541358fba04d2096c707025904fe029926c827713842a240f389c203ca09cc4e107c9041627083e0802718543698105001237f2006c0130019004600883e2801f003c2bb4135895a138a099c6271f4104c63459126825b01cc0a64015802a16f2002c0150009012602483228247193c20a411d8a02342208cc6f31a0d03c629f80f0822f43bc02141159afe0172088c0850156011475080748007000c09140cf8006033a087c0030dd1042e0018162820f000c144410180060f0a07ec0030d6503ee001843681ef000c24440ef800619aa076c0030f8503a600185b281cf000c09f40e380061292048c00301210386001913881bf000c43e40dd8006433206dc0030f8103560018bee81a7000c85a40d180060a42066c0030f6d032e0018d488187000c3e740c1800612c205ec0030ad102ee00184968173000c18940b780063532058c003168502b60018a528157000c57d40a980062602052c0031541028e00188068143000c58c409980060aaa047c003055102260018a88810b000c58f408180062c9203fc003101101d60018ab680d3000c26e406580062b72031c003092101760018aca80ab000c5374051800628d2025c0030cbd01160018b108087000c583404180061982016c0032166002e005802b80061d1a005c02b0dda002c7e6804116be4194021802c808300ac3768fcd1c2a010401b8f3d008718fc0d18fd880831bb4080403781fa17f2016c09917c231c2015c0030962000c376800b16be032439d874717c202647ac40278006002c03486b3164a38c4272402386aa0ce2010d06504b500760018f9b00ca367a00dc7371e5d006607780de8013002c034400782a208a2001c0070ea6008400380270036007400187bf040600b2001c01b000e009c11e80071ae6000c00480810032006c0118037000e007401387df17ca0a9c776875d161a48dc53440038006001c18d8026804702e40018007004e00ac011831a8057001c7d340238012001c001801d00321c343a08217121205fc0058069096e006c04080270a0a36944978c790ba60cec238808d03264a0200ec01d003600640018007004e00ac6ef8023006e0a9c02583928057001c013805d0036001c013802b005b1d741ca402b800e006c013817f0eba010200dc009010200640018007003612dc25e84c101c2) (ReplayFast.packedGroup 6 0x232447c885f110a4104023843907920fcc33383450da23b7403a40478fba0fac20384210aba04dc017843510c6215436c8125030a1c9c0d68599011609d2020c0a100061f74054847901de0fc411d86d908721c9a01bc00f0206034c004801700ba2ee422c833b00d604b405381390d8200da01ac50108b61654054806501fa226c02580468067040c00780d3009e02aa012c00f01a6005c35686fd1c2a3b748578d050091005606987e30a7a003e069801700be040c0078063006602ac02e806301ce033c05c802b010a127c03a84a30086029406880250702022405681010302090400a8867112a24240d881b718fa063c0ca80351fb22094001842f086634ea00ac1811909003e015801301a6017c08180170172003c06980330181003e02e8015108e219c44a88a511ba242404280090156017428080cf014a00f400780e30202030401280510122153c02c403d813a0b1c5de400f811202ac042800900ba140435385830bda010c3cb80c1001e198c37e803d08721a5c746872b0432181201ec0a9026e054c028804100ea00f4012818f018e02b2020c349026610ec48385c2801f02a400180a10c46016c092855d026e01d42178153001e014401280ac802b00240558501008602945dc804121120474761845900a201d40218523181e304c0448069002a01b42ea807180720402036c68100061bf433c81db02e2063c0c885ff0c8a02b202fc05f005501a60c182c50099017e2dd80d280b704745e18c6a80a729e42508a7e8097144c66240498d5a19e433b81ff215e3b5a020c50d1efd00f61c08606806f341474f40238c7202ba00bc023002e1ed406780710ea6005c06787b5029e3f0c38384c68047005c06d87f901d9005e00b8103004600ec02f4023820601cc00b80231b6600f43568021012e01ac1ae80f703ca012c2288041245e3b6c1ea8fbe804303e437e8021006d00f60158017004600f4041863902ca341201ec017007a008e081812f00e6005c36180a300462cba01bc6fd0cf2385401b8f3d0c72052201ec6c300e61e1c01e40418d5a00246b5853f03d204fc749901106ba041201ecbf90d820024035835d025a2ed42398139013e029c0344023802e18cc35b82f2802f034c060802301a6030400b802b023e010200bc02b020601cc05580d3023e021402180b9014a01d40508213015a000c07480c1007a02c400b403d8972016c3848048802f02e40528075042602b421d80a9001200f4028809902a601b436886d716be005c4788c1311c624247b785ad192e155c0934017801201b436b86d902a610ec03e85d50d1e05cc00b88e11a2e325c11a81cf03b206842fc8e25209d005e00b85ad07d6014a011c4b500461e4408d87a12469008e07885870046002200bc507002d010637e806b16be0e1c23090770082068471281a50972335203ec697191d01ce06987e3018201c62598e94806f385437e803680db05dc484891111f6238c09a901880a7155c21a402f85d201b2009c0c10216004c06280d2802700bc0838073002500e601280c08027034c070810302160204069801300a602da009c0d302060204042803902160bec009811701c61a54038884d0012020403a80850156007c6f186d101e61eca038c1030102021400981170d2a038c069810b05f6002403a80550152041c0d48307021e3ef4038890900a602ac21d850519ba378c366902b12521b4436c86d704860d1c42f87b310f2164c2a7842f00fa0484273405385f6021c7b080968027034c08582fb0206020403a8085007200bc05d804500a6043c00980ab0eb63d840324053808a02fc02940f983d61c1433c40bf817e03ce7128fab0b4102fe17d8cfd0f66114c0ad80b5088619548a040bb8216034c17d81030072041c08986390176000c37e8e151b3e389401b40bb81a6002408180810216021c0558505020e044c03a808500aa02a401780bf060e007c6d2870f1266045409d88e30d4e03e2057c4bf041a02bc1a9407d9b36146c78b4039805e00e4085807b81a60314060402f805e042403d8054807300e40694079815210bc077809307a100e6081807d00721a04085800900f20384362884d003f020403a8085015602f407e80bb087614140af801e81c3040c07d810a80f300e403e80e9020601d408b810b04ee01e408a80e1010a0204362884d13ca02aa03cc0fb0d8a01e442680aa80f312e407d8081001202143408595087602f466e85051bc624c449986d11a2e238c366823500f20bec3d983210a9e32ea03cc20f00f21b3a070c019005501f6083807381820094015407198262fb403e40498342239a01cc10301a6042c07d810b00e2038408382770072095435c87ef076900e6040810b00e20384004802f00aa09f40288681020e09dc0428049015602f487d85051b4a24cc47180c100e6153c712824b0226011407980750c9e0a7c2f0803881e710ec0098cb90b561694050805d028e122c7ae8f69064101ce0398681010a09dc085810700e200bc02a827d00a2038402480ab017a030404080091b4a24c468b90fb01e608d4127824b063e31c405a8145021a100c01c8075087603fa086c0bd0d961c2c6cf8dab0f661b4408840f3810a09dc085810700e200bc02a827d00a2038402480ab01820204079810d18e2044c0229017021e1b2c009812300e9))) (q (ReplayFast.packedGroup 5 0x24012800b010a007434a802900321d4a014cb330055003608180ab004a034c00485050086005400686dd125e24c463c8d170182015400680030baa05ec66880ad0ba600940508fbd060e02a4062808500562fec03a81770d9a01f419f86d90b26090c168887912de024c224400d860e009400480550cc6002c042869519ba24bc4988c791a2e3344056801f001a01d40608bfb0055003634a8cdd125e31e42ea892910be24c468b8505205605dc36682190019007e282903f00520eba00cc0190001003621d807d067e0032000c001003d009e00080268067000445b402f80020372016c001017900960008080803b000403f40198002191412b83030039005e2ba8cea802b00ac0008103002e02ac02e8043010200540428695017a14543be892f118601540698009211201444f2807500e2000404080510d2a02ac28a877d125e279403a8019007202b200ccc7919a1005e00980010206020400a8017019a021c06540178002040c0218081002a021434a805d00aa034c004850b0efa24bc461887f003204040748087014a005c01c805080330004081804301020054042869500ba034c004850b0efa24bc63c80552056175429b896f010e037a00bc50b01363a642e7845e802b004c00081030102017400780ab0a2a015402180a900f6030c05280df005a344c050892f1262230c47f905700a2034c004811d0022484c6198075012a14dc0bd818302621164094806316fa2eb42f7804480230b4428f809d2425003e0f980d2800300ac00080d300320302000c011002a000400b805d0156127c03a800f005500460008017002a0db40078053002212846ef40118e9e2bd2007c001002e005403180e7185e003a000c00f01a6000406b80108003000401580250181000608180a10006034c05c8009002e017404480a5002600cc280803d010a1f74054800f005603043af8047177a026c04a8051006e221c44a88dd1212160c3538001047e0c2c1748273005e10c44298041079a11e40bc81e1106a20f2020c12b119e234443f88ff009a07c433640018142000c280803d015201040008c2f08720f2403a834500961162023c01701a6002405c800f0206029402e8085002600cc060802b0fba140401b8887112a23744848583014a02143ee80090a021a9c16280890ebe03040158003007a02a4020806b025a3f0c00084390b5e1694184854f01fd000600087dd07d604dc421802f086a054c059819b04e9010605080030a0200f4054804702520104024843906823ab4025c8c3107d01261f58421086a215436c80eb0cce217427540478142000c280803d0152173476188bf118a) (q (ReplayFast.packedGroup 4 0x5c259857503f205048298481016a17d42fd809903a9000600980d30056021c01580d30012001c081808500aa02a40128307005a02ac00185050b9a002c0a680a11b4a24bc4948933118621fc42f88e30002017409d8e791a6a3b0c028800d00ea30bc07e8027006a01bc1e682cf000a05e4619400d8a0a3b0c73c8011087632e428e800d0b5e155c06c826a8003040c0698009000e0094005814d000600ac01d800105f601ac7b2835d0dee00cc09c863900ae0fe403b400b8056000c0698009020600940558505000e00b404286fd0016017407a854f0286237465c80751dba0302006c5050876127c65c851d0b5e11642ab864902aa0cf40bc80608017034c01580090206009405585050006001c0168085007601d421d80f50042153c3408f5d02be01ac46e835d0b4a122c4da400780260304015800701a61bcc0334007801e000e0698003005a1ed406480c08007040c055802501a6002402a8043002a000c0608007014a2654056802b17f600c40744007805603140808bfb01d1000e08180ab004a034c00480550086005400680a501be2654056800b0182009405580090a0a31744978c790006174c050893311c624c468b8c3302f6060c4ca80ad242602a40158bfb00ea400419f8031010a007c092843b192e001c81680788017) (ReplayFast.packedGroup 3 0x980c10016040c002805d00aa001c000802f0112009405280d5025e00242858f2d0136014404680df1da224d44118003010a00ac2ba8c2f097e327c01180ad011e00fc1208fc501c9002e060810301560004003801d000a017402a802f0112009405280d5025e00242858f2d01360144001808501be00ac6178c2500ea3f0c6e68298800b00ac08180d5025e001405580c1096611f2002c103000600ac01d807501aa04bc0448009000e021400080a500aa009401785050876344c7968933011a238c663889b00a2006c03240038182040c00080a500aa001c0428025008633e40568003002a0354097802b17be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314775 : (runProg 6 (evenMask 217) (s2314775,get4 s2314775 0) p2314775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h58 h59 h89 h93
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2314775 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3309,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1091 70),Z4002,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1949 70),(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3568,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1380,(R Z4070 u91 91),Z1380,Z1380⟩,(R (R Z2217 u105 105) u123 123),Z2753⟩,⟨⟨(R u6 Z650 6),Z3808,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u93 Z1575 93),Z4147,(R u93 Z1575 93),(R u93 Z1575 93)⟩,Z2330,Z2845⟩,⟨⟨Z860,Z3933,Z860,Z860⟩,Z1780,Z2421,(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3337,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1142 71),Z4019,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z1999 71),Z2660⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3632,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,⟨Z1419,Z4099,Z1419,Z1419⟩,Z2235,Z2771⟩,⟨⟨(R u7 Z688 7),Z3863,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1634,Z4163,Z1634,Z1634⟩,Z2351,Z2880⟩,⟨⟨Z931,(R Z3950 u91 91),Z931,Z931⟩,Z1823,Z2450,Z3245⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1181,Z4036,Z1181,Z1181⟩,Z2042,Z2681⟩,⟨⟨Z533,Z3708,Z533,Z533⟩,⟨(R (R u93 Z1478 93) u125 125),Z4115,(R (R u93 Z1478 93) u125 125),(R (R u93 Z1478 93) u125 125)⟩,Z2257,Z2796⟩,⟨⟨(R u71 Z730 71),Z3898,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1698,Z2374,Z2906⟩,⟨⟨Z982,Z3968,Z982,Z982⟩,Z1849,Z2482,Z3270⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1280,(R Z4053 u90 90),Z1280,Z1280⟩,(R Z2143 u58 58),Z2699⟩,⟨⟨Z577,Z3761,Z577,Z577⟩,⟨Z1522,Z4131,Z1522,Z1522⟩,Z2276,Z2815⟩,⟨⟨Z784,Z3917,Z784,Z784⟩,Z1731,Z2392,Z3052⟩,⟨⟨Z1011,(R Z3984 u90 90),Z1011,Z1011⟩,(R Z1900 u69 69),Z2586,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3316,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1099 70),Z4006,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1958,Z2647⟩,⟨⟨(R u1 Z373 1),Z3575,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1384,(R Z4074 u91 91),Z1384,Z1384⟩,(R (R Z2222 u105 105) u123 123),Z2757⟩,⟨⟨(R u70 Z661 70),Z3827,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1601,Z4151,Z1601,Z1601⟩,Z2334,Z2850⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z3937,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1789,Z2427,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3353,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1150 71),Z4023,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z2004 71),Z2664⟩,⟨⟨Z477,Z3656,Z477,Z477⟩,⟨(R (R Z1423 u90 90) u91 91),Z4103,(R (R Z1423 u90 90) u91 91),(R (R Z1423 u90 90) u91 91)⟩,Z2239,Z2782⟩,⟨⟨(R u7 Z700 7),Z3873,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1638,Z4167,Z1638,Z1638⟩,Z2359,Z2884⟩,⟨⟨Z951,Z3956,Z951,Z951⟩,Z1827,Z2458,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3434,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1191,Z4040,Z1191,Z1191⟩,Z2054,Z2686⟩,⟨⟨Z553,Z3715,Z553,Z553⟩,⟨Z1494,Z4119,Z1494,Z1494⟩,Z2261,Z2802⟩,⟨⟨Z746,Z3903,Z746,Z746⟩,Z1707,Z2379,Z2910⟩,⟨⟨Z991,Z3972,Z991,Z991⟩,Z1860,Z2486,Z3274⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3510,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1290 u25 25),(R Z4057 u90 90),(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z2161,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z584,Z3775,Z584,Z584⟩,⟨Z1539,Z4135,Z1539,Z1539⟩,(R Z2300 u61 61),Z2832⟩,⟨⟨Z790,Z3921,Z790,Z790⟩,Z1742,Z2408,Z3097⟩,⟨⟨(R u93 Z1039 93),Z3990,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R u6 Z1912 6),(R (R Z2591 u113 113) u122 122),Z3296⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1105,Z4010,Z1105,Z1105⟩,(R u7 Z1974 7),Z2651⟩,⟨⟨Z425,Z3611,Z425,Z425⟩,⟨Z1388,Z4091,Z1388,Z1388⟩,Z2226,Z2761⟩,⟨⟨(R u70 Z670 70),Z3831,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1613,Z4155,Z1613,Z1613⟩,Z2339,Z2856⟩,⟨⟨Z900,Z3942,Z900,Z900⟩,Z1799,Z2432,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3376,Z161,Z161⟩,⟨(R u71 Z1156 71),Z4027,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2016,Z2672⟩,⟨⟨Z484,Z3670,Z484,Z484⟩,⟨(R u93 Z1456 93),Z4107,(R u93 Z1456 93),(R u93 Z1456 93)⟩,Z2243,Z2786⟩,⟨⟨(R u71 Z714 71),Z3877,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u1 Z1647 1),Z2363,Z2888⟩,⟨⟨Z973,Z3960,Z973,Z973⟩,Z1834,Z2464,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3441,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1202,Z4044,Z1202,Z1202⟩,Z2062,Z2690⟩,⟨⟨Z563,Z3738,Z563,Z563⟩,⟨Z1500,Z4123,Z1500,Z1500⟩,Z2265,Z2806⟩,⟨⟨Z755,(R Z3907 u90 90),Z755,Z755⟩,Z1718,Z2383,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z999,Z3976,Z999,Z999⟩,(R Z1875 u5 5),Z2560,Z3278⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3517,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1339,(R Z4061 u90 90),Z1339,Z1339⟩,(R (R Z2167 u105 105) u122 122),Z2730⟩,⟨⟨(R u93 Z622 93),Z3782,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1544,Z4139,Z1544,Z1544⟩,Z2311,Z2836⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3925,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1746,Z2412,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z1063 6),Z3994,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1923 6),Z2613,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1120 7),Z4014,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z1991 71),Z2656⟩,⟨⟨Z434,Z3617,Z434,Z434⟩,⟨Z1392,Z4095,Z1392,Z1392⟩,Z2230,Z2766⟩,⟨⟨(R u70 Z677 70),Z3859,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1620,Z4159,Z1620,Z1620⟩,Z2343,Z2861⟩,⟨⟨Z907,Z3946,Z907,Z907⟩,Z1817,Z2444,(R u59 Z3217 59)⟩⟩,⟨⟨⟨Z187,Z3384,Z187,Z187⟩,⟨Z1170,Z4031,Z1170,Z1170⟩,Z2025,Z2677⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3689,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,⟨(R u93 (R u89 Z1465 89) 93),Z4111,(R u93 (R u89 Z1465 89) 93),(R u93 (R u89 Z1465 89) 93)⟩,Z2253,Z2791⟩,⟨⟨(R u71 Z723 71),Z3881,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1687 u105 105) u113 113),Z2368,Z2893⟩,⟨⟨Z978,Z3964,Z978,Z978⟩,Z1841,Z2469,Z3266⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3469,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1212,(R (R Z4048 u90 90) u91 91),Z1212,Z1212⟩,(R (R Z2138 u41 41) u58 58),Z2694⟩,⟨⟨Z571,Z3757,Z571,Z571⟩,⟨(R u93 Z1510 93),Z4127,(R u93 Z1510 93),(R u93 Z1510 93)⟩,Z2269,Z2810⟩,⟨⟨Z766,Z3913,Z766,Z766⟩,Z1724,Z2387,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z1003,Z3980,Z1003,Z1003⟩,Z1889,(R (R Z2566 u49 49) u58 58),Z3282⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3545,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1376,(R Z4066 u91 91),Z1376,Z1376⟩,(R u59 Z2190 59),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3801,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u93 Z1563 93),Z4143,(R u93 Z1563 93),(R u93 Z1563 93)⟩,(R (R Z2325 u105 105) u125 125),Z2840⟩,⟨⟨Z850,Z3929,Z850,Z850⟩,Z1774,Z2416,Z3158⟩,⟨⟨(R u6 Z1077 6),Z3998,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1941 70),Z2630,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3310,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1093 70),Z4003,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1950 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3569,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1381,(R Z4071 u91 91),Z1381,Z1381⟩,(R (R Z2219 u105 105) u123 123),Z2754⟩,⟨⟨(R u6 Z651 6),Z3817,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u93 Z1576 93),Z4148,(R u93 Z1576 93),(R u93 Z1576 93)⟩,Z2331,Z2846⟩,⟨⟨Z863,Z3934,Z863,Z863⟩,Z1783,Z2422,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3339,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1144 71),Z4020,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z2000 71),Z2661⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3641,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,⟨Z1420,Z4100,Z1420,Z1420⟩,Z2236,Z2776⟩,⟨⟨(R u7 Z691 7),Z3864,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1635,Z4164,Z1635,Z1635⟩,Z2356,Z2881⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z3953,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1824,Z2453,Z3246⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3424,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1184,Z4037,Z1184,Z1184⟩,Z2043,Z2682⟩,⟨⟨Z550,Z3710,Z550,Z550⟩,⟨Z1481,Z4116,Z1481,Z1481⟩,Z2258,Z2797⟩,⟨⟨(R u71 Z732 71),Z3900,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1701,Z2376,Z2907⟩,⟨⟨Z985,Z3969,Z985,Z985⟩,Z1850,Z2483,Z3271⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1281,(R Z4054 u90 90),Z1281,Z1281⟩,Z2154,Z2700⟩,⟨⟨Z578,Z3762,Z578,Z578⟩,⟨Z1523,Z4132,Z1523,Z1523⟩,Z2278,Z2817⟩,⟨⟨Z786,Z3918,Z786,Z786⟩,Z1733,Z2393,(R Z3078 u58 58)⟩,⟨⟨Z1017,(R Z3985 u91 91),Z1017,Z1017⟩,(R Z1901 u69 69),(R (R Z2588 u113 113) u122 122),Z3293⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3317,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u70 Z1100 70),Z4007,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1962 7),Z2648⟩,⟨⟨(R u1 Z379 1),Z3602,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1385,(R Z4075 u91 91),Z1385,Z1385⟩,Z2223,Z2758⟩,⟨⟨(R u70 Z664 70),Z3828,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1609,Z4152,Z1609,Z1609⟩,Z2335,Z2853⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z3938,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1794,Z2429,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1152 71),Z4024,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2005,Z2665⟩,⟨⟨Z478,Z3658,Z478,Z478⟩,⟨(R (R Z1424 u90 90) u91 91),Z4104,(R (R Z1424 u90 90) u91 91),(R (R Z1424 u90 90) u91 91)⟩,Z2240,Z2783⟩,⟨⟨(R u7 Z701 7),Z3874,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1639,Z2360,Z2885⟩,⟨⟨Z952,Z3957,Z952,Z952⟩,Z1828,Z2459,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3436,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1194,Z4041,Z1194,Z1194⟩,Z2059,Z2687⟩,⟨⟨Z554,Z3733,Z554,Z554⟩,⟨Z1496,Z4120,Z1496,Z1496⟩,Z2262,Z2803⟩,⟨⟨Z749,Z3904,Z749,Z749⟩,Z1710,Z2380,Z2911⟩,⟨⟨Z992,Z3973,Z992,Z992⟩,Z1866,Z2487,Z3275⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3512,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4058 u90 90),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R (R Z2164 u105 105) u122 122),(R Z2724 u61 61)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3776,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨Z1540,Z4136,Z1540,Z1540⟩,(R (R Z2301 u41 41) u61 61),Z2833⟩,⟨⟨Z791,Z3922,Z791,Z791⟩,Z1743,Z2409,Z3098⟩,⟨⟨(R u93 Z1045 93),Z3991,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R u6 Z1915 6),(R (R Z2592 u113 113) u122 122),Z3297⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1110,Z4011,Z1110,Z1110⟩,(R u7 Z1976 7),Z2652⟩,⟨⟨Z427,Z3613,Z427,Z427⟩,⟨Z1389,Z4092,Z1389,Z1389⟩,Z2227,Z2762⟩,⟨⟨(R u70 Z673 70),Z3832,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1614,Z4156,Z1614,Z1614⟩,Z2340,Z2857⟩,⟨⟨Z902,Z3943,Z902,Z902⟩,Z1803,Z2433,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z162,Z3378,Z162,Z162⟩,⟨Z1158,Z4028,Z1158,Z1158⟩,Z2019,Z2674⟩,⟨⟨Z496,Z3674,Z496,Z496⟩,⟨(R u93 (R u89 Z1459 89) 93),Z4108,(R u93 (R u89 Z1459 89) 93),(R u93 (R u89 Z1459 89) 93)⟩,Z2250,Z2787⟩,⟨⟨(R u71 Z717 71),Z3878,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1670 65),Z2365,Z2889⟩,⟨⟨Z975,Z3961,Z975,Z975⟩,Z1837,Z2465,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3443,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1204,Z4045,Z1204,Z1204⟩,Z2063,Z2691⟩,⟨⟨Z564,Z3739,Z564,Z564⟩,⟨(R Z1505 u29 29),Z4124,(R Z1505 u29 29),(R Z1505 u29 29)⟩,Z2266,Z2807⟩,⟨⟨Z758,(R Z3908 u90 90),Z758,Z758⟩,Z1720,Z2384,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z1000,Z3977,Z1000,Z1000⟩,Z1883,(R (R Z2562 u49 49) u58 58),Z3279⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3524,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u59 Z1340 59),(R Z4062 u90 90),(R u59 Z1340 59),(R u59 Z1340 59)⟩,(R (R Z2168 u105 105) u122 122),Z2736⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3783,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1559,Z4140,Z1559,Z1559⟩,Z2317,Z2837⟩,⟨⟨Z845,Z3926,Z845,Z845⟩,Z1748,Z2413,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z1069 6),Z3995,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1926,(R Z2617 u49 49),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3331,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1127 7),Z4015,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z1993 71),Z2657⟩,⟨⟨Z437,Z3618,Z437,Z437⟩,⟨Z1393,Z4096,Z1393,Z1393⟩,Z2231,Z2767⟩,⟨⟨(R u70 Z679 70),Z3860,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1624,Z4160,Z1624,Z1624⟩,Z2345,Z2862⟩,⟨⟨Z909,(R Z3947 u90 90),Z909,Z909⟩,Z1818,Z2446,(R u59 Z3228 59)⟩⟩,⟨⟨⟨Z188,Z3385,Z188,Z188⟩,⟨Z1172,(R Z4032 u90 90),Z1172,Z1172⟩,Z2028,Z2678⟩,⟨⟨(R Z525 u91 91),Z3690,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u93 (R u89 Z1466 89) 93),Z4112,(R u93 (R u89 Z1466 89) 93),(R u93 (R u89 Z1466 89) 93)⟩,Z2254,Z2792⟩,⟨⟨(R u71 Z726 71),Z3882,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1693,Z2369,Z2896⟩,⟨⟨Z979,Z3965,Z979,Z979⟩,Z1846,Z2470,Z3267⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3472,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1213,(R Z4050 u90 90),Z1213,Z1213⟩,(R (R Z2140 u41 41) u58 58),Z2695⟩,⟨⟨Z574,Z3758,Z574,Z574⟩,⟨(R u93 Z1511 93),Z4128,(R u93 Z1511 93),(R u93 Z1511 93)⟩,Z2271,Z2811⟩,⟨⟨Z771,Z3914,Z771,Z771⟩,Z1725,Z2388,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z1004,Z3981,Z1004,Z1004⟩,Z1890,(R Z2567 u58 58),Z3283⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3546,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1377,(R Z4067 u91 91),Z1377,Z1377⟩,Z2201,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z641 6),Z3803,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u93 Z1564 93),Z4144,(R u93 Z1564 93),(R u93 Z1564 93)⟩,(R (R Z2327 u105 105) u125 125),Z2841⟩,⟨⟨Z854,Z3930,Z854,Z854⟩,Z1775,Z2418,Z3178⟩,⟨⟨Z1079,Z3999,Z1079,Z1079⟩,(R u70 Z1944 70),Z2639,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3314,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1095 70),Z4004,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1951 70),(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3570,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1382,(R Z4072 u91 91),Z1382,Z1382⟩,(R (R Z2220 u105 105) u123 123),Z2755⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1585 u91 91),Z4149,(R Z1585 u91 91),(R Z1585 u91 91)⟩,Z2332,Z2847⟩,⟨⟨Z868,Z3935,Z868,Z868⟩,Z1784,Z2424,(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1146 71),Z4021,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z2002 71),Z2662⟩,⟨⟨(R Z473 u90 90),Z3653,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨Z1421,Z4101,Z1421,Z1421⟩,Z2237,Z2780⟩,⟨⟨(R u7 Z694 7),Z3866,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1636,Z4165,Z1636,Z1636⟩,Z2357,Z2882⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z3954,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1825,Z2456,Z3247⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3432,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1186,Z4038,Z1186,Z1186⟩,Z2049,Z2683⟩,⟨⟨Z551,Z3712,Z551,Z551⟩,⟨Z1492,Z4117,Z1492,Z1492⟩,Z2259,Z2800⟩,⟨⟨Z735,Z3901,Z735,Z735⟩,Z1704,Z2377,Z2908⟩,⟨⟨Z986,Z3970,Z986,Z986⟩,Z1851,Z2484,Z3272⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3501,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1283,(R Z4055 u90 90),Z1283,Z1283⟩,Z2156,Z2703⟩,⟨⟨Z579,Z3763,Z579,Z579⟩,⟨(R Z1533 u90 90),Z4133,(R Z1533 u90 90),(R Z1533 u90 90)⟩,(R (R Z2297 u41 41) u61 61),Z2820⟩,⟨⟨Z787,Z3919,Z787,Z787⟩,Z1736,Z2394,Z3095⟩,⟨⟨(R (R Z1025 u5 5) u29 29),(R Z3986 u91 91),(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R Z1902 u69 69),(R (R Z2589 u113 113) u122 122),Z3294⟩⟩⟩,⟨⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨(R u70 Z1102 70),Z4008,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1967 7),Z2649⟩,⟨⟨Z421,Z3603,Z421,Z421⟩,⟨Z1386,(R Z4076 u91 91),Z1386,Z1386⟩,Z2224,Z2759⟩,⟨⟨(R u70 Z667 70),Z3829,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1610,Z4153,Z1610,Z1610⟩,Z2336,Z2854⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z3940,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1795,Z2430,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1153 71),Z4025,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2011,Z2666⟩,⟨⟨Z480,Z3660,Z480,Z480⟩,⟨(R (R Z1425 u90 90) u91 91),Z4105,(R (R Z1425 u90 90) u91 91),(R (R Z1425 u90 90) u91 91)⟩,Z2241,Z2784⟩,⟨⟨(R u7 Z704 7),Z3875,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1640,Z2361,Z2886⟩,⟨⟨Z955,Z3958,Z955,Z955⟩,Z1830,Z2460,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3437,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1198,Z4042,Z1198,Z1198⟩,Z2060,Z2688⟩,⟨⟨Z556,Z3735,Z556,Z556⟩,⟨Z1497,Z4121,Z1497,Z1497⟩,Z2263,Z2804⟩,⟨⟨Z751,Z3905,Z751,Z751⟩,Z1715,Z2381,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z996,Z3974,Z996,Z996⟩,Z1869,Z2541,Z3276⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3514,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4059 u90 90),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z2165 u105 105),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u93 Z609 93),Z3778,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1541,Z4137,Z1541,Z1541⟩,Z2304,Z2834⟩,⟨⟨(R u1 Z798 1),Z3923,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1744,Z2410,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z1053 u69 69) u81 81),Z3992,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u6 Z1918 6),Z2594,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1113 7),Z4012,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u7 Z1978 7),Z2653⟩,⟨⟨Z431,Z3615,Z431,Z431⟩,⟨Z1390,Z4093,Z1390,Z1390⟩,Z2228,Z2764⟩,⟨⟨(R u70 Z674 70),Z3854,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1618,Z4157,Z1618,Z1618⟩,Z2341,Z2858⟩,⟨⟨Z903,Z3944,Z903,Z903⟩,Z1812,Z2435,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z163,Z3380,Z163,Z163⟩,⟨Z1163,Z4029,Z1163,Z1163⟩,Z2022,Z2675⟩,⟨⟨Z507,Z3675,Z507,Z507⟩,⟨(R u93 (R u89 Z1460 89) 93),Z4109,(R u93 (R u89 Z1460 89) 93),(R u93 (R u89 Z1460 89) 93)⟩,Z2251,Z2788⟩,⟨⟨(R u71 Z720 71),Z3879,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1673 65),Z2366,Z2890⟩,⟨⟨Z976,Z3962,Z976,Z976⟩,Z1839,Z2466,Z3264⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1207,Z4046,Z1207,Z1207⟩,Z2117,Z2692⟩,⟨⟨Z565,Z3746,Z565,Z565⟩,⟨(R Z1506 u29 29),Z4125,(R Z1506 u29 29),(R Z1506 u29 29)⟩,Z2267,Z2808⟩,⟨⟨Z760,(R Z3909 u91 91),Z760,Z760⟩,Z1721,Z2385,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z1001,Z3978,Z1001,Z1001⟩,Z1884,(R (R Z2563 u49 49) u58 58),Z3280⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3530,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1343 u25 25),(R Z4064 u91 91),(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R Z2169 u122 122),Z2742⟩,⟨⟨Z633,Z3787,Z633,Z633⟩,⟨(R Z1560 u29 29),Z4141,(R Z1560 u29 29),(R Z1560 u29 29)⟩,(R (R Z2323 u105 105) u125 125),Z2838⟩,⟨⟨Z847,Z3927,Z847,Z847⟩,Z1754,Z2414,(R Z3103 u123 123)⟩,⟨⟨(R u6 Z1071 6),Z3996,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1938 70),Z2626,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3333,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1130 7),(R Z4016 u90 90),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z1994 71),Z2658⟩,⟨⟨Z440,Z3619,Z440,Z440⟩,⟨Z1394,Z4097,Z1394,Z1394⟩,Z2232,Z2768⟩,⟨⟨Z682,Z3861,Z682,Z682⟩,⟨Z1625,Z4161,Z1625,Z1625⟩,Z2346,Z2863⟩,⟨⟨Z916,(R Z3948 u90 90),Z916,Z916⟩,Z1820,Z2448,Z3231⟩⟩,⟨⟨⟨Z189,Z3386,Z189,Z189⟩,⟨Z1176,(R Z4033 u91 91),Z1176,Z1176⟩,Z2033,Z2679⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3691,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,⟨(R u93 Z1468 93),Z4113,(R u93 Z1468 93),(R u93 Z1468 93)⟩,Z2255,Z2793⟩,⟨⟨(R u71 Z727 71),Z3883,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1695,Z2371,Z2899⟩,⟨⟨Z980,Z3966,Z980,Z980⟩,Z1847,Z2473,Z3268⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3479,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1214,(R Z4051 u90 90),Z1214,Z1214⟩,(R (R Z2141 u41 41) u58 58),Z2696⟩,⟨⟨Z575,Z3759,Z575,Z575⟩,⟨(R u93 Z1516 93),Z4129,(R u93 Z1516 93),(R u93 Z1516 93)⟩,Z2274,Z2812⟩,⟨⟨Z772,Z3915,Z772,Z772⟩,Z1727,Z2389,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z1005,Z3982,Z1005,Z1005⟩,Z1892,Z2579,Z3284⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3564,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1378,(R Z4068 u91 91),Z1378,Z1378⟩,Z2205,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3805,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1569,Z4145,Z1569,Z1569⟩,(R (R Z2328 u105 105) u125 125),Z2843⟩,⟨⟨Z856,Z3931,Z856,Z856⟩,Z1777,Z2419,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R u70 Z1086 70),Z4000,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1946 70),(R (R Z2641 u113 113) u123 123),Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3315,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1097 70),Z4005,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1952,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3574,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1383,(R Z4073 u91 91),Z1383,Z1383⟩,(R Z2221 u123 123),Z2756⟩,⟨⟨Z656,Z3825,Z656,Z656⟩,⟨Z1587,Z4150,Z1587,Z1587⟩,Z2333,Z2849⟩,⟨⟨Z884,Z3936,Z884,Z884⟩,Z1786,Z2425,Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3352,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1148 71),Z4022,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z2003 71),Z2663⟩,⟨⟨Z474,Z3654,Z474,Z474⟩,⟨(R (R Z1422 u90 90) u91 91),Z4102,(R (R Z1422 u90 90) u91 91),(R (R Z1422 u90 90) u91 91)⟩,Z2238,Z2781⟩,⟨⟨(R u7 Z695 7),Z3868,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1637,Z4166,Z1637,Z1637⟩,Z2358,Z2883⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z3955,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1826,Z2457,Z3257⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3433,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1190,Z4039,Z1190,Z1190⟩,Z2051,Z2684⟩,⟨⟨Z552,Z3713,Z552,Z552⟩,⟨Z1493,Z4118,Z1493,Z1493⟩,Z2260,Z2801⟩,⟨⟨Z739,Z3902,Z739,Z739⟩,Z1705,Z2378,Z2909⟩,⟨⟨Z987,Z3971,Z987,Z987⟩,Z1852,Z2485,Z3273⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3509,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1286,(R Z4056 u90 90),Z1286,Z1286⟩,Z2158,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z580,Z3764,Z580,Z580⟩,⟨Z1534,Z4134,Z1534,Z1534⟩,(R (R Z2299 u41 41) u61 61),Z2821⟩,⟨⟨Z789,Z3920,Z789,Z789⟩,Z1741,Z2395,Z3096⟩,⟨⟨(R u93 Z1032 93),Z3989,(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R u6 Z1909 6),(R Z2590 u113 113),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1103 70),Z4009,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1973 7),Z2650⟩,⟨⟨Z424,Z3610,Z424,Z424⟩,⟨Z1387,Z4090,Z1387,Z1387⟩,Z2225,Z2760⟩,⟨⟨(R u70 Z668 70),Z3830,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1612,Z4154,Z1612,Z1612⟩,Z2337,Z2855⟩,⟨⟨Z898,Z3941,Z898,Z898⟩,Z1797,Z2431,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3375,Z141,Z141⟩,⟨(R u71 Z1155 71),Z4026,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2013,Z2667⟩,⟨⟨Z481,Z3661,Z481,Z481⟩,⟨(R u93 (R u89 Z1455 89) 93),Z4106,(R u93 (R u89 Z1455 89) 93),(R u93 (R u89 Z1455 89) 93)⟩,Z2242,Z2785⟩,⟨⟨(R u7 Z706 7),Z3876,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1644 1),Z2362,Z2887⟩,⟨⟨Z964,Z3959,Z964,Z964⟩,Z1833,Z2461,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3439,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1200,Z4043,Z1200,Z1200⟩,Z2061,Z2689⟩,⟨⟨Z561,Z3737,Z561,Z561⟩,⟨Z1499,Z4122,Z1499,Z1499⟩,Z2264,Z2805⟩,⟨⟨Z752,Z3906,Z752,Z752⟩,Z1716,Z2382,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z998,Z3975,Z998,Z998⟩,(R Z1874 u5 5),Z2557,Z3277⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3515,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4060 u90 90),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R (R Z2166 u105 105) u122 122),Z2729⟩,⟨⟨(R u93 Z616 93),Z3780,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1543,Z4138,Z1543,Z1543⟩,Z2306,Z2835⟩,⟨⟨(R u1 Z804 1),Z3924,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1745,Z2411,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z1060 6),Z3993,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u6 Z1920 6),(R u59 Z2599 59),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3327,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1118 7),Z4013,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z1988 71),Z2654⟩,⟨⟨Z433,Z3616,Z433,Z433⟩,⟨Z1391,Z4094,Z1391,Z1391⟩,Z2229,Z2765⟩,⟨⟨(R u70 Z676 70),Z3858,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1619,Z4158,Z1619,Z1619⟩,Z2342,Z2859⟩,⟨⟨Z905,Z3945,Z905,Z905⟩,Z1814,Z2437,Z3211⟩⟩,⟨⟨⟨Z164,Z3382,Z164,Z164⟩,⟨Z1167,Z4030,Z1167,Z1167⟩,Z2023,Z2676⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3677,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,⟨(R u93 Z1462 93),Z4110,(R u93 Z1462 93),(R u93 Z1462 93)⟩,Z2252,Z2790⟩,⟨⟨(R u71 Z721 71),Z3880,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1679 65),Z2367,Z2891⟩,⟨⟨Z977,Z3963,Z977,Z977⟩,Z1840,Z2468,Z3265⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3456,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1210,Z4047,Z1210,Z1210⟩,Z2132,Z2693⟩,⟨⟨Z567,Z3756,Z567,Z567⟩,⟨(R u93 Z1509 93),Z4126,(R u93 Z1509 93),(R u93 Z1509 93)⟩,Z2268,Z2809⟩,⟨⟨Z761,(R Z3910 u91 91),Z761,Z761⟩,Z1722,Z2386,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z1002,Z3979,Z1002,Z1002⟩,Z1886,(R (R Z2565 u49 49) u58 58),Z3281⟩⟩,⟨⟨⟨Z315,Z3531,Z315,Z315⟩,⟨Z1375,(R Z4065 u91 91),Z1375,Z1375⟩,Z2170,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3793,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u93 Z1562 93),Z4142,(R u93 Z1562 93),(R u93 Z1562 93)⟩,(R Z2324 u105 105),Z2839⟩,⟨⟨Z849,Z3928,Z849,Z849⟩,Z1773,Z2415,(R Z3104 u122 122)⟩,⟨⟨(R u6 Z1074 6),Z3997,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1940 70),Z2627,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3335,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1139 71),(R Z4017 u91 91),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z1997 71),Z2659⟩,⟨⟨Z460,Z3620,Z460,Z460⟩,⟨Z1418,Z4098,Z1418,Z1418⟩,Z2234,Z2770⟩,⟨⟨Z686,Z3862,Z686,Z686⟩,⟨Z1633,Z4162,Z1633,Z1633⟩,Z2348,Z2869⟩,⟨⟨Z919,(R Z3949 u91 91),Z919,Z919⟩,Z1821,Z2449,(R Z3235 u61 61)⟩⟩,⟨⟨⟨Z190,Z3388,Z190,Z190⟩,⟨Z1178,Z4035,Z1178,Z1178⟩,Z2034,Z2680⟩,⟨⟨Z527,Z3707,Z527,Z527⟩,⟨(R u93 (R u89 Z1471 89) 93),Z4114,(R u93 (R u89 Z1471 89) 93),(R u93 (R u89 Z1471 89) 93)⟩,Z2256,Z2794⟩,⟨⟨(R u71 Z729 71),Z3896,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1696,Z2372,Z2903⟩,⟨⟨Z981,Z3967,Z981,Z981⟩,Z1848,Z2479,Z3269⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3481,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1215,(R Z4052 u90 90),Z1215,Z1215⟩,(R (R Z2142 u41 41) u58 58),Z2698⟩,⟨⟨Z576,Z3760,Z576,Z576⟩,⟨(R u93 Z1517 93),Z4130,(R u93 Z1517 93),(R u93 Z1517 93)⟩,Z2275,Z2813⟩,⟨⟨Z775,Z3916,Z775,Z775⟩,Z1730,Z2390,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z1008,(R Z3983 u90 90),Z1008,Z1008⟩,Z1895,Z2583,Z3291⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3566,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1379,(R Z4069 u91 91),Z1379,Z1379⟩,Z2214,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3806,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1570,Z4146,Z1570,Z1570⟩,Z2329,Z2844⟩,⟨⟨Z858,Z3932,Z858,Z858⟩,Z1778,Z2420,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R u70 Z1089 70),Z4001,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1947 70),(R (R Z2642 u113 113) u123 123),Z3308⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314775 ok2314775)
