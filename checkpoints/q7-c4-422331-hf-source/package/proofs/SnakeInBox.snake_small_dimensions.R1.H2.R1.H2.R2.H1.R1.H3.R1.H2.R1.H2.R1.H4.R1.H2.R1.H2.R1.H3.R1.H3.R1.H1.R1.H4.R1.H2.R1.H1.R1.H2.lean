import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422362631) (lf 286739) (lf 286739)) (lf 128104447402149) (lf 99135754527527676485861384) (lf 140203773485263)) (node (node (lf 1695879) (lf 15704719384) (lf 1695879) (lf 1695879)) (lf 132504104607913) (lf 1531272257522401300) (lf 2105473)) (node (node (lf 84628054252196339615170568) (lf 16913006656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103916399583387) (lf 794703) (lf 3178801)) (node (lf 123705863938201) (lf 141300197728433) (lf 132506789404873) (lf 3441009))) (node (node (node (lf 172037) (lf 16643981319) (lf 172037) (lf 172037)) (lf 129205167055019) (lf 128656686547147) (lf 111225898279994892218925104)) (node (node (lf 150634569564179) (lf 136350717116456) (lf 150634569564179) (lf 150634569564179)) (lf 1499191) (lf 1777753) (lf 141304224686273)) (node (node (lf 102815008792731) (lf 131955623329876) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021045) (lf 1153045214430691488) (lf 3309887)) (node (lf 29140078338083) (lf 55530236715075) (lf 131407546245291) (lf 1089543))) (node (node (node (lf 1122313) (lf 12886089792) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 1695823) (lf 2040023)) (node (node (lf 99516071190675) (lf 12483739702) (lf 99516071190675) (lf 99516071190675)) (lf 66524816023607) (lf 66526963769417) (lf 3383707)) (node (node (lf 12684861589) (lf 136354475212896) (lf 12684861589) (lf 12684861589)) (lf 1432179870104141854) (lf 1062977070777794724) (lf 3457353)) (node (lf 125906229469349) (lf 125907840344261) (lf 132507057873069) (lf 14228168788))) (node (node (node (lf 1286289) (lf 16107315312) (lf 1286289) (lf 1286289)) (lf 12819226795) (lf 62128917192781) (lf 16712016057)) (node (node (lf 47832446984211) (lf 14362820694) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719513) (lf 136904298930377) (lf 3211543)) (node (node (lf 12819095703) (lf 2064618) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751548590) (lf 62129454243913) (lf 3514795)) (node (lf 100616656707747) (lf 98530627489893313900199942) (lf 1957999) (lf 2080773)))) (node (node (node (node (lf 1204357) (lf 14362001415) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 128107132035269) (lf 9372026984762097385646)) (node (node (lf 927837191354318982) (lf 17046896664) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 121510599237781) (lf 70926084087873)) (node (node (lf 119307280507029) (lf 123158724870216) (lf 119307280507029) (lf 119307280507029)) (lf 103366643761306) (lf 712783) (lf 3391797)) (node (lf 8265006124671624773776) (lf 9445602264933595480224) (lf 132506789388489) (lf 3375481))) (node (node (node (lf 1220741) (lf 2080775) (lf 1220741) (lf 1220741)) (lf 1417261) (lf 7315497029) (lf 141303419363537)) (node (node (lf 84672462880915) (lf 12483723316) (lf 84672462880915) (lf 84672462880915)) (lf 1396146674501730326) (lf 48934106603545) (lf 9482770504547611443392)) (node (node (lf 102265185861787) (lf 123159664394326) (lf 102265185861787) (lf 102265185861787)) (lf 106115557138589) (lf 1876069) (lf 3473729)) (node (lf 55528894308389) (lf 46734412161093) (lf 130857723322538) (lf 1187973))) (node (node (node (lf 79791760605864921497911300) (lf 14228267092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906349229) (lf 7449731143) (lf 2089143)) (node (node (lf 99516339658901) (lf 117659958689846) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542169) (lf 123709622509781) (lf 3195149)) (node (node (lf 1302559) (lf 15705342052) (lf 1302559) (lf 1302559)) (lf 106115691405471) (lf 1612349146718330950) (lf 3342673)) (node (lf 8412526040113556504708) (lf 8412634141899923931268) (lf 139104127639757) (lf 15033475168))) (node (node (node (lf 1417373) (lf 2064529) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 114912858317001) (lf 141304224653501)) (node (node (lf 100615582834835) (lf 1917114) (lf 100615582834835) (lf 100615582834835)) (lf 101716973658265) (lf 123709890928845) (lf 3522841)) (node (node (lf 35736342749209) (lf 17047617648) (lf 35736342749209) (lf 35736342749209)) (lf 1581121) (lf 66528037642341) (lf 3506533)) (node (lf 8486285992611741450374) (lf 118211393167559) (lf 1648378493358686254) (lf 1187975)))) (node (node (node (node (lf 1335431) (lf 15301640199) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 62129856946225)) (node (node (lf 401425) (lf 105564391079976) (lf 401425) (lf 401425)) (lf 1387141674337476628) (lf 120960776315028) (lf 141304359002305)) (node (node (lf 119307280490633) (lf 136352864600136) (lf 119307280490633) (lf 119307280490633)) (lf 35738221977629) (lf 12987084341976047943712) (lf 3359031)) (node (lf 1306066984232058915) (lf 4765294659) (lf 136905372803273) (lf 3473785))) (node (node (node (lf 73735) (lf 11274616849) (lf 73735) (lf 73735)) (lf 4094009381) (lf 15906480331) (lf 9445818464107210014928)) (node (node (lf 29139004465171) (lf 117659824472116) (lf 29139004465171) (lf 29139004465171)) (lf 855785096552431766) (lf 66526426882121) (lf 3219847)) (node (node (lf 4093878293) (lf 131955757547606) (lf 4093878293) (lf 4093878293)) (lf 139100905971885) (lf 13134568226422339960868) (lf 3178821)) (node (lf 88255274414894044026257412) (lf 97926090784102505085681668) (lf 1941613) (lf 12080021509))) (node (node (node (lf 7379454313395251101828) (lf 15033573472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 16040730831) (lf 1144050660230742198)) (node (node (lf 6641530511650192507012) (lf 15704965174) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953443865) (lf 123709622509769) (lf 3162383)) (node (node (lf 4228112407) (lf 17047519332) (lf 4228112407) (lf 4228112407)) (lf 140200686117047) (lf 131407143297191) (lf 3490133)) (node (lf 56628540153895) (lf 47833655337027) (lf 132507057823917) (lf 15436128358))) (node (node (node (lf 253969) (lf 98966247473176) (lf 253969) (lf 253969)) (lf 62126769446957) (lf 132505178579145) (lf 140754468831420)) (node (node (lf 118209782161559) (lf 2080954) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184553) (lf 139103322218653) (lf 3178789)) (node (lf 53330676293661) (lf 35738221944865) (lf 66527500738601) (lf 3457383)) (node (lf 57727112241189) (lf 8486466157489704943750) (lf 132507192090799) (lf 11275395112)))) (node (node (node (node (lf 1597603) (lf 1916935) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 129206509478091) (lf 111225898279995991999184976)) (node (node (lf 1450129) (lf 125355600674856) (lf 1450129) (lf 1450129)) (lf 103366442524820) (lf 1761367) (lf 141304224751857)) (node (node (lf 7969822190145161576596) (lf 123159530176596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115557187741) (lf 141302345441489) (lf 3522871)) (node (lf 93469629776035) (lf 13624729795) (lf 9150666052579048063176) (lf 3219847))) (node (node (node (lf 1122439) (lf 12215001142) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 14832738501) (lf 9445818464106941382832)) (node (node (lf 46731190542357) (lf 131953475846196) (lf 46731190542357) (lf 46731190542357)) (lf 31339772813337) (lf 66526963769429) (lf 3449251)) (node (node (lf 14832345243) (lf 125359358771296) (lf 14832345243) (lf 14832345243)) (lf 9298023808193998979228) (lf 129757943210180) (lf 3211591)) (node (lf 125905692565667) (lf 117111747289283) (lf 1639370194458083372) (lf 1523717))) (node (node (node (lf 368645) (lf 15436226662) (lf 368645) (lf 368645)) (lf 11879702699) (lf 1071971074416656582) (lf 1693423836756377656)) (node (node (lf 30238247673875) (lf 17047142454) (lf 30238247673875) (lf 30238247673875)) (lf 106115288719541) (lf 123709622493385) (lf 3293455)) (node (node (lf 10805829783) (lf 16913317990) (lf 10805829783) (lf 10805829783)) (lf 105015911309471) (lf 66527500755045) (lf 3490135)) (node (lf 56628540203047) (lf 56630687899719) (lf 139104127590573) (lf 16643981317))) (node (node (node (lf 1433745) (lf 109961363914776) (lf 1433745) (lf 1433745)) (lf 106114751783081) (lf 8855446076609906966672) (lf 17249067247)) (node (node (lf 7896026205551422750854) (lf 125357211287616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9150449853405433594008) (lf 1008927826794610844) (lf 3375401)) (node (lf 106113677910169) (lf 96718788228421268019740704) (lf 66527500509225) (lf 3342701)) (node (lf 89464347826477860678565896) (lf 44535120437257) (lf 140203907735759) (lf 1523719))))) (node (node (node (node (node (lf 548883) (lf 13422878792) (lf 548883) (lf 548883)) (lf 128104984289445) (lf 114912455614661) (lf 140203773485231)) (node (node (lf 1433759) (lf 131951596797976) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 186922882998292) (lf 70926621089889)) (node (node (lf 84628054252200188107194376) (lf 17047224384) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 104466222637226) (lf 794655) (lf 3211569)) (node (lf 123708011454621) (lf 7121298999747529801888) (lf 132506789404841) (lf 3457393))) (node (node (node (lf 303109) (lf 16644104312) (lf 303109) (lf 303109)) (lf 129205167022243) (lf 1679437) (lf 132507192107217)) (node (node (lf 10134659219) (lf 16912810024) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 53332287348821) (lf 141304224555201)) (node (node (lf 102814874558611) (lf 136353669906516) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021037) (lf 1153045214430625952) (lf 3326271)) (node (lf 55528894275619) (lf 46734412128323) (lf 130307900137643) (lf 1106053))) (node (node (node (lf 40134926082057) (lf 13422362641) (lf 40134926082057) (lf 40134926082057)) (lf 15906250925) (lf 5436465223) (lf 2039991)) (node (node (lf 117108257235091) (lf 105565330604086) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136297) (lf 53332287234073) (lf 3178761)) (node (node (lf 14832345237) (lf 16913268832) (lf 14832345237) (lf 14832345237)) (lf 1432179319744348190) (lf 1892455) (lf 3490121)) (node (lf 125906229502117) (lf 125908377215173) (lf 139104127639781) (lf 14362001413))) (node (node (node (lf 1679505) (lf 16643981329) (lf 1679505) (lf 1679505)) (lf 16040452267) (lf 62128917192777) (lf 16711884985)) (node (node (lf 47832447049751) (lf 15033909344) (lf 47832447049751) (lf 47832447049751)) (lf 101717107875993) (lf 123709622395033) (lf 3227927)) (node (node (lf 855771900802187414) (lf 2081002) (lf 855771900802187414) (lf 855771900802187414)) (lf 9371810785588751548574) (lf 66527500755017) (lf 3375461)) (node (lf 127004935774371) (lf 113812943986883) (lf 62129856897103) (lf 2080901)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (lf 8560118009301034123428) (lf 128107668971721) (lf 9372022478413690945710)) (node (node (lf 1187857) (lf 98967321215016) (lf 1187857) (lf 1187857)) (lf 31339638464533) (lf 119311307415701) (lf 141304359002361)) (node (node (lf 101715094462601) (lf 125357748158536) (lf 101715094462601) (lf 101715094462601)) (lf 104466155389082) (lf 712735) (lf 3473717)) (node (lf 8265006124671624741008) (lf 9445602264933327044768) (lf 132506789388457) (lf 3408249))) (node (node (node (lf 1351813) (lf 2080903) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 14027432139) (lf 132507191877809)) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (lf 12819308727) (lf 53332287348809) (lf 3162371)) (node (node (lf 102265051635858) (lf 125358687682646) (lf 102265051635858) (lf 102265051635858)) (lf 139101174472885) (lf 59930162274341) (lf 3522881)) (node (lf 55528894341157) (lf 55530505183301) (lf 1071986469458493610) (lf 10200743941))) (node (node (node (lf 110512261243017) (lf 14362001425) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486564) (lf 909391) (lf 1892567)) (node (node (lf 117108525703317) (lf 123157516910646) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023605) (lf 119311441764553) (lf 3244301)) (node (node (lf 2214846487) (lf 131956697071716) (lf 2214846487) (lf 2214846487)) (lf 140200686117051) (lf 1612349146718330918) (lf 3375445)) (node (lf 1368103) (lf 8412670172895966150788) (lf 139104127639725) (lf 15301640197))) (node (node (node (lf 1679517) (lf 2080785) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 123709085573321) (lf 141304224522429)) (node (node (lf 118207768879251) (lf 16107651184) (lf 118207768879251) (lf 118207768879251)) (lf 136901614280873) (lf 139103322218709) (lf 3178785)) (node (node (lf 53330676293663) (lf 16913465464) (lf 53330676293663) (lf 53330676293663)) (lf 35738356260897) (lf 62129454227529) (lf 3539301)) (node (lf 8486322024707295297670) (lf 127007486189767) (lf 132507192090855) (lf 10200743943)))) (node (node (node (node (lf 1597575) (lf 15301927012) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 70926084202577)) (node (node (lf 663569) (lf 116559507521576) (lf 663569) (lf 663569)) (lf 1387139475112755220) (lf 118761551593620) (lf 141304358904033)) (node (node (lf 119309428007061) (lf 16913072200) (lf 119309428007061) (lf 119309428007061)) (lf 1423172670715166748) (lf 123709890961617) (lf 3408183)) (node (lf 11208532131) (lf 177026070249539) (lf 136905372803241) (lf 3506553))) (node (node (node (lf 188423) (lf 12080021521) (lf 188423) (lf 188423)) (lf 7315234853) (lf 14027432133) (lf 9445818464107210014896)) (node (node (lf 46731190509587) (lf 123157382692916) (lf 46731190509587) (lf 46731190509587)) (lf 1515577) (lf 48934106505241) (lf 3227907)) (node (node (lf 10805813403) (lf 136353804124246) (lf 10805813403) (lf 10805813403)) (lf 139100905971869) (lf 1603338648727093284) (lf 3227973)) (node (lf 95119098552483) (lf 112713432342723) (lf 62129722662989) (lf 12080685108))) (node (node (node (lf 237585) (lf 15301640209) (lf 237585) (lf 237585)) (lf 4228243495) (lf 13893198023) (lf 2039929)) (node (node (lf 7822122132367603810436) (lf 131953610063926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524816023593) (lf 136904298930391) (lf 3211535)) (node (node (lf 253975) (lf 15705358438) (lf 253975) (lf 253975)) (lf 140200686117039) (lf 1071984270166769830) (lf 3539285)) (node (lf 30239724199971) (lf 56629748359235) (lf 139104396091597) (lf 1916933))) (node (node (node (lf 385041) (lf 100065759117336) (lf 385041) (lf 385041)) (lf 62126769446953) (lf 132506252353741) (lf 140754468700348)) (node (node (lf 118208171532435) (lf 116561118134336) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184537) (lf 139103053717709) (lf 3227941)) (node (lf 53330676293657) (lf 96716463925156082222497824) (lf 66528037642313) (lf 3178861)) (node (lf 89464347826477860678582308) (lf 1646665) (lf 140203907735783) (lf 12080021511)))) (node (node (node (node (lf 873787397950718084) (lf 1917063) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 129206375243971) (lf 111225898279995991999184944)) (node (node (lf 1712273) (lf 126455112319016) (lf 1712273) (lf 1712273)) (lf 101167217803412) (lf 5839052823) (lf 141304224751841)) (node (node (lf 7969822186296669536392) (lf 125358553464916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139101174472891) (lf 141302345441441) (lf 3277117)) (node (lf 1351717) (lf 111063963566275) (lf 9150666052579048063144) (lf 3416479))) (node (node (node (lf 1237127) (lf 1523729) (lf 1237127) (lf 1237127)) (lf 12684992683) (lf 15906480325) (lf 9445818463007429755056)) (node (node (lf 46732801155093) (lf 136351522422836) (lf 46732801155093) (lf 46732801155093)) (lf 66524279136309) (lf 53332287332377) (lf 3482023)) (node (node (lf 10805813397) (lf 126458870415456) (lf 10805813397) (lf 10805813397)) (lf 1564735) (lf 129757943210148) (lf 3227975)) (node (lf 125906229436579) (lf 125907840311491) (lf 132507057873125) (lf 1523845))) (node (node (node (lf 368669) (lf 1916945) (lf 368669) (lf 368669)) (lf 11879702695) (lf 1712209) (lf 1693419987324829752)) (node (node (lf 30238650343447) (lf 12886425664) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974313) (lf 136904298930389) (lf 3326223)) (node (node (lf 12819112095) (lf 17047535718) (lf 12819112095) (lf 12819112095)) (lf 140200551866551) (lf 57731273498697) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 56630151012419) (lf 8855504637150434525356) (lf 16644087928))) (node (node (node (lf 1695889) (lf 117657945423896) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 1744981) (lf 17249067199)) (node (node (lf 1253401) (lf 15705047104) (lf 1253401) (lf 1253401)) (lf 9150418326558640242840) (lf 1135030266232471708) (lf 3408169)) (node (lf 123705863954585) (lf 96718788228420168508112928) (lf 132506789404901) (lf 3285391)) (node (lf 97318121824421) (lf 99135754527527676485877828) (lf 140203907735727) (lf 1523847))))) (node (node (node (node (node (lf 548899) (lf 14227767303) (lf 548899) (lf 548899)) (lf 128105521160357) (lf 119311039013063) (lf 140203773452495)) (node (node (lf 1695903) (lf 136349643374616) (lf 1695903) (lf 1695903)) (lf 8855234388183685070992) (lf 1531272257522401300) (lf 70926621089857)) (node (node (lf 88520954929301) (lf 116561655005256) (lf 88520954929301) (lf 88520954929301)) (lf 104466222637210) (lf 6510272591) (lf 3309873)) (node (lf 123708011454617) (lf 9445602264933595545776) (lf 128108608430249) (lf 3482023))) (node (node (node (lf 565253) (lf 2064391) (lf 565253) (lf 565253)) (lf 837765199746654370) (lf 5436448837) (lf 141303419363561)) (node (node (lf 10403094675) (lf 17047027752) (lf 10403094675) (lf 10403094675)) (lf 1396149973103861798) (lf 48934106603593) (lf 141303956119745)) (node (node (lf 102815008776339) (lf 16913170516) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021021) (lf 1153045214162190496) (lf 3350935)) (node (lf 29140078370853) (lf 55530505150531) (lf 131407411765419) (lf 1187845))) (node (node (node (lf 79790579942186610048679940) (lf 13422960712) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992677) (lf 663631) (lf 2089191)) (node (node (lf 117108525670547) (lf 109963377180726) (lf 117108525670547) (lf 117108525670547)) (lf 66524279136281) (lf 66526963769369) (lf 3227913)) (node (node (lf 14832607389) (lf 17047486560) (lf 14832607389) (lf 14832607389)) (lf 106115691405495) (lf 57731273252903) (lf 3178833)) (node (lf 6641602578041397330052) (lf 125908377247941) (lf 130307900350669) (lf 14362386518))) (node (node (node (lf 1286277) (lf 16644186232) (lf 1286277) (lf 1286277)) (lf 12819226791) (lf 101553310987325458780586000) (lf 1153058409375531192)) (node (node (lf 84023517438318590189256710) (lf 15302344804) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288703145) (lf 136903761928345) (lf 3408153)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 9371810785588483047582) (lf 66527500754985) (lf 3391845)) (node (lf 100617059377319) (lf 118210990497987) (lf 62129856897071) (lf 1187847)))) (node (node (node (node (lf 1597573) (lf 15033171975) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 1974385)) (node (node (lf 139273) (lf 100066832859176) (lf 139273) (lf 139273)) (lf 11363464596172608667668) (lf 121510330671253) (lf 141304359002353)) (node (node (lf 101715631349909) (lf 126457259802696) (lf 101715631349909) (lf 101715631349909)) (lf 1548349) (lf 1843297) (lf 3506485)) (node (lf 8265006124671490523280) (lf 9445602263833815416992) (lf 136904835899593) (lf 3424633))) (node (node (node (lf 1613957) (lf 10200743953) (lf 1613957) (lf 1613957)) (lf 4094042157) (lf 13758980293) (lf 141303419347153)) (node (node (lf 29138736029715) (lf 109963242962996) (lf 29138736029715) (lf 29138736029715)) (lf 105015642742935) (lf 66526963769431) (lf 3187075)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 1603340847951945796) (lf 3547567)) (node (lf 88253503491431971867082756) (lf 55531042054213) (lf 129758144315562) (lf 10201636888))) (node (node (node (lf 6198790635083801870468) (lf 14362484822) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 14027448523) (lf 1892535)) (node (node (lf 117110136316053) (lf 125356540198966) (lf 117110136316053) (lf 117110136316053)) (lf 66524279119913) (lf 136903762043093) (lf 3260685)) (node (node (lf 4228128799) (lf 136354743648356) (lf 4228128799) (lf 4228128799)) (lf 106115691372719) (lf 1612345848116068390) (lf 3391829)) (node (lf 56627600613411) (lf 8412670172896167501956) (lf 139104396091621) (lf 15301910628))) (node (node (node (lf 1679533) (lf 2080913) (lf 1679533) (lf 1679533)) (lf 35737416622121) (lf 132505178595529) (lf 139104127525053)) (node (node (lf 100615985504407) (lf 16644522104) (lf 100615985504407) (lf 100615985504407)) (lf 136901614280857) (lf 123709890928797) (lf 3277089)) (node (node (lf 35736342732825) (lf 17047683192) (lf 35736342732825) (lf 35736342732825)) (lf 70922862583869) (lf 62129454227497) (lf 3359079)) (node (lf 1384489) (lf 127008023060679) (lf 140203907735787) (lf 10201653272)))) (node (node (node (node (lf 1335443) (lf 15435874311) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 8560262142083443769480) (lf 62129856716849)) (node (node (lf 1187977) (lf 117659019165736) (lf 1187977) (lf 1187977)) (lf 103915996881045) (lf 120960574849172) (lf 141304358904001)) (node (node (lf 6789122479188201341064) (lf 17047289928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557187765) (lf 141302345474265) (lf 3473719)) (node (lf 11476967587) (lf 13356277955) (lf 132506789159081) (lf 3539321))) (node (node (node (lf 319495) (lf 12080783412) (lf 319495) (lf 319495)) (lf 7315365933) (lf 14832771277) (lf 8892402629997261095088)) (node (node (lf 46732801122323) (lf 125356405981236) (lf 46732801122323) (lf 46732801122323)) (lf 35737953558581) (lf 66526426882073) (lf 3350935)) (node (node (lf 10537361557) (lf 16913186902) (lf 10537361557) (lf 10537361557)) (lf 7084401006900703232156) (lf 130307766132933) (lf 3342661)) (node (lf 99517145063587) (lf 117111478853827) (lf 62129722662957) (lf 12214255621))) (node (node (node (lf 368657) (lf 15302008932) (lf 368657) (lf 368657)) (lf 7449468967) (lf 16040714443) (lf 1693423836756508760)) (node (node (lf 7822230220957683957892) (lf 136351656640566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524816023577) (lf 123709622509721) (lf 3244303)) (node (node (lf 516127) (lf 131956831289446) (lf 516127) (lf 516127)) (lf 140200686117023) (lf 1908841) (lf 3359063)) (node (lf 56628003266595) (lf 47834058006599) (lf 139104396091565) (lf 1917061))) (node (node (node (lf 647185) (lf 12483493912) (lf 647185) (lf 647185)) (lf 91880723694654925561987088) (lf 132506252353737) (lf 1153060608667254972)) (node (node (lf 7896026202252887867526) (lf 117660629778496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614182553) (lf 139103053717661) (lf 3227943)) (node (lf 87045020344130017658339344) (lf 96718788228421268288241712) (lf 66528037642281) (lf 3195245)) (node (lf 89464347826474012186542088) (lf 40136939708425) (lf 132507192058063) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 16107044871) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 129206509461699) (lf 111225344864161882050265136)) (node (node (lf 1204243) (lf 15704850472) (lf 1204243) (lf 1204243)) (lf 103366241058964) (lf 1540279456911376406) (lf 141304224751809)) (node (node (lf 7969822190145161576584) (lf 126458065109076) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399665325) (lf 1153045214430691536) (lf 3211583)) (node (lf 29139809902627) (lf 1613893) (lf 9150666052579047833768) (lf 3383707))) (node (node (node (lf 1368199) (lf 1523857) (lf 1368199) (lf 1368199)) (lf 15906218155) (lf 15906611405) (lf 2089209)) (node (node (lf 46732801187861) (lf 16912908340) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558569) (lf 66526426865737) (lf 3514795)) (node (node (lf 12684894365) (lf 15705309280) (lf 12684894365) (lf 12684894365)) (lf 35738356211759) (lf 127558718357668) (lf 3342663)) (node (lf 99517413531813) (lf 125908377182403) (lf 139104396091627) (lf 12885991488))) (node (node (node (lf 630829) (lf 1917073) (lf 630829) (lf 630829)) (lf 12819243183) (lf 62128917192783) (lf 13872528070709319761976)) (node (node (lf 47832447000599) (lf 13423296584) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974297) (lf 123709622493337) (lf 3391763)) (node (node (lf 10671579287) (lf 16108044400) (lf 10671579287) (lf 10671579287)) (lf 140200551866543) (lf 57731273498665) (lf 3473761)) (node (lf 88859811084653856798556166) (lf 56630687883331) (lf 9298226494919463764140) (lf 2064389))) (node (node (node (lf 1302663) (lf 123155503644696) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 48933972254741) (lf 17114718399)) (node (node (lf 13745439023113) (lf 131954281152576) (lf 13745439023113) (lf 13745439023113)) (lf 9150449853405433495704) (lf 1135028616360984732) (lf 3457321)) (node (lf 123708011454623) (lf 141300197744825) (lf 128108608659657) (lf 3309935)) (node (lf 101716168335525) (lf 99135754527523827993837576) (lf 140203773485287) (lf 12885426183))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228185172) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160329) (lf 128107132035271) (lf 8855513644349823500462)) (node (node (lf 1695919) (lf 16912678936) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 186922681532436) (lf 70926620958785)) (node (node (lf 84122774184073) (lf 117661166649416) (lf 84122774184073) (lf 84122774184073)) (lf 855787295844155546) (lf 6510272543) (lf 3375413)) (node (lf 8264866511433774596240) (lf 9445602264933595545760) (lf 136905372803301) (lf 3252619))) (node (node (node (lf 1122437) (lf 2064519) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 7315529805) (lf 132507192074449)) (node (node (lf 10403111059) (lf 100067638165556) (lf 10403111059) (lf 10403111059)) (lf 1396149973103861782) (lf 66526426882133) (lf 141303419248833)) (node (node (lf 86871888846994) (lf 17047388244) (lf 86871888846994) (lf 86871888846994)) (lf 106115557138605) (lf 9445746396616225063072) (lf 3440961)) (node (lf 55528357437477) (lf 55531042021443) (lf 130857723322570) (lf 1089553))) (node (node (node (lf 79791760533807327459983364) (lf 14227767313) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218149) (lf 647239) (lf 2089175)) (node (node (lf 117110136283283) (lf 116560447045686) (lf 117110136283283) (lf 117110136283283)) (lf 35737953542185) (lf 66526426767385) (lf 3178765)) (node (node (lf 8117414157133615939732) (lf 126459138850916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405487) (lf 61029808136231) (lf 3211601)) (node (lf 8412490009117514285188) (lf 7822338331541218279556) (lf 130307900350637) (lf 15033171973))) (node (node (node (lf 1417349) (lf 2064401) (lf 1417349) (lf 1417349)) (lf 16040452263) (lf 101553901283135817486237712) (lf 141304224653533)) (node (node (lf 87421443301523) (lf 15436562534) (lf 87421443301523) (lf 87421443301523)) (lf 106115288703129) (lf 9150593986187843141784) (lf 3490073)) (node (node (lf 53328528793629) (lf 16913399920) (lf 53328528793629) (lf 53328528793629)) (lf 9371806279240076607646) (lf 57731273269289) (lf 3457381)) (node (lf 127005338443943) (lf 127007083520195) (lf 1648379043718479918) (lf 1105937)))) (node (node (node (node (lf 1204359) (lf 15033491552) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 62129856946257)) (node (node (lf 270353) (lf 12483625000) (lf 270353) (lf 270353)) (lf 1387141674337476644) (lf 120960776315076) (lf 141304359002337)) (node (node (lf 119307817394325) (lf 131954818023496) (lf 119307817394325) (lf 119307817394325)) (lf 35738221977645) (lf 6510223393) (lf 3522869)) (node (lf 2617548835) (lf 1597507) (lf 128108474212521) (lf 3449251))) (node (node (node (lf 1105927) (lf 10201735192) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 14832738507) (lf 141303419314385)) (node (node (lf 46730922074131) (lf 116560312827956) (lf 46730922074131) (lf 46730922074131)) (lf 12819292311) (lf 53332287348761) (lf 3195139)) (node (node (lf 2214830101) (lf 15705227350) (lf 2214830101) (lf 2214830101)) (lf 139101174472861) (lf 1603340847951945764) (lf 3391811)) (node (lf 88255274378863047984037892) (lf 55531042086981) (lf 130857655943338) (lf 11275378728))) (node (node (node (lf 7379382255801213173892) (lf 15033171985) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 14027448519) (lf 1761463)) (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (lf 66524279119897) (lf 119311441764505) (lf 3326221)) (node (node (lf 270367) (lf 16913301604) (lf 270367) (lf 270367)) (lf 106115691372703) (lf 13208364209916567142438) (lf 3473749)) (node (lf 56628003282983) (lf 1630279) (lf 132507057823949) (lf 15435874309))) (node (node (node (lf 918828892453732484) (lf 92369177608216) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446959) (lf 123709085556937) (lf 140754468831452)) (node (node (lf 118208171548823) (lf 2064570) (lf 118208171548823) (lf 118208171548823)) (lf 106115288604825) (lf 139103322218701) (lf 3522851)) (node (node (lf 53328528777241) (lf 2081020) (lf 53328528777241) (lf 53328528777241)) (lf 35738356162593) (lf 66527500738633) (lf 3408231)) (node (lf 26940786663461) (lf 7896134315035445444742) (lf 132507192090831) (lf 11274616839)))) (node (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 8560262142083443753096) (lf 62129722499121)) (node (node (lf 1319057) (lf 123156577386536) (lf 1319057) (lf 1319057)) (lf 103366442524836) (lf 990910679573102740) (lf 141304358772929)) (node (node (lf 7969714099905612644488) (lf 117661971955796) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557187757) (lf 123709890896033) (lf 3506487)) (node (lf 11476983971) (lf 13624713411) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 581639) (lf 12214255633) (lf 581639) (lf 581639)) (lf 11879686315) (lf 15906513101) (lf 9445818464107209818288)) (node (node (lf 29139004497941) (lf 15704948788) (lf 29139004497941) (lf 29139004497941)) (lf 31339772813353) (lf 53332287332425) (lf 3416479)) (node (node (lf 12684861595) (lf 17047404630) (lf 12684861595) (lf 12684861595)) (lf 9298010295745849426076) (lf 130307497435301) (lf 3162439)) (node (lf 99517413499043) (lf 125907571876035) (lf 1639371844329504812) (lf 12214902838))) (node (node (node (lf 630801) (lf 15435874321) (lf 630801) (lf 630801)) (lf 7449600047) (lf 16040714439) (lf 1693423836756508728)) (node (node (lf 1237015) (lf 16912924726) (lf 1237015) (lf 1237015)) (lf 66524279021593) (lf 119311441666201) (lf 3260687)) (node (node (lf 10805829787) (lf 136354877866086) (lf 10805829787) (lf 10805829787)) (lf 105015911309487) (lf 62129454243941) (lf 3473751)) (node (lf 56628540137507) (lf 56630151028807) (lf 139104127590605) (lf 16107217008))) (node (node (node (lf 9961593105864873607174) (lf 105563317338136) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 139104060407996)) (node (node (lf 7896026205551489900678) (lf 123158187999296) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9150449853405433594024) (lf 1135030266232471756) (lf 3309863)) (node (lf 87046200935750735069642768) (lf 96718788228421268288241696) (lf 62129453998121) (lf 3244397)) (node (lf 89464347826477860678582280) (lf 44535120453641) (lf 132507192058031) (lf 12214919222)))) (node (node (node (node (lf 73733) (lf 16107233392) (lf 73733) (lf 73733)) (lf 129205167038635) (lf 113263389532354) (lf 111225898279995991730552880)) (node (node (lf 1543675923) (lf 131952670539816) (lf 1543675923) (lf 1543675923)) (lf 846777897163456660) (lf 118761685827734) (lf 141304224686305)) (node (node (lf 7969822190145161560200) (lf 15705210964) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665309) (lf 1013430876934635680) (lf 3277119)) (node (lf 55528088969251) (lf 46734143692867) (lf 131407546245323) (lf 1105925))) (node (node (node (lf 1630343) (lf 12885426193) (lf 1630343) (lf 1630343)) (lf 11879686309) (lf 8707854109071898132676) (lf 2040039)) (node (node (lf 86321931657363) (lf 17047126068) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558553) (lf 66526426865689) (lf 3547567)) (node (node (lf 14832378013) (lf 131956428636256) (lf 14832378013) (lf 14832378013)) (lf 35738356211743) (lf 129757741613220) (lf 3375433)) (node (lf 125905692598437) (lf 117111747322053) (lf 132507057873101) (lf 13422862408))) (node (node (node (lf 9887797121271134814212) (lf 16107044881) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 62127843418185) (lf 17249018041)) (node (node (lf 30238650327059) (lf 14228602964) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297269) (lf 119311307448473) (lf 3490067)) (node (node (lf 12819095707) (lf 16644915320) (lf 12819095707) (lf 12819095707)) (lf 140200551866527) (lf 66528037642343) (lf 3490145)) (node (lf 96218610196643) (lf 56630687948871) (lf 9298240007367613317292) (lf 2064517))) (node (node (node (lf 1433735) (lf 125354526933016) (lf 1433735) (lf 1433735)) (lf 132504104607917) (lf 186922882998340) (lf 140754603065534)) (node (node (lf 84628054252200188107210772) (lf 136352327729216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105016045559979) (lf 794711) (lf 3522857)) (node (lf 106113677893785) (lf 106115691323553) (lf 128108608659625) (lf 3342703)) (node (lf 92919941079177) (lf 99135754527527676485877768) (lf 131407411994831) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ac337867109e2277a51ec9b3083d177621e806f09e2177251dc439078d28e621c83ca89a7025c04d884d10a2134c2924a37865e19ca236c5f908da18e251ac2ef030a0472519c32b0531289e51387b0935b26b432d4a318f22195a517c6551437286c3c549f7827e10f44fb4a2d8d0e1962515c9b10ca928a60ef820e8e831e143a04a27804600841494a25804600844ee86589447277432b4a2183960a9250fc9d90f152876122806e943727642404a1988ea17ac3184a178f3a1d52503ca070f95282e50580dd0f6a19243f04a158dae1dec38f4a1389e619da508c5d5066219c2507c3d90a9128360e0858b0b7614ea4f1c2e513c51b6e18a82968d6b01dc35a86da94171f0c32387e09413173c03749b9865619ca37fc6bf0dfd1d9e3b389b8940f00940118532940b0f0c29c4a038ba618ea500c5cf0c7527fe2e989f693fb0f642a649fb8eca1bea4fcc26501111c263cd87088ecb1e6c3b249f78baa01ba4fac7930dcf1d8437349f389d21e361df848e8d731ae43c6478f8f1a1e3c39349f186360c124f7c321060927b63c889910a951bf61e2806e8d771aec37e49eb8bb201ba4f4c4f30cdd279e0128021090926561a5899493cb07d432d89cd939a1bf24f1c2810719278635f870e93bf0cb403749dd8f161e6c38482928d7b1af43a84767890a1d3e3b387850e9d276e3b0870c93b31e6c3a649d793521c2a4eac4eb091d274e2a489d18eda1e223c0c78d0f1e1e024e7c3d70a9127363c287908deb1e1c37a49cb8d2219ba4e4c5c30ce1271e36a873b8f0e1cea4e2c2d9137d270e2f98638938326b438449bf86560e324dec2b703a20a4c2a687070edb1e743b649bb887201ba4dcc3ad0a6526ce21789b2936f14f429d843b0ba201ba4dac2230b5d0bfe17f893c936710c433749b18eca26b63cd878a9347038c070898c8e2b1c544c8c7850ee126360eb81d90d6f264400342ff928a0bfc32389190d6e24a2358c19b0a7d0bfe4a186b11346087c42887c905fe10bc27a806e85ff250c4d186b10b460884111821f10a2203c3e48677135a0c0417f831b064a006c0378419085a022424a80a3018606340b146b788f612644a189a30d62168c1108223043e214440787c913620c344d6830106360c94190801b11ee01bc459842f0832022431e86450c9219bc4a089711276232c340868d059626343c586b70e120a4405580bb0152039c43e49b19286268c35885a30cee250c4d186b10b46087c42887c9085e01bc09c86710cf60c124d4c6bb0ecd264e06e82a68da70eb4252847e8d83074415246b1928a250c4d186c10d6208841118851101e1f2436986770ce619142d889970b8616f434086910d1624ec0918135024224e449f88f7128225d400d80890c92232c16089890f161adc3b2852d073a0e6c24a83e313262462369c6c10d6221443e48139132e1b4c3e3c6790ce11b4e42887c90272265c2d346c18f8e203c42889a30d6225144a186d30442088c3e489a9132e170c33385bd09ea050c49c867f127e246419d835f06b60d2c31e86450c8e022446588f7128225d44b882c10d0a195c3c4878b0d821adc388874d054e11fc06b839d075a02a4484801b07c60e6a4d4c5a70f8f203c42886b1128a26a41af83048da70c1433d86728d63250c4a289a3043e21443e4832506360c844d7806f11ee22cc369893f0c8a24ec31e86b08da717b42d346b192820b2c18686850abe195c3c4878b0d821adc3b68709051e0a4435885e10b4d1ac6428880f109e20343e3854b0a92063c32386490b4e24a446589a90cf20f7c1ee81d9029219bc03b84f30da6246435880b50d5e001a4cfc0070356267a4d1c9a30612203c4288945136626a42d487c9136126ce4a289a306be0c2a4d8c943135f0c944cb49ad90a21f2420d8943064a0c8c03749ab8b5216bc124843100dd268e4d6813710a21f244d189aa935b21443e489ad02460c0c4d78943132e16a24d6c9b312821f244078945128626c400d8303067626bc1ad834b0b52232c47b85b10b7a170c160893f12721a142b489870f121e2c36086b70e221d9415289ad0a5d26c64da8303135e26c42d749b5928a0d7c18149b38606057c0938139128a250c345867293632144407841d01120d744a249af82be21444078269011218044a249ab928625142d68851101e1f24186813706360c8c19088f700de22cc20d84191356049400d85a90bc217b42fe893f127626bc31e8940935f1a14165855f0cae1e243c586c10d6e1db4384854b051e26b60e5819b033126ae4a28851101e022430185a89353180c3008088934f1b4c4d2c05f0d931ac436449a3932e250a355c6ab000d2686003899f80be1aac3cb86c6933b0a943c4899b8f3a1c424ccc5690a5d265e2e585c900dd265618a830493270eb4484499180ee1abc3cc86d2931f1b4c03b498d8caa19642af82c111f9262e171811c9313157c32b49878ad2195a4c2c55f0ca925ee4bd897892ff0b2c461497b92f625fc0e0898391862606169888c92ff25ec16182c1038222424bec97d12521304483497d895a12c4484497b85660a5c4bcc97711860b2c453497785760b04455497592ea25344ab855712c925d64ba89470abe252a4bac5590ad225524b9c92b095a24e24b8c97112e6245c256891892e712e4253892892e3248c49984a31281) (q (ReplayFast.packedGroup 6 0x17a003c6b3000d29262ad8a48934700cc4d1498d806a26324fbc09713ed0fbe01f83ee94df0b3c5374a558d0629d2164c2c914a929ee2ae8a7a944b0aec51240e58066039213bc09104ed05d6047817482ef023c0bb4275812209d20d8c023036106b601181ac835f008c0d741dd806a07720edc03503b50f8601b83e0876300941d8446581261192023c01f008d011600f804488cf024c2334049803e0122541c2391505026604c8aa494bf0b9452f4a3b805a28ea51cc02d14710fc601f83f080a300e40284477813611da23cc09b08f1034601480d081a700a406940d580520352142c09905090a0e04c82828317025c0c5404d807201320c6c0970319013e01c804e830f025c0c340f7807603da07ac03b01e903e601d80f8878f00b41e3428781320a1a0c4c097031107ae01e81ea83d300f40f443cb805a0f2a1e4c02d07910f3601683cc839300ac0e441c78056071a0e2c02b0389287e04b8a1e948f00b45234aa5846e0a1a551c04b02392a86234840e953f16f43384a9d82fe0e3254dc63308a218ea54cc04b023d2a461e0854093ef19c44fb86728f0b16fc2e0806e8f07087c18146d18da201da3aec23d044d095e12b8255054918e631984370c711c0e3c187850eb91abe35780068d9309d402f86c90e051cce3c38732951f093c12682a4951b08841814a61861a2982543c31b0ce12a0e0ca81c894db012c08a4a6b83ae152a50ac5e30bca01dc50a834094cb088c1814a6183360a3a52fc1c10db529363238916943f055c099818694130f0429c413786160c0c09b89aa8f2f01dc36886c28ba3174450447378f2e1cda4fdc56d14c50d8e03580690bb50d861b1808306c1115e06e84b309390fbe1f7844f08ae18d24fcc65913b7270414749c589ea13cc03749c389de13c403749bf8ab2195c4e8854c935b00b429e4865807a27e2430c029005a124a25bc4b714c1217605d875108fd216612083348e1f0a44387872d0ea6120a41ec1a9107a29ea42ac63d0c8e24ca424c9fb03e9211627f87c8908313fc49e46d18f2e1b4241ec9d7051d20e623f874f0a6520d62d8882f84e618823a1c5570a591c5e38b87428e331cb438c47e58bc216a23d2c2ef07051e764c887568ee3191c436406180c221a203cca670cb90186030886d0c8e01e23a6c7850f051c462b984bd0a2b1954269ca1f08fd13361fc81f880f3025c04d8079150e214203cc68f0a49018e34f852480c3018403184cd0a1a145403c884d09a6132443284fd0a2a132442484d1108a135441789c50e222154436874d0b8621723aac1c10afe14f23a6c4d1108a270c26a882f138a1324424874d14de20d23a8c75113b60a423a6c671064220f2388c4a10ade0eb42f9c47f011726b43a6407990da01e431e886480f3133428a806100c621b454c884909fa01e404586491071022e436850b0a1212842f986590f161e443c4879b0f0a1e743a687710e221d54241847f01162a7236ac57f0a71022e2f988410daa0cec33f85e10116126c151854e811712843f2808b0f4a12741ec83dd108a138c41780af131a0aa236ac2a70fca022c3d2849b01ba20bc2718845073e268c2a6407980f21b5433f484194d6157c43046d594ca21843428a908c0f0a9c4d182a48be70acc52689bf106901e642484a1012e025453684e3108a270c03c82b3149a20d44df88391506210434288610be6297c42c876f0ee20f643cd87850e9a1d5c2418a8d093901e642289c30ca6196c3c587910f121e6c3c2879d0e9a1dc43aa848308fe02ac1ce83ad10aa297c03c85fd10b901ee36a807680f3211404b809500f201ec42c860707b2170c24e85390a7e035c2ce8205022929b6424882f151e21043428a6c951f2a6c4308a8f0abe2a763228858951f271404c8097151d2a6e4e28099012e29ac547ca6f106a0cac547838895331334275886894bf17842f98a5e952f0f6424e4a958af614e24e2c2d5058a0b3c4208839138a20d2546c0ab01ae0452266c06100c6214427c84cd099e2a1a266c851151a21942668a86952717343954a6b813602642aa8a6a951b21b44288a8d09962a1a548c841151f0d2c41e4a8d8ca62a2e32384e695130b3c32c49c38aaa158c2b98859138621823afc7610ebd2a1e27f884c950b07441544a838132025c3488350950316c43384a7d815629f253fc2f7019a0bf253ec39d092529ee0d4852e94f306a42994a77897219524e3c9c700ed29d625c898494e702ec1494a7183a2152a537c4bf0176292c32d49bf8132025c15982c1137e21024e2c099012e271238bc7610e2d29b64308a6594ca2172535c6390c7617cc2e688590ab22152534ca4b0cb1299e50b878894cb026c04c85ed0b7a18da531c2730c3529861d6847e94bf283c42c4a2b945614ba52ec9b10a5d1cae34686708d7f1afc3954a5b8ab2195252cc3ab0a59295e0e8854c94ab05b405b80fe8d5f1e6435749a7934e01da529c0dd09392946118822b06f5293604c809705960aec52688409387026c04c868d13851b1e363805e949f02ec24146ad8ade0eb429646ab8d5a1aaa526c3511071292e3c986bd09050d461a8838a94930eb4296874f08fd291e1cb842d079527a63508a4513be174c4f44a458ce619c427a89fe940311cc50049df865e277a521c437086614e251fca3f148313bc2eb866e947f) (ReplayFast.packedGroup 6 0x23644358829114a07440d4855d15ca1d8c3b5876d13361bfc40b854b055207d41ec83df04ae038c06e8b088cc725bc47886410cbe21b43f186630ce219bc19189c313e1198e36988a50c7e256c159886d0fc616c4331830d064a1fa44f589508cc71b4c33186610c7e190449b865f0c860acc43687e30ce61af4493880f1572258a369c63f12b6190c46c8641126e198432f866305660bc417a86e512051af62d888d90512256c43687e3114a07443838b3712a2157453d87630ed21dac3b686bd0dfe205c36981f5079e2cf259bc53d13d61fc409c83088e0f066c0d48b3e8dcb0a2443687e31112037459b88f116861b9438982a706762cec49384a90e0e03fc1b582909687222459b828910da1f8c4ec870905220c3433886731686249c5a2c4a9149d2d0e24989c515de2d0611e8308967f14f44a8470d860a0c2c11d83388e0f12a4383870d142e1b9c24e8101079e0f6459ec0410826245259dc493091e2bbc4e28b39860a08ec1854b37815602ec2498926966b18643c086568ebb0c1418482610eb92cce0e0853a966309cc2ba861e965f0a9c593833f0da12cb621b851c85bf0b7c16e880696570bfc4714b2990a200440078798933f068c4cf46db85ce1b6a593c2a704a60aa21e8c3d109392c9605682908dfb124424981450df92c8e0258412964315c432b4b1f8022004c01d4b1d898e12cc4994b1b878a2a52587c4730a4d2c3605180d0938327041484a378ad2226240dc1850a411a9612483348b1b13c433944e18d4a1384586858d10361f9c2788a36954b2a942788b0e9633024c048861e93d7175c4f54b17959e06a44294b1587520fea589c029005a1f042758496962313ac2484b0f954a2ae419689c2961b025c04d8524961700dc019849c96131b443618046960f0e5c21683c8960b1b143654b03829e1442580c4610852186257fc4cb091d2bf604f80e495f7133c248483d812620f239fca170e7d2be6227847895ef0f3c1cd4af5861a0a42579c5bb0a712bc629f87f10b591bb62bd85cd0a7505d60ba86cd0dd92bbe09a80a501a12bb62e1867695d7170c29f4ae987521002573c13f023d2a1606b8a8495cb15742994ae380221e1a570c4c51511289651287b49417008400f8a0b02012b7e1e1848e95bb0ef42474adb9382196256cc0b509052b5e1d6851495ab1b4403d800707461b1a0cbc19704492b4e37d81f295a3011c0fa4acf811a02440fc425584a209540f94acb897219643c589d915952b3636886c7075e1202565c6d100f61b1c1d18007159302d453443a3874611fa541c2a704ae2a0c0724ac7817a0a42562c013001e00f2561c5c70a7d2b060218400957f15ec29d4abd8b66118430c4abb835214c255cc9970ce112ee25d8a4e956f16dc02f8778956b215c40a89a694fb1d94384853314fa0a4a559c1cf039a1ada558c27306e928f62e18a3d138a19ba51ec5d90ce2091411d853f0b5216b41de845514792abe2e1866f0ce214e421c814509f12ab62e1853b0cde19c412289c495572a9427a84f3132e277c3384aa989fe24aa553c4410da12a963378673065e265a541c6df00f529d61d7847e94af13fc4584a3f923222ae27f8916911722ac16982cb111522ae44882cd1155223644682c3059a229a446c88b057622324f8c945135b13fc49b487d844604da41ec46108ba269a415c0cf06520a62413c827111a0b5c4394827858a0b0c437482392a215c4452481f8f0a169a40dc02b1359205e452895b14ae2362409c02b00520a6a405c80b10261304263887c9027242426288789017250444284c31221201e4058806812b15b42ba894c80a30254028480b901624a425a887c901f124c0a1848e901712b4262887a900f250449984af1109200e45988b1095a22ea3f8c1950fe11ffe2ba86568ff70a6c14c8245038d1fde2d3823d0b5d1fc611c81c48fdb069c29747038e0618823f4c55d10791f9e3518a3e80371f5c00d47df8f8a1fb23edc7c10fd11ea63de87e68f3f1edc3cf479b8fbe1e6a3ccc7c90f311e1e3ed87868ef71f8c3bd47758faa1dd23b0c7bf0ec11d6e3d6875a8eb31f443ac472f8f9a1cba396c7af0e591c963dd8724868b0d144f840898f520222391c7a90e451bce3d386f28073009c01c402f8f4200ba377c01d0ddd1e8e0158a828133096404c4051804e0142026c0270099013e013804e808f02340234045811a0112024c08d0091011e0188046808b00c4022404980620122044c7a30111004e009808880230044044400f801e022200dc81f00351fb6405801a8fd3201c00d47e78ffe006a3cfc7f700351e6e413801a8f33203c00d47879046006a3bdc82b00351dd640d801a8ec3200c00d475b8fda006a3acc81700351cbe409801a8e5b1fc400d47258ff6006a391c7e900351bce3f3801a80ff01fc00d407d80fa006a01fc03f003500f601e801a807300e400d402f805e006a377c79f00350206040801a807700ec00d405f8e4a017a374c7250e4501de3ad80768d9b1dec36646b38ef61aca003c787000d1b8e3c386f28dbf1e1c37146c58f0e1b1236ec7990ee90e4e3cd839281431e6c05041918e5a064236cc72d0dd11b3e3b086ce8daf1d843ac43938e5e0e4a0c8c6ef0321028636e80a08d9f1b7c05040778db201da366c6d700ed017e367805e8d971b2c02f46b38d9a))) (q (ReplayFast.packedGroup 6 0x2638380088053094c014402b831e0a3a014c24d06e90076288844508cd003630b837a80170c8414e4009803a1ecc014800d00160024015829d0f360c843dd427784e607c6231861e834b0c3c0d2828e833b08ac1ba401d833a1f1400e88448343133c249419d8c8e1f8a033c221061501965828044803b00743f1402784d20d9200ec009001a002c430801d0c7a1f8a00ec4a90f821edc0f887ad06fe1ef415a800d001600243c384a7004e138c3f180670cb61e244cd802d003a0cf415281d900c900b615a833f01c60a9a00ec7a70f420074284898e803b0dfc3de87b7056a12a43e0800d001600243c384a703e21eb401384e30fc6019c32d878b0e1202243c48a170f221d043df87a70f42007401686c30d8a1b441ea849d088a03841fd83a9073e1b2c357830f03420a3a044c311158d00b6253865b0f1627643d3801d005a0c3c4d283a908fd019e3df856300cb19143e8402d894e196c3c587910e121d04148828f016a1e9c3d0801d00c61abc0ce81a1008a00b2031c39f08fd00b64d28a5d15d1009e144837f03e21eb424c836d05ee07b425487c1001a002c0048787094e1edc3de82b509b61a0434287d70fc61e6c01687bf004e05940bd85f90cfe0cec32287590d9e196c3c587890f2a1c244cd86bf054e0a9407181d900c619c42d885cd14921f32031c33b05121ef43d387a100ce01941868335051e0dcc1ae822b04ee02245538700804f00a4013800b001200ac08b80f90106058432280630cfe07ac313862b0419136e0f684a90f82129c3db849903e21eb41bf87bd056a1e9c3d08029004e007400486590f161e243ca89d90e12266c50b86bf0ed61af408b80d701f2136c59382a9093a0524186844705220a3c03d80b5031e1bd424281dc8d7b003400580090e4a07c43d6817b02ca1edc1bf87bd056a019c032800b00121af4186837706761f8c3478127061619fc13180890c02089a35ec1f10f5a05ec0b284a90f821edc1bf87bd056a1af41bb82a7054a04bc1bc830f01c2038c54787e30f4e1e84032800d001600740048127060a0d7404484410c8a2b540eb87588d7b0194004833b024e0c1226dc499001a002c00480f902ba05841828724805b00b401385950e7d12a60f887ad001a002c004847b0d7a1e6a1b6c029004e002408d811f02b203e20f8c00d0016002425487870f6e0a241bf80fb05f21ef415a80270056136c3e080bb097e29bc53484830aaa1d2c3a9899b13c20a44149836d054a072c0f8820f0f5d136e26d87c9001a002c004883889b70024005800d0fc613fc43044a9801a002c00484a90c821f7a254c8450f6e0dfc3de82b50c821f143b584db0ea219043e2876b09b612a405d87b701ba0dfc3de82b50db2120a3a8c0bb09521d44527437f86fe1f8a3eaca6709391e7618986b30e351af6004800d00161f6c26e8b1289b7003400580090fb6136c589437f8d7a1edc0148027001a002c004802b0faa19fc19d835306aa18f432387870c8a1f1407c88130d9e1d640f5879d0cb61e244cd82a5054e074406e87af0f5a0bbc104837f02291af635e87b3001a002c0048af90f352c264cd82a88d7b003400580090d7a218632387de8d7b1af442246cf801a002c004864516121d6235ec7b70d7a003400580090c7a1e1c15d85e10c8a1d64584879d0cb61e2450b86cf0fb6218426e84d90eb61efc557c3d908ad1b3e3db82bb0cb61e444c88a6b0f12285c4cd879302fa05243d387a1001a002c00e8009166e2abc3ad80dd01762c9c24e86cf09092abe014802709c61efc1ec849d0a9e035c0e88aaf02292cde15d865b0f12285c4cd878b13b21e9c3d08029004e00745378ad90f5a045c06b8b27090a12723cec02d0052003400580090942129c3ce4b09805a00ac2aa85590a7a1f323eac00d00160024348879a8d7b1af430187d493db074416189ed0ffd2be6014802b06560a72409c2b30576204c3d94aaf85de1eba556c4a709052976212847e825f28741bb812f09052876098848293771e4c3af87910e9a187c1b7851090bb09bc12b861a907300b4014849509d61e6a3f4c1ab061e0a3a3cec4930fb514960c285248ed7002c004800d0f351da60c2838a8e7f11d420b47178ae206a42fdca5d0cad17e62fd85f901111c1e32487e28dff047c08d815903111b962098af9082d1b4e0d488388d7b022430087d48cc72b640d581a3017a19861d783a71341197e2e385c500dd190e24e879d0a9918fe1ec84b30086115c39f83fe890b0f741ef86b685eb0cc4199806e85e719c43378331066626ea178c63f0c86190449b86610cbe0acc43687e30cc60e744b782f111120bd417986bd12a212144b144e18ce219bc29d8145143912162e189c9155e19bc29d824513850bce1ce886d0fc61af4179895085e325bc331864311b2190449b865f05660bc448180dd073a138449384a901761b4c24286d98e961d4c4cd86d9054e0dac07f44e190da1f8c47883fd0ce219cc4e285cb12c50ff61918325138a01bc21d866e85e72ab44b142f18c8224dc32188d901ba25bc331839d0c7e256c15982f105e6229448a81d105521c4c4ec86bd12a213841e189450976249a179c641126e18fc4ad83d90cc60e7432188d905660bcc1788889114a037425981d10ace010c154871707f91b4e254885c872b0e541f846bd92b6) (q (ReplayFast.packedGroup 6 0x264c44244a380c22d7433e875b09e213d40a1866d0b7a170c2d888e511d6237c47188f1094618f4322829d11da25d40cd8683145519f60308b5d0ce20cc417a8321085e19f4112c5ad0b4e098c112467d80c219f4338832116ba23c417a842f06621eb40a2832b002a04ac2d685a704c618045af8a55031a191c32480f502c52956030867106422d7419887ad11c60cac46d88f105ea10bc2d385ed11d61a242f085ad04c61c043d788df094619144738b61053602ac24189d90f1629545b1c63d11d92d8616e82ed05d22d8446044a38972128c42a467d80c219c41908b5d11e20bd4217867c96c323b43e7888e96bf0184008800f00261c9233ec67d0b4d181e160860696bb0184409866e96b7018419087c50ce6050c14c4b5980c2173450484e096af01841e18adf0a7214f4407843d048e01ba229c1d10ace15321ccc45307312d5600c841d044d2d4e25e856f075a0fea55ac59515692d4616288a6969f07440eb81ac969b1b1c42e86d0969709fc1c640f381e601f25a4c0e700f92d1e0f1820e9687091418147cd80c2003c3e64b3f889a10ac23c4b3d89fe24d259dc34b11dd2cde03080110026003c3cd43f187e22cc6209841508660f2a58fc04b04252ad6025821093db099c3dfc0610f7d26ee15c899289f7018409a806e89ef13dc03584fa8c4f1a244dd40238046189a2fcc0230bf11f3e2b289ec890b00dc2424717859a1c5a0bac08f02e90b1e3e78ab4834b0b1c0d24b1b8b9e2c6a589c68516610bc62648b1084bf18f4178419784be065a380c1950e01113e209844f082d1ea60308011001e004c3d4486580c221923dfc0110f7d2c160e2853e95f30c6c3394ae9856a0a3a568c7810cb9034600a80d0959b130432a4ac781760ae41484ac5819a0ba414d4ab9832a071a559c0a5024d2aae1908676954f088c2d44aa5819a0a72537c4df0921298e25c8a68949f0ba426f80cd15311dc634889b880c31dc403043998732107a4cfc18f0a5d17a64cf85e8851b1c241464a49845e08d41bd4a45884e1442436c2d3164121a62da86c690a316f433742f384de0bca426c4450896186204dc5730ca9025e2ba8a6280c3213443480610136025c27f886d10a128f6117837490db148c347886c93ff1a3c33949fb8156120a4fbc65513d726c429949e9823e047405180f893c3033424849df83c608324edc415072a105a4e2c2810c65270e19083028d871e244cd82a901c2037415281510f22264435d854b07b2095c24286d1033e1b0c56849b7844616b24d0c29b052e05044d049af852e0c7e18e831f00dd26ae14d82970a7614f40a0843b13430924037499f8d6a1dfa4cbc3050616051411d806e90fb09cc34287ff0f02186a430c43d028a01ba422c81f09e21eb43d08839864619c240fc6730cde0c943d048138eb60ccc33947ed892a14dc14e47e788ea136428e47e38d420a0431d47db819a0a623ebc4750d4e149a3e8c025004614c2179c271134d002600482f287fb00241fe42f580120bd23e6c009163d1f2600489ea8cbf002432f47c580122ae23e0c0091555138600484e08dfb002437e47bf80122b123dec00914791eee004887c80ff002403f47b78012207a03ec00900f900ee004803a81030024040403d801200f201fc009007d1ece00489f68f5f00244e245d1801217423d6c009138504de00481368f0b00243c247a7801229122eec0090bb91e8600489fe8f3f00244f4479980121f9a3c3c00913bd1dae00489b680df00240374761801226aa3adc009132d1d6600489ae8ea7051409c83068cc7198c241474b88760f2239fc39d0a591cbe26f81168e5b10b420f472384820a1a017c73f005d1c1e0a184f9091a1224207470184720892379c27b041100be1958671005e1dd2377c13f030d1af609c812680730aec4ed8656805f1dec00485c30e5e1c043c38723132e0ccc2de801b00721af4339873f0f521d2c0178986807300242e1872f0b7a006c38087870ad21c8c4cb83330b9613d44e181430fb61e6414c84b90d060acc32e802f8012170c39787010f0e1c8c4cb83330b92172c2de803f007202043c589d9005e13d44e181430fb60f2c3cc847905320a7425c81c7040a11fc20883ad0ec100be004878913361e443a685c30e5e16f400d87010f0e15a43918997066604b42d8802f0de61bbc35e86730e7e1a3c3d487990c921e7c3968b350c362af422e826f04e21b1c3838b2e8e970acc16a829901921d6a39fc6910ef51cb600487010f0e16f400d85c30e5e1c8c4cb85b10ef61af416089870f2a1afc3c986e70f1627643b283330ce615a4096802f0de61bbc34787990c8a1d6429785e303360a7405580c9019e1d6c3ed84c502e629442f280ff01b62b32383c0090582261c3c8874d0ad204b401d8039005e1bbc59a861b13f6118c138872d0ec220f406d80e30eb61f7c17480c909ae046a380c0090e46265c19985c30b961dec34586730db3050c175c299053a0bac0e3462b801218aa367c68f0cdd17e61d783a7133d09562f58552839f189c2fc81cf04a91af634086850f3626e43d44447888e12722fcc52f0fda17e212acab3131e07cc11789a4839f073c12a854a8c571a8c5524627834e17e60cf89a089b706a414944a981ba03fa233c4290f390f561d0853286ff0f3c4df43738ae219521b6c4a70cb1) (ReplayFast.packedGroup 6 0x9f410f81bd049530a6047809106f1309e2218548984b0bd433b462f8c5e103a522c7930ebe1e2c3b28173098a2914288842516d1308e10f806e984300dc01a854c957308e455c4c1f82e214425e7c4c5020521be16982d510dd2316074803a915b22b415d88c4915f22bc15d88c697170c5c5c54b8d92260f6449a440b8a46102c2904b4385ce2e324d0c00f13412a365e78a8c838b2d0c0e24909891e125406684e6920b241425c8908983b0c141848261044d0bde02882f68a2f145c1c4403f807e00ec24f4c1b847616b247ec68311f9241648284c112312e6e5cd896c983325b44a2868712052dce33b83b916e5242625e89089307260c16082c311212ffe5ff88a2982f088c1854c01862a2f22089c29d02260a5a176c2630c11034e14e829705da034a58ecc01163a12d448340a7814e00ea60ac0cb0921304e45f82cb1205304616d8296978f013c17c820888af243c44188d3178e115a117c61f045e1862607c5ed0cfd0bde17b811497330e141c482ef143d06b65cc81ac97af2f5c44c49c19382195a051c0a30075303617e87fa84c7169c13185ac90e70aec1678872981706cc1044c0983660662603c72f02360bbc0c44c0581061822601c1bd052d300643d84b110f12ffe0d488bc97fb259c3428900916b233415d88b497f7087c2d64bf9928625ac343890097ef24d445e88d71376221a5b6c2c316d92fd614e829705ba034a5f9c143028a0a725f8c2db05352fbe193879897db25044b2868911fd149634b852497d724044b5868512cd2fa616e829a97cf05840af80a900f92f96193829897c7250c256893497c30c7c14e4bdf8582195a5eec96d17b6195a505ca0b124d0f1e2168397078d282e48a84a5126d1eae50587aa97b7236415d88be92ff0ba414c401b801e006a4bbc97711aa0ad447f497792ee25fa5ecc969128a1a0c4b64b61924a29dc4a14409924a2d8449a43cd881210cc1e64bd784e623e25eac8c30cad2f4e44a886d11e92f46452886d12052f3e13482610b5112ae4be8911126612ac4a04bcd864e2f2e16c829697930b9c3ed4bc792aa0f644874bc584f6092a4b9c97312992f0e33b866f06361aa25e0c297053a0ba40694bbf92ce25ac3418942977b26341524bbb82c205741854bb982ba029c07c4bb78d4e14925dac5590a96274432b4b0f8b122812516c4b914591e660e082e5053d1636351858d0f312b6e16785630cb51dee008877a938f1a9c58746c38502160c108463783a21e444c8854b08921e244cd86c305520a9412b83e102a2271a141c495091e02ac2508adb0521096631b863104b208dc2c58282976710ac1cd4b8d80de0c9c5c64b47836a2d1a5d8c439064d2e8e26c8ba2975f01041ff4bad899e27825d5c4cf174e033424884390f5e0bd45d4c1bd053d01960b8817300c91c863908342974f03340d04ab18d0a0b4c5584a47948e10425d2c68d17012e8e2be8b569397272c339832f0f912e8613c8208973f03b4158477b801e004c3bd4b9d815e008a5cdc9030d0a25a25ccc6e30d951f7e009800f00221f7a5cbc6870f5127d647a86871251040603783c5091d010e16b80430cba27d40804b95847e0a125c9c4dd0cfa12425c8c3e9093d2e3e177818502312e2e11e8302962b297458a47d5894e1f545b0466d8cda2e2a5c6c0c905312e2e14c80c90f410c9e194832700dd2e26065806e8fef1fdc0cb478386461e0a4ffc4eb13fd230e4618877058221ca461c2d5058a230a5c3c88105aa23ea5c0c7a717022e16338866f09e60bd234ec69d0f812e0e339866f1703174c17a4b7f89d61b3a5bec16506ed2dee184815f024d2de618c831700dd2dde33b8b75864a2dce191806e96e319cc33783250f9129fe3468a7f0f4e0c8c3d74a7f8d1a207a51ec29714fe0a72422c69f108908c611a8a3c833b08c40ce4b6f824e01bc0af832304360c0a430c861113215944a348618ab215c444d406180c221824cbc061132d26be03089ae90270184409484580c2211240fc061103d26ae03089aa8c570184315400980c200221fec06107f90bd603082f48f9301843e4465f80c2197a3e2c0610f891f0603087c089c3018427046fd80c21bf23dec0610f791eee03087ba8f6f01843db401180c20042007c061001d004e03080128f5f01843d745d180c217423d6c0610f5904de03081368f0b01843c247a780c21e9a2eec0610bb91e8603087a08f3f01843cf479980c21e623c3c0610f0d1dae030876a809b0184026404f80c2013a037c06100dd1d8603087608eb701843ad475980c21d6235ec3090606057c35e4b6d8aca07444ce865696d715640d5852f046a0a3a5b4c5590a5916ae2de85aa96cf0a6c0da803a96cb1a14165898896c3129c32a4a9789622a5a5adc24503912cce03082f50ce22b8e123829c934301840098ae28a7b01840e08b330a7a10ec4d0409b897a026a3b6c76d08a50c7e030831e95cb03241738298909301843ad85a88ec7212457243cb802e00541e5806d039119f603084e909da01ba251c06116ba19f42d885c30b7a19b43ad85cb0272050c27a84f109462d6c182830905fe0a7415982230336071c17582db05d21d8c4a8896d12d2295634185fb8ad217ea3b1c33b05fe16f42e185b10ec619144ba47638c8e1d8c2978aa88ec726a43c88763133625c432d88d51266)))) (q (q (ReplayFast.packedGroup 6 0x32024d5c019036a26ac5148011196a0fa459842ad81460ecc193806f04f60ab265cc10905de012c2c281e719961f341f58cb90182193432580f899971614177804b168e0424073816102f201f454c83e7019210542098433189f0c9c627806e83cf079c13c821099930fac663c4690821330e5f783c10ea924fe49f84ff12610426177810919860a62662c69513c5330e1958cc189ae138c65fc93509fe250a65ec2ef14650ab665d821107060ab40f54cbb810e020c13c821110ca0e0a65cc2ef00962a6420a841302fe10cc65bc327175201ba65ac03b01f206d40f0820e99670bbc14c8315146623ba658c2ef146625ba657c0e702f229b2656c2cf015a0a4a655c57d0a71007e00f8510995313bc17a49af853226bc067824700dd089632f853f038606ec112842f00dd287634f87e6829b2874148414b829a052c1534c5d924e31744a842bf857e221200dc013003531de59983750c2231da3bac013001e1dd243bc89105ae21da653c91f094e24ba4e8c54913a22f7a622c17918892e5e4d08b971651034e5f980d289030e7424049d393a61952639c9d90e1231cc23f4b518bca2d42607c695181d324e0e881f696332c7c0c981ea9163232415d88b09173234c15d88b8888f1b2c3638007088e038459342278472089a52ecb1913ce186c30c8a5d05e52d460ec854a888f1b4435580e1088d28de01b80330faa2022487c0ab0015025604a896516a2252a04ac095146e22822b5c56b12ca252c2b7890e8ad7324c2b589108eeb00443ba4c938ad2324a3bec77d0bcd329649d855f127d1dae3b581bf00dd26061608980948f2cfc523438b870a0e2c5bc8327049204f419b490d92162434651c56f128d1a9633986a50cdd28c64d48a30821b0e2408683848ddf1bbc1c4472f80961cba591c4df16453286025820c962f20cc58b883096a315c444f4ae380c22b8a4bbc54912b122ee17c820a90e725dc4bc88ba90e321cc5a8887095470bbc551421786ba085a511c53f0aaa066c51144a982e60afc2544c9f8c2a0dea64ec3e7073527f61a986030cfd093648989fd126907c6231822f03e22ed455e8549049a1b1c1eb86d099371a443e04c9989ba206a64bc27d037a084a0dcc1b90a75242e2ac85631215296e3e4806f0cee091429d49b194b626c45b44c9584fa084c123863497db0ba429e46a586c61a9247ec8fd17d90ff61fe8672992715cc485456b8ad62532648c9670ad2253a0fec27b070607f4125488b911627023d2c1790f49323e1f3840c991b05c41bb431d97c20c7411c8308872b0e5463f413b831204ec09fc13f092126ee49b88bf11b226ec4444c8b8aa218d2644c21b0611321e1e08b7488a724ac4858947119a114c44c4c85844204da641c2470391097e12f88be94e7087c32f85ac934f01ac03485de8fa71f4c40c885b134d1f2e3e5881110a6269a15cc2b914e532060f2821084c309841844c7f882a104c2198478887f19dc21f8b7498fb0ad41534c7b837e14ea2e7c5cf1411158603481c30ed5114e1ec845283e315840f84c79867a09bc1bc4c7787ba152260fcc1f134931d601b8033006a190a639cc3f051d096e109820f04b607aa620c9510b86258a603cad918792ef621b8478975709ec0df8b1e940711c45014b6f94ea29144d28b59817a120a522c5b5035614ba31bc55d0c6d286e3438a4490fb012c43e4763897a286a2b6c0150ec5131e169856c803f023c00f4043898e010a5a6c58916b12b961948ae48ab7156c5074a4185d22eaa508c69f14221eb45c1458d8d461634520878696670a9c07180e117792c563e88b4c839f15740e74663804a198a528c68914a121f626f8c06894b129458a476396de04aa2bcc55d0ec515b62b6887c80cb155c620401f803e0192021c579008518fe0368b328acf159c31f4adb898e2b6a617c27b185d31662ac865a98631a8461848fd98b223f24bbc28912ed31c616c8a32963b194c58e4b55810e2d52396c3970e590186124806098df2694363898f03aa1aaa58fc2ef163d2946115823314a2143c3104c6d817a2ab2635c08f01220dea634c5c30a7507562f281d50a9500a62f280290a95319e2f1898e98cb17343374a918cd22a4417a44778c762a6c23b4c6393560704109820f04f207aa630c1c1182126ae0dd89aa8e03098c38085ac980b02146024b45968a221a62fc43d0bbd006e008801a98bb0eb448a4767875a0a6414b80ab03361d9a62dc1930079022e253808b155931663428687127d23f647e88f698af0adc45d4c3f817a30fa62ac93d02e622025f8c1c117e1314e47d82c111a1312647188db118223846248874958706fc5614c5182b6058408e4be585ca2f92627c27b07052d164928935168a22f2626c925094e24d2625c8f9127224ac466887f189305cc2544c478306148a622c2ef0715310e075803a988326443a685e50a96093430d4b038bca183c581898e987f02d42fc4c3d8a5e17e42964c3b967e11e422885a698730aec4694c37848a09041044bb18cee25fc064875a97432e9c6198bb11791077e0ef8ba08333088c0cc4c35827604f414c4c3389be2782130c2610609085e10b8302986317541968674851b0a343c54b2980262ca250dcadb0176286a617c2e5037a0822616c093011e1442615c5c11855100618e8c02808b01142004c2b863a) (q (ReplayFast.packedGroup 6 0x130c288423585260a3c09882350f39119e4fc852f13ee0a4c098823508cd006e34786cf195219c2009c5c315e100460e88791132215942a5400f966e13dc4d085510f52004c008800f0b1a2ca4341801b0b9a1cac18d87248aa313dc4d080130022003c1b48685172e1e6c2a8801a80f3158c03c8a96850f090c14344718ef618a43bd80110026003c3cd87250eea1b0c34784708d8711c4086c10d01d11ade4cd89928c6b08dc106462d8eb619da314c6470fbd1816284855f07b20f3454b45d1952e299c56d42558b060952086c7590219165e0d48a7c8aa32114392453d89d6214227bc63d0ef513964ff84eb04921b3a238c4ff1651108626c84eb15bd101e034821f109110163508a9e87a70c3433b43cd934615321e5c4330872148a1d6c1850a4a047c22d8bae86cf0b0451640b98172120a157c2e50a790ab606787ec84f310e414e8bf3091a13e2132c0ab019a120c493420380c20514101424780c2051429f820388720e5c60d806e83fb315447d41fb92260eb44a741df89d60ff20e4c13d02ae06220d6cc0300dd044e3428986821f16cc434410d8ce6172c3d6410987a60f5c35b40f987220f82075c52f0c36267c11581ef035903a6338866f06461eb2073c061170900fe1f383b7082100f603787c9141100ee02582ef03ce00bc14086c3163e1efc0bc803b00d2091c11c8245037e07f41c68c5102c20d5426f811501aa0f2c01e8551080a325201ec4110c5216a44b1403b809600bc14082ef0d862c7c0f1803b02f201bc0e4803d18b60f9c1db8411007e31141c681610282045201fc62d195500f617780bf195d00ee035806d08e207241e085d119161042017c2ef009600ec07480e70b0a079c5a380eb00de00bc14086c3163e00fc3df8179022a030401e83e718b500fe2388cc90bea10ec31a402f807e137c07480eb00de039c02582ef0b0a079c271802f018232bc0078cc308d20fac52384590096039c2c282ef03ce00bc0608caf001e1814658402f805e03a4075806f01ce0bbc0258585168e042407c83e70f3504261d9879a81f300bc07382ef009616145a3879b007e012c073858509be138c3aa8a47193900be07480eb00de039c177804b0b0a2d1c0868cbd018200bc1f383b3082103ae073858501d5039e01f84d709c603e407382ef1466043c195811306560bbc1018a290719039e07c832b01d200fc26b84df09ca00ec177804b01ce09ec13c806f197a030408782ad005e042408981fb03be19441a782b083bf1a441aa838681cf03e41778a3301d22c7c0de806f036a0bbc025821101f20cac01f80c1021e316c65d80e7021104361958435086e19da084c3b300260f8c66340f9998200fa077ca4b0ca9039e0fd80e703d503a601d82ef019205fc53640e7869e1e92051c2ef00962c64108403d85de012c64b806f05de012c1408471156a10441d9803c807f00ec551804b05de046c0608a35014603a40bc80e7197e127c1f2803e81d300ec5c880e881d706f413d8b1e81d3028c01d804b146a32fa073c1b503be0042051c0a30076012c177811b0182033415782ad005e2a8c0bc83e300260f9451a80e706a627c2073c03b1546012c177811b0182033415782ad005e05e41f1801304f20f941958a3514520432051c04b05de00ec08d80c1019a0abc156802f065628d4051806f037a2f02051c3b30826103c2ca8469177a10d433b403b85de012c08480f90b1e039c5d080eb055e028c19582ad00760f945198297020a06f4101806f07060ecc07780e9081d03c621e84f881df039c07780eb02120abc09380f105de012c323836704f209941048c2f036a01bc01d83b308360f941cd43678f9a0d9c1f483150612087c111806f00760ecc55040a381462cec4b742af85de03240bf8a9881d30f341cd842b089a1082051c0e701de03ac08482ef0096028c07483e5081e2ecc08482ef055e2a640bf8cb6855f0bbc0648105189d03a601d81b503be1f341f4840f08d20c9c14b40a381ce03bc07880eb19720bbc02580a3020a05fc07487cd196e0ecc01d81b503bd03a60438b6700320ecc0f58c2f00dd028e08482ef1532032462783b3014606d436d88ee81cf03e417780e701da03a420384f7019204141578597115611ac23787cd069a313a455c2ef021203e407380e9080e13dc0648105055e293c2cb42af86562fd410182af0705165e27b80ab080e03e42cb85950aaa22aa27bc0e702120bbc54c8c71030a32fa203c109080d039e08480e7080f03342498c3308722f92073c10905de012c07389e9030a04145198cbe87e3299c32a40e781f20424177804b01ce05840bc8a990192313c03683f1080e250c27b87ad149f14944b744f789ee0cac1c38a298d2227c24edc4ff1231250e28f8cbf0ee227c21f8c161189e02ac2cb85950aaa0fc405183b3081e11bc21a843711560cac33b43f182c2313c2cb858f0b2a155400c82ad07e222ae4b88bbf128626ac32a878b13b2120c45549ab89fe24ca1f8c46f081e28e428f42ad836a0cac5e040f999720424177804b01f2021407780ed02f2318c52782ad00320fc2156c10905de03e40bc8a99019203bc65c80ed009602144ed815d02c2096c0de829500de10d421b83050cee23ba07cccb319720424177804b019a030406481051356028c156841307c60f943e680f904f2) (ReplayFast.packedGroup 6 0x60c34085210a46136422d89130ace174445180631179022e57885c3126a2a844b58005110e12d42dd896712b2157c32f85b101161e2c3c8878913b21d344cd896f142e142420488d7058a037403c850b093a244c2e389010d2e1adc1d687748d6f178433f833b0d6d1dd60c187910e9a1e2c4ec855f0b621864008845b11461bae291806102861e645a245c7910e0374412812d075a0aa4492854714b910262e18180875b13b43ba408b926a25ac44384b51309018e0678bee800b170c65f85c3126a2564550896b0b76171c32f800508120eb404584dd09c6018c0d6c8d7030319244b74063924a259c4ac855f00c606b432d4063926a256448988670fba1e2c3c8878913b2264450b80630c09022e06b83690302259c2af8867104a1bac24d879d124a228c045811905660b8432d88d70f12038c0e8801113362854152408b81ae1e7445189670abe02ac06488bd059a022a375c18112ce157c3758b8f02862c743b6c69712dd1bae48983d91146014408e82b305c2196c3b688d6881324d42508c4d0962126c48943ad8b8624d42dd896712d6157c32f83ad09c6244c54b86d70f2625bc32d8177035b0aec16188bd035a228a1d6c65f0302170c2dd896712d6157c1d6840912de1a5c292852108d601841a983868937032c27683c3092d102615982e105de196c46b88a30f12074458443ad830224d44b3896b0abe244c1ec8a970eae1b5c3a0879308121a044b78b1d0286196c15983ac8813259c2af840912de13b434b8520800b04b42d8800501962e4a002c90117fa259c4b7800502ed0f36025898a82ef192446b4005926a31344ac855f08121e2428487950d7e266c3c889910e9a1e2c4ec89250a1a03ec43388250fba0b042858a5d0bca1b443758177000a1f542a382a8800b1424070849b079a00142a682a306ee0de41168ad4826704f409987a8963b060c2904ae795ce23d258cc4ff16552bc62e18cbe95cf13fc47b4aa18c7a2a8256fcb3d05fd2a862e1896e84bb0e3412e838689a7129c269836c953f0edc647451f830a138c28f455182861ebc06382390aa1282e3b8843d0ce1097612e8b948edb1db43c449db861a18b248bc0cd17d1157615b855d0b2d224641c83230eb21ebc33748398ce613d43e2481f86960e1a369c0cd0dfd1a6646584ff119119060a08245052a0cd22c9c4ff125d16465b887af0bb220e2270c6010c0611c2069c0d30d32090631e88f081a7034c1208641122d090646f884513b5034e31e80d30c8211ec12085910b26155427088bf12a222945058c5d0da51fd6036806909f230c23d3c23b0ec11a6634c87f50f4d1f7e04280830c15199652b88b28a27238427f88e2815302a403e42418d32144c40f82410b7a23a22c3c3550711144e12085d509c216f42ee87de84bf13ac4f842418d3219bc12084ef0fbd090631e86990cde19c40a2806f05ea090431d87df0a26097c33244e18b9a161c34c84e0826b0c840058309014a04d42a845cf8b12173a413c8a5112219244134891949e2a7c44b8aa111221a144518a11113d2a864528a4f153e225c0c286810566228c19587710ce20e3412187ac953f1a0434386831122228c44f832b0ce22b943d047bf887a01843df432d865a1eb2527ca4f11190cb61968b4a949f1924452427f830a1a84173832b071a2b9413f87a10f5a293a536c5c313562baa527c32b148f1a8c33a436397f6101c22a872c81e319cc078867086670ccc1b14a2981922b9a4d1c9a306620ccc3e48a0493471a3c4d14a058f5a1b3a4d5c2790ced13de34784f8844b13dc2e18b5d139200240a28224934719c433985d90f5909de2bb827693430e1c1c6825d0509267e4d98439002517c61718b9e8bdf17bc2f884709287155c2f18c270c3118a6042862891771abc1d289a4915716a422a85ac90d316a42d78431083d019e1ab80668feb2dd434c84f3103d03ae2ab8a450b6a03aa1b2c3090606057c1b247ed8eca2764603436386c619c23efc63d09f51f36344846309851efe1828b8b027201ba062c0c500f9061e61a81868f53088c18447a58d4e311a1a9c35506a611c231ac1b30c6a3022318c3e7076a1032259cb1d126622142598910820319f408045df82b2147a1a4c34906050ca61a48470835b01ac034832901921e642ef407f9356250203ec07d00fd0206172882b064e06b203fc08100fe11c22dfcb1d0ca9065e0cb82558c9627c20cbc1970d3e25ba0cbc5eb0b0616fc0cb825507321e942d345bf8b7e11cc31841978f5209f42c185eb12de16f43d685a90b4e18c433a819708562dd23d4c5830bd618cc3d2c5bd12dd1e760c284e3154517ce25e85f28bef17dc2fa84708f371a8c3c383868ef7328445d477589b22b7a3aec6930cfd1d56066872589ba2c42200c2db08021ebc55546db8b1e2fb236cc033006a0aa43fa46c38b1e281235ec0e90f9213c419286728d17170c270c66f0a7210e4270463f8ce613c43e240d381a623c2314c08706c9034e31480d289f719044f842eb891e124421d84fa81a7034c19086710ce610f427b801505d61f14037875d014a18fa175c0690db1034e19086710ce610f427b86bd047a1ebc03780d30286065417546298c8218a22a8c3210aa118a634d868b13e115465bd89c289ef0c84338867313921f242ec813917e606ec60e44c382e6))) (q (ReplayFast.packedGroup 6 0x69c02583cf0e0d010e4b689690ad219543c8874d0c321e04128805b0f161d944cc819b0f261d7c4ec836910d620a4288816f02ce213444480770e0a09d438b88bf0656008e1738265053d001e4b4896d17b215a432a878b0eca26640cd852d0f261d7c3c4899b0f221d341128369128a21ac3f088290046017421183a5084a2af42888781109a053c128817500f601dc38282750e2e067c16b81ef117e001c5e688d901b20aa2011c96d12d215a45ec86550f161d94296899903361e443a689d912de08941b4894510d61f844148023035206ac452822b0d96118c36280490086198c493404388c624543f0886b0d961ccc1ce85690caa1e444c8847b07620e4407780ab008622240d384df04f61ebc24741a785de012c58f82090b0a072c2a6895a808715a432a87930dce0b3c02140ef89fe24dc26584928087143c081402392d225b45ec85690caa1e2c3b28999033614b43c48a170f2226444b78225128a22fc19580ef17962364011839117920a5c44482e5102e192c52989368047066c1958bcb11b211ec2b486550f12266c3c8874d10d61f84414804305660b9417388a51112069c01186cb01b21ccc15483b103de118c3c0404383360cac5e588d908f615a41b4886b0fc220a414f80ab019a280444486cb0e660ec4231822b004603640214a018656066c11481a70f5e22941728963053e033c31640ef92de08944b4896d17b215a432a878b0eca14b449383a7117e26641958927140215a40774a01833621ac41480ab053e0b9417388a5173a22224fec64f11b11e0632a87810c4126ae2b98acc844b25bc11288f0848f170c4e4868b15d619bc123858f14751ef63c58709011108964b68969044a25442b48963128a2f64354886b1052224449384b90a2a29dc3c589d90f7a120c25188bf18e630fc1868a8114a91ef648182b318260b54190829911120324078422592c625145ec86a912da2dc43de89c9044a249c1868b75117e304c25c843915d6066c4fc498b8cde1d6433949798186124a485c01911cd0bb617685a689f7124424780cb0eb62dca120c24109f50a6e066829a8d37074415b81a90aba2b4a304ca8d0c11057e0af8014848309044b7869b12c5239e2d485ad08aa107a1abc30306b20d5c23844fd80d213f237ec7911322205a34dc69b0219065e29488230ab2065c4ad425d8656097414b429b8536070c37e829884571864310822b04a21b22459c7af06621ebc0e188b3053923761de853e91671ebc0e184f50f92123429f42ad8b220ab43d78667038626ac29f42ad95560ab43e448a98b6a2662445c06d0bae2c123f3c8bf0f7322f445487b90d1e043445b47b99166191c52b47a78cb61e444c88a708c6b078c31a47a58bca319a352c4eb0d49115e22b89308da70ba4369477585ba1f6a35bc0c302351a7e33e87e68c7f19f464c45f78bee21942a946339216328a305c6331536182a1a7c3bf09250d361a6834f08e1029e053815d0029029e053815d024d0d4634b83508c77178c3078c1f16051876363810f035614c229ec69f0a7915de454824111da230415d89c089df15dc41742b58f9a2372073c83901ce2d72016c8ef11d223c45b188f10d1e18ac016861d0f5a13bc15a88e513921dd411d82450c0216b4123841e856b187427588df11e21a3c31586b711d6236c34284a31152192446082b50f7220ec3fc863b02261e2c3c887950eca1c244c886bf011218fc3ba830d0bc217f43018601007227044738b5f034602d42a48c3d0052052408786d107b61aaa30ec8f10d9e00b6315802d0c9223c2016c8f10d1e16c42e188e5048223b431d88c10c3a16f447588db02261e2c3b2852d0f12266c3c889910e9a1e942fd875b025a20ec3fc84a3115206ac47886450c8e239c4708943005a2c542128b350bc21dd23d2c8db0b7a23ac342879996c623c23bac8ef0c7e0c3435b84a30eea16c42e1875b00c2050447288eb1152236c41d87f90c7a192432288ed12f225d434289870bf627043c587650a5a0e7461f849511bd1dd631f866f140a13c4375c23b10911ade2f6885109e21eb43d3863e8d130ebc28a463b8aaa15a42ac856f11d6239c46e869f0b7a28620a6c0bd02991876160862b11b5177614084750b2a18ec2e8c5bd0b9a17543d085dd0f49171e50085cd0f0e2afc33a85c5837e1eb22ddc5b5035626622c3c4ff11c1159e297852d034622ea2abc8cd0ad2234a257c4cb16ad06e658884eb01962b743e481010372030a254cc6b18ed07c62ac81f08813308463740eb80ba03aa1d6c55716dd0ea6144888a80f312c403c4011897a0042157c4af095109de344827684d7155c522418189d62872092c55716a1031e3298bd880fb031c03e4123824601f206ac12500f902fe05f807c8187030c03e40c1818201f2052c0a500f9027604e807c802f005c06a412b802e04aa093c017024d03d600b80f4802b0054093408b87d2135c24f40639312195c2b2889e80230ea428a40058b860014007c64712dd00162e185bb12ce2a844b589590abe197c2d88935000a221c25a8af101161a045fe896f0302060c46b82c501ba018c492865b0f161e443c489d90e121d3450b8a9712261adc4fe801111461bac2c78bfd0d02259c2af845b08d61874007826b0b0e0abc1868ac71179018e2dd85c30cbe171427680dd17fa) (q (ReplayFast.packedGroup 6 0x20921a1c4a7100a12d43f584b1100212841e18390806320742aa8035006200cc01b83430b1e200454b84b10eae1b5c3a089910f260ffc2a786130ca90d0e2a186530aaa1fbc2ce82cd0786109425084ad096a20343f5849b068614fa212c65b14ce2c2a1c0c55503360e043f98391819a124a1c0c7ef006a00c416681f50df2266c36c864910510d0e32f881885bb0d7c1818305024209943ad87c70b4d0b5e27f892c856f155429c897484cb088c10f80d50242106c03741cd810602141ab836481a716f4350867101a60c6c47641b98b2a2712074c17916922a8a049c3810422084c0f18b5a80a7014c1c8409186361012039c4dd037101c64598495078a0bd414e406385020242029c0531075015e02582ef030a1e744f481610c7e09ec622405380a60cec0388057012620fa02bc06300e61a1c342805681270d2c435409185de2ad203ac31b15f21efc338407398521c9c35c865880a7014c038c86b0c8e212c25684a70962213c4238843033e219c5ba89fe80af213c433884510bd0156091806e80a701d4039807100ae014c02a886b0c8e191442582c701220994433868f01d102462d880630122024c15b82d710a6073442f855f15a2188216bc5b10122024c2ac878110be216c2de8866856f194c340885b10ce16f4086898b0f7e23f20e6c5cd10cd018e031883f058220dc0e682d704cb13fc427406390ce1174031832b0685018e0318831056e09ec16b884f05ba217c3418091012619c433985b1087a1ebc0378847028612e43c085730ad2157c132884310a6215c41b8cc3057620ca15bc2b300ea01cc038805700a6015415b883705760b14419882d06560e340bf87c50fa50b7616e834390660aec15b883685bb018c418886b10ce1a5419587b319890b5e15b8837058220fc433862b10b50ade324886a84cb157c326885684570f3c3ea41f7819a2b140de8b92839b193c42541b184f6302a077c27b03c2302a047c32d0fad02361958bca80c703bc431808d107e0b4c031885f10ce01c4039805500ea014c02b822b058e159404786570d0e213c422883a811f023c41980ef10c621ac038807300aa01d4029805704560b1c2b281cc811f03bc431808d107e0b4c435806310be219c346807100e6015403a805300ae08ac163856514222e04287884f108e195c25c87930ebe30b2046c86b00c6217c433868d01de218c04682b3059a0b5c419882d13720cac3368670811b219c031885f10d61e7c423808f109e03bc43184b900e201cc02a807500a6015c11582c70aca0244046865b0f221aec0fb81d10361023e433806310be21ac3cf884700e201cc02a807500a6015c11582c701de218c2b281ed011a2844324858d106620dc44687cb162e07440d486fb13ca15e4384847d0525018e433886b00e201cc02a807500a6015c11582c701de218c2b2809300c61a3c04789a30f960adc41f82d30d0a21b41328791061a1d3441a8670856f015402b807100e601d402980630c561f4a047c06310d601c4039805500ea014c02b822b058e03bc431856503da20cc166808f0d0a1b2c41f8b1710b61aec02486470f22211c42584a70cb5023e0778863059a018c038807300aa01d4029805704560b1c2b2834309fa20fc0d4858d10a5018e435807100e6015403a805300ae08ac16380ef10c61594427868300c620fc0478833059a26240e6c7910d760adc0d8c649106d023e34880ef10c61a0c038807300aa01d4029805704560b1c2b2809101260cac2128671185a16c4381406381de218c427868300e201cc02a807500a6015c11582c70aca024404682d30686018c0fb808f0e65018e077886305a61834038807300aa01d4029805704560b1c0f686bb0f22018a047c83301de218c169884f0d0601c4039805500ea014c02b822b058e1594048808d012607dc56781cd0336023c0d886e30eee0b7433187290e9a16e441742dd909e023c429807100e6015403a805300ae29b43e9408f81de218c1698683011a023c59082650f260c34373829d052e02ac16e8bcf10590d0e077886305a601c4039805500ea014c02b822b058e1594048808f01262d943c8879509fa1d3435d86bf035220bc15b83790b720d0c37487788e67074441b42b780e201cc02a807500a6015c11582c70122023415b8c928e0f0ed424746cb8d0a1a0c433883f0b1a213a331c30d065631ac41f450f90ce1a1c342884f1422217a212c4b90982131425688471086109441644fd8cae2734567445d8d2221aa22dc787080910965d0884a8723218c14fc63d0481099634281130f1e31aa115c64510d5065e0cb856912d107be4a284b9124d069e13d806e833f13644f9416780de19f43c6414f8b162712077c63d10d501362c189c480931a8c3e0404380da13f2011c4b914ee1e2c4ec8ad90a2a2d64330400792da2f644b485690caa1e2c4ec87650a5225bc1128945133214b40cd839d000e010c22d846308ba245402488bf0656008c07789f109960132077c96d17b225a42b48655044a25bc3c589d90656008c44480b9124d013614b82e5009a103c20b83ed0b3501260cd896d0ad219543c589d910d620a40d48663114a24541ce85690caa1e4c3738791132225144358829124e27c42658aff09261ebc27980ab04f603bc444816f059e192c281810312b60124032879681df) (ReplayFast.packedGroup 6 0x16542c2858f126224b44958683014e052462880ed0be2047408d81cb03c205e406680c311ea200c1c782cb176a26fc2f185e50c860f82053c1b312fa08442ca813f0ca625c440384a1014e24d402582e3091e1ebc12180ef12f1090e093834511c1029e0258189079a029c49a848f09e61ebc12188c5125e172c61d840f07c60e64131847084870b8c0f08c37191223820d9c97d027e194c403804b05c625c425083bf076a01bc1bf80c303c206cc10482370486242c497437f85c6046c37f80ef1189084609f865312e2201c4be84a106fe084209fc653100e25f44b884a1019604fc359421180960b8c234847103ca084403783bf082e10d4247437f8ca6201c4be804b05c625c42508c5101da19342f8811d023624b45ab81cb03c205e4066892b018623d44fa8803076a0b2c1bf841288d3012c171846900de113c1da821103c2231435b4211841e08fc1084469877e11a420b46b385c62a62357c6c500f507163f881c48d57257c34886730f8a04e4476834b0609128e34884a28cdb2d7465487c483b701ec37a81da8cc71e1c52346618f0e2f12321c73b00f517fe1748ba885b70b6c60145af8bfe16ba31ec667182a1d6a31dc6410a7d18de0b582f28c3b0efc57f461392be22dc15d88d08c0f25b44a88bb512b518160e580c7033202722fcc88d1142315c46a40758d220d2c03a45e994d60e042a445d98f9a21ea2e9c3111919151627987af0f0e176433842e785ce0322029c1f7019100c62a28b4f0a65008e01880530045173e02980310c75171e029861c8b0700c402987a48acf014c018856681d7014c075410f80a6043a2bcc03100a61fb22b0c053006222ea084c03100a604222a0c0530c09119e02984668a1f014c01885e889fb00c40298660846b014c11a41f180a600c40f844478062014c223449d8062014c56a449b80a600c4639449980622972242c05316650eb602983ac8813014c204447d80a61b2222ec053156d0bce018805305e510f60298031187d10e601880531605109601880530c0d0fc601880530c6d0fb6029803116290e4601880530bf1073e0298031039d0e360298031165d0e06029848486e700c40298aca82eb00c40ba4351806220f21a7c03100a62a0a176c0310d5d0b9e01886aa84bb00c4029898e80f700c4029807a83ef014c01886d0822300c402986b4820f00c402986cc80ef00c40298076820b014c359405f80a6017a078c0531349032602986c6818f014c4c640c189fe23d2047c9b7085e242a045c32111d1001e0038950808703c402b80c1011e022c18a80428183135c08840438eda023c0c284d7174200bc17380431035022e016805780ae003c0784057865603c45d0835101160b9c519810506560a5c01780f11742015c06384d7006a127c1e783ed07ca03040dd88610dfa195a045c08b005e0b9c12e866706e603c45d0805712c5022e01780f11742015c19582e70cee28cc06484f9086a10e4217808b0c960bb44b1408b89ae0fa420781070115015e19582e700ad03c601782e703ee0d3c1c0832b011e015e348835101e219c40bf8056870307dc65f82e7030a1a5c0168315103d0d3e26f8327819a2f241a7832686e70cac572862c83ef07dc4f843518d422b94078427f912a15d449841f792de023e351832b005e0b9c0c281f6807f135c34c403584fe00fc161808f11962f2446384b905ce00d446985750d060d4432a4035979200fc161808f05ce00d434088d714661fd446c80c9141601ba01ac03f0586231c04788cb09720b9c01a83518f16276424188d7068702ac5194035807e0b0c04788cb118e12e401a427f807e0b0c19588d6806b29dc1b985550aea233401a88d2811f00fc16184e3011e235a0fbca110ce2015e1c682431341010e02189a0807f00bc02b8893007e128425c8897011e228a088c475176d023e0c2802f05ce1a8c047825c807f00bc413805705ce07dc01f8343114628cc055827f0caa1e2c4ec802f022109fe1738297036e00bc572806f113215a4430864b113e174c13f872b13e10d0e01782e7068628cc4514343819200bc01f81f700ae0b9c14b81c700da228c44e862d0c5613e2088c483112500fe017882703ee015c44982e7052e0a640dd81c3015603045a18a4b0b9e227c32a89850aaa226c521803f02222a7a0fbc02f062a223a02bc02f1802223a018c031105100de14085830b8d00d62e78561168500c60188645102900c601888090c8e20a2019c683135500c601a8821104a00c42ac88110ac620042af881d10521a345a64009838200242a0403180ae00c440284a718e900c60188033101a1a0c3438825103a1e7c3fe4033904a00cc40e88450ff100ce41280310d0a1ff402488188063126451b88050066128425884ad10022034610876f0eca20a40188811006e2da41ce89d5104900de2d88b7f104900c6250803116ad00ce019803707e21272018c03100af208401ac63d105100c62aa8499006a00dc0fb87f30686128425884a7095a12d44008805101a1fac018854d13221e4441483910ca6150c40e859b16ca1ff40c2869705de015c31f827b06a100c61a184b50fd6129c40284b1100212840fb87f30b12163c1e1838100610d0e2aa8c7483ef155401a8033006e190c2a186530962129c25684b51002201440687eb068607dc2cd83918302))))) (q (q (q (ReplayFast.packedGroup 6 0x13ba194c06b09ba032c24b84fb07910b6626c87bb026e087c33e80c58e0e0312132cc2311cd078631185d0834f1a9c33f40558442087c132847108322d5402a41838d461e1c3cd83850306069a0c3c3470651020e16c834d0706061c0ac8083056219340f04105852a1242017c02f09be041461943458cae0c9e340867e862703841c04233867e09720d7c1af0c3e1524221825c835f187c30d8233084e03c2000c001016206bc1a88569021e1862173c0e302aa0a9a171c57d174612bc32289f0818b123c24883bf018a01ba170c071091614fa14dc0770e4109fe468827f09ba133c34c427f853e0a6c545829b04fd0b7e34784eb10250a6e46b868f021a2302146c6470d3109fe265869884eb0e8429642638922123c06583c514b5094660c864700fd090e3408b80846321bc43b422983b20cf4152421d8f2a1afc3c4899b067e052c1bb42118d0601742808abd0b6611843c0851104a2140c0b9827500ee1c120facb7515da171463441f185de2a720f4c55904620674515409f813e0a9a0f3c0d50609078e232805f0e9107860c981e883670d6c3dd41798bb2241a0b7c0b5017a0b9a0adc355188905462b287a6826b2d4c30786ac81d303a40a88049993601243e0869d0f3e056c5e187af043e1e0c09a837d0aa228ca0adc7c10b861d6c2e4882b019e02041be800b1572270a074c1b302f2326c024869d0f3e22fc444815101d216c42e1800681d31a7464d896d12b6245456d87930ebe1e444c887410e9a0b3c3cf89690092251423187e10f821a040ad8bc30f5e13cc28085110452087c281816f03c2167445280e91582254400383ab03e203c421c41e1845225b44ad8adb0f2226443c587090eca25a43f08661033606fc6568951000e0f542d984088367326c024879f0363024c4f8417980921a743cf880b012612aa0adc69d0f3e1554074856a81271f0464d84cf0c7a024c3d784f30cd623c410f8bfb080e239c20e864b0c11054664d88f081271f0431e86811936012434e867709222f0c18680ab0126193c2bb40938d3a155407480950ad60bbc01784df012503a62e18c690a720f141de878711ce2bb411c87ae8127012c2aa80490f821a744ba81e70126054420b8631082a0efc1f5847101d205e40f181b117122a620a8c15108060fac3728bbd1425054659f8c7f08a216bc3fb8552827f19a4275814104922cb4037411d8096277a08dc28d0cad03be27a87a081db13cc3d78b750ada3222053c4f30f5e08744854057859a06a44ee8b20808f011c2568b2a808f194c403897112fa128405380ef008e200c02b80cd09260f0c1df80ed1269041602582e914521b4a076c92b019a124c1ce82f5053a25fc0cd889517a615c44f5404781de232449482bb01da24ac02388950ae204fa023c0471252232415d80ed125603bc0d9815b1262261c3c587650ad20e7402580fb020a124408d892d0a6605440cd81cb126a1ebc08e82ef0de506ce055810482b716541ce892911920aec076892b01de03ec08d892d0ab2195c3c587650a66066c082849102a2072c650827d02b5054615d85590cae1e244cd8791132215345da82a50552095c224815115fa1b7c03d40ef81de24a20adc7af1269047647a88c90576261c3c4899b02b61cbc06b8bb918fa0cec08e415b80d206240ad8157023b2ce4470410591920414496811b8c8a24da082c929057603b41df892b0ab204140d981e100de032c24884f51269041649482bb01da24ac2ac8543023a012c1df839d0f8624c41ca8683010a110432b89c10f161e2418687650e1229f44cd8b6b16d2066c2d885b3126a19dc27a848d0f5e21f408d80d70b8e04141c6871b062504761ce892b057615542ca8585126224b43418989138224bc3c5830d0eca2da42d889350cee1ebc1b188e082370c4447a88e102361982023c8c9057624a4076892b092602ac08e804b091e203c0238b23082e113c21a806f08f206cc0f08559125a0f9c31a897883c30aec4e0830d126a24dc2ea872a836724d43cf89f4823b24a444a857103520a4c384878b0cae03be49a868313ea1e7c4984047892602ac49488c9057603b449580fb07e6155407785950b02225449681d10352157434d89bd0df61c4c3b78a8f03ea1b041548a71008e054422486ae81df155424980ab091e24a446482bb01da24ac32989310d06195c4e0878b0e120a4c0d48895126a1ebc07785cb125d03be2c280ee8237087c49740ef861a19443e388e1080e24ba076c3c30926203c0558b570b1e162444a89310d06046a053c65312e2029c49a88e114fe24da053c92912621a0c0538895023a23d4169865312fa25c440381b310061ffc3c5870909420784249880f015603b4077892a83c324a44988683014e225408e88f505a6194c4be8971100e06cc40187ff0f161d9413f839d078629e449541b38942278416f829b019a1f6c5f487fb092605140db83bf00dd04763298971100e25f4250811d064e200a08ec11d1256194c49880a704fe25c4250889512521a0c166813f9642165c3c5411d8ca6201c170892912621a0c053889512e225f425083c30536124c407880301560b3408dc7ff0f161c24077c0ef0f9224d2077c53f03360a4a076c86d0f161c241698653100e25c405580cd09b6200a053c92912fa0fcc329880712e21284171804b0422) (q (ReplayFast.packedGroup 6 0x29601a85a711de16a4110896f014a0d7c2388419083a09942268649010e01cc02a853f020f0a7c19d890112d6235c160896f0c8a19ec4ac825912ce2fac4c48b6d0f12228c4cd81c1054e2fdc06b80bf817e02a2052c29f010e24044b5896f11de192446b82c1006a16a403985a700aa19fc322868112b214fc29c830503361554186803917be22f43c4831f03820a544cd841b11462a140544087853e25bc47780350b4e16a403980550c92235c4ca88bd069625ac33f8645181e1a044ac8967060a157c1868b79007210b4358403592de04cc4b78649053e25ac09d8c9112ce253c2d888ef12de235c0c78087001e02942388137064e041c15982bb058a22f44438c01006a0c544928c4d0ece244a083c29f12d625bc1a2878913361e440a4896f020e19144ac4107853e26443a68369126a25ac3ee80651286041c38f8341054e264c5b681b301ae32fc44388a30f3a244a09bc29f010e029423881490b6204ec46b800f126a063c4b58c91134e259c4a7807311de25bc4808beb050e19141608bdf12b207ac2fd878b0f221e2403281370eca1c243a689911336087c296894300de317c1ce811103ee067421187490de2068c154807903422d3c1f6808906220a0c49241a184e2188427f8464814b16c409d88d7031e3214477408792de191c14f80850b6204ec46b818f12d632444d3894f00e623bc4b780870a5a26a43c8834505660b0415d8901117a265418a8127014a0a62043c29f0b6204ec46b818f12d632444b3894f11de25bc043899913521e441a282c105760b1448088bd110e300402181a0810f16c409d88d7031e25bc0438cbf0d2e19fa043c29f126a110404385b10276235c0c7896b1922269c4b3894f00e623bc4b7890117d60a1c1608bdf0f221e243a6899b10ba19144ac81eb033a068c03c8913026e087c2d1806f086e2b7c14f896b11de0b6422c822b1249068e14f87911322066c49a894f12d61f7407180dd110e0a8c4df824d07ba0f6418983f10346228c45e804b05d208220c7c29f12d632444b3894f00e623bc4b7833b06ba0d7c1a5847112022fac22082c117be17ec07787910f12063c3a6899b10ba0a9c007893501c6067403b850f0dee131c0ee41a183f624920cec29f12d62db445182c117be1e244cd82a701ae17ec3ca86bf033a1e443a6885d0f161d9429680ef0fba264c21280e30366221c1c783a7074a07dc489892507da1bc40618b4f0e5e0c445be413b853e253c2d8896b0fba23bc4b785c102761a0432389350c92235c32289590ab206844808bf905821d7419d835d06be11c422081b312261a7c4928c4d0cb61e2c3c4876513362da41d3848483671564258865b0f161e243b2899b16d20e8424241a18696303a09dc96f0c9225bc322894f034204ea0d3c5e702221dfa0d0c8ef12de0cec3ae815f85fe191c59e413b853e25ac4ac855911ae1e1409685b10fba23bc4b78b6d1146057c48082c117be03bc3c587890f2a07640eb876513361afc297852d054e067409d835d06be11c42208647126a038c07083ea827725bc3ae813a82bf1a541a583190502069c5cc830481df0b044ce8bde80e70a7c4b588ef12de006411181b3136a2a9c3dd886911ae1134218833b0696240416080ef0f520c341f38761063e04f445e807302be253c32289590ab22f7c01c87890336266c510819882bf23bc4b78133154d03be477896f0f7626d400c822310d22a9c07781338c8a0012077c44d12de23bc0af81390266269c077896f0277191c65f40ef8d26148a039c29f0d02148c5fc405793fa0a7c4b7807312d221143cf8c191206222412082c10276254413c88bf055a1e2c38480ef0156032c02b829305221e84452819b061a19dc3d7824b12c503be4b7807312d2222457d80ef03410ab614f8c190482195c2ac83cd12b506864b7888915f61ebc0d0836312c509e614f813b12a221143cf8c1904822eb45d3832107560e7413c882317a2066c4f5413b908a04ec103c321055904ee14f8241108a25142e68b0f122a13043cf890305820a8460c88bf0cb21e2c384811901562bd41e94119853e1734587879f108a133c57d81a109e613d41de80ed188602a406a813b0232045c17b82070ed501ce14f888912de0904306864f082e22fc5ed83fd12a201cc20243d38156032c3e48677091a288c29c40738b221a04178807309d602ac065855513821f241e94417853e30043aa822487fb0a7c45f82410ad21834444896f07fa13ac202c2250126258a1fec4cf04822bec24780ab01960ff434089c113b6258a201c65f04c9089e0b88636832b065411343eb8ac20972183c8910cd61ebc10f830687cf088c030808e804f138401343e38272005219cc145067109de44a890704ee24c21eac31f135d0906120896c879b1964325804684970c8c10f824a818b1ebc062436583362baa1abca8d0b5a16a41b2845506ad09f616587e8849709f412543c983521c5c02b828f0262043a038c49500e20f1429b8c2483f315d40fc43ab819a25fa1ccc9b30b4d0e562f6868d0b7a1cac5ba832513661eda0d7c47d035d0e363488545070b1a444e5437f89be03121bec32b080903b627a80ec86b71a1416587bd0cad0d5610f87ac869b066c0de89990f5a16c455542df8a7e0e74517408b96fe27fc16f808a868f09cc55d81a9099a) (ReplayFast.packedGroup 6 0x11a01cc78b0f221d944c8852f0a96066c302403191de25bc01a84e106be00042d083030616192446b80f70bda14a44d3824900de055c2cf80e10c8e038a000c8ef12de00d4270835f000229940f3800112de00d407088ef09c20d7c181821f0b4a0212000c29f12de00d42f685fd0a520384039859b03da25644b589670abe23bc27081490bc21f74186810b035a000406b8159177602642d2838f020e195c5da878903ae07644cd82a700620da45bc83150682108c45e871d00720bb2018c29f12de00d42fe85ed11de13840ac8bbb0b4a087c294859900620c7c19c803511de25bc323867908162b7a018c09901c20292000c29f01c201cc08581ad12de00d42f685fd0a5216641f9895912d6259c2af84e1029217843ee88ef0c8e24d4050890117d6044c5da89d10f161e440ec83df0e9a26442f481f7000222f418f842309fe00c2000c29f0de2042c4b780350bda259c4b581130f221d343c58709035a17f44ac85e1176a076418685290b3607b42cc855f09c205243ee88ef15d209f44e0813300020bfa050c29f12de191c49a8035021606b418685ed0bfa14a42cd81ed0b32259c4ac84e1029217844b587dd11de0da45bc8315062e108c45e80f300722efc3ce819f110e1d4449240398abe195c5da89c100721e440ec80b103561d344c881ae80631d940ec81d7017e0c4c1ef83dd022207dc39a87490de2119430c822f021e00c41d880b3014104ce0558b25016a221c492817b0e5d042e4b788ef02ee03de14f80f712d5038614f896f12d623bc070810b053e25bc01a85fd12b225ac2f689670abe17841e7897713221e4407088ef09c2195c5df8bfd0c8e2de40be807881c30a7c4b788ef006a13841af85fd12b225ac2f689670abe17841e7897713221e441818305043e04840ab806f0c92235c070864700f1038614f896b05660b0415d82c5120222f444383870d2e2f243408b6080e725bc477803509c20d7c03980e114ca079a070c29f11de25bc4b580e10217192446b80f785820aec48083151179038614f807311de25bc01a85fd12b2180427085e112d606b407b80d50242055c4db82650e5a01b4215800f126a03cc03c80e1171a103420884a102a23164451878b0096028444380af197e136449240f791de25bc01a84e106be305c59c809d0c8e03ce14f896f006a17f44ac896b0bda259c2af84e1029217843ee8935017e26443c8865b0cae021c5f18c4d096a2ff431f888681330a7c477896f006a17f44ac896b0bda259c2af84e1029217843ee8bbb02ba088c04c809d169203cc0d68887126a12d462c8791132202fe09285e880e725bc47780730b5a2fec0428301013206b405f815f053e25ac4b780350bfa25642f085ed12ce23bc270807302b2041c3e788a30c06006415081eb0a5203dc3918133063e1e8c3bd820b041a042c5e34133853e25bc477803509c205644b585ed020e0e6c14f896f006a17f44ac896b0bda259c2af84e1073a080c21983b90bbe2494250851481ef2de434b80f6820f0a7c3408bbf17fa2de407bc3cb073502fe14f896f11de00d4270835f0bda25ac3238163027a01bc05f8bbf02fa2ff205fc29f12de00d42fe895912d617b44b3855f0bc2195c3c88991017e25da04cc96f11de05dc14f809912d5021614f896f006a23bc270835f12d60c1409081570c8e01bc32488d701c60acc1608901010a0e1a071c96f006a17f44ac8079017f2e34052c3b3073501e614f893512de00d42fe895912d617b44b3855f0bc225dc4c8879109fe196c0438b2b09423134274852080e725bc01a88ef09c20d7c2d28303053e106c01a80190a5225bc2fe895912d617b44b3855f09c2052430185e111de0c345bc831f12022fac39188bd16b60b2c5b28bb50f161e443ca81cb0e12264435f828f005625dc0148bff0352191c49a8b8d07be1dec15081da80ab16a402a85a6806b0a7c4b788ef0c92235c01a807312d616a42d3805500f2026616082bb1202265445e4079814a25bc323867f00f22404042c697197d01e64b78647197e0a7c4b780a50c8a2564042894f0c8e19fc0438789133623bc32488d704521a0401a85a900e6169c02a8305061a08741b489350f22264450b87950d7e02fc3a6878b13b21d944b58559044207ac10a87dd0d26259c04c80e300f20aa448981d705b224946268a750faa0e041ee8547090602cc075844681c70a7c3ca896b129e156449a87dd01c2068c15189bf03220e0205fc29f12d6156434087dd12de0a9415381d901c603842f484ff16561a4c34b89671202178c254819c814b0a7c01a85a911de01cc2d38055044225bc32488d7010a253c4b5833b06be0d2c2388901083a113420c82c104ca191c322867b126a25642ac80a50e321e545ef865b17f2128462684ed0a390296153899301ae02fc4434087853e1a044b5896f130e19644b3869317c502164b78647053e021c480896b12de23bc32488d7058200d42d480730b4e015410f8935014a0e743968397085a021413281070cfe19141828681132e25640a080a901ae03dc03c891306fe04ca083c29f006a169c052842d11de0e5c132872d089a11041ce8935010e24044b5896f0c92235c16085a900e601543ee833b0c8a19ec083895904b214ec4b38beb13122db43c587891146266c2c78425171a0e4a099c4d31249))) (q (ReplayFast.packedGroup 6 0x21c40dd804b037e0acc00b82810b2a018c34a815b08da084c4f6863910ca064c4e2838b0b9a320a00bc001037e0354438803f1172005c4658289037600f4110822b0132047c463409981aa13fc04c8645119d00f60bf82510b1e00f201fc0d5002e232c14481bb037e00fc055800102c2085425c848313b21e2c53b8555045609441c281430079058600081bf023f326c0ed403f802e06ec159803f1531005e0dd804b01aa06fc159818509c6058408f801708de060c46c8697057e0e1c13d814116f20cda0b0c87109c6082c4388525037d005e27182b30376012c0df8185023e058400b81bf08d6059200bc4e30096147c20a840f028612342c78017147105860dd804b09c60acc0df8185146a05844f483e902cb0d4c105409990e2026426b81bb00960fcc3da88a714ee12e43c587910f261d944ec89910ebe09ac0b28511088a118424180bd051615e402f89f70c1e1cf41d383e10a91059653b878b13b212e443882b302ca27ec08f42898a1a057c3dc8683187107ee14482cd03f50b161de853884c315fc63d4195861209840ca426f89be1e320b5c3210ee9014e0b8816b00a5044e1908aa4822323ec343893c81672104497406582261e444c886850ab2298c25c8515074e140c1f082270e7a1cdc0598111021e0192113c3e10e721cf417681d50221011629c853f0b1e1fc200fc46309821a14589861f04de007c1eb850300f61b14288822702e62c04022401f88c61a141178b1309820ffc1fd8b01003d0afe159876910e10af64c080d5057a04ca15bc61b084e187a02dc1bf0c92240a02cc05b00b105de0078176853f003c14f413f827e2dfa152c57306b50156553805484cb1a4413240eb80d229ca02cc05901d505de0bb8c4a8547126c387429f8276312209fc13f13fd05461618150852b1f442b34031897a00c20b3c4d902cd01c64598070850b1564515416f80da1982010c02102dd07361a481cc84f31a8c196403b8b0a00ea012c02509f909c6036831c84cb0cac50542598d461772128c58f17550936512810a849713cc30e424987e618ca0cbc197048108ae2ab80d4844b3294090409991620262111cc5301e5029645680a4844322d40304215915e021a105cbdb04810826609824084072e1c07941fb949e04ca0f3c1fb0596079c0df41fb8cca193c0df41e78c9e2b9a0eec29f04a1076e14f8612837f0a7c43941bb853e17e204ac29f012906ce14f8606835f0a7c35541ad853e30320d4c29f0449001e14f800683470a7c5cd41a1853e0ada0cfc29f0ad5067614f84b283230a7c47e418f853e24220bec29f183105ee14f8bdc82ef0a7c4b9415f853e2f620aec29f1479056614f84aa82af0a7c5e14149853e202a09dc29f100d04de14f82fc82670a7c4504121853e2502085c29f0fb1041e14f88fe81ef0a7c35440f3853e257a071c29f05f1038614f82fa81ab0a7c46a40bf853e2592058c29f12d5029614f891081430a7c2734099853e24ca047c29f12e1021e14f8922810b0a7c442407f853e167203cc29f12ad01ce14f859880c30a7c4a64039853e25d201ac0010bda1a342de872b006a0e643c340358d1a214401a83950bda05143758334806b16f434685ed0ce20e6417a40318ade2b5a007c29f1186235415f88fe800b0a7c03f400192c225bc324829f001e25bc01a85fd11de13841af8001129e00142f6896712b2180c2f0896b11ae00e40188305060604840ab821f00de0eec29f81c111460a143e7868107122ff2018c29f11ae003c4b780350bfa00044a7895912d617b44b3855f117a0aec018839d076e0ef448985f3124900c646b896f006a17f4000894f000a191c29f88bd001e00644b7803511de13841af81c5033600044a781bf053e25ac15d800f006a25bc000894f0bfa25642f689670abe00c432d84a1189a011c33e8adc80630a7c49a896b057625bc01a85fd09c200044a7800512b217b44b3855f029217843ee878b0f221c244c882930a9200c45c680b50d86249201cc8ef11ae03dc01c829f061a003c477803512de00044a785fd12b225ac2f689670abe17843238061076e0ef41dd8b8d189a2de45f589d280c30a7c4b78647126a22f40078019006a17f447784e106be00044a7800512b225ac2f689670abe178429f8539033607142c7828f12261c2c4c88a0e80730a7c00788ef006a25bc000894f0bfa25644b585ed12ce157c2f08315063e24045f583bb08362bdc4e840318a96152453581d90701003e14f88ef12de00d4270835f001e305c04e83050bfa25644b585ed12ce157c0a485e10fba191c324893511ae03dc01880d71692221c25a865b0f221e244c8899b0a9229ac593838080630a7c477896f006a13841af800f060a192446b80f70c8e0c3460b85fd0002253c002895912d617b44b3855f02c602a409e80ab006222f44ca807d052a2fac4928c4d05bd00c614f828913821c340be8bbe801f0a7c477896f006a17f4270835f0002253c00285ed0c0225ac090815701aa100c1118a65011e26dc186872d0856191c32486790a7e235c291819b037603dc5df8be313f222f2000c29f0a5225bc01a85fd12b225ac2f689670abe23bc270835f029217843ee80010b6216844d3830306160184124815700de192421b88d701ee00c4007893501e601e400183df0072196c04384a10a4e) (q (ReplayFast.packedGroup 6 0xbc03e80cd0eea137c038829d0756066c55c8085174a27fc05484f509260e743238513012a011c32e87910d760b7418481891772045c4fb8041129622645eb81f8815301f40668a6f00a1021603e802f019a1dd407380c109d61ebc27a84f3010a03da03ec07d0c9202a4275807d014f193c4f8407d815222cc3d7815b005e02a427588b30f5e045403580ab00fa2e9432280a70c8e00e409d865d0f261b9c14f40a785ba1384203407d805e02a40738667014e01f4244848d015622cc2758051022a01ac07b80f507ca25440cb8103008218bc20941038cae1e4c3738945120622240b98bce8153030432480c113fe00bc31680cf0cee16f42d88aed022a01ac0918495073a0a74322819b007202a447240c1805e18b406786770b7a039c02880f709b22c42054ca310a6100be028811512c62e9405489ff0182033426f802f154a066c249839d0c8e025402389f7129103064b186490182258c0548ba500a2041433b8495077e056c2ed40c192c6191c4b1864912c627fc08a80a90d322e940358645015604ec01c865d0f261b9c59580c111020abc49740a18676270c478409d843632240e6801480a3044c05084eb0c8e144c08987af020602840b5811500d622cc5d2819f09d6172c32381590cba1e244cd87910e9a03340b080510eea03ec05384f505ba1e0c10b8271031211c419d8bb9024e110408b809d04fe2cac57384ff0a060d3c13b4103814219240818113116604160ad87ae82070284324864702b9028608987af02d6039c27984f509d603dc05080cd0eea02164788783043e09c40e68629024e107c04240a182d6044c08280a10c9e044c082810311e102863d785cb116613ac0508493160e2fec380829c820b044c12f864f022605ac12f87af0b96029c03e838f015613ac459811500d6192c063894481eb13ac3d784f501ce03dc0bb818d1166041407a83610256058a0bbc5ef0f6e212420e821908e105ae4b18647022613ac059415d822a01ac08988b3174a067c27581490cba1e4c3af804f02ba23ac47184ff02f22b9a0aecba5116613d43d780ed042e154403e864502ba01cc0f5820d046e0c244e1835f024d056e14e81b702b5040e45984f30f5e03b40b540c7829219643c986e70f561d7c2818501122a240c4a8888911b2256c0b984c301fe040c06c83f7018e26fa0adc15b053905ae5f0815b837a06b2089c11302ee05ac0bb89ff175a063c0898aed0cee16c42de819f022a01ac0bb89ff175a056432e878b0eca0e74322815b15522da416b416b93fe18b4067864702d505de0898aed0cee039c2de80f70eaa18b406782f10b6204540358495073a067c0ce865d0f161d9429689508227258c32488e912c6191c4b186770b622e94054819f13fe045403581590cba1e444c881770756044c322819b1456114a0bbc19f02b219743c986e70f161d942d8816b015605dc39f818e82d70284248416792a226c44ad415b927226c449d414785ea0c842eb83c50c76125208ac0f301ce04543478240822b045407980e701ee04de090812989fe2152091c32115560b7431685cb0b920f540c580cf026e051c5f081b502460bac24a8647076a028208acba5048104162de80a701ce19ac3d78c2b02ba15440d640a99166268c0388207019e1f246128677078a18ea035c15b0c9201ac08a864f02b502162f785aa80d702140548231032613cc082806b02b60c8420086730f4203da08ac0850152041457382d510e902a60c984f3020a01ac0ad82b3122e03340b5877502ce06d424a83b9118a02a40e4811503fe0ac45f3812882cf02140b38ba50307240c16988a482cf056c0828649035104160c9815b09d606ec1908105122e033426e8497085a10ec380801b12c504160dd8321142213ac0c9806d00d6060c042823102ce07640cd8641038204140df8495033e128416a839d13ee23e20ecc19300d601b4159815b010a08c40b381bb142219340ec85d705c204020ecc04f00e605fc10781e50e4506fe0428a111106064c035806d0462059c43c857303760c842758183033619040e08105092a21fc250839d13ed06ee275819300d6056c3ba862d0405064e042815b05660bd43ba8299052e033c03781bd0461060e0ad81830c92068a0c1ca1102c904ce50881a2810b056c042816b0f310216083815b05660214168813302da060c17a806f019e0a620c1c06b0306056c083808505a204cc0b687af0c5a03ca0c1c3210f3105fe0278073042505b619882da82b7003c0a187551482056a0b2c2430321058619885fe82b7001457382c10d31050e15e8983020d047e2f189ce8237090445287f10fca2c4a084c16d05e502c636a8261078a1ebc3c38676814b14e429f85550336046a051c64912c50266281825c80c70cf4119404b8bb601bc3d78491028219da00bc20b009606fc03a80170f31012e00b80b0807b29ac2a5854903b2042201dc03b037100ce14087a10d4200ca00bc03d002d00fe53b84b9149500f615d87e680670cbc0f8401784160a340df80170b1a000200bc20b01aa00fc45c803d002e029411081bf11ae1a4402588cb00661e2c4ec84b7118e20e40ed404b837e235c34880d5007a21c41598185070e0d2c460403f91b200d40ed403d837e000418d88c0802f005c105403b80c616541408267014617d401d401781aa) (ReplayFast.packedGroup 6 0x23ac34288da8053006400181a30a7a05f200cc003003204440ee4019803200a40018681005e13ac4ff84e509b204fc24b83c303be1a9419a8475027a149a014c003034606040be401980061a0400c859111d100660798003022200ac01480190006191c01787b900b600e404a8649033a196c3c48a1711f61a1422b40298c8a0066001817d0056068a001c0290032000c09b40298482000e0018029009600f2001c003005e00a400c81e700ae00a401e806389fe191c49740578b221ee402087af0cf2101a020c5c30cee0c345ba83c5092a02ac052403d80322caa014c90311e2000c01485cd161e0104014860d00c600bc00c81e70006019c4d680690f221e243c9899113361b9c3f0891512b6015c260856302e6140432788d9045201ac01e833f01b631f201ec0770efa00f2035c0ad01b203fa034c5cd0cb2195c25081490aaa01c416280ed0c9e030c08c406780322512031c02911e2000c2bd85cd058a1bb458d82e3005e19345ba86770f5e03b4130823f0472192c0e281cd07de18a42fb4041805e22fa001c0190082000c027cb2b0097191c2c3401f8982007c2f284630096047c02740038082191c0014053824a1c54114404f80a61442001c019000a0064023802f03ce19643c88991009e010453f87b915ce24fc59584ff0a061404495892f0c8a24b400181250c922322001c5690cb21e2c38487650b761f0c3ca86bf0f261d7c3c889910e9a0fcc0fb825d00f61cc41e4873b001a28ac5b4819b01f215244df85e1039606640318003074a0a540298311193e1442031c56907e611ec1d8821110f6137c20380c4801b1e5435f87930ebe043c2d985cf0ba605c4188800d0c4d013e00c8005005e00640f3804114fe067c32b878b0e12289c59587930ebe1e443a0874d0eca05643dc8ae7127e13fc2818aa9120e09f4231851102e21914496801f0b0603c4025c5b314b10106478804b003206a4020824b16ea013c3d78963043e101c0e685ee809f090400c89450082015c262804b04962dd457f8677073a16c43258166809723c4020802f003222fc10480570c9e09044a284c5122a240c54485010f12266c3c58709035218344a887e111b209f4325895b0452286c2628a890f161d9407d850304ba1b7407885b7016e031c1248274808300644f840298352006600c8649009e00a43278018805300bc01488f109d6136424783b5077e2c442108b750082022c06580c3013a012a020c48f077e018c577806880530904478802909d6010426e80708083006401484eb005e258c2e18aed06462dd419283c50202019c24a402980521374275802f0e4a123c065804112c61d6c316833504760212020c4eb005213742478b070e4a077c4b1863d09f601ca014c8f1005e006415084eb0c9a010433b830d16ea108c0144067912213ac28d851900cd00a60cf85bf0f161d9450387950d7e1e444c88903041225a449b895b00a2142c014829b00d5019e33b832516ea2bbc2458b0d00ce10fc20c847106b2058a020c96300321934017819d09d616c43ac804115de12541ce8166808316c40cf85bf0c9a22fc3c886bb0e9a1e2c3b280670f520c141438c83111225a415582cf02fe240c48a804112a1016e165805a80d725a403588888033013c00c84eb0d9e27fc03e80f30eb21e6203ec4eb00321b3c4ff807d0eb200b204ac4dd0d1e13ac36784e5165a176a03ec01909d61a3c03e8b7111d101f600c89ff061a00bc3dc84eb0d9e139400b85db08760a0a00cc07d0302090403e8019005e005c45f896308421374275808b09ba13ac017872504de123c05580cb00de0ed4316824501860c3442c89c10aaa00e408e809481172244137863d16ed01f6027807d0481021658385ac80fb006426e802f002e13ac4b1808515da0c3445f891512d215cc03e408592c600640178017033e22fc47884dd09d60ca4316830d00fb2704055849080e726dc0614071891e098c1e2853516ed01a65ba804b168219da00cc9630032136401784eb11e21244031caef00c6050419180d10189018e31687a900d2031200cc019009f14f4015c84511d1006612084eb12c600ac17884c9091e006457685c315ba0f140a0806f0476239a00cc0ab009e00bc071819f17aa1e2c3c887650e9a1aec00c830d028203445ad864b00e6096c1d487e68033067c017848f009e038c00b86770b621d2c00c8c830c9601cc12d87e71206254448a896900830d1c452402b92c600bc00b84eb033a19643c587890f261c244cd8a170dce1eac0208aed061a22fc4818889122a236449b89bb164a037402882a907a2018c01582ec808300bc00b819d0cb21e4c37387ab0f12266c3c58765008222fc4818951111225a446c893711e226ec2dd850b00a2037419e8b7503ee0b2421180c8808300bc4b184eb0c5a19dc09685b1033e005c0ce86590f12285c4cd87910e9a1e2c3b288bf12062544444891512d2236449b89bb0b762abc2858051067a0fb4287845f166900be0178165011600bc0998164805f00bc19082f509e601045d688e100821d5458c406b92060dd41bb8169021101462848936808300bc17a832100a201041258512808300bc19088db005e0c840208ba500d6045417a84f3028e0144475887511c605240cf865d0f261d7c15a405181160106017832111e100be08a806b00a2)))) (q (q (ReplayFast.packedGroup 6 0xd40c8832100d600543c587930eca27643af84830156002c14c819b0566017434c803913ce29d4018806d05ae13fc49885010b6a01942e789d080db00e4297406b804e2caa02ec645001101660138003147e01463238008808b0114025c6490011011600480450d1a23a4007cb830642003c3d08bf302720652022c949004e0644004800312ba15a432a878b0f2a1d944ec86bf165623a419088fb123e2344111850314ea00fc05585010016066c0ca8a55115216c4555800f027213dc036804512fe22040fe80b918f21f4a022c1c715720f8c1af89c2804f00243478027007b19b42788b5c804f0024010ca110d1e006e19988e900361a3c19086730f5a08f457189c306120d7c559401d89fe193c49b40098012029c1208045002e258c00e80270012000c4818927128a23640f788bf145a1e2c4ec870908fe0e745758af3033616242c58ae900420c3401e40458482009c4b1801d141a050c2de860d0012000c4818927128a23640f788a5145a1e2c3c889d90d76264423f8503073a2bac54a8af30336256c2aa858903a224544f281f307ea09b4017854e803b009c4b180090006007412080170c1a05f43f08903124e25144a881ef117e0ab453181970f1602f405a82a30a2a0e4418783af08ba28aa00ec24111e2009c4b183210c1a00240be80030fc2240c493894512a223640f789ad0a02140c0cb82c106ce145453480310c961e4c3ca83af0156256c3af86bf00160a6400e819b050a11740f48a49014205cc55c82e9111100f631289c8805f112c0d3401d82e204c400e837b06ee1d1412781f6804f00240d440258b8619bc4e481450b52169c11d89b300dd00862e185a90b4e1fc41e38aea803309343d8401594ee0d9c115400f864219c2004c8f1108a23c400480210032258c2e18025009600bc602800f0c9e009a007c045001e01c4576400f96ea0c941e0888b002a305a004c0190042003c01e82410412060c2c78bf1038231840a08a910f92002201ec24111e2068c0018927126e0db43c8874d0f161c244ec84a712d2240c010852900320fcc28689630b86009401e895b005e22fc2af85090bc201144528273012e2c4c15b84650e8e1b740d285b8808b170c2c78a0903e9003e0108019008a005c00786db0285011612088f10042258c2e1852900320fcc0d1850d0006012c012895b1206249c4b4893711b222fc2af8989094e1e2c3c8878913b21c243a6899b01120b9c114850903ee1d143b9802f0bc2126402885b908ca08ba017c5c3080e16a43d68045190e2bb2012c0210b86012c00c857d195631a41e08b7503ea1fc41ab40218482240c017864f00420b0446c4021920623c4017864f12a201ac4ad802f0006249c3f0801900ba068c32b878913361e444c8874d0f161c243b2896909a20fcc28688d9024a00940d9854914e201641e788a500e622fc044802100520cfc15380d7093d008632b879113221524535874d0f161c244ec894307b616cc01082930a56121a039c003124e27643b28321069a002c14b80ab05d2222425f8482804b254400c8963005e01740d180030cae1e444c8896900d6256c46c8125124e1f843ca86bf0f12266c3a6878b0e121d941f9850d0bc601cc014833f0296087407782a706f208b40eb80df0c2200945b440738006249c09680890eb6012c45f406b8c9600ba02ec64b007100be01788f0805307dc033805d005100be481824112c600bc104818305aa0b04190888911b230445d881bd0f5900be00181a30032258c481896912a201ac49b82410006068c4b48569124e129c32a87910e9a1e2c4ec89030fc200641f9850d0a1629d40398509005d01ce0018927048204b43ad8aad009602f445f406b848215a449b8927094e19543ca86bf0f121e443a6878b13b21f841f9850d089601ac46c864d12b6179453a850b03ee0a6c097802880d7266c38489d9048215a425387e10a1a01ac4ad85e50d120b9c0fb8029025a0534097875b117e0cec55580718f061eb2035c5430a1601a612b850e80cf09740fb80f1021e0ebc3a14051885211fa014c7450051006600c824080970c84555835506ad00660d18003124e25a448a8573097a145400c89630096170c0018927034625a448a809b0f161c24481839d15d614e40cd864b00fe2b0c0e087ad117e2bb41868ae913f900660018927034625a448a871100a20cec0018927126e24540d1896901361e2450b8963009600644ad8a9701ae170c3c889910fc20e741cf8aeb0a7201fc10282010562150446c40518006249c0d18969122a01441ce871080a324dc0018927034625a448a809b0f1627642b987910e82258c025801912b60f642528789142e2a5c0a985c30f2a1afc48187e115d614e403f81c1158622fc10487ad054a2bb4186837500a20bca00cc003124e245400c87110006249c48a809b02aa150c2e187910d761d342b98903073a2bac36a819b03062294028827303e607e412983f90a1e187a00cc8f10006249c48a809b0f2a1afc3c886bb0e9a1e2c4ec87110b86000c49384bd12060e7457586d50336060c4528273156207e418683f915da006408d40578ab60f6409a404b8346245400189510062249a01ec019155500be24c82f30b6a078c30f4029821e1194179862080331eb424181c3121d000e00186810032224401480350f32) (q (ReplayFast.packedGroup 6 0x1fc4f28043111203f41544011801a000c0038a5f11e100360018007001225144b4815f12a215a40068c710156004401f89268023000c0468c7106561dd406789630eb618b43d7816d047208fc4558082801b002400981ef124e254446c800d114a0b0c0af8b210f22264435d878b13b21d944b48569000e25143f08003096e00fc53a89150a2a140402183a7111202e4057801112b6140c0e74013800e23c4001804912c50036003800305ca25a44a88569001225140af800d124e0d0c01f400d800e00244a280030022258c27f80e9001a24da008c4ff0c9624da003c009128a00744b18017000e25a4004815f0006170c00888a511e21ffc0ab878b13b2005449381ef08fe0e7457580130fe210bc45584f9030e1d4a00ac009003e0052008c01501f6001c2e188bf11b2005c004894502be000c1b48011124e07bc32c87930ebe1e244cd879113221e2c4ec89690fc22d64531847f016a1404281839d0daa14e44ad81a10b1e2454231839f09fe144401181d502e9005600385c3002e236445f8009128a057c0018889098a2b843c589d90e120054493801111e2038418d80410f5e13cc10f80eb1156061c20f830711ba287c11f8382800f00244a2801d000d009e2b48a770a0a1e2c3b2826b13b229d4636879113222b6428a83a70a0e1022003c96312a2009c003401f928a007c001402792d215a445f800902be05ec3c5870913b21d9400b89450fc2000c1b48027124e07bc5ac803f016a14541c88466804f000c00481b0803f024c4d64007911225a44a88569117e00240af817b0f261d7c3c8874d0f161c244ec801711b2251427f84bb126e249c00388a5003e132c325855d12b5007e001864b01d1001e0048945098a25a44a885690fc207b4108800711e216c40018369063608d433b819b0f5e087c0b7401b80060c343c3828f07820d9200ac0bb0572066c2408aea8023170c00186c3016203a2006c00304960202005c62b00050026001862b12c5000e00a800b0006009c004400b801a002c0948008801b002c00481210d1e003435e87988017002c004803500c6002c004800d006a1a34008893c8017002400d800b003d008e1768018803f13fc32388f480170024324800b00121ee402d801b0a1a064432c878b13b2008c23f839d0f261d7c28184bb0e122d64513878913361e444c8805d001a007c2e18aeb0342066c147830f005200b401784ff0c8e2322017c501061e298c05a850304520d441b984ff0a2229ac1b5834e805b1964280878b13b211fc53180b509761e244cd87910e9a233c27f806900322c0407840298012002c3dc805b003614340c886590f161c2400689d9004611fc1ce805d144e007c575819b051e0c3c2e181a114c602d42818b590f12266c3c8899111a62554114802f14d6140424e401f8cb21e2c4ec847f14c602d43c9875f0a0612ec5ac87950d7e1e244cd87910e9a257428089530abe2344114801f06a21f4c27f8511160210a41a7836f0f01008e0018009003613fc526401b802a2caa00cc6e104ba0394593401580121a3c00680118d7a00b2006c0090006006c013800d0012004401a80f280230024001800b0f72003408380610036048400880bf0c9201e4043810b01aa005c02980150a0614040fb80190192019c3a78a74803309ac4eb80308023006c0068010802b02f4188870e8023192c002400d80121924005801b0012000c0148027006a06440f387b90cb200643c587910f121e544ec874d1322266c35f8645007200345ac801511f224e4466894b128e140c28082291592007c3e58373074600440eb84ff044e153200fc30f14a227e200ac1910cb21e2c4ec800d16b200e43848a75002a23dc531847f0af210f411a40158cb21e2c4ec8a7516b200e43c889910e122cac13e8a630a06017c564847f004610f43bc83a7145616dc2808409058e233c19e81d301dd003601c81910cb21e4c3af879113221d043a6878b0e121d9448c88f3118e246c48e89210062007c00686590f12266c11487950d7e1e4c3af878b0eca05c427f85d3062214441bd8501067e185430b807b13a22da439d80f8801b19643c4899b04521e2c38480310f261d7c3b285010a0600540fb8351001a14443c0829506de0dc404f82908053006c00486470165006e004801b008a00a43cc4045803603ca018c1ab061e2ba200dc0090c920024015801b0012000c3238ca68037002400d802b805a00a6347810c80370024323805d001600243dc850d000600ac02d80390cb61e2c3c8876513b21d343a08991140e247c5ac895d11a22524497895300ae142c092850911f61a14014400b8012191c00540158a020262005c00b000a002c004801b01e5002e00480150036000c00580278c8e023a00dc68f00790056028800b0012000c047868f1422268c00d400b801219240048647001200544d185130012005400585c30c8a268c01a819106420b744bd8a6d09c219640e080550f1227bc4cd833b165613fc34c892d0d822252005c009002a268c08888e900620174013801500120c84549897b14c61964055879100161aec0cd81c112a62574468889d0abe07440f9827311f500c6004801513462caa013c003123d00560258015004e013c0044015804e002400a89390c8e2aa200ac0090c8e009c57380090c8e01640138009008a) (ReplayFast.packedGroup 4 0x145c331401d917e24544938c5d11121d8c4ad401b8026006c32289628037000c35085eb0b7a013200cc32b035e090200ac241005603ca009c64700230904003c003000e1a4400480110b1a00f401040118006001c00482650ee2004427c8139132a23a400480030946001a004c003000e1a44009858d0012007400a80470c92006444f895511a605444ae85e10049006600387b90006004c2c68009003a07ec00a804700321e2c3848b2b0b26001c3dc801d03f6002400980030d222724345801b00fd007600180130b1a005449f80070026000c2c68649002a011c00b800900321e2c3848b2b0b26005c001838d0f721a444e48a61048d006632d86590d060892009c0070c92000c00380130056003200ac647000d004e0098007001a000a009c009000e000c64d8013000e000c03a88ea8027001c595801700721a0c32b878b0f12266c3b28a07002e000c3dc8647008e01d446f88e513b21d9434180131192009c46740138d06140456484bb0a0613fc49683ad0031004600380031936003603a88e880131914003c0030012057c4b48945000e004c4938011114a15d40068c71015600fa006c011114a23641618013001207bc0af89690aea19543c4899b124e00342948007128a000c01f8515073a09544ad81d112c6310457585390336))) (q (q (ReplayFast.packedGroup 3 0x3cc0098007048200ac00240138006004c35082810c8e007400a85cd0b161a2c3f1801f0046006c32580208047000c35085cd08ee10d4632401f80061a842c5868b0b9a053c01b801e803b000c350832b0f66278a00ac01300061e7c323801512c5006e327803a802b005400d80130c8e000c069801d120a24344a28951122a249c25b89d90f16196c32780168043000c14085950d42280c3c381b90c1619d43ef82690ddd007600182810b2a1a84501845a802b000c009801d0f3e005200ec003030a00cc17784d504f2271c33140158026000c12c801b0c8e007400a401f80060a0435081e10c161f8c13484730f0e) (ReplayFast.packedGroup 2 0x1d944ec8709140e254445f88a5124e256c5ac8a7514f62dac22e401180061a842e6801111d2000c3508005139221444cf878680232a1c001400d8146000c0068035012223c2006c6490021001600180050017002c0068962802701d401a88e8800b00140098003001a00144b18013802600d44f84005800e)) (q (ReplayFast.packedGroup 1 0x23a4001837d0d42003a002c005026e0904002c00900220024001879f0012000c0098b2b135a192c32381ef001a005c0048647000a2184306865b0f16) (ReplayFast.packedGroup 0 0x4001800b000e000c00c8004800f000c002800706fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h13 h37 h41 h45 h46 h122 h123 h173
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u173 := negOk (f:=f) (i:=173) (fun eq => h173 ((endpointIff z 44 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u47 := (R (R (R u45 (R (R (R Z2298 u13 13) u37 37) u41 41) 45) u46 46) u173 173)
  have u61 := (R (R (R u45 (R (R (R Z2301 u13 13) u37 37) u41 41) 45) u46 46) u173 173)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u61 (R u57 (R u45 Z3111 45) 57) 61)
  have u63 := (R u61 (R u57 (R u45 Z3117 45) 57) 61)
  have u53 := (R u61 (R u57 (R u45 Z3122 45) 57) 61)
  have u29 := (R u61 (R u57 (R u45 Z3124 45) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R u1 Z15 1),(R u1 Z15 1)⟩,Z981,Z1825,Z2846⟩,⟨⟨(R u71 Z310 71),(R Z4027 u53 53),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1207,(R (R Z2139 u41 41) u46 46),Z3264⟩,⟨⟨Z551,(R Z4100 u62 62),Z551,Z551⟩,Z1462,(R u47 (R u45 Z2384 45) 47),Z3545⟩,⟨Z778,Z1628,Z2679,Z3828⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3973,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1045,(R (R Z1902 u69 69) u109 109),Z2885⟩,⟨⟨(R (R (R Z391 u13 13) u25 25) u41 41),Z4045,(R (R (R Z391 u13 13) u25 25) u41 41),(R (R (R Z391 u13 13) u25 25) u41 41)⟩,Z1322,Z2223,Z3305⟩,⟨⟨Z609,Z4119,Z609,Z609⟩,Z1514,(R Z2484 u111 111),Z3611⟩,⟨Z850,Z1696,Z2730,Z3897⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,(R u70 Z1097 70),Z1958,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z450,(R Z4063 u29 29),Z450,Z450⟩,Z1382,Z2240,Z3341⟩,⟨⟨(R u70 Z676 70),Z4144,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1558 u29 29) u63 63),(R Z2593 u122 122),Z3656⟩,⟨Z886,Z1731,Z2783,Z3918⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4008,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1150 71),Z2025,(R u123 Z3087 123)⟩,⟨⟨Z490,(R Z4080 u29 29),Z490,Z490⟩,Z1407,Z2266,Z3424⟩,⟨⟨(R u71 Z729 71),(R (R Z4160 u53 53) u62 62),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1582,Z2653,Z3763⟩,⟨Z926,Z1768,Z2806,(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R u65 Z21 65),(R u65 Z21 65)⟩,Z998,Z1837,Z2857⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4031 u63 63),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,Z2156,Z3284⟩,⟨⟨Z557,Z4105,Z557,Z557⟩,(R (R Z1479 u89 89) u125 125),(R u47 (R u45 Z2393 45) 47),Z3564⟩,⟨Z789,Z1637,Z2685,Z3858⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3977 u63 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1057,(R u6 Z1924 6),Z2893⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4049 u29 29),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1346 u25 25) u59 59),Z2227,Z3315⟩,⟨⟨(R (R Z630 u69 69) u109 109),Z4124,(R (R Z630 u69 69) u109 109),(R (R Z630 u69 69) u109 109)⟩,Z1519,Z2541,Z3617⟩,⟨Z860,Z1704,(R (R Z2748 u113 113) u125 125),Z3902⟩⟩,⟨⟨⟨Z164,Z3994,Z164,Z164⟩,(R u70 Z1103 70),(R u7 Z1977 7),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z459,Z4067,Z459,Z459⟩,Z1387,Z2250,Z3373⟩,⟨⟨Z686,(R Z4148 u53 53),Z686,Z686⟩,Z1563,(R (R Z2615 u49 49) u59 59),Z3696⟩,⟨Z896,Z1742,Z2787,Z3924⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4012 u62 62),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),Z2038,Z3199⟩,⟨⟨Z503,(R (R Z4085 u29 29) u53 53),Z503,Z503⟩,Z1415,Z2366,Z3439⟩,⟨⟨Z745,(R Z4164 u63 63),Z745,Z745⟩,Z1587,Z2658,Z3782⟩,⟨Z947,Z1777,(R (R Z2832 u53 53) u63 63),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,Z1848,Z2863⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4035,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2166 u105 105) u122 122),Z3294⟩,⟨⟨Z568,Z4110,Z568,Z568⟩,Z1493,(R Z2461 u46 46),Z3572⟩,⟨(R (R Z814 u25 25) u49 49),(R u1 Z1644 1),Z2690,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3981,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1074 6),(R u70 Z1941 70),Z2906⟩,⟨⟨Z427,Z4053,Z427,Z427⟩,(R Z1369 u89 89),Z2231,Z3320⟩,⟨⟨(R u6 Z650 6),Z4128,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1525,(R Z2564 u49 49),Z3632⟩,⟨Z870,Z1715,Z2753,Z3907⟩⟩,⟨⟨⟨Z190,Z4000,Z190,Z190⟩,(R u7 Z1120 7),(R u71 Z1994 71),(R u123 Z3050 123)⟩,⟨⟨Z468,(R Z4072 u53 53),Z468,Z468⟩,Z1392,Z2254,Z3382⟩,⟨⟨(R u7 Z703 7),(R Z4152 u63 63),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1567,Z2639,Z3713⟩,⟨Z907,Z1748,Z2792,Z3928⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4016,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1178,Z2049,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z510,(R (R Z4089 u29 29) u63 63),Z510,Z510⟩,Z1419,Z2371,Z3488⟩,⟨Z755,Z1601,Z2662,Z3789⟩,⟨Z955,Z1798,Z2836,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3969 u53 53),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1034,Z1881,Z2880⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4041,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1318 u89 89) u122 122),Z2170,Z3301⟩,⟨⟨Z576,Z4115,Z576,Z576⟩,Z1510,Z2478,Z3579⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1679 65),Z2694,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1089 70),(R u70 Z1949 70),Z2910⟩,⟨⟨Z434,Z4059,Z434,Z434⟩,Z1378,Z2235,Z3333⟩,⟨⟨(R u70 Z668 70),Z4140,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1533,(R (R Z2588 u113 113) u122 122),Z3644⟩,⟨Z878,Z1724,(R (R Z2778 u53 53) u62 62),(R Z3911 u29 29)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4004,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1139 71),(R Z2005 u111 111),(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z477,(R Z4076 u63 63),Z477,Z477⟩,Z1402,Z2260,Z3388⟩,⟨⟨(R u71 Z717 71),(R Z4156 u62 62),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1572,Z2649,Z3722⟩,⟨Z916,Z1754,Z2797,Z3933⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4020,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1194,Z2061,(R u123 Z3242 123)⟩,⟨⟨Z526,Z4095,Z526,Z526⟩,Z1424,(R Z2377 u109 109),Z3508⟩,⟨Z771,Z1612,Z2667,Z3817⟩,⟨Z977,Z1812,Z2840,(R Z3951 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3956,(R u1 Z16 1),(R u1 Z16 1)⟩,Z990,Z1826,Z2847⟩,⟨⟨(R u71 Z311 71),Z4028,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1210,(R (R (R Z2140 u41 41) u46 46) u58 58),Z3281⟩,⟨⟨Z553,(R Z4101 u63 63),Z553,Z553⟩,(R (R Z1476 u89 89) u125 125),(R u47 (R u45 Z2386 45) 47),Z3546⟩,⟨Z781,Z1634,Z2680,Z3829⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3974,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1048,Z1905,Z2888⟩,⟨⟨(R u65 Z396 65),(R Z4046 u62 62),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1339,Z2224,Z3306⟩,⟨⟨Z612,Z4120,Z612,Z612⟩,Z1516,(R Z2485 u111 111),Z3612⟩,⟨Z854,Z1698,Z2736,Z3898⟩⟩,⟨⟨⟨Z161,Z3991,Z161,Z161⟩,(R u70 Z1099 70),(R u7 Z1965 7),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z451,Z4064,Z451,Z451⟩,Z1384,Z2241,Z3351⟩,⟨⟨(R u70 Z677 70),(R Z4145 u62 62),(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1560 u29 29) u63 63),Z2594,Z3658⟩,⟨Z889,Z1733,Z2784,Z3919⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4009,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1152 71),Z2028,(R u123 Z3088 123)⟩,⟨⟨Z493,(R Z4082 u29 29),Z493,Z493⟩,Z1409,Z2267,Z3425⟩,⟨⟨(R Z735 u111 111),(R (R Z4161 u53 53) u63 63),(R Z735 u111 111),(R Z735 u111 111)⟩,Z1583,Z2655,Z3775⟩,⟨Z928,Z1773,Z2812,(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3960,(R u65 Z22 65),(R u65 Z22 65)⟩,Z999,Z1842,Z2858⟩,⟨⟨Z315,Z4032,Z315,Z315⟩,Z1283,Z2158,Z3291⟩,⟨⟨Z561,Z4106,Z561,Z561⟩,(R (R Z1480 u89 89) u125 125),(R u47 (R u45 Z2395 45) 47),Z3568⟩,⟨Z790,Z1638,Z2686,Z3859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3978 u63 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1069 6),(R u70 Z1935 70),Z2895⟩,⟨⟨Z421,Z4050,Z421,Z421⟩,(R u123 Z1355 123),Z2228,Z3317⟩,⟨⟨(R (R Z631 u69 69) u109 109),Z4125,(R (R Z631 u69 69) u109 109),(R (R Z631 u69 69) u109 109)⟩,Z1520,Z2560,Z3619⟩,⟨Z863,Z1705,(R Z2750 u125 125),Z3903⟩⟩,⟨⟨⟨Z187,Z3995,Z187,Z187⟩,Z1105,(R u47 (R u7 Z1978 7) 47),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z460,Z4069,Z460,Z460⟩,Z1388,Z2251,Z3375⟩,⟨⟨(R u7 Z691 7),Z4149,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1564,(R (R Z2616 u49 49) u59 59),Z3707⟩,⟨Z898,Z1744,Z2788,Z3925⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4013 u63 63),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,Z2042,Z3200⟩,⟨⟨Z504,(R Z4086 u29 29),Z504,Z504⟩,Z1416,Z2367,Z3469⟩,⟨⟨Z749,(R Z4165 u62 62),Z749,Z749⟩,Z1590,Z2659,Z3783⟩,⟨Z950,Z1778,Z2833,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3966,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1003,Z1849,Z2867⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4037,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1293 u25 25) u58 58),(R (R Z2167 u105 105) u122 122),Z3298⟩,⟨⟨Z569,(R Z4111 u62 62),Z569,Z569⟩,(R (R Z1505 u29 29) u62 62),Z2472,Z3574⟩,⟨(R u65 Z821 65),(R (R (R Z1661 u37 37) u41 41) u49 49),Z2691,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1076 6),(R u70 Z1944 70),Z2907⟩,⟨⟨Z428,Z4055,Z428,Z428⟩,Z1375,Z2232,Z3321⟩,⟨⟨(R u70 Z661 70),Z4129,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1526,(R (R Z2565 u49 49) u58 58),Z3635⟩,⟨Z872,Z1720,Z2765,Z3908⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4001,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1127 7),(R u71 Z1997 71),Z3052⟩,⟨⟨Z469,Z4073,Z469,Z469⟩,Z1393,Z2255,Z3384⟩,⟨⟨(R u47 (R u7 Z704 7) 47),(R Z4153 u53 53),(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1569,(R Z2643 u113 113),Z3715⟩,⟨Z909,Z1749,Z2793,(R Z3929 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4017,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1181,Z2051,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z513,Z4091,Z513,Z513⟩,Z1420,Z2372,Z3491⟩,⟨Z758,Z1608,Z2664,Z3810⟩,⟨Z973,Z1799,Z2837,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3970 u53 53),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,Z1884,Z2881⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4042,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1319 u89 89) u122 122),(R u47 Z2188 47),Z3302⟩,⟨⟨Z577,Z4116,Z577,Z577⟩,Z1511,Z2480,Z3602⟩,⟨Z845,(R (R Z1687 u105 105) u113 113),Z2695,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3987 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1091 70),(R u70 Z1950 70),Z2911⟩,⟨⟨Z437,Z4060,Z437,Z437⟩,Z1379,Z2236,Z3335⟩,⟨⟨(R u70 Z670 70),Z4141,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1534,(R (R Z2589 u113 113) u122 122),Z3645⟩,⟨Z880,Z1725,Z2780,(R Z3912 u29 29)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4005 u53 53),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1142 71),Z2011,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z480,(R Z4077 u29 29),Z480,Z480⟩,Z1403,Z2261,Z3390⟩,⟨⟨(R u71 Z720 71),(R Z4157 u63 63),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1573,Z2650,Z3756⟩,⟨Z919,Z1758,Z2802,Z3934⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4022,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,Z2117,(R u123 Z3244 123)⟩,⟨⟨Z527,(R Z4097 u53 53),Z527,Z527⟩,Z1425,(R Z2378 u109 109),Z3509⟩,⟨Z772,Z1613,Z2674,Z3823⟩,⟨Z978,Z1820,Z2841,(R Z3952 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3957,(R u1 Z17 1),(R u1 Z17 1)⟩,Z992,Z1830,Z2849⟩,⟨⟨(R u71 Z312 71),Z4029,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1212,(R (R Z2141 u41 41) u58 58),Z3282⟩,⟨⟨Z554,Z4102,Z554,Z554⟩,(R (R Z1477 u89 89) u125 125),(R u47 Z2387 47),Z3550⟩,⟨Z784,Z1635,Z2683,Z3830⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3975 u62 62),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1051 u69 69),(R u6 Z1918 6),Z2890⟩,⟨⟨(R u65 Z399 65),(R Z4047 u63 63),(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1344 u25 25) u59 59),Z2225,Z3309⟩,⟨⟨Z618,(R Z4121 u62 62),Z618,Z618⟩,Z1517,(R Z2486 u111 111),Z3613⟩,⟨Z856,Z1699,Z2742,Z3900⟩⟩,⟨⟨⟨Z162,Z3992,Z162,Z162⟩,(R u70 Z1100 70),(R u47 (R u7 Z1967 7) 47),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z454,Z4065,Z454,Z454⟩,Z1385,Z2242,Z3353⟩,⟨⟨(R u70 Z679 70),(R Z4146 u63 63),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1561,Z2604,Z3689⟩,⟨Z892,Z1736,Z2785,Z3920⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4010,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1153 71),Z2033,(R Z3104 u122 122)⟩,⟨⟨Z496,(R Z4083 u29 29),Z496,Z496⟩,Z1412,Z2269,Z3433⟩,⟨⟨Z739,Z4162,Z739,Z739⟩,Z1585,Z2656,Z3776⟩,⟨Z929,Z1774,Z2813,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3963,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1000,Z1846,Z2859⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4033,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1290 u25 25),Z2161,Z3292⟩,⟨⟨Z565,Z4107,Z565,Z565⟩,Z1481,Z2435,Z3569⟩,⟨Z791,Z1639,Z2687,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3979,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1071 6),(R u70 Z1938 70),Z2899⟩,⟨⟨Z424,Z4051,Z424,Z424⟩,Z1365,Z2229,Z3318⟩,⟨⟨Z633,Z4126,Z633,Z633⟩,Z1522,(R (R Z2562 u49 49) u58 58),Z3620⟩,⟨Z866,Z1707,(R (R Z2751 u113 113) u125 125),Z3904⟩⟩,⟨⟨⟨Z188,Z3996,Z188,Z188⟩,(R u7 Z1116 7),(R u71 Z1988 71),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z463,Z4070,Z463,Z463⟩,Z1390,Z2252,Z3376⟩,⟨⟨(R u7 Z694 7),Z4150,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1565,(R (R Z2618 u49 49) u59 59),Z3708⟩,⟨Z902,Z1745,Z2790,Z3926⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4014 u63 63),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1168,Z2043,Z3204⟩,⟨⟨Z506,(R Z4087 u29 29),Z506,Z506⟩,Z1417,Z2368,Z3472⟩,⟨⟨Z751,(R Z4166 u63 63),Z751,Z751⟩,Z1591,Z2660,Z3784⟩,⟨Z951,Z1780,Z2834,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1004,Z1850,Z2869⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4038,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1312,(R (R Z2168 u105 105) u122 122),Z3299⟩,⟨⟨Z574,(R Z4112 u63 63),Z574,Z574⟩,Z1508,Z2473,Z3577⟩,⟨(R u65 Z824 65),(R u65 Z1670 65),Z2692,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1077 6),(R u70 Z1946 70),Z2908⟩,⟨⟨Z431,Z4056,Z431,Z431⟩,Z1376,Z2233,Z3328⟩,⟨⟨(R u70 Z664 70),(R Z4130 u62 62),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1528,Z2579,Z3641⟩,⟨Z873,Z1721,Z2766,Z3909⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4002,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1129 7),(R u71 Z2000 71),(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z472,Z4074,Z472,Z472⟩,Z1394,Z2256,Z3385⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z4154,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,Z1570,Z2647,Z3716⟩,⟨Z911,Z1751,Z2794,(R Z3930 u53 53)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4018 u29 29),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1184,Z2054,(R Z3208 u125 125)⟩,⟨⟨Z524,Z4092,Z524,Z524⟩,Z1421,Z2374,Z3501⟩,⟨Z760,Z1609,Z2665,Z3811⟩,⟨Z975,Z1803,Z2838,Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,Z3971,Z35,Z35⟩,Z1037,Z1890,Z2882⟩,⟨⟨Z368,(R Z4043 u53 53),Z368,Z368⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2194 u41 41) u59 59),Z3303⟩,⟨⟨Z578,Z4117,Z578,Z578⟩,Z1512,(R Z2482 u111 111),Z3608⟩,⟨Z847,Z1693,Z2698,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3988 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1093 70),(R u70 Z1951 70),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z440,(R Z4061 u62 62),Z440,Z440⟩,Z1380,Z2237,Z3337⟩,⟨⟨(R u70 Z673 70),(R Z4142 u53 53),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1539,(R (R Z2591 u113 113) u122 122),Z3651⟩,⟨Z882,Z1727,Z2781,Z3914⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4006 u53 53),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1144 71),Z2019,(R Z3078 u58 58)⟩,⟨⟨Z484,(R Z4078 u29 29),Z484,Z484⟩,Z1404,Z2262,Z3403⟩,⟨⟨(R u71 Z723 71),(R Z4158 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1575,Z2651,Z3761⟩,⟨Z921,Z1760,Z2804,(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4024,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1202,Z2132,(R u123 Z3255 123)⟩,⟨⟨Z529,Z4098,Z529,Z529⟩,Z1426,(R Z2380 u109 109),Z3512⟩,⟨Z775,Z1620,Z2676,Z3824⟩,⟨Z979,Z1823,Z2843,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3958,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z997,Z1831,Z2855⟩,⟨⟨(R u71 Z313 71),(R Z4030 u62 62),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,(R (R (R Z2142 u41 41) u46 46) u58 58),Z3283⟩,⟨⟨Z555,Z4103,Z555,Z555⟩,(R Z1478 u125 125),(R u47 Z2389 47),Z3563⟩,⟨Z787,Z1636,Z2684,Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3976 u62 62),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1053 u69 69),(R u6 Z1921 6),Z2891⟩,⟨⟨(R u65 Z405 65),Z4048,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1345 u25 25) u59 59),Z2226,Z3310⟩,⟨⟨(R (R Z628 u69 69) u109 109),(R Z4122 u63 63),(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,Z1518,Z2487,Z3616⟩,⟨Z858,Z1701,(R (R Z2747 u113 113) u125 125),Z3901⟩⟩,⟨⟨⟨Z163,Z3993,Z163,Z163⟩,(R u70 Z1102 70),(R u47 (R u7 Z1976 7) 47),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z457,Z4066,Z457,Z457⟩,Z1386,Z2243,Z3372⟩,⟨⟨Z682,Z4147,Z682,Z682⟩,Z1562,Z2613,Z3690⟩,⟨Z894,Z1741,Z2786,Z3923⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4011 u62 62),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1155 71),Z2034,Z3198⟩,⟨⟨Z501,(R Z4084 u29 29),Z501,Z501⟩,Z1413,Z2274,Z3437⟩,⟨⟨Z743,(R Z4163 u62 62),Z743,Z743⟩,Z1586,Z2657,Z3780⟩,⟨Z931,Z1775,(R (R Z2830 u53 53) u63 63),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,Z1847,Z2862⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4034 u29 29),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2164 u105 105) u122 122),Z3293⟩,⟨⟨Z566,Z4109,Z566,Z566⟩,Z1492,(R u47 Z2444 47),Z3570⟩,⟨(R u1 Z795 1),Z1640,Z2689,Z3861⟩⟩,⟨⟨⟨Z88,Z3980,Z88,Z88⟩,(R u6 Z1073 6),(R u70 Z1940 70),Z2902⟩,⟨⟨Z425,Z4052,Z425,Z425⟩,(R u123 Z1367 123),Z2230,Z3319⟩,⟨⟨(R u6 Z644 6),(R Z4127 u53 53),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1523,(R (R Z2563 u49 49) u58 58),Z3623⟩,⟨Z868,Z1710,(R (R Z2752 u113 113) u125 125),Z3906⟩⟩,⟨⟨⟨Z189,Z3999,Z189,Z189⟩,(R u7 Z1118 7),(R u71 Z1991 71),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z466,Z4071,Z466,Z466⟩,Z1391,Z2253,Z3380⟩,⟨⟨(R u47 (R u7 Z695 7) 47),(R Z4151 u62 62),(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1566,(R Z2619 u59 59),Z3712⟩,⟨Z905,Z1746,Z2791,Z3927⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4015,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1172,Z2048,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z507,(R (R Z4088 u29 29) u62 62),Z507,Z507⟩,Z1418,Z2369,Z3486⟩,⟨⟨Z752,(R (R Z4167 u62 62) u63 63),Z752,Z752⟩,Z1595,Z2661,Z3786⟩,⟨Z952,Z1794,Z2835,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3968,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,Z1851,Z2875⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4040,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1317 u89 89) u122 122),(R Z2169 u122 122),Z3300⟩,⟨⟨Z575,Z4113,Z575,Z575⟩,Z1509,Z2476,Z3578⟩,⟨(R u65 Z830 65),(R u65 Z1673 65),Z2693,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1086 70),(R u70 Z1947 70),Z2909⟩,⟨⟨Z433,(R Z4058 u53 53),Z433,Z433⟩,Z1377,Z2234,Z3331⟩,⟨⟨(R u70 Z667 70),(R Z4131 u63 63),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1532,Z2586,Z3642⟩,⟨Z876,Z1722,(R (R Z2777 u53 53) u62 62),Z3910⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4003,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1130 7),(R u71 Z2003 71),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z474,(R Z4075 u62 62),Z474,Z474⟩,Z1395,Z2258,Z3386⟩,⟨⟨(R u71 Z714 71),Z4155,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1571,Z2648,Z3721⟩,⟨Z913,Z1752,Z2796,Z3932⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4019,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1186,Z2059,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z525,Z4094,Z525,Z525⟩,Z1423,(R Z2376 u109 109),Z3505⟩,⟨Z761,Z1610,Z2666,Z3813⟩,⟨Z976,Z1806,Z2839,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3972,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1039,(R (R Z1900 u69 69) u109 109),Z2884⟩,⟨⟨(R u1 Z370 1),Z4044,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1321 u122 122),(R (R Z2218 u105 105) u111 111),Z3304⟩,⟨⟨Z579,(R Z4118 u53 53),Z579,Z579⟩,Z1513,(R Z2483 u111 111),Z3610⟩,⟨Z849,Z1695,Z2729,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3989,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1095 70),Z1952,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z448,(R Z4062 u63 63),Z448,Z448⟩,Z1381,Z2239,Z3339⟩,⟨⟨(R u70 Z674 70),Z4143,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1540,(R (R Z2592 u113 113) u122 122),Z3652⟩,⟨Z884,Z1730,Z2782,Z3916⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4007,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),Z2023,(R u123 Z3085 123)⟩,⟨⟨Z486,(R Z4079 u29 29),Z486,Z486⟩,Z1405,Z2264,Z3408⟩,⟨⟨(R u71 Z726 71),(R Z4159 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1576,Z2652,Z3762⟩,⟨Z925,Z1763,Z2805,(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4025,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1204,(R (R (R Z2138 u41 41) u46 46) u58 58),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z550,Z4099,Z550,Z550⟩,Z1456,(R u47 (R u45 Z2383 45) 47),Z3515⟩,⟨Z777,Z1621,Z2677,Z3825⟩,⟨Z980,Z1824,Z2844,Z3954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
