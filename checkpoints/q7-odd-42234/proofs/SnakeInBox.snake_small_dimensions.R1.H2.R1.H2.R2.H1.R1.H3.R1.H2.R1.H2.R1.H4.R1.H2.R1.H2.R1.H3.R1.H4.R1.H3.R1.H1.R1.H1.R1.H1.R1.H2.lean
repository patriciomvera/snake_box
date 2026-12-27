import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1095404 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457321) (lf 155653) (lf 155653)) (node (lf 6789194545579406164104) (lf 109963377180726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127008023109831) (lf 130857387475110)) (node (node (lf 1187977) (lf 3539297) (lf 1187977) (lf 1187977)) (node (lf 103916265447589) (lf 136353804124246) (lf 103916265447589) (lf 103916265447589)) (lf 7449731143) (lf 139104396091565)) (node (node (lf 7969822186296669536392) (lf 1089620) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455803985946) (lf 66526426865689) (lf 141303956185273)) (node (node (lf 7084274890716363292816) (lf 15033171985) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 96718788228421268288241712) (lf 140202833862875) (lf 141304224751841))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 4094009381) (lf 119859250413626) (lf 4094009381) (lf 4094009381)) (lf 119311039013063) (lf 66527500509225)) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 138553498501216) (lf 101717107859607) (lf 101717107859607)) (lf 62127843418185) (lf 69826438291535)) (node (node (lf 837756402579759250) (lf 16912449541) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187765) (lf 1794139) (lf 1925307)) (node (node (lf 55528894308389) (lf 100065759117336) (lf 55528894308389) (lf 55528894308389)) (lf 141300197728417) (lf 53332287299617) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 91277957943850287122169894) (lf 128655746220096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12175328513094859710530) (lf 136905372803273)) (node (node (lf 47830836371475) (lf 3375485) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524279136297) (lf 139653681234026) (lf 66524279136297) (lf 66524279136297)) (lf 5704818709) (lf 62129722695729)) (node (node (lf 1302559) (lf 1106004) (lf 1302559) (lf 1302559)) (lf 35738356244527) (lf 51133398294557) (lf 14093889002892771967038)) (node (node (lf 56628540153895) (lf 100066832859176) (lf 56628540153895) (lf 56628540153895)) (lf 46734143692867) (lf 123709890961569) (lf 3260685))) (node (node (node (lf 9961593105864873607174) (lf 3408215) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 35737416605737) (lf 14362001492) (lf 35737416605737) (lf 35737416605737)) (lf 7315497029) (lf 62129722712141)) (node (node (lf 18143619768341) (lf 1187973) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297257) (lf 1777753) (lf 9445818464106941382832)) (node (node (lf 8191210140627843104918) (lf 10201735192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309487) (lf 1826911) (lf 70926889590881)) (node (node (lf 1384489) (lf 102266661453876) (lf 1384489) (lf 1384489)) (lf 47834058006599) (lf 127558718357668) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 123157516910646) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1646665) (lf 57731273498665)) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (node (lf 103366442524836) (lf 125358956118106) (lf 103366442524836) (lf 103366442524836)) (lf 13893198023) (lf 1957999)) (node (node (lf 32437539397651) (lf 14630821978) (lf 32437539397651) (lf 32437539397651)) (lf 855787295844155546) (lf 66526426767385) (lf 140754200363192)) (node (node (lf 8265006124671490523280) (lf 15435874321) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 96718788228420168508112928) (lf 123710025162911) (lf 141304224555201))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 11879686309) (lf 128655343566906) (lf 11879686309) (lf 11879686309)) (lf 128107132035269) (lf 128108608659625)) (node (node (lf 99516339626131) (lf 3539313) (lf 99516339626131) (lf 99516339626131)) (node (lf 101167352037526) (lf 131956697071716) (lf 101167352037526) (lf 101167352037526)) (lf 101553901350691461298487312) (lf 132507192058031)) (node (node (lf 4093911069) (lf 1187847) (lf 4093911069) (lf 4093911069)) (lf 106115557138605) (lf 1558296054712582170) (lf 8389500989)) (node (node (lf 99517413531813) (lf 10201235480) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933327044768) (lf 106390194929471084095471648) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 3408201) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468655) (lf 139650862661696) (lf 16040468655) (lf 16040468655)) (lf 129206375243971) (lf 9150666052579047833768)) (node (node (lf 87421443301523) (lf 3359103) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638497305) (lf 138555109113976) (lf 31339638497305) (lf 31339638497305)) (lf 1540282755513507862) (lf 111225898279995991999184944)) (node (node (lf 2080595991) (lf 15033491552) (lf 2080595991) (lf 2080595991)) (lf 69823350956087) (lf 68725987057741) (lf 2105473)) (node (node (lf 88859811120685952352403462) (lf 11274977320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 97926681115943859833552900) (lf 9445746397716005191840) (lf 3211535))) (node (node (node (lf 1302663) (lf 3539287) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 15435874388) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14027432133) (lf 68727060930661)) (node (node (lf 48932092846103) (lf 11275378728) (lf 48932092846103) (lf 48932092846103)) (lf 136902151184565) (lf 48934106603545) (lf 991317)) (node (node (lf 53330676293663) (lf 12080783412) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588751548590) (lf 53332690001999) (lf 70926889394241)) (node (node (lf 89464347826477860678582308) (lf 117659824472116) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687883331) (lf 61029808136231) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 131953610063926) (lf 58827831861283) (lf 58827831861283)) (lf 99135164195684672269221896) (lf 66527500755017)) (node (node (lf 10134659219) (lf 3359083) (lf 10134659219) (lf 10134659219)) (node (lf 846777897163456660) (lf 136354072559706) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714439) (lf 69826572574823)) (node (node (lf 50031738707987) (lf 15301910628) (lf 50031738707987) (lf 50031738707987)) (lf 35738222026781) (lf 136903762043081) (lf 2089213)) (node (node (lf 1306066984232058915) (lf 16107315312) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691389105) (lf 140202699579599) (lf 141303419248833))) (node (node (node (lf 319495) (lf 3473729) (lf 319495) (lf 319495)) (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 8560226109437932765320) (lf 136904835915945)) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 128658296356966) (lf 35737953558581) (lf 35737953558581)) (lf 8265082710607389065360) (lf 9372026984762366017742)) (node (node (lf 12684861595) (lf 11275395112) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 14967070875) (lf 17249050813)) (node (node (lf 8412490009117514285188) (lf 125354526933016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5033730115) (lf 141302345490653) (lf 3514795))) (node (node (node (lf 1417361) (lf 3195211) (lf 1417361) (lf 1417361)) (node (lf 12819226791) (lf 123158724870216) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 1630363545496281162)) (node (node (lf 118208171532435) (lf 3473791) (lf 118208171532435) (lf 118208171532435)) (lf 66524279021593) (lf 122610110881943) (lf 141303419363565)) (node (node (lf 12819112095) (lf 15704580202) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 123709890977949) (lf 70927023841345)) (node (node (lf 100617059360931) (lf 125355600674856) (lf 100617059360931) (lf 100617059360931)) (lf 918844288368394372) (lf 1876069) (lf 3358995))) (node (node (node (lf 1695903) (lf 3490139) (lf 1695903) (lf 1695903)) (node (lf 132504104607917) (lf 16912449620) (lf 132504104607917) (lf 132504104607917)) (lf 8707854109071898132676) (lf 132507057873125)) (node (node (lf 84628054252200188107210760) (lf 12214902838) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184553) (lf 66526426882121) (lf 1024053)) (node (node (lf 53330676293657) (lf 12886089792) (lf 53330676293657) (lf 53330676293657)) (lf 1581121) (lf 69825498701855) (lf 70926084087873)) (node (node (lf 89464347826477860678565896) (lf 126455917625396) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 98531217821735768159698950) (lf 13208364209916567142438) (lf 3391779)))) (node (node (node (node (lf 873787397950718084) (lf 3473719) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (lf 99135754527527676485861384) (lf 62129454227497)) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 1396149973103861782) (lf 126458870415456) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 53331750412361) (lf 69826572574767)) (node (node (lf 102814874558611) (lf 16107044869) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977645) (lf 136904298930329) (lf 2089195)) (node (node (lf 93469629776035) (lf 16912621692) (lf 93469629776035) (lf 93469629776035)) (lf 141300197744801) (lf 1843297) (lf 9482770504547611443392))) (node (node (node (lf 1368199) (lf 3391811) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 132506789388457)) (node (node (lf 30238650343447) (lf 3473785) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558569) (lf 139653412798566) (lf 35737953558569) (lf 35737953558569)) (lf 8855446076609772716176) (lf 1974385)) (node (node (lf 12684861589) (lf 12483354682) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401632412) (lf 53332555817037) (lf 69826438225983)) (node (node (lf 30239321546787) (lf 136349643374616) (lf 30239321546787) (lf 30239321546787)) (lf 13624713411) (lf 141302345490641) (lf 3227913))) (node (node (node (lf 1417373) (lf 3391829) (lf 1417373) (lf 1417373)) (node (lf 1450033) (lf 131954818023496) (lf 1450033) (lf 1450033)) (lf 5436448843) (lf 1071986469458493610)) (node (node (lf 7895918115861830975622) (lf 1105925) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297269) (lf 122060287959190) (lf 9445818464107210014928)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (lf 106115691405495) (lf 1008927827197264028) (lf 70927023743073)) (node (node (lf 6715398561535624495238) (lf 136350717116456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630279) (lf 128108474179749) (lf 3178773))) (node (node (node (lf 139273) (lf 3440993) (lf 139273) (lf 139273)) (node (lf 8855301943827497320592) (lf 125358687682646) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6376005711) (lf 139104396091621)) (node (node (lf 119307817394325) (lf 12885991488) (lf 119307817394325) (lf 119307817394325)) (lf 9150449853405433495704) (lf 66526963769429) (lf 13724936103171109584948)) (node (node (lf 88521357631641) (lf 1187924) (lf 88521357631641) (lf 88521357631641)) (lf 70922862583841) (lf 69825364418639) (lf 141304358969585)) (node (node (lf 128104447402121) (lf 138550545711156) (lf 128104447402121) (lf 128104447402121)) (lf 127008023060679) (lf 130857454854342) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3506473) (lf 286725) (lf 286725)) (node (lf 8560118009301034123428) (lf 12214501430) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7896134315035445444742) (lf 1908841)) (node (node (lf 1319057) (lf 3375461) (lf 1319057) (lf 1319057)) (node (lf 103916265447573) (lf 138552827412566) (lf 103916265447573) (lf 103916265447573)) (lf 14027448519) (lf 139104127590605)) (node (node (lf 7969822190145161576584) (lf 14362001413) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414164371881812010) (lf 66526963769417) (lf 141303956054201)) (node (node (lf 8264866511433774596240) (lf 15033573472) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 96718788228421268288241696) (lf 123710025195679) (lf 141304224751809))) (node (node (node (lf 565253) (lf 3522875) (lf 565253) (lf 565253)) (node (lf 7315365933) (lf 123157785346106) (lf 7315365933) (lf 7315365933)) (lf 119310502125705) (lf 132506789404901)) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 139653010145376) (lf 105015642742935) (lf 105015642742935)) (lf 62128917192781) (lf 132507192090855)) (node (node (lf 1286173) (lf 16912523388) (lf 1286173) (lf 1286173)) (lf 103916399665325) (lf 51133398212635) (lf 1794235)) (node (node (lf 88255274414894044026257412) (lf 102264782405656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 7121298999747529801888) (lf 70925010214945) (lf 3227907))) (node (node (node (lf 79791760533807327459983364) (lf 3211591) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 131954281152576) (lf 11879702699) (lf 11879702699)) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 47832446984211) (lf 3391869) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953542185) (lf 136355548954736) (lf 35737953542185) (lf 35737953542185)) (lf 12544200349672429617172) (lf 62129722499121)) (node (node (lf 2214846491) (lf 14362001415) (lf 2214846491) (lf 2214846491)) (lf 35738356244511) (lf 53332555767885) (lf 1720444884026638398)) (node (node (lf 56628003266595) (lf 102265856147496) (lf 56628003266595) (lf 56628003266595)) (lf 55530236715075) (lf 123709622460577) (lf 3293453))) (node (node (node (lf 1302673) (lf 3424599) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 14630469716) (lf 62125695672361) (lf 62125695672361)) (lf 13758980293) (lf 62129722712109)) (node (node (lf 13745439023113) (lf 10200743941) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297241) (lf 53332287348821) (lf 9445818463007429755056)) (node (node (lf 1318945) (lf 11274616849) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 53332690034775) (lf 70926889590849)) (node (node (lf 26940786663433) (lf 105565196386356) (lf 26940786663433) (lf 26940786663433)) (lf 56630151028807) (lf 129757741613220) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 125356540198966) (lf 1400875) (lf 1400875)) (lf 44535120453641) (lf 66528037642343)) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (node (lf 103366442524820) (lf 126458467762266) (lf 103366442524820) (lf 103366442524820)) (lf 14966972619) (lf 62129856929895)) (node (node (lf 50031738724379) (lf 15033171973) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 123709622509769) (lf 140754200232120)) (node (node (lf 1335331) (lf 15436226662) (lf 1335331) (lf 1335331)) (lf 106115691421881) (lf 122610245099727) (lf 141303956250849))) (node (node (node (lf 1613957) (lf 3375425) (lf 1613957) (lf 1613957)) (node (lf 12685025453) (lf 131953878499386) (lf 12685025453) (lf 12685025453)) (lf 128107668906181) (lf 136905372803303)) (node (node (lf 99516339658901) (lf 3277173) (lf 99516339658901) (lf 99516339658901)) (node (lf 855785096552431766) (lf 136354743648356) (lf 855785096552431766) (lf 855785096552431766)) (lf 132506252353743) (lf 140203907735759)) (node (node (lf 6241394717) (lf 1105937) (lf 6241394717) (lf 6241394717)) (lf 106115557138589) (lf 1558297154224209946) (lf 14020102025498287898684)) (node (node (lf 125906229469349) (lf 117657945423896) (lf 125906229469349) (lf 125906229469349)) (lf 9445602263833815416992) (lf 106390194929471083827036192) (lf 3416479))) (node (node (node (lf 7379454313395251101828) (lf 3424585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745452199) (lf 13422461000) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 1925227)) (node (node (lf 100615985504407) (lf 3383707) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953443865) (lf 139654620758136) (lf 35737953443865) (lf 35737953443865)) (lf 1540279456911376406) (lf 111225898279995991998988336)) (node (node (lf 4228112407) (lf 15301640199) (lf 4228112407) (lf 4228112407)) (lf 69823350956079) (lf 68725987057693) (lf 70927023841401)) (node (node (lf 100616656707747) (lf 117659019165736) (lf 100616656707747) (lf 100616656707747)) (lf 125907571876035) (lf 9445746397716005126304) (lf 3244303))) (node (node (node (lf 1433735) (lf 3359067) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 15704342612) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15906513101) (lf 68727060930637)) (node (node (lf 48930482233353) (lf 12080021509) (lf 48930482233353) (lf 48930482233353)) (lf 101716973658265) (lf 53332287348809) (lf 991285)) (node (node (lf 35736342732825) (lf 12214255633) (lf 35736342732825) (lf 35736342732825)) (lf 9371810785588751548574) (lf 69825498701911) (lf 70926621089889)) (node (node (lf 89464347790445215167578120) (lf 119858847760436) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 56630687948871) (lf 1612349146718330950) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 837765199746654370) (lf 136351656640566) (lf 837765199746654370) (lf 837765199746654370)) (lf 99135754491495030974873608) (lf 66527500754985)) (node (node (lf 10403094675) (lf 3391851) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (lf 16040845519) (lf 62129856897103)) (node (node (lf 87421711769747) (lf 15435874309) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311931) (lf 119311441666201) (lf 2072811)) (node (node (lf 11208532131) (lf 16643981329) (lf 11208532131) (lf 11208532131)) (lf 106115691389089) (lf 9371954918371161129118) (lf 9482770506747171700928))) (node (node (node (lf 581639) (lf 3506497) (lf 581639) (lf 581639)) (node (lf 15906349229) (lf 109964048269376) (lf 15906349229) (lf 15906349229)) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 17044108140563) (lf 3408249) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772813353) (lf 131956831289446) (lf 31339772813353) (lf 31339772813353)) (lf 8855378520966094717072) (lf 9372026984762366017710)) (node (node (lf 10805813397) (lf 12080021511) (lf 10805813397) (lf 10805813397)) (lf 139100905971885) (lf 999920078253801626) (lf 141304224653501)) (node (node (lf 8412526040113556504708) (lf 126454038577176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033746499) (lf 123710025179345) (lf 3547567))) (node (node (node (lf 1679505) (lf 3211601) (lf 1679505) (lf 1679505)) (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (lf 1053955576194228418) (lf 1630363545496281130)) (node (node (lf 118209782145171) (lf 3506559) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 119311441649815) (lf 132507192107217)) (node (node (lf 14966595743) (lf 16107044871) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 139103322218701) (lf 70927023808625)) (node (node (lf 127005338427555) (lf 126455112319016) (lf 127005338427555) (lf 127005338427555)) (lf 1026930679425286276) (lf 13134568226422339960868) (lf 3391763))) (node (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (node (lf 132504104607913) (lf 17046683732) (lf 132504104607913) (lf 132504104607913)) (lf 1695823) (lf 139104127639781)) (node (node (lf 84628054252200188107194376) (lf 12482723845) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184537) (lf 48934106505241) (lf 827477)) (node (node (lf 87045020344130017658339344) (lf 13422362641) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356260913) (lf 69825364451415) (lf 141304359002361)) (node (node (lf 97318121824421) (lf 128654940913716) (lf 97318121824421) (lf 97318121824421)) (lf 127007083520195) (lf 131407277777063) (lf 3178789)))) (node (node (node (node (lf 1089541) (lf 3506487) (lf 1089541) (lf 1089541)) (node (lf 3288703019) (lf 109963645616186) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 57731139051561)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (node (lf 1396146674501730326) (lf 128657893703776) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 62127843434569) (lf 69826438324327)) (node (node (lf 120407060603027) (lf 16107217008) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977629) (lf 136903761928345) (lf 2089179)) (node (node (lf 1351717) (lf 17046839422) (lf 1351717) (lf 1351717)) (lf 106115557171377) (lf 53332689952801) (lf 3162371))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 123158187999296) (lf 4228259887) (lf 4228259887)) (lf 58829979623499) (lf 136904835899593)) (node (node (lf 47830836387863) (lf 3506553) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 131957099724906) (lf 35737953558553) (lf 35737953558553)) (lf 6241820741) (lf 62129856946257)) (node (node (lf 14832345237) (lf 12886007872) (lf 14832345237) (lf 14832345237)) (lf 9298010295745849426076) (lf 68725987057755) (lf 1720445434923434078)) (node (node (lf 56627600613411) (lf 138548666662936) (lf 56627600613411) (lf 56627600613411)) (lf 13624729795) (lf 141302345490593) (lf 3178765))) (node (node (node (lf 1679517) (lf 3424597) (lf 1679517) (lf 1679517)) (node (lf 35737416622121) (lf 136352864600136) (lf 35737416622121) (lf 35737416622121)) (lf 6241755211) (lf 1941613)) (node (node (lf 7896026205551489900678) (lf 139269) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719529) (lf 118761685827734) (lf 9445818464107210014896)) (node (node (lf 12819095703) (lf 16912449543) (lf 12819095703) (lf 12819095703)) (lf 106115691372719) (lf 1135030266232520860) (lf 70927023743041)) (node (node (lf 8486285992611741450374) (lf 138549740404776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 43435608825923) (lf 130307497435301) (lf 3162391))) (node (node (node (lf 270353) (lf 3473761) (lf 270353) (lf 270353)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (lf 7449747535) (lf 132507057823949)) (node (node (lf 119307280490633) (lf 13422362629) (lf 119307280490633) (lf 119307280490633)) (lf 1531963) (lf 53332287332377) (lf 2039929)) (node (node (lf 123705863954589) (lf 14362001425) (lf 123705863954589) (lf 123705863954589)) (lf 70922862567473) (lf 69825364418591) (lf 141304358969569)) (node (node (lf 101716705222821) (lf 139650057355316) (lf 101716705222821) (lf 101716705222821)) (lf 118211393151171) (lf 130857454854310) (lf 3375401))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118005452542083208) (lf 117659958689846) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8486430125394151096454) (lf 62129454243941)) (node (node (lf 1450129) (lf 3359079) (lf 1450129) (lf 1450129)) (node (lf 101716973625493) (lf 139652339056726) (lf 101716973625493) (lf 101716973625493)) (lf 14966989007) (lf 139104127590573)) (node (node (lf 7969822190145161560200) (lf 14362386518) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414164371881811994) (lf 53332287234073) (lf 136904835801273)) (node (node (lf 8265006124671624773776) (lf 15301640209) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 96718788228421268288176160) (lf 123710025162959) (lf 141304224686305))) (node (node (node (lf 1122437) (lf 3309885) (lf 1122437) (lf 1122437)) (node (lf 90673421238059478307651620) (lf 125356808634426) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595147913) (lf 136904835916005)) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104465954168998) (lf 126459138850916) (lf 104465954168998) (lf 104465954168998)) (lf 62128917192777) (lf 140203907735783)) (node (node (lf 2214830107) (lf 17046683653) (lf 2214830107) (lf 2214830107)) (lf 103916399665309) (lf 1558297154291458122) (lf 1144052859522465978)) (node (node (lf 125905424130211) (lf 105563317338136) (lf 125905424130211) (lf 125905424130211)) (lf 9445602264933595545776) (lf 106390194929471084095537232) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702695) (lf 136352327729216) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542169) (lf 138554572243056) (lf 35737953542169) (lf 35737953542169)) (lf 1761367) (lf 62129454063665)) (node (node (lf 2214846487) (lf 14362402902) (lf 2214846487) (lf 2214846487)) (lf 69823350956091) (lf 68725987057749) (lf 141304358887615)) (node (node (lf 56628540137507) (lf 105564391079976) (lf 56628540137507) (lf 56628540137507)) (lf 46734412161093) (lf 9445746397716005191888) (lf 3326221))) (node (node (node (lf 1433745) (lf 3473751) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 15033172052) (lf 62126769446957) (lf 62126769446957)) (lf 14832738507) (lf 68726792478821)) (node (node (lf 31338296188951) (lf 10201636888) (lf 31338296188951) (lf 31338296188951)) (lf 106115288703145) (lf 48934106603593) (lf 1024121)) (node (node (lf 35736342749209) (lf 11275477032) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866551) (lf 69825498701915) (lf 70926889525345)) (node (node (lf 31339370061833) (lf 109963242962996) (lf 31339370061833) (lf 31339370061833)) (lf 56630687899719) (lf 1062977070777794724) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 126456051843126) (lf 58827831877675) (lf 58827831877675)) (lf 48933703852041) (lf 62129454243913)) (node (node (lf 1812127763) (lf 3506535) (lf 1812127763) (lf 1812127763)) (node (lf 101167217803412) (lf 128657491050586) (lf 101167217803412) (lf 101167217803412)) (lf 16040714443) (lf 69826572574827)) (node (node (lf 50029859659795) (lf 15033475168) (lf 50029859659795) (lf 50029859659795)) (lf 35738222026805) (lf 136904298930391) (lf 136904768684216)) (node (node (lf 2617548835) (lf 15704662122) (lf 2617548835) (lf 2617548835)) (lf 106115691421857) (lf 140202699612375) (lf 141303956250817))) (node (node (node (lf 73735) (lf 3408193) (lf 73735) (lf 73735)) (node (lf 15906250925) (lf 136351925076026) (lf 15906250925) (lf 15906250925)) (lf 119310502109321) (lf 132506789404873)) (node (node (lf 702645114753925252) (lf 3342709) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 104465886920854) (lf 138553766936676) (lf 104465886920854) (lf 104465886920854)) (lf 132506252353741) (lf 140203773485287)) (node (node (lf 10805813403) (lf 10201653272) (lf 10805813403) (lf 10805813403)) (lf 139101174472885) (lf 14967087323) (lf 17249050861)) (node (node (lf 125906229502117) (lf 119856968712216) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 106390194929469984315408416) (lf 3449251))) (node (node (node (lf 9887797121271134814212) (lf 3457353) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819226795) (lf 117661166649416) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 61030211084363)) (node (node (lf 118209782161559) (lf 3408255) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524816023593) (lf 139654889193596) (lf 66524816023593) (lf 66524816023593)) (lf 12617996333166656798742) (lf 111225898279995991730552880)) (node (node (lf 6375858207) (lf 15301927012) (lf 6375858207) (lf 6375858207)) (lf 69823350956063) (lf 123709890977997) (lf 70927023841393)) (node (node (lf 100617059377319) (lf 119858042454056) (lf 100617059377319) (lf 100617059377319)) (lf 125907840311491) (lf 9445746397715736690848) (lf 3260687))) (node (node (node (lf 1695879) (lf 3391835) (lf 1695879) (lf 1695879)) (node (lf 106114751783081) (lf 16107044948) (lf 106114751783081) (lf 106114751783081)) (lf 14832738501) (lf 68727060930605)) (node (node (lf 84628054252200188107210772) (lf 12080685108) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614280873) (lf 66526963769431) (lf 1024101)) (node (node (lf 53328528777241) (lf 12215001142) (lf 53328528777241) (lf 53328528777241)) (lf 9371810785588751483038) (lf 53332690001951) (lf 70926621089857)) (node (node (lf 89464347826474012186542088) (lf 123157382692916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 98530627489893313900199942) (lf 1612349146718330918) (lf 3211553)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 138550679928886) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754527523827993837576) (lf 57731273269289)) (node (node (lf 10403111059) (lf 3441003) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 139652607492186) (lf 31339772698647) (lf 31339772698647)) (lf 8781650092566125297862) (lf 62129856897071)) (node (node (lf 102815008792731) (lf 15436128358) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504365) (lf 136903762043033) (lf 2072795)) (node (node (lf 11476967587) (lf 16644186232) (lf 11476967587) (lf 11476967587)) (lf 141300197744825) (lf 9371954918370892693662) (lf 9482770506747171569856))) (node (node (node (lf 1122439) (lf 3522881) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 12885590080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769480) (lf 136905372803301)) (node (node (lf 30238247673875) (lf 3424633) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772813337) (lf 136354877866086) (lf 31339772813337) (lf 31339772813337)) (lf 8855446076609906966672) (lf 9372026984762365821102)) (node (node (lf 12684894365) (lf 12080701492) (lf 12684894365) (lf 12684894365)) (lf 139100905971869) (lf 1810525) (lf 1153060608667254972)) (node (node (lf 1368103) (lf 128653061865496) (lf 1368103) (lf 1368103)) (lf 1450199766641705027) (lf 141302345490649) (lf 3383707))) (node (node (node (lf 1286277) (lf 3342673) (lf 1286277) (lf 1286277)) (node (lf 16040583343) (lf 126457259802696) (lf 16040583343) (lf 16040583343)) (lf 1053962173398221003) (lf 1630363545428901930)) (node (node (lf 118209782210711) (lf 3539327) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 122609976533143) (lf 132507192074449)) (node (node (lf 10671579287) (lf 16107233392) (lf 10671579287) (lf 10671579287)) (lf 69823216672799) (lf 139103322218653) (lf 70927023808609)) (node (node (lf 127005875298467) (lf 128654135607336) (lf 127005875298467) (lf 127005875298467)) (lf 1026932878448541828) (lf 130307766132933) (lf 3424531))) (node (node (node (lf 927837191354318982) (lf 3375457) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7084346957107568115856) (lf 119861129461846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436465227) (lf 130307900350669)) (node (node (lf 101715094462613) (lf 12483338298) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 66526426882073) (lf 827445)) (node (node (lf 87046200935750735069642768) (lf 13422960712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 70922862583869) (lf 69825364451407) (lf 141304359002353)) (node (node (lf 101716168335525) (lf 131953475846196) (lf 101716168335525) (lf 101716168335525)) (lf 118211393167559) (lf 128108608413863) (lf 3195173)))) (node (node (node (node (lf 73733) (lf 3522871) (lf 73733) (lf 73733)) (node (lf 3288703013) (lf 12482936890) (lf 3288703013) (lf 3288703013)) (lf 119310502125765) (lf 66528037642281)) (node (node (lf 46730922074131) (lf 3375473) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437260579666835849238) (lf 131956428636256) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 62128917192783) (lf 61030076833871)) (node (node (lf 102815008776339) (lf 16643981317) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311925) (lf 1008925627905540248) (lf 2089147)) (node (node (lf 29139809902627) (lf 92369177608216) (lf 29139809902627) (lf 29139809902627)) (lf 141300197728441) (lf 70925010329633) (lf 3187075))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 125357211287616) (lf 7449485359) (lf 7449485359)) (lf 58829979639883) (lf 136904835899561)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524816023607) (lf 136355146301546) (lf 66524816023607) (lf 66524816023607)) (lf 51132995510293) (lf 70926084202577)) (node (node (lf 14832607389) (lf 13422878792) (lf 14832607389) (lf 14832607389)) (lf 1564735) (lf 53332555816989) (lf 1720445434923434046)) (node (node (lf 30239724216359) (lf 139648178307096) (lf 30239724216359) (lf 30239724216359)) (lf 111063963566275) (lf 123709890961617) (lf 3195149))) (node (node (node (lf 1679533) (lf 3473749) (lf 1679533) (lf 1679533)) (node (lf 62125695688745) (lf 138551887888456) (lf 62125695688745) (lf 62125695688745)) (lf 5436448837) (lf 62129722712165)) (node (node (lf 7896026205551422750854) (lf 1187845) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 999917878962077846) (lf 8892402629997261095088)) (node (node (lf 14966579351) (lf 16912539772) (lf 14966579351) (lf 14966579351)) (lf 106115691372703) (lf 1135028616763637916) (lf 70927023611969)) (node (node (lf 8486322021408760414342) (lf 139649252048936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 47833655337027) (lf 129757943210180) (lf 3227927))) (node (node (node (lf 401425) (lf 3490145) (lf 401425) (lf 401425)) (node (lf 3557072917) (lf 128657222615126) (lf 3557072917) (lf 3557072917)) (lf 5302214727) (lf 132507057823917)) (node (node (lf 119309428007061) (lf 13422862408) (lf 119309428007061) (lf 119309428007061)) (lf 34638710399003) (lf 66526426865737) (lf 13872528070709319761976)) (node (node (lf 123708011454621) (lf 14362484822) (lf 123708011454621) (lf 123708011454621)) (lf 35737953509409) (lf 123710025195735) (lf 141304358969537)) (node (node (lf 128104984289445) (lf 102266795671606) (lf 128104984289445) (lf 128104984289445)) (lf 127007486173379) (lf 127558852591782) (lf 3408169))))) (node (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 119858981978166) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466157489704943750) (lf 57731273498697)) (node (node (lf 1712273) (lf 3408231) (lf 1712273) (lf 1712273)) (node (lf 103915996881045) (lf 123159932829786) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 1269787) (lf 14630469637) (lf 1269787) (lf 1269787)) (lf 1414164371814563866) (lf 66526963769369) (lf 140754200363224)) (node (node (lf 8265006124671624741008) (lf 15302008932) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96718788228421268019740704) (lf 140202833862871) (lf 141304224686273))) (node (node (node (lf 1220741) (lf 3277119) (lf 1220741) (lf 1220741)) (node (lf 11611234469) (lf 126456320278586) (lf 11611234469) (lf 11611234469)) (lf 119311039013061) (lf 128108608659657)) (node (node (lf 99516071190675) (lf 3506545) (lf 99516071190675) (lf 99516071190675)) (node (lf 104465954168982) (lf 128658162139236) (lf 104465954168982) (lf 104465954168982)) (lf 101553310987325458780586000) (lf 132507192058063)) (node (node (lf 4093878299) (lf 17046741118) (lf 4093878299) (lf 4093878299)) (lf 139100906021045) (lf 1558297154291458074) (lf 2072701)) (node (node (lf 125906229436579) (lf 109961363914776) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933595545760) (lf 106390194929471084095537184) (lf 3326211))) (node (node (node (lf 6198790635083801870468) (lf 3375433) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243183) (lf 138551351017536) (lf 12819243183) (lf 12819243183)) (lf 120410282221763) (lf 8855486620552901755048)) (node (node (lf 84023517546408279781031942) (lf 3506557) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524816023605) (lf 139654083887216) (lf 66524816023605) (lf 66524816023605)) (lf 1540282755513507910) (lf 111225898279995991999184976)) (node (node (lf 4228128799) (lf 14630838362) (lf 4228128799) (lf 4228128799)) (lf 35738356211743) (lf 53332555767837) (lf 1153061708313116862)) (node (node (lf 56628540203047) (lf 109962437656616) (lf 56628540203047) (lf 56628540203047)) (lf 55531042054213) (lf 8302034753247350751392) (lf 3162383))) (node (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (node (lf 62126769446953) (lf 15301640276) (lf 62126769446953) (lf 62126769446953)) (lf 15906480331) (lf 59930565189677)) (node (node (lf 48930482233367) (lf 11274616837) (lf 48930482233367) (lf 48930482233367)) (lf 106115288703129) (lf 66526426882133) (lf 991333)) (node (node (lf 53328528793625) (lf 12080021521) (lf 53328528793625) (lf 53328528793625)) (lf 7084410014100092207262) (lf 53332690034719) (lf 70926889525313)) (node (node (lf 89462576903014139050622984) (lf 12080283700) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630151012419) (lf 1892455) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 128655075131446) (lf 58827831894059) (lf 58827831894059)) (lf 99135754527527676485877828) (lf 62129454243881)) (node (node (lf 1234000593027235859) (lf 3539303) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 103366241058964) (lf 131956025983066) (lf 103366241058964) (lf 103366241058964)) (lf 14966972615) (lf 62129856929839)) (node (node (lf 50031738740763) (lf 15301640197) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026797) (lf 123709622509721) (lf 1153058409375531192)) (node (node (lf 2886000675) (lf 16107044881) (lf 2886000675) (lf 2886000675)) (lf 141300197744829) (lf 122610245099679) (lf 141303956119745))) (node (node (node (lf 188423) (lf 3440961) (lf 188423) (lf 188423)) (node (lf 12684992677) (lf 138550948364346) (lf 12684992677) (lf 12684992677)) (lf 7969930299079227113608) (lf 136904835915977)) (node (node (lf 810733704834072708) (lf 3252619) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 139653278580836) (lf 1515577) (lf 1515577)) (lf 132506252353737) (lf 131407411994831)) (node (node (lf 10537361557) (lf 11274616839) (lf 10537361557) (lf 10537361557)) (lf 139101174472877) (lf 14967070923) (lf 17249050845)) (node (node (lf 6641602578041397330052) (lf 123155503644696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4765294659) (lf 123710025212121) (lf 3482023))) (node (node (node (lf 1286289) (lf 3490121) (lf 1286289) (lf 1286289)) (node (lf 16040452267) (lf 119860189937736) (lf 16040452267) (lf 16040452267)) (lf 129207314768067) (lf 59930564976683)) (node (node (lf 100615985488019) (lf 3441023) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023577) (lf 122610110881991) (lf 111225898279994892218925104)) (node (node (lf 10805829787) (lf 15436144742) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 139103322218715) (lf 70927023841377)) (node (node (lf 127005875314855) (lf 123156577386536) (lf 127005875314855) (lf 127005875314855)) (lf 125907840344261) (lf 9445746396616225063072) (lf 3326223))) (node (node (node (lf 1433759) (lf 3440987) (lf 1433759) (lf 1433759)) (node (lf 106114751766697) (lf 16643981396) (lf 106114751766697) (lf 106114751766697)) (lf 15906480325) (lf 110016824881924623227781164)) (node (node (lf 84628054252196339615170568) (lf 12214255621) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614280857) (lf 53332287348761) (lf 1024085)) (node (node (lf 53330676293661) (lf 12483436602) (lf 53330676293661) (lf 53330676293661)) (lf 9371806279240076607646) (lf 69825498701903) (lf 70926620958785)) (node (node (lf 89464347826477860678582280) (lf 125356405981236) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 98531217785703672605851654) (lf 1612345848116068390) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (node (lf 1053944579064430763) (lf 139650191573046) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 99135754527527676485877768) (lf 62129454227529)) (node (node (lf 84672462880915) (lf 3457387) (lf 84672462880915) (lf 84672462880915)) (node (lf 1396149973103861798) (lf 125359358771296) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1712209) (lf 69826572574799)) (node (node (lf 120407194837147) (lf 15704563818) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504349) (lf 136904298930377) (lf 2072763)) (node (node (lf 11476983971) (lf 16912449553) (lf 11476983971) (lf 11476983971)) (lf 141300197744817) (lf 9371950412022486253726) (lf 9482770506746634698944))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 47830433718291) (lf 3449251) (lf 47830433718291) (lf 47830433718291)) (node (lf 66524279136309) (lf 138553901154406) (lf 66524279136309) (lf 66524279136309)) (lf 8855446076609906933904) (lf 9372026984762097385646)) (node (node (lf 14832378013) (lf 12214919222) (lf 14832378013) (lf 14832378013)) (lf 7084401006900703232156) (lf 53332555817045) (lf 2089087)) (node (node (lf 25841275035683) (lf 131951596797976) (lf 25841275035683) (lf 25841275035683)) (lf 13356277955) (lf 123710025179297) (lf 3211529))) (node (node (node (lf 1417349) (lf 3375445) (lf 1417349) (lf 1417349)) (node (lf 8781505959783715651750) (lf 128656283091016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 15906726091)) (node (node (lf 6715326495144419672198) (lf 57349) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 122060287959238) (lf 132507057856689)) (node (node (lf 12819095707) (lf 16643981319) (lf 12819095707) (lf 12819095707)) (lf 96114251527134608856825886) (lf 1135030266232520908) (lf 70927023808577)) (node (node (lf 127005875364007) (lf 131952670539816) (lf 127005875364007) (lf 127005875364007)) (lf 1026932878649892996) (lf 130307766132901) (lf 3522835))) (node (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 123159664394326) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436465223) (lf 130307900350637)) (node (node (lf 119307280507029) (lf 12885426181) (lf 119307280507029) (lf 119307280507029)) (lf 7084382990303170461848) (lf 53332287332425) (lf 696373)) (node (node (lf 87046201075363972919820304) (lf 688145) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356162593) (lf 69825364451359) (lf 141304359002337)) (node (node (lf 128104447402149) (lf 136351522422836) (lf 128104447402149) (lf 128104447402149)) (lf 127007486189767) (lf 131407143297191) (lf 3227941)))) (node (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (node (lf 7315267629) (lf 117660227125306) (lf 7315267629) (lf 7315267629)) (lf 128106595147973) (lf 62129453998121)) (node (node (lf 46731190509587) (lf 3408241) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091735) (lf 136354475212896) (lf 105015777091735) (lf 105015777091735)) (lf 53331750395977) (lf 61030076833839)) (node (node (lf 120407194820755) (lf 16644087928) (lf 120407194820755) (lf 120407194820755)) (lf 95509714830349899516968988) (lf 1117015867454455960) (lf 1925339)) (node (node (lf 55528357437477) (lf 98966247473176) (lf 55528357437477) (lf 55528357437477)) (lf 141300197728433) (lf 53332555800657) (lf 3195139))) (node (node (node (lf 40134926082057) (lf 3260741) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154468903) (lf 126456722931776) (lf 3154468903) (lf 3154468903)) (lf 58829979607107) (lf 128108474212521)) (node (node (lf 30238650327059) (lf 3219847) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772715033) (lf 138554169589866) (lf 31339772715033) (lf 31339772715033)) (lf 6241820693) (lf 62129856716849)) (node (node (lf 8117414157133615939732) (lf 688135) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244535) (lf 68725718605909) (lf 1720445434923302974)) (node (node (lf 56628003282983) (lf 98967321215016) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 141302345474265) (lf 3244301))) (node (node (node (lf 918828892453732484) (lf 3359063) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 62126769446959) (lf 139651399532616) (lf 62126769446959) (lf 62126769446959)) (lf 6241755205) (lf 68727060930667)) (node (node (lf 1253401) (lf 1089553) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 122060220711062) (lf 9445818464107209818288)) (node (node (lf 14966841503) (lf 17046757502) (lf 14966841503) (lf 14966841503)) (lf 140200686117047) (lf 1135030266232406172) (lf 70926889590897)) (node (node (lf 8486322024707295297670) (lf 100067638165556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56629748359235) (lf 129757943210148) (lf 3375385))) (node (node (node (lf 663569) (lf 3514795) (lf 663569) (lf 663569)) (node (lf 11363464596172608667668) (lf 131955757547606) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731147) (lf 139104396091597)) (node (node (lf 6789122479188201341064) (lf 688133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064422427) (lf 48933972287513) (lf 141303956185305)) (node (node (lf 123708011454617) (lf 14630920282) (lf 123708011454617) (lf 123708011454617)) (lf 70922862469153) (lf 123710025195727) (lf 141304224751857)) (node (node (lf 101716705222793) (lf 105565330604086) (lf 101716705222793) (lf 101716705222793)) (lf 127008023044291) (lf 1071984270166769830) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p1095404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de4489890b1242246428288fb1716239c5d38b829717008400e8b6303822e2a5b4cb69165b23ac5d48b2d12152da63a484e1004200745f488e71752242c3c5891904ce0e1c415882f0f6a1eb446487ff16d207c430f88fa97d313845a08ba70c7a23ec487850512161e0437689208d0319fc3404b3d8f062cf2427c71712411b0e1578023003a0b1416588eb11ce2c4c0e787091226180c32288fb0d860f94427888c96db1c245be86030c8a190c48988fb12320f94590c6910bd5220e11881b08d87180c0da81cf0c8a244c47d83e50bdd174e15780df108e174c47582c911ce2c8438445d39106211c3fd8023004200745898b85036a0d6c38486031642239c0f58b6d122618bc312862b11f6243c48c84190d86174a5b6c8d90036179c5b64b218c06008c00e8b7d0c8a2c844894b4396861cf25f3c56b0e7e23243da88750b4e151447f4be58d2218142f64be387ca131a5f0c359054d2e260118021003a2c4c16c81b50e12180c5c781ed171223ea5c8cb9117092f7e2b5873e97bb13a447f4b1b97961c1c475863b16352f6e1fc85f897b31cec5ebc7f910e92046010801f003a03cc13f88110fc12f56492877716792f4e5c28bc497a3094403a4bcf90b616b43d68878979b18ac3834bcb85b21c2a23dc47b0e752e3e010801d0c0619145c74bc985d21c2a408c8c510212eb6011801d0c062eb420c84a512312f1e2be84d896632cc43854bc58dee23aa5e0c4e117811a06340805e917722ec3f3c87f0fcd2d5600f801d01e62d543ef4bc391fe140427d890b0f1e24725d0cba112492f0647f84fb09fe242c47d858717712efe38386410c5e2eec48c89130d221cf25c5c1ed04ce20045c58386974b2e9448e4bbd8c821c1a5ddc8cf0f5a205c14b4b698e922da439f89130ac22ee61fc84dc976f204c465882a975f13843838baf176b23ec27f88fe975f06d45858bae916b1eb445a4bb3974a24745d5c77b17552ec645a88b7105d2eb63158643175a244a5d7c9130c8a2eb60e088e69757242c5d4c4fb11fd2e9e3228b40974b140447f47778eee1dcc485850712392e8e14b88ee920f1c544834ba18e3a23ca5cfc349052d2e7628684d89737190c48c4b9985be1e0c38488dd00360cb458982890756064c0fb822904ee18d40d84b978f6a232439f4b95865a0b4c1d34b9385c2079c4734b9191b2006c58982d904a21c2447f86f3121e189431e81db0026064c144828d066a02b25a4c78116912e3e0f688e6971b20041c08b8b8f5e20c25c4c41511ce0f940e78912970f2c645c2c2d9054d2e0e37888ea97031ebc4004b7f8d0a017a5bec63116f70bc43844b798e921e3439d86971231230e46288c296ef18942fc4b758a1a2dce3c78706969f1e0c5a4c921167f1bbc47f4b2d8f022cf235dc63d16351676010801d052e204c3da87fb0b3a239c59681ec8b3b0a5c40c87af1116204c3da8883108e008c010801d169e17b459f88f705e21674322863d0c8623ec487891908321aec2e94b3f82e22cfc485863d1692243a5b8c2e116d52dbe16f88d900362c4c5ab825116db076c009819305120a3419580ac95f32be44644b5f96be242c0b888f705be0d7c1534b6b839e0aa25b4c7490f161cf4348891896cf162426c4b6585d21c22596c6030c1e185448c88fb0a221c1c3c5878d16592d8e301860f0c2a246447d877916c314443834b5f8a1a2d762c384d896b7159439f4b598ac213625abc2d3054d2d563da8813052d2d4e2c784de96a30b841544b0f8a1a2c3a5a7c603167e23dc17887090e1a1e3428889190c1a23ea197c32f00bd2d3616a82a896971e0c3854b498a1a1bd437688eb12420bb45a3c7810e152d1646288588b3b008c00e870d0e121434288877d0f1a242c47d89251232129434884190b3a2d0e3fc884696830bb43864b3f82e2242c286870d0e0e0bb43c088eb167b1bc44904b3b85ca080e0d5820296731d4c34886fd0e7a22c43fcc8cb119107260d582888007236c00188d700c207243e588af0ff12cde16f8708966b2cc43844361855a237446c836306c201d2599c2df0e152cc61748b18965f1894383484f882a1ec63d8884e965b23dc0b8890a9657131c594c743164f218c45b88ce964b0ba43c687088b3b1cf43a187490b3a1c1c286890a96470fe42fe4b2191f60f9420a4b1f898e2c761ec85fc96371bd44874b1991d61bdc47f4b17923a1ba447f4b15865a0eaa589c2d905512c463158b0f8f161c1a586c71112412c2e1fc862f0bf92c264658884960f1dec28c870a960b17842ef846f0cfa017a581c5e10bbe11bc1e84aff89222bfa580c65d0ca52246465889095ff095403a4afd83d22bee4428af991961fea57bc0c501862bba57ac5ed15e72064578c8a511152bbe0e281c715db2b6c0024aeb8336178a574c0bd05312b9e0e082968a27144c26d47bd809a05d43de88bf0fd91f263e48ae5809a1e863d087bc95c71a2c2f6479b8f360012570c005009a1e6c45e87ba95bf232c4094add869e1cf256dc0610f3e22fc3e44ad9814e0a3a56bc7c900c12b460e785fc858f1ba453442b7856e0b1c56881ab13fe2b5616689c095a729a43058a6c95a30b1c16082bd03562712163c2af05120ade15b89ff058e277a15bc2b7057a278a567cacf15a229842768a6495a313e42738a76959f29bc54084e3153d) (ReplayFast.packedGroup 6 0x242c4908be7124907260da82af0596239c0e7891303ce0cf43a48b3f12421dfc3b98919124a1a442b58bdf1192233c3da87ad105621d444488ff0b5617b437986c5121e0e1418581c886e723ac1628b3d11ed0c7644288cb108d000e00080bd11de02c407380bb0006037c47f8bc517222012001c00303cf2d24485400391de000c38181e702e22d3a0f3c749003e007407987df0f6a23240f388f70f061df4490892517be1bc42fa41e7803a007c07987e30f5a20bc3ef87b511920a9c3a4833d07062f7c492877306ca248418988f2800723bc001817111ee1e0c3be82df124224942b586f111d61c34301877d124a0b7c3a48021003a2d5c589833d071e06d439f8289119207dc3da88e70ff607b2001c01d003e03cc3f287af10021f8c3d688790fbe1ed4464874911de079c47b877d0f1a0b7c49289190e1a2f842b588f30e7e16ac39d8b7906a212943488003171e23ea0f3c01d003e03cc3f287af10021f8c3d68879105e1f7c3da88c90e9223bc01081e711d6204418e89210efe1dcc48c89250ad61cfc2d5873b067a0d2c1b9849d0d220a9c0018b9283cf008400e8b8516260b6419e81b50e1a0e0c301830b03da0a240fb88e68003240c07380b1000203940f388ff178a0abc38486030b3a23dc1ba851111f623fc286890b01be008c00f801d109e130c42c87ab1092106425289190c8618ac4738b6f057e23ba2cec8ff055e0b2c47387090c7a2d521bac2af0e15079e0f3850d0a22242c47f88fb0b3a23dc15d82c506ea23bc2fac8eb067a2e122cec7490046007c3c1878d0b390dd60f3850d121623fc28888fb0bea249415d82cb11de239c5b88375122517d63a48023003e1dcc3bc859d924224642a284a506f32f3c26143758e9207ac48c877f100907ae011801d094a18343488b430831079e3a48023003e079c47b878f0f06242c49088ff0a8a130c42c87ab10ee2d642d341e791ba236415d82c5059623bc47588e7170a2c4c0e684db09b2123c0af80748003240c07380b10046007c00e81eb00021434288890b11fe23ec1ba833d0b3a23dc0b8837901e6079c492459d8b4621643d5859d170e23ba2d1c023003e241a1bcc33d06922f4c47743758a2223ec47f850d12160de44928b6911ee008c00f8375109e130c42c87ab0b3a2d7c477459d966a166e42487fd0046008400e8603175a07b420c88e7094a2e6a1bcc50d121623fc28888fb16d223dc011801f003a0de41ba884f0b46130c42c87ab109210643018b3486f3143448588ff0a2223ec011801f003a0dd442784c310ae21643da87ab1192212439f85610b362c6c20843758046007c00e8b2c800307ac0008b3111ed000648180e70162008c00f801d11fe00044928b5d121605c407981e78fc21eac42c84c30a8a2c32000c0b101ce240c0f5859d02960cf446d800111ae0d2c1a488ef018e0a9c5e582e1055a1f7447588e7036a1e940f387cb0f6a01844648b590bea244c5b3837906ea20422fac2ad09b617d43834b558de6243a2cec8ff0e161c1c37b86f311d6243c16c82ed0c4a23bc4738913038216745aa4b698046007c00e8171165b03cc3f087ab10b2241e261884f8a8a14dc48389208eef0edc20241eb9206039c0588023003e00743a481eb0eee14342888703121623fc47d884f11ee1e0c3c68921165a2462427c33d0046007c00e817101e61f843d58859098615144908773124a0d2415388ee8eef2d3c0738023003e00743bb89250ef61dcc485892102e203cc3f087ab10b223fc2a284c28eef07ac0a5833d0e92240c07380b111b6000446b834506920d2c47988ef018e2e1415387dd055a23ac17087a5036a239c3e581e700c21ed42398b5911922d9c4898777121605c4408831d109d2d9e350873a83d707ac5a7cb4f11ed2cb62a284a5098621643d5884910ee104459685a483d71d2448180e70162008c00f801d03d61434288890b11fe23ec0b880f30fc21f8c3f287ab0f5a1ebc42c8879109a130c2a289210efe246425285ab08222cb62b08b1b87b2137a0f5c74901ce008c00f801d03d624943bd87730ef2242c490891902e203cc3f187e50f5a1ebc417884d070e0e0c133831d11ce23ac5a08ba70c0623ec252841883d7240c07380b111fe1d240f5880f92161e04402c6ef12411ffe16c870c83d7007c00e817101e607ac3ef40e797ba039c5d2427f8cf6017a074c7b31009039e27080e711ee2f0c59840e781ce23bc074827e8eef237446c81d7101d0d8645b87fe84ff138458d8bb481d3039c477890301d202c400088d70eee0cf40a58b85018e23ac3ee87a50f962f5419e8b8511d61d2427088db11ae0d2c1a2806111e611cc1b082a7036a0b8447381e70f6a23245ac827f0e75203e5b3807484ff1a5c48c8ba90f16242a0f3c021003e00743fd880f03ce0dcc13f47778eee2ecc49247778eee2cb25b1c15f04a20db23bbcb1305b213843868603036a1d24010801d17d2239c0f687fb03d71ed44648b590e7d039e48180e703d60cfc1a48ba083d713840588777124a2ebc5e0891311fe13ec27f890b11f61c1c2c386410c8a137448c88e707b207aa3bbc4e10e0e1ddc3ad89190c822ed23bbc0e9175e13845df8bb481cf240c07480e701621ddc1a48bab124907ae010801d16c6099c0f58afb0bdd1dde3a484e116d224945e0877b0eee)) (q (ReplayFast.packedGroup 6 0x2ffe31285fa909321245ea4bfd97862d725fdc8d10d9a2d3e45288a2909321242c380870106013c0298b4f009e014c3c0855897f319e404380850efe2dc631a86e2969f17342ac48498b0e2d3c2cc85bf16e221245ea4bf7835618a42f04bf3868a1cf25b8c97916e22e644ca8053009e2d3c2ae851712ea14644b089790b7e13844bf86f712d22c544b88bf317eb1c444cd4bf38ae62fb44b682d90e1218d4312899113161d6c5f8c69107ca2fbe3e5873a97db02f415d8b6d06922fae5c58298962b021404182e916292fa614c8af7052d2b6e00281bd15b52f9e31086fc97bb2f5c2d3487d90fe21f25eacb9913292f4e0b88b6d0b4e2f3e2cd8874978b070414d4bc38d8e23264648bc1919622725c4c8c310ed222e0418081019a1ebe17181028b5f1a2c2f5458d91161ebc40c82968b0f014c0278b890b5e161c2c68558977f145436145af80a6013c2d7852d0ab11eb644487ad119e1cea5dac08701022ece1fc862f0a2210d25d7c5110e192eb60b885a6974b07042f64b9b89ee16c625285a48b5f266c4bc85610b5e16c45cc89950e161c1c5cd898b174a2da25d5c75b06922eec0f34ba9919e205e45b8816974b0abc5e586c317920bb44b6896112e225941a486f3130e18ec31a8975132200fc3488b8315f21d0a5d1c8cf174322dc4444b9b8e0e18945b84b998dd225e25c9c34f0e852e4606682dd02052e3e02788e1019a034c0564b8b90ce21fc40d4b8980ce018c029804f0a5a15743888596970f1bbc4cc4b838c06189431a898b132207045bcc26703dd2dc6379898696df1bdc4bc4b6d817a13225b4c6f712d12d7e13386c896bb1a3439d45a38eba168a5aac2ed0e112d3e029804f0ab12d261a28b5a906b23541c187b38f6620d25a1c69b0bd52cfe2b5873a967b05c401f82cb01e52cd63b884a50d9d2cc634d85ec965b0b4c1d54b1b85a21bf21e1c3c307ba105258cc0bd162f0cfc14c4b0d8e2a165a492c62b0efe1c22409c81311961f7a489c92911ba01dc04e80a115c11e7e45f879e8f931f24030490b817a0a6a483c6f312f123ee04e80ee91ef1a6c14a434782d20d1c1c347bb85da08223cec7bb00991e6e3ce879a8a27083410885270a4a042c088843f08762b82198c0cd0a250cbe198832e91e711ac23485dc91b71aa40e985fa8f4b10043d248d7822e14ca441c46d07a1217e1ff885d0bf2137c35486a701aa01d242ec01707fe17e42fe86a903b1216654b850d14f1213e4278a510a1a2932427c5110a2e29da407c80f109e271c30c8a52909f187c30b89d0909b1aa437048498106021c4be89830a1a1732407c80f1551209e4c88759133520463018029005623f430d85e11221203e52c861b13ad181e3038a550c36274a303c6070c12271a402c7110e2a2b2c2b28a9090030cb414547fd87ee17e23eec62d0bf51ed6452884c8f4b1a9c2fc46bf8cb6177233fc5630b4d10461a78bde852b0d2439e41eb85de1c22072c91d01ca07ac157800111c602c4011801d0e121c2c30184e10a36146428a88ff11f6242c48186f70de623ac48786350c4a246448984a507ca106442387b5110a17bc0da82950f490df60da82a883d7039448e837d03d623ac37a86f1121e248431e878311ce0b0c47b41eb8e9202c447f86ef0de62484487877f0ee61e043c1863b0c4a2464492890b11ee23ec48986bf09ee07aa1bec749055e000447180b10046007438684e10a36146428a88ff11f6242c48186f70dde1bcc4758921121e1dfc3b987831232249447b84a50d7e07ac2b58bdf122623243da884710ea227420c84110b56187c1ec837d11ce17e40d586890cfe177a072c91d01ca2c6233fc65b0d95168e2b581e786921cfa072c00111c619fc0f385a301ca1b0a3e7c56b17be1f2e59384c68f5722dc43146c385de1c2a2facafb03d9168e17784e10e1e23fc27285f483cf19fc00088e30162008c00e87490b46079c28d85190dfe23fc47d890b0dde24843bf87730f06246449288f7094a15ac35f873f03d6232446789130f6a1eb442388170832104430f83d911ce17f40da81cf1745079e0f3867f0b461d2400088e301621ea447f86ef0de62484487877f0ee61e0c31d86251232249436188f68f530bbc38645a391fe138c40740e58002238c17787090162146c28c88ff11f6242c07285a28b37232c42f40e590b221743d587af0b36039447747a5962623ba33fc00111c60bbc05889030a2a1c2c38687490cfe2cfc490877f0ee61e043c18919124a242c47b88ff0de6243c31d86250d8723ec48981eb0d7f0cf41a48b8511dd1aee13381f08cff240c00088e305de1454386870b167e24843c0890b11fe13dc2fac6f311f618ec48745d38f9a226c413459d835618e42ef4373866a0ccc1b9447b87ca17aa1bac47908f50dce33f805e83930c84144400180022c5a073c0610f521f3a072c801109a2e22001c741070e1afc2d54001800202f447780e70162000c15780e503920dcc47582c911ce1aec38443738162000405e88ef00060abc07380e503921b0c47b85d30f6a1c2c464888501be006c5c28b130e120d6c1af892516da0dcc4858b3f12420cb45cc82890b82064c39a85d711050dce5c2835f124a0d741ad833d11ba16645ef874f12420cb45cc828b0266060a0e4c3730e922e14589833d039223dc3c787830efa) (ReplayFast.packedGroup 6 0x294428389a692472a7c4dc850514b501260408048922f245c4e082bb1339245e16582b9134119a632f8669154d24264d680bd140d241606982a691eb00ec01c860091d3267c17189de91cb0a34145822f0361237e317870c91b30cfc15c8380889f113c1de48cb8c761c32462c17105960e2245fc33f0572070414b8bb70701182e3058b38917b1d3c59f48b78c0a2c8200cc91b003122be48288c4915b240445f48ab91f222f2452c8f1116d226e49188ae90ff24344564871923e22aa436c927114921ae48b889a90cf23f443f485191da21c241fc8e510d920e648a886a906f2444433482991d2214203ac8f5107d012e4848838806b237c41b4025804a00d200dc01b10510126012804a808f00940234043804a0122016c0790059010603c8040805b00b40214041805a0102008c01100e9003e0078074801b003403a401992aa0062462c945003122fe4a08018917b24ec00c48b7926e0062457c95d003122b64a480189157256400c48a592be006244dc951003121fe49e801890e324d400c486d925a0062435c94f0031219e4a6801890a324c400c483f9272006241cc947003120de495801880d701ac00c406980d2006201dc03b003100e601c8018806b00d400c482991b20062036c06d003100de01b8018809b20a4026400590520012030c89b00c11e9e44d87a69047226c41f47a3915e1e8a3fbc8af0fed1ee645787b8903f22fc42847f5917e1fd23edc8bd0fb51f3645b87cc876b23141da4191918a0642047c8c5011d2026462886c900f231440f47c191961f023f8c8cb10d5090641b82408f8b20dc3e247e9906e208a3ebc8370fd11f5643f88708fa721fc4334225914a089237cc8ab0df11f4645686f8876b20e41da424190120902112c807044906463f88190811f1f4c04747cd8faa023a3e2c7d7011d1f063e8808e80c31f34030404d8f8a01323dfc7bf00991e9e3e0804c800b1e9c00247a38f4600121abc69106ad2e0e15c8b8290bf004442f485d8022217257bc02f15ed2bbe0188aee985300ec61a4c258eca30a21b9c67906e523de3ab88f687e30bd463742dd85ea318a135c2dd1849068e03e826a82e701ec0b9417780f605da0bac07b02e9008601081a2818f00bc06343ed80660fb21f7c03307e10f2601983ee8047008c1e444a780fe129a021c01d0085010600e8040895301fc25440a5803e02925d7c63b175d072617481c8962b1e0c58a446b810e11aa445c51511151dde01d8776910700ac44144b7810e12da203c03b080d100e01d8402880b00ec20243d380560f4a025c035009512e604384b88963021c25844b5810e12d2259c087096502b601380ac815f009c0574277810a09da13ac08504e906060418180830f020c0c34047806a011a0c4c0830311012601a80488307020c0c14aff80762bfa06bc03701ad036601b80d881b700dc06d41d98072076206ec03701b90f4601583d084f3021413c4185810606120eec03903b9077e01c81de83b700e40ed43d580560f521ebc02b07ad06ce01481b2836300a40d841af805206ba60ac4631829321631e870c990719d42ef4c8182e20b141c14c7f94ce1b9c5374c7d91921cf263dc6db090e1b8a63cc33d0e7931de5b689a898eb0edc2fe4897914a225a58ec1b5163931ce1788bc098e31fe45ae4893918a224a633c3cf0bc91f1e3e3806098af1b945384c51882e10641d783c890e715c439f45d38ba629bc43982e518ad21ce2e98c508f87013443987c2989f14ec53148a38e9a12945e18b3e901b096410447a19146229443d45d385e2174c5e08a670e2e31222e9c78314e2319c1788c4f0ba51e7e3cf800484d309a402687a1101920f6457883c98df1914636c51b0e1d31ae322870898d319745354c678de2279a632c8c90d91318e022851b0205318605e89a898bf1a445344c5d8026025418487210429174e53386e70dda29bc3c18a70838b07142f643578d261a5403085d306ad316e233868698b31a6c39d4c578dd6279a628cc5114dd31563218708978318f43844863916e218c264488597822212629c645175d314637386eb14ce279c627c1ab03913136461889e98970f3c2ee467d86420e8a13fc67d04fd31263768a70988f073c1524889916e22242f646198c322d7a622c34f0609310e56e873d18830d144ff4beb83aa0ab21b5c0bd17d630f21b4c36b00de0da261fcbc315b930f605e84f3099530ee601873c987317c444488b7119e1cf261bc0ef01da05c44e7803f14a130d6201848309221b72619c3090e42093c10a4c318aa6155402f4c2f8ad216ac23b84c6873b0e741c782a4866f016c02e8336985b057c1b64c2b8ef21c1a614c4a50d16183432f86c6984f0a341448139015930961ae80cb054d308e514831314812c0e581802b0bc111ae23584b098430ae460fc33f052d30763218b5498371bcc4f34bd180722f425dec5111779306631a85e4982f1bdc37a8a668f8f22f43e34c158772114a1b9c91106e627ba609caad0de629c2608c9ef0dee299a607c7111809303613386ce90b722dc42d4c0b96de25a23f1c8b70fc5300e60188d098131df43854c078dde25e2602cb8712f1212e45b884a903b20dc40e4c0395e217aa100c1ab0401300601f89649093131c2f5883195e221922d8cb4f1061157627585b0809f013c02988490ab9))) (q (q (ReplayFast.packedGroup 6 0x3cc377889b1b5e00642528cd9097a16b26d7c77f1799345647882971ace23b46c888f9004e002c00480070052363448f8daf051a0a3c48682ef0616345441f4daf9ace23b46c888f911e2009c0058009000e00a4146828f05da0c2c41483810382099c48a8b11123536b60de87c89b570f940e08691187136a613387b9894a1b322bcc21d070101063dc804087c315e41f084c69b4f1a3439e4da58c621c326d1c70b0e0e18f417b481381de204c14d4da183b218021aac35501720a626cfc00b0012001c456438b851a0e2c1474d9d903a0a6a6cdc2f3160d364e56f829a9b23002c00380091b22226c6c9885190a2366637b88ac9b2f244400580070012365637988ac9b27009c014832d051d364601380290dca247c37888ed05d20a3266ec24904ed21ce1a18cdc86a70d4c439455d8ac61572094c38702520e0234bc5790d2d363e2b18d5e839b07341ad82aa90e321c46c6c6e91201362e37488709b1321c437488ac9b0f14346c2c78f1791360e2868b469b031ec44194d7f8bf235f62fe86a903b135ee5978d629af300fc1e3882f109610626bbc2050412091413c4d7585ea1c2a6b9c5cb0dfe171a46cc26711b135c644d86ef120135be1f285ae9adb13a45f64d6b8ae62fb25e7cbe3179e2e6a6b4c8511acf1bdc4804d658dde226a6b1c6f3122135863ae856b0cd1357e3b8855c8cef19dc33a805e9abb132c41885ee9ab70f9430a803f0bde0c7618e841686ef070405e83e50c2a00fc61e886510d22e043eb881d03de03c41bb829c9ab30ccc19a805e9aaf12bc21a4d55876e101a6a9c3130fe135460d585de9a9f099c30e86cc9a9b054c0c0487f9306003c006887e9a970b641524d498efa333206bc15501ad05360a68ad69a1b1e346864bef801e004401b46978d2e0f845f74d478f1e2cca6a2c73b16ba1a445584ce38f1e1a6628b8ce286a30d4434c873c96ff1a0c5bf45879a8a020c04385870b9d2e460bf850f1721351604180870b99350e38a8a749a83129c02688549a7f18ac3864d3d85963462660c505198120f6011883d0f7d34ee1658171070d34e60dd85ec9a6f0d1468a4d3587ca103a3dcc7b90f7d34ce3d98880992b32542074ced833633b21eec3dd098d34c611d81ee9a5f146c4654d2d8cda0892601c5df0bc618ec1e84b678d420f8c6018b669a57098c33686c892a301fc4a84c958b36211a46fc51b11bd1ebe06685150f5d0c361a2830d192934a61a2873e9a4719c42ee47a78a7a348a0b9c5a70b4a05140b984a30f4d349e1a28c81861a3202692c4eb025712942ae812b0b55128625086610d8d348e085852688b7149c22d852a9a43187c66c47ef82b2025a030c17300c21fba660c03f082e330420c4bdb8c4e2f6a664ccc915ad347e33985e29a3b2bc42f84d1b86a60d4456b4d19868a345e1898d1582e20e0a4b4c969001a00440078850989f15146274d138296051c0784d11801e20a265bc00f10e115262a48cb69a1f022c2644d0d8c6a2cda00fc7ed15ae05cc00ec4990b55000600f801d000203ba685ca0313522984684c5151975341e2bc87cb16cd34166668a0486eb15bc1ba4d0393ea1a444f84d0193e61a344fa40a1814203ca67fc62d17b533f62b584c899f72a743468a9a818f02340634cf996ee0ffc5814cf797761cf267ac815119a0a6439f8b5981622d62679c51b19c533c6524833f142d33be0ea840119b533b61df85e286eb0dd42d24ceb92da2584445897c99d314446204ce78d2228fa672caa90d1a2a9a671c63b0e0d33361798ccc99c3146c6204cdf8a2210da66ec30d02d20e0a66dc011001a00e266cc03f0831335e31185de99ab02f44dd4cd383822eaa668c6270bc1333e35185f8999b14543854ccb8c4a18d454c8691153933262a3854315c9331e2a18cb6998b28f43128a3e9987129428285a499830ebc1f74cbf894a1a343634cbd836e1f1a65dc0cd09b132e60df81bb15d932de24f85a4996b17842ee8231035d32ce47984b09963099c1c04caf819a0a9a656c267118932ae0e08b3099532aec2528a56994f189431a8c93094a2aca652c87d0b4921be410886f0a260c0a651c69117b22e6a650cca114ca13945284ca189c613ac5254c9f964e1cea64ec7b311a9326e1f28848993318d42ef4c97869e2b9a64ac26705860e02649c6250c762952648c2f30e1d323e1a78298991b12442014c8b96da2842644c6790bb9321e12e86cc844b0d4c1a887c8833f067c1878261041a0892637c2e30e152b860888ae098c7058c1d44c418c5e1c1a61ac07f00f616aa4bfca9714f2158c544489192fe0044006800f00951fc613388be800b001442046678fe222442898652844b199c1124b3985c61c223d3c7a70fdd0f26019847d07922c86002884492bf27ac2b189e892b325644ae8a870ae629da4aec5650ad629d24accaa3150a158c54a4805900a2a7a242c485091e10d24aac33f06260e024a8c4a3093a1f224a7c0bd0999253612782530331252631685f88917123c24583bc928f00ec01b84da928b26dc4d98c25134d19a649e866892830d141a789fe927b1cfc49b8c40927724dc5088b5d141d24e634586508cd328640f389fc8ccb19a455d8665155124de1a7873e926b129401f8416926301bc2ca492d8052009c146492b97160a6a491c9231256140c28489ae9257) (ReplayFast.packedGroup 6 0x228446781bb16d1088e5b78968837725e44c58965120e261c027898300ca088c4b68ceb05b2222c5c181a703b6372c1528b8f067a0a2c18581bb12e21dc46584223809e260c4bc84f7094a19f44b08dfb057e013c4c1892900ee23743b8826702e2303436683470b5a088c3498695199119f628a86c30e9219f44b882670d9a1a2c348898d0e32266a33ec5150d861d241778d4913361a4439e8add067a19f44b74083973226544bc8907130e18f44b28c0b010633ac15c891299d725e44b284c519d60b2c489c97103772c545c340838c062e644ca8907130e18f431284c51816212c40b83610fc6013c4c1897909ee262c4b284a5010625b467582d9111600fc66c83c507822e0c0cd81a703e207b46e58263037602c448980ee9707309c6f180131b95020e48389870c7a25940418961007e2e0c6fdc971162a3012041c907130e18f44b2862513160704041808105de145408180b1053537e6388899b009e260c032806300ce26346fbcb5d0aca35526fac635164932fe30f8cbe829b2b940a64df3862623623ddc907130e18f4042808103561eea6f8c1ab05ca0a226dac3491b6936766ce888e9bdf189438647b7809e1edc4c1454b859a1bf2134c54b04d11f7635287dc9bdb2e8c3a047b789f225e2111c21f04460e2200ec56f003900b63db802c9bd7159439d4cfd89c633f2304c2b90c1207042f6888f103a2e7a431c863119d31f63468c7d0c3122260e088889bd31d742b281e69bcf0eec202400386921d7443487ab0f6621e44678002929f15ac2778ae91716253a027c04f12f137962b98be29ab30b8c3864b0d84be35622bdc0b1170902ee05d857b09911aee01f82cb0d75013e0278b868d7f0efc35f404f809e1e045ea4ad186922ba22c3c62915a1153e37b8968809f021c041804f0b96161c03180671732265428687111619013e2a7804e9bc70a340488c269bc314dc4484ddf8a4a193439d4ddd89e2326a6edc1eb0a3937660b88bdc9b8318346e04dd78ae622426eac6f512d1374e14285de9ba30414081809101b9355638a8890886f10d46aa84368cfb0214041867c9b9f190c17087089b9b27f45188cab145122fe13388bf141e285c34583450e7a23543d983809b970aa400482a6846704ec4418015015904e61468289027208ca191c323064a017a6e4c28d0512177c2f0813908de08ce119805e9b8f2c242f54dc585da0bbc02347d58faa234a6e1c25506de01c435a4dc189e6326a096c5330e46053c09681209b7f198421d86509b7b25b4007800d002222926ddcdb9148e1d5c5664db98e961d8c5244db78bf617e41f981d5007520fe4b0800f0022003441f4db585620a5a2a1c4a30a86358a6d9c16f0a8e169a6d8c9e513ea27a430683e510921a2c4f94d9f95ce29ea6cbc42b1105356613287c8800f001c6ac4bef800e2fba5bfc00716fd19de003867699df001c6774cdb800e336a035c00700d501a60038068806f001c01b406d800e01b201cc0070071251e00389468077001c01d48f5800e23d213fc00704fd30c60038c30984f001c6134681800e1a02197c007065d2c160038b0480bf001c02f4d958d16326a6c8c5730e75362e23184509b1304c40904227844e084a6b4c0071ad109ce13987831b1111e609d80ac84e7001c139832d00d611e46c582e505ce09dc02c8229015a0a3a6c5c47904e60cb4003806b051208a413b81fd115a1c246c54479800e00e401b8d910552001c23c806900d635ea6c8c00708f201a403582d31af71c446bd4d71865a0e4c6b84479865a11e41d24d8d8de620da6bdc71706dd09ce139847985d23622139c0070f0e0cb40348039006e01ac6bd827304e2363439a871708f222b414583a7027602b407c8bc91b15363633c81b1051135ee3c3832d0e2e11e41d24d7182660a2a23cc71105520dba100c2e50401053623c814c9ad31a2434888f51071359e2b584e317d935966ca88369ac715ac2d240ed817a03b268ac641125b145c38349278a2e310248fc57316b9246e2b184c6922b2b5c2a08ae4922309141d4490d86ba03621bec0b106f924062b984c891f305c407648f181620cf415348ed8ae61cfa438c563099100ae3c187088053091c13c4027819a143c5e3400b9062132a004c25103b5001e00580070012363448f8d690056009c01482d9051920b6461882c90232e2c265402b80160024003802b10e10dce38e807480af1da402ac711113500ae6b388ed004e00a414680550e0a00ac2f08d9680ab359c4768d9111f223c4013800b0012001c0148055067e01d414783271ae101564088d6711da364447c805700aa009c0058009000e00a41b9828f1202226c19c87510e3a249a480c81106e6002c00380091b2223e448080190eb61c4449349019b1a247c6cf881106e61d244708d6291fb13a45b648119ace23b4157892c86e7359c4768d9111f2009c0058009000e00a44088817105e363448f828d051e0bb418588290702099c1b9891a91c318d438343738016001c00488ed004e00a414788e10056240437786f3113624441b98c189023002c004800710e234544788297036a0a646b388ed1b2223e4013800b0012001c014828d05da0bbc414883f038202f448a88af161623f44088901121a35943c08d7a921b00fc27f883310fa20bc42587e300160024003890d02e2)) (q (ReplayFast.packedGroup 6 0x4465b446f800606ac6a885e108de04e25eacac70692290a5e8ca0903822a625dac26703de0d84417879897330d2414c4b8f8d22183461d4b878b5e2bcc14c4b718f162ef2191c00306452dbe09e833896d3000c0088d10966b000c0038679189523d600182a90bfa23d42fd4b2386920d3c52381c9145d2c561f18499082d2b4612981d8950f325426549ef8e822e8c2f6499b8d2237b45f249998eb626561a4874080eb000c007800d002201d24c8cdbb159120c637789e68f8b306c4f7479f911a1f4c275856b17c513360e086150bdd04261f284f305b620c4266409f95ca1e7c04f81090f8918ce3198b22929b034c15641a5834a25322e4c5c90b96142c259496f82aa25ba4c6c6230bf5262e31385fa930f1a6c4f9497982be25e2197c0030db61b6413884ad18620cbc39a4983969e1b224bec50d09ad0226044879a92f315fc4b4497589c6158c2d2497185620b0c4e0496f812a04824b6c003001a2fba4b2c6f713e125866278a650a7e2a1a494c16305b923e605182c511f1244e0c281870266011408049078006003c008800d11350f56219843508d20f5247ac15b15fd23c612980638006018a1bbc4f306ed222e1b88d608f6f0aec56846b38c4a1eda358c7591115156e35880730d65155e2ab805b0ab505ce61a817286ef0ae41bb4031806232e2308c6111bb923763458dc0915713cc6ad48398eba34f2413c75d1a6d1ff63b48d188f771da468b406180f601823dbcbdb19f11e663b38df28d6f1db46a746938eba349a230c4f7198d0f261d983c885b718346b742278d361cf20e6c2db0399031e0a480c6844712246f34195832a089a06bc09501ad078e001800f001a004441c412b8006003c00680111155021e3fe808180060034008800f11e9019e4ec81cf156901960018bd080c7003c66d404f94e22b3467e8a82803f0b8c697400380ce0194031822317aa37ec3dd896500061a4c0f182b912d9000e5ea8dfb17aa1a4c23088cf116a013c5d087ab003e25d40f180030d6e25b44c580810a22146c4be896102562db2040c69303c625b43dd89650382007c4ba8087010210d41ec85ee8d6f000c4c587bb0d6e2592001c69303c6241c4c3801f12ea2ed400146b7920e261c4bc860f13222fe45c3404f803e25d44838987009e260c301863b132a1dbc37e446197aa11844838987003e25d435b800392fa1e6469780028f3325f4177800392c23014483898712f225b4349804f13062fe44c88bf5017a05c42b5800319f91ade4838987003e25d431d846112da013c4c1806500c6019c2888707180a1c543b988911bd2266a349c01f12ea241c4c3804f13061edc4ca897909c613ec4be896105de2eba230c01f12ea241c4c3846109c21edc4ca82d9119514ee39a87110f3111865ea81e3920e261c00f8975009e260c31d87bb05b225e43848965175e34bc3a4897d12c205c40f1887911021eac3d98c0713322fe43b989911336099c67e88f11a750df600981a7184d078e027898300ca018c033812b0b4e151429b8d55133104ae02789830ad604ac4cd41bb8aca169a029c7e306c203c41be81ec803f007c602405198ea0f4200fc907130e007c5fc8bd4803f303c4cd804f1306007c4b889910ee212944bc84f7180a013c4c1806500c6019c3898715131a224434685650a6e2f642d2401f803e1024029805107a102165eb8d6280a3021400f83b7181e2f544838987009e260c032805100ce014c32d81bb0d262644343898d0d6a12945bb898b0c1a1182042cbd5010a1e0c6024085802e303c483898717aa007c032805100ce021429d81e30d6e189438485df05d22df40d741e38772005c032805103c6196229dc04f13062f540428991094a241c4c3801f12f213dc1db8c0f077e019403386b516ee262c29d860d081e10641f2897d199a31cc60089608a77303c4c6804f1306209c4c8884710961fe44508df9184a2662042c907130e021c0428b7080ef159429d85a4803f2f540278983120e261c00f85dd03762644252805100a61a4c343898d0cb601dc4c5860d0e2211864c8868b009e260c032806300ce266c41386c7113a1fe46fb407792f2019403180670a9e01440298907130e007c2ee81bb0d261a1c4c8865b0bc2066c03b897d009e260c5fb8b1512ca25c430f8267166a22841b0821312c2097628a87a8842700fc16581f080ef007c2048907130e013c4c1805100a6131403b898b0bba196c0dd86931322263434384a517aa302c5fb89650c3e084c3b98ddb0e0d084e4c8804f1306266c413868d1786222a041c1930bf901de00f8907130e013c4c1805100a6177432d81bb0d2626444c68687094a18343458d6f174222843638711104d007e4838987009e260c301808312fa13ac5cc89950c6a18f4312899112ca262c1f2801f133604ac263886515e201da0f1c721042504ae027898300ca018c03385630e36224203bc01f133635bc38c898c803f0f940278983094a13ac494807711ba1d642b586911b8e21d444e8847025616ac36686c7082e103c12e826704c6118401f81e315ca17c400f8af1028e23443a0488b8ad62d72349c907130e19cc602436586ca0a9233ecb2717bd020e0418991120e261c31a8bd4868f033416b82a88377241c4c386791809020e3018907130e2e644ca863d0c4a25e4041882f10f2) (ReplayFast.packedGroup 6 0x2b126c0cde30551248e1b4833d077e180c14f82d5124610ac20f84da9247147c49184db07b21b946c040959bf61c5404a48e395962af452d8a81156a089c1f28ba31685000600088e29b8f371c52e4d81948a296c54f89d9158626e401f8c8d1b021052740ce4f0dde39f273fca19143e27f450d8a2713860ddc4d14e7d94d629845018a4b14d226a40848a6c9cf71bbc4564e79946e28cc51f82db148537ee0388c151c71025638d83691c0a17641b6807304aa094460a85331c3a39e400a8095055237ec73286011c1e18ec6018b1307a61c1438084690b8937ee2ec84df09b2107c38283d11ca637ea73cc36d00e6305429981219c3a17640908131051e39d273bc6e9159539d67378e7394e239c637b89f89cdf1bc44184e6d8dde2872735c6ef14e522ae0e088aa930f261c4f84e6997521d0a733c0d307f600ea732c41f1cc539167228d289cc70edc2014e61812a036272fcabf0d362ada703ce0714861da454e4e5d885211a42584da18c62368272dc4f714ed31fe0e08ae28ebf31fc37986e915550e563af8acb0e9a2b0a1c9c395072538760498e1c9cb32b14523877115410e4e1c985ce9c27384c5668ac50eb22a82724c06f00e6392426885949caf10a423483d69cab091c12a8329071e11a436f4e5380b6017419c4e51959a2b143ad8a469c9f297455f8ab715062b144dd810914291d7e3a5875e821302f40844e4d899e100a725c267147939261ad829f0f2e1c2a722cc9d107119963328e451559391e3a68e109c8b2afc32e8ac49c8727445528aa71416089c71bcba319550a8e1518e050bb238dc38f8c149c5b1cfc39e8e2b0d2238b2720c7b3191938de71b8e3982be055c2994e37801e019412681989c3b04bc09043d38c6a389437889f113d227b44fd89f513ca1e7c1e94885959a2afc3d68ab6888b0b6c4428c2487a727c44f489f305b62792151c01707a6176415184450203300c71e40af8202040c09980ae86772f444e742a387a61764391807300e2005c38d836f06da38dc71e863518060b7c02e8e390ac2162c2bf871f042e06640da82a30e2a016c31d863d009218d400986031c4a384c70d833b051202bc720810109c23872720ce031c390cee7128e130676138470d8e1d9c3a1bbc71fca6b0f5a29a270ece1d150938f638a8e0e9c770ca416982889c7301c400b80130e3e14cc2ad812100b60f4420f8429092938de2ec8073002e1c7c31381d507a2066402e82169b731b94565433b86760e34081837c87a71c8c0398071002e0f4c215871b06de0db46dc8b330f06304a702c715182536e638a8e0487230e541c886de932336e44c84e35954e1a6c5524e338dd229ca712ca5d1c4a2b12718c2ed051138be5668a830ad62a82705ce0b14f138b654c856b14f538ae5638a7f0ad62a72714c3e514f9389e64e8c8c9c4b2b345418abf15422adc3cf82da9c4729fc710cac715662aec70b8e1f8d36212270ecaa314be29cc55c8545179d386e5638ab30f5a2aea70cca5d158a2a0c55f8ab711ba26ea70bcab307ca2962709ce13158e1d3c54e4e138e9a384a70acaa314e6138c5424e138eca2a8a708cac70ea2290a707cdf91c1b1b943778a6e9c1715ac54b4e0985120a3c17580ac9c0b381456486e71559304e7028c129c0f1d9c3b28a3a9c0b1bb43778a669c07380c70289a909de2992702c4e309d226ba701ca7714c213ec4d54e018dde29826ffc6e913cd37f65008a11141e28346128a089bf70a3c6f9cdf30de237e65648df78dd229c26f9c9f90dca27da6f6c46907a136666cc89689bcf1bb441b433b80b6017419d4ddd837e1a7c2f64221801e08826dccdb9148a1d445654ddb80be0ca419544ed8ac613b426346bf81a2137a0b7cb4f0f6a1b1c35f840e808305bc0b880409b9318a42fd4ae182162b82658c76d059a32c26e3c9db126b26ec56289351541371637a883684c309843284dc187fe00ea6ddc50109fa269a436c0d506ba0ab23afc75f158d09861df843907790886006801110d905ae110826103e102860b580a09ac70d7403282d306b625b41544d618dc21b6411682749ab700843fb87be9aab09fc36e4d4f85aa311a6a6c1650f9134f61ff8401001a00ea69bc135030122be008800d001e22ba5b5c2d516d5260e32f89829763141c30e8bb11919349e1038205045209e22e3c479015a016c09985c69a330ce402d8135027a171e25985c69a2f309c0568059036122ee168803f0dfa22ec0774d11845209da241c483080533e60d3828c99df06b409c85e297632ec437e4bd9957227744fd8bf7155d16a65ec85a899d7091413b46118d361842195c0ab05150ca6195832900bd336e2b284ef17d9331e17182e1008d32e616a8138996f173c6a685c4992b18bc0154c8d8ee232323d6c69b0f5a2cc2646c2671a7530ee4138c9d1bd130c62fd8c8d0bf9072e0ea81cb0c9115e63138086844308842bc4c0f857206e45cf4c0b953e14dc54840038006371209cc0030271301e0018dc8800f000c0034b7f80062dfa33bc0030ced30160018cee801f000c007400d80060032008c003002109fe001827e9803000c618485f8006217a340c0030d012c160018b04808f000c02340438006010a57fc00315fd017e001805e97f32a4c4768acc97eb158c5f142cf859e13d437e4bef8e221c5454a4be58006)))) (q (q (q (ReplayFast.packedGroup 6 0x2e1413580b101ee39246c285611c260e4c7128ca11c4638044318d448213286c51381091455396e52b8c7f138d042650f89a313fa04245144e59947e0cfc5064e079c0e3962650cca1149a396c5304eb7958a151454e4e8f9d1e2ada75ac28f05120bbc0564eb38d222fca610c1c11841364e6c9885699cf34a4673873a9d630e545d18e649d5f28a455f8a9b1482275441c89b49d5b32bc5c14eab94360d145194ea78e7e3a9c72a4ea980c625b41554ea78d363a6a752c4d9091e1012751c65f187d2cfe32f86c8927724ec59f8a289d4302641474e9f94522cc45134cf199e228c274eca2f1446151450e4e9b944e0d1451f415582ba055274cc349143105560aa8532829f160c0a78532967f2d7451548bd967e2fcc51788bd1445053e0a785ca99cf339c5214e2985aa0a22654cab114ae32a4714840e995b29f45b689b4843f1b3410f86c689eb26a44e48cad1469139e2738a8114de13a44dc44e789ce298427a89a89a6b28045048a05094a34d274bca0117c6283269aca011a6a283261aca9b15c62a625e2ca6914062f144e44981986a260274aca43067e2842748ce911405392e72589d09d27024401b4e91867e28d2747c54515313a365128add141524de7468691142224dc5154e8d944e24dc5064e8b801a241c6f3c00f1bcd3a2650c834913f93a1e26d8091128d2cfe5248a37167e28ea742ce1d051d0a9e53e8a9b1caa2f7a0e8c2a7054a00dc0e8896c9d070d3c5014e6f953e26e427d8a6e9cd728bc1a78a149ccb28bc55b8abf142a1a6c56e4e61944a0d1451e4e5d945e0d145234e5594520d1452040278e46009a3b1c7630d221a34558476395661a6c55d47618ec22a84564876f148d1d863b08a450ed22a7a3b0c7610ec628ea013c71f004d2ec64fd89f513e227945d889e8917b22f450f4e51976e323204ac77d1791009e04a852d004d37fe6ff8e11153a1d6c51d4e118eb21d745214dff95462b1c3b88a489be729cc37b89fa853f2f5c5cd41018aa2017a013ce050bb202542368101002a0f2c38d8715004e38f4312863d053e39d24c8ce111ca10a7e19e8dfb0abe0a7c1b482d91706342428c8c6f0e921e5662b86ef14ba2a0c55b8ac517622b321c5ca6b1bfe29ca013c101012a005438a871b1c0a0f2c1db85d908da180c31c86230c6a37cc2a8802706d239d414fc38b065202b41738288804f37cc00b80091cea0cf43ca802709be0a7c6c047959c7626443ca4dff844e29a26f9c55f1be637ee09d813d051d37e655f8a5d15062adc16d8ac4970f02f45c341019c0a176404a846d020137363758dfe9b731ba450e44e78a02139c4d5497992de1ba454f8ac30ee229124b7ca6d14ca1dc451a474b852239d224ac2d705190e461c88aa10eba291a1c8c7510e9e28ea1b7c7831999025638f809485470c8c14740958e460252100cba3044d025638a871b012a38142ec82a30c06125410086350c4a18f431d83911cea15846fd836f067a0ba41448329079a01ac1c580a70c0215f474046019c260e4c39f88cf11a22e845a783951bfa1bbc5358a69195627221cacabf142a2adc65589da872739ac56643919bf60dbc0398c150a6638741c58e74840337cc1518e05012a1c6c24a896f1bf60dbc039825104aa17641ca8391040210ac21483cf0c020ca42ca83930511080612382510bb2192417282010512010c19483cd00d6029c1c546018bb210ac20f83cb128e136c048838a8723158438d8dfb092a0dbc0398255012a38142ec833d0c0618dc31c8e5505120b9c1c884971cba15f43ca874b0c022afc5668a83156e184452e474b94b62ad44ec8a13150222ac4dc46018e9638ca1cac561067a188c31386290c020e541db8e4d080613545e38df91b721cfc4688b4f0dca2af452d89d915862a7c32f8cbe92df37ec1b78073182a17642998e1d071637ca25cca271b9a270a24ac09506b61c6c6fd8e050bb20a8c70786250c7a18ec0ed8e7b092a12e44b783d30afe25e4378890692df0b7c589828917060a341c780f718dd12e61ad858b120e358c73744958c4a18f40ed86350ab60b7c31d85d90a663874146849507a61e3c59985191cc20aa224ac5331cca399c2868dcb12de134c02d84b9092913c627884e7149536566ca8a72872b0e545668ac90ea62b12680cd0113f539ee23183b907a1399e26c8e6709ad39ce4b785329ccb25b43bb84de9c9338ec1698463051a38742994d9f940a367c4e54e47953a2a6454d8a0918fe273a36fc329051d14c673d8906812b1c5404a85611bf61c6c1b6825106d238142ec833d0a6218d4312863b0dbe39247398df71c23384472387671491392658982d9051a360407b8bcb0e9237dc5388acd15062b1452e8ab709ca2fc26fbc6ef18ad365652f84e51509315e5398a4b14da29845348bb187ca2e3a471cac114be2b1c5428d9515711b7e12883690afa39245898e748a6337cc38d8991012a0a8c6fd836d048e094412a807306d238142ec833d0c061b7c73286010a620b5c14680a700d60f2c3ca47938dd2315a298cdfb06da095412880731cca18042ca83690a6226442ec833d0c06360414f87930f2b238c3ca8df68f2710ac214863707961e4c0358cb7124702a404b47958dca238a36fc99106d20cf42be83471cba1e5436f8d81055e0b544918a4715422b244ed89bb1762) (ReplayFast.packedGroup 6 0x17a611c12b067e36f24a2cc2312893b16248848d077a01b2761c15102b6040a4b9c97315693ae61f28eb598422bcc2664eb38c020a5c5014989828a01824b9cc21142501e64c4807912e53ab60078011106d3a7e7478a529cf3291c5508a15150639e44dd4e8f954a2f8c53c4e85944e287c5f18a1a8d5729a4530847b14950d9e03880730d560d9c3a34e7982e203b2739c8cf102e1eda41ac835044d141e23b8d408a03141c2808a6486970d2c4a84e57892e1b3271fc3290745386e5628a471d6628ba09ac133026a0a2a6fbc81d053921fe008887e80ff278469489e280f301fc03c897b07ca105a6edc2cb104d1a8635083eb0bd501ee03d807d070d2da60068b689b7727445d28a0a9b1302c4078498397e6099c4c188d09a6336ec4d48509149533be02e8cee995332e47298e28982f28ac56e8a1097cb225c468485581560a42254c0e710aa12a256dc09b0061202e0df8d308953105420b845d0951045e2ea81168f2b32ac0e0858d869e16323a5c7630e79157e52e8a4b0a8a29422a6cabf0b5e2b121ebc2e71bb509ae0068be48203153408041a38f8e202c0d1415583722b6a09eced709f23b42013c02708da045c1eb8e3c822f1c5460987150e3638f4013846d02aa1c8c13583cb076e00542ec8117027a1d2c2af8e7506523ad23a5cdfb1ce9157e4c88795072639743778a35068a2872090c12103b504f64be84d70abe1c1409d813d0e952eee4a08cf096a7001c07e47c5939629ec5d28a048e0329942528a4a8c0327240e08a0287af189431783d68a5b1bdc4f144b38dee27b2214cab913ba2b045248a17146231fc5798c2087a727245348a03038238fa1d0c9d7156628440e08e1a870736c44f84235982e1f120aac6350c820f5a096ca1b138e29545008c21146504861258234822f14b4013c0271ce600541dc8e3d0e3e1c541c185330e461c6c76c81211826384c1db83b9002a0efc30185d90796189431e83cd1cea0e4c6c48e85022e055475a8b53170a0c2c7128ca1195239b2090c7230a6604b46b9842908d212cc72b80710241053e3c5814e87071c6c3918edf0ac239cc38f8e3d004e0f4c039806f0706165460986030bb20f2c312863d079a39d45dd83a10b9f0b6475643a18726384c49d88cf174212e44a086008707304c2be83d300e615841dc8017002a180c2ec83cb0c4a18f41e688e309660e0c3a489910b9e39d476283a08b9f0b7c5998dcb0a323ae21c1c073096618f4024857d0ac2180c31288e300de3b2446788d517421ecc6fc8e791b4239d41c18d4b036a3a7c1a28df687073b1430184b912820c4c1c187010b763b0a1c1c5cf0d86058c48b83829cf339d45ddc32905d20a221e9c5611cf23a3c5dd83d318252eee2c5858f00210f4e00b863d0c4a076c1e58e131776352c1e94e8f89261ad273cc57f0b0600426d0ce791481324e504854514052eee1db80171b420e4c76488cf11a621f460986031742391c1df83cb19422eec5598c9314d23a3c5cd4edf8e2a3b6a76ec391159a2a8c3b48a489db738f476cc63518253a161948d89051e0a2408b82e7015936266c48e849daf292c2818a649dab280c48589a89d4f3a9c39d4ed39da62b2c522875d153d3b4e76987570eaa28ea769caa30ede2922766c3e509ca212211ac24504692f5639f8ecd16ba2f52768c4fd14a13b3e43c85a69d9b29040f38a0e9ce71c8c7394ecb93ea1bdc53648e39b2a238a5fdcbfb0e75295e5588ac114ae29f454d87630f3f1e7c23d4ec98ec61cea632cb5d0d1a31925eacbd514213b1e7008a829d6f3adc5364e979d2e2812721ca0b147a0d247214ec58e0a146461340fd851e03f41444ec39ba2309a760c6ef14d12a1e1f28a869d7f0e4c3b18c570e7a1bbc4678ba11bf13af650186ef142939ce38a8e729d772abc3798a72882700fc2094eb982aa0362498c07312613a2e035806d00d23a2a757c6910c111ff63fe8acc9d03075c1524e7384d6304a69aca0b069e390a135c71504d532a63b18c43119e23543d98bbb1566274c51f88d914192eee4258ba11c8e32a45a18b311776385c53f4bbb9742212c69a8e5b03820f944e549f9945e2adc56289db13f2285473581c10d222b741598bba9c930afc1a78bbb15b9387672e8b8e996f32dc5424e19937e2e944ef4cb79572277452f89fb142e26f40e0803f056602f4279881298073ac456649459482283c55887f113a91ff65188ab9158e27745248d53142d09ae71e85d90e36009c601871f04d639d21d0c78f0e16171417985611c3109ae234805d00b618ec73d88830c7a189431a85d90ba2180c3fe82e905120a3413583a10dfe387405680930a6615844a28d871c260e4c300893b196e3ac24a2c9450a39387605380f9075209dc1218245033201aa4a2c863029e387429985611d010e866c28e1307263ac41d089450ac224ec3008cb7919e23445d08b4f09720d3c6fe49459ce613621d0cd851c260e4c7588049074202b404985330ac224ec300810911a20d3c5a78dfc84d70ba4756826b17051ff602d86031322394c75a828f0512029c04982af0e020b643828cb70a660e4c2b08eb10cd2233c46888d517422d3c3d98e47097237f475789450ffa331465589c49c33386473e874d14b229fc2728e2287430ba436183a11ba2055408148638a323612135c2e9051a)) (q (ReplayFast.packedGroup 6 0x26a45018e831496272430083e51bed367e2238c131cea00241748eef19de367c7098f07156e29c45508a83158a2b347178d0909c61cec5f888cf14ba1eac02780b11e12285459b8f0517093c265388aa109c62db469789ba9e0f111c60980091cea367c3778c7785d233bc7098eef14d229945308a7314da15ac348873b119e1eac73f8a4b18ee3af459b801f1c0613240588b571e0b372c1c7c38f1de306ac7144c779a5e29847018c769ddf069c6034e7f8d2218347774d9f888e00245928e7499df1df43844397872e081a153ca7b14fe272c3078d9e8013304c223800919de28bc55b8a83148e39d438d8acd054e34244c88bf3119e205c5d08377142a0b6438685170e3e37e21bbcb19184226ec4ed851916810a9e5238a83156e1e2c1538eeb1dca297450a89bb1dfa0ddc4ed4d6d8a3235b2677c0091826111c73a8e7f1de20b647758d590e1a0a3428b85bf0a6639ec38f8cef18b61772778cc13001239d438d8e7f13221bbc1c98ef114d2112c28b8ba69cff111c3c582a71dd63b9477e8e7f0adb3bac77e86ef14d215b45304efd83560bb46034ee58a320bbc3874d598a3235626b6c2f50e1d2fa677282bb133d0a9e3c5892c8013304c1538a2f156e29c45508a83148e138c38d8edd159a38bc72e8d290f9e233c52e88170f56131c1f483eb00122fa450a4009854e2a8438d8ab715062b345238edd145e38bc69488cf0f56013c0588a7109c639743e78a5d1cea304c22382d9003e2e14589837d08de00225f4c99712b624846b68be913760abc69742a79d821c6c77e8ca10e3e3c145118a1f146215ac1538b271d093c1677e871b0dde3c0e76e8ca114ca298451a8a7314960d143e74f01834e2c0a77fc2f50e113bf62238c130e3639d43778efd0a361ea277ecedd14ca28743dd8edb05b211ba77dca6514c228d453989e713520d143498c9d17bd3be61778d2e9def25442d64ef585ea34ba3ddce91140628d44d482bb14ca298451a8a0313521eec5db8b1899231e3c28c8c909dd70b643844b1985762c62772c2b1056a2692768ca351d223b9450148399892299a1bac83914390a36049828b051a394c76842a79dba0a9a049c093025e02b21a9c2f50e1908f60b88941105e21e44678827070e0dd42d6835318860c3c188823d093e1f2241cca7114e63a444e489a9146a3acc5db88389dcb0aec3dd4edb94e229cc4e48a6113523b9451a4ed98de6282a75fc61513a1111e38a844681a7034c6e54eaf94961bdc4f24e8d8a3631ba60dca7314ca1d7451a46f58dea306a736c6f315491aae37986aa98fb1e04775465d8cba31f2733ca3d0de628d271bca971546273c5048eaf1475389e15c8baa888f111c710cec1156d386e19e857a9b3f1f145798d9e970f0f945c34d5392da00340574447888e39d268cc35b04ed342e42d84c29a132b143488acc982f3a345574a298ec61a2c560435d80de0d744c1c1db1a95111e38d8446888b29ac2228a4a8b8f1bbc225cd5314391116532844514c1111e71e8c130c7a3b6c301871f1c42112c56684471d62384c6c38990888f112c5668edb158a1a4471e8c130c7a276c31d8a5d14e2388408b860305b2342475c89bb06fa06b401f84ff1b96034c44d85c71c262a84252831d07b2111c5238e5d1c4e386a225ce210e3e38f4609863d0c763b6c301844b128b0e4c3b18c171b0e25f44c883d91306251432f85af15e22e8446888a118863b624a2c9451451305e70987631306305c736865f0ec61bbc5018701187d305e3778a6a93072aec4eb8a111c6e305a225ce3d1c42304c31e863b1db60b646848eb906fa06b46e580d30b8e112c1c945c79a120b646c3850d1cce34642e3828a889738f4609863b1dea180c76d8e3d182618ec31e871f05b238843b18ee91c2634241be8dcb01a600dc75c81ad0526131408b86ef14ca287453589c91a161c044c1803f0a0a28d418e83d9088f0b6426b83bd0dfe112c2238d6300be0ca409a83a6863b0c742f54e218e3e38f4609863d0c763b6c3018e21158a29c45418a5d159a2afc6fc8e2509ca0f9444687d3099602c475f8a15189a30f443189ba9d7f0b647798dcb0e923b841be4e218e3e38f4609863b1db6180c71083931dd21d347784e2187263bd44518ee90e9a1bbc75f8a1d14d6298419e83451de60f946a58a35016206d46c284e11ab9295e1be8dca91470e4c7108a5711463bd63778a4a9147197c3b186ef14ca228c5304ef396262e140da833d04022b8a710cca114fe38ac7104ef18dde3a0c62b4eef974211ec5304eb985b23ae2776c3c714bd3bae28b8bca9dd31bbc5364ee794ca1d945364ead801a3ab26a9ca6d1392280c6a98a349dcb15ac7224ee397520a726fbcc3d017a0afc6fb88689dc3146463744f389ca13cc4d44edf832600e23e7c3e50f9d07466b181d0854f0a9c34d88bc9d7334245c14e839d0628724c3c98713f538d671a8aae999329ac34d8a72989b28bc52e89db148e3ae450a456d946a292c5018eb9139115a61898b5f189a1caa020c4f7094a2ad4345899312ae2474540847b07ca22345d088490f6221f4450856d0ad2105c36684a1043e010412f8cc90b593b665138a2b14521a2c51589c316be2862296c52d14693b5e5598ab19486284461089d695372ac45208a0f184227524daca9b02e226d2768c22f0262) (ReplayFast.packedGroup 6 0x340088de68b6f145c31d870e8b2b139452c458185d21e3c6a38d63054a16dc4888ea88adb14646e8437786ee32a2225c2b9173d0dde76d8e050e2a38842ca80090b0215842b6899119ce233c3d58ba106ee0b64208844b11462f8c78148a38dde2972225ca6114da3c5452543778ada00242b085950b02264467388cf102e112c1bb8f02907318f46a843779322339c46787ab102e2f8c3778ebd148e297431d8376889729c475c844b0a3219f631e8b408adb00242bf878b0c6a3bac33e856d1dfa306233ec78b0a2e12bc3878003086d165600485810725104628b88ca871f18fc23741df83563bbc0ef40c58e262af2027c04f018a1c5456441df8412081412281de818b3834027c04f0cf9030e70d873e809f367c76d87151dfe1c5438d8ee91c2600242b080c3018a2a845668ac51a121cec46787ab1742013c0588b8516260cf40da899b0bda2ab43078e25071e276a062c6ef0e2a20e44518c7681871c5438d8ee91c2600242b08411150629c45508921132e2b345628d09142a39ac271873b09d607444678a5d0f562e840278b6d098e031406189bb07d22bbc2ca85ed0c1e276a208ce010e363ba438a8c130dde1c547098a6514e629b45018c77082218ec4678e7f14953bfe77f8a1c9dd31c547744f038dde2a0a774cdf518253b6e38a8e749c4b3bac451c6030c761c7c4518e248cfb19f46cfca690e2a1bbc55b467d8cfa32a650e87151dfd31ae38a8796989b233c3d58cfc8de327145e789fe8cfb19f43784c4985da31aa616c9b1141624c65b68b8b163119f6004871b0e2a24c46168edd1cea31245c280b10dde2a0c5508acd1cba19f40274c499dba15846248c4d0b2a1bbc5668a47142a276c49e8ba9184131365dd8edd0dde2a0c5508acd09d62972624ce030dde2a0c5668a47142a2fb44dd4c19989a2a0a378c6f113ce1c6c38a8a3514e600242b08c1b1a52233c5388c190f2e29b441c8e7f149618ec7758ee90f7530660048c4914ce1c7c31a8a711836299478d82d90e1a3c0c6978edb1b3e06ac2168ca918313c6e5388a3514e6158460d8d29119e205c3dd8a03184227242ca8f029e330bc478bc6450e1d3c56348860d08f51b86370846b0db53bfe3778a2e9c5b00340088e2c8b2b146c0228645090a16540ae815305b9219e0068011001e219a722c2f5178138b600788ac9a0f1a2c53546f18dee1bc438a8a70997f1dfc3218efe97ab190428d8c2a917725442d54769946a1da4532423d86e208f23e7c7371c590e461c887ce81a7004c06945098a1222ea59ac6371669150e3ac8542861b1d6c1864bcf8c1e31fa514c6b9145115a63b38568917b1cdc5ea47cf8e6e22f2275c4eb0f9d1d3e3a78e44976b0ae45da43eb89ee2f3a0e8c3eb1a0d068e16981d080fb01f40d148bb8c4222ea4bac759197d150e271854291f313ec47c40778e9e01da3c8c53712e90cbe3c8832e91170bec4454be389ca2f8a514c5e714512fd62758bf4980b075c6024bbb85f62eea5f4c37117d1393616988009b17123c72643b98772362a34acae50f3a2b5c34a879a9e2719cc2ef46958d2a070c2f6469f8d3e071c2f64f098ad63162004c71500111a4e5288a3313ca1a4c4d34ee985de39fc6978a4a9d832ae4214860f13b938ae37b899e98cf1ccc63380069917380c53f89b71c56322a75cca61146a26a458c8a029ccb03dc6e54c618de6289262dc6f3152d30e637989b098071bcc53c4971946a279c4b88eb2913f145438644b18de62aba130c6e318f612c201bcc6114c100262238009006e25f4286871b16ea0f64383870d09b21d243c582af016239d416c82ed0e3e1ff43b182611886233c40b8c8f1d7909865138a19145627f44e183490382183c61c4037806e09841cfc2e91ce909b6532874f14e5098613682610e361e5a130c03704da1d2473a82d91826111c3bc871f04c228bc5238acd1cca2ea47894261806e09b43bc8e7505da0bbc16c826084db002422387070a2200dc73a82ed05b21c7c38d8edd04da2adc1baca5d180618544ed426d9cea00dc16c871b05da0bbc130c2af1d8204be44f86ef06e900de0048c13088e1c345d787090a2a010c3a48e751dde1c6c784878d0e3e0e4c1308ab7158a297455f860d04da0e7c7798eb901a6134c01b81ad025e25162ee8c5b077909b61368c0284c33b0438f8261113f1bbc53242618e36002460984470e123c243c68e751dde1c3428a8baf008613841c98763128a0e7c6e58f0f01a6134c01b8ee90dde0982097ce7b079a0ca402f828b025e04ec29942619352292c53589c90e02197c61288a1113e212c449826119b10e7e0d58e29073e08224a2c7090f1a1c3428a8baf008609b44a28f0f9e1e185430689d69e1f296430789c684db3bbc0d58209040a09b40ef4ea3949629b45358a03094a18347514f098e3639d40048c13088e1c243a4870d0a2a2ebc270871f1e1e28bc55b8aa1148e2b344dd8a5d1cbe05c45f988cf102e3c4c2378eb91e12276a789cab71dfa3c4650a8c2113b53c3e2238c1300122ebc73a871b0e121c7c3a4870d0a2a010c786c6ef1b3d3c2e5048c21139d3c260cd8615059600fc0294d9f943a29a45328a35135229cc5358cc906260d145f98171106a235416587b313920e14406c1ab1019002622380091cea367c783c78f16c93c165348a6114e6))) (q (q (ReplayFast.packedGroup 6 0x3b6c3c782e90b6e3812418c60f16bd04be4c88ab7159a2b1452389db142a2afc0978ba3179d181e4ff875b1421163e51b89ff11fa26922c5c1c10b071a4467b43d3809e0f4c39183771dd23b6a2c0c83f115e219c0f189691b7a2da405e84e901460ad401f81c1102515fe303857f14a5095e10582568aff3afc552456d9baa3ab2297c01719691346008800d001e22bc43381e316d2379c43543d3809e1c8c00483770afe160c76d85811c0a013c1bb8edb0012160c2b0871507a6010c454871f1c9e1bbc78243d399220bcc0bf85191ba218f402443a185e605fc2b6439f8516017c099c13307550e5e28c8d750c8e1c1a1caca7f0eb628da14aca590eb628ca0e6c1cd0bba119c02f41cd8bc208c42ee412f8ec60a5208bc2f51909013e38d8e05025e013c08b8715073d045e38a81171825068e69a8a24822f04bc08b87151bea39d208bce050e461c7c02780090ac204bc38a8e130726045c1ca82f1190a145402188a903461d8c5348a6514e23a8c50e41a39ce21bdc4184117825e1c5402787230012163c2c582df039a034c73a81a30a5a134426a870d0a5e045c1de41cd85be3214639863d0a2a134402181cd1d52018c1cb439f873e2eba1cace131e1e0e4c76488cf11a2234c5d08b4f10fa391c1ca8dfd07420f4a1bac90f129626143e4423785e21e3462a412f8e4600242b08237009e3b6c38a89f912e2304c31a871f04ba04bc54c8a3f1572274c4d98a270e9e2ada097cedd06ea0abc0978acd169a2ea43344375808e18d476e8baf1e1a0dd25d3ca231e1628ea5a6ca2f1e22291a4b8c9f9046e3b6c38a804f0c862d044b882ed0a22010c0ef8c1293f308dc76d8715009e1c8c004858f0b1627e460982d90c6a3bbc38684d11b9527e63218b4109a22d324b8c6431e5124f637186d9049209d245dcdd90e7d22de06a896c8ffb1c5c60947418efe373a2e3c5c7149613ec4d345c789ee14144d444b39c022992161c1b519ed08de39182c3046e12cc2e38e370e8228c46788ab914922b1c50b89dd137a39446104741846e0b0c2e384b30e4600242b08dff0e82233c46a88170f66259445d88b68b8f08dc16187231bfe1ff411b82c3009e1c8c00485611bfe1d04467881712ca171c288863b12791b1627d81710b561b141c34433886a10cc23484b48b8f1c8c11b84b31bfe00242b082c30e8223543d985c7116d24f66358706916f2a6451f8e9b13a632344d945c78e460b0c11b8dff1e1e1c5438f85c71d6112ce25988b71be629cc77c84b0916f12cc0278515046e0b0c39180090ac237fc3a088cf102e22dc11a82ef0e1a24f44b2ced7145524f63a088d50f66233c40b893d11771a4445d89650de623e24b2ce8314ce18044cd493d947e3a6c4e98a0d144e0ae41338c8f070e02c40b184db084a040a47cca3d141630844e848bb9432270c512860913f922de2598c6b19e512ce11b82c30e4637fc25987fd8e2a1ff2259c04f0a2a12cc63586c289670b0c39182371bfe00242b08741119e205c09688d310fa3b2c25988b717361c542a289f8916f29a47418970846f0b0c39180090ac237fc0278c5b0a2219145d38f2b1d9637cc3a088cf11aa1f8c40b8ba10f6612cc11b8c11116e0abc38642378e460b0c0278c5b0a222e9c7958df30012163c2c58561175e0abc11b48b79176259445b83d909b602c447c89378532323c74c4237896637fc3a088d50f66234c43e88cf1d9608dc45dce83146a26a44f38c81143908de11b84fb1c5508de40b87e300021bdc49989e113c6267c4b489df127a36cc0b8823706aa0c3c45d4741926e1d0249ec9e1104e267a3a0c93d1d121d02795c6451e530bd444f4c5b85861c5462d8043182622a473a4c5b8f2e39146094a57946a26a415d8a02915318f417681de8d27316c53242c3809e1c543cb82c30a223ca2161c6930e2a1c8c0048561009e22a428a84d10e3e304c16182d914ad22a638a8f2a8d271c543cb8f2d18250d361a689508a5b3cc458942c39e1e37fc2968ab914e629245518ac713ba26f452f89fb145200fc0b884fb014636a445487d7058603ca296c52d0d2612ce2598a648d2737fc765869314d229ac4d48701149605c42828bd68d271d8c7878dff1d92234446a8b4f0f663ccc34986f71b5226fa799ca1b1b52270a5a6cb4d1e6301945c24d2780c6349a792c2e3113d3c3e7878ab313a6187c52a43a187420e542a28f249e5f0d2467b4f2d85c22f02795c7971e532f2c73a4d899b12137a100c20116853c9e158829897af16ac5eb8c5891f3277c4ff8a0911f22682792cb9b1cb62952791c6ef1c593c86179851c9e3f25a478ec6f71c5938c60d58e309e371de460e4e37953238dc54e4e43954a2aa455789d10c1e390a78acedd0e750d8e1b180cf1709032605380c9012d3c0e17686451a4d39fe33d8c4a8d0f016c02c8686888b29a4536844514e1389602c81ad160938361f284cc9c031bbc5504de78d36185464d4d9f8dde291a699c63d1df931b631d8c6c9a470bbc63647b98c1a1ee2654cca1003e380a63bcd330b59013e37d8723009d30662528c18932b15ac4ca4c19961a1b32556ca5f003e285a1f4c3e90bd5244631a8d2286971dc416281710b561b141c4838706320c6c1a6834a8f431e8436345b18d9216c41c445478a8e05b60b685a686a7146c32283529147) (ReplayFast.packedGroup 6 0x438184d3051604c404b40018c562c3c05483f911e230140da825d164a34fc15781570162035c26a81890e4a020429a8ebd0726367c1a4829d102a206c40b88c30fce20bc03d8eff0612256c52e89bb1542171c000823c86130c4c3954189864a0c220abc09709b2046c2c940ff8dba1b6c3c58cb281a318ac3d28d331c4a2c9403780d104ea03fc0af816117b632cc6aa411d8c5600e459285fb0bfa1a2435286a91a7a0344589815f02c209fc2ee811d077e055a0b0c1131245057e2c48b9c823b18ac2ee83f90f4a09746998e25164a32cc49e877f023a308c69f411d81a21c0c26783d100b606240b0811d0519055e068825d067a0da40af81570e2e1c8c26c809709c2143476e88d7096602641c981bb8e7a233c469885b10fa130c51a8a63135205c40dd40ff81a217dc0ec80ff0d7d032e31585dd0d521a9c6a88e25076e0f2c1e680110bfa012402f81d90ffe0b6409a80cb1c72217c06a80ff82be2e12065c0cb01fd3b8e53b8ee314120b6449284b282f3032c0bc80ff815603fa71cc3cb0a39047e067811f170a025c71c80a908da017a771cdc90d4a2a8c3158f11139e2c9451d85fd036a1aa4344829306920ae40ec81a71dde335c1778679135e3b7405e8ee30e793c4660e86d11aa13c36383878b0ffe282438682ef135e29dc6158aa305d228ec1a482af0e921a2439e88cf102e2ba2611ccd70f4a069c14280390fde123400683f90d52091461147ef81a21fbc26c4d0f8bf61b7412281d8843f20ec42087c7009a120410f45b983ce0d242dc88ce982f28242b28a0693df310c744873c92731eb472a89ee89df02f4277887087331ebc1cc8cae8f4706b402f42618efe092413087350e1208a40fd839b04e9167e2ee86ff0e6914f60e7863287db0f7c1f18aec82db14f40b640c1894a11dc2cf87ab0a7a14e45808939031e086c1d9852315ca1efc4a888430f460fb468780c09817302c537496194ce2a2429b8a9691af25845498aa10a6e29c2229c5c714a213fc4d74425884a0122137c6310e11081e5af88c91885074e62d8c16810314cc46b811b0102074c01c42058912114a0d9c207040a09bc0d94f0b87e60f2c2184c4b80be2dfc6254eed94e22a0c54985370cfd39de53084ed14c538ce0d5875e9a772b0c55a8ae3157907ce0f985fc8683096c1a08d3a9b2715145394c6f8c4e17725a3c51905de2b1c6f78ec118de1e041c9424998f617740398249168e1b6263dc5dd18f61b8c5a3c42719652bf615c81c115fa2e9227ec599150a25641f5410583c2012427e8a5f14e61c543b88e770c3e1294082887910f6212c5a7840f1b520f643448b7715721c4c5144105894a1dc42cc8b9b0b5a25640b18171137a0bbc3d78515142e04140818def057202640588ab9098607046c944fd94be29cc27084fd09fe13dc56589bd15460bbc5a34db994921664262872314e62a544ac853717a61c5c76e483d8b3617f41ec8c3c858f0b1c4678e330ec62b746dc42c7858e2e843748bcf1391051e0a381450531117622e883c871f0bac1c74ee994e63bb45574edb946a1d9c5364ed7835a177a76ac6291aa121ae008800d001e21aa765c4e11882328275fc6ef1ca120b65388a1d140629b44e483130f3220b43954dfd802237f2754c63116a9367e6cf8a3492e33a644b8481194c22874501803710223ae2751c7d30995372631185f8990f28fc52a8da913a514061df84c289f314044d484f9135d2e9e5d38a989833282460c82989903299451a89e7190226a2633c1ab18ce38a2132c2650cc61b223e6c9510d99030606087cc8d1f1a3c6434033839e3722017c033005e132c4a142638cc6098c3644c758c5231d45fb4e7182e2269a586cb0d070d03b607689a884d739c41354c199446282419f8a3a95ab0af456a44a18942306274cc625091939c63748e2c9ca32874727c7bb14e139064ce893113811a1e4e4877316a911866d984a508c21ee41f186870b55095e364865304b2095a71bc70114d935be5308a6d149635bc5344c7f953229945288be314ed03b60b882bb01d9117e4d989a118fe267222ec45f08ba1692715c6dd0487090c0ca4d898cb63542611ccb30db91fd63fa8ad688170f642058d88982b012407f468782d22c320e6c489182a177434381cc80eb308c03a4e05947e269451b8a33138a27fc700c3e503820afc05e8d9d099937f6201848c988f2c0c65a81af00ba0f4247ac1cf05c223d46234de78f021c1a6eacebd1d721bbc5238a83163226ea68bcd1711c923f650f8a1d13fa23f44d1458f8b1e28d2332c65b0bba19926e8c2971421373e17788de88470bb42114185826a06124b8c9711c5935d653284f514d934d651989c71c82269a2dcc8171e4d16ce79087088927131c502448f891e124c2fc4245849209142fd424f8b6616e4383424b8496093c2fd4b07960e29b267dced514c131ae2de870698b733945574c5585e6237a032c48d00ca2bfc2fd4be58ca22f9439e4039807200ec2fe4be997d23cba35ac5fd0bf2094c35a4c118dde241a583c68d14d5265667d8aa28f9715ac3e544238e1a108c10347cb8f962652246c5fd11e217e2244c48d091217e2248c5fb092217f24fcc71b001125c63798eac87a70bbc58343778f16190c6b6404f85ea02ba004c04f06ee15f4391800886ef013c1e9872306ee)) (q (ReplayFast.packedGroup 6 0x6260c3875d0961061e0c386f31511061e0b886f3141605e4557417b9376291c50a8a71159a2a4c0b884fb02f315945ee8de8829f151476889a881bb00043fe8081000218ac59280dd1b9e380c041871512b204640a78a77147628244988a22829f04644ac8e03029e055c0988e6682af29e43798a60829f287c50e89fd14622864510875d0a6e2f4a098c931140605c44988a17140e1d74445811d8a6e2f7208ccc391351037600080dd05de249460940dd8102000428e8daf18250206000862b164a1e2c7728b0f1dd62d54383870909c2145c1578081002e35fc1ec80dd01061c5c38a8115102203b4601811914be285c1b589bc823335fc1ec857302361eac46787430d1217ec0da81d90232125c06d411b8ae6131a08cc86510d21ed440e82971416270450089a10c360f1c20940dd8f1618ac35285fb03b2094406d824f0e8d020e0008c12810318ac3c587070a2e2d545878b2501ba0204041862b0f163bac5aa8b25161e1c1c28b8d7f01bb100c241807301b90206315878b16aa3bac0408d7e81970c4c53840818c561e2c3848b551dca000459280130bf217f435388f1036a02040658c12822b33c45dd8e8882271cf43a18573023503fe4848a7481db2a243798a62819703241478333000e12b449e40c98506024e056813b0e69020635286890c561e2c38482af0e0e13847758b0f1dca000459286d318261c5c340855502f6172c2b080811492285c54289bd126228c2040c081146a280c5308bed135102066308bbb0e86233c40b80651db100063158001002e069c66b80cb1b921b4438380810a2e2c0a040c0cb1b921a9431580011dde0b6400b81a719ae1b4407f870709c219e433886890cf6081458282ef055e37ec6998b251dc63b7404080c90132024c08980ed0ac214cc4ae40ed9e2a233c3f187ab0b1e1bbc50180ed14c1044e76e8a15164638bc73c8b970fbd032614782a3061639444f788d50f661bbc06440ff977a2c0a065c3d901fe1e2c06540ff8c5600040d385e1002e1c1c20e8b0281bb1a9c6b040cb8002069c66b867b0cf218ac77782ef05b22c1446d8017164a1d243bc86d1131a065c35985e1077e2c0c2bc80810966380c06587230546045446b89590132062419e873f119e234c42d87e30f5621f426184930b1e03b408f40cb9ca23bfc6ea8817119e1bbc71786688103380c5668aa3142e2a144de8db91d7d00063158001002a03fc3c580810ffe0b6447a80cb16ee26346db83ff076e0ff40eb851d009217746fe817904fd032e07f878b00021b440654081800203741ff800101ba0edc5fb80ff0c561774368898d03b201bc0da827f0bc21dfc3bc83d902621e2c2e88b2504f6179c0408d3f055e0bbc1408285030e047439181191d7e28540898a82823b32842ab8393027e041c08e40dd8c56372478880d0810303fc3c5862b000204c428e8015164a2fdc2ee827f0da202ac4c681d900de0374040413187960fcc5fb80d0823f26ac53b8bad146d03fe000862b16aa3bac0688709076e17842ee827f0cf20a0448883fd07760fcc1ec870709c221740f58e250a3a03fc2fd86a50d521b4c6fe814f0726047c098414f8aa2053a098ca930dde298a08fc6890a421c9408a8c33067a3b1c2b98b2a81ff00043158b551dd603441f981eb0e0e217428e8709076e17842ee827f0cf20a0414283d9055e13842e88b2504f6179c0da81d90bee094406d824f0b7a170c3a3813f020e03fc3918393023b3b1c08e8a07139a28e452789ad069237da08ec573098e218443487ab101220744678527023a047c501853f1429047e1a481e7053a1d4466a411d948e14fc51a40ff81fe046652f8bd9142e2a144de8cf11bed03fe07f811b023227fc3a88a1482372a0c3a88a368233044c3a889a5146628644e28bbb1bed044e52e89bb13b639746fb40ff9d8e3af407f8821119e27bc334873902260a5c622881b0fa6132c05e89a5062626ea089c9a31436287c6fb89c281ff205c3d580651346286c61e8a1e80cb2eec14b40018c5634cc00080651dd61c1c06881130a2e107464480fe8227120c20180db03b2124207fc62b007234cc0328eeb01a21c24157870703d600047128b250a3a39fc02f841d07ee10842f0828101b600340ec8d610fba1a240b080b102b631741c98ebd0722233c40b8c8f1dfd036e122884c81a335f46e440c99376276c5238ddb145d02061778dcf030a3052032c78b0ef21dfc000862b007234cc7128b2500ca01c403780810226058406480b102b6033c0ec85fb0bfa1a2435186d1080608542ee8189083a39447868d3f055e3af41c98391119e205c3d58c8f19fa287a040c06500de01c43bc877f000218ac01c8d331c4a09fc02f85dd079e118c2018ccf0bfa07641b1811f0e490196000862b007234cc7128b2500f60204032827f00be17741e78e63185201cc13a40818bf61244354800c80f737243538e9880cb18ac01c80a900b61de43bf80011a6617dc03282d905de076406d80730496025c08c811b08a21c94338865880cb17dc054805b0ef21dfc699862b1c4a2c946f7828b064604c45b7809700ca3be404380db04a23a02032c4031b1601cc244853304ea1c943388c28800318ac01c87a5023a0344246800d00ca23c41fc8245049603fc32d867904fe19c433d80a9040a2c3c37087490ef2) (q (ReplayFast.packedGroup 6 0xe6008800f001a088401c81d1810a22bc0078011001a006c43f851710ce015c00c810303c606ce4fc889100f715cc5f84035810a0044007800d004a018c5b283630b0231cc17881b28037006c20b88670b32015c0078011001a00ec012807b086600d4456812b0efa2d942a7407b882e219c008800f001a18ec6b2403580361c6c448800f0022003420b8867115a14dc28d883f010a22bc2b1810312da018c5e9807a8037105c433800f001a004402b8019044200d40f18691010a1664110800d001e004402b841710ce00d40f188af0ad6040c01d802500361cec30188cf08661eac28d83ef107e2db46de40358c5e00e200dc085115e08842b5873b119e2e8404288af07d215ac007800d0022040c01a801b0e76074446787ab099217b457b83ef1149105e04288af001e00340088057003211040f1860d082e0884348879e882f003c006801100ae006422081e3010a22bc38d889117ea219457882db07ab1c6443543c58022003c006803b1d3237121b1c00f001a004401d82aa810b003c0068011007622b404282ab9d323632042c417001e003400888ad010a0aac4144085810a143443f800f0022003445689f9112214dc1f78dbd03c60f5428a883f0a22219c02b801902060afc1b1812b1e460f1220bc41707aa0fbc6de80850a1a21fc28a883f0a22219c0078011001a22b402b8019020611040f189f9112214dc2598b69057e0d8c249812a8967003c008800d115a105c02b80251a4e124e0158c10882f0214007800d002222b438287030882105c4148b550a9d1106006800f002200ec4b84417882e04ac15783d5010a143443f8515107e1444433800f0022003445680570032040c0f189f91bc20d8a20bc00d001e00441748850878b0f1444d43d5801e0044006805700320214286887f0eca226c456877102560f16139854e855718f46c6428385be079e1af82aa810b0044141407b83ce229202bc49307de36f4457800f0022003401d80250882219c1e28417025621fc08188ad00f6146c41f8d6704421c6c44885370ac6015c5e9407b801e004400688ad007600942208867078a21fc320841702560fbc6de810307aa10d403d849713f230ac44882210a6e1d740428de8892711044338641001e0044006803b004a0f144b68063161614444fc84dd1856164a244c56317a51106008800f001a22b46c6800f002200344568409082e3c744b486351dfa304431a877f0cf217741e8846900ba24f220bc011001e003478e896904e614c21f7c96d00c62c4c78f43c58a2e105a0f3cb130a9d040e13584e1001e0044006803b004a25b403188ad078a22bc27184e509d221fc433883f082e00641f781031aa6058c0bf852d1e06373c0958dbd13f20f4c5b482671122088415c85730eb60d240f38c9d070d0fbe007800d002209ac45683c5115e13a41f744178c82355a1f7c83f05de153a1e2c01109c20a0e006800f128d08565238a15145e19a45ac8b16840b3b7455088d702f5065e76e819682f3142c5dc414f8dd22b4c33c879281b710cc2438434803b179c74e820510961f8c26282151dba189473a80db04ba1e5c6748ea90abe171c00e8eb7094a29c414189bb13b612f4690401d8b8e151447f893f146a29b40a78a57135220cc0b88e37139221f400e861f02f1092e29b8bbf19d2171c75486b9101e179c26286f314a62abc4d889d1094a1d642b2803f198621e443b8875109620243fc8cd9082e14941e283c108fa0fbc421881f16ba11020c2c2e91a962d5c0ea824a823308f406d82d90231054617787af195e05440c244838c6223d2235cb7715a217f20d2c58707fe073c31484910066253401c8beb034a22da22dc46d1bf61562228c46b08b6114427489c914d2334c5364451936611444ce446b939629ec6698a7e88b72fb472089b308a3334c4db4437942e2a1453989bd149228c40c0c4e9126104de21b8071090a17142e68137030110865d7800319bd104e52f8505158e2ae44ee82cb06c614dc539440385c232121fec78f0a2e3c621fbcad50a061bf21e3c5eb0bda0f8c1ef803115ae044422d8ae486d7285c1b585650777329446943919402268450485051382245c1b1853714050dae5068a170eb21a446f5436384ce1834252803f02e216b443c887b06c2212c5a78b79082e17a43dc4325959a159454942a3936a29020cbc19713750a7651d8a09135e2c645114197948e065c50a42839376276c5508a47167a2972128ca3b139e09444d7427f935a28e44e68251859630da06dc0db05b208f2125c8e50122345a06dc0db05da08f64928082842b324c50a4197959a38bc0cb42059b262b320cbce7303cd05e601f81710fc6205c42580f1181e105c66c8cc1016a0ebc59040dd876e35fa06dc535010200043158b2502f2065c06e808304ba1c544928daf0efe1c5c3898961055e138428887a501b61cd41858333127a125c0a08537152a26b451c8a21139a293c413861b1af1067e4258cd8828328d450189a914e6287461d8a6281b7045432d868108d6048c06d8d610d121bcc51a88ff12ee24fc60d8a03139229cc50e8a6314d638b456e8539028223445f28cf7033e10f46d641978e36062638888d682f302040008692823303740418daf09c2000438a862b04ba02045928e670d2604640b881891836280c539817914c5) (ReplayFast.packedGroup 6 0x198c32943c58e221c5438b871312f6287c53e8a7515021b0c3a4877f0f0229fc4ac8a770d1a369c53088cd11a614dc404889310fa144c5cd8b01149a3be453c43a18ae623b43a1875b0d121a6c561894915690dce16b8cae86d71d843888ed2858733fc1fc862d0d120b0c2fe436391621fe445988091bbd076633c859c834b064c0ec401b99562bcc00d4033806606940e7858715fe056c15442c585ce0cb41d342b38c7a33ba110ca01140627e450382b314121e3c5068a170d2218341b182c50e9a285411082ab14090d8e27f84e51a0a2682162ca0313f2281c1598a09142e283403d8a0504423af2159ca17094a1d6429b84f706d50aae2b98ecc84e71e0413986350cf238942ef870918020a0439a42738e2a281c3c08a17141a2844135869119c60ba46c38a010e16281430684e10ae6326a135ca17141a284434887810e2e27fc08a826b119e2e841398713141e280c37b89df1dca0a0c0218a0111520b6c1108917054d0a0e3c0892c84e71c5c50b8a0d14221a4413588cf1742180c31d8a0108f62814501822188121c44286822084d7181c4f74221942e1e0438582af0e0e180c5008a0d0442282c31a863d14222704348871713fa1bdc4ef82e9177e27fc30389a11886081c467836117421aec69c826b0e26283a135c8ef12d6192c45f8311061e19846ad42218ba23b620fcc5731c3d07a630f8b810f6a2de458e841483c70ba43c7870e80a3177c2ee81f508da01420e8c50d1bcd06ee3c086d518d506ce6838a6c834329e451e8c2d144906067608ac68257197464689b08207298c5368a03006e1a440f3408593662ae45458a6915321d8c27d85370375018e242843280af0ba416c82af0e2e163c434881d134a27fc51b80bd1432323c388843680ab286c52689a714960604500404f8bae2152025c21319da336201dc1710a0a16b201cc25d0a2a05441a380cd03f2109426e403598d2299a012c03f0951006e1608c9680331a2c41840118c5217f2006c00d04d5003e6008734801b040c008800f001a015c00c8085115e006c22081e3006a08843ac875b0d2221fc095802507fa219c306847b111a1f4c6f289f9009500960078011001a015c00c801b006a08843a6889b0eb221fc3ad812b0e2611043a48085115e040c5b48025114a2ccc4fc85171bae1342012c00f001a004402b80190882078c307801b006a08843a6889b0eb221fc3ad812b0e2621ac1398969010a22bc01282931956070415983a1111e20fc40e890a806b003c00680111b3200e422081e300361d24007800d0022015c00c8b55006a183c5b44039801e004400686031b3200d600d800f001a004402b8019006a04ac3b38054806b25b42968dbd010a22bc22081e300361d24007800d0022015c00c8103012a09cc483876510fe366c28b883f115a219c05e804f07ca2da426581c11156219435e8d1c8037003c006801100ae00644b6801b10fe00d4095803904423c744b4852d1b7a0d2401d889b0f0206cc41b80631d522da432e871310d5018e008800f001a06cc41b896d1e3a25a42968dbd0072088401a812b00ae0064012806303c61a4430488291e0606820d9c01b10fe003c008800d0076226c3c08039044200d4095896d1e3a25a42968dbd069202144578715112223b446788170f6e20fc28c82ef18da2cbc0d0c1b310cd00ee01c8221006a04ac4b68f1d12d214b46de8349001e00340088057003200ec39381d116d20ae445181e908d606820f4c8a312da3c744b4852d1b7a00d4095872703a22da401c822106920214457800f001a004402b80190c06189431d81e31b56219a0e8cf1d12d200d402b8011001e003401282ed1a4e18f474541a18b16078a01cc011001e003445686f7003621fc01c851710ce146441f800f002200344568085115e1dec01d896d12d214b46de804f16d2380415581e2809f25b4296800f001a00440128ea91152363201cc01b10fe1dec01a8011001e003401c8829009e25a403ac2ed0e15013e008800f001a00944b6827b00ea013c41f40758022003c006812b010a22bc02b8019058a1c2c38382e10c061914318871d0e3236f443381e300ea2e1c4354039801e0034008896d00c600e44528b131b3100e6007800d0022015c00c844103c6021445780350256099c00d887f0ef60ae401c80bd107e1b0c4b481a118420dca0d0c085115e0704007800d0022015c00c860f0ef620645c08af103d2068475686991c1a219a01cc44103c6070401a812b0572003c006801100ae0064307829b10322bc457183d4806b006c43f8035007202544b483c516e6021445781e303a218ec31e8d471b36219c5b48dbd1c0220fa0e8c0950ad900e601a801b10fe1e3c007800d002200e438782e91b3100e604288af044200d400d887f0f1e003c006801100ae006401d8d851ad200e415782f105be0bcc5b48dbd107e02f40e888671c02078c74c856c83cf24042b98c9e83a3180c62081e3038236742f641b383c60214457800f001a004402b8019020606ca01cc78f0e1500d60078011001a00ec456803504420aac0e84035806a1c1404288af001e0044006801b10fe22b428b88670a3220fc02b801912da018c0f38dbd0882078c1f28c3d10ca2bc416d886b0e26304201ac00f0022003400d887f115a145c28c878f12da018c01c82830069)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234c6fa887d00ed119e38687070ffe0abc17487491282280c3008cf687730f942b983b91091115638c8a730e421a2434886591c5629b21dcc4e10f5213ca0cfc7131cea304c33a8625107217742ef89c9077e0f3c1e6819b034e01a41dc800114da292c30f862514e21c6438f872114e6298c50e874d033e28d41898267068a115c6f7870908aa1e5a22bc2af05de0e044d4882f04270d8410944558a1a146453089a911da2be4109419f800229b4525861f0c4a0ba45b28def05161e3c27080a70e0201dc4d4819f10f10ee63898c131cea19d441c89c9000229b431285dd079e292c30f83bf0bbe29c422b88ff12ee24fc18582811bde1c2427087490e321c7c3908a7314c62874729878f14ca235c38080770aca21e443b88751096230c40487f9081e1cac3d3873b0e7e120469642438db21b6c25583b904861962227c4910bfa30c4731852e85c7005c0098edf0be6177a01cc2e3195e0d1c5b1803888471e0477040a38f06108c5518ce318e6028c37b89fb089b0ba41968d85051217642eb81ad1802167a051c9dd098a365452f870916ca2cdc64882af13f6285c4de803f014602f465b80ef10261f7c0da883c88471c5454a85630b3213143c187130846297c63989dd08862ae45fa83e50c2a21944718af11a1a133450b44438c4a16cc59744238f0618ec5b28df2880f2bcc5d243fb836a2de21d4c4c70996158c48442fd93ba1c5c51889bd01b61c54122ca4904ce05c427d86b90b3237fc54a89590b4e21dc44088090f66149c46282fd1919056e38b859907f5036e4fd86b90b32091452f815b0c5e373c28883f9008e036c2fc424593f609141d4825c848b13dc25284090d7216646ff8a49008626f41ce887910f60d844258b4f096227ec52486b90c4a012c4ee8ed505da06ac3428209048a09e2025c2670c3e303432d804a830f27ec35c85991bfe292475489dd04ce061c5df8ce90b8e26f452f839d094a187c43c887b06c2212c5a786bb19b21b340cd8ee90d121aca0c3c9fb0e2e16640c38a5f0c5e338477583fb835210da0c3c5991c2a1ae46ff8a4908120fec28e89bd17962cbc38a818687f707ac1d4c62509610b7630f8a4904ce2a1435c85991bfe12942b185370f2221dc43d8809169e1b3460683930a4a19343898ac084ab13f429b8a9482b737cc32282ed0e1229cc3c082ed18a6056c0d4c71512b1056e1768c530f061c5c3228353086e319c25840af8a36011432280af05ba00544898071080e10ca014c23d1b9e19145b58d4f039e378c0ad81a906da00a412a84230bfd0e367368aaf1552328c52942958f021dcc532856514e507de25e8a6481db18c4321863d03ee1c4c005c51909c203b45548a53154a26c45538a0b07ca0b6c05e800a81db27e428c87110de6131453980ed1cf907de31889f90a32166431e86ff05da138414987110752378c0fb838d052a294a1d4c631098a18f438889f90c86180c2708b85067a1c4c75d876301da1d0c46787ab17421aac74f438d898a07f431889f90c8618f4301871705da36046a58b1303520cf4058815b18020db406c871300e602442cb828b071a35cc24b83a5075203b62b980ec87532ae47748a86874b131447184c90ec62ca214ac6310c861bfc262871709c2294452c8a55149e280452f85190ae61a440fe82951d56266c0f381b501622c4a0fec2ed065a393414481fd03ee0e942498b12873f233c46987ab10fa13246af85a7016224a44f2439d8ee2129401d435d8c8a2d8219dc7430e261d8a03bca7314ca298c71b807683b7177432d82d91dde06ac0378dcb035a1ffc775874901b201a426989f9077a1cb421c865708ce251422a877900e6076c152833d0726388419d86ef19922f94535433b9cbe2f9455f406f85b2372c037815b1305072630f81e106c218941ce87050a2a26bc01f81c914760b2c35d8b7903362e0c19d41c98a2a26bc31281e11742205c1b086b906b2282419d82bf186a07b40cd81c914460a5c1a7871915450d6628a870506fa18944fc86ff01a62e0c1ae8dcb00d206b42ec84d3077a060c1cf835f06b10e7e6a58ceb0751060e09a818286b30d646b1835b089a110c6888725000e0e7a1cec62508120784024861f174212345518ccb09aa0ba45e484f914120e6422781b505520a941ce8d6305120a2c0d385d91d260fec24584d6889f189417480d315322a8c6658c350be20f645c181a70bb20d7403483bd089e135c226859289f32a6430f888889ab12345518ccb0c4a2a6430f8ba106c228ec13384d5174a282226aca3b0c4a10240f0804909a91236312840903c2012430f83610d72025451d8267091a282426ac15105b226bc109819b170512360f08ba1102e0a4c5d387211c8d0e361c68d3682bb134427384d509c2136c26b815d091a1d7a247c4f91cdd1236313848c846308c40d8448d891e123226ac4e707f2134669889b914de13fc52d44cf955e2a5c2b28a88897b38dc2d241f383fa07ca259cdc10bf23b1435a44a9865a0b94144806d1c65124e048890c80db18c4035c78316c901a6034806d00d60032242c955176e0192220c5191621109635486a70019105e0d089b109d229e21feca27147e283458c89b287df1df459b43d585b20ba40d04173923e234c43e8573119a20243d38893100e1a341a7830702e6148c32a417382e6) (ReplayFast.packedGroup 6 0x29ca0f1c9f914c629a44e4814114961c4c73a8061026a0ca451a8323143a0c2c6098a7111fe25dc49f81e30e3229cc1218a6d0c6a2c3c12e8a65074626a2121c3450ea218545c7869107be2fcc46788cd11a22e844038b4f1a720c144188d2b0cd62b820f1c1411496272453486150e3229844fc8a6314d2050452587131cea018409a8329146a0c8c50e8c1314e229cc3a8834508ce13ac62b868914ca19c448886350f16090c26a414180c21c4c73a8c13026a0ca41918a1d0282272431d8a35061629c477c89a903c629941278baf0e122984701828100021de44fc8a7312b21d3a140c9a9146a29940b88a710ed235d43cb88330e3621f453188d70cfd093e03087131cea04d41918a1d18260a0426a85df0cb600720f1c7131cea018409a8329146a304c1918a1d0282272477c89a9059618ec538851705f61ffc3838a73022a280c3a4878b14da099c3cc8313077105061768839035632e41c78c530822393a09ac713182639d409a824f0282145c33e89c9026a1c4c609824f028218ec28b82fb03c61c8450e4313940618042c142fb8ef61c1a0f1c135049e050428b87131cea304c31d81e3146a29c418987ff05f6280c52b8a730ea21c1c3c58a6d0fe2099c3cc83b994d2121441581b50ff22ffc34489ee849f1c4c6098e7500c20bbc19587a3051105063908a1d08ae04d40a08a6d14961c4c73a8c131c62272430f89a900c211540cd83b9049e0f4222aca710e9a304c73a84550c4a12c47838a3489631d3430f82cb04ce0c4c1a28b8d0d75115630f89f914d2298c348846714c2361c51a86bb15f22fca1dcc71314e21d3473a8c131c62272414485e30bc20b64174865b0c4a28d462f8206849f005c09a814114da292c3898e75182638c44e4861f135200fc53883b7049e0a2416c82e9140628d45da860114d21894235424f8e3e298c73d83bf028229b43898a710e9a292c4e4861f135200fc6098e750bb61764127846b16ee1ffc775868909c214343c78a61146a364416581e911a1093e38f8a6314961c4c6098a711cea29a422a8691049e0ee44be8a6082831c4c6098e750ce2167404086350f163bac38c8b0f0e423c1209ac713182629c473a806114ca05040d681ab00be272409a800113f20cac53189a90e421c646fa8a1d14e628d41d1c5650e9d04d625880610e2639d46098141035a017c0d58a65065604d431d86250b8e13f209ac7131cea01846098141035a017c19584b1034e06ac5328721143a00741458135015213e42e384fd1bde1c2428e8dc10e3211ac5bb87970d5e33746b183a289fb27245368a4b0c3e38dc3898a711dce27e4534871914e601dc34887a089f31c4c6098e75034e01a40d5804713522724532806107960fcc5d789f914d2076c53184b58c02280c15f8a031352298467d8b8b09dd0fce78583f3096a121c5bb44b180c21c4c73a8c13028229c432d872909f21c840d6805f034e17741958ee714da06ac4e48a1d09620f4403480a905160b641748a03146a1eec3f88a6907f211aa258c9a9077e29b4532871f0796292c71b85c70c3e12c466c44f98e2629c40308e75182605040d6805f0356272437686030c7618944fc8e37149625dc536866b11fe048c336804d1082299419589a90b8e00fc62884b18f6a21ec38c807686570bbc195414194ca1c4c6098a711cea135425887210cb61ca42ef85e3004e0a2415782d905d20bbc38c814089ab19c464c44b18e4212c450e44bd8c7a077c64285e1085a010a25bcb0b149512c63898c131cea0a2400ec2d905d2007213bc3ab048e09da00eca71146a0c4c50182fb1dce29b453282ed05de27244168d750f761fc4627882f14d21c6c00e44ab94ca18bc6748ecb19c23bac5b28a611352280c51a85631261124e5398a35143a0d146e789a9191a2724176802918a63ae2246c7231439122e4f38a35068a2fcc46a87b3061a320477a89c889032f0c5f944719b5223245f942398c623ca2111ca4b0c2a1d243bf87830f020a545368e37146a099c3488bfa80c31c4c030419f8c76312a030cc130cea01841e7863b0bb901866098e750cea20e44e48a71033e27e45318a69127e292c30a8223190618d4536847114ca235c71b8ee70e3229cc34885650e762d9c2d488cf119a23444698ba110122d3c43e85ed0a4e36a43dc8cc3047204940a1806088e3304c0cf8e750cea20e41118c830c6a29b4525845714d2272430a8a711cea27e453186910e9a119c5308d87146a118c39e88cf174217b40da860105b20d1c5c144639cea0cf41a485cf1d79088e609819f14d2118c31a8a6d04461a4422bc71914e50ce63e98bf514c9088e60984630c6a29b42ec8e75034e066c0cf8a690cea20e44e48a4b0c2a29c44fc8a630e321c845398a1d0e9a119c5308223032a361c51a8345171e0f641de8338832b155c23884b700e6121c0ca86588447067c53489f914c6292c6098e750cea20e44e486150e3229cc231863514da29c43a6846714c21c840d3819b08721124111833914ca235c2b285250faa1cea19cca710e9a287402e805b1b0e143419c8a351d0e0a2c189834504ce115a233c47b17463642231cc131cea067c33a8a710bba23cc231845594d220e44e48a4b0c2a27e453187190e4229cc50e84550772298412e89a908ce13842868a6504da15943a7873b146a)) (q (ReplayFast.packedGroup 6 0x1840d989f914c629ac1118295119618ec5ae8cc711a210d45a78e56822729a400589c900ca29b4307806114d62e846ee87ab146a29cc3ad8267036627e453188ff127e13840e38a650f2e15941118b5d18ca146c28888d111a6198c4d48a61169e21f40b680bb0f99019600589f914c629a40308a6b00ca1d243bf87790f1a1e2c73a8c1314e6332451a8a6511ae18d42b28c59119e234c40b887d01161ffc16c84e11dde169c6e58171016226a40f3825d14c1022e4e48a030c02112a03ecbcb11c208d203ac5730e85019603a800b139229a40308a6b0e161c1c15786030c6a304c11a871105b21c5c1748a731406180450e8cab15e6019203ac00b13f2298c534806114d6044c28a850d14ca01f4081871114e6159403a8af111a231640a58c1b1a1a0b7c11a80d31706064c68b40758226143453289f914c601f4081871114e6159400589c900ea292c28a89a9007e29a430a84e100c229ac47f897716862cc41f183df036a052c46788d50fc61ecc0fe8a3518360b2c0b880f101e602c40458b1300621c5c4f38873143907f60818d0d166e0b7c11a80d31c9a0cb443684790e6a060c36b83aa829701846648a7314d61d0c62c833d1836352c686823480fb044c2868a650a2a26a400589c914d201d4525861509c227e40308a6b14060afc03e8cab099a29cc3888e7514e2304c46b8df5146a1da40b8814b10663b4438e8a1c82971f9c43e85a70b5a1584205407d8016272408985151352280c15f8a690c0201d4525803f0a1a299430a84e10d7224fc446888f0f6203a440e8b1503de07b4573829b047608740a5807d067e2e7c0f1ca1d02831c74539411380ea292c00589c913f2298c5348a6107ca044c5018e01099a26a444685190671044e0308a6b13f2298c2708a61001627245348075149618541f281f914e61c44081ce75182618d47754075801627e45318a690a2e146c288864114ca01147758b371cea09b45328a351cea1cdc3ae8efb050101164d484b51391002e0228c13046a002c321877f16a9002e0a08045046a0bb45338c1314d227e40308a6d018200d4302871114e6002c03a84e10226314c28d810314c101d60228235018201d2005ca6d0eb61d6451a8a651792145c005850d14c105060228c1304da011411a8c130e8203046248bcb1dd629a45338a6d0c0a018401a81130eb61d6451a8a65072e14340fe41139496018453481b314da27e45318a6b08ce29842868a651c6e15945fe40c194d2299c536860500c200d40d98c130e2e28744fc8a6314d623fc4bb893f0e921dcc3c18781052a29cc51a8ce714ca24e463283450902233c466825f040220244498b010182144a022c9f914c629a40308a6b11fe25dc49f863d008a3cb42018749028229b40d981c714ca044c2e9878307de287473a8a7111ae29cc0d5865f0aca38a4333830b11821caa0e3c4e10e92145c3bd850d149629cc03d8a60822728d40308a69028206cc536804508061384796874905c227e45318a6b14ca044c3b9829514e62d7446988d510fa1ecc0e381e30f5a06d41218a6103ce02c45a8424394ca18f44fc8a6314d22ebc7948e37135205c412741e393ce23fc49f860d06963abc00f89a8838f0b8431e846e82270114170863d022505060228f2d05c218f43bf811388de39d2022c141046e044c0228e7502821dfc1f88bbd0cf2280c31e89f914c628d40e38517095e16dc37181ff026d071e4d48a61048629920a0c11306a6011473a811314da05040f181c712de018453481b31c060d743b98df309160a0638b8a1c83c718f414141c7808a39d40898141146a279c50189f914c625bc0e382f518da3cac0578773052a02c42dc8a72838f011473a8113028225bc5328a0313ce28d41588a6d13f2298c534806114d623fc4bb893f135205c41218a6106ba1dcc14a8df3175616e41a48bd7038e02e441a849d0946078a121ccdb04d905065368a6913f20bc43c18ce30566314c6368a651c0629cc53087590205044e0228e750c7a29a40308a6b1496044c0a08a610486074453285c705021e0c6394281946a29a44d489f914c6299471b896f02e2093c136c71114e5093e2b28bd6848729a40228a4b022639d450189e713520ad40a08a610c7a27e4531806114d623fc4bb893f0efe2c3c11b87111b46299460d8a3514e63324270856502e22fa41a485b917ae071c41a80b90932127c0f1c31906361f220a0c9a9149639d4501806114d613141f284f3187a219457882db14da08dc38b88108227011473a8a030c7a29a417a889f14c20f9431e82f5113e29840308c85178200ac65f84e10a321d243b98a35036629943e58a72808b280c31e82ed03be06ac64280450086044c09ac0fb0521011617681ab0c7a077c02284bc822718f40218113000e1a0c41c411384ba298452589f914c629a40308a6b14e2044c1bb8f1b14ca09b45398bf5164e3c22089c25d14c2292c4fc8a6314d201845358a6d0366111416d83d319222bc45398a3511a20d2408940618e2639d46098d330282292c03087131cea04d41918a1d0652304c4e481e30c4a00041218ebd05b23bac603819b0e3229b451a8a7114e61e5c2588d591351090e3898e7500c204d41948a711826078c0008edb14da272451a8323143a0ae43cc882f1056205c3fc8c1f036a2ffc34486ad17e6) (ReplayFast.packedGroup 6 0x29943c78b65166e39d438a871714c63a0c03a403794de001402286250046298435c800b14e60dc40308a6b11a621f401b8c5505e63244650802b14ca29c42b5807700ca123201bc8cf0f5629bc00280450c4a008c530800b14e6022c73a87830e2a2cbc59b8a6309c2280c01b8900811726a44668893119e1eac5378005008a18940118a6100c229ac0058a730d1a179c47f82e916ca37bc015878f09c229c4532851d0cbe15ac20486530ca2131c5b684c91d7a02c405b8be10792084450e404580462984537806114d6002c539868d000a23fc4bb893f1826299c11a80350f061c5c174806d16ca2f2450e8c951392180c2708a4b008a299438a851914c626a42b9803f01161d0c46788cd10961eac44983c307c2132405d8b01016e08441078aec81170cf40c28e82808b1ac4019c8c912e9008e537806114d61ae40058a730d1a00140118c13046a00d43c187171b0e2efc0368ce9143a29944e48a4b0e02203c3ac8975187e227450187f918f20612011c4c514de0184535800b14e61a341b880050bce25dc49f862516ea29943ac80231cea29c4174825d0cbe2ebc4d480430b8e292c38080450e46287403285710ade022c450889d10961fe456e83511d7a039c01988451392187c660408b8eb21a344ba86cb101a2722032c7011496197c53287590d1a1ae447f897716ba233446888d311262d3c43e865312ea1b2c0fb8549041e086c134404594e629943ac86b914c601dc2b28c7110e9008e0058a7314de00143128b7514ca1d642e8806114d61a3447f8977127e1e0c38a802b16fa33a46668b3714c60abc4e48a4b0e0226a42e38a030aca187c5ae88cf119a234446988171096224c5a7816f10fa0d5466c8dbf0d1e05b410f83af0045002e53780050efa026c3128b650439001653789f914d2298c005808b02262994002806514e60254288851b008a0fbc31d809b8e22304a04ac77d012a1c1c31d823480cb044c5328a69001627240328a6d0c1e27e4531806114d61d642b287ad0c020b7c04d8baf0a2208d40608bca813701845348065036629ac00589c914da044c53287590c1e27e4531856516ba23445a782630f5a18040da8a6101361e0c0608e7519522c4c05881e68137018453587590aca2d744678ba10d420fa446688931b7e234c43e87ab11fe25dc49f8b331d1a13844d481e702da02ec05b8694800b29bc045811314ca01944fc8a6300c2292c0028a6d14d229ac3a487830efa29c45398c250aca22743fc8ec8800b29bc53489f914c6002c0328a6d00c206cc045811314ca1c040028a4b1392183c53588ff12ee24fc384870b0c8e13842e880c70b5e2b8c6ee8d391ade0f8c1ef81b50c0233341ac89a913ce00fc164809b107604340b380b10551059e16480f101de059c56d410d8fc21f9444987b51b7e314204dc7c70f36059c059809b021a03c43e087de818f29bc032800b14d227e45318a6d00c206cc045811314ca1c0400287090c8e174438584e1149627243078a6b11fe25dc49f8887111a223c5d0880711261f9c3d887d301d220744508dbf17ea30945308ccd135200fc66c831d162a31441d7883b1082208c3ed86f90592064c0ce80c701de03c404d827d02ce00c40f640c7852623fc4bb80b1018e2f8450e8305062e0c54026419d9016344c0734193939229a44bb893f14062f1457380b910161f1a002ca4b1392183c0308a6b11fe24fc15782f305d20b7c4d485c70dea279c5018601007e0c745e783df110e223444788930f6203a440e8dbf03da0a6c628819d016a0012089ca69001627240328a6d0c1e01840d989f914c629ac3c7811314e6064c0f182350e2e338c52581fd0e16351c1578a031d062f3c5798eb283fb29a427081fd0a1a223453087d31bc9078e3c782e903c6145c38541e3822629cc4fc8a631b0e29842b9806514da29a40308a6b1496237443189a883271e3c73a8a7118260ba46c3874d0b6e29842338a4a82271e3c534800b13920194536860f00c229ac6cd89a90e2239d460982e91b0a361c2db84e103fa2984525888d1c020f943e98ebd09960d7c2bd408b94de0194536800b139229a40308a6b146a044c5018bcf111e20740458c2103c5044e537800b139201945368a3504ce29a43078061036627e45358113032625bc1118e7514e2235c16c865f167e15a44508a1d17420d940da8ae2844729bc388811283270194536819302971d9c0a541938ef629a400589c900ca29b4307806114d6064c00c88a1174207f45e5821d8e2239d20c9c06514da0184535865f02971c445384113801627240328a6d146a099c534860f00c206cc5358a730eb6044c45088cf167e2fcc1408a70822701945368a3514e61d6c00589c904ce29a43078061036627e45318a6b11fe24fc5d08ae31bba06d40c98113029613840fe8a650aca2d7463288d111a623543318b4f10fa1ecc10e8da913523a34525421d8aca1d6c0b88bd702da0d3464641fd8a2e14346b7414b80ca29b451a875b001629a403081b31796279c0a5882b038f1fe45f98280829729b451a89c9061a0a02089c00b139201945368a3504ce29cc3ad8a690c1e01845358ba115c606d40c985af07b2044c0a5419394d2002c4e4806514da183c03081b314d639d45388d4b167e0cf444e87f90715052e03280c114d2002c4e48a6d0c1e))) (q (q (ReplayFast.packedGroup 6 0x20e0058a6d000a1e4c3888a730ea61c5c50e871514c61c4c5838a6b0df61d7c00e86291392189c3018dcd0a6a154c60081ad0bc60a241478883055e08cc1db82e716a60b5c07a84db146a298410384f10ae60d8c37e401d800a1e4c00e89c90e2201960028dcd0f261bec3af8ed5095228d434181ab1972280c15e800b14da1db4003867314d62dfc32d8a73160e0d2467b8da7036a23344498653041606ac0cc828f18ea01860548068803b00143c98dcd0df61d7c0228c01001629b447f8977127e187400e8a350e260cb438a87890e221c5c5358a630e6a29cc50e865b0d062dfc3a98b0707ae048c0ae89a905a21bf445988b91162224c5a787f91b7e098c363873d16ba0d440a640458d0a3b5a00ec00b000a1e4c00e826d005b00143c986fb0ebe19cc32d8a6d0eda18745838b5f038e227200ec00b14da099c002876d059a187437d875f0f2623fc4bb85df0e221c5c0cd8a73143a0d143898a6b160e1c546d38a63119e233446888d506c222d44498b4f0f6607c437e8dbf04c61b34094838715ca1034075802c8017001437d875f0f263734311867903b23894005878518021cd4196800711e624f2005c00b146a00740028dcd0f261bec3af81d9139229943b78a4b059a04f45f388b10ff21c4438b8a73143a2d24045401d800a373400e8a65001628d43b786fb0ebe188c3c986790bbe069c2ee8e250e2a0f2c6258b3514c601a43888a7300c201143d588cf16920a02030c0a9051625242fe842505420582022c3d907f2018200ec00514ca002c51a876f0df61d7c6e686230f2619e42ef81a703b227242ee8e251406034406e83d9003a24f468787750d1229cc1a4873d119e1eac45a804514961c541fc8e7680c313b453040458ede18841fb401d883637b2005ca65000a1bec3af8dcd0c461e4c33c85df034e07644e485dd1c4a1e1c38a832d0e2e1c4439a8a7308da15643aa83d7027626a472682d11406034406e8e8307b20f44161894f14c100165378005001629b400e80831ce900765378005001629b4315877f1b5e249400e8237164a2cdc11a86790bba177c01b8c7b049209c41cd81a5035e1cd42fe801708da10741e840378c5619e42ef877f166e2c9411b832f161e249c35481a5089d00765378005001629b438b8daf09c22494315801d01022c3c22082350cf2177c011874103ea20441ec8010804718ac33c85df0bba11043bf8927161e020449282f7089e075462381af076e08bc1148dc90e6a06ec371401d800a002c5368a6f124a36bc3bf862b003a08d433c8c7b0492177c11481fb04e900765378005001629b438881188017002c51a802314e6052c0118a73043a29bc0028037004629cc00e877b16aa27241e989a905f6145c525803f0c3e1c241578eeb0a1a13840058a35008a28744088eb907b220642fe8b8107f5007600e8a1d008b008c0a0401d94ca00dc0118a730e36298c0058a350d720014537806114d601144d4817100ca292c255877314e2304c46b865f061200744638baf10fa2984701867e80cb28d453289a90e360194419887d03120e72032c9a9146a01942418eeb09ea1dcc0654065946a3b447488a71191a1a1a022ca65006e008c539871b14c6002c51a8a6f000a0184535825d03d6373c5308773149629c446b865f1b1e2e241844037804629cc0028a6f0c4a026a01ac2d91b01008e0058a35000a29bc0308a6b0d1a1d6c01188d1169e00dc312863114ce00d430c89c8806f29bc01b8005008a0744532802311a621f40058a350eb60184535868d00ca08e44d4809514961444319853d168206d45f48a02812b05c43ad8505094a16ac2b2808b8e2a298a032ca6f006e001402281d114ca008c46a87b311a22d3c0058a350eb60184535868d139201945018349057233dc0da8b0b149601de30f8da880cb3c944e481d114ca28d44d48c8d068a0a02022c037004623543d988cf102e002c51a8a6f008a08d44f380650f02379c38b8519143a3ae41868f2d13910196022800b146a08d40328a6f00c229ac346875b0916287438b803680cb2984532856b000a011411a89e70046234c43e88d1169e233c3d58817001628d43ad8a6f00c229ac34688ff12ee24fc5258ca10e021a5c69284c70b560f640b485fd094206d430f89c90b0e36d4501404594c200dc393802311aa1ecc469887d11a22d3c4668893119e205c0058a350eb629bc0308a6b0d1a1cdc00288ff12ee24fc13d8717008a28743c08a650ad6124c5258ca10e021a5c69285ab02d2128430b861f14ce1f444e480e71daa083c32d8652806f008c4688b4f119e205c0058a350eb629bc0308a6b0d1a1ae40028e7514e2304c32f8625006e2984032807513521edc50182d908de10444e48a4b0c3e2d7a03ac2ef0a3237ba032ca610e6e28d43cb804583d63bac4d487b7140500de5378005182618940308a6b14e2197c73a802311a22d3c39b800b0d7200dc286851114ca1e5c525897516aa272201bce7514de0014609862504ba01845358a710cbe008c4688b4f119e205c0058a350eb61a345a087ff1392280c52b8b5f173e187c0da84b68047002c51a875b14de0184535868d000a2fcc5ae873d143a0d243918a0314c615cc2b28a6114ca143438b8e75182618943ff400b94de00140308a6b001629cc346802314c2011431280370d62) (ReplayFast.packedGroup 6 0x1c5c5358a1d1b7e1e9c06480e701d60dc406580831de22722075cae51a361f0c412831f060a043c05b40e7887a0f9c32a852b031e2b82064c663041a194a05bc79d0f8608943e38825041e0c7c181403d9b7e17ac29385250a26043c088847d087e02da00dc02d14ca00140638a730eaa002c37d801d1c7a298c2b2860314d21d7c3c98dcd0cf218e431b89c914961c4c38b80cb14d6287451a801b0c221eb43c38a0314c206d439a82d31c9a0d1c0698478805b00143c987110016001437d801d1c7a298c3018a690ebe1e4c6e688ff12ee24fc53980e7005a0c2c193832d143a28d41a287570e7a233c46688d51742201c3d985ed0bd60c141818111021e08fc0c783ed149618fc31b89c9196229b2016ca73003a001437d875f0f263734075810d146a00f471489c9019219e401640c981d600146e6801d0f261bec3af810d146a00f414482d713520a3c5398757001629a4073860302261c5c39a80c9143a00540488bf30bc6365c44188cf083e22d426d82cf14c1044e0028dcd003a1e4c37d875f01d6043451a803d05120b5c4d48e2913920abc0058a6901ce29cc3c28a6d04ce00143ab800b0df638f4531860314d21e4c47f8977127e1c5c3898a1d14d60d145f98201119e233446888d51742224c5a787b31bba36fc35b826502520e1c23b8d4c807b29cc00287571b9a1e4c0058a6901ce180c37d875f033606ac2eb81ad0bb2272460082cd0e2e1cd43898a1d0f0a29ac1a28bf314da192410088cf11a2182c13383d906c22d3c27086cd03e2125c01e842e821b1e2416980f58512003e2eb81ad001d03ae0028dcd0f26002c53480e714e6007430186fb0ebe280c041871314d61c5c50e801b1be22722073c7131991020e5018a35069200143ab86fb0ebe0adc00e8603001629a46e68cf70e7a180446781ab0c7e22d414486fd05d634c200ec00b14d2001437d875f0f26373447f8977003a28d4041865b0ce619e4341814f14d606cc53680070eda1c44539802d139206ac65c813914060adc17589a911ee0d2467b88cf04022f9440b83b308fa0a641aa80b515dd019605580648107007404180050f26002c5348a351b9a1bec3af8d5113920114388808b019729cc3ab82cd0c261bec389871714d6332450e834517e6006c10088cf14060f6445a86fd091e2b3c198813c81171e14600893d0e6a12b40034083800a002c5348dcd0df61d7c6a889c90c261e4c022801d146a23fc4bb8a6d0eda031c53986910e261c5438b8a6b14c62874045834517e6292c10088cf119a234446a8c4b116a224c5a787b3024636fc13286b70106141a063c0050e221e4a060c26715f9019616b828a809b042c570804d087e22643378be4803b002c53480050df61d7c3c98dcd003a019205bc6530cc61a52032c03314ca1c4438987150e2e01146a885dd0bbe29cc5358a63143a27240d387550aca184c00d87ad140606d41698e4d055202640588e93079a0f2c1eb8a4b0a1226a2019c32d0f121cd40228c00803b00143c98dcd065a002c53486fb0ebe196c339867916fe053c5358a6d0366007438a878902fa298c388871714e61d4c05b88cf11a22e845a78ae30d9206d412c8b3b165a180200ec0051b9a1e4c37d875f0d0a1a0c1eb89a90ce6002c5348679036629b4535814f0cb62994247876b003a06ac2ed89c905a21bf445c88b11612011c2d783d9169e1b1c24b84311c6d0076536876b14d60cb471d828914060b943888717058d002e0058a6d000a37343c98065146a00cc25489c90c3a1bec3af86850d060074532876b01ce0f5c46788b5018100ce0058a6d000a0074532876b0df61d7c3c98dcd1daa27240638c6f149603ac06587110e26039c539803314d503ae0028793001629b400e8a650ed622c43fc80e78e221c4c38a8a7314d6298c2b28b5c8197002c5368005003a29943b587930e221c4c38a80cb14e629ac53188470aca31c2065c0050df61d7c6e680c70bc6069c0058a6d003a29943b58ed513921874060879300ca28d4637813d0dfa0b045018e4d014e01a41d6870114961b9c47f89770e221c4c38a871714e629ac5838a63143a198c2b28b5d119a23444698809169e21f43d386cd08ba079420c40c7801629b400286fb0ebe373476a89c90c3a1e4c0328a35065a0074532876b0e221c4c38a8a7314d6298c2b28b5d119e22d406082e710020a2405580a7035a069c02f83cd00d1030637d815d163626a2032c0050f260194136409581520a3a032c00b14da001400e8a650ed61e4c39b87170e2a287453183451692233c46888d5116a2d3c3d98095010601944e440838ed6187416682670d6e1bf42d08386803b002c53680050df61d7c3c98dcd003a18a44e4808306160c9c1968a1d146a1db43888a73068a32c441587f917e602563898b068107001437d875f003a18a44e486270092292c301800b14da1e4c6e688ff12ee1c4438987150e2e29cc5358b0714c628743a9808b146a1e2404a80b7119e22d437e82af0512175c0418734816f00143c987891b9a1cf46c8833d1d0629845ca82d31c9a0dcc0be8905015902563c486fb09c2057427882e702fe29841d583a71722091c7618d7a81171d4c37386eb059a099c1a28bf3119e233446888d506c222d44498b4f0f661bf46df82630d6e04a43df840d0fee07c40f7818d0041)) (q (ReplayFast.packedGroup 6 0x1bbc550801b1cea1ba4564800113f22a4c31a8d0d0ffe3bac00f8a4709c214443a4877913762a0c717839302e23bb443c88750f561fe40618900803700143778e750dd22b240008ab713f218d452e801b0e921e2c3c687791542235c1c984f7064a007469982d91dde1ffc5238ab713b61854603819b1b9602c40118a830a2a26ec0b8803f0596014c767402387ca13ac6ae833d036a0a9200ec393000a1bbc5238e750dd22b2475e817b069209742758a82803700143778a5d1cea1ba45648001156e27e431a81031d7a07ac4dd80431152276c01f86151c020afc5418b0f1bea081400d88190e3a2d3200dc1c117022bc40f78ba504b21a2437085910e3a0d9a008c0050dd21bdc33c801b13ee1dfc31a80110bbe1c1c3848cbf0a3231ec12482f30049004600286e90dee27dc38a86350efe19e44cf8011177a0074011874113be01342db84af006e07fc371404d800a1bdc4cf89e909d21ba44fb89ed12be1c445bd8df317da278a011c679000a1ba437b89f70efe267c008801d177a18d402380370046177201bc6350efe338c2578517026d008e00880050dee1ba44fb877f177a27a427487150c6a19e44f6895f0bbe18d433c877f0e0e109c3718709055e26fc00e89f1177a27a4114893d0e221c5c59b89fb13c2277c1a78b6d17162b9a00ec63519ae31bc5e68927084e107463d86d90bfa07cc11482e3035d004600286f70dd227dc38a89eb0c6a1dfc33c8eaf003a177c2ee8709006e0044236888300a2005c01181af00b21562008c0370efe18d438487070cf217742ef87170e6a0cdc13083d100460edc0fa8010806f1dfc31a87090e0e19e42ee8b37006e2dec2218c7b10ba0e6c4418734803b1bdc4f884ff0dd227dc3bf86350e2619e438887170bbe1c1c384898713f6278400e89e3009a26fc3a081fb13be31ec5878d6b13d1013637486f713ee18d43bf87070cf2177c0f08615055627a40e88c7b049200961148274803b1c241578b37046e277c4df834f03822b9c30a8af4803719e400286e90e221c4c38a871703b201344ec8acb157a2a44516801d0c06188c31b8ab514b61a6c1558a8100ca006c1968735004a2014045851f018e11e4009808c818f39344008a13055e1e52050caf315cd023623c801501223a94743408b8c060b9c144828b035a069c2ec80a707ae01a423283bd07b217ac57888d10e860cf41a78caf142500961968553180206b436f85e305120b9c119401b800a1ba43898abd0e222b2c55a869b0e2a2a4452d82ab15021c5c5168a45068a006c2cc808d044e1d0c2b080250a1e32ec26b8a1307b23ad2012c5770aea15841a280050dd21a6c52d82ab1502255c48e899313721344165803f004a37745a18d3901420f641f687e10116137a012c88d111e1ec40638025041e06fc12d8240818f223c074888d0fce00fc16583d907be137c05880ef01e202741bf803103dd02862bb85610d3637745a18d3907b20fb426f8111013a02c4047408d868a00143748ab50d36296c1558a8112ae24744c988cf119a1f8c40b8ba1100e20244b98b31168606d41ec83df07c60d1c4dc84d1059600fc04185610aee137c018808b816223ea041c2cb007e02846ee808300620f1c088830f041a0c02041c165021e03cc25f8526803700143748a450e262af43888acb0d361c5454882ab15021c5c516880506d62a7c605801a80cb0014374804d0e262af43888acb0d361c5454882ab15021c5c51681d913b21d243c28787100a2a7c6058a45003734a43d684f70036234c0da834710fa2eb44dc401d800a1ba438b804d145a1c545488713157a1c4456581d913b2255c48e89930cf2177c0cd801d0e921e143c38805153e302c5228d29068a233440388090a4a149c28987a7087610fc21e810f06060c3c016cae10f3a32f40c8401d8cf2177c0d3819b0bba389400286e90e2e01345168713157a1c4456581d913b2007419680330e6a201454f846d07ae017c4dc813b1c9a0a2c50982af069e00b455a869b1cd22b9a016ca1301a203741ec8883129e0fe4540401d800a1ba438b8a2d0e262af43888acb13b21c54522808b003a24f41a2880506d62a7c6058ab5092e11a4016873f000e017c50988d300ca21f40ae85a4809b076433c8df50efe18d43838e25011631ec1248274803b00143748a4515963b4c00e402d857200143748a9f12ae24744c98a91181615946f488cf119a205c4048c0f173e0a642928527037a0524046843f087a2bb200ec0050dd22af434d8a9f12ae24744c986f30dde2a44605856518b2233440388090a4a149c21d843f087a1c5c51683450a260444087830300620c3c0c8804c80372b2c5228a1303820ae45cf8817119e37a4005c7151521001600286fb0ebe1e4c6e6801d0c0638f4531802d14ca031c53985650eaa006c193832d143a28d469488cf116a002c53686390c6e272409e854a8017002c00286fb003a38f45318dcd0f26006c1938a1d018e29cc1968a35068a0c2c0168a650aca1d5469488cd100e0c14088810f060623543d988cf1742180c534875f11fe25dc49f8691196217ac2f689c9047e063c31f83ed1495006e0058a69003a180c0638a73003629b4348802d14ca00143aa86fb1c7a298c2b2873b119e2e842f685eb119a224c40488070ebe1e4c6e686e50dd623fc4bb893f0e26) (ReplayFast.packedGroup 6 0x1d243b98a311546277454a8ab904aa14dc55682451379014600889f900021ae43898eeb0c0618ec388804d92b2238a008c71700021ae400287810e221c4c699801113ba2a1456080a3168e29244de82670596013455c8ec10c1e0b6463e8b8314be066c16d803f15f607c2026ca490596001427480010c4a249c7758a5f142e045401f80bd15d2206440d81e90fce009626080ee802334cc3c087130e2e000435c80111396287c53e868d004a18944938b2f00ea3bac5b28709149a13844d58a37072a0abc30f803f003a081c468865b03d20efc2ee402580021e04389801114fa1a3438b8a1f1a66272c35c8a7b0c1e009450287c5069e2bc415388d11b4e0abc1ca8709065a03d2012c0111a66272c0008a7b0c1e1e043898a7d0d1a1c5c50f85991796108c77582d91706213c4d5844d033628dc00e802395f21aea008cd330f021c4c388871700021ae400886030c4a18ec0118573089a009438584e10a320df40268dcb01620e9474d8eab1caa0f940fc404d8f02009438585190022113401185730c76189469987130e221c5c00086b904e604247028039922e1142012c011089a008c2b9863b0c4a34cc38987110e2e000435c82af05b20bbc139810908a23812011c71300021ae400886250ec618ec38a8717000a28845278a8d151613941f282db111a2bc43e988d10996007451c832d10c6043407f401d8eb62fca008c7810e261c4438a871700023b947758de716ca1c2428b8115055e138400885731472288454680ff140e1d6c6d38ba9162d004669987170002015c3ad80550e7e233c40b87ab00022fc41fe84c707b22ddc2fe846b04a6069400b8b028003001437986ef0dd21bdc0008ac313ea2aa456287171456004454e87150f021c445478713158e007453f857300463b9477589b7142213a4498806b1485008e53f86030c4a18ec2ca8e22803b1c4456387810e261c5c0e88d870a1a180c312863d17962acc4b2876313ae101c5084011800a1bbc0008ac500221c545478565007100462cc8001000a1bbc56286f713ea1ba4561871714561bcc5548011136e13ec01186030c4a18ec31e8ab313f2275c5478537004a00743c187110e262b1c7118abb0e160d6450881c1069e0afc6558af31ba1007600880050de6000455486e915861bbc56289b709f6008c31289f9151e14dc38b8a2b003a00e63888ac6804b18ec52c863d13ae00fc3128ab30c061c5c5158953131e246415782e905b21c4c5218a111d2a2ac455d81710382206440d8817170221f443781ef06f6169a011c00500021bbc56286e915861c5c00889b709f628ac011802b0e121dcc01c8ac68047001400086e9158600440118a59136e1bbc56286f713ea0abc17482ed13ae00fc3888a4302e213ec2cc86ef158a1c5c5158ac71bfe007469484bf119e1f8c0794023800a000400889b709f61bbc56286f713ea1ba45618717145600945638023006e00e600e85370e2a2a3a01bc2e91929008e00080050dd22b0c37b89f50dde2b1400889b709f60094563871714561bcc55489f9151e14dc011801d0f561e0c4678eeb06760d3c50840258e2e28ac3b987071dd62d942888a11148624c453f4023936e166438b8a2b158e00741748783175e3bac645401d9c22290c6ec8d288023166400080050dde2b1437b89f50dd22b0c38b8a2b0de62aa400887490f061dcc5218ac71a52233c40b87ab003a097453f84e30992131c0588ef907b2097453f82ef1dde1dcc3c187171c2e37bc5bb85fd008a094c13c87130d6a01c41b68b8508d63b540d582090e6604d200ec6250c7618f45598a5912ca2f8c01c8a7e8023001437b800113ea1ba456182ef0b321bbc56287171456263c48c86f315521c543898bbf18da2a3c55d8ca114fe296429b8bc103d6275c30186251566385c5f18c9b10c2219434e880915e2149c29285ef021e044421f80308003001437986e900022aac60982350e2a1dfc0088a97003a19045de815712fe008c69189b08047138c37986e915561dfc7758a0b0e2e289438a8a8901be13bc20b83d50f5633bc389823d119e2abc71a8b92803b0014379823518261ba455587150022258454b87170efe294c27b801d183a008c3888515155e133c4d88025164a0ba419680370e6a0a2c144813b08f21564009805d036100de19686810dae04cc1454025947a39843ae88ba8047001437986e91556304c3bf8235183a274400e8011152e294c27b871512c21c5c5128a89130a252c48786f702ae14744bf80df05de07ac11e8603154a3a3c64d83e510c221945a2880915e2149c29287a70bde043c088847f037e1f1c01887d907620294261401d800a1bcc0088a97182608d43748aab0efe01f43bf8bcd154a282c38b8a250e2a2a2460e8bc9147a23e440b88cf1bd2006e3888aae802300143798c13046a1ba45558717144a1c54544877f0b32020455287110e2630745578e351a2a294c2bf82ab14f2216403e8dbb15e2361c40c88f88003001437786e900222b2473a80010c6a006c00e878b16e216dc25785171dca0ba40018136803b00143778e750dd22b2431a8b25003a3af400286ef1542006c73a86e9159200044fc8a93156e291c011877917aa3c6c5de89bb122e276c54181c1017a24ac2774023800a1bbc00e801b1cea1ba4564800113f23be4102401d800a)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc2017c0111b0600ba026c0010d721cdc6ff811500a900be017804c80ab000435c80050ec61d2c46788d111a6205c5d08b4f10fa2e9c0968c87173601545d28c16809b18f431d86250c06004438b80010e221c4c01c832d0f062004144819b0bae1cd40268535012201844de8ab914be277450b803f057e28a45d281c10be9018600086b900c21d644d78a091446273c5e88e47057e1632030c0010d721d8c03089af1412288c4e78bd11c9101864fc80010d72001411080611276016c4678a551742396a030c5610aca137c5108a8b151a0f641a7820080b71ae414f893a80ab000400289d3139a271c2b28ca280731c4c388862513f218f431d86030e2e000435c80051bfe045401c874b0ec6233c46888d3102e2e845a7887d174e04b425c8c8715361ee422f86f104ce0e7429b89cc805f004431289f90c7a18ec301871700021ae40698dcb170601a405885d90e221c4c0178bcb06b2134c6ff83bd087200e43b180551476288c52889cf003a0724467405580021ae43b1800500a2014e5108a39149e11c44e640518a6e159475387d50a4900e66ff863d0c76189401c404d850e024a017c7130e2218944fc863d0c76180c008871700021ae43a487830dfe1cc41458099005e00e64de8a951546104c524402f800a114c00086b90ec600bc2b084d707b200e43f287df15e21fe42f58e9b0e9500e6128856504fd00be00086b90ec600142298ea7119e234446987e3169e21f4128827f190e14dc65185a71ce228ca008c01100720b64017837d00a2189431d863d00de372c28e80d917960244026405180720b64017837d0022000435c8eeb0ffe14746338c07008e06b40cf805b066a0a2c02880a90bb601a41f981da80a317740cf83cb00c100be01c82d9005e3bbc02880ab014e2dfc03480450bba0f3402f405185b23bac026c731051500be01c801f009a1cdc00880010d7201446ff8ca905b21c5c00286030c4a18f44fc895900a633e46e580b10e263a9c3b188cf11a2234c42587ab17422d3c43e807918fe00bc2648da1190e240c52684610bd5014e38b8011009a00e416c8ca900a2007c312863d13f2014c39b89590c06000435c8dff0e261cc475387631796233c46880f70f562e845a78b1318fe06d42f68c8680a71cdc4ac80010d7237fc144828b034e372c05880f700021ae400286e90e263a9c46787ab174213240178e851b42240c1a283c480a30b641968783166e39345998c730512189431d81a71cca147201cc0010d7200e41778051065a1e0c035863d16960a2c07e80f9035a09dc162405180a200e477c804d0e6e004400086b91bfe28dc51d8a33000a15ac39b8717022a2f7c469887d00022e6c29b87151471014602687370e2e045400880010d7237fc002805113f21f3c4ac88cf11a6205c3d5887d00a618ec31e8ca11d2e31fc742812d173614dc4e68c211515014e008804d0e6e000435c8dff0e2e04543e788d1169e233c5d087ab102e27e44ac803905de014c77c871318fe1d8c02a81ab1c8a045c0ef80fb05221ccc41c405580021ae4787812d190e326c3e2405385de1384386405180720bbc026873700221c5c00086251b9e07ac7778ca10e26015423583d903521cdc35c8dff0cd2233c46887ab169e131c53b8a4d14fa272c34680768073013439b80110e2e000435c80050dd2380c02980651bfe0454028856b17be233c46988d50f5621f43d9802f19fa163c26385431b66260407283d9007218945bb85fd008a06d4129827901022eac4d080bb02e230bc58640818c4a0abc48b8def03562fdc104842d0a3900e6026805300021c5c0088e0300ca01442b587370d7237fc08a8bdf119e1eac47e858f13f204c44d0803905da06ac25e40518e6e045435c8dff14760a745118051102e0f6446787cf003a01f63448b7680cb014c0088e03009a1cdc38b80010d720ba419687830e2a1c4c4ac8065132a26bc5048a23069e01c65948b6c80cb1cdc4ac83711c06000435c80050dde1ba437b87591276233c46688d30f56201c404889310fa00bc67e83a911fa150c4c080e512120f6429b87a70f22169c24e8163074e370c5bb876300ca283c06480ea80cb1d645b68cad0a2605ca029c04d0e6e004438b8001000a1bbc37b894312f6240c53b8a1f140a1d6402983710e2a1c4c6a1895914fa14dc5ae868d00af2334403880911261e9c29280c91b7e10f407540538e2e287c026834f0002004453b87591356380c39b86b9000a28dc02989f90f9e256453a88d30a6e21f408f40538e2e287c1a7862500a61c4c53e4053857605c43ac868d1b4e33dc46a81b50f6632341c389cb04b20bb4101404d809a1c44542404d8022000400286f7009a189402982d911ea3bac01587731546015c17e853717dd015e31288f51dd61dcc4ee82d900560a4c02b8aac80a701340088001000a014c3c187731546056c1778ef914be01544ee805785ba2fba02ac1ab1daa2dfc399885480a7013431280110e2e1c540f58b650e22256421b4051935e0a74504881b017a3a8a026c01100021ae4002804d00a21c4c38887171546028c0c08e4502b501464fc87490f061dcc5518ab904aa056c77c8a5e809b27e400880010d72014431e81ab1e5a319c7898773009a297c3068ab880a3001402887110145014614989f900221c5c000800500a2) (ReplayFast.packedGroup 6 0x153404e816515c60f8c018403b800a1bbc00189db00023af45a68bcf006b1c8455f402f800a1bbc4dd82cb007e000435d8b79033606d40e080351d79008e00286ef1376276c4fc8ab700021ae41c98d090072361c5238991005e17b45d281b51d7a352c16c8b83067a066c011873c805f00143778ab713f200e46c3802e80730e4c00086b9000a1bbc55088d71c2600ea017caf111a2223c07480050dde2adc00086b91a120e4c4ed8a4713221aec39e819b08c5004600280030dde297400689bb09fe18f44ed8625156e180c00086b9150638041f28ebd05b20df46e580b1099621945788df908f61c64684400d800a1bbc001862513f22a4c31e89db156e180c52e80010d72003454184e507ca004443287ab15e221e423d85ef099a34240da8ebd07a6352c55088d706be363c5234011800a1bbc4fc8a930236246c1c983d31541003631e80490c4a27e400180050dde2adc3018a5d00022efc3a4800d002200bc75e80391b0e352455088d7072600ee1928ca280730c2c5df87490c7a276c3128ab7148e1fc43908a2e805f14545df82ef0f5e03341cc81510b761362008cbbf05de00143778ab700022afc0178399002205443bd8392805f00143778ab700022afc3458bbf0e92276c35c8ebd005e2f3c1908ba1148e04bc45083d300ee2a82006cbbf0e92001437780030c7a276c31289f9156e180c00086b9001a1c8438e8abf0726004475e812f0382361c4428325154100465df8749019a3bca006c63d00920014377800313b618944fc8ab70c060034008402f800a1bbc55f89db156e000475e8eb1179e0e4c4478d49103a2d32008c001000a1bbc55f868b05de1c9414483d31a92066c0a88a4701823af2006c2ef177e1d2431289f9000600143778ab714ba000435c800d0022178c0d681a70e320a2c1958393014e017c0348449032a0ef43c783d91c3900460278676801b176414440038e2e0044001802f0c4a18f400689f900922efc3c187810ee605443898038805f000c00880010d720974021806b005e0b6401d81ab1c520ccc032403b80a627e40178eeb0ee61d2416c801100d6000c00b825d000a074422987170e26301c0698dcb03b602c41df87310516026401d88cf10b61f8c26182510a6e09fa01dc0010d7200ec4ca806e80770004002803b0a6e01544ee8105149101562b28d4480a700bc77587730e921ffc16c801100d6000c12e800503a2114c38b871300021bdc47a87150e621cb414585dd01320efc0298055067a2e1426985f90d1201bc01d85371bd6036a037ca3b15460074511405580021ae402a8aa3132a1cf202ac001000a1bdc01d853716b6036a029c8cf11a2216c26180530a6e00ea029ca3b135e29444e782cb007e07a2017c01100d6000c00b825d00861c5c00086b900aa1c243a48773005e0114032871500a501960d58d7680a71c4c0e880010d72014c2358a3b135e2a8c5118a51139e28244ca83ff04ce187c56e8b03119e066c109402f80220974001806b00aa1c243b980430e2e1c4c0e889f9115200e2001c0110e2e000435c863b1df22ebc28881d1055e0ba400182d905da00bc3a487730e2a018403183d907ea1c4c03280b109b2164c0ac81530c7601140cf87310e5e1cb46e9813e80cb045400086b9000a06043b1874b119e234c46a8817174221f43d98ba7126e268460b8a0d13fe1b142f5406380c6135a030c5110c762ecc1fc8bdb090e10ca02ac7150022003400b800503a2114c38b8713005e1c0c3b9874905da0abc000803908d60ffc6e0840116061cb414285dd0fde0efc2c984d90162014c51d89af14a2273c60c803f03d22062029c11500021ae400286f7007614dc06d8565117a016c69a88d4809b169c43c88771742202444987a7007900be008800d0e0e144400b87130e2a0bb40e8871700021ae4017819b050a1c446ff803908d6134c6e08097020e013451d89af1546288c52889cf1412265430f86bb15f22b72026c0010d72001437b803b0a6e061c2b288bd0faa149a01dca21152a28e45278a8d139a1a3430f84708073000435c8dff000a3c3c03084290ec6013429b8052805f004400687070a22005c389871505da0abc0e887170bbe2c0c2f08683077e0edc003846b00021ae47878061000a1c441478dff022a10a404c874b009a02144678537102e281c57389cc802f005c780400d80221c5c00086b90c06189431d863d001a005c1be82af05d20b6438287130e2200e408a842904d601543ad874b119e205c14c80b109b2136c2c28404801b1c5c00086b9005e0abc17482d90e26003401d87111bfd01865d38af31c8d00ee002863b08a618944fc863d0c060004030806f00ca24bc4b188e7138a27044e7899d13aa27344e3868b0a6e129401d8879102e2e8414c85af038a1a7c05c80b507d901be388811480cb180c000806500aa27fa032c26700ca07045738819102e2bc44178ae305460e1a032c391140d018631e86251532289c4d98ca7147e2a2c4e98e5902e2323429b8c76801b189431e802f05b20774389870505d20abc008863b0c061c5c00086b90e2209ac08a83690852156c3b180550eb61d2c67a88cf11a2224c1b0881717422d3c0968299097202c454d815f09b2136c22f858507b21ddc00685eb04ae274c32d8aeb0d75015600080050de6290466289c50142)) (q (ReplayFast.packedGroup 6 0x1437b80030012277c00f8e75084632844f680010d721c6c3b9895f167218944f887131b61002600286f7000639d4004871113f500260008003000a1bdc4f480091d5e187c35c800d13e227e468182ab13d5003600286f7000627a400481e11cea0004312844f036a003428c89ed0ad6389c4f182f30055003631280031cea000400286f71bde379c15782f313da278c2b58baa8013000c73a8001000a1bdc31d851b001a27ec0048c5511be379c4f182af13da138c2d1856b119e2eac3d581b5163d00260f08001000a1bdc4f8860f001100363b98cf28013001437b89f913d627c414980010d72340c2b98e1915e2234439d89990eb2278c64889ec8007003477c80050dde000c69989db001a18ec0008009175e144415782e905b21c1c5238ebd0e92004401d83930692005c0588b99102e233c39e86890d222f6c55b40178692000400286ef002e205c467873f0e7a15843488179156d005e1a48b9f15ce06d45858ab68023003431d80090a221c1c3a48003175e0b6475e80050dde0ba452382af1a66011c4dd89db00021ae4550806100c613ec0b88ab713f20f6430781c111ae17bc443888d111e2d1443e80e9103a16b45bc829b092e038c28084208013000c00286ef137634cc4ed800d0c76000435c8a8309d2004452380091542381c0b880171dd61e5c38d8a931dda158c43c88810f561ecc2648e1b1919005e00086b91c0e00143778aa1148e26ec54184e91d7a065c38d8a9311ae1222004c0050dde000c52384e9001a18ec00086b90a2e1ffc17d8ebd0726264405e83490f6e2fb440d88170ae61f4c4678a9309961cf400483d900f9004600180050dde26ec00682e906fa00443c785b68023000c006863b05d233bc00286ef1506000435c8aa11c2638bc001800d0c760ba4677839306e2001427486ef1a66276c4ad89971242000437b80111d7a005c46788cd11a61eac403889310fa131c26480bb0a8e150c1ec80b11b962e145f08b771ac628bc34484730d5e2afc06480b6802f003431d8003000200143778bdf0e760cf434486911a962e1455b81d71b6e033c0434011800a13a4377895b132e000405e8b6d057e21a43d5881d119e323c1aa8ae905361cec1ab81b50d12262c55b400d9a66008c00286ef00060044541800d002e297400086b9005e00c439180391376009416c87ff0e3e14742df85b5039a1e3c14685328073000c00286ef14ba0004017874900222a0c27280310e360e4c34b802313b6256c35c80df00ea2a843cb8e2f06e200d438f8abe806b129430f84e50d62233c46888d30f562d3c43e84c90d1e16ac6928988806300bc3a48023000a000c3778a5d00222a0c272800d002e0004549803100ea2a8446b85630aba21e443a87ab0ff2131c43883d9016211ac5bb8b85067a1d145fc4031800a1bbc0018a93005e1d2452e800113b6187c01180111506139400680171376009416c87ff180e14740cd877b0f1e0e4c52386bb0ff61fe42cd8bf91c362402012c0050dde276c01f80010c3e139475e846b017a0afc1ec84cb10ca21a43da87d7004a1052017c0050dde000c4ed802314ba004454184e5001a005c0008eeb0e1207ac5b28ebd08d60abc4dd8a4707b202f461e803f10ca21a40f487d70049008e00286ef00060044541800d14ba2adc0118eeb1d7a07ac4dd80431c0222a44ed4023800a1bbc4fc8a93156e1394000874900f60e4c3bd8aa111ae158c1f54011801a000c00286ef14ba000435c825d0086004452380310046276c17681ab03be0824032822b1c51008e00080050dde2adc30689f904ba26ec0f0802f0046200c01d887d1542235c1ce40318022001400186ef14ba003412e89bb09fe010c00b80010d7201244ed861f006a1c6c3918393132200e416c846b00620ffc286857d16062f1c38f81ad01ae0734080853280930bb40d58ed5041208b40324035800a1bbc0018011148e2974006825d137613fc00086b9006a00ec5508e0711ae12941ce887910f60d844258b4f009500ee28682fa806b001437780030022291c006825d13760b2c52e80010c3e078400b86b90726264401c82d91d7a11ac102834907fe1434581819b0d761fec3fc8adf1b4e00d410a40398e1a1c2428687968023001400186ef14ba003412e89bb09fe000435c82e91b0e33bc5508e130726004455b803911ae0c94661887910ea212c3fc873b0d122ddc35983d90356371c30f89da8073000c00286ef14ba000469989db0c3e00341748cef0e46000c00286ef14ba361c0088ab700022a8425283930d72384c12e89bb09fe005c0f08031180e1c7c0d68abf0d1a00e439e833d170a241415280d5096601a46758183079a38fa01cc6b9119e23444258b4f19b21b1c1df86648063078412e86b908d639ac1ec8935108e1c7c3fc8da7157d00462f389f90071003600180050dde297400086b90c06189431e8ab713b600344dd8011004600c41748d870efa30245508359094a3af40e0803b179e1c6455f403b857e00fc27f888d111e1f9c3d880e9103a33640f782970982096419e8c6301e500c600286ef000618f44ed8625156e180c523802f0ff62c240018603000a1bbc3128ab70c7a276c523802f10061f9c3fd8adf13760b2c011803f09fe265c49080010d7200ec16c80d306fa01a46e583ad01621c6407780f1157e) (ReplayFast.packedGroup 6 0x233c46688d311aa1eac404889310fa0f740108a9712c21572010c7b3000a1bcc001823518261c5c7308a3d144a000435c87811d5227444078e4b00420c2c46c838114160b2c21189b08043000c6098781000a1bcc38b8a25130a252c48780010d721c4c5538ce51b7e0324632865b0e6a14d42938513021e042c5708375036e0902008c005000600340ab84e50de608d46098717144a000435c82e9065a1e0c38a8a890ae601ec552806d1792274400885190e2626c4672802b03ce282c058818516260a241ad81d51a2208c41d585c10e69004600286f313a2304c1b8800102ae139434b840912962a5c28e80df006a1c4c553400d8812000c11a8c1300021ae400286f300122abc0088d870f062a5c3ac800d0496007a008c003000a1bcc0048aaf098a08d4609871700021ae437b8a3d1cc21d6c0088a9710b21e040e88bcb0e162efc3018a0b055e0bb44d889d11c96008c38a8a890aee15d4010871303a5008601f875b130a252c46788d506c2205c3d986bb03de303c0b58021037a1fd2011c0050de6000c11a8c1300222a5c3c08bbf1362131442c870b05da274401f82af1796282c0e88603000200245578a3d0eb61c5c7308a25130a252c48786f71a522eac46788cd11aa06f40dc8361102e1ecc35d8b1706aa05ac01080b1016a1fcc5e387130f8e1e6c5448aa7087a0f041ed83b48023000400180050de600245578a3d0eb6304c38b8a25094a13dc008801f8e2a2a22008cb490aca14dc1dd400d8b3227e426789610719002604d8003800639d43888009000639d400286f700222074006899f0a2a045c4df836f13c6007c4f687810e2e108c59789e113be30844f8401f8002001437b800313f61d6401288d1169e008c0048011001a267c28a8117137e207403b8eaf003e34bc4ef82af069233dc57381b5161627c2012c0230012001437b8003002200344cf851513f6000401789ed0eb2009439e8def05e623a41a489e2805f008c00286f700060044006899f13f6002473a80010f021c5c666802e8047001437b80031cea000435c80228023001437b80031cea000435c801100471c4c68040118002001437b800313f6008c4f6875911aa39d4008873a805f278400e89e2804b00043ac86b9000a1bdc4fc8d031bd627aa011c8d5111e00240018e7500021ae400286f70f021c5c0e8850d13c2180c312863d0e1627c46818e19003a0b7c4f1400d800a1bdc00189fb001239d4000881d001a1d243ad875913c627b4639871703a214344df89e10c4a1c2c59989f1055e325c4ef400d8046001437b800313f639d4006802513da00462b28010804b158400480050dee000c4758967126639d400086b90f021c5c0e8850d165e2784301863b0c7a111c4f88d031d5e26fc38989eb13e615dc2ba8025003a2b744f18b3313bd00960008005119e23345d088931a7216bc6ee80c91b7e0f641ef8ad709ba02c404f40238012000c73a80050dee13ec27f89ed1d5e18ec0e8400d800a1bdc0018e7500221f5c00286f7000627ec00488eb12ce24cc73a80010d72003425f85370a8227b43c0871703a214344f086030c4a18ec31e870b13e2340c75789bf0e260abc39d803f13e6233c46680f301de1eb45d08809112605140df80c9078d00363f480050dee000c4fd8e7500021ae400683710e2627cc6808b5d119a202444985250a4e10f4011871713c1008e0008dbf000a1bdc475896712661bbc064810f021602da006c7e90fae001437b800313f600244758967126639d400086b913c6003438b81d113c201fc30186250c7618f41a288cf119a27c46818eaf137e1c4c5c78ba1101217b41f183df010627ca006c003000a1bdc4f189fb1cea27b40b885a710ea1fe438b807e8013000c73a87130046001437b8003004a27b4018802f13e60024006804713d2267c2748e75000227ec3ac86b1002e233c469885b0f5621f426383d90e2a27ac29b87911986169c24b8eaf01c21404218403193d2257c2b5871b13f500960018e750e220092017c0050dee000c4f48009133e13a400086b9006100960018e750e26001437b89e913f6009400286f7000627a4004899f09d200344df8e750e2e27844fd802b13be000435c8d01005e00c6312863b070500be00286f7000627ec73a87810e2e278400689bf0012267c00086b9166e1c2438389e3055e145c3ad801d068a3abc5d888cf0c3e00fc227836107f500ae05e82bf16da2e2c647400d800a1bdc00189e90012267c2748e7500021ae40068f2d0e26277c38b89e1004627ec680834f00e200962b980108047000c10e4017989a1ac2006c0050dee000c4f48009133e13a473a80010d721d243c187810ee6278c4f689fb02e2359c2b589df001a27e468189eb023a1cea004c0031cea001437b8009137e18f401289ed1c8a1dcc4fd8017004500963c08d6c8047001437b89e913f227ac2b980010d72340c4f882f51cea1664271875903ce2fc40588eaf015e1e0c1f84017800a1bdc00189fb001226fc17a863d13d239d4000826f1b4a00ac3a4878109c2278c4f6856b001a277c2d1839f0a6e004638a89ea801b18f447a400981be001437b800313d239d400081e10012277c4748423003e27b46508eaf094a187c00689fb0eb215ac5f889f10c4a113c01581d513c6311c65a8267076e17e43448bfa801b))) (q (q (ReplayFast.packedGroup 6 0x284c15782e515ce2762009c0031c1e1d7c5bf865b0002001437487111596002455e868d044e2f9400a88cc801b001437480030ebe383c37b89f7003e003460080010e222b2c0048abd0d1a255c48e89930dde004c54880171042225446780c91b7e00743a180230aea2dfc09180ea803f1c445658345069e00845228a1300660cb416985db0511005e00b88170006001437480131522383c0068c01077e000437b89f70ebe1c445658009157a1a3435c801b148a0cb43c487350cb61a0c5bf85d50bb60a241eb86511c7605f415782e51372225c50989d911a20a5c5748ae70e8606d45408ab50ac212442e4401b8002001437480031c1e1c445658009157a1a344ab891d13261d6c00e8be5119a198c330880911261954107801b0a5614a42bb85751229006e00180050dd2002455e80011c1e1d7c3888acb0d1a224c32a820f0422255c48e89930d72043c0858ae10f3a0ed43e383d908e60f9c1ed8ab514b6189c35a4017902e000c00286e900262a4400086f713ee383c3af87111596002455e868d12ae24744c9843f087a10ec00b801b033606ac2ec89d9006629141a2801d119a201c44980c9003e0c0c1838127004b043c016401f8002001437480031c1e1c445658009157a1a3400e88cd112603244688b4f100e099c1a2875b087610f421f859912ae24744c982110c9e2b8436486cb060a187c1888d408037000c00286e900262a4440b801700122af421d843f10b6383c0068c01077e000437b89f70ebe1c44565868d12ae24744c985df0c06006c02f83cf079a008401188cd11a2201c4498b4f0192007c108864f15c20c1418587350e921e243648a4504ce0c444ec879d01123822011c68d003a369c5228749065a1cd200fc0050dd2000c4ab891d13261bdc4fb8303060e007c1858ae109a2062c56c806880431c445658345069e2914509832d0219007e00286e90dee000c4fb8303060e0c2c2918ea10985006e40b8017000600143748009157a10ec21e843f1742216c707800d18020efc00086f713ee1c44565868d12ae24744c98123066a1cd43c4828f148a02640558345003a23344038893002a03243278307021e044429186950986057455a4017800600143748009157a10f421f800d00021bdc4fb8e0f0ebe1c44565868d12ae24744c9865b0d062dfc2ed8007002a233400e8a451c76284c14483d7069e0abc17289b9191e0a5c4ec8355016a055200ac123000600143748009157a10ec21e843f00021bdc4fb8e0f0e222b2c3468957123a264c40488930192194c3ce8211041e1e6c57087c70aee149c25f808f016602fc4dc8a1301561252009c0031c79004622c84751a81003600286e90dee000c4fb8e0f0ebe1a14022800d004e2a42006c0050dd21bdc00189f71c1e0ccc3af81ad0d0a016402e8001008a003439a8789148a004413389d90c7e382400a83d08023000c00286e900122af400086f713ee383c3af871115961a341998685001a1cd43c48a45003a23344498dbf11aa1ecc4688b4f1012233c5d08817035a0a241578345051e1d24022860300b2017410c859912ae24744c986b90d9a0e1c0948ae50fda214c00880ad002a0f442048627094e2ad469d857501ce0802008c2af000a1ba437b800313ee037c16b8175028e284a006c0050dd21bdc00189f71c1e1d7c0228603066606b410c83bf00021c445658009157a1a3429a872f051e0a2404c82af0022276400982e7148a007413388cf001a342a009c0050dd2000c3af86f713ee06b47078333051e0a2400889d9013214d43428059077e002455e8711159626e411980ad0c4e0f2c20f842b002602440908e871502139c2b9802b0986284c42b82d3055a1fe4522833d0741004631f82eb046500362708003000a1ba40048abd0002383c3888acb0d1a007446688931b7e23543d988d1169e20244678ba1068a1d6c2cc8957123a264c36683870252125c0b18ae50b9a1fb42b0803d0a4e2ad4087815d01be05d2004c0030e26383a001c00318261c4c00180050de6004451e800d14a608d46098717144a000435c8aa700122abc62d875b1cc2007446a87b3003e1e0454b80171b9e26c409584fb13a20bb462980290035007e0008003000a1bcc0088a3d00122abc3ad800d14a608d460986b9003e31f428b89271c860bb478b401f800600143798009155e00440068a53046a304c38b80170c5e373c6208ce91dd6138400dce0b0341005e00180050de62a5c00086b90012316c6098717144a2a9c0088a3d155e00744668893019220244678ba111aa39843ad89851296243c55289f91512133c4b08dbf00a21e9c28985270f3a10fc21e803d0ca6043c57087c70d82070c1204011800a1bcc0018c130e26026c5578003000a1bcc11a8c13001a294c01b8aa50f061c5c0008aa7189201ac5e486030a2e144454b81570eb2005c0d180b11de5003600180050de608d46098717144a000435c8409001a055c27280110e92006c51e82e9065a002455787590e2a2a5c544857300d62f2443180ed13622744323802b141639340c2828906b634441d58d710b8202b439a80130461006e00880031826000400286f30eb6006a008c003000a1bcc0088009155d00460018c13000a1bcc00f80050de6000c609871700223984000800d02ae139434b84090a4215cc03d88ed154a) (ReplayFast.packedGroup 5 0x309a007c33501560a3a005c0031c1e1c4400180050dd2383c0008acb00161a34062400b800600143748e0f018a000400180050dd2002454f8acb0eb2002c51686f713ee1d7c0d589d90336255c48e89931c1e1c544028a9118161cec466880911261e9c29285130a4e03246df843f087a0092006c001000600143748009153e1d645168957123a264c37786f70a6e159402b873a8017000c38b8e0e8013000c70780050dd2002438b8a2c8013000400286e900061bdc4fb8e0f0ebe1c445658009157a1a34006800b1042225446780c9003a29141968789001e196c5bf86510246004a007c5dd001e178a005c00d0002001437480030dee27dc707875f0e222b2c0048abd0d1a16644ab891d1326002c2ee85e30c0600840cd81ab035a27646008023119a234446a880711262d3c3d980c9002229143ad8b5f0cc200541888ae50e2a2a4400b864f087e10f4183810f15c22b5c0db8190802f000c00286e91c1e002c37b89f70ebe00342f181ad180216642ee80210356276400087111596002455e8023119a201c46a87b30d1a224c0648011148a1d6c4688b4f0c062d7c33080150e2a2a44404865500360bfc25d8528802b000413380050dd2000c48e8993060a0e041c282cb024a050c3de4011865a1e2439a400b9742000c00286e900122af437b89f71c1e1d7c3888acb00021ae432d868316fe1a140038123001606ac4ec8017002200543a4875b156a29145e7817d14262e5468c8b2c802f0cf41a2834f148a284c3c4817d1729005600286e900061bdc4fb875f035627640d385d71c1e2dfc2aa81230d06196c00680010e222b2c0048abd0d1a1ae400887490eb61c545228a9102fa005446687430ac215cc54084b30b9202a403984911c9a069200ac0031c1e1d7c5bf81230cb6000400286e90e222b2c0048abd0d1a201c44980c900261942008c001000a1ba40018e0f0e222b2c0048abd0d1a166448e89931b4e2f9446688d1100e224c5a780c900262d7c133861f00221b2a009c003000a1ba40048abd0dee383c3888acb12ae24744c986ef0e2a2a4421e843b01d5002e0018e0f0ebe2dfc32d800d0002001437486f713ee1c445658009157a1a342f080210026369c5f288cd002a002a009c003000a1ba43af800d0bc2205c009862714b61bdc4fb8bf713b2383c010860316fe048c341868510961f8c3888acb0b32255c48e899300021d6c52286df1c760f5c09c8099142626e40ae82af191e0a5c1aa81bd037200fc05a80f302ee1fac3e3879b07b6126c1e0840e8027001437480030ebe383c37b89f700421a0c3888acb00022ad471e8a9100261d6c5228e3b0272)) (q (ReplayFast.packedGroup 4 0x1d7c7078715181629144bc800b153e255c48e8e29051e0a244ec8099055e0b5c13389b9091e05c438b8a2d002a32341c4834106860c3c188895106f216b41df887b00262d3c32d86cf0c06178200ac0050dd2000c000875f1c1e1bdc4fb8009001e002c147828905ae1c5c516848f1372026438a8c0b148a2a7c417883310b621f4261839d077e296c00a8cd115690056001875f0016001437486f713ee383c0098b7f0bc2180c091865b1a3e2af45228009153e003c14482d7137205c424780011c52276413382af0d721c546058a9112f2255c48e868b003200442d888a1114e159c1878ba110fa377477b401380061d7c00585e2802300043458003000a1ba45228009153e26e40b8848f0d72383c38a8c0b152225e44ab891d13260132007c0010d72000c3af8e0f000a1ba437b89f700121c54005800f16fe00442f1845b0a7500460018e0f000a1ba437b89f7000e0c9c3af800f16fe002400086b90e2a302c4bc800b153e1c4438988050bc62b2c02d83cf14b5003e0018e0f0e2e000c7078711000a1ba40018a2d001e1d7c37b89f71c1e284c00480010d721c546058a91148a25e454f8957123a264c5658de90aca1c4c466805b157a20244498a5b0d1a144c31f8d890ca5003e00180050dd21bdc4fb800b1c1e0cd404a800f05f2) (q (ReplayFast.packedGroup 3 0x400180050dd22af470780070e222b2c3468371001a38f454840078016000c00286e900122a7c37b89f71c1e1d7c00086b912f2291438a8c0b001e004c185832706660cd40038b7f002e26e400a89d905aa00442f28065079e010a008c003000a1ba43af8e0f0dee27dc00780010012002c35c87151816004c19a8b7f064e0ccc0038017153e25e4522830b137200544ec82d50e262af46c081cf00ce378c51686030c7e004452d851f0ac21364020401785ae125405385e30bbe0f3c1e6806903961c4c0cc82a5049a085a00ac267118a20cc43e839d14b60f3c2f14013800a1ba437b800313ee003c00480010d72) (ReplayFast.packedGroup 0 0xc70787130e2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095404 : (runProg 6 (evenMask 217) (s1095404,get4 s1095404 0) p1095404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  intro h58 h106 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095404 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z998,Z4065,Z998,Z998⟩,Z1789,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3764,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1306,Z4129,Z1306,Z1306⟩,(R u7 Z1977 7),Z2794⟩,⟨⟨Z577,(R Z3918 u106 106),Z577,Z577⟩,(R Z1449 u25 25),Z2239,Z3096⟩,⟨⟨Z786,Z3999,Z786,Z786⟩,Z1609,Z2411,Z3302⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3593,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1074 6),Z4081,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1830,Z2667⟩,⟨⟨Z434,Z3828,Z434,Z434⟩,⟨Z1356,Z4145,Z1356,Z1356⟩,Z2023,Z2823⟩,⟨⟨(R Z627 u69 69),Z3935,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1508,Z2276,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z860,Z4017,Z860,Z860⟩,Z1629,Z2453,Z3320⟩⟩,⟨⟨⟨Z162,Z3641,Z162,Z162⟩,⟨Z1132,Z4097,Z1132,Z1132⟩,(R Z1875 u5 5),Z2690⟩,⟨⟨Z487,Z3873,Z487,Z487⟩,⟨Z1384,Z4161,Z1384,Z1384⟩,(R u58 Z2137 58),Z2872⟩,⟨⟨Z686,(R Z3958 u106 106),Z686,Z686⟩,Z1536,Z2336,(R Z3236 u59 59)⟩,⟨⟨Z907,Z4033,Z907,Z907⟩,Z1695,Z2474,Z3376⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3718,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1174,(R Z4113 u106 106),Z1174,Z1174⟩,(R u6 Z1924 6),Z2756⟩,⟨⟨Z528,Z3902,Z528,Z528⟩,Z1410,Z2223,Z2910⟩,⟨⟨Z735,Z3980,Z735,Z735⟩,Z1571,Z2382,Z3276⟩,⟨⟨Z951,Z4049,Z951,Z951⟩,Z1751,(R (R Z2591 u113 113) u122 122),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z4069,Z1003,Z1003⟩,Z1799,Z2651⟩,⟨⟨Z368,Z3787,Z368,Z368⟩,⟨(R (R Z1317 u89 89) u122 122),Z4133,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2806⟩,⟨⟨Z586,Z3922,Z586,Z586⟩,(R Z1475 u89 89),Z2243,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z791,Z4003,Z791,Z791⟩,Z1613,Z2415,Z3306⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3613,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1095 70),Z4085,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1837,Z2677⟩,⟨⟨Z453,Z3832,Z453,Z453⟩,⟨(R (R Z1372 u89 89) u123 123),Z4149,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2035,Z2839⟩,⟨⟨(R u6 Z647 6),Z3940,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1518,(R (R Z2301 u41 41) u61 61),(R u58 Z3176 58)⟩,⟨⟨Z882,(R Z4021 u106 106),Z882,Z882⟩,Z1638,Z2459,Z3328⟩⟩,⟨⟨⟨Z189,Z3653,Z189,Z189⟩,⟨(R u71 Z1146 71),Z4101,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1884,Z2698⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,⟨Z1389,Z4165,Z1389,Z1389⟩,(R (R Z2193 u41 41) u59 59),Z2881⟩,⟨⟨(R u7 Z697 7),Z3964,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1541,Z2343,Z3264⟩,⟨⟨Z924,(R Z4037 u106 106),Z924,Z924⟩,Z1718,Z2484,Z3384⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3724,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1184,(R Z4117 u106 106),Z1184,Z1184⟩,(R u70 Z1944 70),Z2764⟩,⟨⟨Z537,Z3906,Z537,Z537⟩,Z1414,Z2227,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z749,Z3984,Z749,Z749⟩,Z1582,Z2387,Z3280⟩,⟨⟨Z973,Z4053,Z973,Z973⟩,Z1760,Z2613,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,Z4073,Z1022,Z1022⟩,Z1821,Z2655⟩,⟨⟨(R u65 Z396 65),Z3801,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1321 u122 122),Z4137,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2003 71),Z2811⟩,⟨⟨Z599,Z3926,Z599,Z599⟩,Z1484,Z2257,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4008,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1618,Z2425,Z3310⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3617,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1848,Z2682⟩,⟨⟨Z474,Z3858,Z474,Z474⟩,⟨Z1376,Z4153,Z1376,Z1376⟩,Z2059,Z2853⟩,⟨⟨(R u70 Z667 70),Z3946,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1523,(R u125 Z2318 125),(R u125 Z3188 125)⟩,⟨⟨Z894,Z4025,Z894,Z894⟩,(R u1 Z1647 1),Z2464,Z3337⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3663,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1153 71),Z4105,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z513,Z3884,Z513,Z513⟩,Z1395,Z2203,Z2887⟩,⟨⟨(R u71 Z720 71),Z3970,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1549,Z2359,Z3268⟩,⟨⟨Z935,Z4041,Z935,Z935⟩,(R Z1741 u106 106),Z2541,Z3401⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3739,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1204,(R Z4121 u106 106),Z1204,Z1204⟩,Z1952,Z2780⟩,⟨⟨Z552,Z3910,Z552,Z552⟩,Z1419,Z2231,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z758,Z3990,Z758,Z758⟩,Z1587,Z2392,Z3284⟩,⟨⟨Z977,Z4057,Z977,Z977⟩,Z1772,(R Z2619 u59 59),Z3479⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3577,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1057,Z4077,Z1057,Z1057⟩,Z1825,Z2660⟩,⟨⟨Z421,Z3817,Z421,Z421⟩,⟨(R (R Z1345 u25 25) u59 59),Z4141,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2016,Z2815⟩,⟨⟨Z612,Z3931,Z612,Z612⟩,Z1492,Z2268,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4012,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1623,Z2435,Z3315⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3623,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1116 7),Z4093,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,Z2686⟩,⟨⟨Z480,Z3862,Z480,Z480⟩,⟨Z1380,Z4157,Z1380,Z1380⟩,Z2063,Z2859⟩,⟨⟨(R u70 Z676 70),Z3952,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1531,Z2331,Z3231⟩,⟨⟨Z900,Z4029,Z900,Z900⟩,(R u65 Z1673 65),Z2469,Z3353⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3708,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1163,Z4109,Z1163,Z1163⟩,(R u6 Z1909 6),(R Z2749 u113 113)⟩,⟨⟨Z522,Z3896,Z522,Z522⟩,Z1405,(R (R Z2219 u105 105) u123 123),Z2906⟩,⟨⟨(R u71 Z727 71),Z3974,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1561,(R Z2377 u106 106),Z3272⟩,⟨⟨Z945,Z4045,Z945,Z945⟩,Z1746,Z2583,Z3412⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3760,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1213,Z4125,Z1213,Z1213⟩,(R u7 Z1967 7),Z2790⟩,⟨⟨Z566,Z3914,Z566,Z566⟩,Z1426,Z2235,(R u58 Z2972 58)⟩,⟨⟨Z766,(R Z3994 u106 106),Z766,Z766⟩,Z1597,Z2399,Z3295⟩,⟨⟨Z987,Z4061,Z987,Z987⟩,Z1780,(R (R Z2641 u113 113) u123 123),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3514,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,(R Z4066 u106 106),Z999,Z999⟩,Z1794,Z2647⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3775,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1307,Z4130,Z1307,Z1307⟩,(R u71 Z1991 71),Z2796⟩,⟨⟨Z578,Z3919,Z578,Z578⟩,(R (R Z1450 u25 25) u61 61),Z2240,Z3097⟩,⟨⟨Z787,Z4000,Z787,Z787⟩,Z1610,Z2412,Z3303⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3596,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1077 6),Z4082,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1834,Z2674⟩,⟨⟨Z437,Z3829,Z437,Z437⟩,⟨Z1365,Z4146,Z1365,Z1365⟩,Z2025,Z2833⟩,⟨⟨Z633,Z3936,Z633,Z633⟩,Z1512,Z2285,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z870,Z4018,Z870,Z870⟩,Z1634,Z2455,Z3321⟩⟩,⟨⟨⟨Z163,Z3644,Z163,Z163⟩,⟨(R u71 Z1139 71),Z4098,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1879,Z2691⟩,⟨⟨Z490,Z3874,Z490,Z490⟩,⟨Z1386,Z4162,Z1386,Z1386⟩,(R Z2139 u41 41),Z2875⟩,⟨⟨(R u7 Z688 7),Z3959,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1537,Z2340,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z911,Z4034,Z911,Z911⟩,Z1696,Z2479,Z3378⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3719,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1176,(R Z4114 u106 106),Z1176,Z1176⟩,(R u70 Z1938 70),Z2757⟩,⟨⟨Z529,Z3903,Z529,Z529⟩,Z1411,Z2224,Z2911⟩,⟨⟨Z739,Z3981,Z739,Z739⟩,Z1572,Z2383,Z3277⟩,⟨⟨Z957,Z4050,Z957,Z957⟩,Z1752,(R (R Z2592 u113 113) u122 122),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z4070,Z1004,Z1004⟩,Z1806,Z2652⟩,⟨⟨(R u1 Z370 1),Z3789,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4134,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1999 71),Z2807⟩,⟨⟨Z590,Z3923,Z590,Z590⟩,Z1481,Z2254,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z792,Z4004,Z792,Z792⟩,Z1614,Z2419,Z3307⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3614,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1097 70),Z4086,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1839,Z2678⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨(R Z1373 u123 123),Z4150,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2045,Z2840⟩,⟨⟨(R u6 Z648 6),Z3941,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1519,(R (R Z2302 u41 41) u61 61),(R Z3182 u61 61)⟩,⟨⟨Z886,Z4022,Z886,Z886⟩,Z1639,Z2460,Z3331⟩⟩,⟨⟨⟨Z190,Z3654,Z190,Z190⟩,⟨(R u71 Z1148 71),(R Z4102 u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,Z2700⟩,⟨⟨Z506,Z3881,Z506,Z506⟩,⟨Z1392,Z4166,Z1392,Z1392⟩,(R (R Z2194 u41 41) u59 59),Z2883⟩,⟨⟨(R u7 Z703 7),Z3965,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1543,Z2345,Z3265⟩,⟨⟨Z926,Z4038,Z926,Z926⟩,Z1722,Z2485,Z3385⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3733,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1187,(R Z4118 u106 106),Z1187,Z1187⟩,(R u70 Z1947 70),Z2767⟩,⟨⟨Z545,Z3907,Z545,Z545⟩,Z1415,Z2228,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z751,Z3985,Z751,Z751⟩,Z1583,Z2388,Z3281⟩,⟨⟨Z974,Z4054,Z974,Z974⟩,Z1763,(R (R Z2615 u49 49) u59 59),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1051 u69 69),Z4074,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1822,Z2656⟩,⟨⟨(R u65 Z399 65),Z3803,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1322,Z4138,Z1322,Z1322⟩,(R u71 Z2004 71),Z2812⟩,⟨⟨Z607,Z3927,Z607,Z607⟩,Z1485,Z2258,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u65 Z821 65),Z4009,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1619,Z2432,Z3312⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3618,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1103 70),Z4090,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1849,Z2683⟩,⟨⟨Z475,Z3859,Z475,Z475⟩,⟨Z1377,Z4154,Z1377,Z1377⟩,Z2060,Z2854⟩,⟨⟨(R u70 Z670 70),Z3947,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1525,(R Z2324 u105 105),Z3199⟩,⟨⟨Z896,Z4026,Z896,Z896⟩,(R u1 Z1653 1),Z2466,Z3339⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3690,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1155 71),Z4106,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1901 u69 69),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z516,Z3885,Z516,Z516⟩,Z1402,Z2205,Z2888⟩,⟨⟨(R u71 Z721 71),Z3971,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1550,Z2369,Z3269⟩,⟨⟨Z937,Z4042,Z937,Z937⟩,(R Z1743 u106 106),(R Z2564 u49 49),Z3403⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3756,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1207,(R Z4122 u106 106),Z1207,Z1207⟩,Z1958,Z2784⟩,⟨⟨Z553,Z3911,Z553,Z553⟩,Z1420,Z2232,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z760,Z3991,Z760,Z760⟩,Z1589,Z2394,Z3291⟩,⟨⟨Z978,Z4058,Z978,Z978⟩,Z1775,Z2627,Z3488⟩⟩⟩,⟨⟨⟨⟨Z35,Z3578,Z35,Z35⟩,⟨(R u6 Z1060 6),Z4078,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,Z2663⟩,⟨⟨Z424,Z3823,Z424,Z424⟩,⟨(R (R Z1346 u25 25) u59 59),Z4142,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2017,Z2817⟩,⟨⟨Z613,Z3932,Z613,Z613⟩,Z1493,Z2269,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z845,Z4014,Z845,Z845⟩,Z1624,Z2444,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1118 7),Z4094,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1860,Z2687⟩,⟨⟨Z481,Z3863,Z481,Z481⟩,⟨Z1381,Z4158,Z1381,Z1381⟩,(R u58 Z2134 58),Z2862⟩,⟨⟨(R u70 Z677 70),Z3954,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1532,Z2332,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z902,Z4030,Z902,Z902⟩,(R u65 Z1679 65),Z2471,Z3372⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3710,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1168,Z4110,Z1168,Z1168⟩,(R u6 Z1914 6),Z2753⟩,⟨⟨Z525,Z3899,Z525,Z525⟩,Z1406,(R (R Z2220 u105 105) u123 123),Z2907⟩,⟨⟨(R u71 Z729 71),Z3975,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1565,(R Z2378 u106 106),Z3273⟩,⟨⟨Z947,Z4046,Z947,Z947⟩,Z1747,Z2586,Z3422⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3761,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1269,Z4126,Z1269,Z1269⟩,(R u7 Z1968 7),Z2791⟩,⟨⟨Z568,Z3915,Z568,Z568⟩,Z1428,Z2236,Z3052⟩,⟨⟨Z769,Z3995,Z769,Z769⟩,Z1602,Z2401,Z3296⟩,⟨⟨Z988,Z4062,Z988,Z988⟩,Z1783,(R (R Z2642 u113 113) u123 123),Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3515,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,Z4067,Z1001,Z1001⟩,Z1795,Z2648⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3784,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1309,Z4131,Z1309,Z1309⟩,(R u71 Z1993 71),Z2797⟩,⟨⟨Z579,Z3920,Z579,Z579⟩,(R (R Z1451 u25 25) u61 61),Z2241,Z3098⟩,⟨⟨Z789,Z4001,Z789,Z789⟩,Z1611,Z2413,Z3304⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3603,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1079,Z4083,Z1079,Z1079⟩,Z1835,Z2675⟩,⟨⟨Z442,Z3830,Z442,Z442⟩,⟨(R (R Z1370 u89 89) u123 123),Z4147,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2028,Z2837⟩,⟨⟨(R u6 Z635 6),Z3937,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1513,(R (R Z2297 u41 41) u61 61),(R u125 Z3155 125)⟩,⟨⟨Z875,Z4019,Z875,Z875⟩,Z1635,Z2456,Z3322⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,⟨(R u71 Z1142 71),Z4099,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2693⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,⟨Z1387,Z4163,Z1387,Z1387⟩,Z2170,Z2878⟩,⟨⟨(R u7 Z691 7),Z3960,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1538,Z2341,Z3246⟩,⟨⟨Z913,Z4035,Z913,Z913⟩,Z1704,Z2482,Z3380⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3721,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1178,(R Z4115 u106 106),Z1178,Z1178⟩,(R u70 Z1940 70),Z2758⟩,⟨⟨Z533,Z3904,Z533,Z533⟩,Z1412,Z2225,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z745,Z3982,Z745,Z745⟩,Z1573,Z2385,Z3278⟩,⟨⟨Z968,Z4051,Z968,Z968⟩,Z1754,(R Z2593 u122 122),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1013,Z4071,Z1013,Z1013⟩,Z1817,Z2653⟩,⟨⟨(R u1 Z379 1),Z3791,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4135,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2000 71),Z2808⟩,⟨⟨Z593,Z3924,Z593,Z593⟩,Z1482,Z2255,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4006,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1616,Z2420,Z3308⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3615,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1099 70),Z4087,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1840,Z2679⟩,⟨⟨(R Z469 u106 106),Z3849,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4151,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2051,Z2843⟩,⟨⟨(R u70 Z661 70),Z3944,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1520,(R u125 Z2305 125),(R u125 Z3186 125)⟩,⟨⟨Z889,Z4023,Z889,Z889⟩,Z1640,Z2461,Z3333⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3656,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1150 71),Z4103,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,Z2703⟩,⟨⟨Z510,Z3882,Z510,Z510⟩,⟨Z1393,Z4167,Z1393,Z1393⟩,(R Z2195 u59 59),Z2884⟩,⟨⟨(R u7 Z706 7),Z3966,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1544,Z2357,Z3266⟩,⟨⟨Z929,Z4039,Z929,Z929⟩,Z1725,Z2486,Z3386⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3735,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1194,(R Z4119 u106 106),Z1194,Z1194⟩,(R u70 Z1949 70),Z2768⟩,⟨⟨Z550,Z3908,Z550,Z550⟩,Z1416,Z2229,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z752,Z3986,Z752,Z752⟩,Z1584,Z2389,Z3282⟩,⟨⟨Z975,Z4055,Z975,Z975⟩,Z1768,(R (R Z2616 u49 49) u59 59),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1053 u69 69),Z4075,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1823,Z2657⟩,⟨⟨(R u65 Z405 65),Z3805,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1330,Z4139,Z1330,Z1330⟩,Z2005,Z2813⟩,⟨⟨Z609,Z3928,Z609,Z609⟩,Z1486,Z2259,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u65 Z824 65),Z4010,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1620,Z2433,Z3313⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3619,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z4091 u106 106),Z1105,Z1105⟩,Z1850,Z2684⟩,⟨⟨Z477,Z3860,Z477,Z477⟩,⟨Z1378,Z4155,Z1378,Z1378⟩,Z2061,Z2856⟩,⟨⟨(R u70 Z673 70),Z3948,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1526,Z2329,(R Z3210 u122 122)⟩,⟨⟨Z898,Z4027,Z898,Z898⟩,(R (R Z1661 u41 41) u49 49),Z2467,Z3341⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3696,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1156 71),Z4107,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1902 u69 69),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z519,Z3886,Z519,Z519⟩,Z1403,Z2214,Z2891⟩,⟨⟨(R u71 Z723 71),Z3972,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1553,Z2371,Z3270⟩,⟨⟨Z939,Z4043,Z939,Z939⟩,(R Z1744 u106 106),Z2579,Z3405⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3758,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1210,Z4123,Z1210,Z1210⟩,(R u7 Z1962 7),Z2785⟩,⟨⟨Z556,Z3912,Z556,Z556⟩,Z1421,Z2233,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z761,Z3992,Z761,Z761⟩,Z1591,Z2396,Z3292⟩,⟨⟨Z979,Z4059,Z979,Z979⟩,Z1777,Z2630,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3579,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1069 6),(R Z4079 u106 106),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1827,Z2665⟩,⟨⟨Z425,Z3826,Z425,Z425⟩,⟨(R Z1347 u59 59),Z4143,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2019,Z2818⟩,⟨⟨Z618,Z3933,Z618,Z618⟩,Z1494,(R Z2271 u106 106),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z847,Z4015,Z847,Z847⟩,Z1626,Z2445,Z3318⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨(R u7 Z1120 7),Z4095,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1866,Z2688⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,⟨Z1382,Z4159,Z1382,Z1382⟩,Z2135,Z2867⟩,⟨⟨(R u70 Z679 70),Z3956,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1534,Z2333,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z903,Z4031,Z903,Z903⟩,(R (R Z1687 u105 105) u113 113),Z2472,Z3373⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3712,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1170,Z4111,Z1170,Z1170⟩,(R u6 Z1918 6),Z2754⟩,⟨⟨Z526,Z3900,Z526,Z526⟩,Z1407,(R Z2221 u123 123),Z2908⟩,⟨⟨(R u71 Z730 71),Z3976,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1566,(R Z2380 u106 106),Z3274⟩,⟨⟨Z948,Z4047,Z948,Z948⟩,Z1748,(R (R Z2588 u113 113) u122 122),Z3425⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3762,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u58 Z1289 58),Z4127,(R u58 Z1289 58),(R u58 Z1289 58)⟩,(R u7 Z1971 7),Z2792⟩,⟨⟨Z569,Z3916,Z569,Z569⟩,Z1431,Z2237,(R Z3077 u59 59)⟩,⟨⟨Z781,Z3996,Z781,Z781⟩,Z1604,Z2409,Z3297⟩,⟨⟨Z990,Z4063,Z990,Z990⟩,Z1784,(R (R Z2644 u113 113) u123 123),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z4068,Z1002,Z1002⟩,Z1798,Z2650⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3786,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1312,Z4132,Z1312,Z1312⟩,(R u71 Z1994 71),Z2803⟩,⟨⟨Z580,Z3921,Z580,Z580⟩,(R (R Z1454 u25 25) u61 61),Z2242,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z790,Z4002,Z790,Z790⟩,Z1612,Z2414,Z3305⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3610,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1089 70),Z4084,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1836,Z2676⟩,⟨⟨Z450,Z3831,Z450,Z450⟩,⟨(R (R Z1371 u89 89) u123 123),Z4148,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2033,Z2838⟩,⟨⟨(R u6 Z641 6),Z3938,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1514,(R (R Z2299 u41 41) u61 61),Z3158⟩,⟨⟨Z880,Z4020,Z880,Z880⟩,Z1636,Z2458,Z3327⟩⟩,⟨⟨⟨Z188,Z3652,Z188,Z188⟩,⟨(R u71 Z1144 71),Z4100,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1883,Z2696⟩,⟨⟨Z500,Z3878,Z500,Z500⟩,⟨Z1388,Z4164,Z1388,Z1388⟩,(R (R Z2191 u41 41) u59 59),Z2880⟩,⟨⟨(R u7 Z694 7),Z3962,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1540,Z2342,(R Z3262 u123 123)⟩,⟨⟨Z916,Z4036,Z916,Z916⟩,Z1707,Z2483,Z3382⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3722,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1181,(R Z4116 u106 106),Z1181,Z1181⟩,(R u70 Z1941 70),Z2760⟩,⟨⟨Z534,Z3905,Z534,Z534⟩,Z1413,Z2226,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z746,Z3983,Z746,Z746⟩,Z1581,Z2386,Z3279⟩,⟨⟨Z972,(R Z4052 u106 106),Z972,Z972⟩,Z1758,Z2594,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,Z4072,Z1019,Z1019⟩,Z1820,Z2654⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3792,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4136,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2002 71),Z2810⟩,⟨⟨Z596,Z3925,Z596,Z596⟩,Z1483,Z2256,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z804 1),Z4007,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1617,Z2421,Z3309⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3616,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1100 70),Z4088,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1847,Z2681⟩,⟨⟨(R Z472 u106 106),Z3854,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1375,Z4152,Z1375,Z1375⟩,Z2054,Z2844⟩,⟨⟨(R u70 Z664 70),Z3945,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1522,(R u125 Z2316 125),(R u125 Z3187 125)⟩,⟨⟨Z892,Z4024,Z892,Z892⟩,(R u1 Z1644 1),Z2462,Z3335⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3658,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1152 71),Z4104,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1895,Z2710⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,Z1394,Z2201,Z2885⟩,⟨⟨(R u71 Z714 71),Z3968,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1547,Z2358,Z3267⟩,⟨⟨Z933,Z4040,Z933,Z933⟩,Z1731,Z2487,Z3390⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3737,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1200,(R Z4120 u106 106),Z1200,Z1200⟩,(R u70 Z1950 70),Z2779⟩,⟨⟨Z551,Z3909,Z551,Z551⟩,Z1417,Z2230,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z755,Z3988,Z755,Z755⟩,Z1586,Z2390,Z3283⟩,⟨⟨Z976,Z4056,Z976,Z976⟩,Z1769,(R (R Z2618 u49 49) u59 59),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1054 u69 69),Z4076,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1824,Z2659⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3806,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4140,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2011,Z2814⟩,⟨⟨Z610,Z3930,Z610,Z610⟩,Z1487,Z2266,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u65 Z830 65),Z4011,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1622,Z2434,Z3314⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,Z4092,Z1110,Z1110⟩,Z1851,Z2685⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨Z1379,Z4156,Z1379,Z1379⟩,Z2062,Z2857⟩,⟨⟨(R u70 Z674 70),Z3950,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1528,Z2330,Z3211⟩,⟨⟨Z899,Z4028,Z899,Z899⟩,(R u65 Z1670 65),Z2468,Z3352⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3707,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1158,Z4108,Z1158,Z1158⟩,Z1905,(R u125 Z2734 125)⟩,⟨⟨Z521,Z3895,Z521,Z521⟩,Z1404,(R (R Z2217 u105 105) u123 123),Z2898⟩,⟨⟨(R u71 Z726 71),Z3973,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1558,(R Z2376 u106 106),Z3271⟩,⟨⟨Z942,Z4044,Z942,Z942⟩,(R Z1745 u106 106),Z2580,Z3410⟩⟩,⟨⟨⟨Z315,Z3759,Z315,Z315⟩,⟨Z1212,Z4124,Z1212,Z1212⟩,(R u7 Z1965 7),Z2786⟩,⟨⟨Z557,Z3913,Z557,Z557⟩,Z1422,Z2234,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z763,(R Z3993 u106 106),Z763,Z763⟩,Z1595,Z2398,Z3293⟩,⟨⟨Z981,Z4060,Z981,Z981⟩,Z1778,Z2639,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3591,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1073 6),Z4080,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1828,Z2666⟩,⟨⟨Z428,Z3827,Z428,Z428⟩,⟨Z1354,Z4144,Z1354,Z1354⟩,Z2022,Z2819⟩,⟨⟨Z619,Z3934,Z619,Z619⟩,Z1507,(R Z2275 u106 106),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z858,Z4016,Z858,Z858⟩,Z1628,Z2446,Z3319⟩⟩,⟨⟨⟨Z161,Z3637,Z161,Z161⟩,⟨(R u7 Z1122 7),Z4096,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1869,Z2689⟩,⟨⟨Z486,Z3868,Z486,Z486⟩,⟨Z1383,Z4160,Z1383,Z1383⟩,(R u58 Z2136 58),Z2869⟩,⟨⟨Z682,(R Z3957 u106 106),Z682,Z682⟩,Z1535,Z2335,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z905,Z4032,Z905,Z905⟩,Z1693,Z2473,Z3375⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3716,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1172,Z4112,Z1172,Z1172⟩,(R u6 Z1923 6),Z2755⟩,⟨⟨Z527,Z3901,Z527,Z527⟩,Z1408,(R (R Z2222 u105 105) u123 123),Z2909⟩,⟨⟨(R u71 Z732 71),Z3978,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1567,(R Z2381 u106 106),Z3275⟩,⟨⟨Z950,Z4048,Z950,Z950⟩,Z1749,(R (R Z2589 u113 113) u122 122),Z3432⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3763,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1290 u25 25),Z4128,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u7 Z1974 7),Z2793⟩,⟨⟨Z574,(R Z3917 u106 106),Z574,Z574⟩,Z1436,Z2238,Z3095⟩,⟨⟨Z784,Z3998,Z784,Z784⟩,Z1607,Z2410,Z3301⟩,⟨⟨Z994,Z4064,Z994,Z994⟩,Z1786,(R Z2645 u123 123),Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095404 ok1095404)
