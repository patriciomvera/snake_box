import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s1473361 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 109963242962996) (lf 548883) (lf 548883)) (lf 132503030849709) (lf 8781650092566125297862) (lf 132507057660081)) (node (lf 18143619768341) (lf 94905178124558541550665754) (lf 123709622493337) (lf 1720445433782452286)) (node (lf 12819095707) (lf 35738356162593) (lf 6510338139) (lf 3309861)) (node (lf 128104984289417) (lf 128106595131529) (lf 59930565173323) (lf 3359079))) (node (node (node (lf 385055) (lf 138550948364346) (lf 385055) (lf 385055)) (lf 483379) (lf 132505178579145) (lf 1007699)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 122610379350171) (lf 141304224686305)) (node (lf 123705863938201) (lf 9445602264933327044768) (lf 122610177917086) (lf 3473719)) (node (lf 129205167038635) (lf 120410416455883) (lf 62129722712109) (lf 3359091))) (node (node (node (lf 84672462880915) (lf 119860995244116) (lf 84672462880915) (lf 84672462880915)) (lf 3825524759) (lf 1744981) (lf 17248886969)) (node (lf 981886983952629915) (lf 139100906021037) (lf 53332555767885) (lf 3416479)) (node (lf 1351717) (lf 112713432342723) (lf 141302345375905) (lf 3375433)) (node (lf 15906218155) (lf 7315529805) (lf 1135037413930401964) (lf 3359103))) (node (node (node (lf 117110136316053) (lf 1966192) (lf 117110136316053) (lf 117110136316053)) (lf 31339638497305) (lf 1540282755513466902) (lf 114852675792889672658419772)) (node (lf 14832378013) (lf 4362592315) (lf 139103053766861) (lf 3326223)) (node (lf 335911) (lf 13826064583) (lf 1612349146718289958) (lf 3408215)) (node (lf 12819243183) (lf 6376005711) (lf 131957436268718) (lf 128653061865496)))) (node (node (node (node (lf 1597603) (lf 1474612) (lf 1597603) (lf 1597603)) (lf 106114751766697) (lf 53331750395977) (lf 141303419117745)) (node (lf 101715094462613) (lf 103916399583387) (lf 15101272265) (lf 8658067553)) (node (lf 14966841503) (lf 106115691421857) (lf 6510338127) (lf 3244331)) (node (lf 8560118005452542083208) (lf 8560262142083443769540) (lf 109412288176132714901618730) (lf 3506535))) (node (node (node (lf 1433759) (lf 123158187999296) (lf 1433759) (lf 1433759)) (lf 33538661834773) (lf 1080978823360118984) (lf 679987)) (node (lf 50031738707987) (lf 68723839311925) (lf 999920078253801626) (lf 17248952513)) (node (lf 1008894837821505688) (lf 5033730115) (lf 106390194929471083827036192) (lf 3391803)) (node (lf 129205167022243) (lf 120410416439491) (lf 68727060930605) (lf 3506547))) (node (node (node (lf 46732801122323) (lf 131955623329876) (lf 46732801122323) (lf 46732801122323)) (lf 1396146674166186006) (lf 102762974708232082422267924) (lf 1024123)) (node (lf 6241361947) (lf 139101174472885) (lf 68725987057693) (lf 3547567)) (node (lf 95119098552483) (lf 954875284611965122) (lf 9445746397716005126304) (lf 3162443)) (node (lf 12684992677) (lf 14027432139) (lf 7584211051) (lf 3473791))) (node (node (node (lf 954862087519248530) (lf 138554572243056) (lf 954862087519248530) (lf 954862087519248530)) (lf 101716973658265) (lf 1777753) (lf 141304224653533)) (node (lf 1302559) (lf 516155) (lf 123709890928797) (lf 3277077)) (node (lf 96218610196643) (lf 48933166964805) (lf 1908841) (lf 3539287)) (node (lf 16040452267) (lf 6375989319) (lf 62129722695729) (lf 102265856147496)))) (node (node (node (node (lf 11275534473) (lf 105565599039546) (lf 11275534473) (lf 11275534473)) (lf 864788446912544936) (lf 12396716465226540220488) (lf 9445818464107209818288)) (node (lf 101715094446217) (lf 103366643761306) (lf 1008925627771322520) (lf 8657838145)) (node (lf 53330676293661) (lf 106115557171361) (lf 6376087583) (lf 3375413)) (node (lf 58827831877675) (lf 8560262142083443769480) (lf 130857723322570) (lf 3457387))) (node (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (lf 93091568025196665124454420) (lf 696403) (lf 7852433461)) (node (lf 120407194837147) (lf 68723570810909) (lf 122060489179290) (lf 3162371)) (node (lf 2617548835) (lf 13356277955) (lf 123710025179297) (lf 3375425)) (node (lf 3020251173) (lf 1053955576194228418) (lf 132507057873069) (lf 3187075))) (node (node (node (lf 10182836931263069331474) (lf 128657491050586) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4362543157) (lf 120960776315076) (lf 1007723)) (node (lf 4093878293) (lf 139100905971869) (lf 105181121531399715726917660) (lf 3244301)) (node (lf 810742502202319010) (lf 116561924391109) (lf 811075) (lf 3490127)) (node (lf 1433647) (lf 14027432133) (lf 7584210991) (lf 98966247473176))) (node (node (lf 204823) (lf 12953526441) (lf 6510288969) (lf 140754468831420)) (node (lf 6375612447) (lf 516127) (lf 139103053717661) (lf 3162395)) (node (lf 1384489) (lf 99135754527527676485877768) (lf 62129453998121) (lf 3277149)) (node (lf 8781505959783715651750) (lf 14966989007) (lf 111225898279994892218925104) (lf 119858042454056)))) (node (node (node (node (lf 1417373) (lf 123157785346106) (lf 1417373) (lf 1417373)) (lf 1080969475564863656) (lf 123709085573321) (lf 958563)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 104576584825608357357961242) (lf 70926084087873)) (node (lf 106113677910169) (lf 7121298999747529801888) (lf 123710025195679) (lf 3522869)) (node (lf 102816082665643) (lf 58829979639883) (lf 130857655943338) (lf 3375473))) (node (node (node (lf 82814444134824463330082835) (lf 1638472) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103366442524820) (lf 745555) (lf 1908953)) (node (lf 120409073901723) (lf 139101174472891) (lf 53332555816989) (lf 3227907)) (node (lf 11208532131) (lf 1613893) (lf 141302345474265) (lf 3547567)) (node (lf 7315365933) (lf 6241755211) (lf 139104396091565) (lf 3416479))) (node (node (node (lf 99516339626131) (lf 128657893703776) (lf 99516339626131) (lf 99516339626131)) (lf 4362543129) (lf 5973368855) (lf 8255266875)) (node (lf 12684861595) (lf 9298023808194401632412) (lf 123709890977949) (lf 3162383)) (node (lf 98967590600869) (lf 581699) (lf 7449894983) (lf 3391829)) (node (lf 7449600047) (lf 15906480325) (lf 909359) (lf 116558433779736))) (node (node (lf 10201784466) (lf 1531963) (lf 53332287332377) (lf 1720445434587889758)) (node (lf 10805829783) (lf 105565935583390) (lf 9298167940976811278492) (lf 3178785)) (node (lf 101716168335497) (lf 119311039013061) (lf 15638012073) (lf 3408225)) (node (lf 35737416605737) (lf 16040714443) (lf 132507192074417) (lf 131952670539816))))) (node (node (node (node (node (lf 141841429446674) (lf 116560312827956) (lf 141841429446674) (lf 141841429446674)) (lf 106114751783081) (lf 1712209) (lf 141303419314385)) (node (lf 84628054252196339615170568) (lf 94905178115550791936065562) (lf 14564368585) (lf 1720442135247568958)) (node (lf 14966579355) (lf 96718788228421268288241712) (lf 6510338139) (lf 3457321)) (node (lf 6789194545579406164104) (lf 128107668971721) (lf 59930565173291) (lf 3408231))) (node (node (node (lf 647199) (lf 109964048269376) (lf 647199) (lf 647199)) (lf 417827) (lf 132506252353741) (lf 1007667)) (node (lf 1269787) (lf 68723570860061) (lf 121510733373595) (lf 141304224686273)) (node (lf 123708011454621) (lf 9445602263833815416992) (lf 1843297) (lf 3506487)) (node (lf 102816082649251) (lf 120410282221763) (lf 68726792478797) (lf 3391859))) (node (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 3422871575) (lf 51132995624981) (lf 17248755897)) (node (lf 2214830107) (lf 139100906021021) (lf 68725987057749) (lf 3449251)) (node (lf 29139809902627) (lf 117111478853827) (lf 9445746397716005191888) (lf 3408201)) (node (lf 11879686309) (lf 6241755205) (lf 1135039063399170220) (lf 3383707))) (node (node (node (lf 117110136348821) (lf 2064508) (lf 117110136348821) (lf 117110136348821)) (lf 106115288703145) (lf 1540279456575832086) (lf 114852675792889672658288700)) (node (lf 12684861589) (lf 4362592315) (lf 139103053766813) (lf 3522835)) (node (lf 3154436131) (lf 13826056386) (lf 1612345847780524070) (lf 3424599)) (node (lf 16040468655) (lf 7449747535) (lf 131957436039342) (lf 131951596797976)))) (node (node (node (node (lf 13020446866) (lf 128654940913716) (lf 13020446866) (lf 13020446866)) (lf 132503030833321) (lf 62128917192781) (lf 9445818464107210014928)) (node (lf 101715094462601) (lf 105015911211163) (lf 123709622395033) (lf 8658067521)) (node (lf 8191210140627843104918) (lf 106115691389105) (lf 6510338079) (lf 3260715)) (node (lf 8560118009301034123400) (lf 7969930299079227113608) (lf 131407546245323) (lf 3539303))) (node (node (node (lf 1695903) (lf 1572928) (lf 1695903) (lf 1695903)) (lf 93091568025198314593337380) (lf 1080987069898670284) (lf 13651140117477859147826)) (node (lf 10404224882845128286226) (lf 68723839311917) (lf 122060556427418) (lf 17248821441)) (node (lf 1008911880453079196) (lf 6644342851) (lf 123710025212113) (lf 3440955)) (node (lf 837765199746654370) (lf 129207314800843) (lf 13429734148749316948012) (lf 3539315))) (node (node (node (lf 46731190542357) (lf 138552693194836) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973103722518) (lf 102762974726246480931749908) (lf 8389615723)) (node (lf 2214830101) (lf 139101174472877) (lf 68725718556749) (lf 3383707)) (node (lf 99517145063587) (lf 112163609419970) (lf 9445746397715736690848) (lf 3260747)) (node (lf 15906218149) (lf 13758980293) (lf 925807) (lf 3506559))) (node (node (lf 954862087519273109) (lf 12416622761) (lf 6510288981) (lf 141304224522429)) (node (lf 2214846491) (lf 4228341807) (lf 139103322218701) (lf 3424537)) (node (lf 11275657378) (lf 40136939708425) (lf 7584161865) (lf 3391835)) (node (lf 12819226791) (lf 7449862223) (lf 111225898279995991999184976) (lf 105564391079976)))) (node (node (node (node (lf 13423018121) (lf 109963645616186) (lf 13423018121) (lf 13423018121)) (lf 1080961229026328744) (lf 12396716473473078771788) (lf 9445818464106941382832)) (node (lf 119309428007061) (lf 104466155389082) (lf 1794139) (lf 70926889525345)) (node (lf 53330676293657) (lf 141300197728441) (lf 778319) (lf 3391797)) (node (lf 58827831861283) (lf 8560262142083443753096) (lf 130857723322538) (lf 3309933))) (node (node (node (lf 1812111379) (lf 116561655005256) (lf 1812111379) (lf 1812111379)) (lf 103916265447573) (lf 6107603027) (lf 2105577)) (node (lf 120409073885339) (lf 106115557187765) (lf 1810525) (lf 3187075)) (node (lf 2885984291) (lf 13624713411) (lf 123710025113761) (lf 3408193)) (node (lf 7315234859) (lf 1053962173263995074) (lf 139104127639757) (lf 3219847))) (node (node (node (lf 10182981046451145187346) (lf 131956025983066) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3825639465) (lf 120960776315028) (lf 1007707)) (node (lf 6241361941) (lf 7084401006900703232156) (lf 123709890978005) (lf 3260685)) (node (lf 94569275629730) (lf 1630279) (lf 811043) (lf 3211601)) (node (lf 7449485359) (lf 14832771277) (lf 909419) (lf 102264782405656))) (node (node (lf 188435) (lf 12953526425) (lf 6510288921) (lf 140754468700348)) (node (lf 2080595991) (lf 106115691405487) (lf 9298167940976811344076) (lf 3195163)) (node (lf 26940786663461) (lf 128106595147973) (lf 16175145161) (lf 3342685)) (node (lf 1450033) (lf 16040730831) (lf 132507192107241) (lf 123156577386536)))) (node (node (node (node (lf 1679517) (lf 1523770) (lf 1679517) (lf 1679517)) (lf 434227) (lf 132505178595529) (lf 958547)) (node (lf 7969822190145161576596) (lf 33539064504365) (lf 104576584816600607743361050) (lf 17249050865)) (node (lf 123705863954585) (lf 9445602264933595545776) (lf 123160269373646) (lf 3359031)) (node (lf 129204361732267) (lf 58829979607107) (lf 1941613) (lf 3408241))) (node (node (node (lf 10134659219) (lf 128656283091016) (lf 10134659219) (lf 10134659219)) (lf 101167217803412) (lf 680003) (lf 1908921)) (node (lf 120409073868947) (lf 103916399665325) (lf 68725718605909) (lf 3260675)) (node (lf 11476967587) (lf 46734143692867) (lf 141302345474257) (lf 3178821)) (node (lf 11879686315) (lf 7315497035) (lf 1135039063399416012) (lf 3441021))) (node (node (node (lf 117110136283283) (lf 131956428636256) (lf 117110136283283) (lf 117110136283283)) (lf 3825541145) (lf 6376022039) (lf 8255135803)) (node (lf 14832345243) (lf 9298010295745849426076) (lf 121510733455565) (lf 3211535)) (node (lf 1368103) (lf 647239) (lf 7449894951) (lf 3424597)) (node (lf 91277957943850287122169894) (lf 15906611405) (lf 132507192090831) (lf 119856968712216))) (node (node (lf 10604445847) (lf 34638710399027) (lf 48933972287513) (lf 1720445434587889726)) (node (lf 12819112095) (lf 105565935485086) (lf 9298154428528259072156) (lf 3277089)) (node (lf 128104447402121) (lf 128107132035269) (lf 131957033337000) (lf 3440993)) (node (lf 62126769446953) (lf 14966972615) (lf 141303419347177) (lf 138549740404776))))) (node (node (node (node (node (lf 1335443) (lf 119858847760436) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 53331750412361) (lf 141303419314353)) (node (lf 84628054252200188107210760) (lf 105016045559979) (lf 119311307448473) (lf 2105473)) (node (lf 12819095703) (lf 96718788228421268288241696) (lf 794719) (lf 3162411)) (node (lf 8560118009301034123428) (lf 119311039013001) (lf 109412288176133265261609034) (lf 3424615))) (node (node (node (lf 647215) (lf 116561118134336) (lf 647215) (lf 647215)) (lf 417811) (lf 132506252353737) (lf 811091)) (node (lf 50031738724379) (lf 35738221977645) (lf 122610245001371) (lf 141304224555201)) (node (lf 123708011454617) (lf 1597507) (lf 106390194929471084095537232) (lf 3522871)) (node (lf 129204361715875) (lf 129206375243971) (lf 68726792478765) (lf 3424627))) (node (node (node (lf 29138736029715) (lf 1736788) (lf 29138736029715) (lf 29138736029715)) (lf 1396149973103820838) (lf 102762974726248130400632900) (lf 15638143161)) (node (lf 1946378261) (lf 106115557138605) (lf 53332555767837) (lf 3482023)) (node (lf 29140078370853) (lf 117111747289283) (lf 8302034753247350751392) (lf 3457353)) (node (lf 12685025453) (lf 7315497029) (lf 1957999) (lf 3408255))) (node (node (node (lf 810733705035423890) (lf 131957099724906) (lf 810733705035423890) (lf 810733705035423890)) (lf 106115288703129) (lf 1540282755513368598) (lf 114852675792889672121417788)) (node (lf 14832345237) (lf 4362592287) (lf 123709890928845) (lf 3178773)) (node (lf 319523) (lf 1646665) (lf 1612349146718060582) (lf 3473751)) (node (lf 11745452199) (lf 5302214727) (lf 131407344681134) (lf 138548666662936)))) (node (node (node (node (lf 40134926082057) (lf 131953475846196) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607917) (lf 62128917192777) (lf 9445818464107210014896)) (node (lf 101715631349909) (lf 104466222637226) (lf 15101272217) (lf 8657969249)) (node (lf 1318945) (lf 106115691323553) (lf 778331) (lf 3309867)) (node (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 130307900137643) (lf 3391851))) (node (node (node (lf 1695919) (lf 128655746220096) (lf 1695919) (lf 1695919)) (lf 93091568025198314593337364) (lf 1080987069898670280) (lf 8389566549)) (node (lf 10404368998033204142098) (lf 68723839311901) (lf 999920078253801626) (lf 141303419248833)) (node (lf 1008911880453079192) (lf 5033746499) (lf 123710025212065) (lf 3522875)) (node (lf 1053937981860438178) (lf 129207314768067) (lf 139104396091627) (lf 3252619))) (node (node (node (lf 46732801155093) (lf 123159932829786) (lf 46732801155093) (lf 46732801155093)) (lf 1396149972701069334) (lf 119311307415701) (lf 8389615707)) (node (lf 4093911069) (lf 139101174472861) (lf 68725718556701) (lf 3178765)) (node (lf 99517413499043) (lf 116561655931074) (lf 9445746396616225063072) (lf 3293515)) (node (lf 15906349229) (lf 14832738507) (lf 7584210991) (lf 3539327))) (node (node (lf 1237015) (lf 12416622745) (lf 5973385289) (lf 139104127525053)) (node (lf 2214846487) (lf 4228341791) (lf 139103322218653) (lf 3490073)) (node (lf 11678318759) (lf 99135754527527676485877828) (lf 7584161833) (lf 3440987)) (node (lf 16040452263) (lf 100949364644900102929465414) (lf 111225898279995991999184944) (lf 109962437656616)))) (node (node (node (node (lf 13423149193) (lf 116560715481146) (lf 13423149193) (lf 13423149193)) (lf 1080969475564880044) (lf 114912858317001) (lf 9445818463007429755056)) (node (lf 101715631349897) (lf 1548349) (lf 52233044189211) (lf 70926889525313)) (node (lf 10625612834976808796184) (lf 141300197728417) (lf 778271) (lf 3424565)) (node (lf 10994520702001000833058) (lf 1663051) (lf 1071986469458493610) (lf 3342701))) (node (node (node (lf 3422724115) (lf 119860189937736) (lf 3422724115) (lf 3422724115)) (lf 103915996881045) (lf 5704933443) (lf 2105561)) (node (lf 102815008776339) (lf 106115557187757) (lf 53332555817045) (lf 3195139)) (node (lf 3422871587) (lf 13624729795) (lf 141302345490593) (lf 3440961)) (node (lf 3288703013) (lf 5436448843) (lf 139104127639725) (lf 3375485))) (node (node (node (lf 99516071190675) (lf 138553095848026) (lf 99516071190675) (lf 99516071190675)) (lf 3825639449) (lf 118761551593620) (lf 1007675)) (node (lf 10805813403) (lf 9298023808194401697964) (lf 123709890977997) (lf 3293453)) (node (lf 98967322140834) (lf 5302198343) (lf 7181459523) (lf 3342673)) (node (lf 3154468903) (lf 15906513101) (lf 7449960495) (lf 105563317338136))) (node (node (lf 253975) (lf 12416524441) (lf 5973286937) (lf 139104060407996)) (node (lf 6375596059) (lf 106115691405471) (lf 8265136760400524181660) (lf 3244315)) (node (lf 57727112241189) (lf 110514274869385) (lf 16175145129) (lf 3318163)) (node (lf 35737416622121) (lf 13893198023) (lf 132507192107185) (lf 1376296)))) (node (node (node (node (lf 1679533) (lf 128655343566906) (lf 1679533) (lf 1679533)) (lf 3959857203) (lf 132506252353743) (lf 958515)) (node (lf 7969822186296669536392) (lf 33539064504349) (lf 104576584825607806998102042) (lf 17249050849)) (node (lf 123708011454623) (lf 9445602264933595545760) (lf 123160269373598) (lf 3408183)) (node (lf 102815948431523) (lf 12175256455500821782594) (lf 68727060930667) (lf 3457393))) (node (node (node (lf 10403094675) (lf 131954818023496) (lf 10403094675) (lf 10403094675)) (lf 103366241058964) (lf 679955) (lf 1777849)) (node (lf 837756402579759250) (lf 103916399665309) (lf 68725718605901) (lf 3326211)) (node (lf 11476983971) (lf 46734412161093) (lf 123709890896033) (lf 3227973)) (node (lf 11611234469) (lf 5436448837) (lf 1135039063399415980) (lf 3506557))) (node (node (node (lf 99516339658901) (lf 138553498501216) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542185) (lf 5570617367) (lf 2072701)) (node (lf 10805813397) (lf 9298023808193998979228) (lf 139103053766869) (lf 3244303)) (node (lf 2751782947) (lf 113812943986883) (lf 6644359207) (lf 3490133)) (node (lf 11879702699) (lf 8707854109071898132676) (lf 132507192090799) (lf 123155503644696))) (node (node (lf 10604437650) (lf 34638710399019) (lf 123709622493385) (lf 1720445434587758654)) (node (lf 14966595743) (lf 105015844126878) (lf 9298167940976408625308) (lf 3178789)) (node (lf 97318121808009) (lf 114912455598217) (lf 1925227) (lf 3490145)) (node (lf 97318524526761) (lf 16040714439) (lf 132507057856721) (lf 102266661453876))))) (node (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 62128917192783) (lf 132506789224625)) (node (lf 84122774184073) (lf 105016045559963) (lf 14564368537) (lf 8658067569)) (node (lf 14966579351) (lf 96718788228421268019740704) (lf 6510338079) (lf 3195179)) (node (lf 8560081976655523119240) (lf 128107132035209) (lf 109412288176133265261609002) (lf 3457383))) (node (node (node (lf 148439304618014) (lf 119859653066816) (lf 148439304618014) (lf 148439304618014)) (lf 1482805) (lf 1008921229322191048) (lf 811059)) (node (lf 50031738740763) (lf 35738221977629) (lf 122060556427466) (lf 17248952545)) (node (lf 864779649745649816) (lf 4765294659) (lf 106390194929471084095537184) (lf 3359035)) (node (lf 129205167055019) (lf 129207314784459) (lf 68727060930637) (lf 3473779))) (node (node (node (lf 46730922074131) (lf 128657088397396) (lf 46730922074131) (lf 46730922074131)) (lf 1396149973103820822) (lf 102762974726248130400632852) (lf 140753059381432)) (node (lf 4093878299) (lf 106115557138589) (lf 68725987057741) (lf 3514795)) (node (lf 1315075283132653602) (lf 117111747322053) (lf 9445746397716005191840) (lf 3490121)) (node (lf 15906250925) (lf 7315628109) (lf 7584211051) (lf 3441023))) (node (node (node (lf 954848893111279762) (lf 138554169589866) (lf 954848893111279762) (lf 954848893111279762)) (lf 12953526453) (lf 1540282755110715414) (lf 114852565098911132447113276)) (node (lf 14832607389) (lf 532543) (lf 139103322218709) (lf 3227925)) (node (lf 385063) (lf 44535120453701) (lf 1612349146315407398) (lf 3490135)) (node (lf 12819226795) (lf 6375989323) (lf 1974385) (lf 98967321215016)))) (node (node (node (node (lf 110512261243017) (lf 138550545711156) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607913) (lf 12396644407632502292552) (lf 8892402629997261095088)) (node (lf 119307817394325) (lf 104466222637210) (lf 14564270233) (lf 8657969217)) (node (lf 53330676293663) (lf 141300197744817) (lf 6376087631) (lf 3522863)) (node (lf 1400875) (lf 8560262138234951729288) (lf 131407411765419) (lf 3441003))) (node (node (node (lf 13825851550) (lf 131954281152576) (lf 13825851550) (lf 13825851550)) (lf 93091568007182266614972436) (lf 1080987069898653896) (lf 8389566517)) (node (lf 10404369013426501156891) (lf 68723570810925) (lf 120960977551514) (lf 1157563658807279808)) (node (lf 1008911880453062808) (lf 6644359235) (lf 123710025179345) (lf 3350935)) (node (lf 1053944579064430763) (lf 981897982156300482) (lf 132507057873101) (lf 3449251))) (node (node (node (lf 46732801187861) (lf 1785946) (lf 46732801187861) (lf 46732801187861)) (lf 1515577) (lf 121510330671253) (lf 8389615675)) (node (lf 6241394717) (lf 139100905971885) (lf 105180088500219139439820828) (lf 3195149)) (node (lf 99517413531813) (lf 116561924366530) (lf 876643) (lf 3342667)) (node (lf 8707709976289488486564) (lf 15906480331) (lf 7584211023) (lf 92369177608216))) (node (node (lf 2080579607) (lf 106115288604825) (lf 5973385241) (lf 140754468831452)) (node (lf 4228128799) (lf 516143) (lf 139103053717709) (lf 3522841)) (node (lf 11678310562) (lf 99135754527523827993837576) (lf 7047028777) (lf 3490139)) (node (lf 16040583343) (lf 14027448523) (lf 111225898279995991730552880) (lf 116559507521576)))) (node (node (node (node (lf 147339658756124) (lf 119859250413626) (lf 147339658756124) (lf 147339658756124)) (lf 1080969475564880040) (lf 132505178595533) (lf 1007733)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 104576584825608357357961290) (lf 70926889394241)) (node (lf 123705863954589) (lf 141300197630113) (lf 123710025195727) (lf 3506485)) (node (lf 10994736874783114616866) (lf 58829979623499) (lf 129758144315562) (lf 3285391))) (node (node (node (lf 1812127763) (lf 123158724870216) (lf 1812127763) (lf 1812127763)) (lf 103366442524836) (lf 5704933395) (lf 2105529)) (node (lf 120407194820755) (lf 106115557187741) (lf 68725987057755) (lf 3219847)) (node (lf 6644129827) (lf 111063963566275) (lf 123709890961617) (lf 3522881)) (node (lf 7315267629) (lf 5167996997) (lf 139104396091597) (lf 3391869))) (node (node (node (lf 117108257235091) (lf 1835104) (lf 117108257235091) (lf 117108257235091)) (lf 4362543145) (lf 120960574849172) (lf 8255266907)) (node (lf 10537361557) (lf 9298023808194401697948) (lf 139103322218715) (lf 3326221)) (node (lf 98967590576290) (lf 598087) (lf 7181459491) (lf 3375445)) (node (lf 7449468971) (lf 14832738501) (lf 909391) (lf 109961363914776))) (node (node (lf 87421443301523) (lf 864792845361676440) (lf 53332287332425) (lf 1153060608667254972)) (node (lf 10805829787) (lf 105565935583406) (lf 9298167940976811344028) (lf 3277083)) (node (lf 89464347826477860678582280) (lf 114912455614601) (lf 132506789159081) (lf 3375457)) (node (lf 62125695688745) (lf 14966972619) (lf 132507192074449) (lf 128654135607336)))) (node (node (node (node (lf 13691617436) (lf 131953878499386) (lf 13691617436) (lf 13691617436)) (lf 3557187619) (lf 123709085556937) (lf 1007715)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 122610379350219) (lf 17249050817)) (node (lf 106113677893785) (lf 9445602264933595480224) (lf 123160269275294) (lf 3424567)) (node (lf 129204227498147) (lf 12175328513094859710530) (lf 62129722712141) (lf 3482023))) (node (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 6107586627) (lf 17248887001)) (node (lf 981871590655615122) (lf 139100906021045) (lf 68725718605853) (lf 3350935)) (node (lf 93469629776035) (lf 1459208065542299714) (lf 123709622460577) (lf 3342661)) (node (lf 12684992683) (lf 6241787981) (lf 1080994218401956012) (lf 3539325))) (node (node (node (lf 117108525703317) (lf 1917034) (lf 117108525703317) (lf 117108525703317)) (lf 35737953542169) (lf 1540282755513466950) (lf 114852675792889672658419804)) (node (lf 12684894365) (lf 1564735) (lf 121510733455517) (lf 3260687)) (node (lf 3154452519) (lf 13423403202) (lf 1612349146718289990) (lf 3359063)) (node (lf 11879702695) (lf 5436465227) (lf 131957436268750) (lf 1245208))) (node (node (lf 1253401) (lf 94905178124558541550665770) (lf 15101272277) (lf 14093889000143992897598)) (node (lf 10671579287) (lf 1581121) (lf 1826911) (lf 3227941)) (node (lf 101716705222793) (lf 128107668906181) (lf 61030211084363) (lf 3514795)) (node (lf 106114751783085) (lf 16040845519) (lf 132507057856689) (lf 105565196386356))))))
set_option maxRecDepth 524288 in
private def p1473361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac43314a0585e2142c33e46d5802e1dd436a4a038a1a10e422f4a018c9627fe2ce866093fb12dc42049fb8a7e18524fcc60d07aa184a4fbc0fd064127d610d807104aa09244a0846493e71edc3b049f181c2007a4f7c6490cc11ad635a80028e7b1eb439e49ed834e0a324f5c295051927a6021822c93cf18a449d49e5857219c24f1c57913c3123c32349df807a035c03449dd8276055a4edc40306a60e424ecc13d0519275e007848f013d275632684b70cbd274e03887d893a3230449d49cf837a0a324e6c1650aa615824e5c5d30cf127260d4828c938f0ffc01749c5852a0c6a4e1c2b30639270607b80d5025126fe08e80b9021526f621c884093771ab42128612937317b433087b70f3516f6149828d01b2223a2ddc5bb003a16f24dbc22105d20a024dac01b003216fa4d9c4dd0ce625c625584a7039a0364458801e85f325c44b142f785f200a417b49b18f761dec2648663019a149a4c2c2f10a2a19f24b1c07108ea118a3c3c6230c4e261433d47858aca1e143c387af0f3e1f1c39089630cf526be27884ef003d26b627584ed003d26ae00d801d05a526a62358938934f08ec11b80e300cd26961ea842693471a5c4bd49a184ae088417082448f471e8c315499f81b212ba36cc7b10db1267619983b09337038c471493f8c5624fc22f49999012265e3188844932b0874115499392fe117a4c8c21b113d263e324892c931b192432f45f183f617c23adc7af0eb51bae3d786ea930b26143e4498b85ce086c4bd825113131eec4c3c71f048d1c9639c8724930b22ac2af49838ca219ea4c0c45f0abe25fe4558764929f11c44a7497d928e19e24bdc2a90c5e198a3cec79f0f3923361d785968ebb1d74466822c92f30b8c33d49778b960d5c4bac8fb0cf125ce038825912760b9c4b8c941048d22a612388a904891b7636e802692df23a4293477d8efe1df24b6c64b0b3a197a39bc00701761cda4b5c113127625942934969852a198a4b3c64f053e198a381c64f0e0525963af877692c7188c12247c18b9619e23ccc5eb0f821f0c3cc49618bc616424afc9030cc52576481867892b71edc3bc49598b8e255e2a7855e92ab086c11549358ca224d24a9c1610ac1254623b894f881a1492360c1610c56158436087a2929b1a3c17388ff129709144a4c7c70e3f1ebc38f49478f8e25163d7878492870ba434149418ece1dfc391493f8ec21ee43d148f991f224ca49ec631124d24ee0388460926f24dc11649398862111249bc75f0e2124d62e4867892031a4448049338862111a498c4d70ce51cde1d884b08d931b2439b492f8ba6157a496c5050cf124ae21884c3088e23b4333436b8ba61582041c46306d6020a35ac7b30d691b3e36780269253086c12348d9809a2362366c6cd002d249e2188885809a111a359c6b3110924961ab845e9247013411641938322064c24c8497014a02a41cd8397110119fe34782e30cfd1d263d8874885af0ccc1e5834e85ab0b5c00c82d491ab1a8c49088cf0b6e2352490c6730ce213c447146cb8c92198c3da86cb0f8221e2467c2cd119d247e1ed801f09da17021a4c3d7069124761eb834e8ae3218441c85710fe9246e48b85b90b6e225400f8919859a19ca48bc66f0ce20b2c44ac4e3112924561378125013d244e245854a922307b40c5490f8ca623fa486c61503c6182a485c16903111d163cf874492130ba4475490785ce19ea482c65f120723243da49018a0a23fe173867c91fb141447588fb9182117a3b1c7af0ec523e644d845e8ebf1f0c3af48f7839208ea479c2d1059e23ca47ac3570abd0f8e1f083e291e716dc00f46e1856608da35fc0270d7e1b823c0c29f05011d063c087c30e811d663ac87b90ef1175e2eb867891e302ec14948ef859219ca471c5b711c51b0e361871491db1b0c3ad48eb8a0a19f2474c8c90eed239e0f5802e912f225c3e048e58e261cca1f1c3e30cf11c4e3dc871291c716e400f46ed8efe1bb2470c5d30acd237e27288dd868e114238dc71b0f861cc2378c7b10de10fae33e83eb0cf51b6e01380ad0db61bce3d986f291b70afc14748d988621122381c2990cc51b16362870291af0d1422848d589de19ba3dbc7b90f6d21fe43f87108d831b043c148d389a612aa38cc6c90e312346138820f0315233e165801e8d8f1b1c3ae48cd8efe1c5a3a1c74311971ee43ac48c98f861f02463c4b70cc5231613f87278d961c9a3a3c6c70e8d230e34188c18ec61ebc3e3470b8f2e1c2a45fc21d053e08aa45ec3d7003d0b16162801e91630f3445848bb8352166245cc1ef005d22de31782a90d16198245ac3cf0382007a459c3cf095d22c61e7866e915f02e401748a980ea01cc45448ad8e4222ae3cf8786915305940b3887390e6000a453c043088d229614781090955228e05d84aa91430bd4147489f80e2091a44ec1610489226e44b875e91330d5c41b48978d961d5a44ac4e1003d224e161887c91230b0c160801e911f164c2cc888d839a0f3c00f488b83d604fa444c3a7003d1b3e36d86b7802e1adc36748878b8e1582442c6b10005220e1d685969103000c00b86b10f621b3243fc7c30e3521f62da85b3003d21ee159828e90f30ba433d48778552198243ac3a9066d21ce01386b50f661b6a438c6db004d1b0e36187ba90df0ccc2c8486d80c21152435c0d7003d) (q (ReplayFast.packedGroup 6 0x142414d40cb81962022545c5cb1019294625982950ce523962828a928197032c42b41758ba62162065c8631516032c32a81748bd717ac43e891687c70a5c472429b87c614920bac17503ef094c3fa417582ea1fd452881f70a0a10d433e41f794a207dc176829a94a3245c2f586a310fa2466430870b8b92217a0fbc49303ed05d628281748bd7138c48c443585c620aa0bac7f50cf21f1c38a81f902ea0bb433c87c7043a1f14394871f086a19cc14a828101e6091a21ac21d0cf212cc197429b8f9a1b24548882a83f30a6c0a2899482eb0ba40ba41f78f8e1f1439487cd0d9207e44154175892619e43e387c50e521c5414e821d02ea0a541168281009202b437b821d0d7a1304197417589261fd433c87c70f8a1ca43e686c903f21c5414e821d0ce619c4271882b02ea08bc02681f70ad2238c2b887df04e627820bac7c70e2a0a7438f81f702ea295a0fbc7c90f3a166c47188610bda17ac0fb8a5083f31c5414e821d05c60a5c1818995045a0a0413f81f503f2050c02480ad0dea1bdc38581970d7210d42aa86de91cb013451588e504592a560cf8592952710c42304a91852e043c182429d843a0a74027822c951f1bfc0a346f3845a031414045898b0e0eec2c442838de61c1c0cb8283006602b2545c0cb1516218a061c7cd0d921f1439487c70e2a0874171829701852a2e54588448db7075c36d49718ce625c43374a8d90fa19c2545c279133d2a261fb899c93672a24140499f89ba19cc33781cd1366267c071801f116212bc01e8a38933f073426e845308ae120c1ec834b003e0ccc4cf4a898e5a1f32442c47911090da6338867309e221f21b3c36906ce149221fc43f0ecd10262048524950f07ec1814a8582c20daa3a4c39f0e921b32197c46b08621f1c3e5875b0ec60cbc36f4a839506210c2368836950711ac2388832950310c44bb4a7f918219e253ec6c90f9929ee51a82e904a605844a48a5694f30d5c4c04a7783f609741814a7584e6191a061c22d050228ac18280c3006603ac05680530dce1bd2539c2e9048d29c62a785d30ece29be3e286788197296432a82790196218c3fa8809109e087421c8a350f8e1f3438a871f0dbe1b24537882b05c6097414b8995060605cc1224a6f94ce29b62a7885e94d70bb417586ce94d302a44404a678eee13c4277887d119e19c2197c77d08be0cbc292477583f61dd239dc33f00061cfa197c32f088e11140248367077a1cea532c21d0ecd032e065881a94c703b401b80c30155032e32a8809019621123bbc66f0ce60b3443e40cb843a296442b884f096a10e42358a6311961ce43b384451266126424b832b009a012405383b70196299439dc33f0e76154c35940cb8e1e1d7c3e587770cfa0bac17180ca94cb117c1b385250eee232451a4a638f8a28d2530ca3514bf1d9c3e2476d91620cdc1ec83d70cdd1bee35e86fa819710cc25a85250a4e0f8c01386fb022a030c0658499088e1d6c3b64a5d8caa194c40b4a5b8caa28da52cc5050a1a213252bc221048929561f883fb0721294e0d485bc94a3102c20386ce949f018c1638238949b01c42324a4b889e0ccc2574a4981fa04a2523c1e903da04fa522ca0d0b21290e01683f70b321dfc0d54a418c9e192c40e4a3f87f60fdc19b4a3d820e01ea51dc3f108590dae2a7836a946f28d451b4a39820602f251bc8ff102124ae4958860946b0ba433e4a3387fe178c28ec0290a3d146e28e802b0a3528c61a1838a945b041c03e498f84ae09643e7492b8b3a217a48dc7af10ae12dc42747c388aa039422847a989b61ea23dcc64d0c9e205a3d9c213038e06ec2c947b186660d143d547a7800a1e9a3d7c96710111eb600d80bc8f5716443bf85c282a304ec0a847a9893e137c3bf801e8f4f016c3d2c23b047207240a947a3875a0e9c24f834b08a11e86170825706051e5e1d683368eff16440e0859882a306f40a8477584420b8412b8161048a1c6c181476f88d6246a3b5c689131d1cbe0ee8a2c802f1cbc00b40038e5e000a3a6c7750e99009e3cb80268d7b1e5c35e46bb8f2e1aea3a5c7970e951ae63d686b88dff1eb437f46e78f5a1b9a383c7b30e0d1c163d887048dbf1ebc36f47678f721e8a39cc7b90ed51ca63dc87288daf1f0c36b41db8e72076a01cc73900711cb639c872c8ddf1ce437743ed8efe0fb23a8c77f0edd1c3e3bf87668c571eac31546e38f5218aa36fc7a50c551b5e3d0862a8da71e9c31543ed8ea20fb20edc70f03b500e63718038804f1b7c01340178dae005a368c6d1002d1af6369801680071af400146bb8d76000a35cc6b90005064e32c8192923718b449546a38d46246a503c62f140d19fe32a867e9213195448448e18a9e23824f1c27513c5275e13a89d692cf18bc4b348bf8c5e22fa43cc65510f122de32488b693bb06f44ee49e58d3e2792517c2670dc126761e5899c8dfb15442a986b18006051c35887b10df928b60dd82149457044c12f83049453003c04f4a278026062c512c18d144704e40b74a21857224c250fc14f003d28761ff83f10c25286e30683f30c291e7e1d584008f231e7c3c84a19801e028250bc58d095d1c563d78714942b1434420478d8f721e32509c0d5063928460cc81f0941f040c1474a0d8b5e16c400f4a0b83420a3236cc6d9004d28260e081ac92af0d5c4ab4a078992) (ReplayFast.packedGroup 6 0x21ca561c2cf05a2007a45ec6710cde0b3c16888bc957f0b041618abe95831c943154abf935e007c1ec866e9563267c26e86730cde0b0416183d9003d2a6e218846f15611126218846f009a1d742244a87884a0e4253dc33106c526ce212854c931317143064975851e0a4c0df82dc92470a3c0df8292910f0a643ba47a3851e0a440f38a088e5b0b9c10d8989116d173e313822a8a232ad4269877109561e8c257450f81fa049a284c2650dc1133e52782c4897f153c44342eb824a028214ec433093107e6106861082bf00943fa40f5826606c40cb40cb8b9e0d544ba402582be2aa4288886105d2094c01240278192133a012c0f5053e195410e8025019603d4013871103f1009e4b384bb004d07e607a8967099a132c25d85151245009632a8023004a143c14e40f5853e195410e85230e5a12fc065c7bb0f6a1c5439388c9117e07e413f828105d619ec0a180f5019512fe32a84bf0a111cb632a850f07d6240c2844511853e195410e886105d219f43e387c50f6e1ca44b38661155a09fc14085a70b3a094c38a88bf0286032438f86d50e1a065c0ea8a56897f1444287829f0caa08744b38aad092a12f425f82810d6e1cb443887cd05d5248e14f8655043a0a7454d89b305d5009e14f8655043a1c9c464828105d60fac07a802682bf057c3fa47078d8e1b8a141c25f1245057e32a821d155229ec0af828310d220c4171829704ba1c1a141c4ff04f21a744308a8709120a0c26b866f0ce626ac0e682d301b2037c2568549157b0fbc2144a8790c21a7427f8279157a0a0e32a821d0a2a144c286882705c60a5c12e8a870e6a1ccc39887150e5223244ca822d03f20a04175867b028603141414abd89ae151c337867301be2aee0e682d282bf057c4314ab589a6114a0afc86104a61aac32a821d0a2a144c1748abb0f8e1c7c1238a5708b601cc0af815d0dbe2ad42aa8872957721e42e48ab5956a217a55cc6ab156929ee32a8a7a956b1ddc2768ab48e0f1c1c54342eb8caa0bac2e8867a956f0cf41b64ab58eee2a3416589ac881f103c00b87549567047418f47078e6a1ccc39887150e5223240fc899505021c1c13f4a87852e2a1a558c04d08912abe23883570abe189422f44c7955a2abc36684c70b4e197a557c4c90546198a556c2a1155716a433040818ec61d6c549808112652aa60618808954f0ccc552c3cb06952a3e3b884568b0713742294137826e160a48dc7150459030e06188568e0f0fac33d814301ea075c065c8710b921c1a061c7f5151e030c17485050caa19f43e287b70195098613089228d871b0c11640f381e6149a065c96709862112061ca8f019614142208655086a1754061867c81d710ec22f40cb8a0a2a3c075891b019619543e040cb81961aa4430491b8f8a1edc48d40eb951e28d43e287b70caa124c22082e904a603aa51ac65514692a8e2e5886087c7097c1f14a8f8fea032c5478862953310c422f4a8f8caa087434f869b10c220ac171829704ba07ec18187350e661cc438a8729119208b44ca81f9050219f433d83eb018a050c07a85030ba20a0e2e4828310e129de1718a73852e29da4fec2e30cf9030e061882a918b1a7c41546fb86620dcc1a544b9918a129a08ac4b913f903b6293852501da045420586fa94970b8c515c2971455030e32a825d018527f60528498918b040c257477181ae00f40324753878e1ada383c707032d0f8e10e83e28df3063c2c946f3854219840d9827e8197032c40443c1844229ca176c67d05d60bb4331865f0a4a0a6c15083c10d9d1bae1e484268823130c4fe40cb90ae1044065864905d2213c2eac4b70a06259c481867c81e7045436c86f8806f03cc01b80ac8823104442b4509843a0a7c4b38661078e231426780c901a60a0411687150e55133e26786bd0ee1104654c821d01960a7c32482e908221fbc2ea85050cfa1f1c3e287150f6e1ca44b3828104fe12cc051818f0a121b6e12a87ce8a13121c2298451149614222eac21d053e1b6c282867d0f8e1f1438a87b70e5226544b3827f036204cc263850b951e1b42208c64904a61042284c04300ae12ac257823100160fdc0a0851f027e00a40b64411908a124c10e829f0db603ac3dd87b50e2a1c9c464822d050219f4019850b015a1bd4373850900a503ae36d821d053e259c33084b3098e23142ea867d0f8e1f143e586eb0e2a1ca43be8995045a0a0413f8143008600cc22984690d6e1b4436a8a9b0ea61b9c3868021004603cc0758053032e167420845d58baa1b6e10e829f0db510462948085001a104236dca070f761ed438a87270de51426284850b043a0a7c2ea87bb0f6a1c5439388c9045a0a0413f867b008a1b6a2eac5090a16087414f89670cc2131c46286b70daa21c43c985d50cf61f1c3e287150e522a6c14045d58baa17442d548c5843a2312204c4c70811160e2c1819695431b543c985aa953f050c4404a9b843a07e411686bd00661bdc0564a99819619241748a9b10ad0a7610e829f004e0fac3e387c50e2a1edc394829d03f2259c14084cb15322a7637886cc804f087414f80270db21bdc54e89670cc2132c26686cd118b07e40d988c50e212a7610e87bb0f6a1c543938a9905012a6e26189670f6a23244754a99843a0a74116804901592a5e21b8049088d2a4645586d291f7144c47d85d68537))) (q (ReplayFast.packedGroup 6 0x25fc2324bd5874e007c26c80b10955104607f841097a304245e84bd3897626325e8c10109552f3e0598290979b15dc5aa4bcb820a01024adc6130c1a100c2cd895b0a492db65b68bc982fe00425e3c27514311bae1f786ea978b0ba4110824c978719244ae898c978319244c6890311fd2efe30681bb04212ef62998123141a18425ddc97912062d625dcc7670f8a1a0a5dbc1c905192ed61d683a7016602ec00f888b00152ece5ac8bb1920627f25d7c573084a1224578854304e609c40088ac507220cc448e4bad8ae612241c44bab84421ff25d4c46b0a0214925d3c01909f9104601f80bc86ef104442184bb10990dd61ba837707b92e961f783c908552e8e16b84b1094e036c1eb84fc95a704344eb495995222562089c47902262b4c442412d825604b406e800f01392e860d385bc973f038c16e4b9d886211ac49f862b06b60d6439288a890ff21fc44f4b9b86c60e3c1c883d1069d2e66007818c96ab003c0c5499183da00ba360c56d0d81131e32784c6804b05c4012408588ea02122eac6890ba9030e11380c2926f09645aa4935843624da2f0c68d1269177e12a899089ef177c01685e089e713cc00d84f6964b189c59244c78d26131a4dcc6951371021612b808495c31a1c570408188de02020afc22702bd1bce32786f28bab193c2ea4a718ca229c23aec6310eb91cb6128872c860311d4180489b8c62226a49bc255126d0f8e31883e294b709e452d47a18d2a1e824fec65513f92aae3178aaa828b09740a24aad8c9e2ab2525c691149522163188884822b196c08a42618c620982521c3ff148524be2a7892e970b193c5c24b978ad62b6a571c5d313052a7e3168a9e952f1a2c57149b78c622a5a0d9c655136d04de0d98136963304ec58c4b95857219ca4aac25112a92e4e1738161098124d628289349723119446088ea971f19244804b8d8d1226322acc5590ed52e2e327829f0d852e26026825504591e8614c87a0970f0184134823a970b18bc14f866097070b9c2604b8195d61e2a5bfc6a914e92df609d815296f70afc33a4b7984d212140308a1896ef15e41c94b75843609225b9c34b000e01925b8c95f0cf52dbe261898c92b7256c4c64b6d958a29ec1c84b6b82b204fa472c46b11c9243e3488503121d2da62d6866e96cf1d8c3e3890096cb05bc0c14b638a0a11cc44f894114992d8621c850d12492d7e31682ad16bb1334331433d8c5a132c19e844480df01bc28a846096b71f1c33c4b598c9e0a643304b5780ce08f25aac2e7113d2d4e1d684a696a302ec1484b4f91561f243b54b4d822625ba5a5c0bb095d2d261108a90968f1d8449d4b458872297c5824b438c4219e25a0c0a1013e00ec03e4b3f80c2114a59ec39114f60e4a59dc20f0c192ce615f828c954b21bc5524b37950a20721a4c0e50692001c0334b358352165a597c23b046e038c5974b33846e2cc615d82bd003d2cbe0e6801e9117162c0e5888b0b792cb614884a50b2d2cae32f86630b4e0a8c3664b29851e0a4c07381bf003d2c9e135826d002124f6237893c8d9f1d443e5459f88ea29e2204c3db01ce007a202c3eb09da26b447182c10ce10fae339866f0586238a168c87d05a219ca1cbc6190c2e167c1cb858483a7109423e8542819b10242928527080a033436740ef8cf60fac07781d310e12c9621b82230d712c8e02d8063017d2b3656684aa8eb311ac318804f16421d64499474b873e1d2c37b44c184360944122440b881613045874b218222131429345cf81c60192193c6190b9d03ae19380ea963f0f641a54b1d8ca6143433c4b1b87960eba58cc1bd03552c5e1ed85be962b036c05f4b13847208f41358152962310c44b94b0f8a0a14921f4c46307d21182586c48915e12c2e2ba86468baf10e4280845e8a27144c2eb4b09887214342304b078b8a164a582c6531607143433e4b01887214042304aff898624e257ec4a701e30ffc2c840ef81de03c433e49b98c5e07ec15489b895f7193c3304131826a04c41154437844a10dc3b340318062220257cc33b11012bde237893a95eb18b425d864d0cc52a7e21984bb088d249e20685ee828b0a940a2822a836b0a9411581b5060500e602480388e2f07bc17d417382e61bb6154868b06050b9610d825105ca01d41234449828a2a7a07cc0f900f9020e218846f009a18c4224822d0e221c5c3af86ed01051d76026846f0eba249a579c663052a2bba578c6a90ae6191a361c62f0d861982555c2af15552bbe28186530cfa126416f80a3051d2bb6265865e90ff21fc11642eb891a0baa575c72504912ba656e87228d83171c2a786c0860f0c1c0668302877f0ef41df89388197144c0654abd824a151c2a4848b15792b9e2808aca95cb0b9c12249798caa25e2571c64912f52b8632485cb13712b7e2a4863f0a891e860fd87a095bb1c3c4b14adb86ae256249bc631086211bc026893712752b66237897295af194c4a64ad5886224944b2895095a71d642934ad18dae1ed244dc46b086224ec44d8884959f04342934acd87ee12ba565c699129d2b260b08551049201cc35c4ac784da21de03082388e83006c00c85c08ddf18bc43b46c588c625fc2b1430186ae15bc006856302ef1d041b8408582c201c41ab856f001a258c3b287690d8a1bbc3928177010a0c041254ac58ae60e4a439c35906b6) (q (ReplayFast.packedGroup 6 0x19dc16b82df03de0bcc0f084af094e0a1c33a8c930ad2315c2b98579190d315e27f8ca9188215a46258c56995318cc30846778cee0b5c63c82fc99430d5c4f8467799260b5c0168029095e129c3d6837f19420bdc28f86a50cee0c26184854c994f1954328881c994300a416b84af0f5a0b7c2b48ca10af23214652cc9f10c531b601e8c6c94832904410865910cd328e11084310d81328601485730f59327e3438860993b30dc33e87c50f6e218c4958c5a993724ac33047ad869a0d4400387ac99270dec1e88350991b0f443084b6b8036007416c437386e60cc41a6406580ca2f440178c7d191a01945b58bd1005e308c1438675133a129c27f80b305e607840f381ef00120b7c6498c990d0a323c6204c99989615a4642857510c624ac602867d0f8a1edc3308c97905632561548808992700243198c8f182215ec1a3801f029a073a647c5730c220f441a54c8d80ca2f44646802e92ff01c44bf4c8d98fa00a45b58c8d06fe323a648c1fb1055323e0028c2318da114a646c029001200141a5801b017a308a645c92b10c532260f58c77834604fa5b5cc7700ca002416f8569069e0b5c1a6801d166a129c084802f11ce068c17985790ae6321c5bd8b6a990f3214620c8630d0e3102623cc4710c532163fa885f15c6320e4a38a849903192432a882098ff19f433d85cb189931f60f781e70b2531de004834f05ae006c63b4c7b90c630e661c8860986f30dc4314c7798ee31e60848101095131de00280bd095d31d62c888b9094d31ce4318c71980a31be554881a98db035c05e4c6b90c631a6344885698cf08743c04c6590162e5c4004c6388622122630c54f108d317e218881480cb019462ec02d00560bf262dc65f186330c4422406580ca00242b9834b0796129c28b84ff166a15cc56682870cea0b7c2b488630c92316662987c70cfa1a0c344817498af19f462ac7c718a72514628c85f10720d5c4974c4b8c921944433426584ca21da4bec5d310bd019656682870cea15a403284ff07ee145c59a8c490af2218c43086490d0e217c3fa816112f9312655e8c3e982309ac6084c3f907e31244344abd8c92218434387c10f8e251442f85c9972e20e21c0c26b046d019661f8acd050e19d4059828b005a00ac0048005094e0e541d083ab0696007c1bf83810af2114c625814d00ca18cc17d8863157a30f44308a6d1256192434387c10f8a1e3442f85c90b09313e282885c989b141442d4c4b805a00ac0e7821706160c345178b4100c93126433885d16862e5a622c357107930fe0048569069e0b5c1a6801d07a20dcc2bc8c3f0a2e13fc59a82df095e0a2c624815916f6218c6238649188931260168c42988f1a1c344885a988b19f43e3894510be2a143fa4c4382da04fa620c68b105d30fe59a84f7080130f62828856987708dc11e826900cd30e634a8693105130de3168844986b30cc3ec8473108530ce235846f0fb930c62618856985f02cc0718290985b0f6c2c84c2b803e0e9c5224c298b2616bc5068bcf96622f3a613c1eb05f500fe07f803f00f90b6e00d801d05b525662a78958984b0b3c2dc867098472b344ce84ae984329145068aa494d3007c0db860493730f5c0db4913884a244a052c0a514d116762ce89b8983f1b3437880aa983b12d444241838406060a60dc1e10c2122e61ff810911713066309860b038e084260bc3ad0355305606f8126842b062c0c481c30429304e0e1821297ab12045928452956f14645ea49f1886224fa3a9c3db0d3e1d4c18f80e1003e22260e0828c8ea70f6c0e3801f01b60a3a376c27106360c7410489f0877f0efc55b45fb8cda17ea302c05d047117ee11c805d11c5126e25d849a858b18142fd81ce836f0b1c16240ef8956129c059888880631a2c32482e70ab6154401840cf85521a2c32487350f761f1c3768305116e25ec0db80ef019e1d4a505c71f0dbe154445448178582282a287c54d0a1e150a098c6590cae205a069c6710cde13bc5614031855218bc128821b0cf61f1c3e287cd0e2a1c7c3db86c9048a091c4bd86ef036a08b409880d3078e00c258bc2c9046e19c447781cb162d25f62e9897d06d5299e34f8a669823052c11b48f38ce623cc3374c0f80220e2a0d2c1a5005d180e3018546981b0a4408080be856f0adc15a801e98170b044d744058d421012604c3570a1a20d20aec257044605745724c07833a0a32602c62f1011231e2ed85dd005d1ee624987b9118d2c56148828d02022c52601c28d051e0684600c0b3003d2ffe26f84db003d2ff621c85011249133e03084ce97f707240ab4bf9958619c45fbc1cb04792fd6173882e97e71874173824697e318bc0af4bef8a8e152c1e98428899f21dc11d84cf0392039c16c4bed839a072c11f4beb80ba099411c4be990fa164a5b7c62d0d122dba208c0db0821283e0848a0e964b1394274801e8c47188c5924be788e224925f2c4db095d2f8e3478be185ce1a025efc6230c4214144b94bdd8c92194c42a4bdb8c9221a20d5c5970b2207a40d54bd983ce06aa502c4e109c62b0c54642d185a219ba2f5c69f0bd5144e3e3877b0a0a19243b58689098618b450285130bb214944d88663131a21c41df81b90d6d2d0e45587c90f121c3c2e584710d1a14145a1892497af05842b78562961709c43548b0a92ff0d5c23a8b9708cb) (ReplayFast.packedGroup 6 0x1e6c2f6436d9506204c4108819102a0db440f4d31847a08dc136806697632ec43814d2f8c92198a696c703120625e2695c6490cc633443fe8a97102126860b089a09a53198c66888190ffa268c4084d2799a2343c3fe4d258caa27f468c867898eb33244a38c749a47181c190448189022cfa4a8c67d0ba62542690c81f02be203268fc8211032130c40a4d1d820e03fc2544d1b9a0619e2496c92d12f220843b5881895fb0eac57e47a183fe073a0d2c1a50f4103c61d580f09a33172c4174d179466129a68ac3ab0a2e129a3d0c59313221e82689c93b0fc1344636087ce8e8702c400f436d881a0d5c57f874306d9343e1548810942703645094d0d90862f9c4194c9199221fd2685c07310e5342628c8cfc9a0f16440f485969a0b21e440d4d038b9628d440f4d018336002c0b4813e91b3212c40788d90fc933be25383ab08a633546778cff8052178a67ec4ad0a8a03dc05e4cd7829e08da145c28b1846335c2294cad8a3232b267dc2e7102133e60d2859299ef067c2cb492d905232044964cf3894e335c2574cef895621ac01e8a95001533b6492883e9757086c5d54ce790b225444754cd7820631b23d3c2e9104103e6174881a814302843d380f9013932661bf837b0a8531d641088670ba621e221ac43510353126553834b07ae129a4e3c82105c620c24a8c81d05c620b2217c4dd12390b16269891c8517129c66a802b133908fe4a8882280cb08fc67689c719ae0cc41998009000e01941eb84b319de134c26f844f09ba2ffc1a1828b085e0b1401782fb09ee312420042c59896311c64582df0af60b140a78c0518ea30fa162c2f305be0c041628c99050e13fc258428b847e33b40328cef17fe113c26989c719ae00242ba8ce705f60ad4145815519e3099c11c428b80ca33bc5ff823f19da271c66b83330662134c67382fb09ba137c004800718920a2a673c63319cd33be11f8ced138e335c198833300ca0f5c1a88c930ae615e42b48cef003213dc25982df19e230dc27e8cf318820bcc0178cf58a2e1002679cc4b191631d45528783199133c616086330ce133be16f8895003e13646238c8499db33b403283d719d608fc1a78ce317fd33b603283d719d608fc259834f09a6113c26e8ced166218ec11c4ced988e322c16f8c05189631d44314ceb8ae60d2a162c1e703c2073a145c4b105160a1c0e786070589271e199859718fa21bc14584b10212271a674c1a10b2d0b1616281cf05ee17e4200802e99af042466b4ce7805a315c17b4ce5901e177c3f24ce398fa06842c9859719c30eac2f14cdf893e16441ff85e299b3001c1d68cd899bb337442d868f105133763468691105d336e26c801e999f0394073823c98cb319440647a1827e002a11fc23f00ca1e8424f8ccf02120bf23d0c23f00ca336c3d0844f17fe0d0c66e802b005204140808c79152a32fa638caa918e2208266ecc7d05f9334614f82990ffd32fe020800a8f430b5c3d0891c9837206c381882a847f019466884d3197e08fa17bc1ef183508fe0328cd117fe137422784d307ae33741a185730af2311c63982f704ce06dc3d3823f029a002a66ec06519b70f5c55387a1069530e661c885d0d2220c261cc68b0d1220a23d0c00719b107e635481f88e67290461c8aa50e66206c41588610f421fd2552cc8b1549336645c84b099af00ac080899d0961334603282d7123a001c45c8cd109ae12c465fc109197d334603283d706a212cc2b988631916290461b82df193e31d632f87b5119225f433d4aa58f6e197c43148b981b6040405e4301966208f2032cc7517a22a9466c8cd119960c040328cd7154e22e266ccaa5060201945a98cd39146002a63ac30105ae31d245cc8b90b2131e62b985e2954b3344032830118f22f4466a802f159a0ffc6368cd31549335e1a1800a954b2a942c84cd5894e12ac5538c6d19a70dfc2294cd198fa0c02184c6ab061131e616b8c79199e00bc52184a6999f07bc2c84ccd928e2b8a660c8a31982129a665c02f07ee2d2a664c867150a1fea663ccc7109618c44074cc78c5e18b44014ca39946086c0af881d18be1fa4360881e994720343fe880b1006328c3f34b37966e1fa2662c82102be203a659c3e30fc932be4a3892e8cef208c5cb882e8603019433b8bd1195e308c05d8287016619d466084a706020bcc6568c4989fe147c00583ff07e20d0c1a2801f0c6607e462443018cee32bc0328c230176330425384ff050e19d4059828b17a20b7c17d871703c2002c1a18345003e073c31983010af6053c6208c98860329b462585690aea18440aa8403158e3214659883f0ff61f940b083009967314c34587c71965330e2e9868299830ccc0054caf8cee2f4417e8caf198211fc2298c6d184533065e88cbf85fa00b428f4cbd9552301660288629977219c40787e50ba6177c3c0c9490d051c9e10e87270f0100ee01d800a9973016c0054cb790c632d6345882a99671a0c658c5d3105932be016899d094d321e2e9886692ff218441c885f12fe1f7a134c2690471315e1bd83d1084d19de16b867718ae19d414384ae98b310c44c04c5798ae0b5c63c82df1896316464384ff005e145c6238c9c995b145c0174cab895e32a605d800a990f0b5c2534c5998ae312c16b8c7905be15a42b9802f094e145c27f8c5910c512fe0b084be98af)))) (q (q (ReplayFast.packedGroup 6 0xacc284828d037a054a3d0cc3709fe00240aa857b19560d0414a87a0991b0adc3d0c7a1003d31ae1a28a110332007a5adcaa910411eb65098a3883f707ec34d866e83f71eb40fd8c6a8f5b15cc0ac8333034a15a462584ff1a89167e2b48c8483f71a9c337815903f60ccc28c85730b3e181e3d684ae8b3f11fc65d41fb82b20ccc28c8517005e341c032857309fe15a425780b316b6181c0fd859f14da32d462cc867107e3164425459f8a66312c35384ff040e049430885c514da3234314859e994311b423787d68b3f20e42cf87de991b323464cc839108a11ec3ef4c8d986e29b462dc839194221120fdc6a703f60d145088cb696b7056428c8517005e0ccc0328d070aea15cc27f85690c0e14cc6428c4b0d4e081c30885c518a62d6a508c2b70519181e19984af0166146428b802f0d4e181c64986390a99181e3538575001211fc1a2854d003e05ac30385f71421180e301854498b3174c6034c43919225464a88678980f0d5c2368c5896af0ad43d0c1990f412bf6218892483f707740fd44a587e20ffc30843cb91fe20b20fdc19903d2323400f41a589722bf4683802e82b30694342866f02b2129c1e58ceb188e32645534159834a1a143378ca50b3a07ec0d286850cde12945448b4b001612bc05984b900ca15d4675801d07a20564621828d05ba301c5ab4c43834600bc603c51718d506962ce81a5180e316c25384ab198230044ce8289039200b462485791885316e6738c5a9a9320e44308c511686215a6a3c9530fe9316e60381a503f60a5427f8c5b180a32ae62589190cf21f143db8c9b10c5316e0d28d4696af1aa45ab4c07834a16740fd80650cea316c6608c071801316e54484af016612e427f8c4b1a8e32ac146819d0346007c0178517180a322c55e834710c6257462d4cab951232aa6a3c4ff0ad215cc6258d4598a6334e3e3897d0cf106962ce8cd31a8a228c25384ab01de02e40e483ab034a002a6a2ccd30b3a01946a284a505860b0400f83cb1955129666980650b3a351465580650b3a07ec1e584a505ae2a9c15b837f08a6038c4ba4cd38b3a01944e48cd300ca16744e48cab094a0a3a6a2cb35094a0dca6a0c4af0512165a699c16903e1323e48c86789803129c25583cb180131ee173882c9493067409f495d923225724e7c2a913fd0dce0d4829283f7167403281fb06e60f5c2278bff13872cc44e7830086e718e40fd845300b6002c2ce81fb18f62cfc032845306e6312427f8aa7166a25fc0318a490696007425c851f005a0ffc4e14c8590560b9c64249c38aea18cc31d8c8f138608421b9c05b00c60dca63dc1fb08fe2ad402d806300ca12042ce8373154e0d2c62484b907a213fc28b800b166a00bc0d1828d0566143c353897e86e70d1c598801f180e002a132c2b304c907ee48e81fa812708f4049823683f7167403282d716962dec2b4834f069a324c1b98c37003600742b985791a82002c59a8c7b056607ea63dc28d027634c22e3c4c3108d07ee63d8c8b186e218c43087f51056217c618864b0b8e07ec5528d329a832d2c5bd8c7700162cd45368c4b09ee33d401781a3051a0a541598219188224640f8815b0ac2218c3c187b719352d5e0178b57148e077c3084c77817214642544b5798ee00ba284c2b30a122d5a69ec5911a0e178a2cec59d085e339e319866e966f10d4642459d8b3a339c59b451d805a1472673c573154e34f46754b6384422d8a399cc390e6624b42e98ce6966f167459b8aa7069634f61eb8d3c957b30fc61e8abc9a7b18e465dccf308a52cde2bc8b37197634266028c709977167465d844f19df2ffc3bac63b0eea072411c4cbb86fe16742298d3f0b3a0d1c1bf845300c6007c02d8b3719de002c5198a94966f167423f8ab5058a2cdc2b98cba966f167423f8ab5058a2cdc65dcaa719e52cde2ce847f058a0dec2bc8b3719761aac2a68cfd824a329467e4cbb8b3a11fc55a82c51a7e15e459b8c81188216741a3847f058a33bc27f8a371a861f1c38f8d3d10352cde2ce834708fe2ad40328063003e2cdc13381b70d560c6c0e18236966f167423f8ab500c60b1459f837b0c66143a399c7c7128a34e459b459d986e0d342b985790e661674638cc4718e11676399834d0af215cc1bf82d7192624742ce86ab193215340928961197533f65d58d431a82206a65dcc8109fe30dc6518c9f0f4e32ea2cec733069a15e42b982d7123a258452085691882167463a4733869a15e42b9834f123a15a467e801d05ae1ccc1338c471a1208dc0a9813b0b2e206c6238d3985d23212684cc81186e0a544b08c8b18ea24643308b6b8f761ed44a288c910f22cda399c01d16d6311c61b8d3902a604ec2cb8c75190a1ccc1748d1e99fb0d342bc857306fe0d3c00d82d7192624740328cfd0af2099c3558c9919e612bc3d28005147133f648e82d7069e007400d8b6b043234e40a9813b027200142cb8d0919fa13dc28b81f1005d350e5d5882110d21fec40787a702c2172c43c8253129535065f8880d0fce1f440b085cb04b60ba44a588788eeb18ec11d459d8b3a2fc4668880d0fce1dd43ff4d3f99e6308c4ce87e9805631b22cec7e9103e1ff4408881d0b96167269ecbf11a771f9c4d087fe96c7096c5b149619a0e2bf44b04d3999e608f269bc7f5110f221c4154d35908a215c26188629a67) (q (ReplayFast.packedGroup 6 0x285c5e74d7f87420e8c1b14a058cea09a402e887c8ee72814168418382d2060a268c0170ee613426bec0dd01be08e26bdc4d5083e150a242c485167d35e62d78d529aef054c09d8d4e9aeb1a844984cf999f200bc00581a716a135562fe8d5511c535ce0f3828e9ae30e846b883dc977b081c2ee8bbc9ae317cc2004d6f808624ca6b6c725049535ae0cc828c9ad313744908b690cde238c4cd80d91846115a6b3c531024a303a6b2c2b705e60c7a4e5c6511395358e3fe89fd0ffd358615b8c029a43108c6904d4b8b62352a6afc3d90b81357615d8cd699f329e467c802e982f002460b4cf98bba33e26adc149033e073a6acc26f024a0c8a6abcaa501dd355606f85489aa70e9c59a4d5181ca007a5e5cbef179600ba6a7cbcf074e165a5adc3ad14f22d6c0ac4d4d816612c25e7cbcf003d02be21180ae9a970aec10581a1029e073a6a2cbff01dd34a65988c029a4316bc03280ae974f007c0918ba6815f16bc1d384d507b900e637886b3015e00e25aec2b116b9255e23e895698df06f45be40d581ee03540934b078ba62072547c05b08ad29ae43c881e93ff146425547918f221f223aac4cd09961b3213ec7b70f1a09f44ff472b890a21b235fcce717fe2a3a2c4c06318dd0dbe35f875506dd104e39587c704fe19ec0c78b0686e30a7c10e827e86df0dbc1b883bd08250a86269848084fb0a84151827d0b1229aa5edcbf517b6192441885cb17c52fd633e86790b962fd2675c2b51111339e5ff84aa87630ec45a54cdb866e002a664c2c1112932ae0b08a85043622b45724c9d852607c44574c8d875a0cdc2c883fd1a7931d659a81a9027e0eac2c981ed0bc531ce482867a98df2ffc22b4c578956129c05983a3003d2fbe05d88a312460a3c2588bff154a039c1e684fc974f2a941c14b6b856a276452443838a920e0c2a34b5b8bba069c2c949ed98fa27b2552c4d519b529e61d585db0b21255e26984508f3711b453c46fb83922ffa2f6c3a9005d14b600e8ba6893f0a3c14881e703590dfe0e482dc83f7099c3d24159805e02e4258406580ca245c0fd849f02b20f5c1a8834f0af2255c16b84b109ae138c00385690a5a0dfc05e802b1a7a2cda1bfc49f02b20f5c1a8895700ca135c29689170af20b5c44a856919d23212032c065093e05641eb83510af2255c61b834f000e0dfc64982d703f612cc2b48ba30962136405e802b01ee34f42a586850d5631d448c8b6b1835019624f815907ae0d442bc8957186e0d3c64982d70df607ec25980650ad22e8c25884d90172007c67484f7080200bc0cc85ed0d56167c64645ed89ee322c6258a6d18822a9448c87830f3615840ad81f103e617b4430492d8c7218cc5f740939586024a437c1bb06351cce5988d308bf305843f7459d883a33d2252c14f0475127e0fd815909a6129426f8569093e16740038333068612c405e802b1a7a352224fc15907ae134c252852d09ba2ffc22784b300ca270c602849f18962a943e28c3d191d12960fd815907ae33ac00385730aea2a9c26984dd17fe137c03285690962129462585f9017a00ac0148c570bca07e439945f98bf230e464245f98d52083415b831f063609cc4e044a58ae62a9c0fd84b102b20f5c2ba8ceb09a613745ff844f0966019443788831a0e33a42e285db0bf206fc0de802f01ee32ac11e84a48c0f1f143db8c1a894b30e46028b5b0c9234a4481892c893f2ffc67484a3124507ee0ac83d7094a255c0fd80650a5a0d441a78579093d14b6623891719b9127e0048685093e135c26c85170a5a32b4620801f1a7a13dc30349578ae60d42252c15909a613745ff81fb0d0a127c0328c39188e147410684a518ae147c0fc80fd0bca0c7c0df8596929f212440686311a4111964ab835708c922f64a7886083f7056425083d700ca07ec44a84d709ba0d442bc892318de18cc45e4c6f933231ba48bc69f122d07ee0fd815909fe0f5c64e851d18e60d442bc8cdf199132ae18f8641063131ce64e815917fe31cc1a181fb0ad228cc6558d4898e70564250806518e532ae0ac849f10de16540d0859c993b07ec0ac849f09fe12cc2698cad186e341c6258c8f154a1f12639c9230b39181e0ff831f02d606fc0f841fb82b20f5c2b9835109a613745ff844f0aea12840328b290eea31ca0acc1590666339c0fd84a68a132a0c410883f10ba212c1ab8505044227c2145c487167d09ee23f860283f714240fd815906660694032827b005a00a4145851e86db019c3d2428b851609ec19980071926181c2bc8ca50ad212bc1b68c848c0f00a43034a3984ce08da1b6c6ab14721eb406a86450a990a2e13d8029005a147c23f828a84f7290427f83390ad232b46238d45186e33242bc8a8314da32ac1b68c9d04f6316a664cc47199135166568d448a1307ec2848c471a9519de33b882c991b00240aa857b068232326a5c50902b20ccc0fd81a51a9635322e3c5c710b1353627f8cc90af22af2664cc4b0ad2323c3e387c5128a1edc6648c8b186e30c44c64d4b8a12056419981fb034a35161a18abc8a1307ec652850898d7212449a87e28b3f0acc13387a08a13056419984b90a2e00bc0d28065189612bc05981fb09fe15a4284859f0af2271662a8c8e8a1313fc3558c6b186e14241388203138a32aa284cc6b0a111e8614681dd0635142600480070f42) (ReplayFast.packedGroup 6 0x218413dc81b10561fd40cfcc3d0caa08840b08257129903e634d8c25112a23ca07bca9111e901ee07c827d033e15e403d8d0909a6255c1bd8adf11a603dc66a419f90c601ec07c8569033e218441c8c3d1546215c3b58b430f8e1d8c557419f89a6282c66a8aa7097101ee03d8579075101ee13d84a501f209f40cf86ab0af612246bd8ba7003201ec48e82d700ca001c25881c70f65009643087f50d0e00921d4c27d180a03e44318bab0ad22184065c81b0c92211441c8aa308620ba4236868706ae34143e380cb110d09ee13e8c0501f215ec0cf8c710d5633f41c1419f98823014662811d103501ee13e8c0501f212cc03d8a411916218443186870cbe1ed446489191a0904765f8880880f712cc13e80f9033e0474138819f04f603e413e84b30af2047426c83a900f50476551811c8e57172c434419b93ba066c3978b64823b3104602894e816f00ac67f407b89b215e455280f90d56082405b83ab094624b408e8125005e01ec03580410016052468040b789b2135455284b1016e1cac3d9c1cd0f65253e4318d2b0f6a2324682427b8af203e413d48b99b521f92437c3db0b8509ee13d8862833f18ec0cf47b391722acc05e419f81f215ec13e8c0518e22a943d986ab033e05544ee81cb038607242c98cf706360fe40f78c788f6731044a78a6b1a85067e26c8aa501f21aac0cf87b319b232340e381cd06351ece35584d5154a03e42bd8489001602dc1d5836310de1ecc0e381cd06451ece35587b303fe31f4190486f824a14f460747b38d5615ec63c87b3005e164c08e81bf064502de25887ab016e1cac0e381cd063607bc17e472b9a7a165c62e81bf10dd067e0cf813f02da077c0f681eb111e0c6a252c27d180a03e4638427d8e5615e413e80f90ad212942dd8b3780ca282c6a444a584d615e407c84a5154e312403284a7068a170c2278bec894b15e413580f90b120ea4252800b0296304431c845109b62ffc0db8b2f1a0233dc67082d8894b2a3c02d84a517fd0ea63cb83a906c129ae69b881a8e5709f407c857b090615a453585bb00ca1624505872b08a2311c26d8bff166e099c0db8633046e070c18d832301f604a2535c0f90af629ac03283470b86072c31d8b2e94d703e42bd848314161cac22884550022136c5ff805b0c7629ac11b8b2f037e3614646859707160eac1b14a6b83960534646800a9417134c4acc47f08a11e1e0b08b488df321943fc8c8314d505de0bb855e85db01ec020427d90c630dc07c856905da2904536881b10c2211442f897d0d0e10c437c85791072314423683570f06032c4ac827d0f0d1be62b48d3885db0bb461b88450862206c32780f910c215a42e586870df215e441c846d06ae032c68282e904421f1c443c763128a282c23182410ac91be607c88610d0e206c2bd87f5110e122435582671af62e9c0db8237037a072c0e185930b2e0c6c19181ef0756047401742ed90c603e4151c0ed103509ee6238a83107221844228857186230f456a40ed988e30dc4098c47186e0bfc430884510ae30c461e85cb08d610c451a8bc30d961f1c3e585a905461d8c3be893b01d903e607c8862814301841368487014103e62b980f904f615d441c881b0fea215c3448357197a0bb43ef82e916c50bb6030848719de2cfa07cc2ed01f21a2c4158845103610c42b9883906ae15d43fa8a8505d205845a487de81f303e41768c3710362114218857310720d5c2ba87f50ad20ba4110816116921f7c542882b04ae26843c2871d0b8a1be25a4c96300e2096c6b68768960f1c3c3714a858d4e15cc2ba801504e60494246809f0a962d040828d2291fb0494246809f1682041418e481398621fde4158c3d17611e2e1ab88fc85db30dc64085731072211440d8857186211dc3448c3d1b321d843b187b70ef61f1c4d882ec81f303e435486850ae615a441c835710be32bc3c540f990c603e42ba85691036215c3448d388f17217c21a8ae281f303e4269847f0a8611442fe806481f315d42b9856901f109ee26988d308fe09ec6d1845281f303e422d45f985d2205222dca6d148230dc3fb845b0fda20ec419881308622d24542445b91ea1e0c3c588ab0e4a1f24341845b086236dc3b3445b902a17e4110824d08b61b4a3fbcdb91b762c1c2e9843106ae36d43fb4dbb8ba620ea6dcc5d3108d36de110881a9b6b08845488bd68823129c20884b09b6720bc4d087f8875300ac00383a9017a12c26d8c2e1113d1c9e39387b499b70ff41fc8cda956f2a9455b84a69b5f0eac3bf4dad87561eaa16cc88f037e0b626cfc0fb020a027a616c3a71859335666a8d9e9b570f6c2534da9909624f44074da7934222b45eb4da581ee00ba6d1c0f718d9368640a85f914ad0dc632783709b3f12ac63684569b3b283453c46f98532193c3db872916b209fc2cd86f89b37366441c45c78b8e219a6cccafd1089365e4098c5f124936566188c1a95f7334457d41a5875a06922c4c0190b112a4e4148703103103b60768a929b2706846c18d919106002a6c7c4dd0ce619bc15f8ac307b20f3c6c6ccf308ad362e43e84e31b13224c3394d87886229ba6c2cba508560fcc2c84d8383422d425f4c8950cd2082418d413d83ca04f40b74a6f8caa29bc532c65514c907f62da872f03fa2fa42cb83f90bc5360632a82e3052e08742094a178166))) (q (q (ReplayFast.packedGroup 6 0x191c1c2818c8a7702f434d853b09ae24c4337838311c51d765358a2b129a1a443ae87d48a7702f435180f90d3601ec29d8c711892202e42b899914da123c323824f1756329c4058815102214141738b9c90172eac65382e91015312627084e3112a238c33881c50cb1202e4cc8a6d13c6123c554864714d6093c42b85051739196630a8a1b084d14ee05e80f91756329c351807b15820ba435180f90d3631c4271889511c619c40e281c91016183450d85e503da0614127853b0cb229aa29dc6a3189214ea638c69b12e131264cc8a6d09c62254471820b0c1a171433d8b6596ca1f1a560c8151032317c40887d30a0a2b62405c999155228ac174880a9457201c34887fe901726645548a6b1056094432cc4310cb11c6e515871b0bbd19664cc8a6d158219646388c490fa919663e8880b0cb2227a638c29710fe1f7a560c8030fb22b044234c49905a2b062ef86598cb22b0260bc689108509362ae824c978f259c268c8ed1279020e1e184d0807301c412a846f0d0e172c218856b12ee0d5c04180f70a2a258c15782b10aa2154c3b087690072232c19e86cc90ff013412a887e96b3123c5e345f99086200c2fc87d90d1224244a485de9313123458c473585c61a2c14c87350f761f1c1818b590cf607cc2cd8988981f1234136864697f70944067871f0dbe00c42604b1984ea191a53ecba704b21f42489cd071632165a3fbc7dd0faa130c3fb453b9086209440187d905c6292c53e88ea85c32fc43ee40bd817a218a065c6a70912191c4898b6c817b0b8405e8c3700f614ec40d8bfb107221842b5881b0442032a5fdc8610d561224323826704e21a1c08e4bbb8d56123453a453b908a10c440d882b05320b8443086950c9e30dc2498aa3086a19ec5dd8d2d0f8e1f142d385a9099a1ca435e86d50dee1c3413fc71f044206cc36f827f006e04dc0b38bc4858b14ec1628392807f129c25582d7007e122400789d70a820e4a5f8c22104b236c2574c2d707120cd41fa836285f30d4c201838885c302f435382f9049e21141708baf04ce09cc5d5881b10121f7c41c8071053e020a170c81b017a0be4422824f00f620ac170822115d209b413a88090fea26845f6c71f019d2ba6127843115d21f7c2378071113e1c8c387846306ae2db441c4ae98912123441c87df06ae2ba444f49138d4e10944898543012a2b14162c39106620b125b6c6a7084a152c2a180e1154a049c015802916da27ee30a86130b62179217cc81b17da0be209cc20f0316063409c8bfb02ae0c8c0e589fa97db01ec05e87878d4e191c2468489002614fc42287df10721fd421882e906ae1e1a29fc20f0316063409c816f03da07ac309853f06410be605e807b0d4e191c2468489108a20ac3ef883905c20964218807104420d5c17c4ba784a209543ea40278de6009c1404b7d8ad620e25b2c4310dbd2d8e61b8d950d2e20aa588c7bb14cb1b7c21888448547313c6c340bd90c602f415148a78dbe033a393c91b019d1b2e21889fd084329943e240bd90c630c436580bd10ad0f262e2876a817b02f41e484ab1a6a028c43186490d12202440d82e90e4e259a1e4c6a900f6099c32384ab094e108445381b7074e0f3c1e48b108843124406b8239036e0e9c1e7842116230e84305861503c6179206bc03d01ae019a453c239011e31b4080831c882318a44538238817b206c05e86a9096610424e3c831138e32ca05ec4b3017a1b2a534c22116211fde2828bb08d97206c208cc39186e1fdc43140bd817a099c1388410817b01ec05e820f09fb06ac5b184fc83570f6c53440bd80f6191c23481ab14da29042598c37017a2eac3658c3d18b502f603d81ab04f613f41ed83cd07a612c4305861503c617940158c6d017a00140fd41ab80f606ac107827116922d8e07380e106452d2650684fd14d30f4c30a41ab8356104620888568d972eac323848f082221744218819100e1fcc3ee829f04a61d72208c81b197a0e363448862835701ec29682670c8e2e8c0d5848f002209ec50684fd1b3a305c2108363071909ee16380e5047106ae23482670a5a12cc00a849114d2006c2d783cd185a36740d58d070b2e12c420885c5000a36945be8d31012e0a540218c3704f61b2c42b4b438ade1fd2365c43112661d5c464875f0ed6313c676427b9096205442186890d9501ee03d827b133e137431f84530956114406b806510fa34fa4a6c75d0fb912b627088951586072c338438381b212aa13dc07b04f6253434e84d7126219bc6aa81cd156626ac16985bf01b2037c256854907560e0c2144ab39262135c46788b1094d2a061918c5d01f6239a4a6ca810af215d44308a83103620e442288570caa0ba4346894c950309ec5488a8087c73374415881b1012211442b87df05c60f8a548c5e71036202442b89970d1a057a383c70708892a06540857310c12a0603d857b0d362a046ba84d71aaa19ba540c07b0af61a8c13d80c3903620244158857132e1a440614a6b90861a44412427b80f615a44a7827b0af2255e07c83a91a91253e34e84d7126219bc56183cf1b550ea61d487730d0a1a74541881b107230f4422865515012536218878a875303e4430427b80f603e42bd83a910c2221c13d869d091224c46bd8ac2910f03e434f87b384ce2c5a252c84711ca21621d4c07b01f21dcc2f5869d04fb) (ReplayFast.packedGroup 6 0x13fc10e810f054617ac65386df0f8e218442d868d10ad216e27f8c8e854718c427f8227188e2aa44058898821f08742188631021e17ac65386df0ece1f1c3b0881f0e16250a087c4310c62311c151810f14de216a151cc470e560a8a087c21d0c6210c432786d70eae130c087893d0d261f8a4e3c81b044e1a8c66384ff14a22b5456c88999506087444c89c7107d2266218821d0c9e226449f83570d1220da56cc273091e2bc256ac2730d46331c354884b182e2aa41078575143a147c0848ad894a3089c35185f910ae218c2188689021d21fe4818a348bf317e4425430390360c0c66e807b0606211427f863108621082405c48f001e15e452a851f020e03f44eb442188423492388c93514a2226a181c81b00f613fc113821d108a18c4181868518721c444058a8310fe208c4e3c3570caa27c243fca83086218c410e887f0aea01ac6538767127e1f141ab8901106d21fe11380c2901715cc035880a8e2320ac2188631043a0a5c43f82830e22195436b487f8d221f72181c07b108a18c457484ff044e14745548575138e1b2c34d89e305d201ac56a887f10561cc43378673052e238c06c84af07ee17944d2861303e6094418146cb8c621b2c41849c78c62087411389c7155215d40358ca716ca28da4e3c9c710b92c461ea842a95d32ba440d48998c9e08743178431021e226449f4aff8aea183257ec43b06b224fa574c64f043a18bc32e8ae915fa10c436b87b516c6215a57ec8250d2e210a574c64f043a18bc5888d948dff18c45c440498c621b3436886b30dfe0124116823104ba051a262c631009e13142234ad982320c82537c5cb14dd09fe174827e8a2711ac2894ad5994e310a564c55315911ab655686ac823b1a1c08e4ad18ca62d1229cc21b0a71273e34a89ce8cdb19b44f242c7858e2faa205c68d081529de3478a76958316d467444bf8ada12fa441c46b11052a6e3188a9a893710cc24d46a18d4230944d688f2865f18c419742a38c620a8a284cc810a11256e344895a8e6b192439a46ad8c9e2caa09cc6ad027104762f3811c942f285c00f4ab381762f2a208c61d08211e2e238878a952300646ab48d9998e23621dfc46d077d2a1623b8ad491f70d6c47d487f89ae312229cc63110fd0b1629c82c4950314cc6b34a7d950a2eea532c25d1955273e32589ce8f430bcc3d049d18d162ec23a9c43115b119b633687528b1b16345da49c38d522eba4c3c68b176525c600e8bf892cf1a2c5e0488b8352222a311c61d0c451d662628758881711ac20542838c620a0a29ac5351779167e179859e92af18bc5ae494f803a270a4a6c44f1a7d220e3168afe8937193424d48118c5a2f4a3fec4b517511ade10e8b8a8bc311cc5ef45cd88da2bf2283cccb114510263278c66875310cc60e439388e22ff21a4c42517590cce17f8a7c85c3137422842d7889e0d2213ec333163507f60e6840881171adc366887101161aca087c21d0c62130c3278ad112cd02f61378b988127141c0878526811717340b1856080f702f403d869d09ae25c203dc08b017a024c2f5807b075205e666e886113322a0c2e58845187a20e4404843112ee206c30f8a6e80f7024c04580bd00f605e43b981fd04da253444a866b0cd208e411b8055037a05346c841fd817a024c2f5808b186a21840fe881918be20443e985cb0a0a27445f141fd99ba066e2e588790f8e1c7c3ae85cb10f21f1c3b1871f0336220c3ea419b8e3e1ff20bcc0bd012617ac045807b02f2066c0614179817a024c2f58178833709d4247800f13c617ac4a684e109c62254335866903fa356c6c2819b07260b5c2cb409380f602f404580930d3a178413e886105c2104c4a6c48f094e2e94574488397e201c44728828903f30d463187e3189a24ea2f0c0bd01261a7434f8685011624642f088790f8e1c7c41587fd97e21f7a2f0cc351032317c40f87d3103a14144e885e08ebb20945f887d8885f0f3c2df42e1817a024c34e869f01162254335827d05c2206c1368237029e067a209cb7d12ad0fd61fa839085c3024c05e808b09661a7434f86851036246461a8413085e21e43e387630e3e1d7417088288ebb10c428284ad92761f7a217cc35108620943ec88470a0a2d342f0441390b620bc3f18c4d169a25e213ec0930d0a022c13e43838706205431887fc87070ba443c87c70e3e0e0c3188d3a8707209440182511b4109f640d8919133229b45d58ca710f229943e34093817a024c26b894f126219bc0e68ab307060b4a049c09312e202f2049c0bd09c2022c03d827d082609b425680930c8d104e6538999085e104c42b8ca30df31a34430442f93322eac5368ca719ba211448c881b16ca21e213ec0bd09c2022c21784ad15860e04443827c8a77246437c419f90561fd40cf8860885f022c05e807b02f2104c54888608827225448b81c703961384467827117d22a040c2417987c6022e05e807b0a7601ae2d6869b0ce22da444a81bf1106135c62481c514360d8c30685dd039210bc03589e3091e05b4323838f011602442cb813f094632fa035c69b16d216b43388895037e220c21780f913322eac26b8c49038a286c1b181c9052a138c25986a300d62b041748597094605e45548a2b0eba0e16128882a82f318544418385049e18f41c78179027e002c020875d00da19544c38412870b)) (q (ReplayFast.packedGroup 6 0x14c40c489c70d0e11b441e428188621aac24484290c8e15a464f8189146a154c3e387f515461c7c3b1894502c20a042b280751a150a6603d85170532066c13386ab00f6145c28c802f05d21e1c10385690aea116c29a8d21036e0c8a181c48d1681067e0cf881a853315cc13f42818c4a119c2ae8bc484ff1a9c24484250c8e2c9c59e419f901201ec27f8845033e03e426b869d0ce60b4414a8ac314da329c458891908620ba434187c50e5209fc30e8281014612ba13fc2e90d061f1c11086de833f01ec32a8c37108a13fc2498431033e189c4158863053227444c382e30d1627f426584cd0f8e1f143db87290de61b34378870504fd067e422843100f613fc0cf8c41186e06220cfc84500f613fc3538431186e067c65a883104421d4c3b387e50e3a303c4d085750ff5067e21881898caa088453040ed831a06240ef816e80d701ac012819f0606218c012806b033e0e0c40d830301d90e0e40d802500d6067c42286250c3e01ec27f885705d21a2423588eb0f161f1c41c876315b212b20cfc8091036066c0cf8863033603b20cfc81b033601ec61b884509fe10c40cf88450c5a193c218885704421b8c36b86df0d8e1ed4289419f90ba14242358655004e2b643f2419b8bd6221a035c81b00d6189430f807b004a0e0c66e8861086a215c3c588390336067a1c1c61900f613fc40480f9108a218c415885709862742035c81b07060094422806b033d0e0e012807b108a01ac1c185f919ba2184209819b9016066a1c1c43105d2337427f88070ffe2a2c5d586551ac61e2c23589730f8e20043e886df10160e0a2fcc06b01da218a130c7df02f324ec4a08bf0823b232c3db876712d21042035c07b09fe01ac07c8a2b133219546b184310f8e2eac36f406b987213fc035811d101605e441887fb14b625244d0417985d230e4110862d0862193c36f87c70cf904761748c39023a217441f84310caa1e2a08ec64f0c5a08840bc406b987230d4035883114d21f92035cc350c9e18b43fb8431004f0884583893a804b01ec03580251036145c28c84ff004e0c0c3138845023a0984298c6250c3e218c43088390d0e11b44bb42618d96004c113886310721f7c14f85cd0ec21c4c13085f90fe904763558227091214c42148863023a2182214c271009315e432340278a2e13fc113802709ae1a74498866f052a07344d582d301be1cd434e86270c32211402484290a9a11a4312861f1056218441c868f12ed1cd65b48a6c80931a742108aa31056218433f868f0f8e057c38a89e3021d009e24984ff0a46009c30f80490e691d762e6883e8e6b218c21a882b10721a2c33e831191821732024c49309fe148c0138311188234943e387c50e2a1edc39485530aa2189c30c861f044e218c21a882b0f5e0a7c4ab86f309960122188c4890d4e15cc323824f0c4e1864431882b0e6a1c7c018c03115c90c262ba8b18804b206c03d806b0a2e13fc10e802509ae1a743378673039a1d742f586a3119e265c653842f07b20f54422830908621b8c38785cd10710c2628b84890a9a0c2418886470af22a042578363000e1eb23aec69d09ae19bc33981cd052a089c4d582d301be038c44c875d134a10a42a684690caa18c410e8431121a24fc1ab8c4513671a3c41149a58eba1954218875d0c62087431587670e4a1f144d982e9134a36ca4f9c2770c8d26ce5ac82e918d626962e586828ebb2094424865505c6172c34187c70f9a1c7c4a286c914ee1fbc3ae88330ad623d23aecb590eb9226634e84d70ce6089c33781cd05a6037c10e85ad132e329c422842108621b8c3b3870f0f8a17344118dbb05c61a0a0bcc4310dc61d9c38787c50b9a05e2210c4891365009610e807b00d6145c28c84ff044e331c2108845004a10c432a86e30ece1c3c3e285cd107e14c439587a70d0514c6365857310b5009611385190a2e13fc2108845198e08743278531113210c4371870f0b9a0094343883c804b0a7c11389a50af200924d2cbbb1349271e218893f0d0e31124d2c68718d514c632782270a32145c27f8421108a1aac66388990a6226944e3890d886224342368a6f1079271e4f1815e934b193c0af857919422432298c6ab1776057c13886470a621224009802f04060c84473818a921b0874218893f14de311244cc64f044e10844228cc7043a1b2c21886e30e1e173444c85731071226642d843119421b8c3878d9a90b712242128b0b1027004459e46cb97760494139848d15b215d400a8b408bf315d409cc27102722c2a210c227198e148c2498027196e10c410e82270d96193c37186d70ece1c3c3da87c50b9a2bec017859b02f21084141c6a70ae61094486417993fa208a087c82b05061f7a061c20515fd009e1138cc7043a209442582970d1619544e882e3130e27f41e387c50f6e1ca4013406b80f6043c0358303103601ac30c80c3044e311c554884509fe05e440588128187089c061885b15b217e242dc6a309fe204e54188631862215c6cd829f0d1227cc69745f98d4605e21f1c6a904e2083c50e851f021227da0bcc8631862215c3ef8689178d030e3518ad50bf101ae40d82270c3201ac66e8aa90186202c0bc40c3844e0f8a035c619044e204c53680c30aea01aa409cc391026218a181c5eb14d90a8e30989a50c19043e03d8303103621142188631138e) (ReplayFast.packedGroup 6 0x26843f9478781661dce6b982908e6b203c4188b930ff51c4630a860b03c6084237ccb4d0cf91a8e02a800a82af055c07643cb93960f2a310c391071e0f4421545d9903614d641589a10fe914b66818a5b19f61a02294c2e70a5113f648c882b10c220e4173856b09f914a6666892e89fb217c49789471305130e12882570fcd127e128892887c714a447489ca81e303c44e58c7a879320343fc8a6510c90ad632e864912be2f6a0cdc1cd05b906261ec835082a7362c2664081929619ea03bcc6f05190106422804110ad01ae56c883680830624020826700d60acc11c804300ee1a8c61b846b0102218c26189330eae23244be876a81030acc51780590102054c2d88d928313010403b86a3108a215c61b88631012130c23586a90312086c32485050d12083c2ba832f0792256a0c4c4c308d610c440487f504361924282868904a623ec197889b0ed626143ef85d90dba2b646cd8c5b0ed21c9456440818d461aa4107857504e20f8c27e8b53031203bc25585b1056a02e467c4077808201dc0cd884510ae11ac133806b056608e40218c370102130c499875711920be6551876a8103010403b819b10c501de17c89990102322c42b8845188e218c62584c30cbe1ed446480768103215c422804100d61a7c5ca8917112a071c17c869f172a12cc4cc85050a6a09cc33682df093e1a34040449f901a1c443f1408184e609c4282846b0862127c29687c70ec625140408735103d14d6235869f172a12cc15c831b06460b7c08686f90a5b14144b7849e85f301042f58857108a218c62388610a0a192426185cb0ed6202410d832e80ef14146474041908a0be403b80f90082215c296826d08d630e44158863187a1fdc3ef452d987211ac625843114da215c431897d09861e1c3b5450798ae002a03bc04119ba01dc42b88451896322c48c85050cf21f143db8b6f10c501de03b8cdd008201ac17c82bf1822056203bccdd008201dc61b8c8b10ae211462588630986197c3da88c90a0a2f6a24fc50501e108ce3b18d9a80ef01ac17c82bf008201dc05d8b51093e1e8c0de88990ce101de17c8cdd008201dc0acc8610fea15b464240f192321a0203bc06b057e0e040a788950f7a127c5bd83d9079e02e425388a70015010603582f901e2010402cc1a9124e30a42ed802f01720a446bc8b3080830be407880f900d6249c31081590176141c3b9802b00ee010402c852d0c6e08cc31d8d83051e08445a48bd08a5b249c283802b017601dc0208059008630d461b8b33046e00741d3829518562d2c2e284b30a6a21120acc62100d60be4078892701f230dc00583ad110e12e401584b30a5a05640a9821109fe283c6678b3107ae1e5c1a983610ae62d2431b87a500862114405846b10ad202e21888f88c4301ac17c80f1124e03e461c8c3704d6352c31080bb0a0e00ac03b880b186a01041c08b330086038c14a85af074e30ac6a085c5096614d44218825109619244af89008a6b30e449987570eb623243dd8d2f0a69141e05d82fb005e141c14781fd14f1202e05d802b00ee010411a8b51141e22a2020c0bb008228f4559407780aa01dc020462180d60be4078892701f230e461b800b075a221c405802b0972188421881590966210c412884b141e240414a895e924f17740d38c2890170eb417c80f101f201ac443802b0972056427f8a0f166230b41eb85c50f2e0d4c1b0880b186a117c3b187c70a6a1dac42b4535987214d44184887805e0bec6ce801b1a51205e1358579042908ce05d8b3104660e9c0208a3d09611dce637815303922d423b7c2bf110e116e6c1800a81e301ac17c80f103521dcc22d8c75027e1dbc0b681eb03da16f23b7c8450b360e0413582950476010c42b88630c921dba22dc06b05f203c43b98857186e06a466e814b029a35dc5e7859b10de0f3c45d85c5146612a405c871713920a54431845b13dd1dce0d48005057e2ce46088291016621f46988ce31aed03c603582f90ee6249c0788237047a09b406b8291051e06840d382fb102e00ac0058bd10bc60164616801e81e32cc415d83a7102e002c05d890d096203c469e492780d6249c0a98c6f03960724671828c924f01ac135814f102e002c05d890d1a9e22a4078851f1a7a283c1d38b30921b170c43788b2915302ec0778bef09620a141d38d510471205e1d688170b8621bc1ec8b530972229e51f851e902f0eb44b08c8d1a0e337c5d14773857e1dcc40b88998c6e08da40bc89902a6072c67188169133053c443c89516f616cc50b47f78862130c4b547bd9662007c059849e8f5b0d5c5eb47878f8a0476316811c8e6b344c25f87ce8d9709b44f046c78ad6249a2fcc21f0e7514d66278be08a2700a410a450981660a4a018c21b04a200c4140412d805204b217cc80905f221144158857187a2a8c43085090f8e2f8a284c46b08621c7c3b1845f06b60d64271c21b05ce094445444cd8cde3324338445b92061daa209c3ad02b10be603582f90d360fac27084e31122238c33842f99012218c4228c390c9210c44158857187a30c4235811313461f7c3dd87bd0eb61d8c3be88831b36117c29283390ae6123c17c43838cfa19e416f82998b8a294a140c64904360b9c12888a683130eac6a68d9c80f701ec28c851709fe0a6401781d10336099c1108845186e195421888630502))))) (q (q (q (ReplayFast.packedGroup 6 0x2e408580410172123408d860312462a92057c0c30072010420286a702d2081417d802b01720d442f2841300b20d345e8800b015e2a945988d8286a330642118b3105222efc0e084fc840b010401c86a702d2303c061840517de0dbc10281a3005e107450d85db02ee1d045528067129d08164fc860d166234a42e08741039634c20b4c0c30072010420286a706a227cc0b482fb005602e425584b1154a14dc60c89fb0bca163c0e2829082d30dbc0b481a3005e107450d820502ed0d460618015007201042028c370d4e1234431835105be0bec01580b90236041425580990966135426c8aa500d21cdc6c18a0d052a071430685c5196a0f863248b7086a30d441b7c21103760714146435182d2068c017841d1436150c102caa503fa22220d1c02b0fee17920b4cc1913f21074457839c818700e402086a70aea262400981690a2e14640178205018609ac323818b0a5e07b430940c38072010420286a70aea26240b484ff0a2e146401782050026068c16f8717184e079c06189f9030e166c0e5801f01660a4414a8351104a212c40189d30e590d4661b81ff114e20ac21886490ea62fec3e841a3880a1a9c102857506a2030c4fc83e112ea0a4c0d3874082d3010401c86a70aea26240098405034600a410284cb04d6062c0c68c2702d2053c5f7836e899700e40d182050052010435385751312004c20284cb0e2e309c06189f9030e072c27ecaa501de1702265c0390346010435385751312004c20282050aea0d4406189f9073a0f86059801f033635aa1cecb2909550d46014802d03d22644149828d030e02cc1bf41a3808200e43538575131210140d1826b0c8e0d4417d8bef134e053c0a5836f954a141a1a8c02b017212ac5528537041627ea0d1c04100721a9c2ba8989080a068c17d802f083a05dc26c8aa50416286c0e0832583360a320d1c039008200ac0d185e5017215d420286a7103e1364552820b0c1a07040cd82908347010401c81a30b622ada0d1c0410072068c16f80b900561a9c2ba8989002610142558ab70966082c0d089fb0c1a0a4429b85c5052a07243238187049e056c0ff8649064a209440189d30d16262a192c8090c92086c29c80810d161f520ffc84b101e14e43f241a381721a9c2ba8989080a045e5f7810b80f2042c08b8974833f078430941778a920354255407b9146068c0cc8506801b212c41f8867190e00bc3fd87e508620d5c2a781d10ade0034497817713021e241f085150e8e0dba01cc04100720096012819f101201ec40d40f183fe359201cc0410072145c28c80f10d560d8427f802f108a0bcc2cf8431064a1f7c57b87611196202454d893506720a544bf81a70f2e27245a8800a864b1aac5dd8273024a12345a0857b03020c82181c273024a0c0a0cac0dd064505ee355827311f903c602080390a32145c27f80f10966128426b8c41005e30dc43182b5052a1dca078c0410072145c28c84ff04f2124c2988a6d123205ec0178c41186e21146258c8b0a52074407883510eba2f0c21887c70f8a0a5426587670ec625143c68773044620ec33b80b3017616142c382ab1a620654386874d064a002c0a58158864b0c941ce83e509f905ee01c84ff0a6213dc020851706c2146434e86730cde0b0c15f8891079e2d2c516806912fe12343b684af050e0a240bd8571108a2464536888b180e20f20bdc2750c8e02740c0817b1939222e27b800b005e056413a8d330c8e060404e4531808200e428c851709fe221c0178c41186e21140d3886317b614c43e384310ec62bdc3ef826d11162cc45e78b3303962cb2445c01d074e353c2cc859b0e2e27ac3ae4531908a30dc6208bdb0c921f1c2188809043614c436f483d936620f2443c69d02a520ee42385cd10751d766208bdb0f8e1f143b187b713de1d744254351991e1f1c3e289450f6e245a01cc041099a221c3558351189630dc6458863007212cc26a8861056e1a1c32f87bb0f6a2514464892905be1bb4498403989260104266884510c60d44625888704f212ac44580d700720acc678488b8d560494246854680731f7c2188c37111620e4430821b0071026e1398125091a026a445cc6510021f443c4835715b90d464438041099a0d4425580b911150d4643184b309aa2a9415b835105ea0bcc01782df186e338c6d6859b0b8a218434389078c9231ca1a8caa51b0627241a846ff84361bfa443c041099a31044838c3710c6252c6258c8b14da24644a38929110e1f1432f878d0966129c1ca858510bd252e44584d5154a0684251871705f6338c47c858d0f55128e6018b2903fa128c2cb488b9146129c68a80ef06a200bc44589ed039231d248bc9170ced14a66208869107e20c4294886692930eb45a98aa503fa33a24a3c2e710550d4600583ad16a613541a887ab0f2e336c1b049318ae23142494c9190cf5245e45b8c648a530d5c2b58528920f01042668c41017212ac25984d5154a2ca461b886311f2312c64588870cbd23e667181a103fa0a42474c7c711531b7c453c21b1011221e3dd87b5128a232433b8919120d207e05c89fe8ff302e425547f7882602e45f783730015104e014802b0825133634e84d7126213345ca82c311220f5445885490a8631dc24681268037006c00c85c28fe725745c647e782de062a336c69f0cda2e523d2c8191052) (q (ReplayFast.packedGroup 6 0x27ac03bc8450fbe251c29c8808807300fc014802d1332003402080771882211403d8863128e192421880d509fe00e409c40d59882218c5ed87c701871c7c4158031101100e60d3828d034e00e426a84a280732fbc5a9800b0072291c529407b891215e4007898904ea2cf42a08b4080ef00fc0168041001a122434e84d70ce619bc0a989e30582224427b842f0432107c1ec80c303e205ac0048363071215a40ac882b0d1e0f2201fc041001a00fc057848900ee13dc03d802f0a2e10645f780f700160544147828d01aa0674552854482a30a5460a8545096631044cc8919022e251c1f0411790620b9c0ff40f788320d742f68cf480f702bc28c80b9022d01de020800d007e02bc02c802f0a2e0eac5f7807b001627241b98077166901ee020851716a6252426a8c02807f2664006804100f63104422803f02da218c4a38649086203dc09cca6d11d224a207bc21718820164017851717de03dc4e481a9007204fa07bc4190a2e1924005815506ba2d4c3cf894909662a942e281a1039e19ec2cd8904807f01042bc800f13120b14656803e815f122434e84d70ce60b0c448841f0a1d01ee65684cc80f310c457b40598a321fda01cc1510a120dfa006c041004a010401c800d00f228bc1598267047201ec00980d7052231bc2ba805880f72eec0bd8575002901e60068039008210143538cc700f20bd417980af005e32b442280f70bb605a40fc807a81ef066409c407b883a145c309820d061a2a942a44079807201042028cc7001a01e4057884500f617142ee8c4b01ee06665a1883880f700e40068079008210144228cc700f615a417b8139989625f407b40c3851212ba03dc2070d4e27e430982b71aca14cc29e807b051901e601c8041080a331c03c85c5195a068c01785db1896030c2b4884501ef20e453688090862086c07b40c3807201042028079001a1a9c0578cad034600bc2ed8c4b14da0fe42e280c31436166c09c885f03321e3c2c3818f05190666536894502ef20e43d687f4827307f425340c3841a2a94253407980720104202800d015e00540618177033232b45f78079137e00bc0fc8741069a284400e84d5027107e620e86a703f201945528c570a920d7c0918d71003d066653e8519060505de6908d608187010420286a7177632b45f780c300f226fc017841d0c26182c1068aa50b8204e662b83a10409030e65687f7005e10740b4860a815f1a9c2ba81391312004a02cc6a704e214fc585400d8072010420280c300b200342ee8069815e218a006c0390082101402c806901861a9c00681e703c205dc4938569033105de4fc860d16622f3c5a8801906d90036020810b1662108c0bb84ff001a15a417b8a6d08263162006c04102162cc421186a7181e0032085c28f051a02cc05d8c6f1a610036016802900821a9c2f385230c26182c0ee820102161d04552850f08d20034057c8391686104a034c059007201042028c3700d21774536886305022112034c059018600e40208405186e02bc27f82bd05be07840f388630c9201a42b48cb50cfa1f1c3e287b70762164c62943b18b360d4664b89ee80d30104202886309fe005461b86a70c261834299852f0b3627cc0348b51052a32d4192c6490cfa240c4f742bd815e13fc02c80c3002a00e402084050d4e0af429984230a5614bc192802d13e62e840348007076101a6516809913be01a40718772857b02bc27f80590072010420286a7057a0c962b482f71896218c65a8c5507950bde0d3810b0b250af6309860b03ba042c0cdc7410649042e2848a0c815f016406180390082101435380af0ad2042c0f38863033617f42c9841283370d4417b410b815e15a402c802d06c2030c01c8041080a2fbc0bb8c9302160666209886282ef1a9c0bb8aa50332080430881fd051902be02c80c3002a00e40208405186e1a9c43180af03c218340b4884514da0a02057c041015e108c01484050d4e2fbc03e819b09b214f429b8069013227ca0cdc07b095602cc00f82010c1a07c40cd89d902d5042e5298797001502be353861304022a940bb40778166066a02cc0c30072010420286a7195a02bc08582bd0bee016417d8bef02ee135426c8b3100ee1cca02cc5f300ca17dc01581a306c2179407d80591a421e5c56f8b310016360c55242bd808200e4061810b195a02bc15e8423083a00bc59880b9103e0a4426c8aa518de068439b8d30857b1014353845b057a0bec5f7836f02ee184426a84d9154a0db60e58732857b1a9c01582bd01f62b7c2a584d509b22a9424686450e6e1ccc0a6836c857b02e41b7828f12460a4c30882bd154a22d463b445b80b234840b48b310c222d6c22d82108217010401c8cad015e1a9c08584b10bee0bec07d86390a9512c60858041007210140618cad015e218c17d80b901f6132c56f84b1154a07140dd82908997030c01c8041080a32b4057886302160bec2b485fd103e2a9420981a10b250a06415880908620a02258c56900821a9c308835182d2104a085c041007210140618cad015e15a408581a310c600bc2ed84128217010401c84050186042c1b78350882720ac3458c8486a301041a8841d005d0d460208cad0d4e18440b4874103360d34146417782ee12342a1434d941222d4004802f040b0d7c2ce416995222832085c039008210146568bef015e) (ReplayFast.packedGroup 6 0x2f401d800f04de027402a8061023e03fc005821702320d740178203062a239c01f43158076085c007826f013a0154030811f01fe002c08c835d005e080c164869f011902f6007826f0076027402a8061023e03fc00582c9122a0c5400f814f041215e405e431586820e3c1c58577082a2c441e98674807715e401d411f84de017408f8a18851310c41de844681ff052c1648c3a8077123c0078315005604645bc803b00122e6a01dc48f04de0c5408c8a1900ba010c5bc800f00562cf407f810500760ec4076838f029e08d41a98335003e107c1e983d51a3a0a3c489867514da290461b8a59108a215c235843110160a2468f4315862a015403e43b180760d040db801f04120ec21dec377096a21521d8c7e7005a00a4101818b11ce0c6218acb5904de08e418a89e2873b0fcc1ff854a86e7099c527436d842207740f0828c86bf0b2434f8670869b1a74338866f063713ac561422b84722ccc03181cb003d05ce154862f05ce2a5c06787bf0e2a1c7c364822b02e62b92189c25f05ce2fb449b430d8b46169436843058b4e2bb2180cccf1a610bde3878462858b2ab43aa86ac857b288c05e42a59156254a14cc567048a0d643114289844224fa0e8c67303a219ba143c84915b620ca140c8430b9a20da046c31f011a0c6a13fc74319cd02be0578808843307f45fb421784de28a2103c3c3077a1492057c435015d08161898315168108060378d4483ff13742da82c10ce907e62a88afc83e3082c0a7818c830f004c0c341d1936a2aea0d4cabf0ce5068e02d81a28223044418241a386020aec0de829082f705ec5a0419f94f618820cdc0430966114a0bfc8730d8905ee09580dd01c2114a0b5c821106221743f2871b101d05a61358d5c82ab045c314808482a72ac4170415189ba363c3398ab10b9e115a09cc11706ae18944b1411786ae058412d807117022f5a087c81518be2bdc3e9407780ee2022085c5c7101503ee6be812a81ef0f4c21540d58e3e127a065c8b11695030e324895f0cf102ee40480af8bbe1f7a03bc845114e043a037c1a10b62164a02cc69f172900fe2bc827516a900e617a802e804b1a9c2ba8988801b01040128041001a00e401f8ad90ae6216c28b89c2807f010401c86ab001a1224214803f145e0acc133859f18260c8c11c8c6f024a035c148403f808200e43558a21001a122402c82f505e600bc28b84190a86152c2598aa5024a00fc2cd8ce3191500fe01f880880b3010401c86ab001a1224214866d00b216ec03785170a3200bc03b809b00ca18ec3d082b709aa0f742a68d7f1501026e355848908522eec4094077883e14cc15b80f10f0e007a037c03900821aac00684890cda01642dd84f717de35ec15b839d051a02e405989dd003e2dac5ab800b01ee00ba02cc039008219b4404884500b201bc27f8517005e069c478807d051a0a4c14a89df013624d43ef406f8082003401c84890d5635ec6b0403f908a331c65288630fbe13444c640398082003424480390d4e15cc212864700de00fc13f8c0f0a2e2db2037c0770a3203ec2a5403f807e01040068489007215cc3538647080a109406585170a322cf4037857302fe00bc309861503d2066a01fc041001a00e42b986a7084a00fc065851900ef1c5c0cf82fa807f01040068489007215cc3538647080a109402c80cb0a2e2cf401f806f93e6025421084d509422ca201fc57302fe00bc2ee86128073010401c803f00de01dc0578c4102b102be34e84d7057e19ca03bc041110e01dc0578b310b8600646c1836c815f13541d38c770e2e0bec0f3859880df00fc01c804102160a5415f8b310576310461b815909aa218c1d38b4b015e166c6208649128e01bc33084ff0f6a315c464800b053219ea057c3a71696354c0d2800a8107153c2c3403f8072010400684890af209ac32386850d3a211401f82df0272020c625886314da30dc3ef8929086211bc3e387c50ec61edc08e8af7193612cc27f82950956035c11c408380ee020c0f781e103d6079c0c28599029e0e9c2e1408385f6146405c87f911f22ada03bcc7d19c60bec552851901dd00fe01c8041001a12242bc826b0c8e1a7461b803f00ee15e4244826b0c8e1a7462585bb19161a144a389290f8a1edc64d898d052a12cc1c0828f1822053c05d800b0f7a0d0420f807b87460f7203bc041091215e413586470d3a30dc01f86851a52016400e84d5074e03bc68a8d3d095e13fc03d859b01ae08e414a806f928e0c9201fc4890af209ac323869d10c500e6020803905be266401f8077188201ba03bc69d09ae19cc3378891050e22ca01fc041001a00e403b813913320b7c4438c41108a045c324843101aa020c061803f1516346405786ee8187166c63e408389fe10c417d802b0bc61fe42598aa50342020c4c680af81861eea041c59b0b2501de01c82df001a01042918493015e020c64b8076822f31044348831101e1cd43fd872b0986086c390856d02c222ac2b0861f0101020e4258831101e1f9408b85df08de0a9c152871d119622e404188d88273122400782751b3e0bec016807a80df322c48c8863007f192433d87c50f6e0d4201cc041001a00e40578845188200fc0e88999086204e46258a6d0fbe251c038846f12521f1c3e287630dbe10dc03783e908c6088c43883590d6904e601c803f034e))) (q (ReplayFast.packedGroup 6 0x3427980050d3e27941ed82b90dda0b7c13884f501c20c8c10785070eb60ea440442338fbe0034279869f13ca0f6c15c86ed05be09c427a80e10646083c4f18a8314b208cc283c7c70ca613f6551868289d31734400447b851e33ac06d801e888b312c647404b902223b454f40478c5a10cc23d8a9f088a0cf4025804715f110fe51a881884c7154421f406380c613a422941e785ea0a3201ccbd903ce00e2102c263149e06dc10244f18aea121c513406780ce11bc3ef44ed862a296461a8066890b06ec109448184ce019a215cb0511822c221a5cbff09090c065ff8d8c85db139c33941d98cf2076433e42bf886614343cd426184ce1aac32341a3981e120403087751649030633984ed151902d638f85d880cf20ac130881a80bb019c02e8063016a0074563842b018208dc66b81cb002219c43198b3c8183017403180b5003a10ac593863b1679019e02e8063016a016c033800b1822053411b826719ba030431b8670818316d40ac40b5935e007c115867480cf01740318ac706860d7422889af00ce08dc66b81cb002219c4319838e80cf0d0c002826704d62c9c66e838f146215a432084030ce22a342cd8ca70a761c2c3cc826e80bb2b1c0028239047a160c2298455164e26bc278834312e20534320800b033e015601580c105d9001615f805d0d3a1a7c34d8067000a001c180805500b608e45898b270c82190c00e845503460d2c05a819f03cb00b417d405580ba231427b869b0d3a1a1402a81e483171a040c5867c89ef019c0038005001a13644518b4b151e1dbc544430180ce001415f88db007a253c589406780ba1a6c34e805500ce2314006868503cb30d442b81e5108221244e986530b96132a0f2c4b10fbd062e32985cb10a5019e180806716f613dc0c5805d16f61a6c0f285bf04570f6422841e590fa018c229418b80ba1a6c34f872f00aa0afc321863f090608dc1158013027631bc2d981ad03ca062a27bc05d00ce2dec15f8b390522040431b823904562c8c1ec863505c11356228845307b221aa180c06716f6017415f801d0c6e08aa033c05d00aa0afc26c8b1500ce26bc0de889880cf0c0409d81bd081a019c589405d857e19cc26a805d09b3137400644d5857e19c433983db000a1034546801f0f4600f44b8440d80320394589405d857e19c433983db162a07044d7801f0602039409d8b1280ab0afc1368877046e08e4006805d00aa13540de801f081a19c41ed8672881b0afc136823900aa08dc43b800d00ba135409d800b037a007c342869d0d3e296426c8029035a21f41d285910b8a103433c86810ca60c5a206c69d10ae0afc136823900ba21dc006805509aa08dc09d81bd0d3e136401481ad10fa2dec34d84b30d3a0c5452c884f0ca6103443044d9817e1dcc17d828e89ab0afc26a440d8f961df43e28739057e09b411c805d046e1a74342849901460a443b98c6f027606f40d68a05003e0f5c1e984f70a4a103441c848f09b113de2348a8309b3003c5bb44d5981a2ce2268c50313f9047e08f80fe853721f433a40f3853603ca08fc893023d13364c9856489972c242868a7e898710e4329850d12ed12c603885e116ce23920aac573072102160aa862501090c4e10d831287a314141e844a38aea234209cc16104a6086c0388139094325045ba445b8912116a24dc62f05ce094410d809c8927143456b445b8ae62a1a1e4c4e708a50f165dd86ab0ee2099c3234391890e003c4f1827502f600ac0148b3d0c1228945e6433b8a461f942398c39079108a607384fa824f26e422a40d39776049453e8303005624b2068c7c70d0502f659e802b14aa150c2a580e1024d01461fe8390802f1aac244842880031edc465864d08662bd432f8445037203441e286cd0d7a005c374873f0f2a0cec0008051045202f406987668003000419f433b919610cc22283c50c9a1ce419d85ab017a014401a80330ece160424d40bd919611141e289b7017a1aca1f3c64d000200cc24d829d07ce0e7a21bc6490b961a4c2b58471083a14143128976885f0f64467441f820e027a20ecb4f11e910661eb84f8882b11fc55a43d188e60f421f9c607146d0f261e487e487d3186c25643e380e21f7a1eac8290fba2fc440c43c9879220c21e8c3c3171d0f2662785e111fe0f0e3e3871f0ec60ec21dec7c70e3e0f021d8c9e7126d0e2e2868a9886ef0a4414681010e2d0cd616f828d08690c5e1738826862b10c44de42c18d6e343c36142bd92462e7c14742a98a2e10642a140d591fe0b9c06a87c68407206c40487df0a5a1f343648203105509be43c8cfb0cf5087e403882905ce127a10bc6510ca62142102ccd7003d080e5258856830701c42398b00823f19cc2da89ac8233211442784b510ad042e1bb885510ba12d442540ff8ce219bc16089ac81a715542d540bd843e16ac2ab8766813b0aa4393408d90ee2cfc0fe80d28077123c01d403f84de003c15e818a807700ec137800f122a047c07f803f0af22cf41c7862107a207c400f403f8af200ec10b800f04de027402a8915023e018401f80ff023202f40058335008200bc1018353021a010c59e80ed0316100c0a7823511ce26440f28c37003e02341ea86850b2a296442b884508d60f8c08540ff805a00ec10b811904de003c2bc89e3040a0c5c60887e6817b052c0c1802e807f) (q (ReplayFast.packedGroup 6 0x1b203ec0490126278c6538c3500aa2eac36f86e30f8e1c3c036c10f05d2330c689405584d608e201cc315123e296453680e501c2036c0fe84b30672062448e837908360df400380090c8e103401c805501260c24276403980920c7c56c8039186a0a445d58ca7022a1c1c0b1405594da012413b809900da01f40828b29175610d465380b50dc61f1c38786830ba61292020c69b0cde19c40738041003a22c40d584eb09c213bc1e9860b03c602bc1af80050e2209ac323846900aa03ec097802b011e1794489823a80ab001434d866f09c229742758a5906be10d42e286830f8e1d8c3ad826b000a0d7c33784ef0092138418a84eb14b222c433880e709661184492845f00da0d4c3b68055008624cc53588330466209202ac1e30476244c0a5817d0bca002c04b8054815f1a6c30585c514b202bc4f2820f14ba20243fa881b04a60584174878114ad02be073871101260b4a020c69b0cde19c4073801f1586233c44881bf0392071421a86150c1a286c2e2804109ae109452e80af01f202d43e38683030f143442740f9804a061a057c0f902de179400488cc80831a6c30685c5086a196402084f514b2120c323824f14ba1a0c3e3871f032205540574191975622743fa40418d3635a40204163809220546308026822b01243ec87e10a9e1c1a07cc1ed03be1832053c3db03fa11ea052c12509161532045c3df081d019e1fc827c809330dc4cc804900ce1a741684067908a0d9c415831b1072266461b80051036019c42b8699001a213c08c8a5909a21f1c3e5871f0ec61df404587df091e14d42bc800f08d60e2c4ed87fc811711e419f4049986e012434e808a8093019c1b3882b0d1e0c6c41c89990bce022c244815904d60122045c84510ae019c2f38919133230dc002881b10be0d9c41580f90f8a1e340c887390f8e25143e684350d1e186c30b800d109e296408c839705ee04540c984990d9a0e6c1cc808b0106029c05286d90bd2058c0ed4367933230dc1b382078d3e0b243bb820715190d9e4cc8c370d3e099c03385e7162d0c6e4cc8c3700ce179c18d868506ce20ac133868d10ae2ae458b436786361a3c033431b908a11b4033800d0986213a168c2d1063603021aac69d13110cae2808a8485ef186c30b84b50a062544367849681f31a3c4bc406790c2211461b899901f21a6c17b8857065615cc52c80670d961f7a033c005103603e4427861b0c2e01fc0c180670ec60d543e3897d1285065616488e30bfe065411c43558b5a0d7a19fc617105610d434886f886570cac41c82f710ae30dc4cc800510361a6c30d86170c7a23cc24885fb05d21e2c1af869110550cae42282f710ae20e423b8c371332001440d80f90c36186430b8a5905d236643c587650d2222ac4158b0b02ed0bde61b86a11331064630c86170b4206442c3408b872e18642af861b0c2e126424b8193014e02a41f2839b0b0e168404542e587fe147a14ec26d0c09085618e832303c2084a103c26704f507ce17b86e283cb09f41fc8592831700ac0f2412d896e215a089c3d708a9043602f80e708a50356448869b09de0faa049c00d09e607cc34d8685031600142598a59062a035461a810d01262094421896b0fb1024e52c811310ae18c413c812d0f8e1f2c3ad87630efa24f44db89a908be1f8c3ea80eb040e0d9c04985f914e104b658282e709d1043640187d1100e12c43ff40d5801a0c5427981f314b21a6c342818b000a12cc06a8803101a201c40287ff08d6243c3e387cb0ec61df42308acb0a4e01b4569880081ab043400684f303e61a6c342818b0966035442b857d062a2964283410185220a3408082fa81ef03dc59e40d584ea296441288411092094432b821b0752124c06a8579001e123c0ad806d013e04b410a423f8b962c72086c275001a0c5427981f314b219a434d818b000a12cc08688251086210442488470ca6243c3e287cb0e721df424b8acb072a20cc59a8ac10af2003c0ab40938ca611ac3ac86310f8e1f143e5875b0ec61ce43be89a9136e03ac14e84970816024a086c00d109e0034259818b03e61a14279869b062a215c52c82e50ec21de43e2846b08c2149c036810d13ae243c11f882e85cb062c4158279001a12cc0f98685062a215c52c8653119611ac26289b70c6226a439c821b0ece0a7424b832b076e024c3bd871f0ec60b9422f80ab067e0d543a540938126149405583df0e9507ce42b8509031607cc1da84b3001a13cc00284e9001a13cc002851509621f4228ac4b311361f7a274c7ff11361f521dac509001a12cc2798005031607cc18a827913c62a0c415884f0d22194c48787c70f8a1f2c3e687150ec61ce43be86c9053a125c59085250a4e0ed4274865305ce18c410d825101aa06d454e8a628a1300342798005031607cc18a8803104a210c420850913c634343b187c7121d142610d8c3512e61f62283c21b0c6229c4428882d10ca1a6410d890f0ca60cba19fc7390c621d9c14e832b01561bd439e833e82272014413884d02261f6a1d4c8331082210c18a8a8315ce25944924233908612cc4f187d9186a0c544b541f3801a29620c5c00d09e60014259884504e20ae44f2869f07b61bb427a82df01c20c8c0f9820f046620144268a5910a61a342e5818b0f921e74363883513c6226c3ed423390ae003452c88450466) (ReplayFast.packedGroup 6 0x105450584d30ee2308a03dc08700b609ac40482750fbe09c4645808900e21cb4415405b801a0544043805b180a04ac42b85bb028a322c087807b0906191c3578131096604bc32f413188a2114c1a38c23068621ac01e87710016082400780ed8292063203dc0871579016e043800d02a204c4608805b0c8e121c241807a80b704c4043800d02a2016c357407b802616ec076814f17fe058c54784570b12002c00f83a300f628ec2168c570fd212a20b1c44d0471016e60886350472081402d84db11ae002a0a8c131001a11fc20a8a0b09a6191c4a68c23007a054466b8c110f7a0d140054151801a282c2698c23010e1aac20a847f0b7605146458c050ee2218c0a884a709fe055e4a38c9706490546553899d07de003c1fa41458d0a311c620847f141609c403286468263021c2dd800d026211fc5058065028a1a1462082710c8d05160438863010e16ec00681311416019420a84d3129a308c05c803d028a0a8413582351aba2cc46008347068a145c009800b121600ba0a2c00d026211fc04385bb1416019420a84d3021e322c14a804318460f140718c0510121dc41bf82dd0cc2086c13a81c50f761b0c0c6894504a2003c33b4131852a021c645810f10ae311c0958131180a1984097c7b5119204ba098c12b010e311c42b8295191629b4006810f04d6218442f897d05f210dc3e288390f6e1e3424185790cca161432384b3072a1abc1598cba825f1414222412b810e218a044c33b10b9021e006808905c2021c31a899e8197038c0e4823505a50226043899f129a18d42c1408790be00e443080cb0c6a032c34e868509ba016427b8039021e11442c18c23016602e43b8812b010e05644eb8aa7094e13fc64787c7128a1722043c58309ee13742288c230ee2021c04480cb0d3a02e402c80b302562d0208ac5790fe9043e328885e8197136400681530ce6121c44880cb02a104160f5816c81f709740b940f985d21752072c8850fbd038654f884e81bf16a41558ae081b734443f04097809221243f786c1108d023e1998ba70ffd00e601c808e812714343f84039807223544224083901201f63fa883902721f7a01cc083012600e42ba85690882012404780db012e101455c8bab14da01f43c1897d1a8d025e06d809314b2025a06dc039011e1a6c13382c9032a19c2047c08f000a024c01c85751036213c41585350e3e1f1c48786a110ad023e0498187011d020e049808281ab18a43128439106a1fc408b87da80fb29b403e8766812f023c40488a7007215d43fa825302c2025c12280af85be0ba4336881a812f00e42b485750fea0584129809710ae024c427857310721c8c3878392812f101455c881b10be0ba452b88ad06d5023e01c85731072025c0478093007215d434d87f5103620ac427853506ae1c8c6d3870f14da0e4c5b484e710ad025e42280390ae620e434d809707d612cc01c8573080a2a0c02485750ad2202445387f51056366c12983570ec21d943b4880b11961c4c3a288ab0e4a013c1df814502ee2b243684097807215cc2ba8845107211b43fa881b1056366c4a089a081271a6c6b4800c811f1a6c06a8920810710e4427406d8ec2060a020c2e9113d00ae01580290bc900e6036804111c61a6c01c867301be266c16688f307d616b46538435010635a4229848308fe066462a808e81072eac5368435194e012400683150dbe1d9c3e38783011e10840bb406d808216b434d803907d6329c4798bab0b7219cc4cd806d009229b400683150dbe1f1c47182cd086a020c1aa808e810701042d6869b00720fac65388f3175616e4339899b00da0124536800d062a18ac38c88e3059a0a5403b406d88a6120c22b863d090e004c58f800902ad00e601c804111c603942dc89af112a16b448f81fd00da083c049843500fa0c54024805514da025a036c0410b5a16e448f889514b226bc18a80390c0217d447180e501b607f42db869b00da08e459382670c7a08440168b3d015d01b65368a59062a0124453808300fa01b45418c5a810729b428d8a59062a0124594836d0ee60a4418582f5035a191c017800908d20ecc2008353042e24fa03ec131103a196c42840398082238c07285b9135e22542d6891f03fa16dc52c8315007201f4206829d047201540578009002218f41a78ac480fb1a6c01c86130b8a01042dc89af112a16b448f88e301ca038406d81fd0b6e166c03e831514da012404185e503de07a43b9831f066a329c04bcbab01f101f618a8a5914da012434d809300fa329c5d58a830dbe1b8c3e3870f0d060ba46cb4039808216e44d78895062a16b448f8a5914da012447180e501c2036c0fe85b70b361a6c01c8097084e00b405780830126329c5d58c5d035e1b7c18f83350f8e023a041c31514da0124041832301f5020e18a8a5914da0124041827301f7062c5948ca7175610d407cca5f011d020e13b885f063e0b7c62e8291031e19442e986830f22020a057ca83000a0a742408238812f01042dc89af112a0c542d6891f14b229b447180e501b607f434d841b00fa025c206829d04720024008863d06c60e3a04bc31514b20124036828f0ee60b7c01782f5042e29b4474808f94b21a0c2e9882d10b2243c428406d94da01246538bab0dbe1b8c31587c70e1e1c940368ad9086a1e94341867d0d2232c2036cca7186a)))) (q (q (ReplayFast.packedGroup 6 0xa0c22a809115890a0e3538573017a1224323842506860d1c141845b0122025420a8bd50a960a9415fc02d00521482152cc19073a0ebc4fd85e50bea06ec2cb428394f600b41fe8c18817b109435385730912004405e41d1884a1a9c141836f0c2906a6273869d02a225640d481d08547139c34e895905da0d341ec8ac285331d5c3af8b0883f7010c0fd428780e211d421541f583ea1dcc25584af07ee00ba0fac0b9114901ee2b8807a83e70d5c23a8a4c835f0d5c4114173852a0a7c146881a82c7217c5cb886082bb12ec34a870282ab211c419856b050d04e6129825b0fa104d6536897d1072107442b404d8d4e11fc3234047809a24ac02386a710ae00d41e8882a808f24ac023883900fe00d4415859b026a0f4442b41358ae6109424486150c8e04765e480bc800312ec00040c38b8a030a08bc0651415011e1b28035105629b41ab8047109e251c08b87c7128a2f5c3fa812f10ae0f440264117806a20ac345800d021e2e3c33e885709fe282c2698aa7094d011e01a882b008e1fd4042804c808f011c42b843906ae043c49580250fbe258c3b187c7006a20ac4a3868b1605011e1ab810f006a20ac23886970a0a175c3b187c711fd00d608b8839006a04741ab848700261f7c2348047101204d4495813913ea1fd40ad84a2823b24ac58587f5022e20e402388090272013208bc0471012197401a81351256043c08b8ad909061f7c58587f5035e01c40b08b750e3e334a023c0351256099c023883909062bc2023c92b006a0d9407287df08ea04d40878117008e1d8c66940e584d215d40c94047925600d409a859b124a011c21c87df109e09a4243806510d9011e1ab8135149900d60728839008e215c4228477006a099c006884f086612ec09a810f022e29b41518d9881cb011c01a8267108a00344278433097604d4495810f022e29b456c87df186604745a3403590122114006884f086612ec09a8117008e215c42f80351396225c07241358a0a011c42b4117808e31a2066c00d025e0512026c0350fbd011e42f864b125629b401a87df019a0124422800d109e0c5425d80471012013445386d70eae2a7c225846919320ce4585842500222b12023c0cd001a0c544278845009200d43ef8a6d1256217c2d2864b04ce2c3441c835708de12ec038896303e61d8411188cb008d033601a87df14da24ac23f8b0b0fea0584066826704c22c342b480711072045c23a83570c521b12066c035125611fc58580110fea1f7c354859b101204e441c8573084a116c04d83fd0c1500d603f892b0bce00d409a8b0b004a09d4184882b10ae03343428049108a0034618884f121e1f142358000826b1fd40aa816104e609b4404882b128e05ca01aca6d10be168c2d2864b08d21234243848f10ae30c40248845001a20e4282843106ae213c16082cd10161d843b2803511961ce44558883092e058c2bf81350acd0556066800d109e29b4422892b12fa055456c883903320afa0aac97d0fea19740b080cd108a003442784bb14da06bc024885f1056251c3458ae307c21f1c3e282ad0e3e251414c830c819b24ac24380cd0d4e009412186470ad2104a066c92b12fa121c03f885f0b4a192c42b8c3d0d121dac3e387cb0f9a1c7c3b189450efa1b240ae8b0b02aa251c41c878b08e20d5c5b0861b03fa2384427807502ce0a9406680c282bb1974536885f125606bc3fa817702c22bc4470882b128e0d6c1ac8ae502ba092c11286b500ea1ae4438830d03ea0c1a152c7df1256166c2598c31090e11442298b3f00ca010c40482690537126c41541af858a218c152829b049e322c0878ad9002a20e4536819903262114006884f097606bc169c48d01a506be0068a83059a088440d82b30822232c0d742cd95060c5402486e30e1e0b02162c7f504a62022160ca591b350a963fa825710550a8e08e876085371fd412d87de851315b444e862712a509de25a832a8103172c2b6868f010109a62438b7e848711fc5858ad9002a034a0c6c5e1120211cc28283c282a31a74273847f08a219cc217866e8197121c0ca8275010e054426e82e10b0632ec43e80cb05a601940e2818d001e2a9a11ac131001908ce313855d0491020612e821b05ce058444e80810e42187c15240ab81c621f2011c4330c9a126424b83e70156008c1cf40019196000454f409d8c5e027210bc6890fe505ce128817284232b641c8418980720622103c441051107f62828b9082ab00940aa41ed8c5a0b12020c221008107ae3168304817f18bc4e740578bd6021a005c057001500f601e800a800f001c05f41e988c2249403887d683c7263c3ea825b0fd5077e2b685f083b71e9c672408f9902346c10d8435011e1f1c160871f19c906be313846d06ae10cc3b0878308c6090c2b141ab8a1a0c44582419580be137c22940d384e60494181841f01a5064e00a80a083232a9c3d88b1f0b2106261038b1682fb0acc370859f18260c8a0b7c16f102d05ce5f684c082c7126424b80c5065222020a8c487010e13742c1805f053505265ff845108a6308c1a3886a825f016c2ba800d08fe1a9c323800d04ea09ac09741458aea09c458586a9041e120c278802d054504c6135848700c22cfc13486fb0475016e00680870b76016c2b48579166d01ee5368919083a20e202dc00d00b609d4135807b025f) (q (ReplayFast.packedGroup 6 0xba41ab81fc81df00340ea801d074e2f940778961039228cc1fd83d91176115c43a803c83ab358417982f5005e36b41d58d168373141400684b309b606e4484881b17b6358416f86810cfa192439541b98f961df445e41b3836200342288191154e345a0d8c00d0072021c26e80330c6a0b845538961095e16d426a405d80ba120c1678ac3135e237202ec48300b902b616184d90159065e0ff801e828b05145858271041e177424184f08237115c2298483154d00260048b1e8133026446341078202322414640fb804a2b64048409f87fe148204cc48d002a034c01c85c50236027c04c80fa8207134c00640fb80721a9c2a384b301a32024453882b0fea03ec4314099891a0054069811b09fe1464084810702062f7404c82bd01a1063e3e3871f0a69027e08d86a7091a09b4607809f0bee041c2a5418985661e820b3c1dd090903ce0ec89b101e50576179828d03ba0c620a7c3870a95051e19181c704290476323811d0c25050e3268689096e27543318497093206e41dd80c7154100a6006847f0d3a00a204dc6a7001a134c20a847f084a108415480dd0136143a099c2c90ce104c62bb8b3a821b26dc039829881ff206c43c87c70f8a1c7c01081da814f1a9415c80ff014e19ca07ac061170e053c5ea40ed859228e2060c69d0181031648681a1052102fe23e88de815b02cc0fa4067964a007c1a38958801715e413a8195001e002c076801e808b09d40308877167e04c422a810d083100de58580390262065400582d5141a007c1058d5a806706244cf4021806e02b423f8713053e18bc10e8021045a010c55a87290f6e193c229845509660ba433383710b36011c0c781e4804300dc05f86ab015a008423f87290f6e193c14f862f044e093c32382e906e221840c786870f5e2e1464d84b30b36165c2c98959022e019a010c021105600dc056847f0e521c4c327829f0c5e08745858243026e22fc1168043156a0114427826303660ba41b887130c5e11fc5858243026e08b401980c50286010c3db84490d7212f438486670b4603d40ea81d7048a1c7c3e3868308fe2ad40c340458e260a7c317821d026e08b445f87290c9e1f3c3f882e9008a098c1b881b102661ac209bc22702721b6a01bc8570f6e18bc327829f0d12198c5c283c7140e00dc2f38729043a011c2be8aa105d21bca064c255077a28d201bc8570f6e18bc327829f0cba311c33184c904f21ee439488611546280455584c70de21c1414f82791a0a06cc17487c7006e0dc438f8bc502ca059c0cb40ad801a02b205fc021105502b6427884500421edc14f8af50d0e1a24430829f043a215c41587130c5e1bfc3ef827315b2009400a87f505d6094c4f440218042179c3db8a970e520b8c20480c9116e0f1c317821d0d161bcc36a87930b5615f402340218f6e2a5c39482e30812032445b83c706e218bc10e868b0de61c4c327829f03f600cc36a86d10d9a1c0438686e70de2218405f899504be014c0ae8443015a008409b8766817f04cc0a38a9701920b8c3458861017e29cc07a87310042174446480ad092a19fa0fdc62f045a08c412e81330a1503de00e801909f500fe2bc800f007e00b407b41f18aea04c400981f083db02e445041eb85e6341c1d38d60839312e428f84a68313062460583688313362433740df89a6207a06bc1c901c6007a045c00d0116296408580a918820b04024882b10ae21844318207031a0ad402187df052a09b411c40c3830e01e43ef408b8a4602a462082c106ca00344158845018621842e586790f8a1f243db87390f3a218c0248b5f03d6213c3fa8c91062a12ec2b680df0bde022c24b40c3801a061a054c04904ce030c3558283001a062418a80d70582211440d818710c2218c11085690d0e28d43e387c5128a1edc39c884f03da12ec24c85cb139a098c05486b281870a94422885708d6003408582c1042e311c52c831504ce01240fd87df10c20b1c103804319e208ec14a8c6f10c6030c4474207908a215c2358a59188e0b143e041fb94b2215c623893b0ec21d8c46587c7040e346c1c181fa858b042c18a87c70eb601242238844858300345ee42a584ce1a7c0c4421794b2012464588570216085c4314283891209820f3c7e317e220ba0f2c1e50b2d03ae3e5877d0f8e1d8c3ad89a908d6102c07589b70bf20cba0efcaa90d0a29d40a941d180c221dc22a8347166105f6136800d0696018447b887682a730e401c8cdc81af12241338a2f0b3e0acc0be8c6f19e20a440f3812501ae2c8c01784d3055104865dd8273024a0c8418e82db038a007c07380e30a9a0bac1c38014817b291c2f1402982a60032003c59b0b76170c00c81cb0382073411e80bd051a0ddc080829119121dfc014803d0b1a001a05ec7df1882206c020882b0e421e7443081df0fe902562448b3c812315cc353842503a2024400e83d90e2102460e88091017a12242b986a70c8e0484210809508b60cc41a7412183a2024424485730d4e02f42128039001a08a427d81210a9600643888bdd069e1d041418009148600b450e818b06dd0a0e27f85210052283c60c85c501a107461a486a7084a12242b98647017a2b1404a854b07f613fc2a68091007200345ee8521005204240818c190b8a179406881d10b5e2ca2068c435016a0342048c0bd091215cc3538647084a) (ReplayFast.packedGroup 6 0x4145248ca919820d0c656819905e63212014c00d0012282c081800b184611fc20a8117078a04bc014809103323212014c00b001204bc0ac400b801a002420a80431416040c0148019006e010460288090436002c4b0802d154e206c00b882b04a2360414b891a8017002400c81031a2a003423f8a0b00520f642e181cd0016178c2c581ef180632ea005c009003200a40068a0b07b2170c0e381cd0b3600dc0208809082a010c23f810303221ec400b800b0ee2234c0fa84ff011d0106006847f1416018c135804107b2287c597404184d6003423f80630032040c68a84150052045c0d2896104c232e41d3814b18222ccc05e82d8806f002400c81031a2a003423f8a0b082a00a401b80630542001c0d2896119720e9c00f814d017a2a52003c3d9003e07340e58237049e18dc13380070806143a01bc0090032040c68a800d141610540148c051012057c40d80df005e069c617802d07b2007c0e680c5180616340f787aa805b040c68a800d01be00bc0d38019082a00a40d2896118fa27b40f58593074e0af406b80bd00790066006847f003200942ba804d013609ac2884019801a11fc5058019032a03ec04c8c208033003450581031a2a29ec23f801108b6144455380630972231c5224009801200b400c817d006d00fe0c68856806f215c020882a803300b40068009090600dc00c803f00ae00e426e858300a2032c3b884ab09fe080a02bc03f005a002402b88570d5e20ac4f1804080af0034004802d007e20242bc8211011220ac02083130fb901060c687de807f00b4006803f09661374068403f805a00340048483006e00642298043007e0104028881b086a195463f818f1035014600680ad032d0106404829b10c500fe00680090906114c0168019007232f440d81d5118e02e45e882bc805b00340048483006e006402b802d007e32f440d82b70082114c07781f50ee215cc1344041803200340048483006e00b402b803f197a206c15b81ed18060bcc01783ab05be30142598bff1b5e33a42e2859b120e218a01fc02d001a002424180370032051440488570a0a01045ff8209007e1f7c03880c910360adc0f68c0305be0bcc2ef802f0e3e36bc3e385c50d01010602b800d001200640a288570a0a120c01688090af2114422980ef19e6206c6408d1b07560ba43e387c5033e1c7c010800f19c900b60068009090600dc102802c806f136c46e402d80ae0034004848304ce2bc442b817d0fbe006401b881b10c6320401687c70e3e010412d87f4806f0034241826715e2015c1598a2f01de33c46378bff089e0a440e5814d191a32a2016c50518fe346c3b582df145e171463785bc80330034004848300b6006402f8009003205f4006812b008e120c0a4810f005a12cc01b826b02d2335c14a86650f6a23244be826e806f011c0f180a10f8e1f1438f87b70cbe20ac3ef807117e500b6006848302920074228845318460d0c4a6803d166206740a6810680330034004812b00b615cc2418149010e043c602801904222b640ef881b005a0144259803708a101466028047019a197a016c573001a120c016841b031605b41b7892300a20e241a18ca9033a2edc524405188360d741fe8ca90c1e072c52440198012016c2b9800d0906052400c801d010e01ec10686a91616004465e881b056e07b409480f1005e106c028861280f7021c0068009180a04ac023810f090601ec066c7b51192028661e83ca80f7197c33084b3052a349c0d9845280bf099c578405b8256043c043800d0012215c2828c8f0f8a1edc3e387150b76322c02d89190906052400e805f180a202468481571786198410d82b70966114422981f500ca0d0c0218771007a09cc0ce864702e60c3c0e7814103ee08ba02fc10f010e00342828c8f0f8e1d8c6458483029200740be87df031a11cc41583e904ce06dc5e18239046e12cc0a68451068632e201bc99d0391002600681b100f6033400485db06c2017c00e85b1084e00dc0e48ce90b2e33dc40d8913027a06fc0dd80ff002a32f4050823d05ae1e5c65c40ff8aea185431b8184806f017c03d80cd0012231c2e281b10b1e00dc05c829305220b7c0848295057612ac60284b307c2218a01bc0cd0012163c55383ad00f6176c02f801d084e16c42ee85c50362003440d82e910f21f143db80ff08a21154259811b180a32f40a280371a5605aa08dc00d1972053409f816d04d607c207fc6350c7218f430a820b0386071411b8cbc80bf01ec0668009118e17140d8800d17fe12e41d38aa70b1e046c00f827f0b12017c61784ff103603fc51a8801035e1f1a004c0cd00f600340ea81d717fe076c0e484a70b220c040048a4283b7033403d81d7185600345ff81d510360ba40d886eb154e046c3e1858900be18d431c8cbd180a1afc305814509fe166c0b58cd10649075e2d8877f0b261bac0dd86110c66183a0eac00d040201bc3d48c2b016612bc0fa80e30235033642b81b110c61414087807b0362003402381350332004c1e587c70f8a1d8c3db80cd046a30141a840cd837211c406641b9904606343eb41af8ec607cc3ef40cd8fbe14140c681af1499004e2ba8b0b019a09c4107826909e2004c48841b38ee207d203dc1b110ae06cc02d807b187d06ce0d88857107211c400681b90366121c3ef818d00e220ac077881b1902))) (q (q (ReplayFast.packedGroup 6 0x21140058018803b0944067871f0061002e4a3882b0ca6002c003804900120074012802b1882022c431818710c208fc25d87c707e6259c15a87630b36322c14a80c3182227b4007816e805712243538573012209ac3234025803a218c0058489000e012425d80250b8a172c43086a70ae6109407d811c804b1a2c64a83e0803b00e4430801d0d3a194c0058009000e172c347867b0f8e1c54012811f018202d414a89e300ed00962e586530d1e19ec3e38315009229b4454401d8d3a00e43298009000e0c54024800505a2206c48c8a6d044214345dc401b8ade0072005c00b0012001c18a882b05ce006c3ec884113a628544198475085625cc0bc868b0436206c42580051005006e3ef8ca10012213c03882e708561a2c347801190c200e4431400b802200944308009000e006c412884110661a3c173800a803720e4008894708da0d5c01288610b96002442786530a1a230c1c54011800e002400d8947001200e465b8011104e208c0d58824802300240088257109e2c143e3871f128a22743138176803721842b885cb00560b9c00d402b862a209c3f58823104a14340b0835708da133200dc68f00221a3c2e5816104ae1e146048be30f8e1c7c4a2828880231fc43f681ab0fdd003641587f501022022005c1ab1089001e003800b002211fc00682610ae620e4003800b0022003400d847f04c215cc2b486a7034600a600480d50fbe00761ab816100e211d412d89630d8a1da43138aea8037001c00587f5002315d4135804c801b001c353800b034600e40048091001a1fac3f887fb0fda1f3c173868b050d003600380910d4e002c0d1882b0fbe021441c400b800e00e400584b3001a009412180d0801b002c592800708fe0034585820d0022020c2b9842508b626ec1fe8094801b001c01c880910c620ac18987de8017001c23f84530086002c006824310550036003847f08a6010c005882b08fe114c3b88009000e00e4228804300160064353800d180a2c2c4048439026e00441f1801b0ed2119c1a9835708b620e200dc21b0e321c94116824707820a5416f828f10350066004884e801b13fc28681d30a8e150c41381250246108c5b9400b8072218c24d8808800f11fc004800b001a31040c3882b17b60b9c3e287b7000e202400c821b04a212cc2298043013a218a003c01b001600346208009030e2f6c3e387630e3e20ac173847f00c6001c229828b0fbe01c45f882590762092c40d847502b620e403383431972053452440078036001c005800d188200240c38bdb0f8a1edc3e3871f105612cc592844f00521f7c49b861d003a218a014c4e508fe03d4136819303a2133a00ec0091836259c4a78047031609f4674401b800e002c0068c410012061c5ed87c50f6e1f1c38f882b08fe256422a84b3164a006403087df00e22fc412c8bf310360aec4318967008e06844f681008033202454b8862800f002c0068c410012061c5ed87c70e3e11fc2cd801b0032072c0e68007096600a422a801d105601841c081e30fbe218c0388bf312cd00a62cd8009030e113c10c801c800f11fc006801b003207340e5859b0012061c0058451003a0a2c1c08006803b3104602815710c50066592822b003d003623f83c90d3a0a8c273866f0ce602ac0d4400b801609c43fa800b02a2099c404824f04e61f7c0388ca5043600240b082490e3e1f1c427823f10c1002e006800902a2061c0058a6d123211fc35586470ad22f7464787c7128a006400b8d468033002c0a8847f0d56191c2b4800917ba061c4e2400b801600360a88ca48017002c0b8847f0d56191c0a880090af602fc00c87ab109e0e54551815108720584004818702e215ec2b48bdd0d5611fc33c87c70f8a1c7c4a287390ac2159424b800d09661f7c228837b014900660b0818702e215ec2b48bdd0d56171405b8679013e1f1c38f89450ac2159400687df024a053c181400d80e2096c119400b8fea00240a88ca5030e2a8c23f86ab08520544323883906ae00242b4886317ba19e43e387c50e2a1d8c4a281af0f6e23d42b280f510c204940698625101206042338aab064601cc12082950dfa0c9a004c00d00121a1400e800b003200cc652401d801231a40048685001a002c01988628017021c0058862802701c412d824a80170024344800b0206215a005c0870012002c61c8c41025e0244034400b80121a14006800b08a2114c611801300ca191c13382730ee1004e006800b08a2114c4a68c23010e16ec26a8b0b039628bc3b8886304862b64016400b810e0024342800d08fe18e431e8483188e00a422b800b159a12ac257851d0a3e03f408486eb0bca0c7430580e31119002e00680090d0a021c23f86390906311c0148457090e18f44e0800b0ee2004c00e80b9056605740178323041a007c1d0841707b9007600680090d0a021c23f86390906311c014845719e631b4375802b0c15004e006848700121a14043847f0c72120c623802908ae1dc431e8013003a072c5974013801a121c0048685010e11fc2418c470c7a27040058013033211a400f83cf094e13fc09a883f190e219c3f2807108c900b60cc813480532a9c0e484b9094e0fc41728a1d0c16071c6af400b81b202cc0588a130646078417e4009801a00240818415141611fc0058c23129a00a426a81cd039607041468a0b025e) (ReplayFast.packedGroup 6 0x2f740018001188e296433c87c70ec6001c23480130022060c42b4013950630d401d808a8023001413387df00172cfc13280610226133a003c009000a2f740018001188e296433c87c70ec61f1421c8a0310c2001c0058ac700c2121c093828a80171ce43db8049021625b432f86630932125c2d485a7018e0cb41f28748800f00240018a59095900061338009000a2f740018a590bce001c56c8af108d2120c02480110026002c33c84cb0f8a01c400089d2802700440018009000a001c1338af10906042c2348ad9087221743f28071030610ac3b087630f4e1ce43e382b315dd002e008800300120014003826715e2120c085804917ba296400582950566198c43f881a80171714008800704ce2bc424184690d5233c411b80430026002c025859b026231bc2c9400b8022001c1338af109062b6421c800310861f64005806c802700d40258db88023179c008800f800631a2003c005000e0e34006c00310ad001e004800517ba000c52c8007106e003433c87c70ec607cc14080e50fb900363548267001200145ee800314b217140ba800d0ec61f1c21f867d056601bc1c182df19e20a3c18e80dd10d600f41d28a44801b20dc0f982810fba05140c940078bce10e4004800517ba000c52c80070cf21f1c3e2876317ce060c41f87d701ca01244198a830001001e3548267087200240028bdd000629642e28007107e36ec25b800b0ec21de43e28183121223ac3eb881b05be0994159831d15062b3a005c4b7001200145ee800314b21edc39c8497072a29142c883730b3601244ea40078d52099c21c8009000a2f740018a5917ce1e2c3b082df05d21ce440d887b03121b8415980a314260a3424e813b037a06b41ca8a44800b001c110881b000a229a003c009000e194c4274007807200240018a59000e054c5fa87c70016012418a86df0072000c0a9800910c229645fa87cb0efa1f1c3b1875b0aa61544024885702322114427827708d62394205893900e61cea005c039000e00240018a5902a62fd43e3871f0016001400783d50f8e1d8c01c871f000a206c00781e7128a000c0048a59001a172c0dc856b155d003e243826d05162b1c335808c801b00e4001805c8017001c4a3800310ae001c4158007001600e4004800314b2054c5fa87c70e3e186c3b18be710722024241800310c22e0c00680bb02b609d400785790a2605ea005c039000e251c004800314b2054c5fa87c700261b7c22087cd0d921c7c38a88610016201c414821f002e177c128808100e61b940da86fd12aa08bc15380528017202436f871f0e2a000c0a9800914b2002c00bc7630e3e154c2a886b300e60056126846680170e142ef8441048e01cc41586e5036a002c029822f113a1bf2009cbf50f9a1b243e5877d0f8e1c7c38a8017087210f421d884d104e0c5c4298b83093e094427185cb02ca117422c81b50016101c35986cd161e0ee41f6400b854e0442003c0390012000c52c869f015e004c003831514ce005448c86830f8e1c7c4a2886100160c5200bc4391009004e057869f007200240018a590092299c48c86830f8e1c7c4a280150026218200ac69f14ce00e43d940138092002e05d885f02c6121c13984bf107204543234007815e001c2e5865d0021001e004800314b22ee4341800714da299c42240078072218434f80090006296453687770966001c133813304f621f2003c8090f8e1d8c2e688570d1a03aa001c009000e012418a800b000600e455c810f123229b4009801700361b4c04b80151156218406d8bbb0ad200845dc895301250086001800b05be0ba4053881a8037000c01c80070016004c00b80a9114d005603f8a6d0dc61c3c06140138016000c55c8a6d021e00e43558009000e0c540248013135a0b2c33881cb038e2184076880904361b8c369870f1156055406186ab04e604946ac81468027002c0018ab914da00e448c810f0d560024003831500920164477881b17560ba40c38bb88007002400383150026000c0b88021002a00b4011880100361f42011c003004205c400a802d00f900860018171002600245ee800b0d56001c18a8049091200841398bbb024a2b64430880904361b040118387014a152c07b82bf042a084c437822906420b6c1e682850b2e217a011c00b00422b6409282730912000c0b880130d56001c18182eb1b3e277c090832102ce0a4a010c02b0006058400980090272061c40487df00e2128403c4003800e2114004884f0016000c00b87f48007004c40488390a1a086c0048bdd000e0c54024835708da17344f881f90ec2153c2a9886308da232c39c850d0976008454f833d021a013c00186bb0e9e1bdc01140138026001c0058025004e0662009c0270fea001c0058025004e0054016802b1942002418a802f03d21da4392801300521f5a009c16100e2096c009824905e20bbc3138223044a05fa017c007001600940138015005a002418a850d012620d400d87da805b0b4c00540278056001c005802500122f740138b0b1072061c23685cd0ec21d8c46587c7005e206c159802d10c500be17484fc804f00ac003800b004a00245ee8315009211a424681870fbe07a403887610ed21d8c46587250f8e218c01682b310360ba40138bc50ab61a0a016c00900aa010c070402b800e2112012c267002e2c34045400b800e)) (q (ReplayFast.packedGroup 4 0x27444b3866313460a5415582ad00162014420826d08d635bc11c400b800600140008c3900122f743e287b702160124331829510360c5439c8a590932125c05183bb051e1dcc17d80e9183e000c004800502160c5402487c5000230e45ee822500e600443b340078fbe000c000803f105500060028863000631a4004800517ba006421c800d11f6000410d800314b218bc0fc800b05fe003c009807500e600540ec823f0dba218435c8553127e001c1ab806b0fb9003600080090006296410d80190872002c0028bdd001e004c0398015047e0034430847110722b643ef40158c5e1f1c3e286df0f6e1ce413185530cbe198c24b86b905620abc1dd86d0802700040018019001e215c3178439043600240028bdd01f2206c00887670dc61b7c3e287510f762bca008c4390012000c52c80110ec21f142ac8466802310e4004800517ba000c52c87b70e72198c24c829501462bbc14787c705be1c7c3b18014801f0064001812c8017003c0008019001200145ee800314b2215c317821b087229c403884730306132c3b085cb0f6e1ce40a140078d1210e456887670dbe0bc43b087790f8a060c0794001803220240008aa3000600140008c4704ce10e40048bdd14b219e43e38763000e21745f38183107e1f9401d848f0016022a003c009000a) (ReplayFast.packedGroup 3 0x288630002000c004800b109a20a421c82e7000e0034403862f0039001e004800314b200145ee80011872002c41488ff0f8a1ce43db87c70ec61c7c4268439000e012408584f30502259c0188a930cc6126424b848f0b36201c14a80a3072a09b414e828f0ee60a4411c823705f606f409d86a31b3e007c1a08375066d002e000882b000a00245ee8b8f0f8a1edc005800d001e12dc4d18808801f00340038487000600140008c3900122f74402897b0336126a006c007090e00140018009167e2b1c030804501ce11540c9834709f1002e5c787c50f6e1f1c3ad8007000600140008c3900122f7452c80490216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1473361 : (runProg 6 (evenMask 217) (s1473361,get4 s1473361 0) p1473361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h50 h60 h114 h123
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z4070 u50 50) u91 91) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u51 := (R (R (R Z4147 u50 50) u114 114) u115 115)
  have u63 := (R (R (R Z4152 u50 50) u114 114) u127 127)
  have good : Claims4 f s1473361 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4051,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1193,Z2005,Z2901⟩,⟨Z528,Z1451,Z2262,(R u63 (R Z3236 u59 59) 63)⟩,⟨(R u71 Z726 71),Z1595,(R u43 Z2383 43),Z3495⟩,⟨Z996,Z1841,Z2706,Z3784⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4088,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 (R u27 Z1229 27) 57),Z2049,(R u57 Z2924 57)⟩,⟨Z579,Z1490,Z2306,Z3304⟩,⟨Z778,Z1638,(R (R Z2434 u107 107) u127 127),Z3577⟩,⟨Z1039,Z1880,Z2757,Z3833⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4114,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u27 Z1330 27),Z2117,(R u124 Z3096 124)⟩,⟨(R Z630 u69 69),Z1516,Z2340,Z3331⟩,⟨Z845,Z1720,Z2481,Z3652⟩,⟨(R u70 Z1093 70),(R u6 Z1921 6),(R Z2804 u114 114),Z3880⟩⟩,⟨⟨⟨Z463,(R (R Z4149 u50 50) u114 114),Z463,Z463⟩,Z1389,(R (R u43 Z2193 43) u59 59),Z3180⟩,⟨(R u70 Z674 70),(R u27 Z1535 27),Z2363,Z3390⟩,⟨(R u51 (R u27 Z907 27) 51),(R (R (R Z1797 u67 67) u107 107) u115 115),(R (R u51 Z2616 51) u59 59),Z3718⟩,⟨(R u71 Z1144 71),(R u7 Z1967 7),(R (R Z2854 u115 115) u127 127),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4056 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1200,Z2022,Z2905⟩,⟨Z556,Z1462,(R u124 Z2266 124),(R u63 Z3267 63)⟩,⟨(R u71 Z732 71),Z1616,(R u63 Z2390 63),Z3521⟩,⟨Z1001,Z1846,Z2726,Z3791⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4094,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1275,(R Z2060 u72 72),(R u57 Z2928 57)⟩,⟨Z599,Z1494,(R Z2324 u105 105),(R u124 Z3308 124)⟩,⟨(R Z787 u72 72),(R u1 Z1647 1),Z2460,Z3591⟩,⟨Z1048,Z1889,Z2768,Z3840⟩⟩,⟨⟨⟨Z431,Z4119,Z431,Z431⟩,(R (R u27 Z1346 27) u59 59),Z2141,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u6 Z642 6),Z1520,Z2345,Z3339⟩,⟨Z872,(R Z1741 u66 66),Z2485,Z3661⟩,⟨(R u70 Z1100 70),(R u70 Z1935 70),(R u63 Z2808 63),Z3884⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4163,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1415,Z2223,Z3198⟩,⟨Z686,(R u63 (R u27 Z1547 27) 63),Z2368,Z3417⟩,⟨Z925,Z1801,Z2647,Z3724⟩,⟨(R u71 Z1152 71),(R u7 Z1976 7),Z2872,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4077,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1210 u72 72),(R Z2034 u8 8),Z2909⟩,⟨Z567,(R (R Z1479 u89 89) u125 125),(R Z2271 u107 107),(R u63 Z3274 63)⟩,⟨Z755,Z1625,(R u63 Z2398 63),Z3563⟩,⟨Z1013,Z1850,(R (R Z2747 u113 113) u125 125),Z3806⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4100,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1294,(R u57 (R u43 Z2067 43) 57),(R u57 Z2956 57)⟩,⟨Z610,Z1500,(R (R Z2328 u105 105) u125 125),Z3317⟩,⟨(R u1 Z795 1),(R u65 Z1670 65),Z2468,Z3614⟩,⟨(R u6 Z1063 6),(R Z1901 u69 69),Z2783,Z3866⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4135,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u27 Z1376 27),(R (R Z2164 u105 105) u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u6 Z650 6),Z1526,Z2353,Z3375⟩,⟨(R Z892 u66 66),(R (R Z1745 u66 66) u114 114),(R u57 (R u51 Z2502 51) 57),Z3686⟩,⟨Z1110,(R u70 Z1944 70),(R u63 Z2815 63),Z4016⟩⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R u124 Z1419 124),(R u43 Z2228 43),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z695 7),(R u63 (R u27 Z1553 27) 63),Z2374,Z3441⟩,⟨Z951,Z1824,Z2666,Z3746⟩,⟨Z1158,(R u71 Z1993 71),Z2885,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4082,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1215 u72 72),Z2042,(R u57 Z2916 57)⟩,⟨Z575,Z1485,Z2299,Z3284⟩,⟨Z771,Z1634,Z2412,Z3570⟩,⟨Z1032,Z1866,(R (R Z2752 u113 113) u125 125),Z3826⟩⟩,⟨⟨⟨Z391,(R (R Z4106 u50 50) u114 114),Z391,Z391⟩,(R (R Z1318 u89 89) u122 122),(R u57 (R u43 Z2076 43) 57),(R u124 (R u123 Z3086 123) 124)⟩,⟨Z622,Z1511,Z2333,Z3321⟩,⟨(R u65 Z821 65),Z1693,Z2473,Z3620⟩,⟨(R u6 Z1077 6),(R u6 Z1914 6),Z2794,Z3875⟩⟩,⟨⟨⟨Z453,Z4142,Z453,Z453⟩,(R u27 Z1381 27),(R u43 Z2174 43),(R u57 Z3123 57)⟩,⟨(R u70 Z667 70),Z1531,Z2359,Z3382⟩,⟨(R (R Z897 u66 66) u114 114),(R u51 (R u43 Z1760 43) 51),(R u51 Z2606 51),Z3708⟩,⟨(R u7 Z1130 7),(R u70 Z1950 70),(R u63 (R u51 Z2824 51) 63),Z4021⟩⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z1428,Z2236,(R u63 (R Z3232 u59 59) 63)⟩,⟨(R u71 Z717 71),(R (R Z1583 u91 91) u127 127),Z2379,Z3469⟩,⟨Z985,Z1836,(R u124 Z2693 124),Z3759⟩,⟨Z1174,(R u71 Z2000 71),Z2892,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4052,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1194,Z2011,Z2902⟩,⟨Z551,Z1453,(R u124 Z2263 124),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u71 Z727 71),Z1609,(R u63 Z2385 63),Z3512⟩,⟨Z998,Z1842,Z2707,Z3786⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4090,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 (R u27 Z1231 27) 57),Z2051,(R u57 Z2925 57)⟩,⟨Z580,Z1491,Z2311,Z3305⟩,⟨Z781,Z1639,Z2435,Z3578⟩,⟨Z1041,Z1883,Z2761,Z3835⟩⟩,⟨⟨⟨Z421,Z4115,Z421,Z421⟩,(R u27 Z1336 27),Z2124,(R u124 Z3097 124)⟩,⟨(R u6 Z635 6),Z1517,Z2341,Z3333⟩,⟨Z847,Z1721,Z2482,Z3653⟩,⟨(R u70 Z1095 70),(R u6 Z1923 6),(R Z2805 u114 114),Z3881⟩⟩,⟨⟨⟨Z466,(R (R Z4151 u50 50) u114 114),Z466,Z466⟩,Z1412,(R (R u43 Z2194 43) u59 59),Z3181⟩,⟨(R u70 Z676 70),(R u63 Z1538 63),Z2365,Z3410⟩,⟨(R u51 Z911 51),(R (R (R Z1798 u67 67) u107 107) u115 115),(R (R u51 Z2618 51) u59 59),Z3719⟩,⟨(R u71 Z1146 71),(R u7 Z1968 7),(R (R Z2857 u115 115) u127 127),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4058,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1202,Z2025,Z2906⟩,⟨Z561,Z1468,Z2267,(R u63 Z3268 63)⟩,⟨Z735,Z1618,(R u63 Z2392 63),Z3522⟩,⟨Z1002,Z1847,Z2729,Z3792⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4095 u50 50) u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1291,(R Z2061 u72 72),(R (R u57 Z2929 57) u59 59)⟩,⟨(R Z601 u5 5),Z1496,(R (R Z2325 u105 105) u125 125),(R u124 Z3309 124)⟩,⟨(R Z789 u72 72),(R u1 Z1650 1),Z2463,Z3593⟩,⟨(R Z1051 u69 69),Z1892,(R Z2776 u50 50),Z3841⟩⟩,⟨⟨⟨Z434,Z4121,Z434,Z434⟩,(R (R u27 Z1347 27) u59 59),Z2142,(R u57 Z3110 57)⟩,⟨(R u6 Z644 6),Z1522,Z2346,Z3341⟩,⟨Z873,(R (R Z1742 u66 66) u114 114),Z2486,Z3666⟩,⟨(R u70 Z1102 70),(R u70 Z1938 70),(R u63 (R u51 Z2811 51) 63),Z3885⟩⟩,⟨⟨(R Z473 u66 66),(R u124 Z1416 124),(R u43 Z2224 43),Z3200⟩,⟨(R u7 Z688 7),(R u63 Z1549 63),Z2369,Z3434⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1803,(R u51 Z2653 51),Z3735⟩,⟨(R u71 Z1153 71),(R u7 Z1978 7),Z2880,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4078,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1212 u72 72),(R Z2035 u8 8),Z2910⟩,⟨Z569,(R (R Z1480 u89 89) u125 125),Z2276,Z3278⟩,⟨Z758,Z1626,(R u63 (R u43 Z2399 43) 63),Z3564⟩,⟨Z1022,Z1851,(R (R Z2748 u113 113) u125 125),Z3816⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4102,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1307,(R u57 Z2070 57),(R u124 (R u123 Z3083 123) 124)⟩,⟨Z616,Z1508,Z2329,Z3318⟩,⟨(R u1 Z798 1),(R u65 Z1673 65),Z2470,Z3615⟩,⟨(R u6 Z1067 6),(R Z1903 u69 69),Z2787,Z3868⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4136,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u27 Z1377 27),(R (R Z2166 u105 105) u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u6 Z651 6),Z1528,Z2356,Z3376⟩,⟨(R (R Z894 u66 66) u114 114),Z1746,(R u57 (R u51 Z2503 51) 57),Z3690⟩,⟨(R u7 Z1120 7),(R u70 Z1946 70),(R u63 (R u51 Z2817 51) 63),Z4018⟩⟩,⟨⟨(R u43 (R u27 Z490 27) 43),(R u124 Z1420 124),(R u43 Z2230 43),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z697 7),Z1562,Z2376,Z3443⟩,⟨Z952,Z1828,(R u124 Z2690 124),Z3749⟩,⟨Z1163,(R u71 Z1994 71),Z2886,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R (R Z4083 u50 50) u114 114),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 (R u27 Z1220 27) 57),Z2043,(R u57 Z2917 57)⟩,⟨Z576,Z1486,Z2301,(R u124 Z3301 124)⟩,⟨Z772,Z1635,(R (R Z2429 u107 107) u127 127),Z3572⟩,⟨Z1034,Z1869,Z2753,Z3827⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4108,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1319 u89 89) u122 122),(R u57 (R u43 Z2078 43) 57),(R u124 (R u123 Z3087 123) 124)⟩,⟨Z625,Z1512,Z2335,Z3323⟩,⟨(R u65 Z824 65),Z1695,Z2475,Z3632⟩,⟨(R u70 Z1086 70),(R u6 Z1915 6),(R Z2800 u114 114),Z3876⟩⟩,⟨⟨⟨Z457,Z4143,Z457,Z457⟩,(R u27 Z1383 27),(R u43 Z2183 43),(R u57 Z3124 57)⟩,⟨(R u70 Z668 70),Z1532,Z2360,Z3384⟩,⟨Z898,(R u51 (R u43 Z1763 43) 51),(R u51 Z2607 51),Z3710⟩,⟨Z1132,(R u70 Z1951 70),Z2835,Z4023⟩⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z1429,Z2238,(R u63 (R Z3233 u59 59) 63)⟩,⟨(R u71 Z720 71),(R (R Z1585 u91 91) u127 127),Z2380,Z3472⟩,⟨Z987,Z1837,(R (R Z2696 u114 114) u115 115),Z3760⟩,⟨Z1181,(R u71 Z2002 71),Z2896,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1196,Z2016,Z2903⟩,⟨Z552,Z1456,Z2264,Z3264⟩,⟨(R u71 Z729 71),Z1610,(R u63 (R u43 Z2388 43) 63),Z3517⟩,⟨Z999,Z1843,Z2721,Z3787⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4091,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 (R u27 Z1232 27) 57),Z2054,(R u57 Z2926 57)⟩,⟨Z590,Z1492,Z2317,Z3306⟩,⟨Z784,Z1640,Z2456,Z3579⟩,⟨Z1043,Z1884,Z2762,Z3837⟩⟩,⟨⟨⟨Z424,(R (R Z4116 u50 50) u114 114),Z424,Z424⟩,(R (R u27 Z1344 27) u59 59),Z2138,(R u124 Z3098 124)⟩,⟨(R u6 Z638 6),Z1518,Z2342,Z3335⟩,⟨Z856,Z1724,Z2483,Z3656⟩,⟨(R u70 Z1097 70),(R u6 Z1924 6),Z2806,Z3882⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4158,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1413,(R (R u43 Z2195 43) u59 59),Z3182⟩,⟨(R u70 Z677 70),(R u27 Z1540 27),Z2366,Z3412⟩,⟨(R u51 (R u27 Z913 27) 51),Z1799,(R (R u51 Z2619 51) u59 59),Z3721⟩,⟨(R u71 Z1148 71),(R u7 Z1971 7),(R (R Z2858 u115 115) u127 127),Z4030⟩⟩⟩,⟨⟨⟨⟨Z161,Z4059,Z161,Z161⟩,Z1204,Z2028,Z2907⟩,⟨Z565,(R (R Z1476 u89 89) u125 125),(R u124 Z2268 124),(R u63 Z3272 63)⟩,⟨Z739,Z1621,(R u63 (R u43 Z2394 43) 63),Z3524⟩,⟨Z1003,Z1848,Z2736,Z3803⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4097,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1292,(R Z2062 u72 72),(R u57 Z2952 57)⟩,⟨(R Z602 u5 5),Z1497,(R Z2326 u125 125),Z3310⟩,⟨(R Z790 u72 72),(R u1 Z1653 1),Z2465,Z3596⟩,⟨(R Z1053 u69 69),Z1895,Z2781,Z3854⟩⟩,⟨⟨⟨Z437,Z4132,Z437,Z437⟩,(R (R u27 Z1348 27) u59 59),Z2158,(R u57 Z3111 57)⟩,⟨(R u6 Z647 6),Z1523,Z2348,Z3372⟩,⟨Z876,(R (R Z1743 u66 66) u114 114),Z2487,Z3668⟩,⟨(R u70 Z1103 70),(R u70 Z1940 70),(R u51 Z2813 51),Z3886⟩⟩,⟨⟨Z474,(R u124 Z1417 124),(R u43 Z2225 43),Z3204⟩,⟨(R u7 Z691 7),(R u63 Z1550 63),Z2371,Z3437⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1820,(R u51 Z2654 51),Z3737⟩,⟨(R u71 Z1155 71),Z1979,Z2881,Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4079,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1213 u72 72),Z2038,Z2911⟩,⟨Z570,Z1481,Z2280,Z3279⟩,⟨(R Z760 u8 8),Z1629,(R u63 (R u43 Z2401 43) 63),Z3566⟩,⟨(R Z1025 u5 5),Z1852,(R Z2750 u125 125),Z3817⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4104,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1312,(R u57 Z2072 57),(R u124 (R u123 Z3084 123) 124)⟩,⟨Z618,Z1509,Z2330,Z3319⟩,⟨(R u1 Z806 1),(R u65 Z1679 65),Z2471,Z3616⟩,⟨(R u6 Z1069 6),(R u6 Z1909 6),Z2788,Z3873⟩⟩,⟨⟨⟨Z450,Z4138,Z450,Z450⟩,(R u27 Z1378 27),(R (R Z2167 u105 105) u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u70 Z661 70),Z1529,Z2357,Z3378⟩,⟨(R (R Z895 u66 66) u114 114),(R u43 Z1751 43),(R u57 Z2505 57),Z3696⟩,⟨(R u7 Z1122 7),(R u70 Z1947 70),(R u63 Z2821 63),Z4019⟩⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R u124 Z1421 124),(R u43 Z2232 43),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z701 7),Z1563,Z2377,Z3445⟩,⟨Z955,Z1829,(R u124 Z2691 124),Z3756⟩,⟨Z1168,(R u71 Z1997 71),Z2889,(R (R Z4041 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4085,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1223 57),Z2045,(R u57 Z2918 57)⟩,⟨Z577,Z1487,Z2302,(R u124 Z3302 124)⟩,⟨Z775,Z1636,(R (R Z2431 u107 107) u127 127),Z3574⟩,⟨Z1035,(R Z1874 u5 5),Z2755,Z3829⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4109,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1320 u89 89) u122 122),(R u57 (R u43 Z2080 43) 57),(R u124 (R u123 Z3088 123) 124)⟩,⟨(R Z627 u69 69),Z1513,Z2337,Z3327⟩,⟨(R u65 Z830 65),Z1704,Z2476,Z3635⟩,⟨(R u70 Z1089 70),(R u6 Z1918 6),(R Z2801 u114 114),Z3878⟩⟩,⟨⟨⟨Z459,Z4145,Z459,Z459⟩,Z1386,(R u43 Z2185 43),Z3158⟩,⟨(R u70 Z670 70),Z1533,Z2361,Z3385⟩,⟨(R u27 Z900 27),Z1773,(R u51 Z2610 51),Z3713⟩,⟨(R u71 Z1139 71),Z1952,Z2836,Z4024⟩⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z1430,Z2260,(R u63 (R Z3234 u59 59) 63)⟩,⟨(R u71 Z721 71),(R (R Z1586 u91 91) u127 127),Z2381,Z3488⟩,⟨Z989,Z1838,Z2700,Z3762⟩,⟨Z1190,(R u71 Z2003 71),Z2897,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1198,Z2019,Z2904⟩,⟨Z555,Z1457,(R u124 Z2265 124),(R u63 Z3266 63)⟩,⟨(R u71 Z730 71),Z1612,(R u43 Z2389 43),Z3519⟩,⟨Z1000,Z1844,Z2722,Z3789⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4093,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1269,(R Z2059 u72 72),(R u57 Z2927 57)⟩,⟨Z596,Z1493,(R (R Z2323 u105 105) u125 125),(R u124 Z3307 124)⟩,⟨(R Z786 u72 72),(R u1 Z1644 1),Z2458,Z3589⟩,⟨Z1045,Z1886,Z2767,Z3839⟩⟩,⟨⟨⟨Z425,Z4118,Z425,Z425⟩,(R (R u27 Z1345 27) u59 59),Z2140,(R u124 (R Z3104 u122 122) 124)⟩,⟨(R u6 Z641 6),Z1519,Z2343,Z3337⟩,⟨(R (R Z868 u2 2) u50 50),Z1730,Z2484,Z3658⟩,⟨(R u70 Z1099 70),(R u6 Z1925 6),(R u51 Z2807 51),Z3883⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4160,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u124 Z1414 124),(R (R u43 Z2196 43) u59 59),Z3183⟩,⟨(R u70 Z679 70),(R u63 (R u27 Z1541 27) 63),Z2367,Z3415⟩,⟨(R u51 (R u27 Z916 27) 51),Z1800,(R (R u51 Z2620 51) u59 59),Z3722⟩,⟨(R u71 Z1150 71),(R u7 Z1973 7),Z2859,Z4032⟩⟩⟩,⟨⟨⟨⟨Z187,Z4061,Z187,Z187⟩,Z1207,(R Z2033 u8 8),Z2908⟩,⟨Z566,(R (R Z1477 u89 89) u125 125),(R u124 Z2269 124),(R u63 Z3273 63)⟩,⟨Z749,Z1622,(R u63 Z2396 63),Z3543⟩,⟨Z1004,Z1849,Z2742,Z3805⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4098,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1293,(R Z2063 u72 72),(R u57 Z2953 57)⟩,⟨(R Z604 u5 5),Z1499,(R (R Z2327 u105 105) u125 125),(R Z3314 u127 127)⟩,⟨(R Z791 u72 72),(R u1 Z1656 1),Z2466,Z3613⟩,⟨(R Z1054 u69 69),(R Z1900 u69 69),Z2782,Z3861⟩⟩,⟨⟨⟨Z440,(R (R Z4133 u50 50) u114 114),Z440,Z440⟩,Z1375,Z2161,(R u57 Z3112 57)⟩,⟨(R u6 Z648 6),Z1525,Z2351,Z3373⟩,⟨Z882,(R (R Z1744 u66 66) u114 114),(R u57 (R u51 Z2499 51) 57),Z3670⟩,⟨Z1105,(R u70 Z1941 70),(R u63 Z2814 63),Z4015⟩⟩,⟨⟨(R u43 Z481 43),Z1418,(R u43 Z2227 43),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z694 7),(R u63 (R u27 Z1552 27) 63),Z2372,Z3439⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1823,(R u51 Z2657 51),Z3739⟩,⟨(R u71 Z1156 71),(R u71 Z1988 71),Z2884,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4081,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1214 u72 72),Z2040,(R u57 Z2915 57)⟩,⟨Z574,Z1482,Z2297,Z3280⟩,⟨Z769,Z1633,Z2410,Z3569⟩,⟨(R Z1027 u5 5),Z1860,(R (R Z2751 u113 113) u125 125),Z3823⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4105,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2074 57),(R u124 (R u123 Z3085 123) 124)⟩,⟨Z619,Z1510,Z2332,Z3320⟩,⟨(R u1 Z811 1),(R (R Z1687 u105 105) u113 113),Z2472,Z3619⟩,⟨(R u6 Z1073 6),(R u6 Z1912 6),Z2793,Z3874⟩⟩,⟨⟨⟨Z451,(R (R Z4140 u50 50) u114 114),Z451,Z451⟩,(R u27 Z1380 27),(R (R Z2168 u105 105) u122 122),(R u57 Z3122 57)⟩,⟨(R u70 Z664 70),Z1530,Z2358,Z3380⟩,⟨(R (R Z896 u66 66) u114 114),(R u51 (R u43 Z1754 43) 51),(R u57 Z2506 57),Z3707⟩,⟨(R u7 Z1126 7),(R u70 Z1949 70),(R u63 (R u51 Z2823 51) 63),Z4020⟩⟩,⟨⟨Z501,(R Z1422 u91 91),Z2234,(R Z3210 u122 122)⟩,⟨(R u71 Z714 71),(R (R Z1582 u91 91) u127 127),Z2378,Z3446⟩,⟨Z976,Z1832,Z2692,Z3758⟩,⟨Z1170,(R u71 Z1999 71),Z2891,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4086,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1225 57),Z2048,(R u57 Z2923 57)⟩,⟨Z578,Z1488,Z2304,(R u124 Z3303 124)⟩,⟨Z777,Z1637,(R (R Z2433 u107 107) u127 127),Z3575⟩,⟨Z1037,(R Z1875 u5 5),Z2756,Z3830⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4111,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1321 u122 122),(R u57 Z2081 57),(R u124 Z3095 124)⟩,⟨(R Z628 u69 69),Z1514,Z2339,Z3328⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1716 u2 2) u50 50),Z2479,Z3641⟩,⟨(R u70 Z1091 70),(R u6 Z1920 6),(R Z2802 u114 114),Z3879⟩⟩,⟨⟨⟨Z460,(R (R Z4148 u50 50) u114 114),Z460,Z460⟩,Z1387,(R (R u43 Z2191 43) u59 59),Z3179⟩,⟨(R u70 Z673 70),Z1534,Z2362,Z3386⟩,⟨(R u27 Z903 27),(R (R (R Z1796 u67 67) u107 107) u115 115),(R (R u51 Z2615 51) u59 59),Z3716⟩,⟨(R u71 Z1142 71),(R u7 Z1962 7),(R (R Z2853 u115 115) u127 127),(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨Z527,Z1450,(R u124 Z2261 124),(R u63 Z3235 63)⟩,⟨(R u71 Z723 71),Z1587,Z2382,Z3491⟩,⟨Z994,Z1839,Z2703,Z3763⟩,⟨Z1191,(R u71 Z2004 71),Z2898,Z4050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1473361 ok1473361)
