import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1499191) (lf 6510305365) (lf 3506535)) (node (lf 84672462880915) (lf 139100905971869) (lf 62129454243913) (lf 2064391)) (node (lf 10671579287) (lf 56630687899719) (lf 1957999) (lf 117659824472116)) (node (lf 8560118009301034123400) (lf 123709085556937) (lf 8523604031) (lf 125358687682646))) (node (node (lf 188423) (lf 66524816023577) (lf 123710025162911) (lf 12214902838)) (node (lf 30238650343447) (lf 106115691372719) (lf 136904835915945) (lf 14362484822)) (node (lf 7084274890716363292816) (lf 128106595131529) (lf 9372026984762366017742) (lf 125356540198966)) (node (lf 837765199746654370) (lf 1540282755513507910) (lf 3162371) (lf 136354475212896))) (node (node (lf 1286289) (lf 7084382990303170461848) (lf 123709958062288) (lf 2064389)) (node (lf 7969714099905612644488) (lf 35738356162593) (lf 1630363545496281130) (lf 17046839422)) (node (lf 125905692598437) (lf 120410416439491) (lf 991333) (lf 109964048269376)) (node (lf 11879702699) (lf 48934106505241) (lf 3490073) (lf 16913350762))) (node (node (lf 1695879) (lf 35738222026805) (lf 1892455) (lf 14362001415)) (node (lf 120409073868947) (lf 125907571876035) (lf 130307900350669) (lf 102265856147496)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 1144050660230742198) (lf 131954818023496)) (node (lf 132503030833321) (lf 136903762026649) (lf 3350935) (lf 132503030833321)))) (node (node (node (lf 1204359) (lf 11437260579666835849238) (lf 69825498701915) (lf 3482023)) (node (lf 117108525670547) (lf 1564735) (lf 57731273269289) (lf 10201735192)) (node (lf 14966579351) (lf 127008023044291) (lf 69826438324327) (lf 126455917625396)) (node (lf 58827831894059) (lf 8265082710607389065360) (lf 17114587327) (lf 16913186902))) (node (node (lf 1237127) (lf 101717107974297) (lf 140202699612375) (lf 14228168788)) (node (lf 6715326495144419672198) (lf 140200551866551) (lf 136904835899593) (lf 15301640209)) (node (lf 1306066984232058915) (lf 8560262142083443769480) (lf 9372022478413690945710) (lf 139650191573046)) (node (lf 11879686315) (lf 1540282755446259734) (lf 3482023) (lf 128658162139236))) (node (node (lf 1679517) (lf 1414164371881812010) (lf 1013431976446263456) (lf 10201653272)) (node (lf 1269787) (lf 106115691323553) (lf 130857723322570) (lf 102264782405656)) (node (lf 8412490009117514285188) (lf 981897982156300482) (lf 827445) (lf 123158187999296)) (node (lf 11745452199) (lf 66526426767385) (lf 3391779) (lf 139654083887216))) (node (node (lf 927837191354318982) (lf 139101174472891) (lf 13208364209916567142438) (lf 15033171975)) (node (lf 10805813403) (lf 117111747322053) (lf 139104396091621) (lf 117659019165736)) (node (lf 1384489) (lf 14966972619) (lf 991289) (lf 117661971955796)) (node (lf 8855234388183685070992) (lf 136903761928345) (lf 3457353) (lf 8855234388183685070992)))) (node (node (node (lf 1597587) (lf 31339772813337) (lf 69825364451415) (lf 3219847)) (node (lf 117110136316053) (lf 69823350956087) (lf 66527500509225) (lf 12215001142)) (node (lf 53328528793625) (lf 8486466157489704943750) (lf 132507192090799) (lf 16912908340)) (node (lf 129204361732267) (lf 119311307415701) (lf 8523817025) (lf 131956025983066))) (node (node (lf 110512261243017) (lf 136902151184565) (lf 9371954918371161129118) (lf 15301640197)) (node (lf 84628054252200188107210760) (lf 140200551833759) (lf 136905372803241) (lf 15704662122)) (node (lf 93469629776035) (lf 58829979639883) (lf 132507192074417) (lf 117660227125306)) (node (lf 11879686309) (lf 53332287348821) (lf 3195149) (lf 139653278580836))) (node (node (lf 385041) (lf 103916399583387) (lf 130307766132901) (lf 12080701492)) (node (lf 102815008792731) (lf 869299194305052832) (lf 1941613) (lf 117657945423896)) (node (lf 1368103) (lf 14027432139) (lf 2040023) (lf 131954281152576)) (node (lf 16040452263) (lf 119311441764505) (lf 3178801) (lf 16040452263))) (node (node (lf 1187977) (lf 139100906021037) (lf 128108608413863) (lf 15435874311)) (node (lf 12684894365) (lf 7822338331541218279556) (lf 139104396091565) (lf 131952670539816)) (node (lf 128105521160359) (lf 16040845519) (lf 136904835801273) (lf 126458065109076)) (node (lf 103916265447573) (lf 52232909840411) (lf 3473751) (lf 103916265447573)))) (node (node (node (lf 1220741) (lf 31339772715033) (lf 140202833862875) (lf 3441023)) (node (lf 7822230218758660702340) (lf 106115691405495) (lf 128108608659625) (lf 13422960712)) (node (lf 106113677893785) (lf 99135754527527676485861384) (lf 140203907735759) (lf 109963377180726)) (node (lf 102816082649251) (lf 118761551593620) (lf 8121098337) (lf 125359358771296))) (node (node (lf 237585) (lf 106115288604825) (lf 123710025179345) (lf 15704563818)) (node (lf 101715094446217) (lf 9371810785588751483038) (lf 8855486620552901755048) (lf 16644186232)) (node (lf 99517413499043) (lf 129206509478091) (lf 1085498367919587504) (lf 131953878499386)) (node (lf 15906218149) (lf 53332287348809) (lf 3244303) (lf 16913317990))) (node (node (lf 1433745) (lf 855787295844155546) (lf 129757943210148) (lf 13422362631)) (node (lf 120409073885339) (lf 13624713411) (lf 139104396091627) (lf 16912678936)) (node (lf 100616656707747) (lf 15906513101) (lf 2089143) (lf 116561655005256)) (node (lf 106114751783085) (lf 136904298930389) (lf 3473719) (lf 106114751783085))) (node (node (lf 1234000593027235859) (lf 139101174472885) (lf 66527500755045) (lf 16107044871)) (node (lf 10805829787) (lf 1630279) (lf 9298240007368016167084) (lf 102266661453876)) (node (lf 128104984289417) (lf 132505178595533) (lf 2072764) (lf 16913170516)) (node (lf 103366442524820) (lf 14899962010) (lf 3359079) (lf 103366442524820))))) (node (node (node (node (lf 1204357) (lf 1396149973103861798) (lf 6510305309) (lf 3539303)) (node (lf 1220629) (lf 7084401006900703232156) (lf 62129454243881) (lf 2064519)) (node (lf 12819095707) (lf 127007083520195) (lf 62129856929895) (lf 119858847760436)) (node (lf 8560118009301034107016) (lf 132505178579145) (lf 1720444884026638398) (lf 126458199326806))) (node (node (lf 319495) (lf 66524279021593) (lf 140202833862863) (lf 12483338298)) (node (lf 47830836387863) (lf 106115691372703) (lf 136905372803301) (lf 14630469649)) (node (lf 8264866511433774596240) (lf 128107668971721) (lf 9372026984762366017710) (lf 131953610063926)) (node (lf 1053937981860438178) (lf 1540282755513507862) (lf 3195139) (lf 16913268832))) (node (node (lf 1417361) (lf 9150449853405433594024) (lf 1013431976446263456) (lf 2064517)) (node (lf 7969822186296669536392) (lf 106115691421881) (lf 1630362445917274154) (lf 92369177608216)) (node (lf 125906229469349) (lf 129206509461699) (lf 991317) (lf 116561118134336)) (node (lf 11879702695) (lf 66526426882073) (lf 3522841) (lf 139653681234026))) (node (node (lf 1433759) (lf 106115557187765) (lf 1612349146718330950) (lf 14362402902)) (node (lf 837756402579759250) (lf 117111747289283) (lf 130307900350637) (lf 105564391079976)) (node (lf 8486322021408760414342) (lf 14966989007) (lf 2039929) (lf 136352864600136)) (node (lf 132504104607917) (lf 136904298930377) (lf 3547567) (lf 132504104607917)))) (node (node (node (lf 1335431) (lf 12819292327) (lf 53332690034719) (lf 3252619)) (node (lf 117110136283283) (lf 35738356244535) (lf 66528037642341) (lf 11274616849)) (node (lf 14966841503) (lf 7896134315035445444742) (lf 61030076833839) (lf 128654940913716)) (node (lf 58827831861283) (lf 8855378520966094717072) (lf 140203706269886) (lf 139652339056726))) (node (node (lf 1368199) (lf 136901614297269) (lf 140202699612367) (lf 14362386518)) (node (lf 7896026205551489900678) (lf 140200551866543) (lf 136904835899561) (lf 15302008932)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 1974385) (lf 105565599039546)) (node (lf 11611234469) (lf 122610110881943) (lf 3514795) (lf 131956697071716))) (node (node (lf 1679533) (lf 1414164371881811994) (lf 123709555343520) (lf 11274616839)) (node (lf 50031738724379) (lf 7121298999747529801888) (lf 130857723322538) (lf 105563317338136)) (node (lf 8412526037914533249156) (lf 1053955576194228418) (lf 696373) (lf 125357211287616)) (node (lf 12819226795) (lf 123709622509781) (lf 3408169) (lf 16913465464))) (node (node (lf 139273) (lf 103916399665325) (lf 1612349146650951718) (lf 15033491552)) (node (lf 10537361557) (lf 125907840344261) (lf 132507057823949) (lf 123156577386536)) (node (lf 89464347826474012186542088) (lf 16040714443) (lf 16712016089) (lf 119860995244116)) (node (lf 8855301943827497287824) (lf 8265118743802991411352) (lf 3490121) (lf 8855301943827497287824)))) (node (node (node (lf 1597603) (lf 35737953558569) (lf 52232909938719) (lf 3416479)) (node (lf 117110136348821) (lf 34638576148527) (lf 132506789404901) (lf 12885426193)) (node (lf 106113677910169) (lf 1646665) (lf 140203907735783) (lf 139650057355316)) (node (lf 102815948431523) (lf 14497259716) (lf 8523751521) (lf 136354072559706))) (node (node (lf 6198790635083801870468) (lf 101716973658265) (lf 9371954918370892693662) (lf 15301910628)) (node (lf 84628054252200188107194376) (lf 7084410014100092207262) (lf 132506789159081) (lf 16107044881)) (node (lf 24741763391523) (lf 58829979607107) (lf 132507191877809) (lf 123157785346106)) (node (lf 12685025453) (lf 48934106603593) (lf 3326221) (lf 128658296356966))) (node (node (lf 647185) (lf 105015911211163) (lf 128108474179749) (lf 12214919222)) (node (lf 120407194837147) (lf 869299194036617376) (lf 62129722712109) (lf 125354526933016)) (node (lf 30239321546787) (lf 13758980293) (lf 2039991) (lf 136352327729216)) (node (lf 16040583343) (lf 136904298930391) (lf 3359031) (lf 16040583343))) (node (node (lf 1319057) (lf 139100906021021) (lf 1071984270166769830) (lf 15436144742)) (node (lf 12684861589) (lf 8412634141899923931268) (lf 139104127590605) (lf 16912810024)) (node (lf 128104447402121) (lf 8781650092566125297862) (lf 136904768684216) (lf 128657088397396)) (node (lf 101716973625493) (lf 122610245001371) (lf 3490135) (lf 101716973625493)))) (node (node (node (lf 1351813) (lf 66524279136297) (lf 123710025195679) (lf 10201636888)) (node (lf 7822230220957683957892) (lf 106115691405487) (lf 136905372803303) (lf 14227767313)) (node (lf 123705863938201) (lf 119311039013061) (lf 140203907735727) (lf 116560447045686)) (node (lf 129204361715875) (lf 14295793812) (lf 8121098305) (lf 126458870415456))) (node (node (lf 368657) (lf 136902151184553) (lf 123710025179297) (lf 16107217008)) (node (lf 119309428007061) (lf 9371810785588483047582) (lf 9150634525732254580904) (lf 2064401)) (node (lf 125905692565667) (lf 120410282221763) (lf 1085498367919390896) (lf 136351925076026)) (node (lf 15906349229) (lf 66526963769431) (lf 3391763) (lf 139653412798566))) (node (node (lf 1695889) (lf 103366643761306) (lf 127558718357668) (lf 13422878792)) (node (lf 102815008776339) (lf 111063963566275) (lf 132507057873101) (lf 139648178307096)) (node (lf 127004935774371) (lf 15906480325) (lf 1892567) (lf 117661166649416)) (node (lf 132503030849709) (lf 123709622493337) (lf 3506487) (lf 132503030849709))) (node (node (lf 10134659219) (lf 139101174472877) (lf 57731273498697) (lf 16107233392)) (node (lf 10805829783) (lf 47833655337027) (lf 8855504637150434525356) (lf 105565196386356)) (node (lf 8560118009301034123428) (lf 123709085573321) (lf 16980476092) (lf 139652204838996)) (node (lf 101167217803412) (lf 122060489179290) (lf 3408231) (lf 101167217803412))))) (node (node (node (node (lf 1335429) (lf 1396149973103861782) (lf 1826911) (lf 3391851)) (node (lf 99516071190675) (lf 9298010295745849426076) (lf 66527500755017) (lf 17046683655)) (node (lf 14966579355) (lf 127007486189767) (lf 69826572574827) (lf 123157382692916)) (node (lf 1400875) (lf 132506252353741) (lf 17114718431) (lf 131955757547606))) (node (node (lf 581639) (lf 106115288719541) (lf 140202833862815) (lf 12885991488)) (node (lf 47832447000599) (lf 140200686117039) (lf 132506789388489) (lf 15033171985)) (node (lf 8265006124671624773776) (lf 8560226109437932765320) (lf 8855513644349823500462) (lf 136351656640566)) (node (lf 1053944579064430763) (lf 1540279456911376406) (lf 3219847) (lf 139653010145376))) (node (node (lf 1679505) (lf 9150449853405433495704) (lf 123709958062240) (lf 17046741118)) (node (lf 7969822190145161576584) (lf 106115691389105) (lf 1630363545428901930) (lf 98966247473176)) (node (lf 125906229502117) (lf 129207314800843) (lf 991285) (lf 117660629778496)) (node (lf 12819243183) (lf 66526963769429) (lf 3408159) (lf 136355548954736))) (node (node (lf 1695903) (lf 106115557187757) (lf 1612349146718330918) (lf 14630469639)) (node (lf 981871590655615122) (lf 125907840311491) (lf 139104127639757) (lf 109962437656616)) (node (lf 8486322024707362447494) (lf 16040730831) (lf 991337) (lf 16913072200)) (node (lf 132504104607913) (lf 123709622395033) (lf 3375433) (lf 132504104607913)))) (node (node (node (lf 1597575) (lf 1515577) (lf 69825498701911) (lf 3449251)) (node (lf 99516339658901) (lf 35738356244511) (lf 57731139051561) (lf 12080021521)) (node (lf 1318945) (lf 8486466154191170060422) (lf 140203907735787) (lf 131953475846196)) (node (lf 96218878664867) (lf 8855446076609906933904) (lf 8523817073) (lf 123159932829786))) (node (node (lf 1630343) (lf 106115288703145) (lf 140202699612319) (lf 14630821978)) (node (lf 7896026205551422750854) (lf 140200551866527) (lf 128108474212521) (lf 15435874321)) (node (lf 11476967587) (lf 1663051) (lf 132507192107217) (lf 109963645616186)) (node (lf 12684992683) (lf 999917878962077846) (lf 3547567) (lf 136354743648356))) (node (node (lf 918828892453732484) (lf 105016045559979) (lf 1876069) (lf 11275395112)) (node (lf 50031738740763) (lf 869299194305118384) (lf 129758144315562) (lf 109961363914776)) (node (lf 8412526040113556504708) (lf 1679437) (lf 2089209) (lf 126456722931776)) (node (lf 16040452267) (lf 119311441764553) (lf 3457321) (lf 139654620758136))) (node (node (lf 401425) (lf 103916399665309) (lf 16040927463) (lf 15301640199)) (node (lf 12684861595) (lf 125908377215173) (lf 132507057823917) (lf 125355600674856)) (node (lf 89464347826477860678582280) (lf 14966972615) (lf 16712016057) (lf 123159530176596)) (node (lf 1482805) (lf 9150593986187843141784) (lf 3359063) (lf 1482805)))) (node (node (node (lf 873787397950718084) (lf 35737953558553) (lf 123710025195735) (lf 3383707)) (node (lf 6641530511650192507012) (lf 34638576148511) (lf 136904835916005) (lf 12886089792)) (node (lf 123705863954585) (lf 99135754527523827993837576) (lf 132507192058063) (lf 102266795671606)) (node (lf 129204227498147) (lf 118761551593620) (lf 8523751489) (lf 16913219674))) (node (node (lf 7379382255801213173892) (lf 136901614280873) (lf 9371950412022486253726) (lf 15435874309)) (node (lf 119309428007063) (lf 9371810785588751548590) (lf 136904835670185) (lf 16107315312)) (node (lf 99517145063587) (lf 113813212455107) (lf 132506789224625) (lf 125356808634426)) (node (lf 15906250925) (lf 66526426882133) (lf 3162383) (lf 131956831289446))) (node (node (lf 9961593105864873607174) (lf 104466222637226) (lf 130307497435301) (lf 12885426183)) (node (lf 102814874558611) (lf 869298094524989600) (lf 13429734148748914294828) (lf 131951596797976)) (node (lf 56628003282983) (lf 15906480331) (lf 2089191) (lf 16913006656)) (node (lf 8781505959783715651750) (lf 136903762043081) (lf 3408183) (lf 8781505959783715651750))) (node (node (lf 1450129) (lf 106115557138605) (lf 1908841) (lf 15704342535)) (node (lf 846764701413228692) (lf 8412670170696942895236) (lf 139104127590573) (lf 139649252048936)) (node (lf 101716705222821) (lf 1712209) (lf 2072812) (lf 131955623329876)) (node (lf 103915996881045) (lf 14899962058) (lf 3539287) (lf 103915996881045)))) (node (node (node (lf 1613957) (lf 66524279136281) (lf 123710025162959) (lf 11275378728)) (node (lf 1237015) (lf 106115691405471) (lf 132506789404873) (lf 14228267092)) (node (lf 123708011454621) (lf 128107132035269) (lf 140203773485263) (lf 117659958689846)) (node (lf 129205167055019) (lf 118761551593620) (lf 8120967233) (lf 128657893703776))) (node (node (lf 630801) (lf 136902151184537) (lf 123710025113761) (lf 16643981317)) (node (lf 101715631349897) (lf 9371806279240076607646) (lf 9150666052579047833768) (lf 2064529)) (node (lf 125906229436579) (lf 129206375243971) (lf 1085498367650955440) (lf 16912957498)) (node (lf 8707709976289488486564) (lf 53332287348761) (lf 3375385) (lf 131957099724906))) (node (node (lf 1302663) (lf 104466155389082) (lf 129757741613220) (lf 14227767303)) (node (lf 120407194820755) (lf 1613893) (lf 132507057873069) (lf 98967321215016)) (node (lf 127005338443943) (lf 1062963875027697860) (lf 1892535) (lf 125357748158536)) (node (lf 106114751783081) (lf 136903762026697) (lf 3522871) (lf 106114751783081))) (node (node (lf 10403094675) (lf 139101174472861) (lf 57731273498665) (lf 16643981319)) (node (lf 12819112095) (lf 56629748359235) (lf 9298226494919463764140) (lf 109963242962996)) (node (lf 8560081976655523119240) (lf 132505178595529) (lf 16980476092) (lf 119861129461846)) (node (lf 103366241058964) (lf 14698496154) (lf 3424615) (lf 103366241058964))))) (node (node (node (node (lf 1597573) (lf 1396146674501730326) (lf 53332690034775) (lf 3342701)) (node (lf 117108257235091) (lf 9298023808193998979228) (lf 66527500754985) (lf 17046757502)) (node (lf 12819095703) (lf 127007486173379) (lf 69826572574823) (lf 125356405981236)) (node (lf 58827831877675) (lf 132506252353737) (lf 17114718399) (lf 136353804124246))) (node (node (lf 1122439) (lf 101717107974313) (lf 122610245099727) (lf 13422862408)) (node (lf 87421443301523) (lf 140200686117023) (lf 132506789388457) (lf 15033573472)) (node (lf 1335331) (lf 8560262138234951729288) (lf 9372026984762097385646) (lf 16912924726)) (node (lf 3288703013) (lf 12617996333166656798742) (lf 3227907) (lf 126459138850916))) (node (node (lf 1417373) (lf 1531963) (lf 123709957996704) (lf 10200743943)) (node (lf 7969822190145161560200) (lf 106115691389089) (lf 131407411765419) (lf 100065759117336)) (node (lf 6641602578041397330052) (lf 129207314768067) (lf 827477) (lf 119859653066816)) (node (lf 16040468655) (lf 66526963769417) (lf 3440927) (lf 16913399920))) (node (node (lf 1695919) (lf 106115557187741) (lf 1612345848116068390) (lf 14630838362)) (node (lf 1286173) (lf 125908377182403) (lf 139104127639725) (lf 116559507521576)) (node (lf 8486322024707295297670) (lf 13893198023) (lf 991321) (lf 139651399532616)) (node (lf 7084346957107568115856) (lf 136904298930329) (lf 3408201) (lf 7084346957107568115856)))) (node (node (node (lf 1335443) (lf 31339772813353) (lf 52232909938767) (lf 3187075)) (node (lf 117108525703317) (lf 69823350956091) (lf 62129453998121) (lf 12080783412)) (node (lf 35736342749209) (lf 8486466157489772093574) (lf 132507192090831) (lf 136351522422836)) (node (lf 102816082665643) (lf 1744981) (lf 8523817057) (lf 125358956118106))) (node (node (lf 40134926082057) (lf 106115288703129) (lf 8265145767599913156766) (lf 15033475168)) (node (lf 84628054252196339615170568) (lf 140200551833775) (lf 136905372803273) (lf 15436226662)) (node (lf 11476983971) (lf 58829979623499) (lf 132507192074449) (lf 116560715481146)) (node (lf 15906218155) (lf 1777753) (lf 3178765) (lf 16913301604))) (node (node (lf 253969) (lf 105016045559963) (lf 130307766132933) (lf 12080021511)) (node (lf 50031738707987) (lf 869299194305118368) (lf 130857655943338) (lf 116558433779736)) (node (lf 8412526040113757855876) (lf 893005) (lf 2040039) (lf 128655746220096)) (node (lf 12819226791) (lf 136903762043093) (lf 3522857) (lf 17047715966))) (node (node (lf 663569) (lf 139100906021045) (lf 131407277777063) (lf 15301927012)) (node (lf 10805813397) (lf 125908377247941) (lf 139104396091597) (lf 126455112319016)) (node (lf 128104984289447) (lf 16040714439) (lf 16711884985) (lf 125358553464916)) (node (lf 103916265447589) (lf 1794139) (lf 3424599) (lf 103916265447589)))) (node (node (node (lf 1122437) (lf 66524816023607) (lf 123710025195727) (lf 3408255)) (node (lf 7822122132367603810436) (lf 69823216705591) (lf 128108608659657) (lf 13422362641)) (node (lf 123708011454623) (lf 99135754527527676485877768) (lf 132507192058031) (lf 105565330604086)) (node (lf 129205167038635) (lf 14497259668) (lf 8523620417) (lf 139652607492186))) (node (node (lf 7379454313395251101828) (lf 136901614280857) (lf 1843297) (lf 15436128358)) (node (lf 119307817394325) (lf 9371810785588751548574) (lf 9150666052579048063176) (lf 16643981329)) (node (lf 125905424130211) (lf 120410416455883) (lf 1085498367919587536) (lf 126456320278586)) (node (lf 12684992677) (lf 48934106603545) (lf 3211535) (lf 136354877866086))) (node (node (lf 1302673) (lf 104466222637210) (lf 129757943210180) (lf 12886007872)) (node (lf 120407060603027) (lf 13356277955) (lf 132507057873125) (lf 136349643374616)) (node (lf 56628540153895) (lf 14027432133) (lf 2089175) (lf 139650862661696)) (node (lf 91882494649641645491191824) (lf 123709622493385) (lf 3424567) (lf 91882494649641645491191824))) (node (node (lf 1712273) (lf 106115557138589) (lf 62129454243941) (lf 15704580202)) (node (lf 86441664369572614550798358) (lf 8412670172895966150788) (lf 9298240007368016167116) (lf 100067638165556)) (node (lf 101716705222793) (lf 53331750412361) (lf 16980476092) (lf 136353669906516)) (node (lf 103366442524836) (lf 122060489179290) (lf 3514795) (lf 103366442524836)))) (node (node (node (lf 73735) (lf 35737953542185) (lf 140202833862871) (lf 12080685108)) (node (lf 30238247673875) (lf 140200686117051) (lf 132506789404841) (lf 14362001425)) (node (lf 123708011454617) (lf 128107668906181) (lf 140203773485231) (lf 123157516910646)) (node (lf 129205167022243) (lf 1761367) (lf 7584096321) (lf 131956428636256))) (node (node (lf 9887797121271134814212) (lf 136901614182553) (lf 123709622460577) (lf 16644087928)) (node (lf 6789122479188201341064) (lf 1581121) (lf 1630363545496281162) (lf 17046683665)) (node (lf 99517413531813) (lf 129207314784459) (lf 1085497268139327664) (lf 139650460008506)) (node (lf 4228243495) (lf 66526426882121) (lf 3408153) (lf 136355146301546))) (node (node (lf 1433735) (lf 1548349) (lf 1062977070777794724) (lf 14228185172)) (node (lf 120409073901723) (lf 117111478853827) (lf 139104127639781) (lf 100066832859176)) (node (lf 127005875298467) (lf 14027448523) (lf 1761463) (lf 126457259802696)) (node (lf 132504104607919) (lf 119311307448473) (lf 3391803) (lf 132504104607919))) (node (node (lf 10403111059) (lf 139100905971885) (lf 66528037642343) (lf 16644104312)) (node (lf 14966595743) (lf 56630151028807) (lf 9298240007367613317292) (lf 116560312827956)) (node (lf 8560118005452542083208) (lf 132506252353743) (lf 2089087) (lf 123159664394326)) (node (lf 846777897163456660) (lf 122060489179290) (lf 3457383) (lf 846777897163456660))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa416d835b0ae91df638184070e01102645184090f1a10443bf4409881210343be48a38f4a1e2c203879686db0d8c1b683288b63067c2d848a1812609dc0fc489f814a0e9a43dc2d907f9048e07f812290df13e402682ef08b91a1e0e681d102611a0e2da84c88cff019c1b484cf0c86068233dc36d06d20b6a055c10901550e261b183888cef0a3c14b8716897f140c25f4673820a038a337c01b10dd19ae03184328ccf018402e84328cc721041034071821202b201bc071006d197e31f86b90099196e03a81b50352132a32bc613077618aa329c2d905c6194a326c00f0c99194e264864309fd194622e8639825a18e2326c08b03f607e40db81488c930d1c19f82f30725190e26481af099d18e60d58146802b18ec00a462b8c56196a31bc6290cad18b631286528c4f1884328461d8c861932309c62f0c91182e31f86128bef191430545f38c7217da2f1c6270be5178630f85e28bbf186c2f045c98c6e177a2e3c6330b91171630e85c680d318b42e24027802e009a01bc017006d00ce00b8032806b005c01a400d801a01a2005c00b00d100260048068802b19ec00a465b8cc6005232bc65f0029194e32b80148ca3194c00a464d8d060052324c66b0029184e33f80148c171a1c00a45f78cee00522f9c65b0029178e32880148bc3192400a45df8ce600522e4c66f0029171e32680148b8b199c00a405f80be005202ec05d002900b60168014804f009c00a406180c20052014c029002900fe2f0803e8003182c00041298c2604a203cc61300f1170e30985de8b77178c2e145b38bee17ca094c5c9025103de2e280f68b4f171c07b40798b7601e201fc5b3007d00062d380008fdf00743f741d780da075a436c23110350e36116887a871701dc436438980ee0e32188c02d06210c2e016830a861b00b4186430f805a0c3a17ac01d05e900de013803683d701dc1c441e980ee0e2a04ac0190129026600c8098812f006404b409b8032026a03ac07503d1079e03a81e682cb01d40f5412180e60482019c027006500d60138034824701cc09140a9805202a2055c029015500ae015816482c300ac0b040ad805202b2178c01d05e1053e00d814e824b01cc09241638056058a0b3c02b02cd0bde00e82f685e70074179414d803605320a4c01b0291052e00d814a828f006c0a3487f80e621fa431c35310c520de00e8836913b0f0c41e489b868a0fd23b7c76f0a821dda44cc37106c614f21b2c53906ca14fa302c6130c09225e07482ce912b10344444893831e0752448c2eb08bd223e08282568b6b136c26e804c80ab16d402a488d825a0952445c411074122260528211040e21041d345a38b460002443c19d04a922163bd85930ed909a613485769107067c12a488184c60b3a43fc0f901d2048a43ec3870a7921ee0a1881a8b9f0bac22b45b184ba095407685b089f313b42e744f789ee012c27c48798092011c27d48778af221461fc83f5037603b43f4804c856f02944288874856b0adc03182b490eb02941e083a490e707340d1487183f607dc079809690df007422d486d86b20e22435c2130516080a41fc2810af1118e0ab883f08c5204e015881290d3006400e839890cf152c432c5490edd183e07683fc8b6b183c2da486385b20d2a430c01901e6203a42fc019003a0e6a42ec859074120fe3f382028fe31fc434745eb907e17aa2eec5e30bb9216e1d0846310b31f942f8485789d2215603b8075094614fa24cc1430932116a429c0a5042a20f41488851908208123f8c07500e608c43f845b98b720152427c3010749213624984569097149c26448498a06118a423c08b03f9090e1218091048921160ab84648c1b18642ebc60d0bad210e30c85fd8c1a17f2420c5f3107f17dc2ed483d814a0e8a41dc50908c91abe2a086b88c2b029414582048c23153c35745d38ba618542de45a38c22168a2d2c5a500a917fe05282068b5317fc05285a90bb2081a41cc301074120de16c835305ed205e1c2881684f709f413d483586b20d5c22b483389e615d2416c57509e613d441648318d6a164c360482f8aea13c4277882d809a09f42bc448d905a1d7c24686ee905b11ec23e86e490570dac1af853c905314641be853c904f1074220482583a20602411c53f0c13071c29b45e98c1217a22f7c60d0bdd17b630a85ec90430dd4223481f8286129c22c481d8602118a400c22d1001206e13181f68bf317e430a85e48b9f13ac02645ad8b5a173a40cc2ed08ad205e275853e901f13bc40748158602119a409c1cf00d1204613c8578901f13c402645c18bee1702406c50908d5202e174839290130a4410145cd8b521732403c2690af1201627a804c90070a7c3ec480183ca0b523ffc23b03ca060213dc27b00991ff61c3844a8ff70b9c1c947f985da0e4a2d5c5ab0bd51fde26f85768feb13a42ba47f38b0617bc30686188fe309e416a47ef85de0e440fe82770fdb09d402647eb88b611641ad84ed00991fa61aa85748fcf17643f2c6090bfd1f5e3eb80008fc703841fc47e1814a08123efc157040516de13984e48b63132c26781bb06aa01322d2c5b7007e16942d845af8a0611922d0c001007e168430785ae89cf18542e944e589ce139402647dd868a1f6e21583f48fb3098c12b47d780aa168c30885b68fab16dc02a47d385b213223e8c0910731) (ReplayFast.packedGroup 6 0x24ba49ec3bf115924de07083fc926b120443b49338a8e1aaa498c54911a124be2a288d092571504355407b818e031403d80ac924b02441cb432b8652244c195492383ca14e2473c7d311cd247e0cf84cc920307ec0fb80f3120124760fb891984d609b4026490783f607dc22c845b01e60d6c480c1bb009923c611a8237006521de1e088ac90e315e42ba82730c5d20fe41f804490df0e6c22a81fc90d30e1c1eb844090a3078c16646918d22002c004800d0c4d20be3aa85910f9d20b6045809301c9208649283f88bbf1a24005800d0012177a3efc0f301291e0e3ef87828007000c48e480f800624623f6c0030fd909fe001827e900b000c48047eb800620123c6c003123d1a0e00189068ccf000c428465f800621da322c00310dd16c600185b080bf000c02f463f8006199a31dc0030d050176001805c8053000c014406180060182016c003005913e600184f88b6b000c2da4633800621c2317c003101d1896001882c84f7000c13d45b7800620ba272c0030fd50136001804c808b000c2724043800616da020c045008601042a2865e8c470d6c17945e18a0622b2115c3530691006e07680e2803306ac0d0401781de0b42003c14903ed00163c68003803618cc00380050006188c31280170c7e00642f04017802e164411546238006001c002892b003618cc49785e08c3f12c42b945e18a9217821d1c4110745043620383a2803b0fd41b884c88037001c00280030c3a001c0028003021a182c00e801b0c3e18ec274845c8c3f005c2c6822b8ab21912086c553002d02ce0598317021a208200cc0170032006c11581fa802f001c00280030c3e18cc00b863b0c431fd430e461f800e0014001861f1269005e00380050006187c30580170b36189230fc6210032006c311861f0ade07ea310c8690c7e005c31288f10c5e165c31048f1800e000c00288690c7e005c31288f1002a165431048f190d218fc4998923003a006c251845a90d3150c478485f83a60aea314c19d0556097207dc0fb0159188e00380050006152c42f86368c4315343224017800e00140018017100e18722e9c0af0ba6081a30dc157040b0c044444113895e15ca00bc007000a000c30e893700060014003861d12621914310892f0bc224f431780170422044c315854b0c6e0f3c434401780060014003861d125e178430d801707c218a2089c623052e103410240178032005c001823d0aa2031c0618113015924f60028003000e24bc2f0854b1267001c0028003126618da161c1fb058607f249bc9370c1508161de8204926f00140018007126d24c6498861f000e0014001892f0c3924ee21683f4927315d430e4937925e15142f049358a82182a499c3d911e124c60038003000a15342a2860a925f006400d827903f924b613182549257001c00280030c3924a60ce84ca924f07940c1484986022122314c54b0c5124961b483fc840b029410285db0b6620f2491c5470c6524861e58396923f138c270804c923708dc48bc09103f116ee024804709f90e961d282c190b2119a0b6c301091200bc23385f9062d02c60ab80a50602122401788750be217d42e685bb0bba05b405882c104112446257832a84ff09fc140804c8bd7153c2a985510f16083448887cf0bd61b6c11f823d0eae1eec39486f502ae1b0432289170ece0c0424484670c06177448d82028bd71f3c488854f0f76154c39485510f16083436086450bd61d5c48b876706020adc48dc28b12361cfa48ec60f123715e448cc57504e209cc1ad804c8bd724442f58767122f15242a587b105da1dea2f5c5510f16153c3dd830112220b742a98729041a08f411d86db0dea02941e08157091200bc10385eb062924561c3832892270b5c18849118ade152c1c9877a835b095c12e81ad050d243e12b81ad04b924360a184588c930e5c46a864907f9242e07f8120921303cc1cb49078286138c27081f703f603cc02646138d4e002c0048612920b08bc40d41bf840a06fc103490385f60e923f6c8a10fd91146228845306b92406005800d0051209e1bf882691ff0f241e08786909b0bbc42648fd870a112a47dc1e305a123e60f1853a91ef047c22248f583760a0a479c44508960d8c0f4466f87c623bc254866f10592016279880491e3006400e839d0c5123be0398077089523b612f82ce91d70f5c3fc48e985b2239e1a982f291cb23541cd48e386a60ff2470c45908ba12a417848df87ba1fe246bc8d707e9237626b845691b718e426648d9805e0c5246bc10507f92356075807d0129234e1a881ea91a31a3c004800d00161782467c00b0b892336005860a9197170c12548c9867e07aa43bc5750af221dc42848c78e1a141c38448c58e16141438648c3894a14e2460c75705161ca245fc195099522f6017816c9177138c22e48b78926116243bc27d04f61fa41ad83fd116e0e6a428c57910a215d2307c5790aea06ec42f88770c1e137c279804d01da03cc1fe839b11730da4431460f8af215d40dd885f10ee183c079804d0fd20ff445bc07d0ce5183e0dd885f072e0e6c1ee835b05e6013416c860e916b1ab433885a49167116c22b81b9028d22c641a81ea9077055c41d48af89be15d2456c30110b522ae251845891530a5c3ef48a7847a15ca452c2970409168606785a091471774101478d8aea15e413e84e48eff)) (q (ReplayFast.packedGroup 6 0x14ea186c22f122d02a60b282f51042093c121801307ea0cdc1b382f3063e12742bd80a90af625fc41740a980ca003c1d683970abe02a404889848487208406c8065002610ac3ed833706be0bcc18f83210966155c22082a9009a0a7c0928397048601ec46a813912390bd60b28013061a12bc25182f4861b05940098987094a124c1788353123e0c344828405084e15d43e787b90f961d943c486a70f8124160b28987061a004c25282f106a60124229800f12920fec1278904861b1294215851912e60c324c3c16500260bdc41b82f500960d5c24e84b3130d26364c487ce920b24144c5c7cb0a8a1c424c3c3f5084e10ac1b8898693131f2c2c787a2930f019c4b7897f853215824b7c1e70a75082e098820b0ac12416033806503ee07f404b890504520aea0b2c06712de2084129854f02ca11c622984ab12fd0596410824f0af611c40b2841708df24f43e3416592de11bc410824f0af603641298013001e0fd419b82f3009a154418f8321096a0e5c0b28139130b1ebc4bdc5490e211a763e78789081a1e8a0b2c06700ca06f40b282c505920a64436807b012911be4b78471002625f4254845305e211bc0248353084e105c48f8575080a12a42558037092a003c23a869d12f60ebc49e89818f0a1f243da87bd1302260e284885a8d3b1d943e387890f821ee434e86d893031ed4180876092ff154c015813092fb15d44b5497b80ce01942a982bb00e221b411e809b018525e6098820b005525de20b89758aea2152237c97308a611c400982f1061a0d4c48f83fb0a42094c237813092e7114c03380130abe0fd41fc855b066e094c1788131095a00aa4b8c57b10a925be238857512db1f1c3e7858d0f9511c621589490a9a11c24b5c7af0a8e1de24a4c96b066e25224b5c3fb049e15ea238c29f06e71f1c3aa859b0f950c36229801305e20d4c1ab83fb06e6094c1868471026125a622088558f8e1f2c2cc87a281fb106c07e84428203013419f863a815b246442a407f820201fc05647d5894a2062285c293052a1f520ffc143045a07fa0aac1550a1611924b3c421083a17de00585f692cb0d5c22549639042218c1fe49618af215d426f87eb01da03cc4afc82107fa218c1cd495d8b361d5c31287ce92b714ec29b81c10352129c0f348e78c7616d447345a1809a253404643d187a22492065c0cb0b410c26184802c92b307a4225495784f615f22fbc009001a17da4aac7570b361f224a9c53d0a6e06d40f3462b801a0024005862a92a30134177839286c306c403a430b86c20c2a4a7c3db072d215e20d88568d4f1424353408d811a07e24a6c27704ea0132363c35b009908861fc83f501b20cfc026421784421b2c10b86c68443088410e871692171f143a9859f0f4113be225890b0881066e2bc857509de09fa0afc19b001505660af81590979252e1338265009925262bd894784e609c402649458af215d413987ea92870cbc2d248f183ee090c0fe4041808223c2480c04112012476020891c90e3010443849078082241a001c0410005203e020880e8fdb01043f6427f808209fa3f5c0410fd51e36020878c8d07010434146678082199a307c0410c1d197e020865e8c8b01043224005808200122d8c0410b6118ee020863a80170104005400980820022006c041001913e602084f88b6b01042da486180822182317c0410c5d1896020862484f7010413d45b7808216da3f7c0410fdd139602084e4806701040194035808200d2026c041009901160208044808701040214941880e20e2427c3bf109d2336020800d119924fe1ad839a921b01040a1890d08b60d6c480491980822462467c041001a233a447c10b111d0dde17f8377062d24f63e785930f4524d626684c9039a0682499c587099120fe020883f0ae920be41787ca92571cac2c8873a91df12d42b948d382ae1224233461f8476187a45ac30107821a541d3c859074d0d0e00983430345215e020833f009a034c1fc485581b2096a426c5090e152126259853e906301040bb803290270d7c4694805836e09523f8c38707c6110235ec0410012201235cc0f3050d1ac6020800b001a002430e40b1878202c2355c2110fc1148e02080eb0099148629080670a4502c610980b08d4f121449e469d8a0624d20b6c3c102d918d631a88b48d3313ac426467f86e219fa34ac481109117ae2a685ea803304b400c45c98082002c004800d0b9118b6020800b00120034316468f8082204a319c2ed0735015e007813d0c65010635e868f00821a5434c86ab00ae1a9c42b859d0d711a3e02b869d0d4d0106020868f0d621fc2020c04110621a3c3f848318d322154355468f8a9a010635e804110221a3a3f8c05710621a9a35ac63904a91a7635a85990d3a20c2360c3b910711ac634c86ab09d21af20a4c12d02911abe137857a8d43067c265469d8a9a1ae234cc6990d82153435746998d5e1a6434a85490fe21af234cc0570b2e1a9a344c56b0725194e26c85748c2310341de87e11082227a02bc0570d790f4e208883880e70b9c329405b827a07f202cc34707e9015e2bc80730d7224ac2ba805700b2016c03986b909d21ad42cd893e80e7153403940778a962342039c8ef07b21a741e983e70d120f8c2ba807700e6111c20289330d821a64350885709be1ad43588505126a184249fc69504f2) (ReplayFast.packedGroup 6 0x52c0d282a905ce258c070861c855302a40a58453034a0ad415482c30952269c3ed8553057621b44b742c38152052c22981a5056a0aa4161816d12d31f8c4ca83f4856b019c0e581c510c624dc1fe805f049e036417282b48f0700241b4893685870aa4155897d05560aa43f189950fb506962ba82a9029625a416181a50aa60af403388630f0615444d084328f07266c121c3d9048506964b4896d02960b0c17782e712d20694154845301521e0c15e805f1316211e4a688468f0725a40d282a9054205b43c147ed844a1fb40fb4783815206940a582c305de0fd44b1886306d60d7c4ca80d711f20132161c969034a0aa40a584530f060af4033886305860ff24d6c7c10e4e1ee441d86f2858705c4161896e8d4f1f043c487b90d4e1d923c1c969034a0aa40a582a10aa605b43c149ab882a263248dc91b0ef523164628712934f0d4c16c82f092d30694154814b08a625a4177896302e215344d2898a92d315342c4878387ea218c1a982d906be0bc418f84a512d11ba638e87830dd126964a681fc92fb10ac35841a58aea069215ac1bd009906960d289a5056925be3bc854b0e21246e3b383b30f1517863e187670f921e2c2f087ba8c7f150c3bc41a58b120692213c7730ed21c6c3ac87710d9e22d43ba42a980ca218c0ac426184c2092a0d2c55907f20fd4081886300ce0aca0a5c0a912fa25cc0d2896301c2093c06c857b132a0fd40a5829b053e109c4d384330c7e0dc41b182e3009a23e4237416d934e26320a5c97d034a02a44b180e1132a0fd4127857b01b2094c4b982a913560aec42f8067038a017c16f82e3009a06f44b7882f0a9e25e4258853b02960dd448d87890e4e1d943dc86f30db2055c0b6496f882a156c4c8855112dd26ae15587db8fb61ac2154c2a9134b154c417499590c60b6403041a58aea25f44b981a5132a11bc4b689a187b226924cec17112c5266e4cf83f690f70e5c0b8887a909b2134384499592fa25cc0d289a1057a074c4cd8995038a26744d249a98f821c9c38887890f721b6428486ab0c1a160a4d2c99f12c526864ca89a112e60a844d289a7882e1ac24d2c97d132a21a44d1c8e907e926560d2897313460af403381d3038a26524d1c1a51345109e21386b09347154c4c649a1834a0ad42a981a5105d267e0b88396933b10e429d499b80ce266643183f4932f1f0428487b8932b264429d41a58b1206924c9c75d0e421ea43d38781116a1b4a4c8c31d06ae07aa0d2c97d12c6040c0b883f506a60b640d2498f801200522d7c1570b5d261e2c7879e92ff1f243d285990f9925262a385430f5905c603e81708d1f1f1c3aa859f0f45053e1ab853a815302a44b9800b029e2524105868e9293114c4a4468f829e02a44b9800b0556258c127857b053607140e980130d1e25dc4bcc7cf0f8e16543aa4139827206f24bbc4af0a760d5c179468f829e258c127857b015225cc00582ab053620ba0a7c0a912e6002c0e5868f029e114c09849758eca1f043dc87890f8e1b6445a87268c371ed437887610e461b5430d8784916b029445a4973821625c608183f892df14ec25b414f8416018c0a78013001e258c0718171009206960b782f2829f02a4009814f034a114c15c89490016037c08583f710c60cfc0cf82f10996125c25285269293073c0cc813085730aac156800a834b053c41b896b0af6093c1fe414f8152069418e831f12fa114c25484a5029e218c105800b01fa25d2105c1d30396132a0a7c14f0572042c10548e18832215215cc3f701a6082e005868f039604c20d2c01305e201241a9814f829e0566085810307ed053e00780e307f902a6054814f02b20c7c032800f10420e5c0b8c0eb01c5056603280a900ce056415c814f02e2114c1778957034a105c121898c834b226c0328067057a1574007882101c6154c2af8047034a082a221c7050e26164c386417180ca02a4009800f05e60124071882082b3053c054806700ca003c21587dd07ea208419b80e3008e03ac07680e9034a05640b7c31f072d056600982f308a605642aa854d097a04c42ac817102de0b541594159894e124c015c1310ab200aa0a7c013029e114c0ac833706be0da447082f1063e1294220897482cb030c06280ef013505660a7845301520194009800f02ca0564470804901c60fec20b85750487128c23741598152053c032806702ca0af415c84530486110c20b837109920564175895710a90bd64a6822503ed056600982f102b20bd2221c0650026003c1fd80e3009203b407482f1063e0c74221897085eb04c402581a484870194054806702ca0ae40a78013001e12942db82f10092038c25983fa82cb053c22980a900ca004c007842b02ca038c02480ed01d215ec47082f1063e0c74252844310a9053e054806700ca004c00782f7106e01240718165057a154c0548065106e003c00982f70092038c0a7897707f5059621583fa829f20dc03380650fb60ae41fd84170b6e2632054c06702ca208412980a908a6129c249897881530bd4410824f0af605940098289015212bc258849b05e6012c1a9835707ea109c121814f1236154c3b287890de61c9c36c87b90602086415b424387ea0dc4410824f0af6090c482c86d1309090e258806712dd02a617a8821049e15ec0b28243015212ce20b898c86cf15043d74321858a))) (q (q (ReplayFast.packedGroup 6 0x15ac0d6c909035927461f9825691c323844b6499d926e187248fc91f07e60d5a4bbc3fd04a2133247fc36306e214ea440c3f507f20d4c06c804c908f15242e346db8f761bd43b3878b0e521d5c05886da8d5f0bcc2ba898a86af067c12e42f3933a15ac4ce8551133a00ac42386af13a20d5c49280a9072e23fc4d188e90a9a11bc049812305e6012c46b843300ce0dc4258856d12ee22040f3499393261eaa47fc08b012623fa1abc847133a0f641cb808b012602a44cc802b13a21abc47f88e905e6268c46b8357082e1874005819904aa098c27748ff85d223fa4e8c45305de15b448e49c384c60c324cec847005626741c889c30d5e052a4e1c45305de0ad24cec0a90056211c35783970296022c04982ef11ff2464026825503261872423c02b0d5e211c4b543f781be106c1fb48478056114c42384a310da1abc435c54d12f1211e01586af1395090e2868100805715d4015886b048623fc423466b80ce19aa47fc4af11d215ac460415982b21f3a460c9b5072d211e423846f005621ac1ec83970486230425788fe918300ac43583d9072e090c46088ff91d226d2460c243130a21ac174802b07b20e5c0548093009a2674118894d059a06c40fb486b848625aa2c2c0fb1351090e2ba88c105de00ac25484ab092a128c42388ff10d616141218995072d16162c283d908dd16162a9801d03d20e5c041858507f211bc2258415023e1ee43b286f30f121c4439389c30db1186e3b087850e1a1b541e0861a9387055c017820f014a0f042e9499d908e25e24cac9b512c6218c032817091ff2304177802b08a621ac118894d03ed184610c86109097271c00e884a90d700ac423886a918300ac423886b12de12a44d38453046226d40fd486b894625e2423c54d0055210e1188984898f1e9c0d2c5490e11057e0ab886a805715d4015884308ea057c42384c7094a124c0d289cb11821f3c4c487cf131626643dc87c10a122652460c8c1131906960158843034a272a326c64d11fe0f0c3ad499987b62492460c99d1241211e0af806510c6235a3f6c8c10e7d06961778453105e1fb44c5415f9086114c263815f05de00740d28999138626dc423898a938714443584999805620ba1fdc43d05a10696421815f05de00ac26381a513190bc64ad84ca834b106c1fc88bf01f214bc223415f9086131c252802b134e0bc40d284c9099a0d5c287815f07f62632423c8470c390fee20d83fb01f2111a49dc08f072d225e047894e803b0d1400e41d983b206f22c2c9c302e1131e015896c850b06cc14244ad868a105c1fa402b8aea00aa06ec79f0b361d22015c585085a210c44b89990aaa018c032845312760fe41a980f901ba22fc02e84c7005612b40f4844710a9266621680651331225e216806512760fe41a988630a1a22fa2c2c8430152272c177858508320fe44e887dd112e274e00480d70323064402649d1883227241fa49cf883227244e2c50d0b15225e4e286b08b0b21542c287dd1322210c28689b7099614ec4ad81e303be06822c2c58510a91c7607688968b0b02a420689c907ea10ac4c885850a76077c35846e98e621c743a2828b0dd127363b887690eda1b043ac401781e6005a4e5c63f0f95272643189c10856162a4e3c4c9039a13324e2c51f136e017a4e1c0630a4e22fa0c8c51f0322132a4d0c0dd00b904fe09f81f682df05bc4b189a1072d27061b58862937f1eb44dec5490e1d26ee39582910e2926e608b87fc936f057c26548bf81a6037445f804c936b0fd44d083fc917f22fc02e49b38f121ee441c876493630a2c39349af852e1c6a4d0c10502e1266e3d885410f99210e2ba814a8da3210c2c1464d8da20efc36640fb8e7a0a5c39340c7818e193407d80c2932b1cf43b287b90f961c9c3c486d9052e207410e87e70fc125f618f831d088125c628d81df0a75038e00480e292731064220416f87ea05bc03288628f670a2c3a545059272141c28287b292731ed428487bc91c708c40fc4271894612bc179425385b2133410587d304a60ffc085827091371f1c2cd8754881b1e8c3e5859d0ea9081639987150dc21cfc37c872d0e6e1cc43648157081a0ee410247f78fee226c3cf85950e91226e2c985970ea11fde3d287c90b3e1d5a3edc7c50b261e823c1c5910b1a1d4233fc22703f5161e3e087650f121ee434a87c683ff25340ff45318a8a150c37f446d8eea1db42cf8742845308a40fd427186e20032126c94d03f105663d185970ea9052e1b387ca815302a40a5867f02b2114c105824d0fb60b9c4b982710f061872138c27104161f8c11083f900c2065c12784cb037a14c4236852684e3162411081970b0e132a126c7f704e209cc126804d06a613323edc14b02b2082c33f80a90fb6042c3c1889b05c2187244dc7db0216052c10589a711351f6e33f814b01520b0e02c87e30c390ad648c81fc82b319fc0ac857b04e209cc12788e3009905660ac89730cfe1f6c15a8783029602a4161897311d2226e26483710d61056633f814b015220dc0ac893707ea226c2648371001a1874266824d0af5226e0e987d300bd19fe0a5820b01521f6c085867f0aea1ac23edc14b041602a402c89711272226c00441a5934e069417842c385be18720b7c3f507f223a40b8816e856b082c0a542a98a8a150438341a5809624d20a5c5750152) (ReplayFast.packedGroup 6 0x3e40b8491f8a1a135c48f492987f20e6c0818170923f082c265891b80321172321c0b701760b4a1a2c3450c851ab618b87ac80d71ab403586969193002c00685c68567019403385190566162a08cc0b30aae005c1cd8397063e0fb425d811904720b4a2d8c2ab0b62017a3d6c3f902e20e6a309c613085607aa121c0490096090a309c50d0b1624cc2e088c8803b0d1c00e4317854e10b42c540b38166266c18b80b30c261eac2c687ac8c27184c18b85410f8a16543a988111379242e403865e839315e42ba826f04fe0d6c1aa89b50735010e0218578825f0724097816686230cdc19d83108c87190c110490981de03c40fc48fb90c215d2476c1cb04ad08262ee8208862f0c5c30988e58af2194c2ba862f10c203b44af46138166052a18bc0b3005501be006861280d701bc035869f06020c5a443c94b110d233e1ad84fc9003045c40040ad815a0132466c27f0af1065606f83f88273065409c48a39232221a26dc4db067e0e0c174835c91270024467488784ae095406c819700991f46012802308cd1f361eb8392829306ac0a4468381f203a409042f387360f7c46a40b381660bcc3e6895d0fea1f221f9c08b07350bce05986250fea0bcc1f940b3816625b22c0c3df0fa1157e0a1868308b9113e47283f8816709944c5844f09ae11740a280b3027a24d419f804d139612ce049839a889f02cc4c5882f0f9e1294253826508ea1ee43e5873d0f821d94284844f044a157c3c483bf103a17ec30085c30b6618fc4d984050b020fe41cd80c902e2092c08180f911d9113e37987b9135a1c9c07d86030436055c4514265889e001a059c0b312d906be13281af04a902ce05984d709da13ac27c80d9105e252c443898b0fb22144447829b0966002a443c0d907f1220e3b283010f11201628c853a816715d4059432382ae20ec3f3880883ab09740ea80df001502ce059896c85870fe41fa80d90676013212cc44706461112080c63904b2051a059c2c30166001c4c5845d028a2014447826d1232040419f852f06b9201640285c10d61168611785a09103002446642c38166001c4c5845d027a0b0a43dc00b001a002431583bf0bc5201628889288d4f082c44345d1900a051a2e0c3450a1e1322059c7cf0166129400384750b82262c202898d105e1a9c20b841b04c60e4c358843b079f0a6c1e745c1935602ce059898c83af0e4c1cd809107d9015602a85d103ad02ce4e5800707f21f8c1fa839307360ebc1ed83cb11aa21ec3e78083094a129c23a87b90f821bcc3b287890db214241808223005e207430085c10b5602ca43dc45d028a04f4291833b0c150d061a0800c90a3095c12d81cb034520de0db828684b306dc12c43ff801a037c1ff47b38a36162a3b7c56b088919de33b87ec8eaf23ec02647298dce055c38d41d9856a06ac0ec467393621cf2014c02d00520eb22b8c7bb0dea1f0c3ab87290e7e16bc3f3815e874f207418083a685c3219c37f85470e0d058e39686e50ebe1c640af8740829f16344c340dd921603742ce80a98b321d42015c9490edd001e01582d90aea001c1fa401b87b21112003c01b0a9a053c003802b003602a4237816312d61ecc03382d900220b8417281e912f20ff4339883701d215c4225416388de0f640b147b388de05b620b841b0019053e003802b05b2006c05483fd11ae03640a7846f0d1e10ac006816d05c626122c2c54b0ef1053e01582d907fa036446b8007003602a42a68417001a25e40a7816d12d50b8e1318231035b09540e082cc82db114c172894b035a01320a7c2e302da063c02640078aea1ecc0a7801b094600ac16c801d0152001c4b543cf83be0b42003c54d02b2004c17184b10946001c2a68553079e1f3a003c94d0462214400343cf8936101443d83e1079e161243dc4a302dd20de38e86728f6715d400d84a312d600ac16c83fd01b20b8c00d854d029e02a40ac804d1296078c2b682cc829f15d4015841b0036128c0a7896b07b221ea0b1c2d91181053e01582d90836105c00680a90036128c1fe80d902c6053c4b5478387660edc366414f829e0b8c0b681210a6b26644c2416385b20ff406c841b082e0034251816312d505b64a5825482c7126c258801307b20b8c2a9844b009a058c29a852f1125006e01582d907ea00ac16c801102da1e0c1fe88d7003615f23c1c02b02960b9c4e546a78d4e1efc3db87630eee1e1c28482708d5f1c6c2ff86ce88e31ecc39a416d8aea05b220ac2f30f9a0fce3e285950ea50bce3c1895484e30c041d9885a82db00ac16c83fd01b2235c0a5827108a60b940b6804c84e323842158419001a10344c8897082db20bc0b6894b0359076648c8254835b063c0ec414f8382063c0e6814f0099007646b801d138e0032015c02b0d5e15d40d687e307ea22041a982710a9a11bc179897d12d2218c474854f0326019c23842f380560d4c13880a912f218741328882835b1abc2a6802b0d5e15d40d688b907fa036446b8937080a0bcc054861d0a9e0fcc4bc846f082e1054005819904aa252c4c284ab09520bbc2a980370ad615b404d807f018625d22f0c91b0bc10fce35782f30aea128c4c241ad815200ac48f81ad13a226720d6c0a90056247c4ce8909015200ac179835307e620dc474894b063e06b2484c0a900561abc17984a912ee269c1a983f31296)) (q (ReplayFast.packedGroup 6 0x185c39542138426202230bc3eb08321cfc39e819b0b2a1ce2147c4af0b39032614780c910661ee41f5841912f20fac20b84a30aa616744f184b68b3b0f8c1c3857300820caa064c28f07d61064202896b033615e441f825f04fe1fa44e885050aa6032225fc7450b2a1e12064c2470b06185c2e1824b01920ff2147c6fb07d61064389828f0e121014170896f0fea22bc2ba85790b3a1c3438584d10fd6160c07686170c0a12fc19683fc8b3b1c4c2ce8653118d0bae0a1890702fd070e17585850e1e1f2c419879882ff060c0bf81c302cd1e6601582eb8b0a1e6443388110a9a11bc2a9881107d61534175843306c60dc433582bd12d6230e25182310a6e13ac48484f885d7204411883eb021603fc1678277129a25ac25184f908ae0bac4d388d690cf1c144f9870d0a9a164c389486583361cf23ccc58510ca219c46189d710661e64499859f0a8e1d2a3ccc5470f312756369872111df20f4420861491871a3c433c54d02b2066c4f344b7896e1e22432c5850dfe1de40cd846c80db147c0ef84d7118601b20bac23b11dd051e1f184af0ae60e1c411853f08b2002c0d88175028d16164ea88650832161443389df0a9627fa120c5730aa609024ffc7430ef627f62ca877493f70f8c3fe49f987c60e1c30f89f780660caa2f5c5eb0ae5208e2578387104527d642086aa871714f41c5853890cb21942c288678c4a219a4f9c5b712dd27c611e83e9022527b6004800d13d927be3f288d290cb21942a5846c8bc70024006800b0bc527b6005863690cb152c43249eb89ae082a432c7790fea21924efc7f510cd27561f5854b0eed257e23d881c8b5f120c2d747c38a561f0a0d0c4b507d2277a0b7c16f072501b62e081a080ab01b402a4323843e0c8a0d6c29b0359226e4af889a85c70a6c17141d9809607624a0c3b3107116c628f85b08f8711843e1467787722502123c2470ced259e20c86668c9b158c3264343883e259a16cc067068508ae16c822a8b83135c2e045718f7615c424186f493a31ec42a3877a935726ac2bc8575037627444ea828287d7199c1f549e98a7e0d940f549e78e0a1bec2cb871293af275c38643eb8aa20faa372c6e50912120437846e58ec2120c37243eb92d6006c4f3896f04620fac4d8857307c627a44a683f5134e0d5422b49e983f2025c1fc42098ee21da43bd86cf0e361e843ac86e70e520c0410443eb8a9a0fac2374907827a241a1f5c9e712de15341f549e792d6006c4ee896f0a9a25e43aa87890f721fc42a989e10eca1c9c36c89e301621bca4f2c3e713bd278e0a18235120d27861f382370ae5236e26b845708b2269c46d49df847e15ca4eec54d02b1276e26b845708b2269c0a2813d126927664e38019099926c61f388a68c2b085430a443f870e11020e7c1e50302060c095816703a2073c29e843f05a50fae00d82310aa215cc1fc83f507d626c44a6833f06aa0d444ec43eb87d6025c0fc894d067e0d541c189d9866e14dc29f81c70a51025e03e80eb012d26c60fc80b702e2040c167425989121bb200dc2590036183c4d849d78df6167c38249b1803626c42bc85750fd6275607683f893a71d642a586fc906715e4419827e93a315e413d87e907e926f63cd85970e9926c64d882e0936f1db42cb87429363006c4d5c5790aea09fc1aa83f493371dd4499c5470f55006e12c854d04b224cc00d898492931f1c28387ce803709642a6801b13562524132899b04b126ae4d5894904b212d44d1868904b126ae4d58948935f001c1c947c38a0a140c3e149ab803612e412c89ab000e0ba427f81b90ada24024d5c01b04b212e41ee8392933711bc4c8c3d90725252612c854d1291263e005898e9213253448482ce929309644b58933803611bc254856b07ea2326220835f06a207a20d9c1b1036607f2308c33f07e90ace00488c880371ee412c854d0f9e096425884a3095e1d94159801b0aa21e8c3c48301130a1bcc2a985f50e4e03ec30886d8818f024411b83e1018d17d61f08924841321d40528219041217d242dc3b307821b3a083c11f07ce031403d8107059d213618083b910b5006e1fc83d9003624cc1cb47a1935e1cba2cec84d0e2512f63b985090ef512de39e87650de61d54309872685670964251896a84b3199c12c40a98ca602a43e287a10b3e00143a940a98ca6167400280a884b325241598855139612f412c84b685672524059850d0b1615643ee89871396096415982651251261e2c5895f081916762cd859d0f3d02a605487489293199c3e58987129212941b34949939602cc4c389910aae12ec132894903ae262a4a4c99d0a5e2522159c3f511d2266c159899d0a3614bc4aa499d9252162a4cdc95d0d5a14bc28c895493231f2c4c384a706cd261e42a8987139522ee45d8316930f02cc12c84b704ca24a43d688bb0b1525f60a2845c92ef0dac1a5467f828619fa2bdc8790af50bce179839291770194031852490af215c1fa44bd84ca23ac25e88bb07f20e6c1fa833f0a4522ee0a088ba92d326dc4e9805e872b08b42af425987f225f412c80f907290936116824c92bf0a9415386b0872b0fe41eb81710729257628d82a50b15184e18082f182be1f9c46942438fc601720d0c50d09ae090c30984cb136e0bc447c8971034125561fc844701c703e407480e292930fe41cd84471267) (q (ReplayFast.packedGroup 6 0xaec47284190a9a103414f842b08520ae41758007035e0d6c13284fc85d70a7c2a681df07360e4c32183ec8573146c0ef838a8333002c0cc82b904a90a16167828505a50aee2a688e112c20aec2a688e10cbe15d42bc81c9058721e447a42bb8a9a1064470880701b90a66407857884bb10ac28e834484b30e2c29d800703d60e6c1a889b484a71d3436587450e821b8c0e9871684a312dc3dc400380060e4a127c1c90af2000c3ef839a812b005c04a41d5896601320e9c30111a6055c10c85a8839f1fa449b41798e0e05de3c087210d561b4a0b2c5490f55051e3578768820f065c26e84ca8193153c038409b8e2615243d840718a9a01c2042c4b113c900c6018823f02c901c62a88057810a158c02b80710b0a032430b8231051e1e62038c08500ae01c404d89f1095e27e420b87f081370214038805707c605d404d886d04c608c41718361051e0b540fc8149023e025c12d40fd882e0dec22040ab87c605d44d889f681370bac038c08500ae0f8c04d84af070e154c05580710b3a105c21f40ab81fa041a038c071010a015c1f1809b095e15cc4388387028e1fc420b841b065605e425781770d6214f429f81cd0b7602ac12a41478fe2105c20d814709f203644fd80f104ad01c60428057013612bc2a9838700e21fc420d810790be075415d4071810a015c1f1809b095e15cc438838700e21fc420b832b020e05e612080bd13f5041e25781770d62144429e409b8136029c4bc409b8cb60b8203dc7170b2a1c8a038c41b068d015e042856300ae01c42c280c90c2e074c3cc4071810a015c038817910da098c11881f9039e0a6403d809b006a025c12d81490962041a04dc9b1013612c401b407b8462073c14c829d04c621b403d813d028a025c42883fd134e219a0e7c2630fb20b3c08f809682f3015c438896e82db0dfc20b853d0592111a058c48d01621d72083c23b039e187a038c05710e201c44b540b184b21e9a056c8d1112618b400685c90d220c8c2f94071810a015c2518553020e105c20d816d00e202c40bc824f10be07140e588170a7213b4056424f849e036404b84f903b201341c28609102d093e12b825d1232070440b41798836128c120843902f2217c0eac1c50a7901c60b68085020e106c20b84050aa6015c25189e111b601c40bc885f038a205c29c84f901b20ff44d3834b002622ca0bcc87102f2036427288370d6905e612e819907fa269c45940718c56178c4f683b300e105b602b808510e2154c25189e5006a0a1c4b74107820e015a090c7e30332063c161805e816318b431585e30b921a442ef80b11125041e25183f901b213e422b89a707e901c62fb800d0012002c31585e30b92224c2f983010912260a02bc0850ac601c42c280c90c2e154c3cc80850ac61614064861704620fac20d8417080a189403d803500ae0a1c4ba81070b6204840e2820b05aa04743c64121859e0b3408e81c703821e342654107929a09d419f84e1126901c6038880712d6021403888070242106c2a9810700f605b4171896e82db106c20b840502da0024005862b0bc6172434885df002a22d42f9407b936208f408f83e700f612ac01b4173847a047c385410780e227444a5810710da08c41c682e3028a0d840fc804d01de0b52083c2eb00e1026e11e810680e325e409084050d1e178429085530cb6021420b830f0af215d4139826f128e0d5449b807101361c7c1f3877f07fa093c128817304a61bbc28286eb097e0ecc4c088ad0b2a1d320b9c23f0ae6030c0bc817303aa009a38fc4270a8e264a377c9fd0e851bae3b085950e811a3e02189788cb725144bc45e18f761d9c3e484810bc10486042812112d602141fc83f501b2269c318856b119118c62e084570c530d5402645c188b606e422b43578f121ee43b286d90de602c43934347868e037c3f1835700b90d1e0318065068d0fde0a281fc824315e42ba880704e6251c1ac87e9088e11041fb83e7024102162a880848b630af42d845a58c6219b435485a48b63149c32d82cc85d7201c4b7415f8e661d2438f815f0dd5079e476825a82ff14fc29b81c703cd05360a6817e85cb1d2c390815f0dd90a1e255823505d5094e37287b50dde123c3af40ab83760a1a021c0430ae9021640480ab0f3202ac2b181c30c4a18a44368263027a05142d884a30aa61534171808510a2276c07084eb106a115c29b82e500c214a2042c145027a170443384d704a6187404286b08b631534055862508dd094e1728253114502ae46185b10156066c4b540ab8ac6070c2d8868f014f09bc2bc408581c2021405381f5111e0882053c0e1010202ac3f14085810a029c04048c38a9a230a4efc047028a13924edc919009a036442849d787060c924e8c4e1067e212a499c4ab13c5242622e800708b116c62a685b0918705643fa87f690cf128c46e45b193ce152c2d8480985c218a62b181c3128a25ba2d8c2e10eda1d0c2cf85b0843f1b9c10f871b0e5220222d8c7750fea25ba267c0250042008c1d24243855a090a1ffc4cf01c218a2121c0df06ae018c2168243068f0d1c1ff44cf8a3e06742d88347099d0a3e1f184a90ae5074e1f5841b082e154c118841909460a3c2b989db087610e443381df05a6074c29e48678a520af44614799902225aa385c3e700f5185e06482e10c4a1c42064c0c90df2) (ReplayFast.packedGroup 6 0xe1c32b8557030500c61d7800b001a0024016802708ea0bcc2e48031110211e4242847f05d500c617985c908ea0ebc005800d001200b401386bd0342005423b848109060acc2f185c5064e154c17682870c6e00c42ef83b70aa218aa0d0c55105fa178c1d7800b001a0024016802708ea0bfc17985c90b8e11f42e28329070e01bc31581a1077a177a17fc2fd0bc60ebc005800d001200b423a802706520e1c037832705e61af4176854d00e218dc21883b1075a18aa17ec2f30b9200340058009091217142a8862b07720f0403780850bbd0bce005800d00120bcc2a7860a85e70024005800d005a0ebc23a855b0c56009c43d82df076a0c9c00a863709160bb415942eb82da0acc2f1832706520bb41c38637078a01ba16fc00b001a0024016802710f6195c1c3849d06510b4e4d888d5058f08c42b942c58b2218b4006800b001216340b685b70c39060e03785f70b1e2202054c0a903050b0e395859b10ca1ce215dc09310dd0ae64d8811f0edd0aae1db88ee850b0cac1b6844084c30f8c0ba425d872615d42bc835b04f509661328990848f0424062424387b20e5a11cc189049108861448255042b1fb412389ba83e3107c22041e9921e1ae412b413f827e0132086c0a5077a04320eec5e50bda19da0edc1450099075e17e82ff0fad07463ca87a308021de20e3c73f0e621c5439986f9112a1b220e1c04d0fd6173a0d7c42f002e10ca059c017016505760ae81dd0301059e0e881668357153c2a886da8333115c1b2853f063622c20cac4b513c506462bc857501e61faa0a7c14f12fd005e2a6801682ef085436b416f828a11620b6c00d131d04860068009001617ca00bc0171396259c2ab854d0242005c4e5415f902224c2090c54d002e0484312802a824303740cd80170242155429881c28243201c09041238a822202090c017019221c406e41198b860982083c15f0f3502a60958166812b06ac0d1407f8d8623bc36f406d8e4201662a486f6803715e41618574802f016404a8017083221a200bc09511ca153400d850d002e066403f4017812a006c28688e50a9a103418b805909b60ffc2aa81df054a005c03681190151005e04a805909b614340ef82a5020e14f400b839b06360e5a083c5b5009a076c29c40a98b6a064200dc09511ca153420680a902da006c08383f48037025447280a902da1534206817700b206542ab85130036160425987ad07ea0fe449480f9024102a60bb809511ca1534206805902de16240cc81df015212cc2c0812305a20b4c0f8839a833310b4215809511ca1ac20bbc09511ca15344c5410780b20ba4176809511ca05dc083416f885a10ac04a88e502dd02a645c8199132a016417482ed012a23942a6840d072e0c6c18f8537015214f20ccc42d0856016417482df012a23942a6840d129624dc0cc805f0d6106560b6809511ca1534356840c82ef155400d416f8a361ac2090c121129a1d5a090c38306aa0c4429f832503ca00ca083c9c110c60df441485370153078c27e409580b2153404a80a908320f5c1fc866707ea0cfc1b98445022e267c14f8886815302a404a40bb81761c1a04ac0590a9a0254470885507ae0fd4220837b10c61f3204ac9610129040e09e845c81c71e2436c889d0e4d02560e485750af202540dd84fa817f0c0c16d40bb8e4211c40bb409585d20d5417983fc80ff1f744c3405980fe040c28680e3017602542a683f90c221f7402c80bf133a22044d184d712d1040e071809500fe153408186110cce1f740f4837312aa0a9428f858a820701fc054c54d01522152071c0bb00fe15341ff825d0486220205dc09500fe1554071850d0b161f74081801b0c22267402c83f9134625cc05d40e3812a199c03f854d10aa0dcc1fc87dd07ea226c19f858b03d2147c223888701c502ee26b89690175040e083822081c31d9440a8788817f01641fa83f9067e034c2da88be8177116400c84ca812b01fc215842d012a0014358807f0a9a025400288e10a1a1064216842b0aaa0ffc152806d0572077c12c81190b69025620c807f0a9a103432980dc80ff155c0b7855500fe02fc04a83f507f22574070801b017503864ae812107ea0fe414f80df0b16273c1a0851912ee002c1cd804b034624b446a409582de01fc05f83f907ea199c2aa854d117602540b880e1131502fe0b7807f07ea199c2aa854d06e602fc081837f0036218c4ce852d08ae052a03fc16f02da15540b7801b0cce1534206855910aa25741fa807f07f105b6333854d081a21544ae829f0b1614640ca86b0817705b428c89c101c625543d683850a66034c153804d05a209d405d416d87ea26742c5816d10c504861ed88f681c31eb41a989c910c625341af81f9058e111a04ac3f507f20a7c070858b13920dac2928393073604840e383db04aa098c04a410387f2037c1fa80bf070a0dfc1a5834105561eca05fc3f91272111c1ed868280ff01fc081899510c627244158397058a079416483ed006e02fa081c16f07f215340eb80bb02061eb205dc8e507f2162c28c80e30f5a0e6c1c980d311aa02ec142413b827611620b7c2bb11ca10b421586b10576239420c854d081a06bc21584290aaa146c15c81df054a09640b7826509f2005c1cd416f897604640b783ed04720b4c16680b703761b1c1cd41af85762394216842b0d62))))) (q (q (q (ReplayFast.packedGroup 6 0x84c10f8551051e0e1c1f180410509087e109810f12de150c3e5854f00e21e543dc87a3043e1c9c126855113e224cc3c486d90de609a6052810d0432055c331424d821e150c4ee87ca843f043c2a185530f95084e087876512de150c3e5854f0f7201c425185530e4e084436c8035050e1bcc0e985510f1108462a889e10f121534499840912820c0437989ef0be1051e26981870981043e0878563005618fc0a38743042613a41084213821e15d431f416f89ea05ba108c59b0ee9083e2118270821f1ddc2a7810e830325ac40882e0821f043c0a3c779028e1894170414790221de2087c777021e1dd40c086e70ee209ec3b98743041e1c6c2d786030bba051c108420f8aa61dda0ccc371035d051e373871b0e52084a087c779021e154c0c0821f028e08c4089824c828f043c2a9821f03021dc4394871b0aa21da437380710ed609ec17086ff094613a410785eb0a9a229c13481470f42066210fc7430aa21da4087818100e21dac3b8827b0e36066c17086ff094617ac2a6821f05220666306877b097a10442c1410f8aa209ec3b980710ed60ebc3b481810dce1dc40cc875909120c0408782118a9a1dea0ccc18100e21dac3b883e307d20f543b685530d9e0ac43734181830225ac170819b03020b844b5854d0ef61dd42ca88110e8506062a9893312de1fd40cc89330dfe25bc3ba82110e8611b42558595030108463ba866f0a9a22120ccc9330dfe25bc38d875903321b3c10886cf0eb21c6c038876b0ee209ec2a685510ef61da4208830110b6109c15b885309d21e841348742833312ac11f8573095615443b480710ed61dc4499896f060215343bd827b0ee60ebc1f3810f09021dd44db84e903ca066213dc27b0ef10ac6394871b04321c6c3678769028e2104086408d846e0232155c4d7115509ee457883f05c1070e25481c284e31094004424d806e1d6437380710ed61dc42a685510aa61dec3b4871b0e520c0420881d311a61b3c3008603046e16cc2ee83d3075227341d7809d018a047c10987428403115c22c89d90c7208ac1b584ca8353143c2888008832b12d40ca871303521dec1ee85ea83530e3c06484b5032a1c4c0c081a8832b12d411a857307ba1dec0ca85470f6106a63cb84010f4906061f185ea81130f644a883970ff6022402e417b8c9a1e1c36b83c10ec5057622c8457028a0bbc026415b81260e5a09fc8110ea504d614e8254817f0a74004405f902201841ad83f3045a017c0ad8135017e153c0d440bf893e07940bd405f80be01841ad8355045a017405f8181012207d401a854f0352127c493405f80c20d6c24c822d03f207dc045813500ba04fc250814a80bb017402f413f8a9e01841ad822d122e0d5405f839303f2022c0fb813505b60c2401a815d060e002409f81a98aaa25b209fc54f10020fb2030c22d1142253409f405f80c2017c0044181927e09320b6c351099102a625883e10aa600d4054818082c3145c28a800882bf10443ca412b8a921e0203ac1a900e9049620f858a824702943f08841074504860958160801720ec3f3800a82331044138410f8822260a07bc57f0bd502b6158800880ef15243c7406f811e23d2034c7810e96275439a40298ae21f22013c393072e0d6c29140158a8e1b3a006c72d0eb61b343ac82ab0e31002e10d88a880130054440800b001a0024013862d00520acc2cd862102d900a600a8122804f0054440854500ed0056014800d0016002405680150aa218ac2a785c90a9a17dc2c985950a0e01bc316861d004e09842f18481103a18042d983d300d2242c0384027801600340048893004e154c31340278016002400680ad002a153c2e484830a9a17dc30e859300de165431680050242204446885510c56009c100883b02ae083c0b986030bbe17742ff40a3819a043c14684130146046407b40c390ba11a2056c00d0016002430e819b11a21fd4423407791a22044358403189621ffa016c3e3058900a60148553005200b4018854d0bed00b601685df02be05b4004800b001a00a42a8862b004e27c40b985e3077201ba018c02900ee00b42ef8237047e0024005800d02be05b4018854f015a194c30e4077805a177c0af816d005201dc01883af001a002c00480270d7a153c06280c3012203bc30e8125010a194c056402d82be05b4004800b001a0ebc01485510c5600b401383c1077a178c162806e82bf057c2f18029001a002c00480270aa615342a885f70c560ee41e0806f0bbe05cc2ca862c82bf00a403b800d0016002446f85c704f618b40af86b084f70b7c014407780520ebc005800d001200b401386bd0c6e09ec31583b107660edc03785e30bbe0b1400a8077018a047c31682df8a9a16542fb40778016002400680290c6e09ec31583b70bbe08dc03b42c5895e245213dc55100510686047811b0181060e2bc81bb0ae900a60058009001a00a400a8881075e16342cc859b0bee1874037862d0aae18ac1da83c30c6e177c2bc811f04f625941c940299102002c00680090052150c31b402991020ebc014855b05bd00a60c18881075e003400580090166068432b80290aae10c20d0c3af0016003400482c50bbe0f0c31581a100510b161d78925125d060e44083af0016003400481830bc621ec1e3802900de06861628342830722041d7800b001a002401680270652) (ReplayFast.packedGroup 6 0xb0608b800885731ea434a87aa85670f642b942b190620a12151c049070a13ba150c00713210a460f2838710910a3e01580c7020d0a1e1f287fc84bb0a841518008849f253416782cd023a078c0264229841e162a0e3c459028a04f4044406d8a9e00ac2a98737038e1b8438a82290e72153439f85950e56093c364806d11be1cb40e985510e61093e0e3806d07c2093c46f825d0e6509361f088a6838f071c11d872b04521ce42a685950e7d071e03688df0e5a154c25587370ae615442a68933075e0f641f087310e7e1ccc01a83010b2e071c3958151049a00c439c406d80da08e439e427b87b2187c4f8825d806e05ca10cc3930af215d407981bb0d8d01b639f873d043201b439a425387b2097210cc2190e55093e11487390a9a09362c9873e80db20440364239847218942a6873b0a821cd211cc54d0e7608e42a682c30e75091e0798044847f13a44ab42398a8a1be2114c00d0e79086615f873d125616540068738841300042d185b90a1608e20a7c0171095002e243800a81cb106c42b4057802e015a045c563029d0176045805c81ab035402e40db81b60172043c08700b901f603e805c80230044072400f801e0392102c55912d901be03786d481ef00ac46f80f70a9a137c3c684e109ae11bc1ec811d11e503de26f854d01ed073e1ab875483871bcc0d5c7890db2074c3b241a581e203bc0fe4131827a04c20d0c455073503de26b897881af1f3c39e87270f121bcc0e186d8819308c44bc409981ae0172046c4e3011a003c04480c8811b1e34046854f00e2024c121408d8f1a153c038889704861e3407784ad09c2135c04c88df07b22562037c02b0bea1c340d281a107c2023407b83e112f20a641cb857900de15d2046c08d0a9a1f22046c1a50ea206842fa870d0aa61c8c1f0808d0a9e15fc4bc8299035612ac1cb808f0aea011400d41ab88ea1ed437884b9064622bc3de41a5834a1f1a0b9c551047a05ca0d2c5f50e1a152431287aa82e7047c0b98247057106861f0839283030244114407391d201cc31184c882cb098c40d82e306c20b52046c7c702ca1c3404683e9124a266a0b2c02b11be0592063c0c7096200ac1ec8573005608fc11a8243132223544b14107896208ec30f81e507ba02a4033838a818f00ac03484f7002e11bc4bc83d9132208ec003857281770584239407f801a1fda034c02b00d2183a03bc0f3036e07d414140698192000c2bc83e1128e073c12740418a3a147c00440158662250a009c301058220e2006c5530fea154403f8069002612c43fa84af006e01042a880c7002a01dc2db8069002612c43fa84af006e01042a880c7001a10442a6809a80d316dc034809d002612bc25887590dce1c6c3a180bb0aa21da205dc30105e221c43974069813a004c24d8771095e1fd43d38041096200dc2a880c7034901060cd80bb0026126c0d280bb00b2004c05d84b10082004c25780bb00d2154408386c503a61c02083c5490177004c257849b09621fd4376875d0f4e1c84369855103a61e0204ec38f005501fe3c0854903361c02006c551002612bc3fa807f10e2004c24d84b10fea003437687350f021c843a586130f4d003605d801309361fd42638059002612c424d84af006e0054006802b07c221c404e830111a6010203bc0770e05027630185dd0c0216cc18086c10752041c04e81a10c5e15d203fc75d00d3152437e40158026126c4728070801b004c258849b095e1fd400a854d001a15e447d8396801b21c4095800d0f06082200ac013095e126c25887f5075e0604438800d802a00343a0401580d201640958015098e074c129807f0dc106061d787f507b221c4034805900d209342a48218829b1524389412b82561c02032c06500c614a205dc5490e0101b62a486f88027004c2ba862f0af2218413e819b10e213643fa854d0a9e154c2a88215005623941cb83dd07b20f840d58205030218642eb80bb00d9004e2ba857910c2066c27887f50aa600ac2a7839707ba0e6c2b783e1006a188c009814c8103020402e427187ba00aa126c6f90a921cd210cc7010e0a1df437d88ef0d8902ee05d85490e021bec30a86c484230a9c16841818a9a1544204854f0b06060428489bc83031d3c2cb879c8083152436e402b8082272c08785430a961c3c419802a82df0a042bd404182de043c2a3804103021d2a020c16f021e151c02085950a9a1ec20b7c55102dd070e0528219107a2104452416f821e152c0b7870103861b141db896f008214ac2a988af0dee251437c854d0e26231414b824d080a10444d58702838705bc020852b021e152c0e186dd095627942a684428387043c2a5816f0386153438941c3808205bc087854b0e02070c4e9848f0a56153c3848071118e046438141c382de043c2a584a90a9a1c4c087854b008216542c986fb13621c120b7c16f10660104295886a82df05bc118828f1066153449e804082df153c08788330aa21e240b787650f7201c42a9872704221b6401a81d3050e1bca0b7c10f106612543dc84750eca010429585510f120ecc180816f0be21f9440e854d129105be0388795111615343e7408d895205bc0e18281011909363f9883c843f042c0d742138af20a043f54041821e152c020870d0f8e151c41987aa808301044b5819b05c1010608785430fea1f2c4b7854f0946)) (q (ReplayFast.packedGroup 6 0x204106856d088a15841f3803702e6045401484050836042c0848105018207a410a806d0b0618642eb85fd0dd2058c06280f704010316263895f05c9020608a83e7018a02042b940d1822a0f9c11b89e1018a02062978109089101d61f0802a80a7014c0154071838201d2029c3df01220ba41864051853609540e082ca809f10742108008804b047c143401f8d02007c01286250ca9007e00f867d0a8219b2012c6810aea007c33e859b0cf2066c27480510c9d00861ed81830af226641c9893b101e0a0a00fc01f0a9e19c200fc01f00421544330401f8042198400f80250cfa00ac2a285410d02193c336828507a21964323848507921f4430085ab062a0b740db4023845a0774253814304ee1392010c023004215343424023810219f2010c0d100e219940118021004a10441d485f10fca203433a804f0cfa11fc24284790cf2196433684d70faa00aa027c053004a008c0388665004210441d485f10fca11ac012802300e219940108411075217c43f2880d0cea0344027839f08c21404283867901b619b423d847d0cb2192c1f18387010a15cc158853c81b703dc433853706fe08ac26440d1810219f403886650046008401284670c0216cc1d4854d08221a12040c6810aea020433c819b09d20aa2040c6810b3619543128811055101c600b868500e219f4040858f0cd10206038867d01a2020434040d181a20ebc26740d180e219f4340808101a219641df84ce81a301c433e80170d0a03442c6867881a301c433e86810102008c012838711ca1104233865d080a18041da85b30741020623f84790cf21fd4336407188c20204340800380e20f6400140ab80e2090c1ec838713f603f407780ab09dd020600b868500a719a42c98679001a1a02027c025004611d423386010b66013c33e80210a9a1a1434080690cca10441d440518a9219b2027c04f0a8a193a027c4750046008401283a5076a0eec1e1865d0cd2266432340458132020201ec19f032e036c068833d009900ee20383bd111100e60b286b7062e013c028803b00a600e401e823f0c6a059435b86bb001a1acc17b869306221afc2c986a5008a1a2c13086970902141c03486a30232094c34d431182ca153435b41dd828607da0b2c05300a2013c01e803900760774022868b0a821aa418f86b3103e0592187c0d500990776188831f0d6613a435d408f87b6253c047895080d7083c22340458d76011435b803b007a013c0288053007201ac419831080d701140b286b6808b00ac35d80450d4a094c35d800d061d011635d804500d21a8a022c0450d2e01ac1dc831680d7011434b804f00a200ec0298039007a08fc31a86bb001a1acc24185510d3e077403543178aa21a7a022c6bb001a1acc02286a50b3e1a4c408868d0056237c18d40458d7605a4022854d0d7e1aec02780510076014c01c803d0b4a003435985950d26204418b430f8d260bdc359423f807600f4027805100a600e411f85a50a9e0c3a11fc323063e1acc2a1869b0d3208fc2aa86be847f0c7c35985910d2608fc35d43238a9e1ada18fc59b063e1aea18dc05300a2013c01e803900760c6a18fc6250d250c6e2a485a485ef165417b42e9929a0ba41ce43178a921a32188c5410b490c3e2a086b682cb151434641419342059209bc3d71015022622c813702820222021c0430c1d0c2644b84f8860f14342654303894e248a17fc3690456117217bc54d0d7d02ce24980b285d70a6c4e3833f110d0b8e46b81af07e90b5e24b80b2850b0bb40dbc39b01261fac175417f81be059620d83f882bf06dc079804c829b057c3c4414987c60b1a09ac01900ce08aa022c4a90cde011203fc07f02b100a601487c9001a1f3a014c52b005204d43d888af0f9d021e0438396826b14ac01487cf107e053208dc3e3046221b4171826302ca0524471825b026a047c04b882d01fa002205ec4cb099a0dac1a44045808a15d405c886a81371a1c2934045817202f41f189e10a9a026c02289788007000c03840458236011449d802a8237027401540bd817a0e041f180b90a9a09044668978817b0f8c22083e30ae6046c1f1836d0179046e17f8032817b0f8c2a78551065502e62578387060602e4025835b02fd02e618180b9050a0f8c2578573070e27ec22080bd022a046c1b6802d00120b5c41184f905ed0c0e14283e3095e15cc1c3891105ff02f422540b9850a0f8c2578573070e0bfc1cc80b912210bfe25785510a9e0a141f18573070e0bfc01680b9129d0bfe489806706de254a142c387095e0f8c019854f0aa20a1204dc8df005500a63e780290f62026c0a6409d84a6264414c801a8137026c04e877b032b26442bc857506b609fa014c7cf1066154c04e877b01360f643e787130bd612ac4a2854f04a600a204dc09d0f9e1e943bd87c9021a01a42a787bb01361bd40ca85510ece1e2c20484811099026e3dd80690f4a1f2408684830aa21e2c204809b109a1d9a04dc7f711be204404d410d85fe153c282406f80de1e443cf87850e1a1c8c4fa810c85ff15343e4854f0f861eea17ec7b90f8e140c3e042f392921ee2178c5410a8a1d543a582810df50b8620784130b710b7e18083c1113d0a0616f87eb01260a0443742df85c20b7c175c45d03ea15f2170c39b05bf0bbc13f857c85b70b9c22e42c58b361c32161c00d1309) (q (ReplayFast.packedGroup 6 0x1d9436085f10fca01ec4cb80370de612240ab80e0806f153c0028007000603940e8402d800a001c3d1400d8e2200162a6800700fe00b4006854d0aa2000c003840900f600a42a9854f000a189408685830c32175c2fe881100de00ac09580370a92110a01bc7a702f21ea415c83e1047a16bc3ae8573096a1bb2016c07b0a9a00a414b880700d9001e003802a803b069c028400787b2001c00e84a3005a0c24047845702760b9c043402d806e00b4003801d094600341ec80030a9a00a42a885530a9e090404480f709f20e5c07980ef089611141bf8405086a223c10a89a8806f00dc00e88df000e00341ec807b0aa2154c13d861f038500de003800d0a9e1ee2016c01d000e0f640ad80da803b001c006854f0f72001c00e8037001a0f6401682c7095e1d94003801d006e00b401c83d9058e11d44cc800d0aa21e2403d86d90602055c05283c1074900e6003801d006e00343794037896208d4159402d8a9e001c05c8553003a26640068551039d007616180078a9a001c4bc801d07b20e5c0ca85750af2091c04e401d87b200740c88396803b21ac003c54f04a6001c11d823d003a1ee42a888df0de606ac03d401d800e094c421400787b215cc23a8253000601ec2a680290aa2154c2a7800702d21ee40ab801d11be00dc0b98789029a0bcc3b288830db20f04061401d82d211d4129854f09721ebc2a682530006153c2a88029029a01ec3dc8157003a0bcc3688464803b01ec129854d02d200a414b806d023625ea003c2530de60f642b9847504a605d4255854d0052153c3b285510f12000c3ca87b908221f1c28388770a6a1b62001c54d0aa2153c02b8007008600e41ec802d12f2000c3798175047615cc2a8854f00ae001c021854d007200b44bc84ad07b2264412c82a10ada01cc474835b09fe149c46081bb0359000e0038039005a15442a7805702d2007400182590971000e0038039005a15442a78057008615343dc8169003a1b944bc806907b2090c03d80290aa615cc16982c7041a0fe4324840501ee186c001850701f6220c231401d8a9e154402b8039000e00b4021854d12f223ac00e8149130900762a7855100ae00e4003802d008623ac09b8991054213fc023801d130901a61ec89911362047c12c84b9063a112a01cc5510a9e015c00380430a9a11bc03f80e50de600e41f0824d127616d44d740398a9a15442a78057000e010c03d87b90f121a7436c815700721d9424482df0be21f9407040398a9e154402b80070086153423788df07ba04144c2400780d215442a780570a9a00a42a98081000e05644bc824313220f64063899512c602e406f88e901620fd42028417001226144cc82a30a46063c48c8221132e160c30c85fd1359007e00f803905c1019600f80390411005601c801f0029015600f803903ad014600f8054807f007c01c80ca8003007c0004027807200fa003c5510a9e015c0288393072e258c01380070ae608c411e88d4804f15442a7805700a20e4c1cb899512c60204034802703722412028c08100d215442a780570a9a0f642b5856f07ba11bc042839b00a220841fc83fd0cd606bc07f810b102614a4167853701e606ec31440518aa2153c02b806901020f642b583dd0a9a11bc042839b07c215bc2a9887f01362354046806501be098c028800905aa078c026833706f20d72032c5510a9e015c034808107b215ac1ee854d08de02141cd89b502e2204c0328536811b15442a7805707c201a404083d90ad60f742a6846f010a0e6c46a856f011a012c0dc8900811b15442a7805707c201a404083d907ba153423785530ade21fc04d80a901620ebc03d8029009a0d541fa84050f721e243b289970db202941d3408591d20b8c46b83f506c6066444c8537036a233a040c0690aa2153c02b854d0aa6237c040846f00fe128c12680850ade02341cd896305de21fc04d84f909ca01340d889e8813703b406c80d30e3a0b540e282bc811b02142b780690a9a020423784a30aa2153c02b807f049a0e4422b85c108b613ac27c80fd02be148c077844f1042087c167408580d21534040846f094615442a7805700fe09341c983970ae6258c11888d4810301a42a8854f00ae1534121899107b209644b182d3010203ac27c8978810303ac3fd8951027601f200ec54d06b601340dd81b9019207da001c54f0aa212b402b817f0012067401682430006153400e814f04161a9c17584cb067e07a40af809b00f900b62a8854f00ae0f644c8802d011a09643fd82ef055602240e38639017900b62a8854f00ae0f64016808509620acc05582350c9100b62a8854f00ae0f644c8802d1276031404088e6805b15442a78057132212b448983d9006600b432488e902b6235c0d4863a820b0564118811281fb15442a7805701fa04141fe896306aa0752082c5510a9e015c013856b0ade241c08284b3073618c403e82e30cf60fd2082c2ef08aa240207ec5510a9e015c484813d01fa09944b182e70132057207ec68908ad02a6258861f051e08ec0f2824d015200d4412407b8a9a00a42a98727001a01ec02cc6250e42204402c40e5820e187c11d81e50a220f7405440bd817a132c0d4814102760392040c5530a9e02040d440db8946034627c815c818b02144f880b88183122440e408187ce00dc2a8800d0a9a1404032811501a2) (ReplayFast.packedGroup 6 0x1e4201bc0030f2600dc03dc5450e0500f60ce8197007a002419c82d9061d01e61ac816c80ef0a6c05f407586fe0e14004894d12ba0a940ef83fa806f000c3c98795006e15043c74073823e0f6c47e894d061900b624b87f907ba23ac40c802d09d215544c6402d8aaa1fe41ee88eb00590166001872500b2151437b819b0e4d0166391872700061c942cd80590e2d01be20680dd0fea066c02b406d844622f2035c54d054a0a9c0358009023a0b241bf880509f218bc0a5406b854a0a9c004837f00d501a6112838506fe09741274061879a1fe202bc2a9137d0126182837d0651011e31c85d0807f019c03181ae805b25fc04587da802b0e5417780608003000c023898b0aea00040158047137e262c45787bf128a1cec0348793005a1edc31e84d10fd613a407387c50af2140c12f80f304fa1d4c06e89210f0e18cc3b186950bf6181400a818b09810056281832f0666170c3028147098200fc0c4824b051a0052023c00100da052c023852b00da052c024806d0296000409f806d029614ac2ba82bf01ba23341ad800100da052c015857904de1cec2ac899907260ebc1e580010dae1c94036814b00d21e4c3c3805707e223ba036c00110661f2a034c0010f9600040158069039226fa034c9610055015e00086d70e4a1e1c14586150baa170c125825f0af101264088414805b155401680490002000c4df881100ad012601680030aaa012427486250829015e00189bf03361052028c18b007d01262ba802c808f066c3e2403b812208cc0a181fa806b0c0415b400785de001a016c0010053000c3e540018aca000200fc4a7001b089c486400b83b60bd2000c001005a158c4c685590002158c016803b0a821ebc005840d131a262c0158557001a1e24393840d131a1d944c58049008e07fc37985a10db215540e987b8801b0034177894d07ee0132006c39b0055002e01687270002158c4c6885500761d942a087af131600ac04880930db213e440f85550de61ee40e985570f110006016803b0eca15043d78563131600a401585670ad2007c37980350e4e003417782e700a2020c048809300ba1b640268127005e00043c48557105e25340054001805a1b6439380a5000202ba005c563131615043d7813d0f9e25b40f184f9027206f445b87c103261ee4005873c80a3262c01582e705de1c9c379876512421e2402889a5129a051409e830d009a1b6408e80f503a603543dc85550f9e104406b4051805624844c5882f133215540e740018b7e00042de400d805a007c37985690ace00b421b800d0e4e00ec3b28563131600ac4cc839b0db2020c01780a5015e174c2df85bd02a6000627385ed000100d60168563040a158c016898b003e1bcc2b3803b0a821ebc196802b006a015c11288a1009a0bbc02840578ac600b42ac882e806b262c3b2802b0096011c0a284ed03020bd445b86d9105e1ee4017805705ba277c01a80690a7606cc1c884ee80d31d941ba837f063217942f68069024a162c20289b280d30abc05640358db200ac280852f006a0f2c0f840358eca1e2444180c10bf2236200fc541005a1ebc2b1898b003e089c48684a70409007e2b1802d131615043d781430ace10dc01d876500520cb40158727003e266436c803500ae0bbc026806101261d540fe8921056a097c3c4873d00d223bc14585d507e2232a01ac5410f5e158c4c5802b0f8e0dcc030822d05de157c24c800d0f821ee4052869510b2213a00fc0470096262c0a1802b00c226641b98035094e13e40f088b7027605f40b3853880030e7c016803b0eca1b641e4864100521c9c07180a507e206fc48180790002007a034c1430cfe0ad439386150e790036015800d0725015e015805707350146275805080af00ac04984f908ba05140268051870a0d7201dc03b0a8200b43d7802b05da158c1cd898b0056024c27c8855008b23ac015403b8a8200b43d785630075010e049897d009900ee01582ed0faa1f3442a402d805a00ac14085790a8a00b42ba87eb09d209f4386859b0df500e603b845c806f09e4109857c806315042cd87aa805b0aa42a088110e96166c0cd87aa805300a42ba8029005600b44b081c9055100b62a085450e06084c3c740298a82158c196802b13161ebc3ca8017005225b441784f90966056c22a87ee80530fd42a087af0ac6262c015802d121200c401b8093005100de2b18017005615043d7898b07360bbc02688a1105d00c609e802b03e607bc1cb839b05da0bbc173804d0132011407a83ab016a10ec1f6402d8ac615043d7898b008e00a6015890902ba051413280b305ae01341c9835d08720e22006c78907961e8a003c4eb08bd001640f814309f2069422340038a9a001c0028159000a15443c4854d000a1544003807b0a9e003400187b90f4600a403a86d9005a220c01a81c300760544018846e8053001c0028003001a15342a8807b0a9e00a43b2802d800e00143d181ed08021de446f898480531ee418985490f5e00b40e1823b005100b611e802988de128c2b94003800600143ca400d801a001c002854d08de08c40148271022500a6118854d000600142a88007081200a42a9854f005a1ee43b286c10be217bc3f28619006e257c2c187af051203ec251826304ae15cc47182cf016e21fa01bc54d0aa2000c00384090a9e0014014802d0f72)))) (q (q (ReplayFast.packedGroup 6 0x1e2006c08d0016003403c8223043a00e400f8058801b026400e80a08017002c2aa80990016028c04680a1003601240068051077e00c40118015003a026a011c55d00150036051808d0142002c006802a8037156c00540158056026434c894d0926004c026809300b6006c0fc8397045e156c03d401393be0262006c099004a017c148400b8056008c013801300f2002c00680a700d602bc02880490ab201640e98875007217c43f28031002a0272013c00d005602fc01840238aae002a009c019011e003600580130046003401880450ab2155c055401981322664015400d8046004c044806b0016009c03c8031001a016400c804500a2155c01a8048804f0264018803b0055008e001801380d6002c009855900b2009c03c8023007200c4022805103a600ac0278048804702640118030804f026400ec0730055004e04c82bf00d6002c00b807f006e14ac04380650086014424283c7006211340118039002601e4017855900b2055c02a801d0bb2080c01382930b96179c029401d805e0f1c24285cd0bd21f940b5806d06ee055400e405588160212013c3c702ae00bc2428203040e0a4c14a809f004e119c30086030b5616b4029c37702d6007403640278c0a00040408055031604a426184030266009a009c051078e1214043855900b2055c01580b30092101c0094043813201940358087008601e401880230072156402c802b00c209a4024400d894e003404c404380a60262005c08d014600ac04c8031004600e403580a1009e23ac03980090092014403c81d300b1002604c822500d2228427c800b05de040c1cd835d00ba0cd422e825d03ea0b3c16681170011006e00d80b709f2010c04c82ef05ce114c05a4043813211741cd804300ba0e1403784508037026408e8277012603d41cd805b003502de0688098809f02641e5815b12a2012c0058275028a13e40f182db037a04bc4d280bd009e209c1608444802b005404c40b580ba2692059c3d1013102c627c88910099026e02b809b009201e4091805880330064339401f8032007a057c019110502b600c82fc8157006412840a7803202c2051c0190159028600c80aa813b00642c3409b803203ea04cc0190141025600c809c811f006404d408d80320252040c0190c8101fe00c87c080530064014407980321b6203bc0190f8d01ae00c87b880cb00643d1405780321f3a028c0190ec9012600c8788807b00643d7403980321bca01bc0190e7900c600c80ae804304740104025893a0f5c01289b900660584024887d0013077c004402184ce01dc16840198032204404c801880370b9c01b40198056006c00c88af00ad006e0018021003215e40c183d704320e74176829900360a0c1c380f1089500860018019006201ac2ab803900b2151401040398ab200c605b87f50032015a010c08d0af2097c00c8021010e020403c806b00fe023c05a803d014a015c4a282390c2a0a2c47780a30baa176c20785c30b66092c1248903019e062c0324019818600e4059883f00320304043819b0af2029c4cc8575119a05bc12f823909a20d641a680590062014404040318062022201cc0390af103161568010807309fc13784f305de00e41cd4051811a0a2c047803d09de0f2c1eb807900fe18542ea8001056e170c30284c305f6014412540198032030e2ac80c1833602da00cc019133202ce0cd80b28117022c3ec40bf91d602cc31288eb013502f602e815b026206344a840bb83be073429d404783f207f40a18090805b00b434c8493017a15744a588b7008e0a7414d8161024202ec1858536808f124c45b888d017a011c12b80d502b902f61738456804f0d3c013860709a902e612d81e7010501ae02b806b0fea0282035c0990df60b1403540998142189402b408b8d42022a007c3ef001d00461f78010806f026401b406f867600da036c49100d9012624e80488007000c03740578006015a05bc003082902d6001817a8167000c06e40b180060dca057c003029502b6001896c8157000c4c640a9800623c2050c0031315027600189888137000c42a4095800620ba048c0030489023e001863c811b000c3a9408180061efa03fc0030ec501ee00183ec80f3000c3c3406b80061c3a01ec0030dad005e00180170ca6052a00cc003042e1c940bb8752802f143400b84d7011a132400c803d060601ac4e2822906d210944b8822b00ea1942035c01900d600f600c850d09ae1324046801712b60dfc115803d13d60024156891e807b006428684d7011a256c1bf84c9002e0e141a4858b0872020401540198006006403d840d011a143426b86a1099200f400b829f0606200c4e2810105fd0066001808f0a1a135c264808d002e0244252881300f2006422e8353134e01fc4e288f90642189402688a1131501fe28684d70992005c0468091094a01fa03cc50d09ae132400b808d012212940e581c100f1024626b8459026a2372047c5570a1a135c264808d002e0da401f822b1235023626b83068117132c01e84c8803f000c4c5801f06cd0226001875305e200aa043c017006d01460c38050810b04440508295019a081c2eb85a6810704b404a40818fa60e4a03fc81312b501ee28684d90aee251c13987e90c7501e6286858b0a7623fc03c81ea806f000c3c9807b006e066c3ca403780061e4c01b87470b36) (ReplayFast.packedGroup 4 0x1312008c00b006200242ac8003012200640438047007600bc00d80110172031403e4011810e095412b81a300fa018c0084013853e017c00f801300da010407c82108027007c029878c801f002c004829f00c2017c00f80310006005c2ab800f012e016c013804510e6020c2c5806703be0f3c01f843d004213e44b8400f8012005c005829f00c2017c04380310006004c07480f910fe13e4007801100d202ec0d1805d0089004e00f82d1079e078c0418027005e1912004c02b011a00c400480a3001600d400f84930d32004c026855b005e00b40d08026801302340358057000601e4018800b006a00e404a80a3001223ac027805900a2074c02440198096007402a4007802a129c037800709f200bc021400d8aae0122001c019001a000a037c81f013101b60458098808f011c04c406980ea0262002c00501310186496809880b7016c04c405f9006026202ec05d0131015648e809880a70aec04c404583b20262021c2b5013100ee0548098806f246404c4035871a0262017c0930131009e0fe8098804b09ac04c402384da026200fc263013100760a28098803704f404c401582860262006c0990016270c015400b802a00340058559003500560158099003a002c018803b002900762ac800d801a028a00dc0390436016200ac059043a)) (q (ReplayFast.packedGroup 2 0xf423c806a800300242aa802b001a0004053400d80120034018800b0002003c0038011006e0bbc03580090ab2016401c8157000600cc03c83c3014a074c1d2805105f212944eb400f8002002400b80a6800301ac005800900620a7c01a800f00c200e40c28071002601fc2ac80ad00b221142fd86050002) (q (ReplayFast.packedGroup 1 0xe40288007002a043c0078027012e10040f38065041e0e1c0024011801a0004005806b090e00e401a808c801f000423a800b004a008c058400d8002) (ReplayFast.packedGroup 0 0xa4000855500110006000800300160034008808700d611fc243848500ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  intro h46 h58 h64 h123
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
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
  have u62 := (R u64 (R u58 (R u46 Z3170 46) 58) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1322,(R u46 Z2330 46),Z3791⟩,⟨(R (R Z417 u89 89) u105 105),Z1526,Z2653,(R Z3975 u62 62)⟩,⟨(R u71 Z723 71),Z1754,Z2806,Z4053⟩,⟨Z1002,Z2048,(R u64 Z3221 64),Z4125⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1394,Z2415,Z3910⟩,⟨Z480,Z1565,Z2682,Z3996⟩,⟨Z786,Z1841,Z2853,Z4070⟩,⟨(R Z1051 u69 69),(R (R Z2191 u41 41) u59 59),Z3317,Z4144⟩⟩,⟨⟨(R u70 Z271 70),Z1422,(R (R Z2482 u110 110) u128 128),(R Z3935 u62 62)⟩,⟨Z575,Z1595,(R (R Z2722 u49 49) u61 61),Z4014⟩,⟨Z884,Z1889,(R u58 (R u57 Z2948 57) 58),Z4090⟩,⟨(R u71 Z1139 71),Z2232,Z3437,(R Z4160 u62 62)⟩⟩,⟨⟨(R u71 Z310 71),Z1482,Z2594,Z3959⟩,⟨Z625,Z1722,Z2785,Z4034⟩,⟨Z945,(R u71 Z1991 71),(R u123 Z3050 123),Z4109⟩,⟨Z1202,Z2265,Z3613,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1347 u59 59),Z2385,Z3830⟩,⟨Z454,Z1534,Z2657,Z3980⟩,⟨(R u71 Z730 71),Z1786,Z2817,Z4057⟩,⟨Z1019,Z2059,(R u123 Z3256 123),(R Z4130 u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1404,Z2420,Z3918⟩,⟨Z521,Z1573,Z2687,Z4001⟩,⟨(R (R Z814 u25 25) u49 49),Z1850,Z2858,Z4076⟩,⟨(R u70 Z1086 70),(R (R Z2196 u41 41) u59 59),Z3335,Z4148⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1450 u25 25) u61 61),(R Z2486 u128 128),Z3944⟩,⟨Z580,Z1621,(R (R Z2747 u113 113) u125 125),Z4018⟩,⟨Z894,(R Z1900 u69 69),(R u58 (R u57 Z2955 57) 58),Z4094⟩,⟨(R u71 Z1148 71),Z2243,Z3479,Z4164⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1511,(R Z2619 u59 59),Z3963⟩,⟨(R u70 Z661 70),Z1730,Z2790,Z4038⟩,⟨Z951,(R u71 Z1999 71),(R u64 (R u58 Z3065 58) 64),Z4113⟩,⟨Z1212,Z2269,Z3656,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1378,Z2394,Z3868⟩,⟨Z463,Z1541,Z2667,Z3986⟩,⟨Z746,Z1798,Z2836,(R Z4061 u62 62)⟩,⟨Z1034,Z2158,(R u64 Z3271 64),Z4136⟩⟩,⟨⟨Z187,Z1414,Z2432,Z3925⟩,⟨Z552,Z1579,Z2691,Z4006⟩,⟨(R (R Z840 u89 89) u113 113),Z1866,Z2892,Z4080⟩,⟨(R u70 Z1095 70),Z2224,Z3373,Z4152⟩⟩,⟨⟨(R u7 Z286 7),Z1462,Z2580,Z3948⟩,⟨Z609,(R Z1637 u128 128),Z2753,Z4022⟩,⟨Z898,(R u70 Z1935 70),(R u123 (R u121 Z3028 121) 123),Z4098⟩,⟨(R u71 Z1155 71),Z2253,Z3545,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1516,Z2630,Z3967⟩,⟨(R u70 Z673 70),Z1741,Z2794,Z4044⟩,⟨Z986,(R u71 Z2004 71),Z3098,Z4117⟩,⟨Z1307,Z2291,Z3721,Z1307⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1383,Z2411,Z3883⟩,⟨Z471,Z1561,Z2677,Z3992⟩,⟨Z777,Z1825,Z2840,Z4065⟩,⟨Z1041,(R (R Z2167 u105 105) u122 122),(R u64 Z3281 64),Z4140⟩⟩,⟨⟨(R u6 Z255 6),Z1418,Z2466,Z3930⟩,⟨Z567,Z1584,Z2696,Z4010⟩,⟨Z876,Z1881,(R Z2907 u128 128),Z4086⟩,⟨(R u70 Z1102 70),Z2228,Z3385,(R Z4156 u62 62)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1478 u125 125),(R (R Z2589 u113 113) u122 122),Z3955⟩,⟨Z616,(R u65 Z1673 65),Z2781,(R Z4030 u62 62)⟩,⟨Z926,(R u70 Z1947 70),(R u123 (R u121 Z3038 121) 123),Z4102⟩,⟨Z1191,Z2261,Z3577,Z1191⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1520,Z2649,Z3971⟩,⟨(R u71 Z714 71),Z1746,Z2801,Z4049⟩,⟨Z996,Z2040,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),(R Z4121 u62 62)⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3784,(R (R Z1318 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1344 u25 25) u59 59),(R u46 Z2333 46),Z3792⟩,⟨Z421,Z1528,Z2654,(R Z3976 u62 62)⟩,⟨(R u71 Z726 71),Z1775,Z2807,Z4054⟩,⟨Z1003,Z2049,(R (R Z3237 u59 59) u61 61),Z4126⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1395,Z2416,Z3912⟩,⟨Z481,Z1566,Z2684,Z3997⟩,⟨Z787,Z1842,Z2854,Z4073⟩,⟨(R Z1053 u69 69),(R (R Z2193 u41 41) u59 59),Z3319,(R Z4145 u62 62)⟩⟩,⟨⟨(R u70 Z272 70),Z1423,(R Z2483 u110 110),(R Z3936 u62 62)⟩,⟨Z577,Z1614,(R (R Z2725 u49 49) u61 61),Z4015⟩,⟨Z886,Z1890,(R u58 (R u57 Z2949 57) 58),Z4091⟩,⟨(R u71 Z1142 71),Z2233,Z3439,Z4161⟩⟩,⟨⟨(R u71 Z311 71),Z1508,(R (R Z2615 u49 49) u59 59),Z3960⟩,⟨(R Z627 u69 69),Z1724,Z2786,Z4035⟩,⟨Z948,(R u71 Z1993 71),Z3052,Z4110⟩,⟨Z1204,Z2266,Z3620,Z1204⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u123 Z1366 123),Z2386,Z3854⟩,⟨Z457,Z1535,Z2658,Z3981⟩,⟨(R u71 Z732 71),Z1794,Z2819,Z4058⟩,⟨Z1022,Z2060,(R (R Z3261 u125 125) u128 128),Z4131⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1405,Z2422,Z3920⟩,⟨Z525,Z1575,Z2688,Z4002⟩,⟨(R u65 Z821 65),Z1851,Z2859,Z4077⟩,⟨(R u70 Z1089 70),Z2203,Z3337,Z4149⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1451 u25 25) u61 61),(R (R Z2487 u110 110) u128 128),Z3945⟩,⟨Z590,Z1634,(R (R Z2748 u113 113) u125 125),Z4019⟩,⟨Z895,(R Z1901 u69 69),(R u58 (R u57 Z2956 57) 58),Z4095⟩,⟨(R u71 Z1150 71),Z2250,Z3509,(R Z4165 u62 62)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1512,(R (R Z2620 u49 49) u59 59),Z3964⟩,⟨(R u70 Z664 70),Z1731,Z2791,Z4040⟩,⟨Z975,(R u71 Z2000 71),(R u123 Z3086 123),Z4114⟩,⟨Z1214,Z2271,Z3658,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1380,Z2395,Z3875⟩,⟨Z466,Z1545,Z2674,Z3989⟩,⟨Z771,Z1799,Z2837,Z4062⟩,⟨Z1035,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u64 Z3272 64),Z4137⟩⟩,⟨⟨Z188,Z1415,Z2433,Z3926⟩,⟨Z553,Z1581,Z2692,Z4007⟩,⟨Z846,Z1869,Z2895,Z4082⟩,⟨(R u70 Z1097 70),Z2225,Z3380,Z4153⟩⟩,⟨⟨(R u7 Z287 7),Z1468,Z2583,Z3950⟩,⟨Z610,(R Z1638 u128 128),Z2757,Z4025⟩,⟨Z900,(R u70 Z1938 70),(R u123 (R u121 Z3029 121) 123),Z4099⟩,⟨(R u71 Z1156 71),Z2255,Z3572,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1517,(R Z2643 u113 113),Z3968⟩,⟨(R u70 Z676 70),Z1742,Z2796,(R Z4046 u62 62)⟩,⟨Z987,Z2005,(R (R Z3104 u122 122) u128 128),Z4118⟩,⟨Z1309,Z2317,Z3722,Z1309⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1384,Z2412,Z3904⟩,⟨Z472,Z1562,Z2678,Z3993⟩,⟨Z778,Z1836,Z2841,Z4066⟩,⟨Z1043,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u64 Z3282 64),Z4141⟩⟩,⟨⟨(R u6 Z256 6),Z1419,Z2468,Z3932⟩,⟨Z569,Z1585,Z2697,(R Z4011 u62 62)⟩,⟨Z878,Z1883,(R Z2909 u128 128),Z4087⟩,⟨(R u70 Z1103 70),Z2229,Z3403,Z4157⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1479 u89 89) u125 125),(R (R Z2591 u113 113) u122 122),Z3956⟩,⟨Z618,(R (R Z1687 u105 105) u113 113),Z2782,Z4031⟩,⟨Z928,(R u70 Z1950 70),(R u123 (R u121 Z3039 121) 123),Z4103⟩,⟨Z1193,Z2262,Z3578,Z1193⟩⟩,⟨⟨(R u65 Z396 65),Z1522,Z2650,Z3972⟩,⟨(R u71 Z717 71),Z1748,Z2802,Z4050⟩,⟨Z999,Z2042,(R (R (R Z3209 u110 110) u122 122) u125 125),Z4122⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z2326 u110 110) u125 125),Z3786,(R (R Z1319 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1345 u25 25) u59 59),Z2382,Z3803⟩,⟨Z450,Z1532,Z2655,Z3977⟩,⟨(R u71 Z727 71),Z1778,Z2808,Z4055⟩,⟨Z1004,Z2051,(R u123 Z3254 123),Z4128⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1402,Z2418,Z3914⟩,⟨Z484,Z1569,Z2685,Z3999⟩,⟨Z789,Z1848,Z2855,Z4074⟩,⟨(R Z1054 u69 69),(R (R Z2194 u41 41) u59 59),Z3320,Z4146⟩⟩,⟨⟨(R u70 Z273 70),Z1426,(R (R Z2484 u110 110) u128 128),Z3938⟩,⟨Z578,Z1618,(R (R Z2726 u49 49) u61 61),Z4016⟩,⟨Z889,Z1892,(R u58 (R u57 Z2950 57) 58),Z4092⟩,⟨(R u71 Z1144 71),Z2235,Z3462,Z4162⟩⟩,⟨⟨(R u71 Z312 71),Z1509,(R (R Z2616 u49 49) u59 59),Z3961⟩,⟨(R Z628 u69 69),Z1725,Z2787,Z4036⟩,⟨Z949,(R u71 Z1994 71),(R u64 (R u58 Z3063 58) 64),(R Z4111 u62 62)⟩,⟨Z1207,Z2267,Z3652,Z1207⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1375,Z2388,Z3861⟩,⟨Z459,Z1537,Z2663,Z3983⟩,⟨Z739,Z1796,Z2834,Z4059⟩,⟨Z1031,Z2062,(R u64 Z3269 64),Z4132⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1412,Z2424,Z3922⟩,⟨Z526,Z1576,Z2689,Z4003⟩,⟨(R u65 Z824 65),Z1852,Z2888,Z4078⟩,⟨(R u70 Z1091 70),(R Z2218 u105 105),Z3339,Z4150⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1456,Z2541,Z3946⟩,⟨Z596,(R Z1635 u128 128),(R (R Z2751 u113 113) u125 125),Z4020⟩,⟨Z896,Z1905,(R u123 (R u121 Z3026 121) 123),Z4096⟩,⟨(R u71 Z1152 71),Z2251,Z3512,Z4166⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1513,(R u123 Z2625 123),Z3965⟩,⟨(R u70 Z667 70),Z1733,Z2792,Z4041⟩,⟨Z976,(R u71 Z2002 71),(R u123 Z3087 123),Z4115⟩,⟨Z1269,Z2274,Z3716,Z1269⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1381,Z2409,Z3881⟩,⟨Z468,Z1546,Z2675,Z3990⟩,⟨Z772,Z1823,Z2838,Z4063⟩,⟨Z1037,(R (R Z2165 u105 105) u110 110),(R u64 Z3273 64),(R Z4138 u62 62)⟩⟩,⟨⟨Z189,Z1416,Z2434,Z3927⟩,⟨Z563,Z1582,Z2693,Z4008⟩,⟨Z873,Z1879,Z2904,Z4083⟩,⟨(R u70 Z1099 70),Z2226,Z3382,Z4154⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1476 u89 89) u125 125),Z2586,Z3953⟩,⟨Z612,(R Z1639 u128 128),(R Z2779 u62 62),Z4028⟩,⟨Z905,(R u70 Z1941 70),(R u123 (R u121 Z3036 121) 123),(R Z4100 u62 62)⟩,⟨Z1158,Z2257,Z3574,Z1158⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1518,Z2647,Z3969⟩,⟨(R Z682 u110 110),Z1743,Z2797,Z4047⟩,⟨Z988,Z2011,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),Z4119⟩,⟨Z1312,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3724,Z1312⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1385,Z2413,Z3906⟩,⟨Z474,Z1563,Z2679,Z3994⟩,⟨Z781,Z1837,Z2846,Z4067⟩,⟨Z1045,(R (R Z2169 u110 110) u122 122),(R u64 Z3283 64),Z4142⟩⟩,⟨⟨(R u6 Z257 6),Z1420,Z2470,Z3933⟩,⟨Z570,Z1586,Z2698,(R Z4012 u62 62)⟩,⟨Z880,Z1884,(R Z2910 u128 128),(R Z4088 u62 62)⟩,⟨Z1105,Z2230,Z3432,Z4158⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1480 u89 89) u125 125),(R (R Z2592 u113 113) u122 122),Z3957⟩,⟨Z619,Z1693,Z2783,Z4032⟩,⟨Z931,(R Z1952 u110 110),(R u123 (R u121 Z3040 121) 123),Z4106⟩,⟨Z1194,Z2263,Z3579,Z1194⟩⟩,⟨⟨(R u65 Z399 65),Z1523,Z2651,Z3973⟩,⟨(R u71 Z720 71),Z1749,Z2804,Z4051⟩,⟨Z1000,Z2043,(R (R (R Z3210 u110 110) u122 122) u128 128),Z4123⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3787,(R (R Z1320 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1346 u25 25) u59 59),Z2383,Z3817⟩,⟨Z451,Z1533,Z2656,Z3978⟩,⟨(R u71 Z729 71),Z1784,Z2811,Z4056⟩,⟨Z1013,Z2054,(R u123 Z3255 123),Z4129⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1403,Z2419,Z3916⟩,⟨Z501,Z1570,Z2686,Z4000⟩,⟨Z792,Z1849,Z2857,(R Z4075 u62 62)⟩,⟨(R u6 Z1069 6),(R Z2195 u59 59),Z3321,Z4147⟩⟩,⟨⟨(R u70 Z277 70),Z1428,(R (R Z2485 u110 110) u128 128),Z3943⟩,⟨Z579,Z1619,Z2742,Z4017⟩,⟨Z892,Z1895,(R u58 (R u57 Z2954 57) 58),Z4093⟩,⟨(R u71 Z1146 71),Z2240,Z3463,(R Z4163 u62 62)⟩⟩,⟨⟨(R u71 Z313 71),Z1510,(R (R Z2618 u49 49) u59 59),Z3962⟩,⟨Z633,Z1727,Z2788,Z4037⟩,⟨Z950,(R u71 Z1997 71),(R u64 (R u58 Z3064 58) 64),Z4112⟩,⟨Z1210,Z2268,Z3653,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1377,Z2393,Z3866⟩,⟨Z460,Z1538,Z2666,Z3984⟩,⟨Z745,Z1797,Z2835,Z4060⟩,⟨Z1032,Z2117,(R u64 Z3270 64),Z4133⟩⟩,⟨⟨Z161,Z1413,Z2430,Z3924⟩,⟨Z551,Z1578,Z2690,Z4004⟩,⟨(R u65 Z830 65),Z1860,Z2891,Z4079⟩,⟨(R u70 Z1093 70),Z2223,Z3372,(R Z4151 u62 62)⟩⟩,⟨⟨(R u7 Z285 7),Z1457,Z2579,Z3947⟩,⟨Z599,(R Z1636 u128 128),(R (R Z2752 u113 113) u125 125),Z4021⟩,⟨Z897,(R u46 (R u6 Z1925 6) 46),(R u123 (R u121 Z3027 121) 123),Z4097⟩,⟨(R u71 Z1153 71),Z2252,Z3515,(R Z4167 u62 62)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1514,Z2627,Z3966⟩,⟨(R u70 Z670 70),Z1736,Z2793,Z4042⟩,⟨Z984,(R u71 Z2003 71),(R u123 Z3088 123),Z4116⟩,⟨Z1306,Z2276,Z3719,Z1306⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1382,Z2410,Z3882⟩,⟨Z469,Z1547,Z2676,Z3991⟩,⟨Z775,Z1824,Z2839,Z4064⟩,⟨Z1039,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u64 Z3274 64),Z4139⟩⟩,⟨⟨Z190,Z1417,Z2435,Z3928⟩,⟨Z566,Z1583,Z2694,Z4009⟩,⟨Z875,Z1880,(R Z2906 u128 128),Z4084⟩,⟨(R u70 Z1100 70),Z2227,Z3384,Z4155⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1477 u89 89) u125 125),(R (R Z2588 u113 113) u122 122),Z3954⟩,⟨Z613,(R u65 Z1670 65),Z2780,Z4029⟩,⟨Z907,(R u70 Z1944 70),(R u123 (R u121 Z3037 121) 123),Z4101⟩,⟨Z1187,Z2260,Z3575,Z1187⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1519,Z2648,Z3970⟩,⟨Z709,Z1744,Z2800,Z4048⟩,⟨Z994,Z2016,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4120⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z2324 u105 105) u110 110),Z3763,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1386,Z2414,Z3908⟩,⟨Z477,Z1564,Z2680,Z3995⟩,⟨Z784,Z1839,Z2847,Z4069⟩,⟨Z1048,Z2170,(R u64 Z3284 64),Z4143⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1421,Z2479,Z3934⟩,⟨Z574,Z1587,(R (R Z2721 u49 49) u61 61),Z4013⟩,⟨Z882,Z1886,(R Z2911 u128 128),Z4089⟩,⟨(R u7 Z1127 7),Z2231,Z3433,Z4159⟩⟩,⟨⟨(R u71 Z309 71),Z1481,(R Z2593 u122 122),Z3958⟩,⟨Z622,Z1721,Z2784,Z4033⟩,⟨Z939,(R u71 Z1988 71),(R u123 (R u121 Z3041 121) 123),Z4107⟩,⟨Z1198,Z2264,Z3591,Z1198⟩⟩,⟨⟨(R u65 Z405 65),Z1525,Z2652,Z3974⟩,⟨(R u71 Z721 71),Z1752,Z2805,Z4052⟩,⟨Z1001,Z2045,Z3211,Z4124⟩,⟨(R Z1321 u122 122),(R (R Z2328 u105 105) u125 125),Z3789,(R Z1321 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
