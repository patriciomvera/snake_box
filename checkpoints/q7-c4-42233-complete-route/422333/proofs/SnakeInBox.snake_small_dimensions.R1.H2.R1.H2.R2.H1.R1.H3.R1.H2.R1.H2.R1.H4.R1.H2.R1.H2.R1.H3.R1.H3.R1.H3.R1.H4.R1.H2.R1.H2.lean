import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s1977156 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 12080021509) (lf 548883) (lf 548883)) (lf 3557187619) (lf 66526963769431) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 10201071640) (lf 1220629) (lf 1220629)) (lf 69823350956063) (lf 9298167940976811278492) (lf 14093889002893308969054)) (node (node (lf 12684861589) (lf 125356808634426) (lf 12684861589) (lf 12684861589)) (lf 99135754527523827993837576) (lf 107598678076773038304280644) (lf 3260687)) (node (node (lf 95668720124038) (lf 126459138850916) (lf 95668720124038) (lf 95668720124038)) (lf 1712209) (lf 59930565189709) (lf 3391835))) (node (node (node (lf 1122437) (lf 16107044869) (lf 1122437) (lf 1122437)) (lf 93696104730988573316399126) (lf 136903762043033) (lf 8389566549)) (node (node (lf 17044108140563) (lf 524328) (lf 17044108140563) (lf 17044108140563)) (lf 13624713411) (lf 69825364418591) (lf 70927023841345)) (node (node (lf 14966579355) (lf 16643981376) (lf 14966579355) (lf 14966579355)) (lf 1663051) (lf 108203214782563847118798886) (lf 3162411)) (node (node (lf 129204361715875) (lf 138554572243056) (lf 129204361715875) (lf 129204361715875)) (lf 8855446076609906933904) (lf 139104396091621) (lf 3506533))) (node (node (node (lf 630813) (lf 14362001415) (lf 630813) (lf 630813)) (lf 34638710399019) (lf 14967087323) (lf 17181909224)) (node (node (lf 972861642219094152) (lf 109963242962996) (lf 972861642219094152) (lf 972861642219094152)) (lf 117111747322053) (lf 53332690051153) (lf 141304359002361)) (node (node (lf 1008894837687255184) (lf 123159530176596) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 6241755205) (lf 57731273269289) (lf 3178821)) (node (lf 15906349229) (lf 102762974708232082422267924) (lf 62129856897071) (lf 3457393))) (node (node (node (lf 663569) (lf 524305) (lf 663569) (lf 663569)) (lf 68723839311901) (lf 68725987057741) (lf 70926889558077)) (node (node (lf 981871590655615122) (lf 14362001462) (lf 981871590655615122) (lf 981871590655615122)) (lf 98530627489893313900199942) (lf 9445746397716005191888) (lf 3416479)) (node (node (lf 55528894308389) (lf 139652339056726) (lf 55528894308389) (lf 55528894308389)) (lf 6375989323) (lf 1080992019110461640) (lf 3342667)) (node (lf 16040452267) (lf 103367511432038939215151126) (lf 9372026984762365821102) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 12483338298) (lf 1597573) (lf 1597573)) (lf 3959840803) (lf 53332287332425) (lf 958515)) (node (node (lf 46732801155093) (lf 119856968712216) (lf 46732801155093) (lf 46732801155093)) (lf 69823216672799) (lf 53332690034767) (lf 115457138711701987074490430)) (node (node (lf 2214846487) (lf 136351925076026) (lf 2214846487) (lf 2214846487)) (lf 128106595147973) (lf 107598678076771388835266596) (lf 3195157)) (node (node (lf 7046766631) (lf 138553766936676) (lf 7046766631) (lf 7046766631)) (lf 62127843418185) (lf 68727060930661) (lf 3318163))) (node (node (node (lf 73735) (lf 16912523388) (lf 73735) (lf 73735)) (lf 4362526761) (lf 119311307448473) (lf 7852433461)) (node (node (lf 47832447049751) (lf 14630469672) (lf 47832447049751) (lf 47832447049751)) (lf 46734143692867) (lf 140202833862875) (lf 70927023743073)) (node (node (lf 8191210140627843104918) (lf 117661166649416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12175256455500821782594) (lf 131407277777095) (lf 3309873)) (node (node (lf 3288703019) (lf 139654889193596) (lf 3288703019) (lf 3288703019)) (lf 5704933395) (lf 139104127590605) (lf 3457383))) (node (node (node (lf 1679533) (lf 15704580202) (lf 1679533) (lf 1679533)) (lf 11584834534455804051482) (lf 1810525) (lf 2089213)) (node (node (lf 50029859676187) (lf 123157382692916) (lf 50029859676187) (lf 50029859676187)) (lf 7822338331541218279556) (lf 106390194929471084095537232) (lf 141304224751841)) (node (node (lf 2886000675) (lf 131955623329876) (lf 2886000675) (lf 2886000675)) (lf 15906480331) (lf 57731139051561) (lf 3211591)) (node (lf 3288719399) (lf 119311307415701) (lf 69826438291535) (lf 3391859))) (node (node (node (lf 1712273) (lf 14362001425) (lf 1712273) (lf 1712273)) (lf 103916399665309) (lf 105180088500219139439820828) (lf 14020102025498824769596)) (node (node (lf 2214830101) (lf 15435874358) (lf 2214830101) (lf 2214830101)) (lf 127008023060679) (lf 9445746396616225063072) (lf 3547567)) (node (node (lf 125905692565667) (lf 128657491050586) (lf 125905692565667) (lf 125905692565667)) (lf 7449862223) (lf 59930565173291) (lf 3342673)) (node (lf 8781505959783715651750) (lf 119311441649815) (lf 111225898279995991999184976) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 14227767301) (lf 1335443) (lf 1335443)) (lf 33538661834773) (lf 53332287234073) (lf 811091)) (node (node (lf 117110136283283) (lf 128653061865496) (lf 117110136283283) (lf 117110136283283)) (lf 139650795946142) (lf 69825498701911) (lf 17249067199)) (node (node (lf 6375596055) (lf 14227767360) (lf 6375596055) (lf 6375596055)) (lf 128107132035269) (lf 128108474179749) (lf 3162395)) (node (node (lf 58827831894059) (lf 136354877866086) (lf 58827831894059) (lf 58827831894059)) (lf 101553901283135817486237712) (lf 68727060930605) (lf 3440993))) (node (node (node (lf 1122439) (lf 1105960) (lf 1122439) (lf 1122439)) (lf 8120623145) (lf 136903761928345) (lf 8523800631)) (node (node (lf 118208171532435) (lf 15704342568) (lf 118208171532435) (lf 118208171532435)) (lf 55530505183301) (lf 122610245099727) (lf 70926889590881)) (node (node (lf 53328528777241) (lf 126457259802696) (lf 53328528777241) (lf 53328528777241)) (lf 1053955576194228418) (lf 127558852591782) (lf 3359035)) (node (lf 4094042157) (lf 6107586627) (lf 9298240007368015970476) (lf 3441003))) (node (node (node (lf 1433735) (lf 16912539772) (lf 1433735) (lf 1433735)) (lf 35738222026797) (lf 53332555816989) (lf 2089195)) (node (node (lf 50031738707987) (lf 131953475846196) (lf 50031738707987) (lf 50031738707987)) (lf 8412670172896167501956) (lf 106390194929469984315408416) (lf 1157564759124345056)) (node (node (lf 11476967587) (lf 119861129461846) (lf 11476967587) (lf 11476967587)) (lf 15906480325) (lf 136904835916005) (lf 3408201)) (node (lf 7449468971) (lf 118761551593620) (lf 140203907735783) (lf 3252619))) (node (node (node (lf 3422724115) (lf 16107044881) (lf 3422724115) (lf 3422724115)) (lf 139100905971869) (lf 121510733455517) (lf 17249050845)) (node (node (lf 6241624093) (lf 16912449590) (lf 6241624093) (lf 6241624093)) (lf 8486430125394151096454) (lf 6778806307) (lf 3195149)) (node (node (lf 1026915284114751620) (lf 139652607492186) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16040730831) (lf 13355938164705535475754) (lf 3473749)) (node (lf 62125695672361) (lf 118761685827734) (lf 141303419363565) (lf 3408255)))) (node (node (node (node (lf 73733) (lf 15435874309) (lf 73733) (lf 73733)) (lf 12148048020) (lf 119311441764505) (lf 8389599349)) (node (node (lf 117110136348821) (lf 139648178307096) (lf 117110136348821) (lf 117110136348821)) (lf 4765294659) (lf 69825364451415) (lf 2105473)) (node (node (lf 10805829783) (lf 15301640256) (lf 10805829783) (lf 10805829783)) (lf 8560226109437932765320) (lf 127558718357668) (lf 3277089)) (node (node (lf 102816082665643) (lf 136355146301546) (lf 102816082665643) (lf 102816082665643)) (lf 132506252353737) (lf 132507057873125) (lf 3375461))) (node (node (node (lf 40134926082057) (lf 524295) (lf 40134926082057) (lf 40134926082057)) (lf 4362412057) (lf 52232909840411) (lf 2039929)) (node (node (lf 1253401) (lf 17046683688) (lf 1253401) (lf 1253401)) (lf 97926681079912863791333380) (lf 8265145767599913156766) (lf 70926889394241)) (node (node (lf 87046200935750735069642768) (lf 138551887888456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6241755211) (lf 57731273498697) (lf 3277117)) (node (lf 12684992683) (lf 48933972369429) (lf 62129856929871) (lf 3309935))) (node (node (node (lf 927837191354318982) (lf 1187880) (lf 927837191354318982) (lf 927837191354318982)) (lf 68723570860077) (lf 68725718605853) (lf 1925307)) (node (node (lf 102814874558611) (lf 12482723894) (lf 102814874558611) (lf 102814874558611)) (lf 56630151028807) (lf 141302345490641) (lf 3219847)) (node (node (lf 55528088969251) (lf 128657222615126) (lf 55528088969251) (lf 55528088969251)) (lf 5436465223) (lf 136904835915977) (lf 3162443)) (node (lf 12819243183) (lf 48934106488855) (lf 131407411994799) (lf 3449251))) (node (node (node (lf 10134659219) (lf 10200875032) (lf 10134659219) (lf 10134659219)) (lf 35738356244535) (lf 139103322218701) (lf 2089087)) (node (node (lf 14832345243) (lf 116560715481146) (lf 14832345243) (lf 14832345243)) (lf 57729796874311) (lf 7181459523) (lf 3326221)) (node (node (lf 56628540153895) (lf 131956428636256) (lf 56628540153895) (lf 56628540153895)) (lf 14966972615) (lf 62129722712165) (lf 3424599)) (node (lf 97318457409680) (lf 48934106603593) (lf 9445818464107210014928) (lf 3539327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 442373) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959873587) (lf 53332287348761) (lf 974965)) (node (node (lf 46730922074131) (lf 109961363914776) (lf 46730922074131) (lf 46730922074131)) (lf 69823216705591) (lf 9298167940976408625308) (lf 14093889002893308969022)) (node (node (lf 14832345237) (lf 126456320278586) (lf 14832345237) (lf 14832345237)) (lf 99135754527527676485877768) (lf 107598678076773038304280612) (lf 3293455)) (node (node (lf 126455045701766) (lf 128658162139236) (lf 126455045701766) (lf 126455045701766)) (lf 53331750412361) (lf 59930565189677) (lf 3440987))) (node (node (node (lf 1220741) (lf 16107217008) (lf 1220741) (lf 1220741)) (lf 4362526773) (lf 136904298930389) (lf 8389566517)) (node (node (lf 47830836387863) (lf 13422362664) (lf 47830836387863) (lf 47830836387863)) (lf 13624729795) (lf 105784551419033653416149022) (lf 70927023808625)) (node (node (lf 12819095703) (lf 16912449600) (lf 12819095703) (lf 12819095703)) (lf 58829979623499) (lf 108203214755541699262988326) (lf 3244331)) (node (node (lf 1053937981860438178) (lf 139654083887216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5839167571) (lf 132507057823949) (lf 3359079))) (node (node (node (lf 9887797121271134814212) (lf 15435874311) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 34638710399003) (lf 14832853195) (lf 17181909208)) (node (node (lf 972865490711134344) (lf 116560312827956) (lf 972865490711134344) (lf 972865490711134344)) (lf 125907840344261) (lf 53332690018385) (lf 141304358969585)) (node (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (lf 7315497029) (lf 66528037642341) (lf 3195205)) (node (lf 8707709976289488486564) (lf 102762974726246480931749908) (lf 69826572574799) (lf 3482023))) (node (node (node (lf 1187977) (lf 1187904) (lf 1187977) (lf 1187977)) (lf 68723570810909) (lf 68725987057693) (lf 70926889492573)) (node (node (lf 2214830107) (lf 14630469686) (lf 2214830107) (lf 2214830107)) (lf 98531217785703672605851654) (lf 8302034753247350751392) (lf 3449251)) (node (node (lf 55528894341157) (lf 123159932829786) (lf 55528894341157) (lf 55528894341157)) (lf 7449731147) (lf 1925227) (lf 3178833)) (node (lf 12819226791) (lf 103367511405016791359471638) (lf 1974385) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 524293) (lf 1204359) (lf 1204359)) (lf 3959840787) (lf 53332287332377) (lf 974947)) (node (node (lf 83417800140907063963435012) (lf 123155503644696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015844126878) (lf 69825498701915) (lf 14093884494345342271550)) (node (node (lf 2080595991) (lf 138550948364346) (lf 2080595991) (lf 2080595991)) (lf 128107132035271) (lf 107598678076773038304034852) (lf 3227925)) (node (node (lf 3288670245) (lf 139653278580836) (lf 3288670245) (lf 3288670245)) (lf 62128917192781) (lf 62129722662989) (lf 3342687))) (node (node (node (lf 188423) (lf 17046683653) (lf 188423) (lf 188423)) (lf 4362526745) (lf 136903762026649) (lf 8121147447)) (node (node (lf 84022336846697872777953286) (lf 15033172008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 55530236715075) (lf 123710025195679) (lf 70927023743041)) (node (node (lf 1318945) (lf 119860189937736) (lf 1318945) (lf 1318945)) (lf 12175328513094859710530) (lf 128108608413863) (lf 3424567)) (node (lf 3020251173) (lf 6107619411) (lf 139104127590573) (lf 3539303))) (node (node (node (lf 918828892453732484) (lf 16107044871) (lf 918828892453732484) (lf 918828892453732484)) (lf 855787295844155546) (lf 53332555817045) (lf 2072811)) (node (node (lf 50029725442067) (lf 125356405981236) (lf 50029725442067) (lf 50029725442067)) (lf 8412634141899923931268) (lf 106390194929471084095537184) (lf 141304224686305)) (node (node (lf 3422871587) (lf 136353669906516) (lf 3422871587) (lf 3422871587)) (lf 14027432133) (lf 66528037642281) (lf 3227975)) (node (lf 4228259887) (lf 121510330671253) (lf 69826438291503) (lf 3424627))) (node (node (node (lf 1204243) (lf 15301640209) (lf 1204243) (lf 1204243)) (lf 139100906021037) (lf 123709890978005) (lf 14020102025498287898684)) (node (node (lf 4093911069) (lf 15704342582) (lf 4093911069) (lf 4093911069)) (lf 127008023044291) (lf 6913040483) (lf 3383707)) (node (node (lf 125906229436579) (lf 131956025983066) (lf 125906229436579) (lf 125906229436579)) (lf 14027448523) (lf 59930564976683) (lf 3375445)) (node (lf 62125695688749) (lf 122609976533143) (lf 111225898279995991999184944) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 14362001413) (lf 1597587) (lf 1597587)) (lf 103915996881045) (lf 123709622509781) (lf 811059)) (node (node (lf 99516339658901) (lf 131951596797976) (lf 99516339658901) (lf 99516339658901)) (lf 35738356260913) (lf 53332690001951) (lf 141304358887647)) (node (node (lf 6375858207) (lf 14362001472) (lf 6375858207) (lf 6375858207)) (lf 128107668906181) (lf 130307497435301) (lf 3195163)) (node (node (lf 58827831861283) (lf 138553901154406) (lf 58827831861283) (lf 58827831861283)) (lf 101553901350691461298487312) (lf 68726792429645) (lf 3473761))) (node (node (node (lf 1237127) (lf 442375) (lf 1237127) (lf 1237127)) (lf 8120623129) (lf 8265118743802991411352) (lf 7986798679)) (node (node (lf 711652314142883974) (lf 16107044904) (lf 711652314142883974) (lf 711652314142883974)) (lf 55531042054213) (lf 122610245099679) (lf 70926889590849)) (node (node (lf 53330676293661) (lf 128656283091016) (lf 53330676293661) (lf 53330676293661)) (lf 1679437) (lf 130857387475110) (lf 3391803)) (node (lf 4094009381) (lf 6107586579) (lf 1957999) (lf 3457387))) (node (node (node (lf 1433759) (lf 17046683655) (lf 1433759) (lf 1433759)) (lf 35738222026781) (lf 68725718605909) (lf 2089179)) (node (node (lf 10404224882845128286226) (lf 136351522422836) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1630279) (lf 141302345490653) (lf 3162371)) (node (node (lf 11476983971) (lf 123159664394326) (lf 11476983971) (lf 11476983971)) (lf 15906611405) (lf 128108608659657) (lf 3424585)) (node (lf 4228243495) (lf 120960574849172) (lf 132507192058063) (lf 3375481))) (node (node (node (lf 1812127763) (lf 16643981329) (lf 1812127763) (lf 1812127763)) (lf 1135011022429847708) (lf 123709890928845) (lf 17249050813)) (node (node (lf 10805813403) (lf 17046683702) (lf 10805813403) (lf 10805813403)) (lf 1646665) (lf 7181492323) (lf 3244301)) (node (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 13893198023) (lf 13355929156955920744490) (lf 3490133)) (node (lf 62126769446957) (lf 122060220711062) (lf 141303419347177) (lf 3441023)))) (node (node (node (node (lf 172037) (lf 15436128358) (lf 172037) (lf 172037)) (lf 103366241058964) (lf 136904298930391) (lf 8121131109)) (node (node (lf 6641530511650192507012) (lf 12080021544) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 5033730115) (lf 69825364451407) (lf 70927023841401)) (node (node (lf 14966595743) (lf 15435874368) (lf 14966595743) (lf 14966595743)) (lf 8560262138234951729288) (lf 129757741613220) (lf 3178789)) (node (node (lf 102815948431523) (lf 138554169589866) (lf 102815948431523) (lf 102815948431523)) (lf 8265082710607389065360) (lf 139104127639781) (lf 3391845))) (node (node (node (lf 79790579942186610048679940) (lf 1105984) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8120705065) (lf 12765570287955625001034) (lf 113643749955258445950943320)) (node (node (lf 720660063086346376) (lf 12080037940) (lf 720660063086346376) (lf 720660063086346376)) (lf 117111478853827) (lf 9371954918371161129118) (lf 70926621089857)) (node (node (lf 123705863938201) (lf 139651399532616) (lf 123705863938201) (lf 123705863938201)) (lf 7315497035) (lf 57731273498665) (lf 3350935)) (node (lf 15906250925) (lf 102762974726248130400632900) (lf 62129856929839) (lf 3375473))) (node (node (node (lf 139273) (lf 442385) (lf 139273) (lf 139273)) (lf 68723570860061) (lf 53332555767885) (lf 1794235)) (node (node (lf 102815008776339) (lf 524342) (lf 102815008776339) (lf 102815008776339)) (lf 56630687899719) (lf 141302345490593) (lf 3227907)) (node (node (lf 55528357404707) (lf 131955757547606) (lf 55528357404707) (lf 55528357404707)) (lf 6376005711) (lf 136905372803301) (lf 3195211)) (node (lf 16040468655) (lf 52232641470535) (lf 140203773452463) (lf 3187075))) (node (node (node (lf 10403094675) (lf 98966247473176) (lf 10403094675) (lf 10403094675)) (lf 69823350956091) (lf 139103322218653) (lf 70927023726687)) (node (node (lf 10805813397) (lf 117660227125306) (lf 10805813397) (lf 10805813397)) (lf 48933703852101) (lf 7181459491) (lf 3162383)) (node (node (lf 56628540137507) (lf 136354475212896) (lf 56628540137507) (lf 56628540137507)) (lf 16040714439) (lf 68727060930667) (lf 3473751)) (node (lf 131953275011216) (lf 66526426882133) (lf 9445818464107210014896) (lf 10200743941))))) (node (node (node (node (node (lf 1204357) (lf 1089590) (lf 1204357) (lf 1204357)) (lf 3691405347) (lf 66526426882121) (lf 958563)) (node (node (lf 46731190509587) (lf 116558433779736) (lf 46731190509587) (lf 46731190509587)) (lf 69823216705583) (lf 1826911) (lf 14093889002893308837950)) (node (node (lf 14832607389) (lf 128655343566906) (lf 14832607389) (lf 14832607389)) (lf 99135754527527676485861384) (lf 107598382910851810972958756) (lf 3326223)) (node (node (lf 26940786663461) (lf 131956697071716) (lf 26940786663461) (lf 26940786663461)) (lf 62128917192783) (lf 68726792478797) (lf 3490139))) (node (node (node (lf 1351813) (lf 16643981317) (lf 1351813) (lf 1351813)) (lf 3691421737) (lf 123709622493337) (lf 7852564565)) (node (node (lf 47832447000599) (lf 14227767336) (lf 47832447000599) (lf 47832447000599)) (lf 111063963566275) (lf 123710025195735) (lf 70927023808609)) (node (node (lf 14966579351) (lf 17046683712) (lf 14966579351) (lf 14966579351)) (lf 58829979639883) (lf 108203214782563847118569510) (lf 3309867)) (node (node (lf 1053944578930204834) (lf 138555109113976) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6107603027) (lf 132507057823917) (lf 3408231))) (node (node (node (lf 1417373) (lf 15436144742) (lf 1417373) (lf 1417373)) (lf 33539064422427) (lf 14967070923) (lf 16712007896)) (node (node (lf 972865490711117960) (lf 117659824472116) (lf 972865490711117960) (lf 972865490711117960)) (lf 125908377215173) (lf 53332689952801) (lf 141304358969569)) (node (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (lf 7315628109) (lf 62129454227529) (lf 3227973)) (node (lf 1433647) (lf 102762974726248130400518164) (lf 69826572574767) (lf 3506545))) (node (node (node (lf 1319057) (lf 13422362641) (lf 1319057) (lf 1319057)) (lf 95507501207548606221221916) (lf 68725718556749) (lf 14020102025498824900700)) (node (node (lf 1946378261) (lf 15033172022) (lf 1946378261) (lf 1946378261)) (lf 98531217821735768159698950) (lf 9445746397716005191840) (lf 3482023)) (node (node (lf 88253503491431971867082756) (lf 125358956118106) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6375989319) (lf 61030211084363) (lf 3211601)) (node (lf 16040452263) (lf 103367511432038939215052822) (lf 62129856913489) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 1089600) (lf 1335431) (lf 1335431)) (lf 1482805) (lf 48933972287513) (lf 974931)) (node (node (lf 117108257235091) (lf 125354526933016) (lf 117108257235091) (lf 117108257235091)) (lf 139650796044462) (lf 53332690034719) (lf 17249067247)) (node (node (lf 4228112411) (lf 139650460008506) (lf 4228112411) (lf 4228112411)) (lf 128107668906183) (lf 130307766132933) (lf 3277077)) (node (node (lf 58827026571307) (lf 128658296356966) (lf 58827026571307) (lf 58827026571307)) (lf 62128917192777) (lf 62129722662957) (lf 3375457))) (node (node (node (lf 319495) (lf 17046741118) (lf 319495) (lf 319495)) (lf 8120705079) (lf 136904298930377) (lf 8523800679)) (node (node (lf 118207768879251) (lf 15301640232) (lf 118207768879251) (lf 118207768879251)) (lf 55531042021443) (lf 123710025162959) (lf 70927023611969)) (node (node (lf 53328528793625) (lf 123158724870216) (lf 53328528793625) (lf 53328528793625)) (lf 120410282221763) (lf 130857454854342) (lf 3506487)) (node (lf 7315234859) (lf 5839151171) (lf 9298240007368016167116) (lf 3359083))) (node (node (node (lf 9961593105864873607174) (lf 16107233392) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1548349) (lf 53332555817037) (lf 2072795)) (node (node (lf 50031738724379) (lf 126455917625396) (lf 50031738724379) (lf 50031738724379)) (lf 8412670170696942895236) (lf 106390194929471084095471648) (lf 141303956250849)) (node (node (lf 6644129827) (lf 138552693194836) (lf 6644129827) (lf 6644129827)) (lf 15906513101) (lf 62129453998121) (lf 3342663)) (node (lf 7449485359) (lf 120960776315076) (lf 110620845065368920025317422) (lf 3473779))) (node (node (node (lf 1543675923) (lf 15435874321) (lf 1543675923) (lf 1543675923)) (lf 139100906021021) (lf 121510733455565) (lf 114852675792886373586534460)) (node (node (lf 6241394717) (lf 16107044918) (lf 6241394717) (lf 6241394717)) (lf 127008023109831) (lf 7181475939) (lf 3227913)) (node (node (lf 125906229502117) (lf 136354072559706) (lf 125906229502117) (lf 125906229502117)) (lf 14027448519) (lf 61030076801099) (lf 3391829)) (node (lf 62125695688745) (lf 122060287959238) (lf 111225898279995991730552880) (lf 3359103)))) (node (node (node (node (lf 1597603) (lf 15033171973) (lf 1597603) (lf 1597603)) (lf 12617949348) (lf 119311441764553) (lf 679987)) (node (node (lf 117108525703317) (lf 136349643374616) (lf 117108525703317) (lf 117108525703317)) (lf 35738356260897) (lf 69825498701903) (lf 17114718399)) (node (node (lf 86441664369572614550798358) (lf 14630469696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 128106595131529) (lf 129757943210180) (lf 3277083)) (node (node (lf 10994520702001000833058) (lf 139653412798566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 132505178579145) (lf 68726792429613) (lf 3490145))) (node (node (node (lf 1368199) (lf 1105974) (lf 1368199) (lf 1368199)) (lf 4362510377) (lf 1794139) (lf 7986798647)) (node (node (lf 963857191877664902) (lf 16643981352) (lf 963857191877664902) (lf 963857191877664902)) (lf 55531042086981) (lf 140202699579599) (lf 70926889525345)) (node (node (lf 53330676293657) (lf 131954818023496) (lf 53330676293657) (lf 53330676293657)) (lf 5436448843) (lf 1908841) (lf 3440955)) (node (lf 7315365933) (lf 1744981) (lf 62129856929895) (lf 3342701))) (node (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (lf 68723839311931) (lf 51133398294557) (lf 2089147)) (node (node (lf 10404368998033204142098) (lf 138550545711156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 56629748359235) (lf 141302345490649) (lf 3187075)) (node (node (lf 93469629776035) (lf 125358687682646) (lf 93469629776035) (lf 93469629776035)) (lf 8707854109071898132676) (lf 136905372803303) (lf 3457353)) (node (lf 7449600047) (lf 990910679573102740) (lf 132507192058031) (lf 3408249))) (node (node (node (lf 5570224147) (lf 16912449553) (lf 5570224147) (lf 5570224147)) (lf 1135011022027194524) (lf 139103322218709) (lf 141304224522429)) (node (node (lf 10537361557) (lf 12482773050) (lf 10537361557) (lf 10537361557)) (lf 44535120453701) (lf 6913024067) (lf 3260685)) (node (node (lf 56627600613411) (lf 126458870415456) (lf 56627600613411) (lf 56627600613411)) (lf 14966972619) (lf 1071986469458493610) (lf 3359063)) (node (lf 62126769446953) (lf 1777753) (lf 132507057856721) (lf 3473791)))) (node (node (node (node (lf 303109) (lf 15704342533) (lf 303109) (lf 303109)) (lf 103366241058964) (lf 123709622509721) (lf 8121131093)) (node (node (lf 7822122132367603810436) (lf 442408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 5033746499) (lf 69825364451359) (lf 70927023841393)) (node (node (lf 10671579287) (lf 15704342592) (lf 10671579287) (lf 10671579287)) (lf 8560262142083443769480) (lf 1892455) (lf 3227941)) (node (node (lf 129204227498147) (lf 139653681234026) (lf 129204227498147) (lf 129204227498147)) (lf 8855378520966094717072) (lf 130307900350669) (lf 3424613))) (node (node (node (lf 684626317392527492) (lf 13422362631) (lf 684626317392527492) (lf 684626317392527492)) (lf 8120508441) (lf 12765570287955625000986) (lf 141303956185305)) (node (node (lf 7969714099905612644488) (lf 102266661453876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 125907571876035) (lf 9371954918370892693662) (lf 70926620958785)) (node (node (lf 725166411895472272) (lf 117661971955796) (lf 725166411895472272) (lf 725166411895472272)) (lf 5436448837) (lf 62129454243913) (lf 3522881)) (node (lf 12684992677) (lf 102762089264516544363790356) (lf 69826572574823) (lf 3408241))) (node (node (node (lf 270353) (lf 1187894) (lf 270353) (lf 270353)) (lf 68723839311925) (lf 68725987057749) (lf 1144052859522465978)) (node (node (lf 120407194820755) (lf 13422362678) (lf 120407194820755) (lf 120407194820755)) (lf 56630687883331) (lf 141302345474209) (lf 3326211)) (node (node (lf 55528894275619) (lf 136353804124246) (lf 55528894275619) (lf 55528894275619)) (lf 7449747535) (lf 136904835899593) (lf 3244363)) (node (lf 11745452199) (lf 52232641470487) (lf 9372026984762366017742) (lf 3219847))) (node (node (node (lf 10403111059) (lf 10200989720) (lf 10403111059) (lf 10403111059)) (lf 69823350956087) (lf 139103053717709) (lf 69826975227999)) (node (node (lf 12684894365) (lf 119859250413626) (lf 12684894365) (lf 12684894365)) (lf 57729796874309) (lf 1876069) (lf 3211535)) (node (node (lf 56628540203047) (lf 138553498501216) (lf 56628540203047) (lf 56628540203047)) (lf 16040845519) (lf 62129722712109) (lf 3490135)) (node (lf 3691421747) (lf 48934106603545) (lf 8892402629997261095088) (lf 327685))))) (node (node (node (node (node (lf 1335429) (lf 12482723845) (lf 1335429) (lf 1335429)) (lf 3691405331) (lf 48934106505241) (lf 958547)) (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (lf 69823216705567) (lf 53332690034775) (lf 14093889002892771967038)) (node (node (lf 2214846491) (lf 131953878499386) (lf 2214846491) (lf 2214846491)) (lf 119310502125765) (lf 107598678058756990325784612) (lf 3178773)) (node (node (lf 2751782949) (lf 136354743648356) (lf 2751782949) (lf 2751782949)) (lf 53331750395977) (lf 68726792478765) (lf 3277149))) (node (node (node (lf 1613957) (lf 16912449541) (lf 1613957) (lf 1613957)) (lf 3691421721) (lf 136903762026697) (lf 7852564533)) (node (node (lf 47832446984211) (lf 14362001448) (lf 47832446984211) (lf 47832446984211)) (lf 1613893) (lf 123710025195727) (lf 70927023808577)) (node (node (lf 14966841503) (lf 116561655005256) (lf 14966841503) (lf 14966841503)) (lf 58829979607107) (lf 108203214782563297027211302) (lf 3211569)) (node (node (lf 1417261) (lf 139654620758136) (lf 1417261) (lf 1417261)) (lf 5704933443) (lf 139104396091597) (lf 3424615))) (node (node (node (lf 1679517) (lf 15704342535) (lf 1679517) (lf 1679517)) (lf 11584834534455804051498) (lf 999920078253801626) (lf 140754200363224)) (node (node (lf 1269787) (lf 119858847760436) (lf 1269787) (lf 1269787)) (lf 125908377247941) (lf 53332287299617) (lf 141304224751857)) (node (node (lf 3422855203) (lf 128657088397396) (lf 3422855203) (lf 3422855203)) (lf 13758980293) (lf 62129454227497) (lf 3342661)) (node (lf 3288719403) (lf 121510599237829) (lf 69826438324327) (lf 3359091))) (node (node (node (lf 1450129) (lf 14227767313) (lf 1450129) (lf 1450129)) (lf 103916399665325) (lf 68725718556701) (lf 14020102025498824900668)) (node (node (lf 4093878299) (lf 15301640246) (lf 4093878299) (lf 4093878299)) (lf 127007083520195) (lf 9445746397716005126304) (lf 3514795)) (node (node (lf 99517413499043) (lf 126458467762266) (lf 99517413499043) (lf 99517413499043)) (lf 7449731143) (lf 59930565173323) (lf 3244369)) (node (lf 16040583343) (lf 122610110881991) (lf 70926084202577) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 13422362629) (lf 1597575) (lf 1597575)) (lf 33538661834789) (lf 66526963769417) (lf 974899)) (node (node (lf 99516339626131) (lf 126454038577176) (lf 99516339626131) (lf 99516339626131)) (lf 139650796044446) (lf 53332690001999) (lf 17249067231)) (node (node (lf 6375596059) (lf 13422362688) (lf 6375596059) (lf 6375596059)) (lf 119311039013061) (lf 130307766132901) (lf 3277079)) (node (node (lf 58827831877675) (lf 131956831289446) (lf 58827831877675) (lf 58827831877675)) (lf 101553310987325458780586000) (lf 68727060930637) (lf 3408225))) (node (node (node (lf 581639) (lf 327687) (lf 581639) (lf 581639)) (lf 3691323417) (lf 136904298930329) (lf 8523800663)) (node (node (lf 118208171548823) (lf 15435874344) (lf 118208171548823) (lf 118208171548823)) (lf 46734412161093) (lf 123710025162911) (lf 70926889590897)) (node (node (lf 53330676293663) (lf 125357748158536) (lf 53330676293663) (lf 53330676293663)) (lf 129206375243971) (lf 130857454854310) (lf 3522871)) (node (lf 3288703013) (lf 5839151123) (lf 9298240007368016167084) (lf 3391851))) (node (node (node (lf 1302663) (lf 16912449543) (lf 1302663) (lf 1302663)) (lf 35738222026805) (lf 68725987057755) (lf 2072763)) (node (node (lf 50031738740763) (lf 128654940913716) (lf 50031738740763) (lf 50031738740763)) (lf 8412670172895966150788) (lf 106390194929471083827036192) (lf 1157564759124410592)) (node (node (lf 11208532131) (lf 139652204838996) (lf 11208532131) (lf 11208532131)) (lf 14832738501) (lf 132506789404901) (lf 3375433)) (node (lf 3154468903) (lf 120960776315028) (lf 132507192090855) (lf 3506547))) (node (node (node (lf 1812111379) (lf 15704342545) (lf 1812111379) (lf 1812111379)) (lf 139100905971885) (lf 139103053766869) (lf 17249050861)) (node (node (lf 4093878293) (lf 16643981366) (lf 4093878293) (lf 4093878293)) (lf 7896134315035445444742) (lf 6778806339) (lf 3178765)) (node (node (lf 810742502000967812) (lf 138553095848026) (lf 810742502000967812) (lf 810742502000967812)) (lf 14966989007) (lf 13355938164705535475786) (lf 3424597)) (node (lf 62126769446959) (lf 122060287959190) (lf 111225898279994892218925104) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 15301640197) (lf 873787397950718084) (lf 873787397950718084)) (lf 12617949332) (lf 136903762043093) (lf 13651122103079349665842)) (node (node (lf 117110136316053) (lf 138548666662936) (lf 117110136316053) (lf 117110136316053)) (lf 96718788228421268288176160) (lf 69825498701855) (lf 1153061708313116862)) (node (node (lf 10805829787) (lf 15033172032) (lf 10805829787) (lf 10805829787)) (lf 8560262142083443769540) (lf 129757943210148) (lf 3522847)) (node (node (lf 10994736874783114616866) (lf 131957099724906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 132506252353741) (lf 110016382146554406048989228) (lf 3514795))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (lf 4362510361) (lf 52233044189259) (lf 7986667575)) (node (node (lf 963857191810515078) (lf 16912449576) (lf 963857191810515078) (lf 963857191810515078)) (lf 97926090784102505085681668) (lf 140202699579551) (lf 70926889525313)) (node (node (lf 87045020344130017658339344) (lf 136352864600136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 5167996997) (lf 62129454243941) (lf 3522875)) (node (lf 11611234469) (lf 51133264076883) (lf 69826572574827) (lf 3285391))) (node (node (node (lf 1695919) (lf 327697) (lf 1695919) (lf 1695919)) (lf 68723570860085) (lf 68725718605901) (lf 1925339)) (node (node (lf 87421711769747) (lf 139650057355316) (lf 87421711769747) (lf 87421711769747)) (lf 47834058006599) (lf 123710025179297) (lf 3195139)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 5436465227) (lf 132506789404873) (lf 3490121)) (node (lf 11879702695) (lf 1761367) (lf 140203773485287) (lf 3424633))) (node (node (node (lf 3422773267) (lf 17046683665) (lf 3422773267) (lf 3422773267)) (lf 1564735) (lf 123709890928797) (lf 1153060608667254972)) (node (node (lf 12684861595) (lf 109963645616186) (lf 12684861595) (lf 12684861595)) (lf 48933166964805) (lf 6913024035) (lf 3293453)) (node (node (lf 56628003282983) (lf 128657893703776) (lf 56628003282983) (lf 56628003282983)) (lf 16040714443) (lf 1941613) (lf 3408215)) (node (lf 91880723694654925561987088) (lf 53332287348821) (lf 141303419314385) (lf 3506559)))) (node (node (node (node (lf 565253) (lf 15704563818) (lf 565253) (lf 565253)) (lf 34638307680295) (lf 136903762043081) (lf 8389566565)) (node (node (lf 1237015) (lf 12482723880) (lf 1237015) (lf 1237015)) (lf 13356277955) (lf 69825364418639) (lf 70927023841377)) (node (node (lf 12819095707) (lf 16107044928) (lf 12819095707) (lf 12819095707)) (lf 8560262142083443753096) (lf 108203214782563847118798918) (lf 3309861)) (node (node (lf 102816082649251) (lf 136355548954736) (lf 102816082649251) (lf 102816082649251)) (lf 8855446076609906966672) (lf 130307900350637) (lf 3457381))) (node (node (node (lf 900799099506311300) (lf 14227767303) (lf 900799099506311300) (lf 900799099506311300)) (lf 1531963) (lf 12765561280206010400794) (lf 140754200363224)) (node (node (lf 972865490711134356) (lf 12080119860) (lf 972865490711134356) (lf 972865490711134356)) (lf 125908377182403) (lf 1843297) (lf 70926084087873)) (node (node (lf 1008894837821505680) (lf 119860995244116) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6241787981) (lf 62129454243881) (lf 3547567)) (node (lf 15906218149) (lf 102762974726248130400632852) (lf 62129856897103) (lf 3441009))) (node (node (node (lf 401425) (lf 12482723857) (lf 401425) (lf 401425)) (lf 68723839311917) (lf 53332555767837) (lf 2072701)) (node (node (lf 837756402579759250) (lf 14227767350) (lf 837756402579759250) (lf 837756402579759250)) (lf 56630687948871) (lf 141302345441489) (lf 3350935)) (node (node (lf 55528357437477) (lf 138552827412566) (lf 55528357437477) (lf 55528357437477)) (lf 5302214727) (lf 136905372803273) (lf 3260747)) (node (lf 12819226795) (lf 103367511432038939215151174) (lf 9372026984762366017710) (lf 3375485))) (node (node (node (lf 84672462880915) (lf 102264782405656) (lf 84672462880915) (lf 84672462880915)) (lf 69823350956079) (lf 139103053717661) (lf 69826438225983)) (node (node (lf 14832378013) (lf 123157785346106) (lf 14832378013) (lf 14832378013)) (lf 99135754527527676485877828) (lf 59930162520133) (lf 3244303)) (node (node (lf 127005338427555) (lf 139653010145376) (lf 127005338427555) (lf 127005338427555)) (lf 8781650092566125297862) (lf 68726792478821) (lf 3359067)) (node (lf 3959857203) (lf 53332287348809) (lf 9445818464106941382832) (lf 1089576))))))
set_option maxRecDepth 524288 in
private def p1977156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e623c847b00952cd6361863e96670e342da853d0af617a2598c3f715252cbe10c821502020272596c6530cb62432595c90504aa24724eec9dd004e1462594c34d07352c9e35c8ae68f7313ac3dc4703874a10243814b25845224723e4c7c90c2d2c8e48c8b2191ce2c7e11488ac963b2444442823911492c6e48c888d047222b258cc87d162f08a44404b158ab619020f1c03503c52c4e20483a5152d07fe0ff81fd11b12c4611a8b0f844a236a586c417079d2c2e27584ed13192a7631b8a7594ea2a7454d46fb8fb61bea198c2a106612c264b6842712552c1e28f8a350a012c1630b8a9d07bd2bbe3198aee96072bb41ef4b018afe199257fc1f50bdd2bf6310858905662bee3328af994460eea3b7c7d90edd2bde30f86b50a8a19944d885028f3b1f643ce4af395e61fd257ac58914422b1433247538fb21d4a397c73f0e5d2bce3d4851e95e313ac2c4879e95df0f7c28f8aed8f521dea552c3ff15492bae551868095d315442974ae784ba188c3344ae581020312571c7c30f8129364ed8a4d07752b8613d868295bf15e456d4add8b7a0b6c51dca3b0d012b6e27685028dff1bfc0264ad98a9e145217cc2f909912b5e2aa864095ab285c26547958f2e1e52569c57b0cc92b460408216959f04d454d8acd9592132a565c2570cd12b2651c878c958f16f43404ac593d61f7a561c5e90fdb1fb4560c7ef0f752afe04b80c4957b291c3344abb948e1a0255cc7e10f1d2ade2da8ab589e6147a373c6e70f292ace2108642830b06142f549f193e20132558c2e90ab2107c18e4aaf883e1912556c40b155704d42654aa982f21482553c409154b0e3426446e182f2185c29086e10f911cae3ec872a95471fcc3d3c7d90f4d2a863fb877307752a7e04083c28dcf2a1c37387c48eeb0b4c3ba4a9d8eee1f8c3e446fd8c660e8c16d82b307be1bf41dd4a9b8c6e02941f04a9983ea17aa54bc2b307752a5635a866495270e8c1dd4a918d861902547c5b70d010c66169831894871ab4521473d87460efa374c6e90e792a362e3851e90c71244340485990c62164114885c95170e3435a85ee936326c43ce4a89871a17a2543c6bf071a17ba542c2db0a452a0e2e3852095030ac42804a7f8afe199a53ec1790a4516062768581056a140253dc55514f31b1c3204a778102086253ac2030c2d1b5e3ee86d68de31bc402649c185b60e342f487bb0fde18cc4e046ef8dde010a044c089077d1e7e15985008dab1e7c28046d38daa1b4a539c2db07bd1ee615987038a021dc41dd45cd809a173438187890f7129c60c78193087a10ec06680d1064e0c8c4e14a6f8d5609ec34347598fb61d62536c2a1068e0b3a375c6690fbe1bac3f689be94d70d341a5851494d317540bf852e94ab0bb452a4a67869e0b22532c34f059d297e52f8a651146151c4974a658a9a15144564a638baa17fa530c93b0a92262a52fc985126a15244594a5d94b624c42a488ae94b714e429d88a294b317442964a578c02076c2fc47558f861d5252ac5d30a59294e2bb851494a3136c0614a4f85062872526c9ff0fa9292e13e86828eeb1bac3ba83de94931994523c9fb0fbd29164058a45100528c629a855d0ab228c2522c2290ff9290e2488a418c6228fe13e8684947b124450e8a3b93e60f7a3bcc7d90ef128e63f78774946f06f410c4a3593d61e62519c5350aaa156c518c81913f2205a516c2db0a3d284e1ad8a128f17007c00d8a2c8e0b1e2c36fc04d0dbe1c123b6c76d0fc61e3a517c29f05e128b622e83bc945718b42e486809453168c0254a2793f61e62512c4950d1127e600f801d13f1288e4d8876e944316f450fc4eb0a3d142e27585228a0b1414302850a943b1244317868494370ba42964a198d02285e4fd878c83c7078c02c4a158aaa18fa509c35d0d01284625283ee8faf1d443cdc7e30f351c462af863e8a4f171c29346e38dc61f5a1e2c7db0e210ef61de860707891c4e3ee871286cf0f7c1b38680941b007c00d8a0c941f0b1c0254a0d87460f02505c2550cd116ae2d5804a94131f543f0c7e30fc1281e20b8644940b105c32149ef803e006c4f746e18dc21e92501c4b307e5093e12782468ee71b9c3b94a018d92190a3cfc3c10ee31e7c3e1877093ff1f8c3b649fd8fa627ee3f787ec93f313ac28347318dd61cc24fbc5510c7d1d5e373875693eb109c31f49f38ef21f643f949f18dfe1d2e3e8874a93df0e941e049ed8d9a18fa4f5c7ef0f4527a631282b30a0d279e275850293cb1b144f1c42f0c85278620b83ee838f071c0ca49df8a32145c1a885a50095277628c851706a20b220f3c37b03cd276e30e863a93b313b42bc857093af13b42bf856e8f5b1fbc3d641e783ce01624eac62304ba1a8433349d38b6a25d24e8c79b0fc61f524e7c0a9014e27323d4c7c30f5127360bd817d136b26d400149cb91ca272448b46e58dca1e7a4e4c22911551bf637e8774938f245c464822311c91bf6375876a8de31bf436cc0430db21bc24e2c5b50a411b4e36980029387000c02186d30fb61bba4e0c7a30a3d26fe31882830d0526f612e866693770ba41f649b9856624b24dbc6330a3d26d602686d70fba1bf24d9c6fd009926c637187e4935f025c1e849ad845a26aa207c40f11b626ae11d889c881f08c411688a0880b10144a9840f1251101620084051259) (q (ReplayFast.packedGroup 6 0xb9614c82e497a30e342db85e8979f105c31f4bcd90da210c3784bcb85ee0bd4264417582ee05d44da444d889a0e1e1c384c89793146428a81bf02dd29ae53581fa978f05e45414bc5932e0e344994bc38eb21bba5e0c5510ab62ebc1c6898e977f1a14340827b174d2ef63b683ba97771e5426447358e6a1e0c5388246943316f450c8aa6977322c411288ea976f2edc4a083f912592ede1fb83ff124d2ed64f98680971f22e45c788d69767226c45f822911752ec616d8aee961f2c3c4504baf8aa215744984bad8fe21a025d5c5510c812ea61bd82d0974f246c5d2c5bd123d2e8e2a8852c974307d45434b9f857e0a925cec8ad119608d448c4b9b83da17b25ccc27b12312e5e14382850de12e4646a8b91116d2e5606889c2972710ac3214b91846a248a5c7c23512492e36479827912492e2e2ac863e9713018402e84ce970f22a45c2c915170708a44714b818572000c3a34b7f840622ea5bac8a716ea23125bec73f0f5a29c42b84b7b906e2de63c087f096ef1b7438c42e3805e0d7c17180030e992dd611a891288b7116c15a83ba96e7250449f848712792dc64d9875b06552dbe5b78b7112c612644a94b71891612444a84b6f92fe25842438970908b28bc4224b6d92f6113c4b64b6786de0de418e4b4b87160e1437842338466227411e887c846708cc1188878968723ac2bf88e6967b07840f28154967705fc2994b3786f20dd41524b3391262bfc43c4a8389e618b45414af592ee113c4b44af1908a28bc41b862d11d129f613d828311b528be3428837168521464288a21933a15fc4c549d3906e23b454788ea90ab16d42b74851933a20ec4c5484d961621262bf8500908b23d452088d8907713b428048299052265c2bf8984906f18c41418684906b262c45c899511e613ac31a8a7c8a97274c4bb40638a8e152c4c3402180c60082418c82d113a08ac43c482d847208a443e48298af616244c1482391120294471481f87a2040c1e648098022202240dc04701bd06de01b80350a6505460a881b6901b14dc457480981221fbe10c8217037a00923f1c4270fbb156432247db884e1f662ae8644836f06dc0b747d182be279a3e7c69d15e91ee631287b88f9b188457846fd87f21bf23e5c69f145d1f2629b8a208a4f18b429340179046005a3e3c80d0f991ede40287ca8f2f20a43e44785905a1f1a39dc81f0f6d016640d8796807b1ffc3c2403190121cea010c021006100a6010803c8033016c0148018801f003c02c400d801a0162005c00b00b1005e42680168f9b20ec00b47cb906a005a3e4c851002d1f1e42a80168f6f212400b4797908a005a3c2c831002d1cee41b801680a3014400b404f809e005a01bc037002d00d601a8016806700cc00b40438e76010a001c73b000501363db804c8dbb1edc36e475f8f6e1d7a36dc7d10db51c763e8871c8e171f4438546ed8fa21bb23adc7dd0eb51c263ee87088e431f6c39047018fb21c023c0c7e30f911dfe3f187808e671f8c39946f98fde1be239fc7ef0efd045639f81148e6f1cfc39b477d8f2e1e1238bc7970ef9185e3e786168e031f2c30b46f98f8e185a37ac7cd0c2d045638b8114809b1c0402640438df2010a379c6f300851b7637a804280071b7400146db8db6000a57ac53715e92bde2c48af6949b18745264b0789d62c1a3dcc5390f71273e01589ce939b00b44e64b29806e2cda578c53d15e11bf631286fc959718c45b34a7f8c622cf2533c6b51665299631b8b3a945f18bc4314a218c5a28822c0c61f14fd149e2798526874314dc5a5439f8c462b2a1c7c6250b0104de02e81368273017409c41f780be07da0b2c01d02c902ae01580aa85c300bc17042e5805e0b92171c02f05c50ae600f82b8856f007c15b403b80c20e3a00cc01900750e4e0308392872301841c8408b8036022a1cec55d155d01a60348b28873700dc5174027804e299a178c02714c90bbe03483a085a300dc17742cd806e0bc201fc027059900c6018803e83f701a41cd41f980d20e7a04dc0690739008e011809a813b008c04e406780ce07e209ec06703f50196032813c807b00c401e414180ca05020e3c1a9038d079e01b81e6816700cc05940b5806602d20c0c035030102de01980b68593009c164413f80ca04fa0c1c03503050b3e01382ce8597009c1654171804e0b42012c02502e105be012816e86630d1c1984a6d804e29b25b5c7ed0d050dc62fd83710c011f0e17a85e88f671f0c3d94b69893224fa3d7c7e30f5d1bee37d804c956b0b6c55a4b6785121e2624b86848def010c3c486f696cb12641d583de96c715ec3334b61889e24fa3e0c7c10f861e4a5afc7e10eed2d765238ad28daf1b5c00147458fa21d123a1c7dd0e852d6e2bc894696b316cc5abc2d30a592d563f685ea96a7113c3324b51814a22120bdc63502f613dc2904b4f8b8e1a02560c57b128d1e8e56087a2969b0eac49f4a298bd6199c2d7c7e10f7916962d28a288b5b16b402485ae969713ac31685bd0a412d262a38a98968f080c1418248968b26fc3418b4384f6236a5a0cb410c6218dc4b04b4191c218bc479428f932a18bc4ab41238246049c4f0428d851e014c1464b3f8fca1e44231866901d6132a59ec28909421a12561cac3137d2cee052840707c52ce65798682966f0bbc1b6837b0bf911ee23f847d0095) (ReplayFast.packedGroup 6 0x1322336c25d0cd905664f387d102b1270e0af815982b2270a63ec4b307dd31e601c8c7898f70eac24c83e098f30b541804c7785021bc263ac4990d0931ce1d5848707c131c622e8a9298df0e8c3c04c6d8c4607d412e8a2898d7081c1d4878098d30d641c94c6787fa2a6a632c62108a619a2631c3a508a60efa62ec6cd14292fc60fa81ab871a17b20cbc1ab138500660cb801895ef16dc3414adb823202da539c40d17e128960b08af6839f05e40e74533830214ca39cc4650cc90ca614d832884cb1b7439c82648dc316d427986e08f130a1c3c44a018b8628923ffc487154913fe19e833f15250b5e24f82d68013121c39340078fc219944ff878109fe0eea002c009000e00143ff87c6900b106c50047ff900a1ffa4fccbdb0e360592402c229100926f629885d5030126de06280c1015e04fa4dac4ef09e21b4a439c5bd1451139e273863d09c51f3e30b871714c916ae16d84f30b551f3606280c1023204fa3e1c3a30e3e2b24553474d8d3219020bac523014605d23a4c6f90fbd1d0e2798aee8e531ab424888448e4f1afc552471f8c6629ca2d5c5b5136d167e2ca825f0cd9104e20983ce82c7058c56d459d8b3e167402544c1812e085a1edc62313790bde16e82df136909c613782710095073e3d28520832b073c0a4819485c3151c27685b70a020ade5a4821f8f361ef20fbc6ab14de1fb45a4411b823601920e9c337056d072e2d58500831713c40c2c2010e01050e27882010f01044e34e85890c3e13ac29b862d0b7a061434181cb0226147c58387cf0f4a1e9c00f83410f361f843df89e70cce017c2f580f103661bdc1498729031607da089c69d0b7a18b40c2868303961a0429b84eb0b12187c01781d306ca044c3df87bd0f3a1e9c3f089e70a0227e41d086650cce0a641a080f103660bdc0a1874905c20f6c10f41438682050c3a186d7056e0ea410fc701043e216a17bc02f18b9044e34e85bd0c5a0614340836503a600bc34181cb022614dc27585890c3e017c2f486fb0dbe1d8c3a682f70a021b943f38665067e130401d42f786ca0a6419e82e1092200ea0c2c5bd0a6e13ac34e85890c3e1fcc3f887f50f3a1e9c3f08ae313ce14044fc83a1030a1994333805f0bd606cc0a18341039203c436c86f70e4e1c7c0fb89d502c9074e2de862d0a6e13ac34e85890c3e074c34087f30fea1e7457187c30a01074e16d82d30b7a18b429b84eb0d3a162430f848503a6017c43487bf0f3a1b8c28087cd05ee219c31d887318c3105c1f641d38b7a18b429b869d0b12187c63085eb03a627e43cc86e513f61f9c34186670526202a630c02f0b7a18b429b84eb0d3a162430f87bf0f7a1eec3ce87e113f6279c28089f90cca199c34181b3056203c40e58c5d8db231720e9c02f0b7a18b429b84eb0d3a162430f85e90bd60e2417a85010f321b944fd87e70d06199433381cb18ba03c40d886d8839716f429b869d0b12074c0e583a10f4617aa62fc11d016531761b281131365283e1e783d1020a283a4e2c4f31389143e287851106a9316e006800f006531661f8837907352b661638ad894770e9421e42d78b860b5c51d45438a8622b262bc5890bd131563ef873f08751cde39b87ea98a71dcc30b4c5187462292627c309053e0b2a56fc46b079d1c162a38ade89471c142514adf82c22b7a120c2410d0516ae37286f480bf018402f85ec850b0a142e286828b5316a42d5402b805e00ac1f14c4d89e61e02625c03b0ed3010c3b44c498af21402623c3ff05b6311628f861107bd310e2aa864485cb10441724461987e118c37784610b1e1992231c46304b619a2620c1f10bdd2cfe3c88b3f01561bba61fc2590b22199a0c2c3a10b1206144f34c3d858a145238cc2a1068e0b2a376c2db05fd065e37686f282731c6409c414d829a065a61dc4310fb130e6430822910b52bce28b851b0aba0b22515c5c905b22bcc5154c37858a0f4261ac3ad07bd2d2e0308b4a9867105c618c5510c8930be1d183de985b156450d4c2b8e920b82614c4310fb926ee20f89ba984f09ec342444d899e113409686f0984b166428a445188a23092076c3ff071a2a9407684ce984b033421e4c2380720c02610c1370e33013438c42e580720c0c1728304983f154c50d4c1d84b2199c0d68246983716543e84b61845222fa200c40112c1042e22e8b6080e7042c03980d4983305e429247878226123c4d9446988d21b743c34c17801a00f21c3c7e90f2a132a055c461070d01d61f283df00ea02aa60ac9b10ccd304e03683af07c115a614188ee832f15a40cb4c11858a0f32607c2bf079930361d48087077d302e3d486f486cf127c1b34be9892a2fa2604cb111765301e46785b711a1301627884ef0dad300e2e38976980325e42db897697df10c45f74bff874625825fec6f90f32140a5f4ca1309912c465888be897f70acc2824bf9883e2e2a5d2c91917ae156c5d24bf7930a16dc4c14bf5923a16dc48f4bf389da25625f8c2b307792fbe2ae863e97db10c45c54beb87460f825f4c8a1044622725f3c00f001600d25f2c59f0a352f8e01c830497c3162c1c585e897bf2f7c12445cf8b9e14b25efc7370ff12f76159876f07752f6e1d383a90da52f66553889297af24642a8891a97ab0e3420884c88113102c0444bd387661b6a3a5c41100721bfc18183050e96))) (q (ReplayFast.packedGroup 6 0x35ae472817912e92ce630286030b7a14f459c426990b209a26b4c1bd1acf04141394d65838206fc10e4d6388ba2c0266fc6210d3e337a60bc859001e305a116c22d11d135862d785e88d671abc359891e9abf0fbc6aec0790165356e0f281809ab3216423984770095355e1ff871e8d1318b43448aa319b9355611488a88d4f1a9c4d24c1190b20b1460885150a32207c1a981bf0095354e3d487f50b7a18bc35488629aa3124456e4aed82f21504291440785b6101c31985ab15da0f92685c11d1a15353e07d80649a9b15ec4674d4b8a9e14ba6a4c4530cc9351e12a88be9a8b015402b82909a87171c467415382a606026a0c0b1009d34fe3b78a929a7b15dc1c085f88ed3117424886fd07ee0e8c31687f30fe21fdc3b787790fc21e54549873d07be199433487d1056a03bc16f85950ed134ee45d822b117d34e61418203044134de1d183f915f934d63328631157534ce3328a47148134c608988d09a5f182c34e8545195534b65708a4706d134ae20d83ec9a370acc68d4d2995762c02693c8bf1692226a692c2db0b8e2c1a691c42d0c8d34861b48d1f948e309a2e6c9fb0e7e1a14340843b03aa0d8c2e64d1d85660fe41d184eb0e3e198c3bb484989da212233dc2b307f218bc1d184eb05b614e433187770f4a1c7c33d851e8cc71e6c4ff85010cc60eea68dc539160d2dfe5bf88bc9a332d8444d4d1787ee121c2644d159236245c48f89191222244c275845d0b12344e1d18d118e92199267fc22319fd00a642c80289a1f01142414d0d920e16244804d0b80fa037a684c8bf117608ac43d4c5b90b2002c62d4bb99772233a683c4eb0a3e14ec29b88b28217042c4a0845312c534166058ab69a07248c676c229116d333666688cc97cf079442c8be6952b042c54a4ce38c6623a2666c235115d32b629c8cac9967189465946e18a7e1b82657c539195d270e35a89c285c315e4170484d8ac6213256cc6a91999160e29b8ad882c7160c0b147058c4e1c12546c62d1519177e42c80f5009517762ee80570bbd001e3128006995b13ac6564cb38a8a32ca370c6350dc1118635a8460992f162464b4cab8c3e32aa4e1c54519c5007600e89c298db1adc6364c478c66311a17bc02f05ed21ce34e887285c31aac17047298c5e1ca21b3c62f06cd308602e8c20909b187c4264bcd90322f32666c62f19d919b6311866c99431adc6664c7f89da3282500c6a914012b6630f8c7e8317189c0c5459f8c3e167a2d1c5a315b1058e31381628287189c0a140898c520222171c29d05c52a362798a8c870714ec1c14b018c3e2c022d5c53d0b551e7e276879e993b171c64e4c758c5e31d2631c62118c531ee3178c7a981b1a8457341d38c5230320d6c29b03a505360d6814c85470dcc1514c5f80fa317a680cd01117502fe04080be9a03236c67fc235113933f657e88dc99f72164006800b001e1f1a67cc8590016003c00681b683c721640f14be7801a2f9a568c24d15a133de22e8b3099eb122c2654cf38ce61b42678c48b089e1322677c6c10c8133b62488a8e97a315345e84ceb8d3e1992336c6b90cd933a631182570ccd339e0a78180995f13ac6574ce58022053c5974ce38c3e0acc22e8caa8047004c0114ce1957a1a0a66fc45d0cc92d7e3178491074611741ef8b5f0cc93376275852099b7187c2bf84ed0b02140c1268157042933662c686ee99af16dc5b58b4899ab1ab42278a4919a71ab42458a4085470a8c1664cd18756126438f42618c4209842338668999f188423282af077530d60f78c34999b16440f985ea8e9f0b6c0ba874e86cf28e44fd836699970a9c28a4cc98c421fcc3f8876f0fc20eec663c665198b0a9c529436984aa199a1adc35b06d217a24fec9fd0d05330e10c8079165d330609684ca997f15fc28147698ed20e42655c58919552bee2bd862115f532f61d18bb0997704d456a4cb988ba2b4a3cfc6250a8a1e7a65bc62114ce117465ac7bd0fc22b4a659c38d056617a410f850099632a8c3414caf88ba32b6159861f1957140437287e70cc932a61018c0a96f30eac5bc8c74994f030c0628079016d329604b83ce9947095446c4ca18af215ba64fc8d9121a2f1c4824c9d8c5a1a0a622c219042a04046224c9b842a09a613382690095326610c82150a2e14640808351188b070402545c98cca19a42c7825b0ddd05d64f58a39188a0f7c1f285c90c220eb41d78174988b27ac51c8c44992f187c64ac6b714511e7e2bc879e9927105c1e64bd386a6041402543b187622f4a648c4470cb6045c07980de98371dfc312843b14761a141b1810d00de03940ea804d0dfe26cc38a86db180a034c10487809503187c2c98a808707187c60d40eb81561324265838301d61bc242ec85d001a002c00787b68d4f323c49186a71351323e34d86b31249323600f801d0a09322e02187b50b2d3226048809901c11d7e195875f0e29117e099845f099511ee42c847a990f0c4c0134c3583e61bc2138c29918690016002827098b7001462d45a9800a16a22cec0050b39283e0028a0e97cf00145f34051800a0142027c005009d00ce0028032806b001401a4037800a00da0dbc005036d11ee002847a8b4b00142d24479800a11e2597c005165d277e00289de809700140254c858e820ae2641c4990d01320607b80de98ff16244f347d18922) (q (ReplayFast.packedGroup 6 0x25d44bb88e5138a22aa6d6cdad1bd21adc4924e4f92760fe44b04e4d933a24ec4d18961132a0b6c1d184f30b6a2bba725c61d0c322532724c08f00fd308e16d8c229c8f269c4cc893712ba264464e82db1c8b2a8c5464e43933a15ec4d14e4191ea2364114889e9c7f244c487891b0b56247a71ec9a90c5a264a71bc6030c1618c428088e69b1f32941e78d5d0122363c1f84bd397a638da3ebc7d717c538ee71d84469a87350c4664d258afe349271dc6b1079d38e616d8b069c6f262431388d4991f1a94200862b0d0a1fcc3ce86e3191e261c4cc89a50c3e212271ac3091c5d38ce48c86a1131538c611c888c9c5f0a7c1684e2d9336171c4c94da39b46247c35c89789c570e8c5774e298812254a4e2c179138908ce41882331241389616d8d848c5718ac71289a69c4f18ac4c8862d134d1a6e34d89a70d3a267a358c07b0d613896317895c9c47268449186bf12f9388610183a30dc1387e6d789a913421aa44be4db59b6636d46e481131b9531264c4899b18922682414c8290ccd28863268653165a26a44928a211c3626c41b44e1d9316253c49d89a9132a2884657897e9c3721444d4481b807e05c4009881a9c330c441a581709c2f32442714e15808e01241394e1386120a7c01f4e119352268435589229c1f37ac47986351329383649c899b1326257c4d08897080e23c2357cb2511611a6e34d86ae880f02942034e0b8c32188c4694e0987ce0b42703c1f5123138064148e01131132fe30f8cbe9bdf196c6f74e05833e0552344c4851b421a246fc8e031bd226244cd88b713420b844914de98d3a36b2344c485168237a425286889c0736cc6fc8dff0d0a1fcc3ce8501105238064cd8579134137fe45689811306239c64e8dfd95462f1a6fdc98f131a0b8448d4df9917226a44ca899d134623cc42881790f3227ac4e24df791be24446fac229114937ce34286831b9216f46e54df18c3218844a54def8ca60a326f6c8b91352262c4ca890d133a24944d181f50b6a095464b4de99bd237ae316863111d137a6307860d117226544ce86e111e527464e889a69b4336844c486251299379e46d889d047221f2358c0f501bd1016202893712ba0ffc4bd46a58d4a269c35889a8950b0a3c4b08995150a24ea6f2c8cd118a233c2d588c08517015c02a828a8a4313cc2904de392920e8c4ad4de1928e13cc4a24231916e08c44784d6b9ad622aa6efc8fb074623e26eec31306120fb2358c6b112fd36966d289429bb722dc478822f112d376645c8dd791e608bc44c4dd3930625544c0892f05b62a326d5c507109a233c0b088b0851f36ac1478960991f18ec30dc6190c362622352c6a51ba62692352c69b0d4a25f2353cc8f0d4d27464cc89871322269464e8a27109910064d389a9080225fc31586b10c3218ec4e888509bab260c2e3898093b726444ed89449ba71a7c4bd4dc1927237044d04dd18c3e2c1a6e7c8f1044a2352344c9a3131e265c4d088b3130a25e447685c702f21a7c3444dcd9352257c248897c9b4f369c4aa4dcb92ea12444ab4dc99346256c24889789b8f0b6c4ac4dc59236370e4578239111d37064d4895f133625f44c98d530b551d0e4d1898f132e36dc2e387429b7f268c4c78aeb132d36f64878dbb914636e611c88829b6f263c16d8934851f18b41474db5934226a44af899b131225344be85790c4a14045138ad89b672c2c4c184f3130136be6d789a30d3e25e26d7c69d1b5d36c64bf894f07ee25826d7c6b512fd36b64d186a1123d33de4b0897f19ee253a6d5c633051d36a64ae849112f510064bf8401134d369e24889729b4b11744b94da38d6e1ad448b4da18c3e18844a14d9f9b3e36844428403128136861fb83fd1115367e4a9893d0816221a671cce30c6e18d44ab4ce399c623826cec8dd11da23ac4748a6711c9366e22e8916836306c42344d4f9a9e138a69cc6311a7136662bc84ed0395365e4c9845312cd29662aa8a589b2b0b6c1d182ff0eae185a6c9c02101891b5631286d49b2309343348c8f991e248435089a69ae72a4c1dd83a512a1316e10586f8972b0fb41f782ed015e316a00cc133026a00624d5c0971ae503360668b948c5718ac4d588da952f18343018a9695f30acc57c49ab8c5626aa15bc7050af20ada39bc7370491135626a84d30799363e17580368d5f1abc4d14d8d973e144466141bb8bfe17e40dd80668e3b1c743794c9583ea3252634c2eb05da002c01b4305860231a41824d8b8b5e17aa6c4c36d05a1361e2128d59079d28265048a0a818700840614c4582da311428d4d85874618bc5824d83915a08c44734d8188a610fa6bfc6410c8610c42b0411b89d2046c2704b35884e157c59a4bbd88960acc5de8d1695d7171c5758a829afb03446024d7b840623825d4c52f175214c20d0c1a10019139611c888684db17dc272426b84da09ac0254d7986461bc26bbc8e104fa244a5e9c61f0c46232a42cc85917a5311642c8c449937216464d4c9990b23262002c859000916a642c85a88b3b21642ce4a0f90b2283a006c8590019002e42c800a801f216400745a590b2169223cc85908f1277e42c89de83cf21640f3404b90b2012a132c1b504c911b642c847108da012a6bac3ab090e1c7a6b9c41907a135c607e84c09adf0fec4ed4cbf89da32fa656c57f195935b64d1827d123d) (ReplayFast.packedGroup 6 0xdfc08b84850d123a3c4e9411785e2045c2714af39c1e368432b8df882e719340b946ed83be2d143f98ed905ff1d4c3d38e5105fe2a3454186ed1b6e256a376c7a70ea61bb476a817905b6229a1bace4d129d05ce754855b0ca62bcc0b98c8706e911165628ad2880f2c44684437588d63b7a1b7c4a51d0905ce0b98c0886d70dfc4d4433f8662111402a836b1a9d05ce5798ea90a22194c1ba8657067e15742a883cf194a02640b98d0b096612c46ae82cd07e105ce2ad855d058e0dbc0b98ede86df026c02a836f1c7505ce16383cf0132012c0488ca50aa2383c2ad8dad0aba144429a8e17090a383420382151dba29f451781b903be005c3fa815515c605cc6df8ee315d615ec4578a9912353b8e48e88eb1dc308a445843759d52194c288855b15e6195c198805506ea0dac19f83cf194a026403284e31dbf1b443214edd91722494744c22911e52bce754851115e630242888e889a17342c1f74edb9362140276cc8af123608a44744ed78452239a203c8f71206101c4834ed5926627144514ed39166247c11488ec880f23ec43f88d9080e2412765c91b04f223a2714c8a712261f1e11488e0807b00f43db82290f8d31266d98e011c463a747658e2908ba22dc491899b189207d42da879b0f7a17aa714c97d12e622ac48b854b04aa07d464b4e239b46388a5dbcbb7125238a449e4ed19d3a2512767cea512bd3b3622e89ca9d97268422e89789d3b3a744c94d1f9a3e282a6b7c3a307b20eea606ca0b148e2b8245ec5bd15c1095e3348257121a22f460688f494133b347658a091add3b3647c83fb11f535be11d8d6e9d9724441fd89129d57095c75588bc9d9325341fd895e9d8f19a43328b2b0af6241c505891e9adf229c6b788a486ff3964551837e9d8b2a8c4df4a85921a26744ca88b911e62ffc101817909e62a1437a4ec3923a3b064588ebf847222422b4c569134d3af647b827b121d10962128ca49d770de41664dc78af617aa4e9c9d31b8e241219fc3c9043106c62bd8b6315a616dc2f585e901e20cfc0d8407d80fa00ca6a6cd4d11a13ae610a8c08971b2e344864a858f522a1275bc90b11fe117447c4eb5920609ec48d4eaf824a3aba759cda9134d3ac648689a9124a390c1b44e478f9623fa2b4c9090ad2391a757c11d088d2ffe5ff894e9ceb3a643404dc7951e241a431c86315c2242c73a88fe85ff26344998bc51b8e0bfa58bc87d162e21e2756c9571536223a755c25d11e91bb646e88e511c20e343764e4b91ba1c7c47446ed91ba1bb44744d57928a24f44a08d57124d37c66f88e4b13493aa62078e789d4f08a44774ea592a6117449e471d8e3a059274fce9f11bd3a8e28285eb1c0f381c4564ea180f200ca74fc27912213a7622e89749d3724044df88e69d3303742de88ed106e241a06ec903106e23a2027c0dd009d33a64d88ce89d2f12941f64e9591ce044c4764e9392362e644918e918226247a747ca2703052cee2808da4836f06dc59d8e170956129c0064e8d930e189c4694e8b91ea09f446c4e899c2a0852743caa315c1218e492891310c6245a5bfc6b1043507fe0ff8b7e9c3725644bb8e7f14392b6e49c899312be3a0c51681a595461a2a0c1c18305060692404c0c510122b6c0604a6d931626744d48e1b13622c021bfc90b1326266c47885c7137d06960d289008307060c47341a5909224120c1c8eb168620ea08bc2cf14da01242238c9106fe045c008800b030606940f44e85888e138c08b8e3a97332e644804e83921609ec4914e818b8e2b824e8c6a713a139fe482827b1239274648488ef0506274273ec46b05e139be733866916022caa0efc1df0b7a16dc4c641df931e171c4cb41d98ab6157c16541c383be07640e1494b9296266449b899f12ba26941fc8e6e9cbb261c4cc84ed1cb939ee28086e50f361f9c3de85eb13422c044cb4e79916a23bc114892097e72fcc4aa4e7791d615ec47643fb87460fea643c3c7190d39d63e588fa9c23384473989790d56245a739c6a90d5a247a708c97f13461afc492421d8906040c082821d1811285e50b8aa69b5b36b47084e7196222302737c3a315f52ce64938949127a253c4a282db167139b64a3894f193a2512735c103020a086a6f2cde511a129364cd893912be264c2d589a08d7725244a086bf12211ace35d86b3133e1adc49043fb87f6293235dc923134a1aec4d04e6984061b826a3c4911a69095e12b8d469ccf240450589189ccb0fb4189834f02e20f1c1f64e639cc625f435689229cc71a8434f89169cc3340c4784e5f9c02368c33287e50f3a14045914b1f963e246239dce010e75186e30d89870c3e269272ec987134a32ac4cf4dfb8406072a3cbc8af1bf6260239dc79b0fc21994624405984d2086a00bce0f0f6e1e5c3c2873b002e00f402c869d138a396e5518c9c984724cc458898d12b2308c4484e579c1e387c72a86850fe61fc43fa87a70fc22b8c7288e591b3a395c3108947128a2f1c4524e59933623c44c98bc7116d395e334845d128e2d8c4a44e559c3e26744d4894f1276268c4ca8cb712fd394e729894d0c522352729c6230c42230a710cb11118a234445e88bb119e230c44d8e211199393e4818c9f113d33e62f08cf88d47393c4a7469b8d3626a44d286a31341301e60388d6868f0d1c15082c89a17342c2234e5192f2)))) (q (q (ReplayFast.packedGroup 6 0x3aa400a82a70a6a06c40078e1f067e3684012855905e2383c70181b706fd0096153802502e106de7478e04804b387c0248535004a385410a81b6867f14d415e85511caa387c707837f13a61fcc3fa87a715c639447278a7d1cae2cac12a891f1236299c487400f8362121400a82a7094a003c19f85591b5a1294147853507710cfe153833f02e10dd66d984e8867f01242b080251c2a085419f400f8362003c0098511057a36b401084a5090a14d42a8837500a610943f987a7079233a432184db18910f265888de48363003c0298057090a005415382bf057606c425e84171c3e014c29a85611b1e06de5e98e01036e2e3a0d8c2bb057e0a9c27186990a6a0c2425284bf1c020ed424284350ac2147425884d70fe61fc43fa8b410f3a1f8457183c90a6a06c430f88ad1dae2f5a0d8c8291656336c40b886b03622612258c4a5090a0cfa007c48510922cbc59d82ff096212cc00742ff9c3e0bfa59dc29f002a0afc15d8797165f0df42f04a739902085c6044849894e12ac00747d592e61ad44c247d39c7e24723cbc5330ac11a26472845d11bd0bfe14f8015054e14d42998b4105fe288472a855d1bf10bfe5a082a70a6a10943f987f10fee1e743d387e10f2a396417f8e011b4236cc59d866485ff14d43d38e51054e0af45db82ff131e2ebc4a28e9d154d13a63ce87a70a02374a26bcb41151d10961478e04877336846fc87970d1233e473081131ad906962bd8ee2822f19340d281170ca607fa08bcd090cb63aa42af855b002a045c1dbc171009238540128eb8822f3aa432b81a50cb615542ad82a70a6a045c21584170ca62b7c70641179d52195c32d85550ab6121415385350ca638346d9805115e20dfc3f981170c3e1e746528daa83ff398c4d4897f0d7224920d2c64d1a12195c75486530aaa1294147855f0ab6121429a865b03fe06946d083b91509069632985550ab60a3c2af82a70a6a06945c784251bb106960d286a112322474489891b121e15fc2e382db1ba106964cd89391326257c74185c7034a2ad20ffc6cd002a004c0ff84d70c8507fe3298555094a0a3c366855f0ab6121415385350ee638646d0817109d201242178025165e2a141bf81ff076d1dce36684e38846190a1dccda11b660ee44cd8939129a264c726895e87731a8448c89111226246c68e890e876f36846d984e30fa636ac3cc87a10df21dcc3ea83a3076e0ee44948a73110d1f5669289468fa724bc4a1840d1119138e6d08db309c636ac3cc87a113d61be43ab8c231a4a0e8c4538957178e2382271c92f128625547128980880b236c4508225117d08c6202862b0c3608c448489a51332261c6d489210afe3482118c62b0c3618ec11887d50fa61e6c4fd8e1b09c6323c4248da696ff32045bf4e5f89da3b6c2c044e397322124741426d84da138a726c5c71c5538ee22e8a0a9c1b24344d48e0d04aa2492715c2db07f238aa659c57909da16dc6594a8f8d0a385c5478d6c9c6f246452088e69a4b253449e89271a4a251271ac3a30e3d385e48e8a4111d51a8e3d38a2c86eb1a8c1ba4d53931a2674499895912ee265c0ef8d531459384e45785c7116138364c5899d190e26a2702c1df0d0137fe475827d123937be54785b716a9354649989971aa225da6b6cd6d11d936fe48d827d11d1353e12e8b629a17392c4704d098cb600fa3a7c86f108e24cc4c6881d112222c43a78c2299f3239c48c827d1bfd33a62178b2e994f272c22e8946990f21344d885809893329c5974a4d9442077c1478b390d0618843f987a714992cf646f862111e128864d48621129d0c4e702800c807f193401f4051973237fa01fc1730ca63aa401f80510626288460441b7836e18c471b88f1117633a446c4a218ab20b2c2aa8a20879326244d088b712463a0c66b899a86270144754803f02e6194c18983c918111c663f987a71c9d0f262af81d9069e011c38c82a71c2a2cf41e48216967b13041e78091167a342c25984b1059a02cc1f84b3d8cae130429a8dd915bf398c147811710c6386c57885c71b950c4e0b983130ac1288670a86d1042e0f2432143139812194c02886d11d52387c0b982a70a6a3b7418984491afe398432b8db303be045c72f861f1d350dbe08989008627194c0288e1f06263b74707803f02e60a9c29a8ca50cae077c08b886315e212146ee411786fe1fcc3ce87a71c9e3b0c4268af280a33aa401f81730ca60a9c29a8e7d0846045c2ac85550e320b2c1a58e8506de12142538e3500a20cfa0dbc1b713a50cfe5e985550cae380429a8dad06122d0442281b797721fcc3ce883b173901462118adf0cae3a1425384ab19f21214700836f01222d040db80511b5a16cc59e8157061221143f987f50f3a2b8c2828ea313090c2632b898b1352187c51041179d5200fc2118117059f1b34321411782e615846048ea9007e108c56f81731cfa329418883090ca60a9c29a8dad1d2e0a3c08b86571c0236cc0ef833f1d0a121434087f306fe1e743d38e4f15e6187c28041178cae37b201fcea902e600fc2ac855f0ca614d408b82a7059d2bce47382831bfd0bc670f898b135226544d1894f12fe13ac22e8caa859f387c6d086571b6637b41bf8df71cbe312475b41179d5205cc01f85590abe0c4c7098e190ca637bc29a8dad054e0b3c5798e0f0092368409e86570bba) (q (ReplayFast.packedGroup 6 0x249c47b88dd074632a45e343dd945a1e943d587a90e5e1fd4341868b07ba0e8c33d878115bf239c101890087bb23e446f83fb040608841ee86f4883b0f5c1478a03149210742e383a305b622c44fe88ea94e725842e3895894cf0f5c1478db3145a1e943d4879b0fea1a0c73682b310a129366a188d6949324cc2e3893a941337544c54a03928e171c4a746bd8d7a246a4fec20318162bb24edc255153216bc33549d188ba344a39bc20304aa0da413c873683df07bc2e08c96939b240c48389050b6a269e483889f153223d24a5c229116522f64bb8135112121560de80f70095022647288df1176022443e434586820d12424c4f310a9206e73387ef8cca19a4686858904aa247a2cac20318dd0e9e6f187ef11d906ce275845d0cd21f943ce83290fbe1cc43b78409056627a465783bb077a165430a83a70492091c072814503651fbe101878080b721b402d88648f2f1e5c49747d3994e266a3cbc981128638d44aa473b920623ec47b8ddf0e3d1c3e10188f08a6739bc75b8da5194e15fc1b489111ac6245a0b8c04502e108c649c82310a651ac626586b08ddb257c7678913141623ea371c0ad00651ac648b8a0b11fd07263d48ae30b8233740e485ea8d4f359423646a5822625e234dc9a1124622f4485463b81f603f410b462b90fe220450588968bc32524089894c8bbb256c089895e8ad310a465241b38dde069e5ed8c5b0da506561d188de82131c840ca40ab925212444964075901e219449985c70d0206cc722404d85b6112423681a7009a1fcc3f887f70ef21e9c3f08795188e0f9433484cb0b960424075404d85b613ac51586810d0a20dc3c485cb00c201343bb878f0e1e02ac265807502622e5a030c79b0fc22a04241405b80c2016c43482db0605120e241859504b2199a2abc9031416246a299c8f71416243a291c57f09d62f1c3d2879b0fc231ac426832916020ab42338158888709fc221451f84722252274c00b182d12c61ac851e872b0e541aa448388c62e5a1c8c763072111be2ca825f0ccd05de0bb85cb19b90d161a28500805b00bc01685228887098463b4329856a164c28041b38d021fc43d787e10fe61e746948cbf109a16044eb8341036603c41af8bc3065111060b08cbe883b240c2e38904880302441e943c7932e25dc5e285e88773241c4df88ec86cb1ecc3fa435b88ce1194377430d84aa3252184c429135d0bfe434884109450bc60478216857b0d6c1b287bf0f4e2a3215dc3f3061a0fba0b8c09902e105ce286817285271a143408d6d0b7a36fa144c049188909b627985b515a634d468887e50fce1f7c1d383a90f4e2b8c4fd8a8306b61a0c14489cc846324e410ec92708ba24b20ecca490d0505c623683d280b305b402c403f8b8e2bba012c0491a1d003e007834f02e600942aa83b9078e11bc23586531dbd0096329864d02e60bc4007834f08920a9c29a86570cb6110c01f829f03b2399410e862b0c360a9c29a81710aae1a6c7008e5d004a09b433287e50f3a20ec6c141d988920a9c29a854f0aa60afc34d82310c560762118c29f07da0fcc15f8511069e30241188e6b083a120a118c29f1b19087623582bb0d4a08c420041d98962252a0b9c64d02e50146028898a82e7194c17881d9001e0d3c0b98171043a377417f8da108920a9c29a865b051e195c7008db31bda36b40ef873b0fe21a0c7418b991d2639fc73d8293190d0876007834f03b205cc17881711bba112415385350ca6389c32d86570d4e0c2425889d082e719343298441001e0d3c0ec82ff0cb605cc15e829f0a220bc410e86570a6a11246d68edd06fe13a47638a4d0c42148653e88f889d3077c14787e50fbe1e9c4fd87d315c2393a10ecd2b04391106326844089b729f45c644d7804202ea220c6530cae076432d8173057a1444178800f08920a9c29a8441053e0fb41fa8e271be21a9c26d84d7134a26a44c9899b1d0618ec2e389fc89b7389c3f287df0dc627ec31d89db134e24244cc8e811241135e22482571b220852259c8a712ae256447081790a4112c66f88a09004911067138df10d4e00945048568884b25041c6892684db09b44ac43fb914a05e446f426d93320fec4a341d983b2109432d826d007d109615f8d0883b33aa400783cb069e156c0ec80150fde30221e4c4eb14590ee62a8855902e10ede4bb86bf12390bfe2ad855f02e10bc6220800e854323dc47f88f90f86240a136c2bb0ac106de74488b88137228c46e8229121d009676489a4801f0a9c29a8d0900260054150829f1d52195c326800f088e196c3298025036e026c1db83c90ab237742ee82f118120ee4136805305fd0f26329881b00aa014c2f08796877336d46d343b79c3e0a7c1508013054e14d428882bd0aa2302472a85dd16fe014c7578a031b820bfc5db828f0dda37246e5890511ee0cfe47f8cb711f1026e32d84471922139c69583110696026c70c80550a2215445bf8e531c4106de01282a10ca6005432d8013053e0afc15d81b684db1ac46408216836f15840db805500a6178429941b7888e1ac45394025802a196c2ad855f004a0eda0d8cbb7121624e44c9895f12fa23c44a682db0922080c6c240258aaa156c15086530cb6004c648829f054e14d4630802503fe0c2456f8c09022f10ac6524025884609b2007c6530cb6045c2428d090cae) (ReplayFast.packedGroup 6 0x1e9c3fa87bf168a2732088c1df1c1e387c0558111101e219449388f71266087446e86210af6080c136411183be02ac088833f0af6077c0d28cb711ca3b1472841a591be109456141118156241442388b1128e1f4c4bb88eb0c4230343758409178a0a0c10189bf02f2096c3f987f50fee1cac3d38ae30f2a088429285ed154e1344088822f05b207b461040ab932e22cc4768dfd077101d6730828f0cae3aa4026855d005e14d421a80750156288454240ab851e077c055869d05760694494893309e619ea0d2c28f03be02ac34e81a5120a227c64f857b0f4e1efc4d341a583be02ac34e84bf034a073c4ac84b315460af20e7c2411dc502ae4838997129213cc31081ce80eb0a3c72a8e1f176e1d0c0ef82bb0f5613cc2bd80ab06ea01d41208cb712790af63408683050a0af414382fe84831a7427985ab0f4a1ea43f087af0fea2d8c12085708f570a3c6a989590c2235423a1cbb712b6378c6e487428e5f236c291c8a1045e2202290c8b311da08bc449413b885e024c09d8d92857718842908b38815702ac10e8d3511b901362918989005e26843e38653135216f44858e3d1d52158445b841f05760fb404f82d31a0e1eac397804d11e1148e329802f1012148c01789850ca6262c34e85350cae2bca410c2b31275148e6d0802f0a6a195c6d68ded0226383c4cb89a31042212c43889491166148c47647c79cc2368401786571c02194c14788090f8e26144c58a090d3a34b448c47c7805e195c29a87c71bd9218e35b836890a3338c483895b1bc624d46db889311da29941d38776907f0acc6fd48359ac2199240ac8a5061a2442404c36f12191f3e76e87c782263b4a0e7c8b311da0e9c0e747878f8e229a3a7c4eb0f3a140415687a7005a0e8c38082030416082442d889d11ca056436b81f507ee117c0998787052d1a8e6718d150406236a2fac22912210dbe1b789068be726144c189731b4a25545ae8ad8805f195c01744e59b96347c48d44e1914e139448942d585aa120e41888a0875f025c21588088707080c3e742d5963208bc6f342b19232369c68f41a7921e08740558d1e830718b408b825504f605d44098869108206cc49e41758c5a0b6c51e41179222244c22e859481bb23ec47c88f711fe3adc2ca40759156254c4a088e505b60e8c4fe406198a2229a026c1791a7100be754855b0abe14d402686990c7a17cc007802f120622bc4c0898d1262264c48d8255046a321c46682b3128a08e44d7888e805f013434c86530a6a0dac02685f3001e3aa4366863d0d32194c2ad855f0a6a00bc1e6844900c222e4492823511ae26bc11c889880c318b403a80610c3e39bc3ef89fb0147386c2e3886280c324bc03082db12a901d663082d300c2187c73787e50f4e2a347714061930639140a4404d8ca63aa42ad8db30abe14d40c18061009a240c4578981108621b44ba8995131a24c44c9861f0d3e28141478dcb12ae23a406e82030fe61fc4380879d0fc20eb41d78cbf1502118c00e404d80c2060c3298ea90ab636cc2af8535009a26a471e8e2d140a373456d404d8ca63b7429a8ea90abe156c329818300c2069c30f8db3086a18b416a807509c2241440e884710de25644bb83ff09221a7c515804d1812045c34f895909220ffc16d88b110de211c40e862d0c3e22443a7817505621e643ef83830906118c50e86ef0fe61de43d383e502ee028c37d44e1886a14d4754855f0306156c3298061034e36cc16a80750c5a187c2bf85c706ea07fc4318d2d0fe61a8c48940758c5a24b4055869f00e90dd631688fb145a1ea43fa8e4685ab31841698ee30c5a187c2bf85c7151a2c1c3d282a70fc2324c2248ceb0cca1a8448b41a7931624044b9869f15e501860c186531d52156c2af85351b4201844c08975132a26344a2893113261a7c2bf82b31ac626c441d40619d52156c0c186530abe14d40ff8e1d06fe00be754855b0ca6157c0ff8e1d0c5a0f746d08db30bc614d403085330fca1f7c3ce87a713f628cc0168149005e24cc75e8c9c805f18b4017890510de2cac4bb8e7f036505264c18b99193900be159857f0b8e213468d87990f421b9401782d305b20b544f587ad0eae1f9c1f68a8313ae15c466f83f508420524455881511fe069c44540619b420a3c0308375126624ec496892f043a2924055869f1a510dd65db8db306ea262c4aa8a091b4e32f21bac28f1b420acc270837512b225dc3e9859589221bf21bacda10afe171c1ba8e390fca3b3c675895289c333dc3b8885080c30a3c6d98941127a23e44088867107e249c4a1894f140612443e5869f14561fc40308a6683073aa40c1846b084613841e685f5001d060e3298ea90ab6157c29a8183120626044ca898d128a24c44c9891b05661a8412a8c8687bb36844a6891111f2251c4a1894f140616520c1cea90ab63684329855f0a6a060c69582d31bee39841c9ce0f07ba0e4c499893b121e23dc52485958afe10763508d2c87270f741c98ee287bb38cc02843938566383c2bf884d160e1e642e389eb1069060e0c18e0f1252257c4ac893d12aa29cc15984b3146a21320d3cbe3034e0cd43b18392830736841478db307ba2a1420e867b1d0628b43d287a90f36060c29083a305662b7c37a43dd87ae0a3c6d98da1150a107433d8a2d07ba1e94485894d0b2a23c233dc8a31266))) (q (q (ReplayFast.packedGroup 6 0xc0c57f85ef09a2016c0f980188cf70ac400b84330c89178627987488b571c042798ee28a1f05ac4ee42b1804a005c329828f03fe37dc15888ff1d6e2434272c8fb09220fdc6ef8cc910890ac600b82b108d710c43224401939223921f9c3f706dd0e0e310845d06de282c3ef89fb0456238439488f286df117448988db124a0e8c6648a4e8563194c14782b11bed0cb63688640856307fc310811705620bfe03c89168563195c22e81ff0c42045c6cf81970dda19a450583a31656236c49284f309222a720cbc7df032e27ec10180a311e5065e3f287df13f6028c5ff899d09e61c0208bc88b1102221c44c845d065900be48b822b11150096012802f022e194c71e8d2b05a6106c4c489931216005c4f68923135226846d680311d0e1f2208bc02f129a257c1d189930c662624275890b004a368400b819713520ac46d681170d350ac64af898913261b3415889390e1e0fe41d1863309d60bfa158c6cd1a45065e01280170d8a19020bec41b0c7d00be017802508360ac2017c0250802065c4aa802f11ce10bc0a6c88d04562462017c3a3130218cc480891904aa0fcc4c286b710d6205c0128da1086a11ac362898b005e2e643418d2d181a1fcc3f8858f0b22119c39986dd0dee1c5439288e700e71cac1018b470e02091c039814d02fa34e20cbc3f3032e240c1b78b2c832f10041f98da109ca0e0c40c884310da263c48d89571262162435b83a30a8a0acc1fc8d3706d2119c23287e50f3a1dbc5fd85010782184c27784f111d20da43ef873104aa09e439b824700de065a1c1c3f3004a143c27283f3004a368400b83830b2b10bc323438399c613ac42881130ca60e0a272c4e51db1155e4748229115d139601283f309ca143e36287ce89cb0094216846b802e191a200c3f3128a250c2f08653129d0c5e1698381062d019608c806487072ffc49d8961113223cc16d838285ff302c17f43f3804a0f7600b83c98d9a19021bfc223044e220216cc90f04562372012c65300490aee00b8a90804b009436882ba857b25f44b989750d4a25fa151c9c30c222bf20a4c5e112850376445807984562392012c9cb181207fc0128da1002e083403c89031032210c4c98945132a2604768891b1d6a155c3f287e70fbe1e743b787b313f628744ab86450cae0fd420f8421013a36cc4c68931111e111c2bf82b304720c842b985090776063c0c989f880f307fc012801701ba19141fa841f0842195c6d98e1d013a111c15183f31986055c31683dd00f226247418939133614e464e8a2713d101e631681ff1b4214cc3f287df0ede27ec0a48da107ba11743c582bd00f223dc656890480f3117412a827b181a327403c42bd921e32b448e409d813a085c10c8e1510a9060e0de804a81bb07fc6d0828f01ba242c4a689891352257c6e6892309d60e8c61381178fe61c3c38040dd851e037422e837e81bb0a3c0ff85e3002e191406e82bc814707fc05140dd83fe0fd421880dd05b2243206ec1ff1b42037408b861503050e4e22e8689129e244474f8203148609545ef42ff874613ac37a86e5056614e41e48d950a0216cc69e409d80f603d404e40259c1e368417f802513950bfe00b844905fe191448d84211b8506c611588e8804b005c3228c090362108458d81b1084200946ed4103845623c2012c1b1004a0dfa03cca49108e21bc29c81b2804b00946b3841f0842368432b8a5b042e0e4c081809d05a601e41f9437f8cae0f721bac2f707bd0af66d082bc8363178c15d81b10563005c32241b19b42112434c833f0362201c42f88fb121a242c48084910ed221120d8c4490361060e0d382b10a72060a19fc33f11f1045e6d081ff067e0dfc6d081ff067e045c4c48b9906e9045e6d081ff067e045c4af8dcd0dfa24e208bc1a706ea09ec08b42bb802e19020d8cda103fe0a3c19f82ff05b20fd40d8843105750b666d082d913510aee0ff8ddb05620aec2008d1f092208ac44344019226202c4308769149d0aee401885b11c2236c3b48728836336840ff833f05fe0aec10181b106ff262c5ff893b09d60acc06f41b19b420bfc0ff833f0576080c53e8375131213ac0d84375834e0ac427582b3022e14e406f82550746204c434884103650cfe4a6894f127a2444196c4911a3d0bfe0ff8903132613944ca42bd857a201c42f88fb11f22434485890111b223d43b48a42857b07fc6d08b1d1bb60af416cc925131623cc5ff8a0b09d6080c3a442bd94fa138450e84911a3e2c6c40588610ed1037606e8900857723cc46e88e10b2a239a136c5411159005e326801684b70894450424192ea1afc48d421d92aa231448988a7056e25620e7cd27119505ce455882d122d037e62983ba802f005c76c40ab915e0146114891a809b2b0440a4017802e3022018c9a10b7a26a2017c9850b7a262a00bc6531d5201340288173022205c42ae802f0a6a195c05584010512012c00b844701be09cc02a821505de143a00bc3490a3605ac19680310f6e005c1418784815701440268173051211b2028c653009a3aa401785350cae16b400781111c3e37b402881df1cc2044c05541a583be16d44ce411188d6108c1e6404d8ca6013203ac2291225013601785350cae01344d48dad06fd013603a86571d5201342ae802f0a6a3b7470781df022234ac6d682d301563b8c2bd8ab70f52) (ReplayFast.packedGroup 6 0x1b6302860b09d61d3c3688e1109e601b432b897680db0fdc01588f113a208ac2ae83dd112d00ae1fb84f709ea13ac308860b0c0a095422e86690fca1fa43b787790f2a1c54506873d0d4a00ac5f584c900da13fc5c040a38c16181400b84850ca619346fb80a3032f269c4af40a38c0a182c275874f0ab607fc051891707e6248a051c6050c1613ac3a784010ab60fdc0cb80a28e9f26244c5891912e61a8e22e87ce89cb1b0c58a41179db2045c72042a191fe1afc47c83f705422b3c61d887e874f23ec47c88ff0c6623d442f8807002e12142f1864d12163adc35c8653121a2bc43b489010ab613921c3c8a10e32236a08bc1171bed07be14789a305260e9c3f841178c9a005c08b848503dd08c61fb845d0746188450587e50fd21dbc3bc87010f2a283438a873d005609c4105820908be132c36981350e0e022a0f7ce6119c6388c31081ef176e08c44a98ecf1252256c3768ab9154d08c63108e23074608c410188e511da1a243e188dc84631be458287df05b608c20f7ce231d9a38a44e5862119c63b4c1c38c3b16461a8c29b85890fde095465587e50fd21fac0f7801f056a1e54374874e870f0fdc31089d711b621f45058135070d275e1d18621040629d437c888b11021f7c71d4117802e194c326828f090a045c4eb846b8abe11aa4ebc4db03fe275c4af897d135224e41d1817493af18844d389d70406289a08bc1ff1bb6367c3108117134e0e8c53a8a2791b623cc34487ce9443188473049fd86d2366c33249f98a6e2d243d1872493d727cc35249e9885a1c46366871093af0e8c30b87810e2e1fc435289d693b7258434e895a87331b342af839914ad275e4878c271275274630889a9134220b449c45ff8bfe01a603485fa939f226454d88f2844f089c46d49cd8b6a251a4d8c6c30abe19022f0c2370bc10d361a681f8934f197c76789610f9e244a1d6c3ad05ba2c12141c9110d722502039c28300e506ce1d281b2825f14e4097405d8c660172221c6a10885056629d81588ed3187c3b445c9987e1722428c67910a1212e1fb884a913f15e466b48158a722052409c621102521c635b8d4e88df1a8423741778c5a05da38cc53f0e311c561fb871490d30e946c041a58bc60692039c63500e506ce00d8c1a825f18840d9405d80ba04ba075cb8901d5056664681588ed31a7c3b448678d6e276a42cc62113a1215633c8a8e90a30a3c6f9484b87462ef2420c4f31a09198e30f8662905b18bc56e417587fe05d2259cce30965205630f8d1c90271a7c5af48098c5e2de216bc62f05ad1f0e20487c283df14dc0f741c98a6e07223e7c6a11a3d1f1e61d8d928f6f18b457547ab8d522f423c3c6a11a411e163508d328e87150463c446f8c3e11ba394c63315691c9631a8aa882ef14ec0bb43298c3e0ca222dc62508b51c6631a89c48e2b1884638470f8c6a2bb237ec6211a911bde34f8cf08dd7112c68b46e58d6a32da362c62d169d1a961fc8e34834b14740d2469b87fe35d226dc23f09b5131633c8de886eb0de470441c183822162097c12f098a0dd2249c4930cf704bc26546478b7e26ca00bc64d002d1786111887c874f261431283a68b573ab447442f785ee2492247c4210c890f762188646804b18041b881fa80332d4449e4017802e0064012841b0c890dae49c836b07b3150445b433f867e150429e88b2867f24d429f88a2804b39844e58017004a00641ce86410d32194c32b833f072723d447b8905121a240c46c889f04fa150438c8c9c867f005c00c86450842371400b802500321914210839d0c821a6432b8b1d08ba188419f83839dc629f431684f30b8e327460687f3121e236c45087a70a822aa219fc0170032191421086531bb10bde11588f285bf05ac64c40a787ee0e8c22e849119923a643e540199cc2390400b80250032194c1ee833f1b5a0a3c25f83831236247c488880b10c220e448988db124a2e9c1d18203137e1fcc3fa872b0f4e1c0457184f509ee228429f81791a72149405480a707b20b6c16f82f70dae33240f6876508ca00ec2f64383802e0064418842f0c8904de6d681370706077c5708d2d0fe639dc10185aa870736b4479899d1d62080c2f0436f8b2a0b5219fc6211bed0aee11788a0856308a444d4137932a26344c781df0af634b200cc0191cc1028e67688f080333b641588bb7026e07fc051801911f223fc75b88fb121a23dc48384910f8500664e58017004a0ac409b828f01460aec0ff8bb707060062051c137051e0ac45db8657067e23fc47d890d0922028c4f9873a867f005c01282b1026e0a3c32b8bb7057618840cb895311ca0e8c101833e832f07fc1b7878708ba18840ff836f14161f940cb876f0b32332c63842bb83fe2edc4a0893d129e249c74f82bb0c0e05d219fc97f014625dc62687f0857707fc4a0893d1222253c19f849108920e4c69080c70aee111c1a38514826f39046fb82b1004a0aec33d89cb0172388c00ccbb7002e0064714405b8452229a00cc45d19c6188400c891f1016218441c890f11b60b6c3e1838d0a7a080c247849300b61e443f284d10cca118c61f81370b1e2dda02dc3a30ede1de43d387010e7a0f8c27a84f700da273c36b85250b8226ca00cc3a308ba188450587e50fce1fa43b7875315c61e543c58c71054e14542bb809b1da60b6c1c6853d199e)) (q (ReplayFast.packedGroup 6 0x21145238256871f253c410898a861b0da418687e5116222b4451879d0f3d013602689488273041c0718138803b15ec1c7801d10752a8e3f08ec68e73163c39c4a87950e256a026c04d12992a7631b88dc94b7296c392454f8a9e14b22e4c91b12622fc4457435b987e0d6c2e441f383e615f42f54a918b762e6a547ca8f1239150e09a888280c7018c2a188b4937325044dc897290b318dc42c4a8f921e1e7c48c425184a21b6231ec55106e5030e31e80c28d1323c43448a0a803b0ab42a3801d197d2a1e31b88ec843f087c5434a8592ee25cc464870511551a964ba8941125a1a944a949c592821cf44a944f5916e162445943dd9312287c4c94341911e21f44e28878867b0d0419e84c8875b266c2768988873313d41d6416982d2145a1a4c98d12b224cc1cc88b0866301cc198851507ba0d22541c9a1116e2a644914a7d8d862b5a53ac98f067e2bfc45745838f46269a09fc79d0b0503ee09f80fb01fe0f3a539c42b0c8929a62a38caa94cf109c32249af811a0f42353c42b194a025c353842b135e003c3224a658b6a3b62253ce011b66129c4c94a5d88560b52253c9a1094e262252dc7a317e127d62ae89f494af0b441b94a4f93ba2f240b780490591292e364863e949316dc4ac8d37126528f63108786946b23ec47c8ddf11b2319c43f485f90be2442519c5770a2a380231dc63b027d28b62d78afe9457270c473400d94d20032513c92304fa23c2506c37906fa14b2501c9a31316151449d41d783b6075c29741e183ba0784297421d843a256a1bdc37b1291252e65f894a83cf26a40f388f0920b24d42db893286cb2fdc4c541e7924609f448241e386e6078c0f3852e806f15bc1b28682806b00d401b853093af25dc4ac899b0fa6351c47543c592860f144b9494b97f624ca1bdc5b7128d0dde600897e86e714c45f3852c80e70ddc1b9852c80db14bc1bd8530802f01b403984a50cb6005a403c807112d23fe089894a86df36b41b74393872623fa4e8c4f30ae1269e29f8a98920f36b44c989a91342248c45b88f113360e4c5518718920b36b44d489891342248c45b889f1335240629f8c6c91ff3a4448d485f9226236c44083a318cd09b652e892f04da260242ec685148e199a315c015179113a667d885d045213a2039c06d0cb601ca1a4c62b0a2a0d240254195832a238240ac69d03b1065e0cb8956900f223c44981131119069e0d3891a8de3077c34146b1885e0b52315c519037e14521c9c1df14950526479814911d101b6329806c86d7233446b88d51a62232a18eca03128904be40e884710de1bc2036c65b002e121418e806d0c9a04bc2ad8657091e0dac6e2438382f222821b5c1ff073a0e4c1b58b1d1bb218847668382825f383c0ff8da1100e157c010812f0136272c35887490c551ac621088450fee1e543f887e10fe61dbc6d08e61139637dc22e84091cce1ac4159812b15ca0ef2403c48f155e368470781ff025e19141fa862b963a21143fb87950fe21f843978e610802117431581350d6104be70781ff121a2e344ca894f124a25fc415885310ee24ec4d4898b04aa04ba3f7c6010bf2076c033470f8e1e36fc34247498e92249c20588828e93102420888848e1f1b1470b431d9dba1c3c76941f9863a0c6c1a581f88e1f1c3c3a48dc48e9f17a41c689ca8e931c3c32d8e11002e12147078e750fe61e9c32b8ee310620e1a387c06d0842190c32686d0867f0cfc4c788af0a9a24c22eec90f0dca24722d8c2391161165672d8a8c89ff263c4578579169113de11182b08957383c55e8292895304dc15e83f71b4226044c7899513263b442c4873d1446337a1e2c3f703fe24644c588e71312369c1e2888c894f248c4cd88f1116e16d44fc43fd840e1b6a1b7c36f13290fce4c08985131622b429f8cf8826f04dc4a243dd808e01142d843c58746117456743a7808a05b44ef439985b61c3a1b7c9251352268c4ce88f31172390c0d2853f0e321e8c54c406d8c72196c03642a184d2326c10b816d0126012a0d5c53d035507be2ad8c2480bb017426541978bba25520a4ce9511e104de0a4894e80e73904039864d1db2065c0f7801709520a3c25484f30c22181432b891d026e266a0cbc1ef002e12140cb84a91bee38a432b83a3051e36b45df87f10fc20a843108d0316790a8605388db11e239dc1b441ef8d9a156c1b74197802e12a476e4117885a1f62039c0731236045c3268992822f25144c08625002e12a44ca828f090a1e1c2bf8657131901ce3268e29002e12a46d08df7051e121421a83a3022e184c27589191312262c435881704aa1f3c3c3827b0d42309c23284670fe61fc43f08733183a1bbc1e2872100e6239a08bcdf70746005c2548485022e065a0d3ce911231065e6d68da1051e07bc0cb80a711e2044c4734197924a26a44c588f304aa162410187490ccd045e6fb801709520a3c25384ab090a368426d8edd022e398436683a30d42246446d8815121e157c2ca888107fa29d208bc3a30d0a029c3f988db10ba23c43bc87870d4a15dc1cc88dc814f080c5bd40a388ba27fc3f08cc70e2901b673c8ed9022e184427584f300da23ec4808905074e241c47a8017090a2364150864b1d6d01b608b80a30ca6193400b8e1109d618443058605090a37dc0cb874f09b601b448b8925124605d4053855d034d) (ReplayFast.packedGroup 6 0xf441638480878b2eec3fb436791d223cc70786a90b7a122c34043078856031435389ab194a0d3c24042ff83f6012403342f7808a1202128c67511190656129825082fb181c30f83e1111a029447340f7847222a2063c95312be113c4a840619886297403040b191c62224115891480c329f40304075912e248c478894d135225bc09a840b09162b5466940618aaa018424782d480c30b9c005855500c2196c5b7864f1b4207fc23480750162254c48b897f111623944a08645185229041fa89b91a7e1fca058c07500c2196c005864f05ce11a40ff8da102822dbc06380b112aa24f4443896111c230a45208bb712522f743f940b18016018432d82e716de193c0ff8075018e11a46d08141168205f407b88331006216c46f88e711e221f447183f7185202c446e8a1d0f960acc42581d505020d7438a86fb0ede2cfc3f2846e82fb155417381ff001636846d889a9129e22e444c8c2914c20e3c38a8a6d0ed61dd42e740f7948620c4058c7f70f2a1fc43f087f30ef21dbc1738469001636840a0855518522edc01083e107be132c04f82d30256173c05d8081016203dc4a689431602251a063c20d1246220448c88db124a244448989151852243c15987150ed61dbc4fd80c680eb018432d800b0c9e0b9c23481ff02822dbc10680b900ea05f449188db124a244c48a885f0ef21fcc063417d8172367c0ff8b41026a132c3c689fb02fa258451f88e082fb04d405c8d9f03fe132c3c689fb0f1e1f843c8876f078a2b3c419880310b6237c47988f106ce116c2cf8443143901d617382fe80c329ec00582e700c205f46148b411b422c740ca8075113221fc4408887112e1244351419585ce01840be8c2902e501d60ff8da10382138417b8b1d092228743f987f10ef21f8451a885f18ce1a22030c061032a17d41d1807482fb0b9c00585550c8229ec34c817d12fe26a44a7845d060d05f61e48bb71682272c6d081c1092228743f987f10ef21f841ef82d30b9e05f429983ad014e242a1e4cda1176e257c4aa8ea5127a24a457c86ec86eb124450e89f3185d0c1e0ff8da1071e24944868cf71446282a173c55507910b0e4aa88a711c224a45f986250a9220fa0f0c499185d065e5ff8653028105f60f080db91b6328c478403585a2362402b8034816305f406d40199682237c49e894f003224fc63d89f3016105060a08197127907866d088df11b6239c47988eb113a237447881bf0a920acc3508e5e83832e3426d8e8a837f2d0c47840b18d061a2c24c80b082fb25944b7857f12d103de63183c112720acc4c440db92a205044b2893f115225a449584ed0566152436a409388a629b2023c8e304fa245201ac5d30375002e005855505bd002e005804705d6002c023829f006a310a023c555008d00d656b86cd0aaa002c07b80db0866004c28a85a50be2024c6a5818100a602dc01a4141832e2d3207bc2e7008d036e56b86cd0d861a640058555074e168c15f804b0a2a207c04c81710bf217c41fa841708560f4c5b78ba30892070416981bf168221143f987f70ef21e5406b83df07ca0eac41140d7910e254c5558912816b248c22989108163257c3508912801715540058640811f075c5314047937a153a01acc290c76135a005c00b0aaa00d402a8053030214bc29885f105a214541838644806b002c2aa83a7008e00d42d2804b0a2a0b0c7178b2900e7015c03340478a9e174c31e40358aaa00d4005808f008e1b0c3638555074e30c410b826901ee359c03f8073187602d2039c2d106ea015c039844700ce19742cc8b288017155401a8a550162035c1b9800b17ce0ba40eb80db0b4a023c62183e9042e03dc03f412984aa19aa08fc6cd02f9036e2fe85fb0d9a29aa06bc053030102c62aa80350a5e14c42d985d10baa31a4058812701ae169428a80db054e047a06bc0d71c91049e257841b07dd036e2aa851505d2295424783a714d61fbc3638c430162105c1f382c9008e050409480db0139047e058848f04ee0a340918127023e193c32d83ef00fe0fd420d81ff08d2078430c897f128225f44b18631074a332434146198102376431886830fe61fdc3b78795077a244449f8885026a33d20f0c46911be23cc47188f1156e0e946648686818f1f943c188bf0c62211434088371016218422783ab087a10ec0638abd0c32188430f8921122224645d281e1049a09a433582c714a5078631888450d0a09dc34085b30496196442a870f1a9607840a94abd8cca19a419d80e704c92ade472848b11c529be42a8e170c6223b446d88d90b6e29ba165c3f107da04941654ab5968a3a2c3414aa98892324a4d7c41718b227821cdc39b18c10b2e6ae80b3079e004c23e82ca9043278475d83f08ceb029431b840318e5180621589ae8b03162c66c44f98846292a25ec14f175112e61698ba288d3042c4b7897d08962532100c9b509f2165a0a1c1430402165c27d87808763130404b8675000a0b041ea434595321fb45a242638fe61a12107c4b90ca612f20cbc3a5074625420b1c19712c105763cd8cbf02ba058c3f084ed160216041a2820f04c61e0437983b108d117e62fc8427058a207a2fcc8f310420c3e01080c5813210ac6b880c483b70dc428a805703b60c3c2fc43718a2a0dc4300830f861e29aa410c925045622620dfc217193602640df804a84af))))) (q (q (q (ReplayFast.packedGroup 6 0x27ec51c845b0e751fb60ed8b2282eb1ab40ba40b18c9a02c43f688d9074a2e1246cc0b11bed1bb6376893e90f7259c1d28944905b24ac1d28926900b25941d289428fdb22a41d288a4816302c41f6c42b0d8e190a058c6c70c9a02c45028e2885970fb41f882cb024a35741e840b1875602c23e0c8e10756238a307c961075625c221cc3f909d60b6c582437f86fe21ea0ebc44b03ad08be444822f11c50df648a827b11f901fe03f803c86c323ac48e897719a625a2170c9570932259a0cac41f0ab20ba44dd837d042106462bc85470d562a643df879d113e180c3de87af18fe0b8419b86310c1e1eec4fd868706c2276464687330fc2127421b843916021f040c8824910b620cc0ca89b28f831aac44f863111e2193c46c46e7916215fc45645f58bea2212003c0070a5918a637384d68afb121c47d44e180121f0443e439786ae312a033c57d00ce0e5a1e2c3c5184d019e0338df70c52226c6fb862900ce22ec6fb862900ce2d821b8c6c117dd0d06169890a846f121c3e141ab8c8a190420d86d080cf0dc432784e10fda019c2a881ab002e2acc36486c10c960d02033c4e10fda123c32786410d321b04326864b046e019c0b947ed873a13820fcc1f907d9019e0338df70c061fb42258edd091620b46de47ed91fa25c448a892b12d222a42db86a58a9a1fb21a0c0670bc638446fb8603067e272c76e81df0682112c352450f802a143a0d5c4e1100a06aa4dbcaa701350d0603385e30cf238440e080670bc637dc302860303be1bc43f987f50fee1e9c57187951396026c2e48aa706821c9455b482d8bc6285c4e9434180ce37dc30188af1152228c2458a188357192c3248551002e157429a864f00ce178c6fb86031c2207046ec86f103be1fcc3fa87f70f4e2b8c3ca89cb0136172477181ab06820e1c0fa84d7089622a2352c8fd122a24ac3f688a88a87150c48744e18d4a138461d88d30cf2230c03385e31c22244c48b890f0c0e180c6fb83f7092219e432781c1143a1fcc3bc83df05a6019c312882d12362f5c16f80708d4b234c33c864f0382230c03385e31c2237dc30389b7002e21445b787f30fee1de43ca89bd0aba2edc68586a501362a9c2258d54937b230c469867900ce178c708864f038221443fa8ae30fe61e9c3bc801716de13844de8c3b0c961a940ef80670bc637dc302833f0136172465e84b2937b0fd432249b789c2234c33c88c30c9e019c2a88c2905be2edc325807105a626dc3268b6e936f19e42f18e110c0e180c42287f30fea1de457183df12a624a44ac88a70b6e21f2270c8d309c2019c32788c302e6124433c85e31c22070450e87f30ef220c442f490b8b662e8a47dc6bf159d234e3248edc91871b24358c6b10c8521fe3558ae08d971b24320461d8d822aca2d0ce73123e32ec61340679da6019c1cbcdf70c4a2c8a033c06706e328846fb406780ce37dc314861d11a6076e3638b1480cf15f42d086c70ab618fc1d3839706e2076c033457d9bee187473c44798c0a15f40c78570872f1b2c23c87ef0cee0e5c002487d8a9a2fc242ac42f18610bc6178803c8fdb2fc43f68ae09047180c30280368f93108c4f6462b8c8a190c2af86d080db01b42988ba91c5e18aa2dfcc550cc912c629b85bf096217a2391c8c7117e235c45d88c511861264229878487c70f7c1f184871045052e21580970181017e1768a0d18c100b627582ad056a007c3d383a50c5a0e842de87c90e0200b4340814b0fe21fd43bf87af15c628ec21d805f00ee0d7c36d87230eba0cac2bc8def13b229c40e34567930218942b3483f910608ac48747d78c220e944b1896b12de24ac4e189648acf263c498856713011d7e2de8c828927124c26480d306ae1d7a3e5c927127e250449e8141176e0024564871e89af1afc1c684d68f6b03e402545d98dfa288c6314269889e31545a941a189d205fc0d085d903d1066e024819b04d2092a108c3f104220fb23c1c5170a2a05b4163804a8eeb026423b83ce8e2b22642db889087730ee44d146ed8916250236ac92d091624ea351c8e308962392345c5b7133d1a264c48547116d18f66bd88fa8c7731d44f98c7a896f24943298914896b12dc25a84e883ab1a040ea86848c330e3435a844f106900fe24c803e8bff23b4473853711d108de20d8a4a844f08dc11345fd939a25222fdc351079917d6159888281ef03dc44445d5912225a447585d388060eac567459f8c4a0e3442545978eda2a9a2b3c567154d07e65b381f88acf1db4589453391d61e7c47344db8d6a187c2c48b5289af04d420884d088b7122c6134443925e15e449943eb96b6250a1b9c5b5134d0d3e3198b030a490d0e3178c7b09322ed217fc3ab093220b20ebc3a51542334a03ac1ff12fa11a403a41bb8856376a056c3d1069e2c32047c5ff05fe06ea019c0af015a00340194069811e075c2ea806884230fac0928372840315f462041b383661a020e9c48b154d050e159854908160e343eb879e81df105c0628097136d01c65d180079ab614c2000c7e113fe0e946328665077606d407783430dde1b74021870d0e8e1ed40e98001011608440a182010f0100060008071000e0ae20e9c9ff074a0eec1a1877f05660aa42cb8143011601c403787810ace21a20a1c9ff07760d0c0e981430da50f96248848711e6194c47143c9961a) (q (ReplayFast.packedGroup 6 0x1e6c0338863151e244235bc4530d6e282a3b8c71911451b86159857f1ae61dc441d463d8c7a1b8447040838f3a1dbc28083c1010626d24dec44f075609a42b68d109377187c3cd87e10a0219941538aa88003114c00049af801e04424d3c62f16c9047632f811c8dcf005c0dfc061181100ce17582ed006504760df88b7023a248a0dfc6e7037e047448c41bf8dce15fc48e811d845206fa009c013023a0042009c07d023a004a4c5c9470dfa25a2140c49d05021a124bfc42f14950a8e20482a2833b108c62e4167959219d20aac1111ab219740b3819d02a925462a68afe921b109c5c542ff87f20bfa11bc44b046d242e24587d49203156c4f6434d869a30f247ec9af07a123ee2438acd0d3523e60ab8a7689c71b24271474f8916112c1d285370d521d3c3f9876f005a0eea26cc5450b1a057c5fd42e9883e00a45fc8ab10ab20ba40fc84d91a55227e2e2827f0d0521f624b8cc0800327fc0008c62812b02542d48515058e0afc43e804a88db145c3c1816d01320f3c23f846d0cb913ee27d857090fb05a404648718472135c455415d8c4e0572186c6b70619007630f801c90a31a7452444ab8cf212aa425c06713ad028e31080a2850b197c14241618c4e05823eac6a914311c8e033872284631ae411845f38faa17ca3b4c1130ed102961eb80a486eb0fdc1ba46c788061b1a258c4eb09610f1635683c489c31afc270435b8c420d6a409c53d13811c3e6f5870e8c4b13ac4fc402b8d7200aa1d9c625076518ce03389c4873318cc1cc40a78c62029a403c62510951e160338a948ebf1aac44f474f8c5a1d7a0f0c62f03c11ce63128b128e3f188439c467b8c4232e2336c6bf10f917f61fb881281c318bc64140918c4621c201ec0910079036606c803c811b023401e407b80f600f2035c06b0079004e00980e08023004407040b3802202ca05bc011016d0136033894511f217f402646019152114c45240b5816a24522cdc44b0cf50da64b7897d090e257a16fc487071a1ffc267844f0a4106ae441888b06d22f6208bc59b0ca215dc2cc811703560cfc5c884051da62e3c27b88bb113a23a42de8c6c83571664328859b022e15dc76981ab05be289c4d442df8c022e3c16f8dbe8c03201c45d42df961e16f413e8901113906ae2cc859b022e194470787db1da636b432b857705be16642cd86510aba06aa16fc2df171d17e648a83a5122116ae2ae88cd12362f0433685af14e9167644e88dd071a2bfa2bec5af151514864be8923026a225a286ca891532243a1f0c92d1256220c46e890f089e100c2be43af812a10ac05e40a599c616ac72583e10e3e0294441434593ca0b5208bc6510cb2045a170c4991aed0b7e16f85bd0d061fc43fa87e115c60b8429f89a71506245437e891085c322dc45286fd11510b7e033899311d2246c4a28d9705c21e1208bc1170b3a166c2cc8dad0bf215dc0e082df0da227d4187833f1b8a0d1442885210fea16f4571874f01350d1620b8bcf0a1a207a16fc09908ee108c1ea850d0c89045e2cd86570b3a16642bb80671c1e36b40e081170a6a157476e8e6105be11a4178813b068a114c58e43699116122c44441178c821a6432283f503561b4408b8369134226a44af899312de0bfc49c43698c821b4408b8645085e06ac34c833f051e019c0e08edd163a0b7c2298d97068b25ac45488fd122a16f41a242f19b2e251216fc1d9174e3b4c2de8556850b3adc1b489fd122107b614281ed16a9060e16f82f0829712644f58c748233025c01080c5023203bc1d782c70982060c10c40ef81de2aca08cc14b08562afc08c8601135602da0b0c1fd02c22ff20cac559032903be2108ca501de137455f4721802a0bac0384703934618c447643b388960acc2a48702838f1d043a387210df61b4c02181c7091a0ecc22847cd812e1f3247bc4270c5523664ba8c0312fd21ce716861f14111b163628a8d090a0b4c63048318a0a187c60a4807917e09f446b43e591ca0f9447040af884202bc63e4195832a286a3f6c92912aa254c4ac8cb312b51d2e492897f11722e8449d473b96822674486819711e6080c4d180671406262c1c78d988e5f08e448e4143929e26744d1897f113224ec4c5814311711c16175852c8dab1e344fd8e168d8f133c5648a9a843f15340fa8579043e1c1222dc6bf14b510e6305863111ba23b451588f084b733fc12d41a7834e248a0c8c8cf117e2344463819111950fb6403889886fb164412f8872844f089c69d41db957231920bac9a11246225c4be84d7127102c62a687f10ea20e34500874a80bb0c946bc403f80ba00fc6fb405d87da0b5201fc64914f2157c01f88a3121e36e446c8a790abe193401f892b127615540ed83b501621b1c49686d50896193c487892d0d5a24c4316892f09d6228c407806711ee309c55987f30fee24a45db87790f4e1c043ca83c502ee082c104805c807f02c43268a790aaa1b1c327803f12ce25c448a837d08722acc46c895102ea258a21cc64d01ed00fe01f872f106200fe1da87ed0c9e019c058864d14f2157c2aa85350d8e2acc147873b11b22dbc01f896111e626544868203087100fe1da8bb708b600fa46cc6c713c51cee1da806711b6246c492891311ea080c275849907f2389201fc97512a613ac16d803f0c9625da22dc3b500ce112c58986ad0ed6) (ReplayFast.packedGroup 6 0x1fa43f08795036e1c542088bd510fa1f4433f867d016106de4cb80ed0546251c3538bb881db1ad434e8977068a2672065c411090e03b4226407980f20d140658bf51249032e76980e90aa201e41a28535047a032c2db81b681970d146d683651c02265c4cd88b112d224744ce861f046a170c2e288cf0196199c4c5824d098208e438a40cb932e187c1a2899d12661f943f387df0f3a1de457189fb0e7e2bfc1c4822f0a0214140af80cb0c161164140812e819713bc308886f103a211c6978281025e1b7c4d98761180a0cac065843e845f0d144ce893305660bec17a8947134e01944ac407981d21544700823d0a6a388c03c89971336260c49988b112d224744bb84db071a28b203cce2301d21544700823d0a6a3b4c03c89c717a608bc45b88a91142226c5a987e715c6088c2ce422f845e09cc1378e71089e259410f88c684e724542278922845f08bc48c8923121e22fc2768a24845f2f4c0fa822f04df262449c821f11a908be738810b8afa2b4a03cce2301d2154411e80210a6a16e42dd810b12fa22ac4b9891709da01e444580c508d226e4534410b8042042c45b88a9114622b4450844f09da270c26d88a50fd203143ca84d710f1042e7118e010042042c4b78989075a24e41d9894d018a376a085c02104de042c22780c5045d09be010851d04de246448a890f10c220e427683b309b60e3448887e50fd203143a9879511021ffc5ea82e5091a27c2137c26f04722234444888309b60e342d7895084df008406287850fce2b8c114859c818b10ac06287cc81d308f429a81df044e3b4c122826f0042069432983450a96388c1c68277131a22bc4b3891b0af616e42dd844f03ea18a42d580e904e6223a13bc5b51dc509ce215830f0f9906960d2899481d3259c22786b50af621ec4a2878508121f943f387e915f61dbc5718795055e318c1008aa709a212340748bcc84df08f42b04245926216d4499423d9da63b8c2ac8a64844f264c4d085b5133507a63298edc806300c44c941e78aa21c820dcc5510a2906863eb83be82ab0554359419f843205b450782168337121c24884b682ab197c6d683451b4504f6162855d084e0c7c18d836d069904c600b86a705a9045e4508117047a248208bc117026104ee5e485190a2a053c2f88ae882631a6448b8411114200e405c892305e6247c368838d0ca6245422781310b66175c349891d0af6143441a87bf0f8a019c3a9879506060b7c1698c61122504c649189170ca62454227891f071a104445080391072202c4308ba305a60c0c3a887550ea61f843bf87af0f261efc5ea84d1091a04c43288655123a23d4763857b04022a4430286070cd6017421f82450ae5045e0058226822311ec137847b02da086c23d816d08fe16a41e5851a80d301a4047410f871a1b1a032cc090836190c20d809300ca34ac1f884af09a6357420940658836019432240c1872626ec3f840658836024c03284d507a20f34088841b0eea27840098d5f024615846ac86c9068a0bac295803d03360552032c5350d921a640498345054e313c14f804908e60d2c1a88413135e00f40328485095a12bc16684e90a5214ac09e80c10cb2067c1898e0103d2055c13b8b1b0a0a1e644fd81170d0a043c3814117868a3762087c6870b6e385a060c28d03421972032c41b0eea278403284e68127106c6048643091e024c65289ab012e137426984730f8e313c63040939812123c29a841b0c861b2434c8ed3068a024c27e88550276008400b810f1c82383c0e08edd1cc20304323811702d605b428886e300960cbc15282d3037216f42ab8ba4837339840338ab50fe61fc43d387e1138214941fd81b904aa0e0c06d41b980ce33846328601170602d208bced31812106c32186990d92024c42a813b002e043c1a28e0f03823b74730848f0a6a030408b821500ce0934139816d17ca06e41a385750b66338430080b504522712087c8550836123c29a86430d921a647698345002e383c32c89070183383c033836f03be030430080b505e207d408784531bc2237c1fd894704fa1edc2bd8437006d043e47189691b8e1e8c5e340c18182236c44e88e911d639dc65a8372818303046df827d1bfe11141c340c183be20542bd86ae8127019c24785350836190c3648699068a030432d865903ce043c4a7838f012625c20f3c9a911e218c40f3410f9812123c20d86430d92030429a86991da62c8c6fb865b021e180405a845311c6011c318875f0cb225a2087c5890cb6019c33287e50f3a1dbc251810f11ba196429944a380ce243c2fc82b317f623e41e1410f8c6219943ef89fb04fa2bdc32c8ee081830d1476e848f0042106c32186c91c8214d434c8ed3021e246448788a111b6248c2c480c11246019c3f287f30cca26fc05a865717e9030648882b300ce1e743b7872b17f614040c386111a72027c50880c1016a2a7a087c34503821b2472080670a6a1a6476980b907ae12fc08788e711ba227406d885b106623c446f81f510c616241598c970fca1f7c3f585c30b8a1e7439886e90a020a5c30981390491043e0338631045222b445187fd10ae20bc45b88a509ea218c39b82b30f0e10743f2810f0b8617143ce89b3094635f4280464794a20fba2e0c5c10c8d2716471845311bd218e30f858910c527064b3894512361adc4c7483b8fc2))) (q (ReplayFast.packedGroup 6 0x1fc0768cef1c46194c06e800912fa0076539801c801316cc76980e901da194c0078cef1c4603ec07b840101ba03ec0078ed301d201fc0768cef1c46194c28e80091266203c46e892b0af618dc243810b137a02440fe8103176d042e0338623020704644604091890e18dc5a989bd04d21f9410382050ef20b8c1ef40098b663b4c07480ed0ca6003c03f8cef1c4603ec07b80dd0122113c00481030f1e180c31b87e11cee2d4a048c0910039040e1ff8487089e00243c8877916ae0f7a07bc91d122a245c487892304e6236c0cd83ff0ffe18dc3c8878f0ef21f841ef8b0105a62e8c48c40dd81f6003c769807f01da33bc711865301ee0f8406e8915122e236c44081670205037676980fb01da194c03f800f19de388c06e80f792fa24e44788369112e148408740dd81da194c07b85b3001e3b4c07480ed19de388c07d865307c2042c06e83ff090e113c08185d515a61e44301877907c612e40be410b8ca61fa43ca80f702e6040e1ff82de81f7003c769807f01da33bc711865300f2181c0cb87c101f60eac48a896f012208ac444409192d215ec4b1892b071a046445488c712a216bc04840fb92b224a44a9895f018e244c1c6857b15a61f9c051cae312a2229a00ec46900ce007448e8913121e248c0cd8aa515722b4a00ec469176e007407d894712d2266c4ac8afd0ffe028c4c140fb88d2019c07d88a5114e22a445b867b1572002207dc38d03ea153407d895f12de0da4004878f0f261dfc571843b0aca254207dc57b021500760338933107a21944938929114624ac49c85bb0b722bec243857b0cf616fc3f287df0fd20c9c191879d0ede1cfc3ca873d087a1bac22f859b00de179437d801d190903be2bd8b5281db01e476e409d8a32053c5e4407f80f2003c247807f0c92376203fc00f091e376c074800f0b6601fc5d58c3108361b4432a8e41140e194c2348699091e307c0338ed31d8e1fa43ca809d01de15ec07640ef81de2202076c7e715c61a64076809b111621e41c68950813b2474499897709ae224203fc00f0c8a108420380e9001e16cc29683e9185a1c14210841b07ea14bc5038ce50206192432a809d00fe020407d41038842106c0078a0700f2050a07dc0670ca619242348e0101f606846fb40fb9c4627fc3b7878f0fca19940ba40ed81de040c2bd80ec81df243c450854d022d03b609487e90f2a21c404d40e99da601e400781a501d233bc11340e981d209dc76940e9931a03ec0778ed3131a15ec03c81a50ca6259c1a280ed0a96003c2478a730c8a255c3c28431090e1fa407487950e4d03ee0778ed30b6a370a076c54b15ea113c2da896681232b9c0488af48153121c2e94083888222ca03cced3001e020c03c8a7306f501e62db80a912b201e400786448153020c007848e80f30ed404185b700f2266c0768679001e0fd4218842f120a0ddc3e9838d05461f445fb80a381461e3a041c6790e2a2fd42db85b080f316dc33c8bf500f216c438a4079801e29cc5fa86ab0c9a06dc2e185c50b6e19e4007806706f601e44bf8377010625641fb862f0896122c1d2886f108e0d844758dff0fe61fc43fb81d70c761de43bf8795067a09c40548b710875020e1bd864d036e19e400781df00f225fc1bb844b09162fd435585b70b6630b41b08a17120901e632681b706f62fd435585b70cf21c5403c86c906ee22f4245844b08161b5426540798c82003e03c808301f6003c0f484e312ed07a603c81df01f6156401084bf1d8603145dc41b792d616dc4b440fb81f601e433c86310e0616dc47540fb80f20dec0db88b101f61cbc44841b7810601e207dc00f0c9e390403c81df0ab219e43268ed30b6e25a44998bf501f61b241bb848b178a112c20483c481f701e47698bf50d56077c2ac85b71266003c32689690cf215441b289e315660ddc3f68bc5100d01e6007864900f103be48f891d0b6a246a074c245126902f655982d4816324d44958933114624bc494844311ba23041d580b0811b10ac07d808d0179032e4b188ab12ee25cc47288c9075615e4058c4ed0c6e058203cc0791c22268c03c85e7034a156449d855106ca22e44ce800f0a6a02c44a7838f01961e7c04987a111321d5c2068be280f3268c0d285510ab222e400780790162032c0498dd68197193c39d40b189c6003a03cc8f3133a268c0d2855106ca13b42bc8559127622e42dd85b9001e19344b888771056214c29a8377071a0ecc4a7807916de25843078b4107fe058460381191132273c3bd877915c61e4410080ca80f324ec2bc88b900f2235c10f892480f3105c49d838d117200840778899059600e420882d306061d4c3df874a801f01e40f4800f010716dc769400f81d2154403c865306ca38042d6823d0a6a265c4cd893311622674076861f0b8a170c0078977135e0dec32d82b31c82020c448809312b22144317846508ce24745958787106212840af812e8107196c7208933056603b4329899d116221bc40e8847007210340418959094a34ac169830110761d42041c40d0566187c69b83a308ca119c05887e50f3a020c26c86ee81630e8c317861f06b630fc37d8083172e1284131400f80f2194c4ce80e90aa20d944cd823d126616b40078e010a3a12fc5e280b10892329c1e6842b1d822fd2058c9970ca626742e2861f01da22c443788470cca) (q (ReplayFast.packedGroup 6 0x109c0dd8623006a05541a586b9119222ac005831e806b019c18b842b0846109c0dd840f065a3b7401a832f0152027405140a991460cd4459409d8ca6019c21584170846109c303809d0a9a0f84494409d9126256c4b580a911d900d63298067082e109c31185350d860d2c19e889b11821504466806d0ba202742a782bf00690cf621584170846109c005833d115621e445388a90152227219ec33d063e0d342a08883161202a446e434d911e259c47480a9889e02a21a5c90f117e0d34450432d862e06ec1a5832c869b1504005891a8697019c31183f5084e108c20b842b09062ecc303800b067a0c7c24880a50ef21fcc1a3caf10cb21c3a18fc31f12590cf6494854112ad028e487854d123d001e03385150a2e0afc0b58ba9000e028c673432d8a6a019c211867906590cd62a68482865f24b4455854d12f10c7e2a0897483d3019c40f81e88637226c460854d11a106ee29a81bb13260c6c18f88b70a8204a449c431f881e26940dd899300ce109c1ec89388637262429d88b68377103c4d280670376262418b84271272152445b43178a6a19120ddc40f134a019c0dd8c3086171c2c10042ef812e0862094cc1100cd00f601e811180ce04442d48067013204a201ec06702220f341e980990f06146c0b6816b0426012c01e867706aa2e7c2fb830b09be0db417741298252144c1e9430f818e0c3a094c09902510c4e08e8664861f1a2c4cc43038cca118c2c3858503fd0c064bd895d1d66121c329896c85f7106417ac6e307dd02fe04f812b017d05ce3bf87e100ce11a456986650cd210f421d85910b1e039c14e835f008605ca178c23d03fd052e4c2803f131102ae10f81fe80b73b4c19f80ab0b7a052c13e805a8297050448989151142243c488849902f20b6c1fc834e80b7016c35582291152228c0a588a485d7156c3e442e582320b52170c8af022622b20cfc8b30d3a22da0bec19f02f904de09b8c8a8003067c09b800085bf067c09b85c0838f067c09b81c680bb04dc0cf805c859704dc2c041b3833e04dc0d9415d826e067c0ae4139833e04dc09c42c5826e1c7215ec13706b50abe0cf8b80854b067c09b8c34819b067c09b80cc853f067c4da428d826e1da2132c13704c90a160cf81370b9909fe0cf813716f903ae0cf80ea82b304dc0cf815884ef04dc2304271833e3012137c19f1841098e0cf8b4a8007067c0014261833e1b5a122c137033e1cd2121c19f0db508f60cf86d2845f067c09b89b2844f067c09b86fe843f04dc0cf86fa843704dc36e4043826e010a100c1370de507fe09b86ee8337245c0cd891283fb0fdc3a741f58ab607a62d2878283bf2c4444d41d7850a19920dbc8e511b61afc35c88ed007e23c20d2c8e311ce239444e83b311b906864ba86bd1321067e4178839045220ca0cbc1370d3e113c5a98669087610f40da833b01ce322a0bec20507f905de21e82430d0905d649e844b12a505ce3b0832a8287050c47841678a320a7c4ee4163890e1ffc54e83de8123019c1ef80910eee1de44dc87e10f222a9449584db125d050e67e88e6827f12d45ca41379872215a094c11107a60b1c002821a822f16244a1410f88ba1a7c1cf4103870a1224264410185360ae203ac4f104121be2023c1bd0202012a018c0310da202f4023803116de11a46d680fb00ce3b745a080750ab2059c730810f15a212aa03ac04700622dbc23480fb1dba01d45a08dad00ce069c09b82bd02c60a4c0a4822b0fe61fdc1f6876f0ef21e54218810280eb2d04023803116de11a46d680fb00ce3b7461480750192196403c8e010be634a442540c99036291c4224047808e005a018c031008f30a416a403b8d02011c3414031897e36b407d82f300ce3b7400b81a7026e045c0b3803102521a043f987f10fea1e9c3f0877f15c604fc413884f10ea22dc4c4896f13261a241ee81f5153205cc2f6858b0b1a0d6401d87630eca1bec36c8455019228ea09fc06704c21c7c0a1886b12ca260445688171c0e2014229853f06fa17b41cb843a825318b471e88af130207d42a385891b16050a018c13700ce16dc01885c30b7a21ec6cb88af12ce206443688431302151c2c481430b7e1f9c3ef8ae30e7e2bfc21e8335027e00ec305876319561d6409441679dba069c0b388b2822f045c769417382ee172c13f8cb0822f03ec09b8edd034e005c25f8dad05e6019c73081731b2e22bc4b3881910da210c4c08547093a126c2c481430fca1f9c3ef876f15c61cfc54c8aff0b8a1bec4d9876300760ad419a886910f6045a0b9c0fb1dba069c08988ad02cf08a40a441438d3a044c2c48d970cc904fe2c486650fbe27ec3f2876f0d021a140ea85c3021a26cc3ad8117066e04a6156832a822f29a41e1806f1809043e09b8163057a0fdc5b78e1f09522b1c23481410fe21f843f9876f00ce0efc319894d127e136c4a1404785c2011a085cb691279040e59883f7054e132418b8c2e81f730ec16a40f789b604fc3f240ed812e067a074c1ff007e384206ecc290231031e004834501d9028e02b8e2e801f00241a280791352003c365400985aa03a46148008812330bc3bb89ff15250076494895f127a2bf44aa4009801e3b4c03f80ed19de388c32980fb00122564494895312be031c489857b071a007444384d701461e4a00ec01d12a5002607d800f1da6) (ReplayFast.packedGroup 6 0x68406480310cb62dd45ce8ed3170e05041fb84db0b121f9413487230bfa17640c5801b010e0b8a0d0cb410a3a3b7434f83b508ba18840308b75173a095c1fb83a30cb62e1c05781e105a629142e7811d062609a439185d90fca021c0c582e2811b0e8c2c486210fe61fc43ce876f0ef21f8428083c1011a0af20c7c8c31cc1047e3d686f90ade15c410483270646063c17840af8c5e1ddc3bc89ff0fe62a4c1df82ad03650236609829e8067284c10f8390801b1e443c6877913f6269c1a080e08017079c210855b14aa002c010811f015e08440068033011a293a0c9c6350a6e1e943de8a1f02f612c41308c2a832318d429b84eb0f021bd4420861703961e943de87b303920a643be817b096207cc05d415383ba054a0aac6c30ba2285434b83e714b1052e2bd87b10fca212421b8664827b25d408a8956825b22ac08a88a68237001441141158922121c76e8653170d033608a8edd019a12447144115819a194c5c384871c5103fe4ba89791156160c72840cd833627241f240bb8b6a21244e88be10bd6071c0d640a38d9a1ac2050c5c503d9027635487bd0f761f844fd82770f12087a04ac2650cd101ce32880c680c7015c029820e80bb0684120803f131d009625e8516800b103c0028921081e001445a8155000b01cc01f8ed300e6192c01280051239009603986491dba193c720827b0175001604a80730c92009403387db0c96193c7208edd014603a4213803f0c9a018c04e80c7000a181c3018881122a202c48c8917064e0c8c2bc848b014207b43408def050e1fc40f881bb00b9028e03384270fb6192c32786491dba00fc3268063013a11d427c80a306220f32050c57910163b74303860301d2245c34181ed09161fc43fa87f91bde1dfc3d78ae303e211444ec85e90402098c0c98243025a033c0508114817702540338025084e1f6c039864b0c9e192476e803f0c9a018c04e86031d7e1d7c71840a38d9211d43ba811a812b009403387db00e6192c326864f0c923b74031820d1c8200fc06382f3000a0ed43048603115a22a445888a10ffa15e4193832310fe09ec3f987f10f3a1ccc3d7847913b2064c066824904a60b1402185050e8e06b2031c03f018e04f40fd8063046a0642039c02500e6157c2ac80670fb6044404a802500e6157c03387db0ab22f4c15084271dba069c04e823904f1027603384c10c86025c6798a371b0d0256328822080e700945338066804b009476e864900e6028c328834501fe194c05d86551c82001404a809d018e08cc6e74095804a3b74324807309ca2f4a039c2e500cd009633c814b00ce180c16a82c1048a00fc325864d018e384408c803b0fea2b8c3f887330fe61e9c122803f0cf20b0416a8e110c9e390432580c71da6093c0128067085627dc2a88671012a0f3a012c2450c9e3904325803f018e3b4c32f82c1004a1aa4039424585aa091403342c185aa019c160824582320912160c0670d922e4a0f4c067084619e406382eb18ba21ca052c1e9014a0ffc441414b82960b5213cc279112d052e1608ed30126019c301811905de2f4c03180250296192c3278649018e390476e80e90d4a04f2177c06702320b047698093082e180c122864b0c9e19240638e4103823b7407486830fe61fc43fa87a70e662b8c12789f70aa219c404a8b0c849f070400286091766272c771809b151217242b5824f070d0b06033803f05aa04645e9855b091d01ce3018063004a052c09e86a500e50a8645b861f115909e630f888c84a3260430f8992848b2ecc3118e608467188c2278d4d10ce22fa076c42b01d90886253861f164504f609e891883f739045cc827b027907a620180a483771dfc228418984fe1eea0c1c427007e0ec46bf417195121434451416b89760e6a0aac40f1d4d012602482f6829724bc31388c0827b189c45f41298d521a02088cdad068a388a07fc97d0c46232205dc96f0c46231a054c05700a6295a051c8b70c46226a04ec9a10c462342039c8d10c4e052a031c8ad0c4e226a01ec5791d8500964b986271191001e4b2825111cd00162078e79004a001c29a832100ce018c088803d058e0afc00281830f05018e03380070a6a13e401f802500c600a409e831b0bc2028c450406380ce14d45394025800e14d42078067004a3a3401f8a6714bd00960038025081e261c0338921116a152449b806304720c2444a4063881e001c0128067013a018c4cf8321130e22d42a4893700e600141e58216813b001c2078025124200944c388b50a9224dc03385690a3d01ce23e85a705820e5201ac0350a8e203201ac8b30a76263a012c5350c8a019c01f842714bd001e003861b17a614d40338645084e09b40308a5e800f14d4033809d000e10a40944007881e00d449b81bb1c16019c04e80970a6a22d42a68541133e26442d183a7015205ac6c380bb0a2a0afc01286cf000e1a3c17d40258fde009403981fa8177019c04e8535081e00d449b88b50a9a267c0dd8e0b0a8226441d380970152361c2d1804b0042144c2cc81e913320fd405d82a1121102ee0338e0b13560c044ae809707a603fc0b88b6d12da25ec49b88ef017609e449040bb9c16019c04b88250c12181c30180bb0e5a1cac38b8795048a0f7c33082f88177182430181890176027c11040a980ce0bbc705409d846600d603383170846)))) (q (q (ReplayFast.packedGroup 6 0x81c15682b50006098425881930ec208bc2da848d065609a2004c2d5185201a400080091da61b0c2e8855502aa1a5c5068063011d002600089cb08ba188400486510d6a178c210813f00de176c31f852f0e0a1a3c0bf82f48013000432a8e410ca2272c35a85e30ca62e1c1d2845d0c420ed45db801d1d8e002471487e50fd22eac3bc87950d1a2d5c0b1401d876a2edc2f180c713961ad40008653170e0e9422e86210cbe14d42a8811d003a050c41a861904062f1449784ed10b100261da8bb7019a178c06389cb0d6a00043298b87074a1174310865f023a297c039801d00660c34004406980021a440344073876a2edc32f8143003a18dc048406f8aa2031c18985af00ed01a64e5800117da01a476986b500e619543298b87074a117431080710fca1f9c3f4877915c61e5403740778d6a01da037c6b517da194c328869500de01de29a855100ed01be5f68b870c7e14b41fa842105a6058c71440698caa17442aa828b00d100264e586b50002194c5c383a508ba18841da878504d21f943f387df0fd20a743b78ae30e7e1e541df83bb02e210f422f806f066e00242b1849280ef04740b840718ca23b1a035c45d0d6a076c553404f923e246407b891a8067117448f89190546243a013c5dd123d002e1d287e50fbe1fa43b7873f0f2a0efc21e8aad08be01bc045400193963b7434f845d0c4200040358b870cae009c31888dd00161c0c0638e77071a20d42a6889c8017009c5a08edd0c6218341da89cb00d62e1c32d8e41002e00cc000845d00c222ec08787e50ede002c0444027876a01ac5c38017037e0ed401989cb00d62e1c32b865b002e154476e869f08ba188432f80c7004e28cc0e081d8804f30244e58edd00ee12540668485076a0004019806b170e195c06380170aa2197c19886210cb63904069869f0a1e079c03882c9004e0bb41998447009e13a40e280d5077226fc40188dd11d639dc44e809d0f55035624b8495043e1a7c22e86210fe61fc43b787e10f1633ac3348463060606d40974077939601ac5c386570c42196c76e869f08ba274c55187f080d700cc00089cb1dba1a7c1da845d074a01ac03b855101a6332203bc9cb08ba3b74310806b0fe21f84675848b074a1dfc21d833b0d3e19a40da843d01ce1fdc3ca87f30f4e00cc27e807701aa007c14d80430e8e0ae42048aa717961bdc4c7819705fa2a3206ace0f00ee01ac3f987a70ede1fc44e58edd09160e9421a80010d3e197c1da845d0c420eec1e1840900362374498893511460cfc2de8173183101de03587f30ede1fc41d280330002272c22e8621076a156c03b83bb01a72edc247874880ef156c22e8edd0c421f846628cea80d7272c76e848b074a00cc000869f08ba188403b806b01a60eec15380d503de1c3a06acedd1c1e0a4a035c9cb000200cc03b8edd09160e9427e869f076a1174310855101aa1a042d98ba30a5e0b4c0b3814f00d615dc0dc82a70776034e204813480d73b74245869f03aa1a0434283a508ba18845a982690bfa1f943ef87e906c61cfc3ca843d021a087c11787410e2601ac41b80d307860efc14d833708120ae2069c06f01ca034a035c5b30a3a3b7424583a5100623744708409154e1c141dd88ed050a01ac15480610ada09840c288ba81ab00cc2a889cb1dba122c1d280010d3e117431083b50c622d0446e840907760a9c28a857716a61fa43ca8aa711da01840448421027627da03bcedd09160e9434f845d0c421dac4ff876f0e7e1e3c3f28ceb0cd203543188deb11ba2a9c03b40d5836a10f4073843b06761a1434081d502ee04342b283631c821964097408791ba1ce44734041818e2aec18940338002026c59189cb08ba3b7434f8001010e2e1c02087e90f2a1f7c39887e50ede196c0e08e41006618841518409152e0acc5f48ab50f120eec1de8615075203ac12a8249048e03940e880d50e2608ba075c9cb076a00040438b870dce247a043c0331dba1a7c22e8621074a122c71b813508121ce43b589ff0ede1cfc3c787e5087a132c6758669010e041c0da8e0f0d0a075414a880b01d504d646e8cd3121d021e28e8edd0d3e117426d8b01010e01de03b88ec810f122c1d286311596334c142890f0ed61ce2019cedd0d3e197c22e87f10fc201045c38033087218c46f5807780c206ea020c621076a19a400b865b1d56018440d403388ba3b7434f86210fe21f8418985630cd233ac0da87f70f2a1dfc3f9876f074a122c21d843d0676039c0208739121e1f3c0198e40808324bc40b8aa7026d00ce22e8edd0d3e06b2000c9cb1dba1a7c22e8621076a021c00b8e0f170e122c0d98001006628bc3e789131236202c1468918806700044e580870316178c76e83b5002e2e1c24583a51c1e0bcc34f845d0c42390409a87e50fbe1fa44fd873f0f2a1a0434281d51c6e10ec21e8dbf06c60434275822f0e021c4c03b80d30082038c01984cc826b272c76e869f0002117431081a0800306cc4e580870316178c76e83b5002e2e1c2458e0f0d3e30ec6cf834708ba18841da87f30fe21fdc3b787790f2a27bc42f84cb026a00020ddc8bb164e236a0d9c08705aa062c2af848e835b18843f887e103431964189418b9dba0ed432f80fb006205241b58ed3044a0b82043c0fb032a156428e82f313963b7434f865f076a117431080cd1682) (q (ReplayFast.packedGroup 6 0x18b43d487a70fea052c702401d93e6269a005c3451dba0fd420d8cd11279000e001800180020d1476e800b003a156c262401d8e9a002a001c00100161a644f183451dba1a8434e80030cbe0ed425f8621098a243c40589191142220400e82e70566152401c8017123617e405a862d09d61ee406f86630b261d44182874311b605f43b3400b8016000c32f8001068a3b74310801f004e106c049802b170e196c5088e4114be195c03c803100821f943f98829137e036a020c11d1812000c1da879d1296055c6614031823a297c3108919061a2612015c003001600040138093003e00c43f2876f1636114c1d2800b000600ac487891f003a2bf2015c0031b76114c1d2800b0c420acc01583bb081a224a018c4530016007c31083130cb2206a015c2b308a60e940058001068a3b743108afd0b121514697840d0dfa32ac3fd87e50fce1f7c3ce876f15c627ec43c83c31666227c14084d916920e241ae821f045e07fc0428270804f007c001865f00020d1476e86211682009c16a80b9085e191429a802b0cb639040e08e29074600c4473880311ba036c44e858905660fe469b82d70142119c2328040806300041a2865b1c8207047148b41181208340018edd097e2c7c1d186210b1200c4487880b11420acc1fc8d3705ae02842338465008209640ff821f14fe1284046404190ba20c4250815f015500c62c482030746188412a8863147a107439b87e50fbe1fac24f84a10b8a04e43ce873100ea1ba410f824704520a5c04d871b035205945fd402b9c522e1c2298001068a2d040058edd0c42126402086590191009e0058ed2803f007c000885505a9007e00183b5001600041a28edd002e2e1c16a8ed30126016c46e88e905fe238200ec881081a243a005c0a300010026487891305fe246a001c001085a1f64000842d0e22197c1da8001068a10b40188b110fba0daa000c001003a3b4a000c0010ca2000c4e5801d0012002c4c688eb116208a4013400b803a031c00189cb0d6a00240008653170e18842bd867b0fce2b8c6ce800b12620cfc30c400b93961ad433d87e50f4e000c37287708007002c4e586b500560f5c00e80090002194c5c38621083e007c48d88db1016228400186350a7e05e448c8c3b0aba00a40fc865105a6031c48e85250f4e052a00fc0fb0c42272c22e80010ca62e1c1d286b5009e19a43f2876f00363024015800b07ae00740048043077e0204590862108ba1ad433487e50f3a162401a821902ae279c2ab401b803e006c1e140438d6a117431086690fce2b8c2618b210d6a162401a8aff0085013e000825500dd010e44e8003115d002e034800a800713ac001400b93961ad4015801d181208340008653170e11743108e410016102420580430b1216442c78b17091e013c35b881b1876243a027c3a50fca1f7c3ce876f0e7e01ac21d843d08a2034410d82010e1a1d1404581010785010e00589cb08162c5c0008653170e39041d289cb08ba0ed43c287df0e7e10f406780d108a21fa43ca87e715c61f943b7879d0d6a1884134800b081610240158c09041a123c29a806b00e201cc021804f18ae13342f782a5039a09ba039c62108ba1ad4038833707160f0c41a85ef01160734385822680e30d5c1b1883480d728c44074043981200ac24785350002194c5c389cb076a1e143f387b30fca1dbc35a820d00120e9422e862100860f0c04587070e1a1c2410f821b03d60964514807105be24c2027c00b1396131c35a80010ca62e1c1d2862104d20d5c1c58e4108ba0ed43c287df0e7e10f406780d108a21f943ce840b191a013c0ff82630eb20a7c655829b065616ec13f404f8002194c5c389cb076a1e143f2879d191a13f43f586e90ede1ad4015801d1812083400483a508ba188412c806b0e0e022c1e1829b00e6013c4f382a51d960a5a039c1af02b628a4121807f0eba158c195406b991a0a7c65585030536056c11e400b9c82272c35a802b003a302410680010ca62e1c1d2845d0c420ed416a80b9091e01ac29a8aa70992040c1c5800b0f0a09a43f287e70fbe1e743b787b30e7e1e2c1df83bb087a114414d80d1019e022c02187070e1a0a7c11e821b02b6140a005c9cb08ba1ad4264838b154e3024000820d0ca62e1c31085890b2201c4487880f0d6e002c22f830a80e330ec591404385360ae415787410e8e1d6410f8043065616ec0c6859109f501ae310878f0fc201c2015c01d13963b4c35a82d5005618844e580010ca62e1c004801d019a01a467183a508ba10c461d881b1c521f943f483f70ede1de43ca80728057272c0008653170e0024604801d019a01a47698e4119c60834714802b1262246c12a806a805711743e1890f005608c203bc8dd1262228c734893280e731cc1df80bf099501a632a800080c70ed46cf84c901ae0e0418c8c2e803b00044d8801c80671ae4505401d80021b0c58a83b5003a2edc0048ce3019a00043298b87139609b401980631b6604740d2806900df19547204069823a0e9422e86210586080c58283990df2185c16d87990ed61c5c3be892f11460ca439e8c1308a20562031c651000100ce004800104da0ed400e8bb70ca6272c22e8621130224c437086511319007600086c30179000e31a83a508ba188435a84db0546162429b80f70fca1f9c3f08d111956051c3d38ae30392) (ReplayFast.packedGroup 6 0x196c5c38067004a1964006839d00260d140c7841b1dba000c48084c5128e25146f088a512920c7419f801f0e49004e1ce8012804703bc56287188027004c0384015928a3784452891108b6249a009c003002200944a283fb114a249c0128003128a150432c89470cb60a0c32a8edd0dda1eda008c01101da024a008c4170022303c22482bf07a2207c0128659001a008c327865503ea398432d8edd018e2e1c0098c891abe121459b84bb09d235640cc81110e1e099c0b687f10496070c3bf8577010d004e00882bf082e207c1e880230cb6193c60780150cb2014c091801313c2049c090803a8027014c32d881f0c9e0f4432c8c5f002600ee24080490122068c28d82130495004e1448d588023009400887db1812046400980b300aa04941668c608027105c41040118022105c012865900263a846a0806907a20f3c01d804508e2041423b865502d6015c0d18291049500ee0098ea1011e012c02c8c088027105c01289e107e20de43ed82cc8023105c012801100f601f403488fc8023022c32d8013002204844f040258146032c01d8577008e019402785510372145c16382bf02a2009420b805f049601b40b485df0f6a0f3a036c047019600ec2bb80650146154428b8151009e06e415f802500be092c3278bcf0cb60364036405f80be048c0f1406d882e004c03d89e10792134c1e74025804a01b4054818080cb00ec32c8064808f196401d804700cb04740384047807615dc06580a3009e15440dc8517058e0afc02381bd02de09ac012808d161900ee0518659001a00ec032804f0cb62e1c03780c70c9e19547308edd1b5e18c405f80bc80df028c0328c33014601942a880cb15ae04ec15f8655009e008403680a902a60604673802513be17c45d182d100aa351405b8407075e03cc07e824a80cb028c032855514e6032c20340658076032c0518659001a031c06780d3010619345c3806f0d822434039821d00ca1efc3bc867517260dfa032cb8714be02c40328a89016901be06780d3168200ec32c80830c9a2dbc0638edd0d02032c769808514be01ba042c7e30145020e05187e301962f4c73080d30cb2031c01d800d14be020c3298b87010a02c2041c0d30076398406686590196033c0638edd16821a043f987f50f3a2b8c04140d381a62e1c329803b0c9a028c3688a0481a71954069408380e6297c0b883c711a2020c4c240d381461f8c0068edd0c62033c32c80c70076032c52f807309161a040378ed2819f00ec32a8e10810b019430c80b480cb23444cb895b150e261406988b28077028c2118c3101460194006865901960d140c780a309c6067476e865b170e033c29a80d5018e3b4c01d808504390356318869d13b6067c4cb88d1130a034e1d584ed02c100ee32d800d068a3b7431886590146067406384e3031e12fc06583b5022200ec45f880b123a24640ae87f0819f028c21186448197028c064c0dd05a9021e0438d34817f122c0448bac817b18c44bb8979122e22ac197857b04fa2dac54c40b98992132c1c68542816b032c4a940ad84460032055c2290019028e32780a19cc20276001809b922237d40064093801a346412d800c81230d4c2fd408f882e02b2046c10504e9022e07a80f9161902263f0877f0111009e29d80268113113c5a980878c0e001421d40279376009a032c19d032a0192042c6a101c21fc43fa87e115c627540e7406380c6112c06b40818c5e1e443c6877913f6269c5ac868080ff256c4a98955127a05d449485970e71007600e8c7480f3112c3ea85bd068624a203ac2dd055d018e22583b51b3e019c31780e10fe61fdc3b787790f2a2a4c153806280e725e448b8973119225dc15b88aa80e3193c730406f8fea2b8c3f9879d02e22a12035c32706460bc2034c415186d016e4ca865312cd013e2a98c11084e3aa2016c7810416047a006c2d51a0200b400680970d4e03b447188e701ba0464474855f030623b410c88f10292055c1a280f711c900b6539800d91be000c0c7800d11ce00b43218431084223740db88df000623c401f88ed031e23941c688e1100e19345c3402d801a239c46f800311e200fc476818f11ca019c34c86c111e6013c47480170bfe13ac47186a3156e0d9c3f9889d0f3a1e9c0168507030e0e82027c8df000623c436088f30d32003401f88ed031e239461488dd071a102402788e30d462adc264876d010d013e46f80030c9a23c2006c8df000623c461d88dd009e1a6436088f300b6154424788e10c9a000c0c788e5081223c401f88ed11c61a8c00687fe80b723cc46f800311e200fc476818f11ca23a400b8e0f0d462adc3ea404f9876237446f800311e200fc0c786430c822eac32584210a6a23a447580c707ca2384021c4f31c5501064548653117100e64ba8c3b01da37ac00b8931128a259c20480030896122c4c9864f007e240c4c7838d0789003e0078dbf0081003e01c89451326000c007404192ea1ab401c89450082259c225848b045a264401f8c3b131e24c4553878d13f637ac34240418072005c007403981da003e457823b1321000600089450006264c3608d7e8003246c4c7834512ea194c4b38039128a000422589930d82192c00781b1111e0dc4457893109c22acc4ab40399236370c48d80ed199900c60018b93128900ae59a88f6804f1e943f886c4803f))) (q (q (ReplayFast.packedGroup 6 0x74013c64901d1007600e8bab007e3b4c6148025170e032400c80271232243c2cf8910804f0f5c00e8bab0192002c6148bb7007e3b4c0128141170e006408a80051c8200b4013878f0efe1144015402d87ae00745d5803f1da630a4064802502822e1c00c81330057192c52f8067022a001472080c70056204445289271286251c1f5866d09da1ef401687ba8057112c01584431266228c407892f153213b40c4402b88960e34270880711590076064800b07ae30a45db803f1da600945c38019022a001472086990d823b740e08a2f0c761fdc04f8795004e04ac06186990192002c1eb8c29176e00945c386c11dba00140e0801d05a614b429881e50ce6339c10a4027899e132c2258424804b032432980611da63b7431780051c82002c07480670032045451787f10fc2193473086d10006075c5d58116804718dc006401f801600fc008841f0c55006600589ca802718b44888017170e122c22587d4802300fc7308003013600fc010800b18120c1c16a400b803e108c167800b00220b942024011801602ac17281de8017063c32f83451dba1f6c3f181a71da602ac17040059622002c0128005068a063c76e865f000622fc488801101da0464539855f034d0046005888105760032002c00b001a004c01f8e610006001445f80e912222cd408c8522800b002c01288bf0262002c48b80251236196448e880b0022244c009803f1cc2033411f8b8704e60eac00c890f0d360ffc47d87770fc21dfc044843d0876161407180050129006601f8e610006002c01589108027002c00880250cb2006448f819b123a246c45f89170c9e39842bd8131070e00c45c3400b8016004c00cc64f0221004e056800b002603a4006803f1cc2000c35c828311922cd408c802e80270d140c786a11db9002e05180111c52006401f8e610046196400584fd023a187c0068013004e3b744e58cd50089009e008803f1cc2033432c84fd023a00943298b87166a0eac4968e71011204643bb80a48027004400c803f1cc2008c0668659001613f408e8013004a2c2c671800d05e614e416d80270ca62e1c1d58035006e1ddc3d2869b1ad6142a01bc53909fa047430f8b0b0f361f840448c4d109a2a0418988ab040e0aac22c8158806b25dc1a4803181121e92013c01305b6002c29c82f3004619640128b0b0022003476e89cb04fa290c2ca87f30f4e0d22011c77300331964009800b09fa003401180190c9e3802011c345031e23fc76e4019804a002c01a8659018e004467180ff1da6004c1da8659004a002c58584fd0022338c0068625025a229c45887fd1026193c73082a1022601041d584db011209a422781910fce1f7c3de8325064e32ac10287b303921cfc65080ba8027002c00880250cb2263400980c7131e15e4011813d12ea006402d84ff0f7a02240384019804a00440058659131a004c4c78ce300320032011c00b0cb200944c68013131e0044671800d068a3b7400cc27d0ebe22ba009c7730cb200944c6800b007e39842bf84fd04a20044671800d027a25d40098edd04fa335442e822b170e097444786a71199004e01f8e61002200944ab86530d8600c41a6400b8016195476e400b80e200ec006827d004e1fcc3bc80130016196408e80ed05a9002e32c811d0006197c006827d0cf20044012865b127e251c4a28141021615ec4a48019124e355c005890080331964012831d0cb600444f48c3b1b3e0062009c00d04fa009c3f887e10fe61e9c00180250022338c32c8013008e008c033865b127e20444a38945127a37843328667101205ec01b845904be081c03540238cb2003413e80270026009467c800d04fa009c3f887e107b6011c00987f30f4e008c158800c804700940088659001a03b43ed84b3045620fc0118729111d011e00186790022009432c8639061e0c7450482eb019a236404480458cb62e1a013c0030cf200940088ce30cb21bc43418e6d0e1e282417580cc8027197c006827d004a004467186590fe21f841ed80130c0a0014022822b004d011633c8a4d006e233a013c067001a09f433c80250cb2008c08d81e91412171c01c888e8047260c076889080271fc43f08003001a09f433c80250022338c32c86650cce03c412f80130cb60c7449f8811128e24f46f0803708ae0c9c404817d0401004e3f887e10cce097c33280f1049a0f6c3d787f30f4e14d432f800d04fa19e400984c1062e108c32082170da2053404c81f4802719e4012801119c6196411f8a4d119a233c46588c5100213cc4e887db006e230419c82db03fe04242934011801a004458f86590caa3b7401280131c26003402886590caa3b7401280131c2600342e38b248027011401186590022004c01f8e61023a195476e80251b66011c024891d004e2282024c013007e398430f804500461964008811d004a19547078edd1b66003413e82291dc2076434180370ffa11243f987f10672324c111879d0fc21ebc153866708de15c428480f1028a0b12023c0251db10116009803f0141008e009803f1cc2195476e86a10006011448840138026008c022c6991409008e0118070807713dc00640238caa1964008811d002600946d9800d1dba383c1f980350181004e009801f813a063a009c65b170e019c0128659001a3b4c3278e610222000c4a38945114a008c4a040118022) (ReplayFast.packedGroup 5 0x3984001804c8003001c172801700ce006c76980051c82000441680768003001c2b0853505ca005c5c3801b018e0b5476980190042004c000802315661b040068e0f1dba242c00a400185aa001c005800100723b72011c2e5000e005c0a0800b1da6007429a802100322e1c033801b000a08dc453863d12b1004e0038017170e0b5400c891b1222004c11b8edd0c3a244a010c01b018e0b5476980070032002c34c86bb0d7e01741db8ab31226066c021401b85aa002c00d8023018a2e4c3608021004b025c2158a73001603140028315098208646b483d48047192c050401d928a24445b987ca8037001c00c800b000a390476e801b01da37ac32b8067170e122c00e801b000e3b740058deb01da30ec0748019000a390401f8ed3004625142de80248047001400c80071dba002c074801b1876195c01f8ed31bd62e1c2458e750fee1e5422589b6803f2e1c0a0801e803b398423480030039007e0058bb700ce0a3c00c8edd091600140748ed31cea01fc3f987791aae1e5c22581fd0acd00763e789108037006c0028e411dba002c07480070c96398400180cd15e21fc43f0801d08d604640338017122211a4505401d800e002c3688d7e8037002c559801f0c961b42003c01d000e00fc32580c6800f001c00e803f0016006c2a8848f155e193401186491dba03a40148631001900a600c8b8709161d2400580051c821a043fb8795004a112c0d580b90b410096013894880471544002864b082e2f3c324866f08d9006e00e803f1da6001c00e8019000a3904011806705aa123c5598c290a6a1a64360800d1dba18c44df87f30fe21fd43fb876f0efe2b8c3ca8171004a195c5c380270896006a013c911124e1a94452401b89160e945538a3b014e006c228892f01a20a7c16540258c9a0fac2218b870896074a011c01d0c96001400e80230d823b7434c8007007e037417480190c9a2e1c24580250f7627ec537402594be05c4221838d0bda00f47034023940a001e00389130156229a00ec01d00423984001800b05aa03146fb401d8ab22abc7308003000e1f8c49e40078032002c0028e410192019c0128b87000e3984234800300c224444a486bb00661fa43ca87ff124e30a458e40078016009c1eb80c90016007400385510c8a03ec2194007807e3b4c064801d000e2214488822b0019001e003801d005600a4011402b803a2c6a011c025170e0f5c064800b003a367c0a0806711a600642258559022a0f5c005862f015e02040318b5907bd001e1eb80c9001600746cf8025170e019c00c8115163a112c05c87910ede1de46b980070bea0acc16c4007800e006200ec0230016)) (q (ReplayFast.packedGroup 3 0x19c00b8b870012000c1d28e610d823b7424580a7001900260038017170e0b5400084310c8a14d461d8d7f0036031c7698019000a3904488804d12860fac45286c11dba122c0fb40018036031c16a8ed3000e006400580051c820b9400b8b870002112c23486bb128a249c6f0853d00122acc3608edd1bd6009a004c927176e050449e8b731761000600382e5002e2e1c033801b018e0b547698019001600147208001091e190400e8bb702821a640018e610d823b7400f8b6f051e04a4004800f04f60f1403c84fd0faa1fcc3f88bc507162914494876f189a0dd46b78209041601d2000c2e50036001c00285350002) (ReplayFast.packedGroup 2 0x1081e0012000c9ad000608a400088b4800b0004490400391de0006604801900160014720800705aa000401f846b1cc20b94001828300ce005c2348945124e24445058b870fca1de434d80111279000616a8007000230ec00481830049002616a8007000230ec6bf8699003636cc00c80051c82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1977156 : (runProg 6 (evenMask 217) (s1977156,get4 s1977156 0) p1977156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  intro h28 h84 h91 h96 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1977156 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3907,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1225 57),Z2229,Z2911⟩,⟨⟨Z421,(R Z4019 u96 96),Z421,Z421⟩,Z1544,Z2379,(R Z3232 u61 61)⟩,⟨⟨(R u70 Z676 70),Z4083,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1823,Z2562,Z3386⟩,⟨⟨(R (R Z945 u84 84) u91 91),Z4147,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z2011,Z2759,Z3735⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3931,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1348,Z2259,(R u57 Z2952 57)⟩,⟨⟨Z475,(R (R Z4035 u84 84) u96 96),Z475,Z475⟩,(R u65 Z1673 65),Z2401,Z3268⟩,⟨⟨(R u71 Z727 71),(R Z4099 u96 96),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1852,Z2616,Z3517⟩,⟨⟨Z1043,Z4163,Z1043,Z1043⟩,Z2062,Z2790,Z3782⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3959,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1430,(R u125 Z2305 125),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z577 u92 92),Z4051,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1730,Z2437,Z3291⟩,⟨⟨(R Z791 u96 96),Z4115,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u6 Z1923 6),Z2657,Z3632⟩,⟨(R u70 Z1103 70),Z2141,Z2813,Z3829⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3989 u96 96),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1497,Z2343,Z3171⟩,⟨⟨(R Z628 u69 69),(R Z4067 u91 91),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1768,Z2482,Z3331⟩,⟨⟨Z860,Z4131,Z860,Z860⟩,(R u7 Z1973 7),(R Z2696 u84 84),Z3670⟩,⟨(R u71 Z1152 71),Z2193,Z2856,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1234 57),Z2234,(R u57 Z2918 57)⟩,⟨⟨Z437,Z4023,Z437,Z437⟩,Z1553,Z2384,Z3236⟩,⟨⟨(R u7 Z691 7),Z4087,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1828,Z2566,Z3413⟩,⟨⟨(R u28 Z960 28),Z4151,(R u28 Z960 28),(R u28 Z960 28)⟩,Z2023,Z2764,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3936,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z1380 28),Z2264,(R u57 Z2956 57)⟩,⟨⟨Z493,(R Z4039 u84 84),Z493,Z493⟩,Z1695,Z2411,Z3272⟩,⟨⟨Z735,Z4103,Z735,Z735⟩,(R Z1874 u5 5),Z2626,Z3550⟩,⟨⟨(R u6 Z1060 6),Z4167,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u57 Z2074 57),Z2796,Z3789⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3970,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1451 u61 61),Z2329,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z584,Z4055,Z584,Z584⟩,Z1741,Z2456,Z3302⟩,⟨⟨(R u1 Z804 1),Z4119,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u70 Z1941 70),Z2663,Z3644⟩,⟨(R u7 Z1116 7),Z2158,Z2823,Z3835⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3995,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1513,Z2351,(R Z3181 u61 61)⟩,⟨⟨(R u6 Z644 6),(R Z4071 u91 91),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1780,Z2487,Z3339⟩,⟨⟨Z878,Z4135,Z878,Z878⟩,(R u7 Z1978 7),Z2707,Z3696⟩,⟨Z1158,Z2205,Z2880,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3917,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1275,Z2241,(R u57 Z2926 57)⟩,⟨⟨Z457,Z4027,Z457,Z457⟩,(R (R Z1585 u91 91) u96 96),Z2388,(R u125 Z3241 125)⟩,⟨⟨(R u7 Z704 7),(R Z4091 u96 96),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1837,Z2583,Z3441⟩,⟨⟨Z1019,Z4155,Z1019,Z1019⟩,Z2034,Z2768,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3946 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1384 28),Z2269,(R u57 Z3012 57)⟩,⟨⟨Z513,(R Z4043 u84 84),Z513,Z513⟩,Z1705,Z2419,Z3276⟩,⟨⟨Z752,Z4107,Z752,Z752⟩,(R Z1901 u69 69),(R (R Z2644 u113 113) u123 123),Z3589⟩,⟨(R u6 Z1071 6),(R u57 Z2081 57),Z2803,Z3805⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3976,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1483,Z2333,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z599,Z4059,Z599,Z599⟩,Z1745,Z2461,(R Z3314 u96 96)⟩,⟨⟨(R u65 Z824 65),Z4123,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u70 Z1950 70),Z2675,Z3653⟩,⟨(R u7 Z1126 7),(R (R Z2167 u105 105) u122 122),Z2837,Z3854⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4007,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1526,Z2362,(R u125 Z3187 125)⟩,⟨⟨(R u6 Z653 6),(R Z4075 u91 91),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1795,(R u57 Z2497 57),Z3373⟩,⟨⟨(R Z894 u84 84),Z4139,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u71 Z1994 71),(R Z2722 u61 61),Z3712⟩,⟨Z1176,(R (R Z2220 u105 105) u123 123),Z2887,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3927,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2253,(R u57 Z2947 57)⟩,⟨⟨Z466,Z4031,Z466,Z466⟩,(R u1 Z1644 1),Z2394,Z3264⟩,⟨⟨(R u71 Z717 71),(R Z4095 u96 96),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1848,(R (R Z2591 u113 113) u122 122),Z3472⟩,⟨⟨Z1032,Z4159,Z1032,Z1032⟩,Z2054,Z2780,Z3775⟩⟩,⟨⟨⟨Z161,(R Z3953 u96 96),Z161,Z161⟩,(R u28 Z1392 28),Z2291,Z3052⟩,⟨⟨Z527,(R Z4047 u84 84),Z527,Z527⟩,Z1716,Z2430,Z3280⟩,⟨⟨Z761,Z4111,Z761,Z761⟩,(R u6 Z1914 6),Z2650,Z3602⟩,⟨(R u70 Z1091 70),Z2121,Z2809,Z3824⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3982 u84 84),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1490,Z2339,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z612,(R Z4063 u91 91),Z612,Z612⟩,Z1752,Z2469,Z3320⟩,⟨⟨Z849,Z4127,Z849,Z849⟩,(R u7 Z1965 7),Z2681,Z3661⟩,⟨(R u71 Z1144 71),Z2179,Z2845,Z3861⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4015 u84 84),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1535,Z2369,Z3211⟩,⟨⟨(R u70 Z668 70),Z4079,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1805,(R u57 Z2505 57),Z3380⟩,⟨⟨Z907,Z4143,Z907,Z907⟩,(R u71 Z2002 71),Z2754,Z3719⟩,⟨(R (R Z1210 u84 84) u96 96),Z2225,Z2906,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3909 u91 91),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1229 57),Z2230,(R u57 Z2914 57)⟩,⟨⟨Z425,Z4020,Z425,Z425⟩,Z1547,Z2381,(R Z3233 u61 61)⟩,⟨⟨(R u70 Z677 70),Z4084,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1824,Z2563,Z3388⟩,⟨⟨(R (R Z948 u84 84) u91 91),Z4148,(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,Z2016,Z2760,Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3932,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u28 Z1376 28),Z2261,(R u57 Z2953 57)⟩,⟨⟨Z481,(R Z4036 u84 84),Z481,Z481⟩,(R u65 Z1679 65),Z2404,Z3269⟩,⟨⟨(R u71 Z729 71),(R Z4100 u96 96),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1860,Z2618,Z3521⟩,⟨⟨(R Z1053 u69 69),Z4164,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u57 Z2067 57),Z2791,Z3784⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3967,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1431,(R u125 Z2310 125),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z578 u92 92),Z4052,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1731,Z2440,Z3295⟩,⟨⟨(R u1 Z795 1),Z4116,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u6 Z1924 6),Z2658,Z3633⟩,⟨Z1105,Z2142,Z2814,Z3830⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3990 u96 96),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1500,Z2345,Z3172⟩,⟨⟨(R u6 Z635 6),(R Z4068 u91 91),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1769,Z2483,Z3333⟩,⟨⟨Z863,Z4132,Z863,Z863⟩,(R u7 Z1974 7),Z2700,Z3689⟩,⟨(R u71 Z1153 71),Z2194,Z2859,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3913 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1235 57),Z2236,(R u57 Z2920 57)⟩,⟨⟨Z442,Z4024,Z442,Z442⟩,(R (R Z1581 u91 91) u96 96),Z2385,(R Z3237 u61 61)⟩,⟨⟨(R u7 Z697 7),Z4088,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1831,Z2567,Z3415⟩,⟨⟨(R u28 Z962 28),Z4152,(R u28 Z962 28),(R u28 Z962 28)⟩,Z2025,Z2765,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 Z1381 28),Z2265,(R u57 Z3003 57)⟩,⟨⟨Z495,(R Z4040 u84 84),Z495,Z495⟩,Z1696,Z2412,Z3273⟩,⟨⟨Z739,Z4104,Z739,Z739⟩,(R Z1875 u5 5),Z2630,Z3575⟩,⟨(R u6 Z1063 6),(R u57 Z2076 57),Z2797,Z3792⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3971,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1475 u89 89),Z2330,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z587,Z4056,Z587,Z587⟩,Z1742,Z2458,Z3304⟩,⟨⟨(R u1 Z806 1),Z4120,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u70 Z1944 70),Z2665,Z3645⟩,⟨(R u7 Z1118 7),Z2161,Z2824,Z3837⟩⟩,⟨⟨⟨Z368,Z4001,Z368,Z368⟩,Z1516,Z2356,(R Z3182 u61 61)⟩,⟨⟨(R u6 Z647 6),(R Z4072 u91 91),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1786,(R u57 Z2490 57),Z3341⟩,⟨⟨Z880,Z4136,Z880,Z880⟩,(R u71 Z1988 71),Z2710,Z3707⟩,⟨Z1167,Z2214,Z2881,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3919,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1312,Z2250,(R u57 Z2927 57)⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,Z1589,Z2389,Z3245⟩,⟨⟨(R u7 Z706 7),(R Z4092 u96 96),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1839,Z2586,Z3443⟩,⟨⟨Z1022,Z4156,Z1022,Z1022⟩,Z2035,Z2770,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3949 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1385 28),Z2271,(R u57 Z3013 57)⟩,⟨⟨(R Z521 u91 91),(R Z4044 u84 84),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1707,Z2421,Z3277⟩,⟨⟨Z755,Z4108,Z755,Z755⟩,Z1905,(R (R Z2646 u113 113) u123 123),Z3591⟩,⟨(R u6 Z1074 6),(R u57 Z2083 57),Z2806,Z3806⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3977,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1484,Z2335,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R Z601 u5 5),Z4060,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1746,Z2464,Z3317⟩,⟨⟨(R u65 Z830 65),Z4124,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u70 Z1951 70),Z2676,Z3654⟩,⟨(R u7 Z1127 7),(R (R Z2168 u105 105) u122 122),Z2838,Z3858⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4009,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1531 u96 96),Z2366,(R u125 Z3188 125)⟩,⟨⟨(R u70 Z661 70),(R Z4076 u91 91),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1799,(R u57 Z2499 57),Z3375⟩,⟨⟨Z898,Z4140,Z898,Z898⟩,(R u71 Z1997 71),(R Z2725 u61 61),Z3713⟩,⟨Z1178,(R (R Z2222 u105 105) u123 123),Z2896,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3928,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1320 u89 89) u122 122),Z2255,(R u57 Z2948 57)⟩,⟨⟨Z468,(R Z4032 u84 84),Z468,Z468⟩,(R u1 Z1647 1),Z2396,Z3265⟩,⟨⟨(R u71 Z721 71),(R Z4096 u96 96),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1849,(R (R Z2592 u113 113) u122 122),Z3488⟩,⟨⟨Z1035,Z4160,Z1035,Z1035⟩,Z2059,Z2784,Z3776⟩⟩,⟨⟨⟨Z162,(R Z3954 u96 96),Z162,Z162⟩,(R u28 Z1393 28),(R Z2297 u61 61),Z3073⟩,⟨⟨(R Z574 u92 92),(R Z4048 u91 91),(R Z574 u92 92),(R Z574 u92 92)⟩,Z1721,Z2432,Z3282⟩,⟨⟨Z778,Z4112,Z778,Z778⟩,(R u6 Z1915 6),Z2651,Z3613⟩,⟨(R u70 Z1099 70),Z2138,Z2810,Z3826⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3985 u91 91),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1491,Z2340,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z618,(R (R Z4064 u91 91) u96 96),Z618,Z618⟩,Z1754,Z2471,Z3321⟩,⟨⟨Z852,Z4128,Z852,Z852⟩,(R u7 Z1967 7),Z2684,Z3663⟩,⟨(R u71 Z1146 71),Z2181,Z2850,Z3866⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4016,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1538,Z2371,Z3219⟩,⟨⟨(R u70 Z670 70),Z4080,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1810,(R u57 Z2506 57),Z3382⟩,⟨⟨Z913,Z4144,Z913,Z913⟩,(R u71 Z2003 71),Z2755,Z3721⟩,⟨(R (R Z1215 u84 84) u96 96),Z2226,Z2907,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3910 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1231 57),Z2231,(R u57 Z2916 57)⟩,⟨⟨Z428,Z4021,Z428,Z428⟩,Z1549,Z2382,(R Z3234 u61 61)⟩,⟨⟨(R u70 Z679 70),Z4085,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1825,Z2564,Z3390⟩,⟨⟨Z952,Z4149,Z952,Z952⟩,Z2019,Z2761,Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3933,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u28 Z1377 28),Z2262,(R u57 Z2954 57)⟩,⟨⟨Z484,(R Z4037 u84 84),Z484,Z484⟩,(R (R Z1687 u105 105) u113 113),Z2409,Z3270⟩,⟨⟨(R u71 Z730 71),(R Z4101 u96 96),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1866,Z2619,Z3524⟩,⟨⟨(R Z1055 u69 69),Z4165,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u57 Z2070 57),Z2792,Z3786⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3968,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1436,(R u125 Z2316 125),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z579 u92 92),Z4053,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1733,Z2444,Z3296⟩,⟨⟨(R u1 Z798 1),Z4117,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u6 Z1925 6),Z2659,Z3635⟩,⟨Z1110,Z2143,Z2815,Z3831⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3991,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1502,Z2346,(R Z3179 u61 61)⟩,⟨⟨(R u6 Z638 6),(R Z4069 u91 91),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1772,Z2484,Z3335⟩,⟨⟨Z866,Z4133,Z866,Z866⟩,(R u7 Z1976 7),Z2703,Z3690⟩,⟨(R u71 Z1155 71),Z2195,Z2865,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3914 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1269,Z2238,(R u57 Z2921 57)⟩,⟨⟨Z451,Z4025,Z451,Z451⟩,(R (R Z1582 u91 91) u96 96),Z2386,(R u125 Z3239 125)⟩,⟨⟨(R u7 Z700 7),Z4089,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1833,Z2579,Z3417⟩,⟨⟨Z1008,Z4153,Z1008,Z1008⟩,Z2028,Z2766,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3938,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 Z1382 28),Z2266,(R u57 Z3010 57)⟩,⟨⟨Z504,(R Z4041 u84 84),Z504,Z504⟩,Z1701,Z2413,Z3274⟩,⟨⟨Z746,Z4105,Z746,Z746⟩,Z1883,(R (R Z2641 u113 113) u123 123),Z3578⟩,⟨(R u6 Z1067 6),(R u57 Z2078 57),Z2800,Z3801⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3972,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1481,Z2331,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z590,Z4057,Z590,Z590⟩,Z1743,Z2459,Z3307⟩,⟨⟨(R u1 Z811 1),Z4121,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u70 Z1947 70),Z2666,Z3651⟩,⟨(R u7 Z1120 7),(R (R Z2164 u105 105) u122 122),Z2829,Z3839⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4003,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1517,Z2360,Z3184⟩,⟨⟨(R u6 Z648 6),(R Z4073 u91 91),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1789,(R u57 Z2493 57),Z3353⟩,⟨⟨Z889,Z4137,Z889,Z889⟩,(R u71 Z1991 71),Z2712,Z3708⟩,⟨Z1170,(R (R Z2217 u105 105) u123 123),Z2884,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3923,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2251,(R u57 Z2928 57)⟩,⟨⟨Z460,Z4029,Z460,Z460⟩,Z1590,Z2390,(R u125 Z3252 125)⟩,⟨⟨Z709,(R Z4093 u96 96),Z709,Z709⟩,Z1841,(R (R Z2588 u113 113) u122 122),Z3446⟩,⟨⟨(R Z1025 u5 5),Z4157,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z2049,Z2771,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3950 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1386 28),Z2276,(R u57 Z3014 57)⟩,⟨⟨(R Z525 u91 91),(R Z4045 u84 84),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1710,Z2425,Z3278⟩,⟨⟨Z758,Z4109,Z758,Z758⟩,(R u6 Z1909 6),Z2647,Z3593⟩,⟨(R u6 Z1077 6),Z2117,Z2807,Z3817⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3978,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1485,Z2336,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R Z602 u5 5),Z4061,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1749,Z2467,Z3318⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4125,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1952,Z2678,Z3656⟩,⟨(R u7 Z1130 7),(R Z2169 u122 122),Z2839,Z3859⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4011,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1533 u96 96),Z2367,Z3200⟩,⟨⟨(R u70 Z664 70),(R Z4077 u96 96),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1800,(R u57 Z2502 57),Z3376⟩,⟨⟨Z902,Z4141,Z902,Z902⟩,(R u71 Z1999 71),(R Z2749 u113 113),Z3716⟩,⟨Z1181,Z2223,Z2897,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3929,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1321 u92 92) u122 122),Z2256,(R u57 Z2949 57)⟩,⟨⟨Z469,(R (R Z4033 u84 84) u91 91),Z469,Z469⟩,(R u1 Z1653 1),Z2398,Z3266⟩,⟨⟨(R u71 Z723 71),(R Z4097 u96 96),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1850,Z2594,Z3491⟩,⟨⟨Z1037,Z4161,Z1037,Z1037⟩,Z2060,Z2785,Z3778⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3955,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u28 Z1395 28),(R Z2299 u61 61),Z3095⟩,⟨⟨Z575,Z4049,Z575,Z575⟩,Z1722,Z2433,Z3283⟩,⟨⟨(R Z786 u96 96),Z4113,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u6 Z1918 6),Z2653,Z3619⟩,⟨(R u70 Z1100 70),Z2139,Z2811,Z3827⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3986 u91 91),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1494,Z2341,(R u125 Z3155 125)⟩,⟨⟨Z619,(R Z4065 u91 91),Z619,Z619⟩,Z1760,Z2477,Z3327⟩,⟨⟨Z854,Z4129,Z854,Z854⟩,(R u7 Z1968 7),Z2687,Z3665⟩,⟨(R u71 Z1148 71),Z2183,Z2853,Z3868⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4017 u91 91),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1541,Z2372,Z3228⟩,⟨⟨(R u70 Z673 70),Z4081,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1811,Z2541,Z3384⟩,⟨⟨Z916,Z4145,Z916,Z916⟩,(R u71 Z2004 71),Z2757,Z3722⟩,⟨(R u57 Z1220 57),Z2227,Z2908,(R Z3905 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1232 57),Z2232,(R u57 Z2917 57)⟩,⟨⟨Z431,Z4022,Z431,Z431⟩,Z1550,Z2383,(R Z3235 u61 61)⟩,⟨⟨(R u7 Z688 7),Z4086,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1827,Z2565,Z3412⟩,⟨⟨(R u28 Z953 28),Z4150,(R u28 Z953 28),(R u28 Z953 28)⟩,Z2022,Z2762,Z3746⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3935,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u28 Z1378 28),Z2263,(R u57 Z2955 57)⟩,⟨⟨Z490,(R Z4038 u84 84),Z490,Z490⟩,Z1693,Z2410,Z3271⟩,⟨⟨(R u71 Z732 71),Z4102,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1869,Z2620,Z3546⟩,⟨⟨Z1057,Z4166,Z1057,Z1057⟩,(R u57 Z2072 57),Z2793,Z3787⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3969,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1450 u61 61),(R Z2324 u105 105),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z580,Z4054,Z580,Z580⟩,Z1736,Z2453,Z3301⟩,⟨⟨(R u1 Z800 1),Z4118,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u70 Z1938 70),Z2660,Z3641⟩,⟨(R u7 Z1113 7),Z2154,Z2817,Z3833⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3993,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1512,Z2348,(R Z3180 u61 61)⟩,⟨⟨(R u6 Z641 6),(R Z4070 u91 91),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1775,Z2485,Z3337⟩,⟨⟨Z876,Z4134,Z876,Z876⟩,(R u7 Z1977 7),Z2706,Z3691⟩,⟨(R u71 Z1156 71),Z2201,Z2867,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1274,Z2240,(R u57 Z2922 57)⟩,⟨⟨Z453,Z4026,Z453,Z453⟩,(R (R Z1583 u91 91) u96 96),Z2387,(R u125 Z3240 125)⟩,⟨⟨(R u7 Z701 7),(R Z4090 u96 96),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1836,Z2580,Z3427⟩,⟨⟨Z1013,Z4154,Z1013,Z1013⟩,Z2033,Z2767,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3945 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 Z1383 28),Z2268,(R u57 Z3011 57)⟩,⟨⟨Z507,(R Z4042 u84 84),Z507,Z507⟩,Z1704,Z2415,Z3275⟩,⟨⟨Z749,Z4106,Z749,Z749⟩,Z1884,(R (R Z2642 u113 113) u123 123),Z3579⟩,⟨(R u6 Z1069 6),(R u57 Z2080 57),Z2801,Z3803⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3975,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1482,Z2332,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z596,Z4058,Z596,Z596⟩,Z1744,Z2460,(R Z3313 u96 96)⟩,⟨⟨(R u65 Z821 65),Z4122,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u70 Z1949 70),Z2674,Z3652⟩,⟨(R u7 Z1122 7),(R (R Z2166 u105 105) u122 122),Z2833,Z3840⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4005,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1525,Z2361,(R u125 Z3186 125)⟩,⟨⟨(R u6 Z650 6),(R Z4074 u91 91),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1794,(R u57 Z2496 57),Z3372⟩,⟨⟨(R Z892 u84 84),Z4138,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u71 Z1993 71),(R Z2721 u61 61),Z3710⟩,⟨Z1172,(R (R Z2219 u105 105) u123 123),Z2885,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3925,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2252,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z463,Z4030,Z463,Z463⟩,Z1611,Z2392,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z714 71),(R Z4094 u96 96),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1846,(R (R Z2589 u113 113) u122 122),Z3467⟩,⟨⟨(R Z1027 u5 5),Z4158,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z2051,Z2776,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3952,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z1387 28),Z2278,(R u57 Z3015 57)⟩,⟨⟨(R Z526 u91 91),(R Z4046 u84 84),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1715,Z2427,Z3279⟩,⟨⟨Z760,Z4110,Z760,Z760⟩,(R u6 Z1912 6),Z2648,Z3596⟩,⟨(R u70 Z1089 70),Z2118,Z2808,Z3823⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3981 u84 84),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1488,Z2337,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z607,Z4062,Z607,Z607⟩,Z1751,Z2468,Z3319⟩,⟨⟨Z845,Z4126,Z845,Z845⟩,(R u7 Z1962 7),Z2679,Z3658⟩,⟨(R u71 Z1142 71),Z2170,Z2843,Z3860⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4013,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1534,Z2368,(R Z3210 u122 122)⟩,⟨⟨(R u70 Z667 70),Z4078,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1801,(R u57 Z2503 57),Z3378⟩,⟨⟨Z905,Z4142,Z905,Z905⟩,(R u71 Z2000 71),Z2753,Z3718⟩,⟨Z1184,Z2224,Z2902,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3930,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1333,Z2257,(R u57 Z2951 57)⟩,⟨⟨Z474,(R Z4034 u84 84),Z474,Z474⟩,(R u65 Z1670 65),Z2399,Z3267⟩,⟨⟨(R u71 Z726 71),(R Z4098 u96 96),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1851,Z2615,Z3495⟩,⟨⟨Z1041,Z4162,Z1041,Z1041⟩,Z2061,Z2786,Z3780⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3957,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1428,(R Z2301 u61 61),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z576 u92 92),(R Z4050 u96 96),(R Z576 u92 92),(R Z576 u92 92)⟩,Z1727,Z2435,Z3284⟩,⟨⟨(R Z789 u96 96),Z4114,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u6 Z1920 6),Z2654,Z3620⟩,⟨(R u70 Z1102 70),Z2140,Z2812,Z3828⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3987,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1496,Z2342,Z3158⟩,⟨⟨(R Z627 u69 69),(R Z4066 u91 91),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1763,Z2478,Z3328⟩,⟨⟨Z858,Z4130,Z858,Z858⟩,(R u7 Z1971 7),Z2690,Z3666⟩,⟨(R u71 Z1150 71),Z2191,Z2854,Z3873⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4018,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1543,Z2374,Z3231⟩,⟨⟨(R u70 Z674 70),Z4082,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1820,Z2547,Z3385⟩,⟨⟨Z937,Z4146,Z937,Z937⟩,Z2005,Z2758,Z3733⟩,⟨(R u57 Z1223 57),Z2228,Z2910,(R Z3906 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1977156 ok1977156)
