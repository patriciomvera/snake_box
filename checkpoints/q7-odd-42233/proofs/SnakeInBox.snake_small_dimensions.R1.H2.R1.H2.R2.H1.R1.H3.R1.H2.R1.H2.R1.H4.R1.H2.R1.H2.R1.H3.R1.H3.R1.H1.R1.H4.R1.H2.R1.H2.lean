import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 10200743943) (lf 548883) (lf 548883)) (lf 89464347826474012186542088) (lf 99135164195684672269221896) (lf 140203773485263)) (node (node (lf 1433735) (lf 2064401) (lf 1433735) (lf 1433735)) (lf 106114751766697) (lf 8855446076609906933904) (lf 141304358969569)) (node (node (lf 18143619768341) (lf 16644522104) (lf 18143619768341) (lf 18143619768341)) (lf 9150449853405433594024) (lf 1008927826794610844) (lf 3457321)) (node (node (lf 123705863954585) (lf 17047617648) (lf 123705863954585) (lf 123705863954585)) (lf 96718788228421268288241696) (lf 128108608659657) (lf 3457381))) (node (node (node (lf 303109) (lf 14362001415) (lf 303109) (lf 303109)) (lf 129205167038635) (lf 129206375243971) (lf 8892402629997261095088)) (node (node (lf 1543675923) (lf 98967321215016) (lf 1543675923) (lf 1543675923)) (lf 846777897163456660) (lf 14497276054) (lf 3227907)) (node (node (lf 7969822190145161576596) (lf 125357748158536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1423171020843745308) (lf 1153045214430691488) (lf 3277117)) (node (lf 93469629776035) (lf 4765294659) (lf 9150666052579047833768) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 2080775) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 8707854109071898132676) (lf 1693423836756508760)) (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813337) (lf 66526426865737) (lf 3293453)) (node (node (lf 10805813397) (lf 123159664394326) (lf 10805813397) (lf 10805813397)) (lf 9298023808193998979228) (lf 1612349146718330950) (lf 3227975)) (node (lf 6641602578041397330052) (lf 112713432342723) (lf 132507057873125) (lf 1089553))) (node (node (node (lf 1679505) (lf 14227767313) (lf 1679505) (lf 1679505)) (lf 16040452267) (lf 62128917192783) (lf 17181958382)) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 66524279021593) (lf 136903762043033) (lf 3522841)) (node (node (lf 10671579287) (lf 15705342052) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 62129454243913) (lf 3539285)) (node (lf 100616656707747) (lf 98531217821735768159698950) (lf 9298240007367613317292) (lf 15033475168)))) (node (node (node (node (lf 1335429) (lf 12080021511) (lf 1335429) (lf 1335429)) (lf 128104447402149) (lf 110514274869385) (lf 1974385)) (node (node (lf 1695919) (lf 98966247473176) (lf 1695919) (lf 1695919)) (lf 7084346957107568115856) (lf 1531272257522401300) (lf 141304358772929)) (node (node (lf 84628054252200188107210772) (lf 116561118134336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105016045559963) (lf 794703) (lf 3211569)) (node (lf 123708011454621) (lf 141300197744829) (lf 132506789404841) (lf 3408231))) (node (node (node (lf 1351813) (lf 15301640199) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 5436448837) (lf 2072825)) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (lf 1396149973103861782) (lf 1777753) (lf 3482023)) (node (node (lf 102815008792731) (lf 136352864600136) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 1876069) (lf 3277119)) (node (lf 29140078338083) (lf 111063963566275) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 11274616849) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 647239) (lf 13872528070709319761976)) (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023607) (lf 53332287234073) (lf 3244303)) (node (node (lf 14832607389) (lf 131955757547606) (lf 14832607389) (lf 14832607389)) (lf 1432179870104141854) (lf 131407143297191) (lf 3408201)) (node (lf 56627600613411) (lf 125908377182403) (lf 139104127639781) (lf 12080021509))) (node (node (node (lf 1417373) (lf 15033171985) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 101553310987325458780586000) (lf 140754603065534)) (node (node (lf 118207768879251) (lf 136351656640566) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297269) (lf 119311307448473) (lf 3244321)) (node (node (lf 1318945) (lf 17047519332) (lf 1318945) (lf 1318945)) (lf 140200551833775) (lf 57731273269289) (lf 3490135)) (node (lf 127005875314855) (lf 118211393167559) (lf 1648378493358686254) (lf 15436128358)))) (node (node (node (node (lf 1597575) (lf 1523719) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 128107132035269) (lf 62129722499121)) (node (node (lf 270353) (lf 116558433779736) (lf 270353) (lf 270353)) (lf 31339638464533) (lf 14832836821) (lf 141303956119745)) (node (node (lf 88520954929301) (lf 126456722931776) (lf 88520954929301) (lf 88520954929301)) (lf 104466222637210) (lf 1576312651909808158) (lf 3522869)) (node (lf 8265006124671624773776) (lf 141300197630113) (lf 136904835899593) (lf 3309933))) (node (node (node (lf 188423) (lf 1916935) (lf 188423) (lf 188423)) (lf 7315267629) (lf 14027432139) (lf 2072805)) (node (node (lf 46730922074131) (lf 131952670539816) (lf 46730922074131) (lf 46730922074131)) (lf 104465954168998) (lf 48934106603545) (lf 3178761)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 13134568226422339960868) (lf 3375425)) (node (lf 55528894308389) (lf 46734412128323) (lf 1071986469458493610) (lf 3187075))) (node (node (node (lf 368657) (lf 12214255633) (lf 368657) (lf 368657)) (lf 7449468967) (lf 16040730831) (lf 17249050861)) (node (node (lf 1237015) (lf 16912908340) (lf 1237015) (lf 1237015)) (lf 35737953542169) (lf 119311441764553) (lf 3391763)) (node (node (lf 4228128799) (lf 125359358771296) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 127558852591782) (lf 3178833)) (node (lf 30239724199971) (lf 56629748359235) (lf 139104127639725) (lf 1523717))) (node (node (node (lf 253969) (lf 15435874321) (lf 253969) (lf 253969)) (lf 35737416605737) (lf 132505178595529) (lf 70926621089857)) (node (node (lf 118208171532435) (lf 13423296584) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297257) (lf 9150593986187843240088) (lf 3457315)) (node (node (lf 35736342732825) (lf 16913317990) (lf 35736342732825) (lf 35736342732825)) (lf 9371810785588483047582) (lf 66527500738633) (lf 3408225)) (node (lf 8486285992611741450374) (lf 127008023044291) (lf 132507192090799) (lf 16643981317)))) (node (node (node (node (lf 873787397950718084) (lf 13422362631) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 111225898279994892218925104)) (node (node (lf 1319057) (lf 15704719384) (lf 1319057) (lf 1319057)) (lf 1387141674337476628) (lf 5839052823) (lf 3162371)) (node (node (lf 119307817394327) (lf 16913006656) (lf 119307817394327) (lf 119307817394327)) (lf 1548349) (lf 141302345474265) (lf 3473719)) (node (lf 1306066984232058915) (lf 9445602264933595480224) (lf 132506789159081) (lf 3408241))) (node (node (node (lf 1237127) (lf 16643981319) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 14027432133) (lf 1876149)) (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (lf 104465886920854) (lf 66526426882073) (lf 3178765)) (node (node (lf 10805813403) (lf 131955623329876) (lf 10805813403) (lf 10805813403)) (lf 139101174472885) (lf 1062977070777794724) (lf 3547567)) (node (lf 99517145063587) (lf 55530505183301) (lf 62129722662989) (lf 1105925))) (node (node (node (lf 630829) (lf 12885426193) (lf 630829) (lf 630829)) (lf 12819243183) (lf 1071971074416656582) (lf 16980484317)) (node (node (lf 47830836387863) (lf 109963377180726) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119897) (lf 136904298930391) (lf 3277079)) (node (node (lf 516127) (lf 136354475212896) (lf 516127) (lf 516127)) (lf 140200686117047) (lf 66527500755045) (lf 3391829)) (node (lf 88858040197222780681601030) (lf 56630151012419) (lf 9298240007368016167116) (lf 14227767301))) (node (node (node (lf 1302673) (lf 16107044881) (lf 1302673) (lf 1302673)) (lf 91880723694654925561987088) (lf 132506252353741) (lf 141304359002353)) (node (node (lf 7895918115861830975622) (lf 15302344804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614280857) (lf 123709890928797) (lf 3211559)) (node (node (lf 87045020344130017658339344) (lf 2064618) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 70922862583869) (lf 66528037642281) (lf 3514795)) (node (lf 22542605918217) (lf 1646665) (lf 140203907735727) (lf 2080773))))) (node (node (node (node (node (lf 548899) (lf 10201653272) (lf 548899) (lf 548899)) (lf 89464347826477860678582280) (lf 99135754527523827993837576) (lf 140203773485231)) (node (node (lf 1695879) (lf 2064529) (lf 1695879) (lf 1695879)) (lf 132503030833321) (lf 1744981) (lf 141304358969537)) (node (node (lf 48930482233367) (lf 2064570) (lf 48930482233367) (lf 48930482233367)) (lf 9150449853405433594008) (lf 1135030266232471708) (lf 3522857)) (node (node (lf 123708011454623) (lf 16913465464) (lf 123708011454623) (lf 123708011454623)) (lf 96718788228421268288176160) (lf 128108608659625) (lf 3506533))) (node (node (node (lf 565253) (lf 14362402902) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 129206509461699) (lf 9445818464107209818288)) (node (node (lf 150634569564179) (lf 100066832859176) (lf 150634569564179) (lf 150634569564179)) (lf 1499191) (lf 118761685827734) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 126457259802696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557187765) (lf 1153045214430625952) (lf 3309885)) (node (lf 1351717) (lf 13356277955) (lf 9150666052578913616040) (lf 3375481))) (node (node (node (lf 79790579942186610048679940) (lf 2080903) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992677) (lf 1695823) (lf 1693423836756508728)) (node (node (lf 117108257235091) (lf 117659824472116) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136309) (lf 48933972287513) (lf 3326221)) (node (node (lf 12684894365) (lf 125358687682646) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 1612349146718330918) (lf 3260743)) (node (lf 8412526040113556504708) (lf 125907571876035) (lf 139104396091627) (lf 1187973))) (node (node (node (lf 1286277) (lf 14228267092) (lf 1286277) (lf 1286277)) (lf 12819226791) (lf 53331750395977) (lf 140754603065534)) (node (node (lf 84023517438318590189256710) (lf 126456051843126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288719541) (lf 123709622493385) (lf 3490077)) (node (node (lf 12819095707) (lf 131956697071716) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 62129454243881) (lf 3359063)) (node (lf 127004935774371) (lf 113812943986883) (lf 1957999) (lf 15301640197)))) (node (node (node (node (lf 1597573) (lf 12080701492) (lf 1597573) (lf 1597573)) (lf 128104984289447) (lf 119311039013063) (lf 62129856946257)) (node (node (lf 927837191354318982) (lf 100065759117336) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855234388183685070992) (lf 186922882998292) (lf 141304224686305)) (node (node (lf 84628054252196339615170568) (lf 117660629778496) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103916399583387) (lf 794655) (lf 3391797)) (node (lf 123708011454617) (lf 106115691323553) (lf 136904835915977) (lf 3424615))) (node (node (node (lf 1613957) (lf 15301927012) (lf 1613957) (lf 1613957)) (lf 1417261) (lf 7315529805) (lf 2040037)) (node (node (lf 84672462880915) (lf 123156577386536) (lf 84672462880915) (lf 84672462880915)) (lf 1396146674501730326) (lf 53332287348821) (lf 3514795)) (node (node (lf 102814874558611) (lf 16913072200) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665325) (lf 59930162274341) (lf 3309887)) (node (lf 55528894275619) (lf 1613893) (lf 131407411765419) (lf 3473785))) (node (node (node (lf 7379382255801213173892) (lf 11275477032) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 7449731143) (lf 17249018073)) (node (node (lf 117110136316053) (lf 15704948788) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136297) (lf 66526963769369) (lf 3260687)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1432179319744348190) (lf 130857454854342) (lf 3424585)) (node (lf 30239724216359) (lf 125908377215173) (lf 130307900350669) (lf 12080685108))) (node (node (node (lf 1679517) (lf 15033573472) (lf 1679517) (lf 1679517)) (lf 35737416622121) (lf 101553901283135817486237712) (lf 17114710206)) (node (node (lf 100615985504407) (lf 16912924726) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719529) (lf 136904298930377) (lf 3277089)) (node (node (lf 35736342749209) (lf 15705358438) (lf 35736342749209) (lf 35736342749209)) (lf 140200551833759) (lf 66528037642341) (lf 3539287)) (node (lf 127005875298467) (lf 127007486189767) (lf 132507192090855) (lf 1916933)))) (node (node (node (node (lf 1335443) (lf 1523847) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 8560262142083443769540) (lf 111225898279995991999184976)) (node (node (lf 401425) (lf 123155503644696) (lf 401425) (lf 401425)) (lf 33538661720085) (lf 121510330671253) (lf 141303419248833)) (node (node (lf 119307280507029) (lf 15705047104) (lf 119307280507029) (lf 119307280507029)) (lf 855787295844155546) (lf 1843297) (lf 3359031)) (node (lf 8265006124671624741008) (lf 7121298999747529801888) (lf 128108474212521) (lf 3342701))) (node (node (node (lf 319495) (lf 1917063) (lf 319495) (lf 319495)) (lf 4094009381) (lf 13758980293) (lf 2072789)) (node (node (lf 29139004465171) (lf 136350717116456) (lf 29139004465171) (lf 29139004465171)) (lf 104465954168982) (lf 66526963769431) (lf 3211529)) (node (node (lf 2214830101) (lf 125358553464916) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 1603338648727093284) (lf 3408193)) (node (lf 55528894341157) (lf 55530505150531) (lf 129758144315562) (lf 3219847))) (node (node (node (lf 630801) (lf 12215001142) (lf 630801) (lf 630801)) (lf 7449600047) (lf 13893198023) (lf 17249050845)) (node (node (lf 30238247673875) (lf 17047126068) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023605) (lf 136903762043093) (lf 3162391)) (node (node (lf 270367) (lf 126458870415456) (lf 270367) (lf 270367)) (lf 140200686117051) (lf 130857387475110) (lf 3211601)) (node (lf 56628003266595) (lf 47834058006599) (lf 139104396091621) (lf 1523845))) (node (node (node (lf 385041) (lf 15436226662) (lf 385041) (lf 385041)) (lf 62125695672361) (lf 132506252353743) (lf 70926620958785)) (node (node (lf 118209782145171) (lf 14228602964) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297241) (lf 9150593986187708924056) (lf 3178789)) (node (node (lf 53328528777241) (lf 17047535718) (lf 53328528777241) (lf 53328528777241)) (lf 1581121) (lf 66527500738601) (lf 3440993)) (node (lf 8486322024707295297670) (lf 127008023109831) (lf 140203907735783) (lf 16644087928)))) (node (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 141303419347177)) (node (node (lf 1450129) (lf 136349643374616) (lf 1450129) (lf 1450129)) (lf 1387139475112755220) (lf 1540279456911376406) (lf 3187075)) (node (node (lf 101715094462601) (lf 17047224384) (lf 101715094462601) (lf 101715094462601)) (lf 35738221977645) (lf 141302345441489) (lf 3506487)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 136904835670185) (lf 3441009))) (node (node (node (lf 1368199) (lf 16644104312) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 15906513101) (lf 1745077)) (node (node (lf 46732801155093) (lf 12483723316) (lf 46732801155093) (lf 46732801155093)) (lf 1515577) (lf 53332287332425) (lf 3195149)) (node (node (lf 10537361557) (lf 136353669906516) (lf 10537361557) (lf 10537361557)) (lf 139101174472877) (lf 1892455) (lf 3342661)) (node (lf 125905424130211) (lf 55531042054213) (lf 62129722662957) (lf 1089543))) (node (node (node (lf 9887797121271134814212) (lf 12886089792) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 1712209) (lf 16980353213)) (node (node (lf 47832447000599) (lf 116560447045686) (lf 47832447000599) (lf 47832447000599)) (lf 35737953443865) (lf 123709622509721) (lf 3375385)) (node (node (lf 10805829787) (lf 16913268832) (lf 10805829787) (lf 10805829787)) (lf 140200686117039) (lf 57731273498697) (lf 3424597)) (node (lf 88859811084653856798556166) (lf 56630687883331) (lf 9298240007368016167084) (lf 14228168788))) (node (node (node (lf 1433745) (lf 16107315312) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 132506252353737) (lf 141304359002337)) (node (node (lf 7896026202252887867526) (lf 15436562534) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288604825) (lf 139103322218701) (lf 3227943)) (node (node (lf 87046200935750735069642768) (lf 2081002) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356162593) (lf 62129453998121) (lf 3375461)) (node (lf 57727112241189) (lf 44535120453701) (lf 140203773485287) (lf 2080901))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274616839) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826477860678565896) (lf 99135754527527676485877768) (lf 140203773452495)) (node (node (lf 1433759) (lf 2080785) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 48933972254741) (lf 141304358904033)) (node (node (lf 18143619751945) (lf 2080954) (lf 18143619751945) (lf 18143619751945)) (lf 9150449853405299277976) (lf 1135028616360984732) (lf 3162411)) (node (node (lf 106113677893785) (lf 17047683192) (lf 106113677893785) (lf 106113677893785)) (lf 96718788228421268019740704) (lf 136905372803303) (lf 3539301))) (node (node (node (lf 1122437) (lf 15033171975) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 113263389532354) (lf 9445818464106941382832)) (node (node (lf 10134659219) (lf 12483625000) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 118761685827734) (lf 3416479)) (node (node (lf 7969822190145161576584) (lf 15705112648) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557187757) (lf 1153045214162190496) (lf 3211583)) (node (lf 29139809902627) (lf 13624713411) (lf 131407546245323) (lf 3408249))) (node (node (node (lf 79791760533807327459983364) (lf 10200743953) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218149) (lf 5436465223) (lf 1693423836756377656)) (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (lf 35737953558569) (lf 66526426865689) (lf 3162383)) (node (node (lf 12684861589) (lf 126458199326806) (lf 12684861589) (lf 12684861589)) (lf 35738356211759) (lf 1612345848116068390) (lf 3342663)) (node (lf 1368103) (lf 117111747289283) (lf 132507057873101) (lf 10201636888))) (node (node (node (lf 1417349) (lf 14362001425) (lf 1417349) (lf 1417349)) (lf 16040452263) (lf 62128917192781) (lf 17181958334)) (node (node (lf 87421443301523) (lf 15704965174) (lf 87421443301523) (lf 87421443301523)) (lf 101717107974313) (lf 136904298930389) (lf 3178785)) (node (node (lf 12819095703) (lf 136354743648356) (lf 12819095703) (lf 12819095703)) (lf 140200551866543) (lf 66527500755017) (lf 3408215)) (node (lf 100617059377319) (lf 118210990497987) (lf 62129856897103) (lf 15301910628)))) (node (node (node (node (lf 1204359) (lf 12214255623) (lf 1204359) (lf 1204359)) (lf 128105521160359) (lf 128107132035271) (lf 62129856946225)) (node (node (lf 1187857) (lf 12483493912) (lf 1187857) (lf 1187857)) (lf 8855301943827497320592) (lf 1531272257522401300) (lf 141304224686273)) (node (node (lf 84628054252200188107210760) (lf 123158187999296) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015911211163) (lf 712783) (lf 3473717)) (node (lf 7084274890716363292816) (lf 141300197728441) (lf 136904835915945) (lf 3457383))) (node (node (node (lf 1105927) (lf 15435874311) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 7315497029) (lf 2040021)) (node (node (lf 1220629) (lf 125355600674856) (lf 1220629) (lf 1220629)) (lf 105015777091751) (lf 48934106603593) (lf 3547567)) (node (node (lf 102815008776339) (lf 17047289928) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665309) (lf 1603340847951945796) (lf 3326271)) (node (lf 29140078370853) (lf 46734143692867) (lf 130857723322570) (lf 3506553))) (node (node (node (lf 7379454313395251101828) (lf 12080021521) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 909391) (lf 141303956185273)) (node (node (lf 117110136348821) (lf 131953475846196) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136281) (lf 66526426767385) (lf 3293455)) (node (node (lf 1302559) (lf 16913186902) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 130857454854310) (lf 3457353)) (node (lf 56628003282983) (lf 8412670172895966150788) (lf 130307900350637) (lf 12214255621))) (node (node (node (lf 1679533) (lf 15301640209) (lf 1679533) (lf 1679533)) (lf 62125695688745) (lf 114912858317001) (lf 2105473)) (node (node (lf 118208171548823) (lf 17047142454) (lf 118208171548823) (lf 118208171548823)) (lf 106115288719513) (lf 123709622395033) (lf 3359011)) (node (node (lf 53328528793625) (lf 131956831289446) (lf 53328528793625) (lf 53328528793625)) (lf 7084410014100092207262) (lf 62129454227529) (lf 3318163)) (node (lf 127005875364007) (lf 127008023060679) (lf 140203907735787) (lf 1917061)))) (node (node (node (node (lf 1597587) (lf 12885426183) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 111225898279995991999184944)) (node (node (lf 663569) (lf 125354526933016) (lf 663569) (lf 663569)) (lf 11363464596172608667668) (lf 990910679573102740) (lf 9482770504547611443392)) (node (node (lf 88520954929289) (lf 131954281152576) (lf 88520954929289) (lf 88520954929289)) (lf 103366643761306) (lf 6510223393) (lf 3408183)) (node (lf 1335331) (lf 9445602264933595545776) (lf 136905372803273) (lf 3285391))) (node (node (node (lf 581639) (lf 16107044871) (lf 581639) (lf 581639)) (lf 7315234853) (lf 14832738507) (lf 2072757)) (node (node (lf 46731190509587) (lf 16912810024) (lf 46731190509587) (lf 46731190509587)) (lf 101167352037526) (lf 66526426882121) (lf 3227913)) (node (node (lf 4093878293) (lf 126458065109076) (lf 4093878293) (lf 4093878293)) (lf 106115557138605) (lf 15906709733) (lf 3440961)) (node (lf 88253503491431971867082756) (lf 55531042021443) (lf 130857655943338) (lf 3416479))) (node (node (node (lf 368645) (lf 1523729) (lf 368645) (lf 368645)) (lf 11879702699) (lf 16040714443) (lf 17249050813)) (node (node (lf 47830433718291) (lf 12483739702) (lf 47830433718291) (lf 47830433718291)) (lf 31339638497305) (lf 119311441764505) (lf 3211543)) (node (node (lf 4228112407) (lf 15705309280) (lf 4228112407) (lf 4228112407)) (lf 106115691372719) (lf 1908841) (lf 3342673)) (node (lf 56628540137507) (lf 56630151028807) (lf 139104396091597) (lf 12885991488))) (node (node (node (lf 647185) (lf 1916945) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 123709085556937) (lf 70926084087873)) (node (node (lf 118209782210711) (lf 14362820694) (lf 118209782210711) (lf 118209782210711)) (lf 106115288703145) (lf 123709890928845) (lf 3195173)) (node (node (lf 53330676293661) (lf 16108044400) (lf 53330676293661) (lf 53330676293661)) (lf 35738356260913) (lf 57731139051561) (lf 3473761)) (node (lf 1384489) (lf 8486430125394151096454) (lf 132507192058031) (lf 2064389)))) (node (node (node (node (lf 73733) (lf 14227767303) (lf 73733) (lf 73733)) (lf 1400875) (lf 8560262142083443753096) (lf 9445818464107210014928)) (node (node (lf 1712273) (lf 16912678936) (lf 1712273) (lf 1712273)) (lf 1387141674136010772) (lf 119311441649815) (lf 3195139)) (node (node (lf 6789122479188201341064) (lf 116561655005256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738221977629) (lf 1153045214430691536) (lf 3522871)) (node (lf 11476967587) (lf 9445602263833815416992) (lf 9150666052579048063176) (lf 3457393))) (node (node (node (lf 1630343) (lf 2064391) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 14832738501) (lf 1135043460841767092)) (node (node (lf 46732801187861) (lf 105565196386356) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558581) (lf 66526963769429) (lf 3244301)) (node (node (lf 12684861595) (lf 16913170516) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 57731273252903) (lf 3162439)) (node (lf 99517413531813) (lf 55531042086981) (lf 1639371844329504812) (lf 1106053))) (node (node (node (lf 1286289) (lf 13422362641) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 53331750412361) (lf 1153060608667254972)) (node (node (lf 30238650327059) (lf 117659958689846) (lf 30238650327059) (lf 30238650327059)) (lf 66524816023593) (lf 136903762043081) (lf 3408153)) (node (node (lf 10805829783) (lf 17047486560) (lf 10805829783) (lf 10805829783)) (lf 140200686117023) (lf 57731273498665) (lf 3473749)) (node (lf 88859811120685952419553286) (lf 56630687948871) (lf 8855504637150434525356) (lf 14362386518))) (node (node (node (lf 1695889) (lf 16643981329) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 8265082710607389065360) (lf 141304359002305)) (node (node (lf 7896026205551422750854) (lf 1917114) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184537) (lf 139103322218653) (lf 3309863)) (node (node (lf 106113677910173) (lf 136355548954736) (lf 106113677910173) (lf 106113677910173)) (lf 35738221944865) (lf 66527500509225) (lf 3391845)) (node (lf 57727649128487) (lf 44535120437257) (lf 131407411994831) (lf 1187847))))) (node (node (node (node (node (lf 1204357) (lf 11275395112) (lf 1204357) (lf 1204357)) (lf 101716168335525) (lf 99135754527527676485861384) (lf 140203773452463)) (node (node (lf 1695903) (lf 2080913) (lf 1695903) (lf 1695903)) (lf 132504104607913) (lf 186922882998340) (lf 141304358904001)) (node (node (lf 48930482233365) (lf 109964048269376) (lf 48930482233365) (lf 48930482233365)) (lf 105016045559979) (lf 794711) (lf 3309867)) (node (node (lf 123705863938201) (lf 2081020) (lf 123705863938201) (lf 123705863938201)) (lf 96718788228420168508112928) (lf 132506789404873) (lf 3359079))) (node (node (node (lf 1220741) (lf 15033491552) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 1679437) (lf 9445818463007429755056)) (node (node (lf 10403094675) (lf 105564391079976) (lf 10403094675) (lf 10403094675)) (lf 1396149973103861798) (lf 14430027926) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 131954818023496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557187741) (lf 9445746396616225063072) (lf 3244351)) (node (lf 55528088969251) (lf 13624729795) (lf 131407546245291) (lf 3424633))) (node (node (node (lf 79791760605864921497911300) (lf 10201735192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906349229) (lf 663631) (lf 1693419987324829752)) (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558553) (lf 66526963769417) (lf 3211535)) (node (node (lf 14832345237) (lf 15705227350) (lf 14832345237) (lf 14832345237)) (lf 35738356211743) (lf 13208364209916567142438) (lf 3375433)) (node (lf 30239321546787) (lf 125907840311491) (lf 132507057873069) (lf 11275378728))) (node (node (node (lf 1679493) (lf 14362484822) (lf 1679493) (lf 1679493)) (lf 16040583343) (lf 62128917192777) (lf 140754603065534)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974297) (lf 123709622493337) (lf 3211553)) (node (node (lf 855771900802187414) (lf 16913301604) (lf 855771900802187414) (lf 855771900802187414)) (lf 140200551866527) (lf 66527500754985) (lf 3473751)) (node (lf 127005338443943) (lf 127007083520195) (lf 62129856897071) (lf 15435874309)))) (node (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (lf 128105521160357) (lf 114912455614601) (lf 62129856716849)) (node (node (lf 139273) (lf 105563317338136) (lf 139273) (lf 139273)) (lf 1482805) (lf 186922681532436) (lf 141304224555201)) (node (node (lf 84628054252200188107194376) (lf 125357211287616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 104466222637226) (lf 712735) (lf 3506485)) (node (lf 8264866511433774596240) (lf 141300197728417) (lf 128108608430249) (lf 3195245))) (node (node (node (lf 73735) (lf 15436144742) (lf 73735) (lf 73735)) (lf 4094042157) (lf 1495254455284244548) (lf 2039989)) (node (node (lf 29138736029715) (lf 126455112319016) (lf 29138736029715) (lf 29138736029715)) (lf 105015642742935) (lf 66526426882133) (lf 3383707)) (node (node (lf 86871888846994) (lf 117661971955796) (lf 86871888846994) (lf 86871888846994)) (lf 139100906021045) (lf 1603340847951945764) (lf 3350935)) (node (lf 55528357437477) (lf 55530236715075) (lf 130857723322538) (lf 3539321))) (node (node (node (lf 237585) (lf 12080783412) (lf 237585) (lf 237585)) (lf 4228243495) (lf 14027448523) (lf 1153058409375531192)) (node (node (lf 7822230220957683957892) (lf 136351522422836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953542185) (lf 123709622509781) (lf 3326223)) (node (node (lf 2214846487) (lf 17047404630) (lf 2214846487) (lf 2214846487)) (lf 106115691405487) (lf 1071984270166769830) (lf 3440973)) (node (lf 56628540153895) (lf 1630279) (lf 139104127639757) (lf 12214902838))) (node (node (node (lf 918828892453732484) (lf 15302008932) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446959) (lf 123709085573321) (lf 70926621089889)) (node (node (lf 118209782161559) (lf 12886425664) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 136904298930329) (lf 3391779)) (node (node (lf 53330676293663) (lf 136354877866086) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588751483038) (lf 62129454227497) (lf 3342687)) (node (lf 6715398561535624495238) (lf 118211393151171) (lf 132507192090831) (lf 16107217008)))) (node (node (node (node (lf 1597603) (lf 12886007872) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 111225898279995991730552880)) (node (node (lf 1187977) (lf 126454038577176) (lf 1187977) (lf 1187977)) (lf 1387141674337476644) (lf 1761367) (lf 9482761497348356702400)) (node (node (lf 101715631349911) (lf 136352327729216) (lf 101715631349911) (lf 101715631349911)) (lf 104466155389082) (lf 12987084341976047943712) (lf 3424567)) (node (lf 2617548835) (lf 9445602264933595545760) (lf 136905372803241) (lf 3342703))) (node (node (node (lf 1122439) (lf 16107233392) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 15906480331) (lf 1876181)) (node (node (lf 46732801122323) (lf 17047027752) (lf 46732801122323) (lf 46732801122323)) (lf 855785096552431766) (lf 48934106505241) (lf 3260681)) (node (node (lf 1279055281669775380) (lf 15705210964) (lf 1279055281669775380) (lf 1279055281669775380)) (lf 106115557138589) (lf 15906676901) (lf 3522881)) (node (lf 88255274378863047984037892) (lf 46734412161093) (lf 1941613) (lf 3383707))) (node (node (node (lf 368669) (lf 1523857) (lf 368669) (lf 368669)) (lf 11879702695) (lf 16040714439) (lf 141304224522429)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 66524279119913) (lf 123709622509769) (lf 3227927)) (node (node (lf 253975) (lf 131956428636256) (lf 253975) (lf 253975)) (lf 106115691372703) (lf 62129454243941) (lf 3375445)) (node (lf 56628540203047) (lf 56630687899719) (lf 139104396091565) (lf 13422862408))) (node (node (node (lf 9961593105864873607174) (lf 1917073) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446953) (lf 132505178579145) (lf 141304359002361)) (node (node (lf 6715326495144419672198) (lf 15033909344) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973658265) (lf 139103322218709) (lf 3227941)) (node (node (lf 53330676293657) (lf 16644915320) (lf 53330676293657) (lf 53330676293657)) (lf 35738356260897) (lf 66528037642313) (lf 3490145)) (node (lf 26940786663461) (lf 8486466157489704943750) (lf 140203907735759) (lf 2064517)))) (node (node (node (node (lf 172037) (lf 14228185172) (lf 172037) (lf 172037)) (lf 163830319906859) (lf 129206509478091) (lf 9445818464107210014896)) (node (node (lf 1204243) (lf 17046896664) (lf 1204243) (lf 1204243)) (lf 12148056213) (lf 14497276102) (lf 3219847)) (node (node (lf 7969714099905612644488) (lf 123158724870216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1423172670715166748) (lf 1013430876934635680) (lf 3178813)) (node (lf 11476983971) (lf 1597507) (lf 9150666052579048063144) (lf 3482023))) (node (node (node (lf 1122313) (lf 2064519) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 15906611405) (lf 2039929)) (node (node (lf 86321931657363) (lf 109963242962996) (lf 86321931657363) (lf 86321931657363)) (lf 31339772813353) (lf 53332287332377) (lf 3260685)) (node (node (lf 14832345243) (lf 17047388244) (lf 14832345243) (lf 14832345243)) (lf 9298010295745849426076) (lf 61029808136231) (lf 3211591)) (node (lf 125906229469349) (lf 97926090784102505085681668) (lf 1639370194458083372) (lf 1187845))) (node (node (node (lf 1417361) (lf 13422960712) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 62127843434569) (lf 141304358887615)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023577) (lf 119311441666201) (lf 3490073)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 66528037642343) (lf 3490133)) (node (lf 96218610196643) (lf 98530627489893313900199942) (lf 9298226494919463764140) (lf 15033171973))) (node (node (node (lf 1302663) (lf 16644186232) (lf 1302663) (lf 1302663)) (lf 132504104607919) (lf 8855446076609906966672) (lf 141304358969585)) (node (node (lf 1253401) (lf 16107651184) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 1135030266232471756) (lf 3408169)) (node (node (lf 106113677910169) (lf 16913399920) (lf 106113677910169) (lf 106113677910169)) (lf 96718788228421268288241712) (lf 136904835916005) (lf 3424613)) (node (lf 89464347826477860678582308) (lf 99135754527527676485877828) (lf 131407411994799) (lf 1105937))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abc3234a2b8c8228a624487a4944f19cc3224a258fbe1902511c3430cc928860ef82168e9b1e7c3a649ef8042007c4f78644943f07141534a1d93ce1e924d3c0d1134d12264f384889437071415a4a1988f617ac30e4a178f6e1d8a507ca0f0fc528561ac86648e531b2c3ca87288d9f0f5c2a046a380ee1a8c3674a138eb21ed43b84a1188ce101a381c6ad0e05283e01180210a6517562ea862693ff17544ff42e386b20b8a506c34d0565282e0f4854c94130d8c1884a078efa1bfa502c6050cc1280e1f6854a9403098c045471f8e3e0c7a385c7b50e151df63da877c93ff175c03749fd8f5a1b7e3bc86de8f4f0fb425247318e261edc39846a78d4e1e9a4fdc7a70f521cd24fcc32906211c063d586950a851aa6354870093ef008c00f848c93530d4c4d442e385c60aca4fac2010c8e275e4eb870093e71ab438849f1867601ba4f7c7a50ebf1ed4385829a8d571aac3af49ed891a1e063c0879f0eb927ae14d875f0ef21c3a4f4c74913cf1ed43ac470d93821c324f2c4cf0941278e2a089e18f0e1e8a4efc7df0c8d27763d387a90f35276e1ea854093b31d344ebc79f0f551bee3d086fa93ab0f74226854093a70fb42a849d18d921d063d08740939f0b8c4e149cd8be618924e5c6af0e15270e19c839c8f0f1edc3c349bf877614ca4d3c4d30941266e22b899a934b181c22b808a934308942da499b84ce022a4c9c67f0cc10c1e1838954928317dc455c6790cc11f7e3be86af8f6a1e92352c0e101be16a234fc7190d2b1e7c3c645a983aa075c184c9a500090c1e4ad86951262257418489a7060e25042d4863112a10c1e2d58223044a088443588270fc21a6404584530846129c00c866b0cc203a41a9841f014a02a418381930ca6052c037469986ce19aa34ac63312b516a618489a70b520c1c4d045a98906125c4ad8309134e16ac2d48223044a21ac41387e10d3219744e586770cf218d44cd890d12b226244ab89c30d2a23143d187a506860c341b38363076a0b4c35786a5011626fc46f87130e16110c229801905521a7c068852b015602b414d46998906125c4ad8309134e16ac1118225044221ac41387e110d220943ef8435115601bc09889cd06860d4c1b38363121a022c4df88df0886114c00c8661013e19dc33c89591312255c164848713260ed41de87a30d3e1abc2dd871300b60a9c35c81c50d36154c34c895303aa00124e6c309134e26862d5866a91570c244d385ab12ba19843ac86a50f4a1d5c3578787115619dc4ac469592b626844e6890d0d2a255c33c895c939b26844ad89cb8cfa25724e4c3510621268618489a70b5616a44ad865d060e198c4ae469592b60c24304837313860c341a189a7044a209c3f086350c5223144ac869505a6264c1b383630f461e944df88df0d5e1a9400c87130eb20aa44d0848c93870c244d385ab12b618a4335869493831aa43c049bd81b60aa24dcc3bb095a121a34fc94110d220943ef8959131215ac16486470f461e9435786a50e261df415482a70a5e037c07081c5032e00142a9869d0d3e254a4d3c95d12b60c244e1830d134e270433149a7934e0c244e189b9044a088443588270fc2178c2d389bd0bda17ec32e8129025a05844a986310c52266c037801913161e8c35787870a820f3c1d484a7078227244a049a78612270c18689a693930f5c48f49c3904e21ac4dc895d1386256a4e3c4a9093e26224e1c31106ce26f433089c18ca216b24dcc95b12ba0c2418386550cc91a7e34f81d7134526ce00281b313650c261848315104e21ac4ae89c1137a16bc3f089b8938325741848367062d26e64ad83330b9d0cbe2d785b5048e10dc0374309865e04f443587e113720c22197c86b0fc22704095830f065e256c2e785ae9383270c4ac87e1104e25744ad89c700320c3c1a1832f06c60d4c2d788df121a16dc2e185c90592255c4a886710ad626543d187a50d5e1a94389877d054e270429749c7938e0c3c19789bf0b69271e4ae8367061d270e314895a937f21ac413842301160d944ae432f82c621ac4138267011618044ae430992b625742d9886b104e1f8418c8309027a0ca4198832f121a01bc4628421083e26fc09680190b5e178c2f685fb12ae254c4e18959138b19dc33249c38ce20b4c2af86430f461e9435786a50f0e1c2c2a18297138307140d181a0937f257443588270116180c2d749bd8c06180404546c78d8e26ee02d86bb8d3e1aea4dcc5cf12b526de34c8004936b00144d9c05b0d321ec435c49b1854e26be3d189ad8f6e1c4a4d5c56b0a5d173e2e885cf00dd26a61918310933718d4462862912b219f44cd82d31219269e3298664934b01dc34e87b30d8d268e36380769343034405680aa915719f433d86790cee255c48689931282266c15d82c905ba0b7c46f88ab112603bc15a81c503d2254c2af84a7079e15124cdc67b0cda19e44ab899d12a619dc33e890d1326266c4a0499f81de128a4cec55f0c85266e33686430c8a15dc254891f13330fb424f499783d215424cac56b0c85264e4c982d30c6a23124c9c66d092e18cc4c486449323157c32048d785a6235a4c7c98d11ae0b4c45c498d85860b2445e498b92da25944b7855712f925b64b6895f0abe258a4b6c5590ad625b24c4c989131624bc2598930931712f42578940931324ec4a584ab12b1) (ReplayFast.packedGroup 6 0x1ec438246d38f621b4a365c7b50d95028e3da80a28d871edc36146d18e721b8209bc779026d1b363bc876883331e7c0cc442f8e9e10ba0ccc6f103311b2e37781988d871bb40cc41378dc604da051c6d1014501de36680768d7f1b2c03b405b8d86016a35ec6bd00b51a8635f805a800b1a840024a418ab62902352c0310d4916a601985a894f30b6453c4a818cde2a0251ac09b14692b061768ac094db15745434a498cf229b24f7c2bb1491269616189ee88d700f44d240e38062038a0bcc09102f105ee048817a836b00840da41b7804206da0edc03303b5076601981d883bb00cc0ee43df806a0f7a1f0c03507c10efe01183be88d302542344045803a0112021c01d008508ee04a846a808f0074023419d8476067257bc09b15ed299633c8a64947b163451e4a39805628e2240c09d09010fde01e83f687eb00f41fa404d806e013223ec09d08f911fe04e847e819f009c067428b81360a2a144c09b0511063604c818c832702640c9404b806e012a0c7c099031d266e01e899a81ef00e407b40f9807203e207dc03901f507be01d81ee81fb00e407e428d81360a320c8c099032107ce01d81f283e300ec0f843cd80560f320e1c0290385070601481c095a7026456940a7804e029a51fc02b147d136626c849e95ef08e41464af580da0d02579c04902492bc61f9855295df06141ce4aed8092049a575c4790a452ba62e285c700dd2b9e110830e8d8b1b1403b4ae584a6094415346c180b61db436047098c3e10ec31246bb83120e6234ec69d000909e613c805b0d761c22571c24b04920a9a570c223061d2b7e2f1861495bb0c6418740a7814e04ec067419d833a070a56dc19f061d2b660ea85428e5317942f380770e520d2256bc5e30cd52b56112830e95a7056c09c818e93fb27f4086464f8b36193a568c4230751176e18b830f027a0cba2ecc5d900da176a39ec7b10e792b3e0f482b0959b07ac15c4acb81b612dc24d4ac98c8a2b1e4e5829689fb13ec27e806e87130e341c482b0958b15643218ac393c21512560c35701d60aca3acc7b50eb2121a500c03b14012afe2fc83650cc52af625d8a608e230a6438887390ec2122a503ca0704012aee28387e09573141c4aa46c58f621b1255bc70d052d2ad62f9887a938719f415d89c31486214a559c4870f0214ca558c363057127a62ab83bb07fe27a42434aaf8cee1982556c2770c311ea62ab852c8eb71ea43ad4aab8bf619823bfc7a90efd1d2e3d4874a8e3b13444cc45058e721c72280c84701de214a267c0a90621124604e809900ba01842488aa70a0214142678886955319e42f9866094e71a543b34a7194e229cc4414a71910629c44434aa78c66220a551c63111052a86266864894e719e44434a3794ce19223cec79f0f39287623383fe939f15dc260878d8c82146650e848689cb0ca442b44cf8cf61492248c05d00c21244289851909ca219c51b84cf10fe141428c84cf10c6135c42f84db108e273c55184a90ae20eec357c4870a8f1abc3ac44e58922018402e854710fe139431485048a8f124428c805d00c2221c55088630a0a29cc2a3876390a61994389c36310ad151e443850f0a1a12a44e186450f4a1eac3d187b50f3e1edc3ac878d0e261d8c24584870a8e21cc54c86608a8f270c5538aa90686199c2f18aab09320a942a34aab89521ff404687bf09360f5c1ed885f09da211c05885a905552aa615487fd011a1efc24c80db108e13b442f83ad0d4a1512553ca6d0abe21ea552c2a90d4a0a9a4e1c2bb1492270c4274aa38c6221ba54cc5fb10ed1b26364807694e72a6442d867114e52a8624884f711052a7e1eb849a939f0b7c16682d910b6214c4e7884e953b02b4068811c953717cc334c3590cd1124602e80610922140254cca970cc929b604e809b0aaa29b254bc35310ad2a5616c8644952719f450a4a91855226bc3224a8f8f5a145c3bbc7790eed2a362838866951719e44414a898b1a212a521c09b013219f45214a87836214ba542c4bd0c812a0e2c2862493a3274403b44dd813a025c1f6858b09ba106a540c4bd132129fe05d829a94fb073c2a147178f521c5a3c5c7a90f1529ee14d84850a6529e62628a778176291432349c38136026415d82c91386216a53ac0ef0249273e04d8099139d1c6e3b487790e3529ce43d8a7194ca21da537c099012e0aec16f8125108d29b631286270be6174c439855910dd29ae522864494d309dc1014a67942e1e8a532c09d013617b42e1862294c709dc30a4a618776121a51ec09b012e0bc451e4a25944a14ba39bc7df0a5d1ab6356873694230eec5084a5f88ce184a52ec67508ce186252dc5590c8129661dc852c94af073c2a24a558e261edc36d4a5382ae0c2234ec7b30d391b1e363807694a308cc11683869493026c04c82d30586292442d4a4f817612324e6c09d013619e44e646b98d72016a526c3530731292e05d848a936f15c41dd852c8d371a6c4db4a499486214a522ca450f59291e2b5887a948b1aac2454a4386b20e6a520c3bb0a5a1e042434a3f874a10cc1e64a3d83d208624f8c33d13e128ee17582b08bbf10fc03784fd0bbd28e621e83cc946f026404e886710d613642924a3580be018404e85df0c4d28ce250840b094d28c60ae8165073111c62fb84710c4928be17d818b024928b61f5854a8d5f)) (q (ReplayFast.packedGroup 6 0x2fae295848694a71fb43ea87cf057a12bc32287a3142e26b43d5879d0f4a1df43e087bb0056009400580090036001c4db852d176e1db41da858f083a106422d83cf16fa126c22680df14a52f465e887a097d3009c01280070246049c0ae80fc97cf00ac01384948eaf250455f808b06f30d9c33241fb801600240038bdd0f2a1f3c14787ed01fe0c0c3ea82bd004a00a45f287db0176131453c8a6b091615543ab8761135a27cc14c829b06f20a9c0e281fb042e1f1a5f2c00b0012001c5f1c6330f412f86228808a97bf1e944f38b04938b0d0c4e287fa97bb001c004800b17b718a43d047ed8fda1fea52ac10b14aa0aaa5c5c4ef17152f660d88575137d2f5e17d8b6897ab299c24d4721863e1a86350872097a715ac31887e497a3001c0058009179f18cc3da4b8b85fa2da6013802516d11fb63f68b8b0cd52e364d682aa8fdb1fb40058009000e0d74332867d0f411fb65c686030fd91c060e782cb0e02201a5d7c02b004a002c00480070aaa15845d74bcd86a62f2e194830e97930d0c3354a9585b22a525e3c4af09152f1633d8660978709bc5728616978310a42434bbf977a0e04099848a977b04d42454bbb89be12825dcc7ad0eee1eac3ce861706f6145a5dbc26f15ca18525dac60701152ece0f28355056d2ec60d9831b052d040e0b480d1004e00942548103023e1f125d7c4170ed92eb60c58524975717ac5974ba98012001c00587a0974f062c1cd4ba588f610725d1c57303621cde39b86429743009c012818102ca04725cfcb910f6d2e760b4811c973717e42fb808a973301940128029042e086c12b828c972f2a4c3fd4b95836226fa5c9c27703fd2e460138025166d2e3e2e185ac95670eec0d88ab2971b022c30087ec97170d4c3e94b89966a06cc0d580bd136b0ef41da89b495972aec3ee4a738b9a172c0374747893629cc2a244b787ae12dc0208acb0e8e10125c3c3db07ba0c225c2c4b1149d2e0e23d841a970312c45254b7f862208f418b4b7d8c2627743214b7b84ee15e430b4b7985522dc41a386c496ef0d8c1874b75860e23da3cfc86b001e00343cf49b3835626ca5b9c6890cc92dc6154824f05552dbe0f482f1042d02be057829896db15cc3214b6b801e004401c4b698316049a5b3c5eb0a992d9623c8526952b131405d8a951397272c14c4b638ad622b2583c2ed160d2d860c5852096bf00bc0198829036208025aec0950126185a5adc099013a12442914b59963a06c44364b578316139c27b852096170ef42dc8b0a96ab135c4cc4b5385b605dc1c24b518b7216ec5a7c6b50d792d360a985169697119421686129693028407146bf8d7e05ea415c09510551d1e50b8746968f0f3c1d446eb82f21afe35f86ea93f300d401789f910312d16218847c96870edc2034b41909e0034008800f0ed12cfe2ae8532967b003c3974b3b801e1e5259cc4cb152926964d287cc966f03bc0914b35816e122a599c3bd0d8d2cc61dd8402965f161c5014b2d87761e32595c0b901621ae41d8869c96531b14364800507621ae2593c19f044d2c9605e80b70d721af434d81c98d6a0724591c04504012c8607784df0f4d2c7e0f583f3161d2c76047809304092c6e126825103fd2c6625e86450f4a279c36286c90d720ec458bc005162b02dc53543b18762121a589c3bb0a6109b630a861304da20aa588c0bd05312c3e008800d00752c362dc84650c252c2e0d88530961317ac2a549eb817627ac5824b0781de0482582c4bf14952c0e2de805b0f252c06438882d0d8d2bfe26a8afd81de128257dc1cd03920c2257cc27706fd2bde07782b293f3119c20248a7877a121a451c5071185210e283892e907f20fc16e82d3114120fe45382d7117920ee41d82cb05ae22e241dc8a10586228a41bc95d1067141c4a7482f844a176a415c46508c21b1a413c9690ae622da411c26104ca068240fcae90b59128e01e80390945206e2b7857912c9013604b804c902f08e42d748138f3e12cc3db480f918a230c25988ce901700f401d8552900f15e432148038d72053c36247ff82ee0b6c1c347318e620dfa3fbc1af0a5d00663f780188f6f1f743db47b58fb61ed23d9c7d50f651ec63e787b08f431fdc3d0479f8fc21e7a3cac7f30f291e3e3fd878e8ef31fb43bc476d8fae1db23b4c7cb0ed11d3e3e2874e8e871fa43a147398fca1ce2397c7c70e5d1cb63e9872c8f7b0d344fc408b8f86022a382c7c10e0900de0128036805b1eec01646f780361bda0cec02903391ee612a8af6809b0094026404b804a012a022c08f0089010e0478042808f023c0234045805e0112021c02f0085011e017804681171ef404540118022022a007c00f01150036006808a803320dc00c47b7904600623dac81f00311ece40b80188f63203c00c47a1907e00623cfc82700311e5641d80188f1f210c00c4779906600623b6c81b00311da640580188e9f200c00c4743905e006239cc82b00311cbe40380188e5b204c00c47058ffe0062040c081003101fe03f8018807b00f400c403b8076006201bc037003100b601680188def1ee400c40838106006201cc0390031016e397805a8deb1cbc39640778eda01da35fc7950d7d1a863ca86a08de31e543a146b78f2a1ada002c7a100091bbe3d086f68daf1e8436b46b58f421ad2376c7b30f1d1b8e3d986f48dc3) (q (ReplayFast.packedGroup 6 0xac406880ef038a1f741eb874681170aec5cd87f302060d641598b8b02060aec1ac82b105661a0c0048007001618bc3b480630e9e0b543e381e51026082c1cd815d01f2063c04584d908ae199a0c8c4ef0321204e15d86650cfe204a5c5cb8b01de2b2a5b7c103004a00a42c68b6e9737002c00480070fda2e6a1c1c103004e00941a182af173a0e0a5d0c1e9159e09641084b9b8faa0b4c23ec47d0f952e5e0058009000e26e212cc25905192aee17680ef1419294e257864494470da41b5808a938b040c0058009000e19c45cb87b2831b063429248138d062e623e7c66b0ff51f0e0f882b88eaf040c15882b901de0c12378c6870cd11b8e254800b0012001c3ee881309722f5c3e246d5849e1b5236cc197052d1b56124837e8477145c223823a8d6f18441c341078f821eec00d85450a86112c4d189bb077a121c083848e8207040c3e5865780160024003847d8c6a1e82200c27707a7119c30b41ad863606b414b425b86360a5c0fdc22d06fd045e18c83108207040c3ee81171575040e3e987cf0016002400381fb0f8a1004270879509521fb43ea81170fc219cc08180ed04b61f6c15e86450f4a279c26f87d7010a0a3c032806307a6058c24383bb0fca1fec332866b08fa19541a0447d80ca002418782290c620fd62f6869687a7040c1e983670ff50f4e0818085051e1fb4032806300120c5c188822906320d043fd86650fda07ec3e28117020603b412d87db0faa1f3c15e800b0012001c20084e10f2a12a43f086730c8a1e943858b110f5e1ab43d189ad0f561a543ce808700ce137c23e87d7029a19ac33c81670bc617ec00c81690e860fd45d78467070e2b645e183d2880307ec3e2810307c303b4250425b89aa1282081c1030ff507f62c4854c8207045c3f087ed0faa040c33686750cc22e6c3f7410397521fb408b80630322040c18c825b03fa18a43f941fd8fda1f5418e831b03f61f1431987db092e045c3f087cf057a0a3c01380250c7e12f432287a3135a0aa415380d1023e047426f83010fae07d40fe4261969e010a0fec4bd0c8a1eac3a687a513ce2c5428587c10f76006c07186d50db226ec35b86f108c60edc1d880430d3a10040ea844907c1040e3e78ba90fda045c03181910fc207ec3e287d5057a1eec00580090036001c0818343068a0d1c4e2825b0cca19ac3ca86570cf2178c13080190e862f4c4ce87a50f561c2c3ce8695052e2b640fe8be70fb62c441e986150c2e08d441543d3933a1eac34a87c10f76006c13a8b19089215020fec99d0952137c3eb84671771040e08b81fb0f8a1f3c3f687d5057a009c012800b0012001c0fe82a901a2047c25484e10f2a19143d786ad020507f63f0800b0012001c28287af0c521e5432284bd179d040e08b87e10fda1f543e782bd070205bc1bf849703f61f141478027004a002c004800701a2040c08f811d09c2137c26a83010f2a1f5c3ed81f50c8a2c543d287a301c61c2c4d686d5052e0a9c371822d032e07f459681b6822f002c0048007022e1e82130c6051769096e032800b0012001c1a1872d061e09843354117822e1fea0d4c25d0b5d045e0fd87c5000e002c00481a90f6e136c33d86610cca288c13386290f2a096c1e9811701da2f8429243d389b61f0c0138025023e12940c0899a84b71f3c13381fb0f8a001c005800903521edc26d87ed0faa0af4013802502462e84068808b17360aa430280190a0a1d0c33887af133906a65ee8be50fb61f3c28981fb0f8a1fb43ea82bd001600240038795095e096c27687d70ff62fac32387a50f461ebc38589ad0d5a2c441d681a9068a2b8c1e9817b0dce1ba435a8a5287a7002c0048007070a19b433887ef0f421d5c39643ad857a0d1c07082a883531f043dd81a90a1a268a0d4c7ed0faa1f3c15e8be50fb6002c00480070f2a12bc0fd87c504b613b43fd8beb0c8e1e943858b110f46285c3d5874d0fae1f043dd801b14a61ac435a86c507a6126c22380df07fe0edc1d686bd0d3a0c6c0d4829696230c745884a53895e191c3d289e70f82006c529831b13760edc2434beb8fae15942bb87e90fde17cc5f4c6850cc1294e25786470f4a1eac385874d05320a5c05b87c10f76006c5d2869d034a06a40218a52974b0eb424341fd84d2071401280290aaa07f410a87c6968719144fd838094a726ec5e08b4284c3098404586010451096e0058009000e096c3f289b98c621e8212dc28f0fda07ec3e2849717d20c045f2800b0012001c3ca87d50a5218f4529825b0cda19c43f787fb0eae1f4a12dcbe50fb612bc3e787ed0faa0af43e087bb003619143d287ab0f46279c385879d13720a5c14d831b063a02dc24383bd076a1b0435e8707000a096c1dd87d684b726b43e787ed0faa0af40328025001600240038029162e00645d2845b1786087c36181c503aa1fa42c7854d042a096c1464ba5805600940058009000e105420e83cf0b1e1d0c0ea8ac494a7002c004800717a615c43f78b170ed926e63e787ed0faa0af45f287db095e19143d289e714a61fbc58b89b90fad2c5e01580250b322e92529c7cf0fda1f5415e84af0c8a1e940d587a3135a1eac34a879d0efa1f043dd800b0012006c0038a530e8627545f5852d176e0ed45528347162e1b225f5c7a513ce2faa529c7cf0fda1f5415e84af0c8a1e940d589e714a6) (ReplayFast.packedGroup 6 0x150a005c1ab0535002605d8028800f002c004800707060064012801b0016002400389c50f4100965ed87f28037040c0058009000e006c07c87cb004a0ba417387950e9e131431d87b4804b03e43e5801b0952040c013802500160024003862f0c761e543ed84c5095e1f1459b87b681f3006c254800b0012001c07c82bb031a1fcc0c887c50c5a1f6c08281170eda1f845b487d5059e1f1c58b859b173106460c887dd031a1fcc0058009000e12c431687b4832306343f982bb0952002c00480070c5a06443ed874f020a045c16a82d10eda1f843e387b30d22193a0c6c2bb0952040c01380250016002400382d305ae0b643d987c70f8a2cdc37140f9803612a4081800b0012001c07c8bdd0f2a130426284af0eda1f143db80ef031a1e9c3f4418d972e1f940058009000e2f743ca801b01f213143e28103095212bc3db8b9105de1cbc2b981b10c861e943be8295090a2cfa08bc1030016002400384bf09561f143db82f30321041625481030016002400384c3095a2e7c3e240f98016002400380d997c61ed200dc7fb000e002c00481030e5a0d8c00d87e90ef203562fd866a8173058407c408b8ad61922031c42d0e4100ae391831e80530eec4f68bd88037001c0058009020600a400d82e50ed20bc43ca82ef0e9e2f943ed808b017629aa00dc01b022e2b2a00dc00b0012001c5e88b970fca002c00480070e5e1574014808b020600ac00d878313821aac3d586490fe60ba4179876914961d3a015cb970fca1574014808b0206002c00480070dfe1aa43d586490fe60ba417987690e9e02ec14a401b972e1f9408b87dd00160024003872f0aba1fb43ea80290116040c0c6874f005606c40d387cb05d21e5452d87a50f561eb43d789e70d2a1b7c35689d50a1e018c562854309162e5c3f2855d0f821eec00d80b1170e09ac1298203020a0e12031cb970fca069c0d787c10f76006c0e681f913461b1459580628057002c0038009031a1d3c5cb87e5022e1f74397855d0fda1f5429d80290116040c3e087bb00362cfc4df83b50eda02e43f982e909d61da401580bb08b611ec14a80190eca1e243cc827713aa143c0ff861715f614fc06a849a81732e5c3f2800b0012001c3978b3f076a15740c6874f022e1f743f687d50116296c3d287ab13ce1a544ea80d90172122a06cc1170fba2e5c3f28a5b0a1e002c00480070e5e15743d5869513aa1e944f387c10f76006c57d80b1091502e605c81ff0a1e03620c6cb970fca002c00480070e5e15743f687d50052022c08182f305ce1e543b48a5b174606c43d28b3f137e1c2c1e8410784e206bc0ff40d9972e1f943e087bb003609c41358b33090d018e5cb87e5091a0ed42ae87c10f76006c085810f01b203540b88afb0402080c0d7826b020d00ae031802b004a002c20e84150c9a0fdc043818c87a310b43e74295972e1f940d4c1b10ebd045e3e9810309de001c031853b035204bc0058009172e1f94397855d0052022c08186570ed2045c387870b0d561e9432487f305e618b43a78a4b0fb5045e0058009000e1cbc014808b172e1f94081828f03620f44179862d0e9e1f6c05d811705290f463f6853b00121d5c0f8825d062d06a60818009010a03d43e1418f81ea0ae2032c06503e100a63f6802880cf0d645b9406584ca06a2014c00b0012001c03287d7005211f2032c7d5001600240038bdd0f2a0f441c1801917321cbc0458b970fca15ac32487ab0f3a1ebc35687a3142e040c3fd84890fba01941e7849b0fde03443f482b307d6063a032c00b0012001c00c8277172e1f942b5802b004a019c20b841908b618645bd85b70bc61de4032818f08fe146c3314065820601940048089089e19ac2d88363044d12260058009000e006413b802b004a122420b841908b6135c26f8b7b0fc21d3c2f18bc916a512265cb87e50206002c0048007079e0fa41f6818f0e860ac40e28ac4870713643e9418f9446040a014c3d1001600240038bdd0f2a2f943ed87d501162e5c3f28103004a00a42b883bb0c921e943d7877d0d5a165c3e3821703d2086c3a18269137e122405d82930f8a0e0c0c747ef81162e5c3f2810309362b140688a1a89b3040c5d487fb06c6082a084c17702110f460058009000e11f4045800b0012001c5ee87950aaa19243d5874d0d521e9438589e70efa2e5c3f28be50fb61f543dd801b09b21fbc40987c70b3216243eb8743077614b44df82350356122405b80bb017a0f4421583b1080e1a6c358804287a31f043dd801b13761ae4359869b00860f4420148138aaa2e5c3f2800b0012001c0d885970eda161c3a18b3f077a1f3e1da8b970fca06c43e087bb00360a6c0d680bb1649165e5cb8b950fc91366045800b0012001c5ee87950aaa19243d586a9172e1f943ea810309b21cbc0d8827703fe1cb40e282b109df0d8c3fd44d98c12022c0058009000e2f743ca85550c921eac34a810309de1d0c26c82b1038a150c2f187ce89df040c032802500522e8226cc1030016002400387fb06c61cb2105c6790cc906460c881028117022c3fd419189c22e42045c009000e002c15d8b9b0fe618bc3b4808b0faa0b3c16887c70f8a2dbc3a181911026063c2cd876c8323040c0318027004a0dac10582af023a0644091420b80ca00940148211042e165c12c418f972e1f942ad81030566)))) (q (q (ReplayFast.packedGroup 6 0x1eec435887b0cde190c3d2870b162216dc26ec46309471eec43584bd0ffa02343df80b70eb200a451244638f7621ac22ec4bd14d5022e443807d00f601e431a8b4113de1eec435820110f619bc22e863310c6118c25e87a50115118e4f380ad0f7621ac43184bd091511763dd886b00ba211c04c80970946049a20ec2f709d2032c576430990fe1eec43584c7040221ec3378633165a218a0b6c16d10f50b862f6868705ab0d4c331405d80ba29c443d42018f06221a0b6c8870a52027404d86250bda28d202ec88302da18cc02e41dd8c6a213a02ec8630f7621ac337807b00f201f431a8b4100ba21cc3dd886b09962f7c52d405d80ba213c069c635110501763dd886b154e218c25f80d310be017444388770bf6077443f84dd0b16219c2a58201109628f442987e101b60aac38d87e484032a9c43182d503621eec4f5886a83bb221c43b85fb154e218c3dd886b01a6217c07f85290c7e0b640ee858f0b0e212c43d81b10fd21e943858a7e83bb1eec04e809700c2152c50183e709e20f3420e41738fba1072069c88301a605b6314887e81a71eec43580d310f6119c0b688870cde220c0b9885b138619f455087ab0f3a077430985e3152e198a0eec887092219f42db84e50cb905ce3dd886b01a621ec337846702da13240bb82df151e2a82069c8871516221c069887f0be605b43dd886b0992017404e809b0c4a188c2c485b710960b8402089df0c8e1eac3548201136e218c0d8874a82db221c2b8856d10fe21ec069c67f0fa5017644381c50fbe217c02e85550ada2ad42a6405d910e017442987e10f7621ac3ef885f0992071404e809b0e26154c2a683cf03ba16242c2884b10fe071c0e580410c8e1eac3d6874d0dbe1014201845d08c60ebc069810d02ee05b442d85b70d0e188a069c7fd011a1efc06b80d3061105b63dd886b0992191c3d2877d0ffa02343df816d02e6268c3fb89ba83bb21dc0e287130aa601f403081dd0b6e16b41dcc3a7084907763ef885f0f7621ac264887b08ce07143898553079e017442987e103ba21fc3f487ab0e9a0ffc1dd886307720ebc3d2870b0efa14a42a685a303ea19bc353879b0a761ff404687bf16fa1864128872702e61cbc0ed86f913761a7411780af0e9718ec427472f832e14ba393c7bb10d61f7c42f84c910f6119c353877303ba21fc33785168bd31cbc2f441dd8e260772353c7bb10d61f7c42f8467038a1c4c2a983cf0a9a017442987e109921d2c35384050fd20104544887e8e272a64443405d910e2a6402e887f03bb221c557888280bb077442d81c510ae0174194888280bb221c1ac82b900f201743f941dd8fbe217c0ee8041110e1fb42b887bb10d613240e281770ce62a843d686df021a03443f741dd9096071444381dd10b6093e1ac8a3a83bb221c3f687df10be15c415187bb10d6071429d867315421ebc356871305721fec12781dd0df61c9c0ac834a8ff7221c38987bb10d605dc03c805d0702215c18c87f38622133c09747ed85760b8416f884b10b60d6456747df838a1fb43ef47ef8e260ae23efc7df110d1fb63dd886b07da2a323f4c4cb0cde022a3f2c3cf07da126c43347e185820b34427862f10fd1f7e54c85528fbb106c1d183cc87fb0ff408747db8856145a280c7bb10d6190c32084a9096614023ebc2dd16d91f562dd86b88f771eec44144eb84de13aa3e9c09d013617cc54147cf85d62b3a3e5c447089a184a3ddc7bb16b51f1e2c189968a030b2453782df0a02219a3e2c57107761e5a3e0c8671106124404e80990a0e1f0443547c384620dfa3e0c5230f7719ec44347a7815a122a106c2b9041a0aca3cbc6410fbe14ca3cac09b013229323c1ca6510ed1d7e0938125014a03f23abc2870c3d069e3d189ad0556037c06d82a702aa1eac34a86a90a860f5c5728b870d8a069c3588b228e9f1304530432d844a16ca195c32b065a01ba397c6a30f2d1b8e13b8671100e277430a443f887e052403746ab827204ba348c5890caf079c2a6464f86ba1992326c67d0bbf181c2edc35b0cc5173e429800f001a00443d845b18d1a0a1c3134597884216ca298c023004214c228dc847001e0044006874e89fb0af415344ef9492291a275c2750d8d136625486730576155432487a513ce2c1442384a389be2a320c8c6730a520aec254828f0136025c0c884a310e6156452d8ac50f4a1eac0e2877d0d2a08542a081a3033a178c29785b70b5e21da251c2bb0952273443d808b0f4626b443b85fb0a9a282c0e2885317920a9a0c8c3cf032221cc43b85fb0a95064604b809d079e105c1d586730952026c2ac8a5b0f4a1eac3be86950a66068c10a81c50a86178c0c84007800e2daa244c00714e511f60038b1e8867001c58743d1800e20ba040c00701010e0e003881e80ff001c03f4039800e00e2041c007010500ee003803a865f001c251403d800e00f2178c00710150ba600384fc852b001c2ed4271800e2ba2135c0070bbd090600389fe83f3001c4f8406f800e01ba0e6c007065d06be00385ce832312a415d86470f4626b43d586950f4a279c31988630ffa02343df86610cf621ac582884709be0bbc433885313aa0f6c5e48aa4831b2e24245411789d2047a082c4330849040e120828c81f30b0c563864280530ef41da89b2804f17ac2a740258892126a00dc1cd1636) (q (ReplayFast.packedGroup 6 0x6ee0dd88228ca3181c3354115822a234a280c4c10ae20eec1ff430d8b3214020c9c2cd1171045646581150fba045413387d2822b23443ef86610ca2232c2d6845300ba022404387950f820a8c1b68763119e1f1446488d11282233431988c10fbe198433d88c515021e944f387b30ca619543288631118e15643cd85ad0b5e1a4451f841f08460c34110822500de1da43c6848b077602b445f814b0156064c08a811908291f063e088b88fbf180446547c58f8a17ec46547c58f8a232c3eec8d10cc219442d7825f0fa72d041b388ba8f8b234431888c70ec6233c55488cd0ad618cc460879b0112181433086510cf61ecc46585ad0b5e114c2a58553033e1e341dd88bf0b1e07bc3e0c36311751efe0e781d503691eee35c8bb70d891ece4628763119e12a4265880f098e1284444849f117e03b41f48b408f37234c33686650ec6233c3d988cd0ce21e6c45e47b391a619b433085ed11951e6e469879586a622ea3c1c28507391d8e317862911a103c6078807e8ec3113c5a2474b81ca01fa3a1c1e3042d1cd60f6854c8e4f23e40d888a48dd705941b6458580ba19942c286608c9715b41dd84bb1439103e05d888c800f0174006800688131024207844087c318a44b8862312b61bac33686830cfe192c48c83e112fd1a46227843108fd0f86315862912ce18bc468862d127a0f8424f872687c30f8447586910e4f141c4a6469189422bf4068872687c30f3c2ab883d0fea0af44bc83e10cd60d0c34885070a16253425080d10552240c38a87190e2e0d9438586950e6a17d4588854104b61a042f3882b125612ec4f443e1879e178c22b86030a8217d43c489e7160a227428383e112991c9e44e84bf160a025c084c0bb05a2042214ac05d04460a5238dc14506811c4e1a989028dd71bac350470186d21b42375c6290df21a9c37589028d4f18a435386648df3180433046eb86ca1b4630186628d4f1a442fa46a18c5225e2340c3e9093d188e31486810c46198413386a10bea18044bc46a18c521a461b389028c471a0433245f580ba003c008800d0f41168e1fb83cd8832106c21c83cc8b0b05944cd45038092086a280c04904310996132809980ba026227fc2c1137904ee02e813b00dd13be27f806b0a05139633a8bb88053008401444dd8ace1c0226cc035170d133e26087c489470b5c5d1449d81221baa248c7e7160106b616781ac88c715bc58544338ce22dea190c5f50d210c262fd855286030bac5d942f184ba2c9a0eec05d001e0034008874283230174007800d00221eca0b9ca2d01a505b602e860508d6026c2a840b9815202e2069c05d001a004400782f0813b22cc0f4896e813701745004099801e10ca02ec05d154621ba04bc6d10ec1022e0d183ab0a7101f615e829680f72774324407986c60ac2030c4c70c81017e119822f03fd01764418629110e022c441805d108e018403c88530ca221dc02f80ef0f81017e03d805f05660ad432f8363164e16ba03cc88303ba221c04588830cfa216c03e8857068619e443d809b109609dc43f82c9054601840b6866d0a021eac35487a50e1601744238099012e01e40d881ff01f20a6c43b81c5039e0c640568873023a049c2fd8553099e127407e407d8136212c443808b110619f442d887f059201840b6866d0a021e8c4d687a50e1601744238099012e01ec03c807d01a62d040d882a9153a0a6a04dc8870116220c33e885b0136071443f82c900c205b433685010f4626b402e88470132025c15580d1023a02b423184e48137215c030887f02da022c33685290136025c03d807900fa08440d1809d0686034c5a0819d15ba03e204ec0970136018410881a3110e022c441867d10b621fc164816d0cda14043d189ad0f4a1c2c02e884701320aa4068811d015a0a6c0ee406190ae0aec43f816d110e022c441867d10b619b428087ab0d5219e443d805d108e1eec435807b00f201f4030885305ce0bbc1b18b41109606c413b81ff038a0ae40778a8c80c3220c03081dc811b1a84190406185460aec43f816d110e022c441867d10b619b428087a50e1614a4147830103ea2a9c4318b1103220c2442f80610b1e21cc26e88870116220c33e885b10fe05b433685010f4a1c2c58887a3135a1eac34a867910f6017442387fd0132025c04687bf0b7216ec23186bd0d7202b405b811f01a20aac5bc81d50bca00141ec854080c3027404b806102e50c2643f87bb10d612f43d5874d0f4a1df40458887110619e443d816d00ba02343df83bb08ce101c4db8b5100850646443808b110619f442d887f02da19b428087a50e160aec58887bb10d612f4151828f060207d43d5874d0cf221ec02e808d0f7e118c25185b90b7626ec35980430322284442f4191910e022c441867d10b621fc3dd886b09b20642171c0ef05c5080611285ae82db21fc44384ef1105022e43f8887011615542b584ef02d9022e441887f110e1eec435807b00f201f4100887b0cde0c2442f86351682022c42581b10c66218c248858510a603e418c879510ad161602e8847110e0bb45214491910e12443b144f186c61992045c63500ba211c04582fb05de214c24884e58c66218a248c88700fa01ec03c8b4113de1eec435820110f619bc32187a50e16216c24887fd011a1efc25e8b1109ca197418c80f9053202dc014878c89cb) (ReplayFast.packedGroup 6 0xe1a0e9c5e703a6150a36ac5e70daa150a5bdc5e513451cc639888cc893b179c24e4731917a19d446244fd8e6213f20a0c007001a050259ecb3d11392636007898c96f30eec4964b37801a2cda2a3c4af0a8e2f1a5b7c8f70ce623ba5b5c6710ce6255a545ca8b12192da647f866f11ed2d96339891096b70afc4674b1f817a2c7a445c8df11b622e4582888a96a71a243274b338cca099c5994b518f561f825a6c35b06ba17d25a2c28107252cf649e894d170223422edc5f90bb52cee49e84af12992cde00780110e71247649a892f0d9e24721b4c3690cc52cce1b585f4965706242914b2785f60e6a592c0e90071092634a879d0bce150c12486149647179c3058b4d13452c7e05b8028962f14bc014852c961f132c2628930961723142658888960322ec16c888c95f709740cf81f295f30b0c4734ae992220b4c464488789da0bdc063818715d911fe23f841483bf077c4434ae785860aa2570c22503411e7e008879e94531e3c05d8a2895bb02540488516959f010c203420585f6062c1ce4045808a0812565c4cb10892b1e048809307091c0e0068702956b11142a04aa7844201ba552c03500661512551c1750a2d2a86194865c953f23c426088f2953b039c01c4a99917e0b0c46c4a97914a0b2c46a4a8d92560f5c4a64785801a1e12541c9f115c109fe1a7827e923f2a0c25e891e8fef25c445a8983123223ac16e87f6847b08f42d94a8b8cde2452544c30f04aa0e5213fc27f07312a0e48e84c71261219e4338984950326144ae8673123522a646081b11151247e260891e9497292c45a4a75844a0c5a00dc81110aa23e445288fb00362352539c8d305a6246a538c04b06060842118c6170462184a537c5ed0ccd1bbe1ca839905f62b4a0dac6ef036927ce4f988ac9397272c32140a5814a00e2532c2c305b2222a0f6c1ed057129364ac889b097e24ea525c1b111a129264bf86711231291e47082c3118d290e11085b2947f256c4c18673123113fe4a688d111d613fc44e4a3d85961fda51ac335037d28b64ac897d0cea245a146c2df0519289e3448bac944724644c1867112fd28764ad84b31299286e16486429423261450386428e4f1c9c45d4a0791da0b0c469498d801a006246bc8d711d20af448b48d7931a235a500c98112ba19bc4c249ff927a2a144ad47df927a1f7c4a649f384ee243a4f8c26704be16ba4f7c36b06d2003a0a0c123024a0504067485b86b2216a4f6c83f0c9127a64bf89830cde256a4efc5a9054d274e0b28161062d27460b080a901f927362ac854313c2190a17ac4bd144d06fe0df82f505411e3e16c85650c8d112e007878e834f1a4c5b24155839e1eac34a854308961e8c4d681a705560a9c57283df02aa27423a1c1b90e8500fe01f840490e7078c43949c58a96154c2c181ee938717ec50149b3837a0a8243dc49f09420fcc43bc0ed000d09860ba817704c11cae395834a80f719c4263807b14b915262c1854c84c719c416e8af883d7098c0f740f386d619aa069c0f301a626ca079c01301e607ac1b4836b10a507ae079866b0a921a42069c0d30cd621dc566887b094d034e1b4836b0cbe07ac42980d30106220c4e0c2af0aa526ce502866513370d8c1b4836b0f81265e07784db094a1994330836b0ff522be1b4836b002121fe177887e8a9f163c2a7488784fa0842441c01107de129a2a7c6050a9d1da60f4876890ff0dac07582b683fb17cc0fe487b87e200f243bc0f510bd063e1b5818e90e7160c2a8486f81ea0d5c15c486b85d6207a3c7c00d00221e3a079c0f3094d219e48d867113011bbe37786bc85cb0b94567485387e20fcc006803c83d707ac007860515e11ede008800d001e1eda23ec1ed08fa129a407c5f704c90a36265857910a6203a11fc219042e08fc146486383da0da4158485f8c0a181c003485b8d2e198242bc3e90949214e4fd8648909f0d8c335484b85f6062c09048478ab20b0c323482f8afa191a411c4af17aa1f7a40fc1e905690cd619b833500dd134e269849e86630cc457348138cf61992407c67504ee2d4a405c16907010c96193832500dd1ff62c0817286670ccc198806e8f870d341584233846e1f0a0fdc23303f510fe21f88ad0ace257a21fc5590ae622ba02ec05d087d122602e848888fb017423e43d180ba0f421c1c05d0705003e02e800e801b0174006401180ba0042174c05d05d109c602e827084d70174135424180ba09020fcc05d03f111ae02e846a8097017402547fb80ba266a037c05d00dd073602e81cc835f01740d747f78ace073c3f9c9b10c851fbe1a986648fdb15640d9852f0fd308dc14b454f87d6153a3f3c5590a591f961778a748fc319c4169899c8fbf12bc32047dd896a2a7a3cdc24303851e1e1778af68f0b01740088b3a8dd71e1c3cd415f8cca1984133836d0dd6057c252840d0a491dee02e86650cc20d9c4cd849e86570174195471f80ba06bc2d740f7893e129c26f80f68e0701740088b3c86eb281c59f401b857e073c2ae81b10a661dec3c28787135a1c0c4f985430a8a0a9c155801b03fe0a5c14d844b02aa08bc1ba81350d8a1c7a3e9c05d09ea13e403747c58cde1cde2b587368f830174007800d00221cb23d9c2c91549089e12f82268f37073c2b485448773114c1dc4795802e108c11447698b1e274a348c0f30571))) (q (ReplayFast.packedGroup 6 0x18d401c8049145e0222042c1b903be003a01cc63500721c4c4c34039810a03b4074811305f60124052803907ca105406584310751032e08982fb01962bb40c283f681970bec0638111037900e60658038814b021407680e902260bec02480a502220614340800707ee0f0401c81b903bd029604280ed02260bec0248aed018e06f41e080a5019706e40ef8681000d021617d80cb01d603f406381110c6a0214073846f08ea001c1aa81bc81cf044c31a81e5010b03f4056863b010a166c2cc855501cd03f608982fb01fa2bb2065c63b02260bec02480cb0ebe03f60c580fc8197021408982fb009205940bf8aed018e06f403680cb081a052c0f082e903cb289c4c341e189de0ce41cb867d106d052e28f80fd8c6a0222065c165037a02b42cd85990aaa032c05283c1082a11d431a80e6819705940de859b0b2616642aa80170c6a032c073c98913d2256c07286410f4a279c245884281cb141c4a540cb88ea105451c851e810b03940898049010a021c076817f0c72107406580170b45032e08982fb010a05fc57680e501d6012414f8256810b039408982fb0092021457689b30196001c1f483e308ae078400980e70c6a07cc10c83910716199c4c340cb822626cc07282fb009209f428182190372079410b80e907ca29fa042c0e502260bec02480cb0182031c088814b014a021420c83e307ca001c07e827d1745052e00b81b90c72288400781e107d20f32042c0a507820cd403782810109039608982fb0092163c0a580e5000e0fac4d9841b018211445058a0301f903962c782fb00921d0c08980e502ca05fc03f8aed07ce031c20d8419087206f619a8b4500dd052e0f3827d043104664ab85071291044e5fb82fb09da044c27484df02322fe40a5867d0111052e15081bd073a0e5c13e835d06b2001c4e8863509de052c037846d12f2180420f858508b12fe619c839389be13b4044c94d0a0e256a042c08504320e4c15781f2810b0224042827d0432026c1c949b385f60124576841b0832061421c83f7866a26cc037421783e6022404283f683c300e407e81b903c2085a1fbc3f7002a03f25fbc635130d14962288524880f1d744f3874d0ee2101c130c2610a2d2f06243893e90ef21dc2504bbd8c52261a32fc65f02cd2de65de8298829f05440a782a8902f24fc5bc89688b8f171c40b861e931b00444c6442d97822df421685688ef3004400687788d7f24dc2578946839709dc0e586bf0709099e33282670cc12fd6303866093c315044f08a1a964f05fc59343698bf20da2449cb0f112212f44494bf383c607f25ddc0ed17752fc64f18640976700345d94b8593ce1c2c5c2848687eb19ac1fa866490ff179c43f41ef833e07ba5f7c1cf04052e6646e82c311852dc647382c31199009635e86b9000a009406f8b70915f0dac457800d17312fb65ae89f70c2a184c5e084ea90ff075c2a1446b8f8e07a45f5887f08d52fae0f4854897cf00d4018849b1041153e0f4854e804b1b1434d80df00492f9601a8031104620825edc261080d2d8e40d897d17b6258a40dc81b16c622ca5ebcbd512fa249e4b18571124d2f565eb8bd512511de6007877881ef005407b4be391e612f447b4bd78ad62f5a07bc3e501ed011613b804497c316342ff4b93914a1c9c5c9439b872a0e6c1928335048e050c19f49219242248c2b8895e822f012408b4bdf809208525eec84d16b221225edc57311612f662a08970931f0c0c10948d791ae263c467419394ca064c4444af385f62bca5b0c4e716c124862ac856512412a2e4ec8406945b2a2c51644a392ce234425188b497af15dc4904bd58ada25925e9c97f0ad6259a531c97f116a298c48c4bd183ce15225e1c175070108fe0f4823e977302e415c45ff8bfe195a328c3650ca108e611c8228976b08842e385ae95eb01ac57a4baf975e026c3fd854c807700ec01e8550976700440078a7e89fb09dc27e4009927e24b446988b7113e00244b44baf8aa209942a54bad88aa114c2a54ba98a9a115c2a842458f021ea20e1c24503851fae03580690bc11b1e3f5883110ea1b1a3f1c7e3105221b43634a7f807a00e425342c1858229fa5d1c1e504312e8607a8006836f1bcc0db4b9f857a0b144504b9d857a0aa252ac0bb14a92e6e1238340973300e401d82b487a715841e94ab18132001c55885ce972f0d141378384972b119c275861697230f6c2a04aa3954626ea3a3c035006200cc3a3429586ca180c14a4b85963e0a5a12bc21b042e095c0f947c191fa1f04368c35b0da11db60068011001e1db214ecb35162d022e05d8b8501160a722eac4ed0302148223bc4770ba92e2e05e848a971316ec0d9852e82ab15740aa418d895e0632544c4c114511b8e16e86e284c30244130428d8cde0a32367c55b0d9d277e15480e101be277a3ddc5310f7509b65ae826c831b008c0c6415f89ae057a28ac6750a2913f615e84fc86eb15741ba46e38ade1b8a124c557049120be1a78a888ad312bc3574261803a098203dc57700f512de2b484b689872d345244009898600223c7c4c1105d1336266878e821312fc0844b6b8ab2191a2edc6870bb52a2e5b58a8a91af0a3c46b479581121e52355c15b0d5504161d2810480bb091c02e4b8793761ae44d181d30d35140e17d85028a2b08b411a8a510a2a18625c0c0910126) (q (ReplayFast.packedGroup 6 0xdc6319893e86d313ec0fc435b93de22ba008c94104160da4008435991462312055c0ab00fd0cee1b388fc867319941ae800c866f0cdc1744335907e0cd441d433786761e0a19ac8b5152622da197c68f0cb90c861a1828c862b15ec20042ff8bde17c400641c98aba1af40e489b483530b3c0d442fd8aae179455a861285f31a741d989ba85ef16bc22a85b285e717f457842e78b5e16d421b8424856f205c3ac40858aae2e242dd808485430c54187816306e10a763be89e705390a0e1b383650019003e33a800e84fb233444488c50e6222f445f800f88ce003a062c0c500fd09a6112831484bf1a4c595400786ba0d6c003415d82ba147a12bc893149900f621b83b9007901ae1a8800c80d301ac0348337018e06fc2f0408381061902113c0e512b1020625384a107da13ca03fc07f0101020e5ea89268103020c040800c807b16942a5402784ae17ac2c4803d0c3a009c2d68761165e20da01ec02712ba089c47685890bd626144c3868d0b86246c2d785ad06422d9c2a58bad038a078c1d3803d001a097c03682f1025a19541648633127e0c4417a83431361097e2c489870b8617ac2d683b90a95096e2f585c50c4210c42d64027804e1a2c4c340278bd6162412f825b004e0ee412b85ac84bf171423c861c84b7096c14185890bd6261c2e182e90b5e16b430e865d05e210c4199425b8b1217ac30f82578b86261a11ec32506a20e6211bc18b09da2bca116c4c10d5d089e0f4858916cd084634781f9072d07de34485de83cb24cc2b5893883bf2f7c4c741dd85ce2bda0c8c5f3165d05062b88060823b04742d785ad044e01b41dc411d8b9617341dc82270b69040612f89f10b6a172c1dc4099806200cc155880c80c71be4006401186d60032007c1770992145a006c44b001e0044006803d000e07dc0ee402d85360a5c09a82370e410096564852f0f2e0a6c09a823700c5001e22580250e0607843c285670282001c323802d0f49001e012870303c21e140038011001e026400682dd020100b601685f4820304740c8402d8efa0044007800d02021ce40f08785004a1c0c2b381410e0a1bdc01686330c6a1ed45a082d70c8e06c43d58b3f137e1a541da872d156205560aa8a5682af073c3d586950ace150a099c66d1429047615d82cb03ca1ec2080c011001e00344dc40378aca28dc3ee40258bea003c008800d179e006622581e10f0a08b40c880190cda19c44c686610bda1de200cc44b0022003c0068211004a07843c28141045a064416486450f5e1ab400c837f04d20e040a9844b14d604cc0b487a3135a1e9438589e7015a003c008800d007a1c1401b86f7005a001c04c82a705522b8c3bc80a102020c2428d81dd023a075417b8b4104b60a5c59481a30892113410a855513c100960f08785028208b40c882c90c8a1e8c4d687a513ce112c535800f002200343d08019007a1c1437b802d013204d401282a705521de40ab80a1061207740eb81d516521434224844d0a121edc4f0879f0aca095c3b64025845a064418d8024803309f4008800f001a1e8400c80258c6a2d0200cc44b001e004400687a1068608b40c8872d15620d1c3bc80190cf6077a00cc44b001e003400882b7003208f4116819103c21e141698141054219143d18a17135a1eac34a87a50e16279c3be803d01320c240ee8ab10e0a1bdc01686330c62198c3da87390bc62c442168b8917222b6401242b78cf229ba150c44b045a06440f087850cda19c4537898c853f26b44de422d845a1e7c283827d97661eda12bc00f0022003401e8007037508b6116844a847b07843c2800f0022003401e80990aaa157c2a881dc845b1a24008800f001a1cb43d0877906a60ca43318bcd0662169c174865c843314342af83d7036a1f7210bc7dd14ce1332013c589004d0846558872c83ef0264184877883cb0d6415b41e18c5217d20a0c0d90c5a0364254800f0022003401b87b503ca1edc258851b03c218bc0a041e1801e00340088037007a12a406c87b503ca1edc255879f095a1db40fb80190962146c0f082bb05fa0bcc17c82ff0322173c5a0870304ee08442c8858b0e7207740d881cf03fe1bfc3be870b14f5084606c800f002200343da81e50f6e00dc01e84a9095a1db431583cc83ef16545c140d9801e003400884a9065e1e143db800f0022003425780d883cb12a40078011001a0cba0f0c4a9001e0044006803d006e15540f281dd03ee1e142ac85650abe07820fbc1e503ba003c008800d042200642ab81f6842308443b684a9001e0044006803d006e155410b862d0799085e108876d0952003c008800d007a155401b841b08f61e7c20c800707961ed425584a50f6d08460f281dd0ab607de3158b3683cb003404c800f002200f42aa855083c3263459b876d0832106c1e5847b0f6a12f43cf41df8a0e1e7a0dec06904421c7a0ddc4d7094906d63528544807f062c513812708b600fa0a5c19d0f720842091c111090d00ee3e383f103d2160c5d48beb0d2200ec56681bb1741044e02e8149087a0e9411e806e822324ac1dd896681fb025c08740e996fe1c6c18840e78ce22652065c5b90fa90306309854108c2119c052c3a107bd021629786150e5e08b40fb81b4807318d41c9803915e6012417d8123018228bc31a80a502fe021404484a507ca0cba052c03910ae) (ReplayFast.packedGroup 6 0x157c3d5879d0b6e00fc52486150bca179c2f187af0d5a1e8c4d6848912320304440883d0fea04c41c2837f019223ac31c88d10636200c5ce40c98b9203fa060c2d3018101362e085c9091204c44c18a49123225fc2af86410f561e8c4c389ad0e9a220441e87f504ee09d435e86b5009a179430784eb0a162b5c4ad8343029a178c481884f06ca23ac00682c905520a9c06880d70a7e10040218405125501362e487f51102122409889190b8225fc13a805b0eaa16dc4c18a490abe19043d5879d107a184c02684eb17e2142c23483fb0f1901362af86410f561e743e5404b8b92261c2e485c112fe260c2af8a49095219043d687770f561e7448c8881107a1fd424481310b6e012c26b84df12b61a5c22c85170a161424232866109d62b7a025c5c90b8225fc4c1855f127a292425486410f561e7448c8881107a1fd424481310b6e24ac034804b0bc6180c30086130c2a003422f814d09d5012e2e489830b8225fc2af8a49095224ac03486410f5e1ab43d686df0f561e7448c8881107a1fd424481310b6e198433586970686136c44e804b05be01345be861508be09d4275816b0702032446880bb07fa28a2064c7f511020a3c046404d8b9224644c1889d05be17042e6825906861ebc3568a4912fe03240b5838504ee013445a40c98b9217044bf85e50bce0d0c3d786ad1232220441e87f5091204c44d184eb13760dfc18d80c18c722342034c3b70f19013631c85370a6a086c10a82ad060500fe31b85c10b9218ac4c18003007e125c4bf89710abe16dc49e804d12b627fc3d5879d0d2a261c034834315ae12f42af878d110220f430a824b0c26118428586c90e820302034c5c90b8225fc4c1855f007e27fc3d687770f4626b43d5879d0f4a279c49e895b107a1fd424481310b9616dc0348185113a142c06488b5019a1854139826c80d317244c1895b0b8200fc4bf855f107a1fd424481310b9616dc03480c9116a036c30a82730a1609b206dc5c10b92260c01f80cd8bc6260c56b885b147a23aa034c4bd091602b41b9897f0abe20f409885b7113a01a4495846714be1134285849d0a2d01a626f8b0711d601a44688ae701a228f457988b480d301a451e88b4809b1724092804c8193131453c848b11a202b451a40c788521e32026c98716e61be45a6403f8cda261c4f486f909862dca001c5c90b8225fc315898312e2157c244894d0006227425c844b009a19b452489870192062447582cd01b600fc32387a50f46279c50b87dd125606fc0ab88b5024219b423784c30cc900fe2e085c90912172c27c80db1492062433685210a46138c22d892b096e085c45a803f11a1013622585c9129a18ac4c18003113a12e42e0897f12e2157c24485b7009a1e943d587a313ce1e744d68987142e143406388eb059a036c287849b019a246434481bf0c6e06d20dfc5e30cce0d0c14f41b583121eac3ce87a513ce157c2db861302ae116c45a81218a4601740a381bf1679033644e80db107a04c431b82ab127a14fc5f640c78b9217044bf89710c56260c4a68489000601344c387ab0f3a1e944f3844b113a12e42af883d026216dc286850f00ce246431b81b5127901364a68983113a12e44c8403f819a28d2001c5c9011217244a689710c56260c2e084890006126401f804d09ce13b406388eb00ce261a064c66d142a261a063c93d12fe25c42af80c70796191a063c94d12e224ac44087f50f4a1eac3d189e70d2a285c5d28218809b03441b9818712fe157c440883d009a032411b893d116a031c09082bb05da191c47587a301c2073c0ab89ad0e520a9a063c0d1046e22d44bf855f015a031c46882d70a8d01360c3897f0abe0134425814708fa04963448986809b24ac1eb88b5009a049415d82ed0c8e0fc44754499929a12a459d84b5019224aa01fc5c9129a17044bf89830abe122401f84e709da24f449587dd07ae1b3441187ad0cda261c32383cb142a23aa1e5c2c30596234403488b4807f12240c385c90b8225fc4c1855f007e12644c38689144e1484237805d000e0e5a064c0c909f20f2c24a449985760bb417d864711d622d43d181cf171900fe0c3894d12fe260c2af892b07ae1f743b386cd0e9a1eb424c866d130e11f40a38647057600fa24cc97f0abe1f7c4c384f90d121482001c1310b6e18dc48c8a49129a25fc4b8855f127a2cec3ef87a50f561e744c3800311d614344f3855f107a143c0dacbed0bc603fe42789028007253459d89710abe1f7c3d1850d0f5e1ab44d687ab0d2a1e743d289e7127a144c07f8881107a1fd4164850f17da179c36286e502f6000c411853f0555000e28680df093206d40018545054a0e041c2822f165104e60a1813904d10e2e1c5893488fb062429044498892242a236c6830da21984332860106ba078222cc95b123205dc44e445180fe09a4481444b8b920222031c70106d6018a224c507121910f62b18aac885b07142a9440d8bfe103220ec4af0a32294a20cc18b09da147a206c00d0bfa05ca200c4d710ad02a61a687bd06520e5c50680a90d550fde43989c487e31bac3d143e389c22bf2157cbaf17520abc23e43cd91be141c46e43b987e2152a1d3c665140a2fd41b3800c874b17dc330400f92fe246444e895b001e24aa1cec6010c0600321c9c7ef11f90e46509800e8717225c4a98b051191))))) (q (q (q (ReplayFast.packedGroup 6 0x6c3d588a5076a1a540aa413b82f604ac480858f0b0e229447f813b025a23520bdc903036a23d4482824f02f623ec09589010fa2215440886350c6218cc10c88bb11f223cc10f8559095e191c3d2877d13ce1c2c3f6803f046e23dc33788a716060a72127c17b11f60666481803f033106d60bd88fb120a0964127849f094206d42c2424f84b21a0413381991205087e09589010592093c4774199801604ac48087d110aa204431a86310c6622ec47c88f317c60b0c42385590f4a1eac3c68a6b162a1df43858695077a02f458f8b170fda1b044da8b030e0e07540e9821f0331099e09589010cda097c5b742598256240425484d109ae137c479800b111a09643368b6f16d20e9412fc0070cc909660958901059a29ac05d81bf837e22ea0bdc17b120a270c47e424f854604ac48082c3059a2a5c45d8039111908fe4828219801604bc46a418d85b629a204bc48d012e042a0bdc8f50a0e00fc47b415f8c66240a097c06311f900fe48188fd049e00fc31888f8807f00fc27b88f3025e23bc482867b0c6a22ec03188d5057a093447f80e70f4a279c3a788f10e162c443d786ad0f4626b43d58695047e29e444682e9045619c43e888551022144c0af88f5095e0eb412586b913761b9c0bd8b970d8a275455588fa82bf19ec409826717760db201fc9050cf604bc12688ff11de19c431a88bb00c6235415e815f10aa204432e86310c660c6447c88f3047e039c07c89cb0f4a2c7c5c2841d153e00fc47a415f82be04be347890516a604ba0afc15f00c624120afc26b11aa18a448082190b9223e42e188ff11de039c3d189ad0b6e097c11f89050cf609b41a182a7038a174412c87370c6a1c9c45d87a50efa14b44f381a310aa20444db818d11e223d40af81de84db1994482426b8c6623ca12fc8ef0b8623fc338824f8c522402126c5ed0cc100fe11f803f111a093433d8904849b241426b8813178a17543fd849e84970ef43c6423f8aaa15ac2ac857111fe23ec478868b0b86286211bc0bd16f1086616186351175072e2338a5f0c321f2c12686c4839312ec2b683bb0b7609d43ac879914b906fe31a8902836b19ec48141ab850e11ec2cc86270b86174c2eb824104d6097a0c2c5bb036626aa0abc19f0b5d002e47b88d5120618cc31886290c6a23cc47c8901117612f40058157114a1c9c2b982d70c8e1e944f388a7171606143368b6f142a24120c2c2d70ae6191c3d28a250e161f4442a87e91605055e47f89030c6623cc47b8629120218d445d863111f2241433c8185142a23bc17a87a513ce2af40ab81878a0e23d20c2c8bb16020b4c47786f11582203c12741578f4a279c47b88f1160a22340a5c4df15f9002e48188f711aa055c0058635117618a448088d505a623bc54989048017240c31988f30c6223e431489010ad619bc54287a513ce18d445d84bd114a2cd442a89030c6623cc31888f90c5224042b5866f150a1e944f38635117612f45c587d10f561a5400581b3035620444da848680171c2c3be89030c6223e431489010ad618d445d863311e61f4442a88110e6e14cc06583b50dc2061434d800b0296103a0c2c0b70535052e481863111f218cc47986291202133c478804905de1cdc2dd85b711fa1c2c3be856b0c1218d445d87d110aa00941b9818511f6074c10f86cb038a0ac415a814b13e203ac2d7836f0c020d6a0c2c04905de163c2ff823e82af18cc31888f90c5224043378635117606c448288bb05ae201c3d2877d11fa23cc23187ab0d52279c46a87d110aa204403188f717c62e2c5828a61090e2cd428388f501a623ec06681c880c719ec0318664827718243388b6911de019c482412d920618a44808609025a19b43388b6911de24145a988fd025f1f043008bc4825b240c31a88bb0c52240416b81f50c621c9c47c88070f4a1df44d589030c6a22ec31988f303ea18c4393862912020b5c40387a50e160a6c05b881b025a04d447c877d08c61eac35487d110aa204401685bb1726071c4da8532825b18c431a872701f222ea095c62912050496297852d03560be2090c8e10ad6239a080c4db15f903f607e848a81ff256c233897e81f70b140e540db954a2e1a06cc6751729021602c8084810718fc0414037896a00da034c4c100d1033e33a8314819b155c5c440c98bd60e0a063c55710fd01fe095807e818704b403f40bf817e01fa04fc0c300fd013604f807e802b0054067404b802a03ea009c013025d00fe26280bb145500664ce86430ace22c2001c62b0b9a12242e585c90b8216dc4bf898312e2157c001803f1492246431b893d0096030400c8643097a131426087ab0f46256c44e892b0f3a26b40268a630bc6261c066834301921fda026c1871232221c02488d10fca23ac0268987018e180c30080d8818f19ac1a18b9d01a21282026c187009203b4252811f07ca02fc0a2813b08a100662e4862b130600fc48c8971000618dc025893d0b82292424b897f0abe220441e85b70c821eac3ce804d018e01a43c6843d0c32184c49583ab116a09bc2f189870bca164c06686610d2e144c06d8019029a1a8c3b7851080330064080849e81b711bc1f48412819b2b5c4c3404d8b9217044bf862b130625c42af8637127a00fc52486410f561e7400185b7130e013430a80cd06862b5a066c5c90b8225fc315898312e2) (ReplayFast.packedGroup 6 0xee4429807f06a205f4078816681271a4c0c48625047a06d2048c2bf00a2014c038807300ea013c1aa87e30c861ebc35683610bc6221415f8093012219ac1a1838510b20d4c42a409587da0932047c20310c2025442e808f06aa21b2047c4c1011d06d6239800c812b01d4039807100a6013c02886c7036a025443885fb11090d8615f856b132a27745ae41b5825a212404a88710b1e153204ac0950cda06d4434830d05b721e4338885905b62212186c361110906d615f812d109219cc337885910f2220431a863305aa06d44264095861a21641b6886906de0c3442c8885012a0afc04980910f5e1ab41c28343041622021b7c2bf05ea190c43085590c6e21b21b6c885012a0d8642a835f8d0a2fa455f85f70269025643c855f10b20afc0498095051226741a187ab110a1e7456b8616861b0afc049809510aa0c3443c855f133a1eac3ce86170bc622141a5c3530cd50c3615f812d1092024404a82d5108a22043468633035621a45878a8f0c890b5614382d48513073c42882bf05110b5617d830c8513286c4fd8ac684ab01fc03741cf9102095443482d50512216433982bf039e19120dac1b510890b6e3f7885485ab12cc25e886510c22bfc565408f857e023c04a83bb0ae22a2c32342bf857e214416182d510990afe16a884d05a62164144c8851526220212ac87500c62212101c6331101073e3d6877715b904b6440820310f2221431988610cf201c4039805100ea013c029812d09220d5c43e856703ea023c31a80110c622134428883b0fc62f740e781b10dfe27d41ba870b090a0a6a101c8810c6a0954442835710fa2134101867110b20b6c43a420386ae21f416b807100e6014403a804f00a604b42488567040606c41444255910a01c4039805100ea013c029812d09220d5c43e856701260254434866f04aa216433e8635109a0b5c4ce87ab0f3a1aa430b82bf0bc619a4428425586ae21f4434866f04aa0d5c43e82dd00e201cc0288075009e014c09684910ace024c04880950fc21eac3d782030f3a1aa435681b1155a0afc1c285bf06961bd43c941b5811e024443084bf03690afe038807300a201d40278053025a1244049808f057e2fba096c07500e601c4029804f00a204b436343558c622202178c5730c8d0b5631a8880825b04b444042038406190a096c12d051318c4436420393ae2c72096c12d10f2080c14488590ce219d416a887c8513080c09688790c5221f433782f08407080c314887c840704b443c856f0a5207d414482030c850a2616b82558c6a2132101c7ab0d5218d45ee412d840607d40968679110904b62f585c30b5e16b430f861d0b8e09542278431051200340fc806f0cba04fc4e4812c840701d4039807100a6013c028855504061f8c1ab887d110218d4319884d10c20b5c5ac86a90f562db43c7835510ba161c43c43578c5222021aac0e70cde2164178c88505e221a2101c3550b0215fc43e85550c72213416b820310ba21f425484b5093e2192101c87d0126023c32387ab0d52080c0e283090c62261a1aac58110ba15fc2aa83550c7221321aac3cf10fa0b5c1aa84c10c6e21821aac08f012a10144ec864684d709ac2b589808643257425e893e863f1eac52d4315850201ba181c81717810b6e34486d105b50bc63448aaa85b71a2437c8b5300190b56442862310d10b165a982ff0cc10ac62c48756855b12f454287a513ce2cd43c68b8b13690a7e31a88d2851b19044ee861884eb15dc030424f930e241448d898512ba18c43198635127e29cc25e82f50f4a279c243895d130a246c4698a7304ea25a450084bd162a2214420802915920c64127427585ea1e943858b10849f246c4c28a7312ba0bd43d2898111a625a43be81850f561aa44f387a3140212f458a856b12f622143fc88410e9e092c2438a7914d62e2c5c2892d163e227c02289b50f8a22dc2db8a83049e09ce0a58832849f23b4150821d033a1ee436181c503aa2f7c2c78972808b06c42bc82d7049e1b0435e87230d6a011418f4163802e09b2009c163002509b62d785b308aa10920b9c30f06c20d7c00640f38e6a03cc0b9426b8a5218fc4138559004e25ca133c3f90982020a12cc58f1415093e2dd89aa849b137c24f405f91a623444508763119e017c4648889117222f45cf824d0bc62f1446788bd11422314455866b06422332126c5671172222431988c1098a08fe32387ab0d2a29f202fc8d100be22ec46988a3118a087e33d83a6826b0de4006405f8ec6233c44488b9117a2e7c450884d0f92202410f88cd04ee15e433888d3047e23145858177051a27b41a383450f561eb43d7879d0d521ddc35687ff04fa017c12681350e3a29ac460424d811a20ac3ed8aac80bf0fb42bc805f038a0c24465423f8cf62aac465421f9552234a10cc5e716f506fe3e98b60836b02ec07e419981de207a0bdc35506ae00320afc6870be60b5200dc5e50c162a8c591400b920a006c00588f1120618c447c83bb025624042b886351176130410c82c30d5d055626d899e82771a1c126412d8bd62d9c2e382f08017006c241817b001623ec2c388ff0b1e22942c0812b037e0a3c31e812d047d002e00581988037057c479400b82f615541fc812b12021f4442a8811120618d43188633117623e4479813b11f600fc0058b6917c60a8c10f88470b32)) (q (ReplayFast.packedGroup 6 0x25a44e68972857f071401c8ae100990abe41d88b316b623a2156cad9025a150214ec31d17850a26053803a84f3024c01d404f8a7a1efc29940118022013c1564045809e011200dc04f0022006a10cc011009e08620e5c011009e072a092c04f00220492042c04f0109032e02780ca84eb0044027829c84cf013c00882f8804b013c012425b809e00442f4424d8022013c4da402d809e00b207dc04f002203ea11ec04f00222e12101c01117d9079e02789de81b3004402780d881b7013c06d41dd809e09e20e7c04f160506d6008804f09d506460278011163d04ee008804f0f6504ce02780110f750236027808c805300440278028825b013c26c411f8022013c58c410b802220aa072c0110d3900160088004814f004434d40998022013c4d140978022013c3644093809e004436240918022013c35140778022013c03b408f809e1b0202dc04f00b5019e02789ba8077013c35c4039809e16a201ac32d086a058a019c95316ca25ba018c58f081900be34383a50bb6003200cc57714bd00460538841023e00bc40280111042024441c8019105a0b5c01880d3013100c60178805012220e416b80111042207400c882d0e32141435487af0f1e20640c888350af22d7c318883c805f0044410881d012220e400c882d006600bc0188039101200d441284bd007620643b48095101a20045328a54807700d44128019105a00ec41a85f3115620f201dc091107215dc0f340358022208440e809110720064416802f006a2d5440c84c1007615542c4858310520eec201874d0f56099c418866d155500ee40e8011104200e44048019105a2d5440c80911072019c40082d90075019e26d887b0c0e195a01dc0911072130400c882d005e00c405d809702160eec36d8829135a026401d836b055d00e60088821003220b401c858f138620c201cc81d012220e401780351032130404784870eba1d3420185710275004640e80911072125c2578be70eca279c008880d00ce0b3416482c30596200440a8809100a00e440c8487011f0eec09d4067892e024441c84af17ce1dac28281ce8023125c40e8091107212bc5f386cd0f5a023c529866d0126209403388150ce220f40088834812719b40488839003220b417a866f102a2a6c41a408f903a023c04980671029024e15d80911072006441682dd05be0b4c40288011012024c172881910c6153c1ad4093892e024441c84af17ce1d9c3a68019105a00bc01a809308d620a42b88b308127024441c88050afa0b745f281331029023e28388248033024441c80e5108200640da812d100220e442080931042205404782c905a62034404824d03b9023e40a812d100220e411e8825011e1eac34a8203101a024c410814b1032159455242038f4626b40e7c03300620aaa047c035006619cc562882905ea023a096c83900322104072812d039e205412d82031049096e0178031099619cc0bb89fd0c8909361b18810847b20e4420801904070d7c40841cf81ca210400c81b5906217b40da412d859a0b7c4068a151029006642088350abe04b400c8801039e2054101823d0c86264416684cb101a019c412423d8cde2094409883c84070d4c40841cf85be19c44ce4019908220d42af812d012620840e7881909be080c11e880500320b5c16e82cb10122054171880c847b210441a80931042073c40c84df0406157c01980351586024c41084df047a2bf4406423d8c86286c161881500722022101c0e50cde19c4412883d102a204c5e2818b0a4a001a0e7c8350abe210407280931042079c4128997101a073c096899d0c8e19c4260883d102a2d5c40e41e787f2131c0be89d913f1073e42080e5059220543f78810836b1be4003866282fb19bc13a413b8c7220a2072c0e5023f202431a883c81cb039441c8841023e157c41a86791079047e07288390cda047c40a82d30c8604b63d586951549047e420867d1079039608f883c8127024c41c883d01ca1564318882881cb039441e411f8cee2102072c0e50c5220e2072c0a7103a12bc3a340a78c6620f2049c507104a188c42040918c5220f2047c6371039020e1b3830f04420c44094806f00ea199404786530105021e283894481070d9c56a80c3025206bc2d686650cf619dc33685ed0bc6056c0b080d5010e18c431a863312da029c04184410752120451983cf0812102c4c4811f0c821e943d589e70d2a15041c5408392da0eac1d183c1094e271c04187a50f56279c34a84871239023e1b38311061e01d456a80c3025206bc2d686650cf619dc2f6822100de058404389590ca6023c1d184a701c9023e4ac8441090228cc0724075844a08840618129084201ba039c2b905660bbc03240718c5204ec4c240538b321d5a028c6230b1a17ec2a68be103c60144557808880a317ec2a588530d3204aa00ec04f003a2d3c023404f809e0d5c43e404f80ea01cc0388053009e01441aa87e3011e15642b5887110f222145548880811f023c33682db011e024442c8673061a21a2048c08f10aa221433687ee811f0144029807100e601d402786c710aa023c42c809110f20b84442408f857e023c04981cf15f6190c3d786ad17020a2442a831906860c3a049c09110f217ac049885905122f24442409390aa04b44248589050e096c58485eb011e078c0f38bb500de024c434850710ca) (q (ReplayFast.packedGroup 6 0xf42d780130b5a01d4111804106860d9c0068423083e09b431b86390cc224f43368a530f4626b415484ff01a2027e05f80aa80ff261c1a58902807b240c4c3803d00060bcc4c3803d000617044bf80131206213c04f807f0d32194442989c4813f003c4c185770af224ac45a811d0cd501fe007894d130e240c01e85c10006213c2448983123203040988651001e260c51186430f5e1ab43d189ad11d624644c3897f120619ac1a18367006a0aa44de800d0a0e071407084430a9203ec45a403d9206261c42785b7007a23ac020800f13062f4c4bf89670026240c4c3834306ca0d9c1a9800d1232288c22182c914361cdc01a87a50f561e8c0cb877d0f3a26b42968bb70552034404f894d01c201fc03b825b0dfa1b8c0ed409f801e261c330869713ca1004088893c80ff003c4c18a3d116a0b2450d87a3135a0aa406887370f5e1ab40fd87ab0f3a2edc3d2877d0a5a00d43fa89bd0276038407f889d073e0ed41d98093125624f409986f3013e1efc08b831d101500f6481898700fe00f207fc559096a191c3d287a30efa26b43f383af03cd01fe0078be905c228fa01ec903130e213c00789671306240c4c388eb007a0d7c0af830712320b2403f88b503fa03fc3d1864502822874597892a81ff07144c389ad054e03161a180d480ff003c481898702be24644b385b7130607d42b987d709461e9431d877d127a14b4088858701fd00f64b3803d1792261a01ec00f130625c42ac88eb04e204c42db80130fea240c4c38a3d116a00f448c82c9143600d43d287a30f5e075c0ea877d135a1ab4297852d055207ec068804106ca0d9c006844300fe253407080df03c101fe09887f51106013403f80ab049a031449e40418cd6261a01ec68706a60c9c14382110dde0c4201ac2c91362286a009c00f1306240c4c38017044a01044d0820107a20b9c475844f0b6e10dc1a1835312320b240098269063200d40e6832b02862344150803d12ce1fac2518bf312e2156450d80f90f46068c4d68a1f15c100f600b8903044a0b9c4d0844f130e0f441a9801304d200d40e681430542080421b832b11a20c6448c845306ca0d0c02088eb0b82000c4bf83f7061222d40e284fc8027003c4818987008223ac4c183d106a6246416489a1002e0894173845306ca0d0c2278201002604fc09c82a1007a1704001897f07ee0c2445a81c51362201a01ec00f089e261c4818353002604fc09c82a11306246416483430b6e259c3f582db0c3600f44b8855914361e943d1877d135a14bc15381a3038a2b8216dc3a5130d0a86007866d0a4628fa095c00f150225741ba86430ab20a844b9400f801e04aa133c65f0739055e0ba82da801f1a840ab800e83c3099c04c4157977a2abc33b86650c02078209eca7515aa04f40ab4035844a017401a41e186ce0d940f0414982920d020abcb9b02ad0af60da82bd070e2e5c18d827886ff04ac4804375977a2612150c64502820c34265892d012a227a0b9ca830b6616bc150845502e50dbe1698bb085f309dc2af86730daa0e1c0a8817502160be21b6c3e900190bce1a980d483d319f43268a05067105ee0f482f302f61f3a1b0c5fd07e60bcc2a581c50aaa1fca0eec1dd06c1082e1a9820a869f19f43f7425f8cfa1be412f40f781ee2c92017c6870c9e00ba18ac1c5139909b6553826c84ab1a4c57582e484231a4c33340758446088403a800d083e1e5412a41898d1e07e4108839503120c52035c34f00d507de34481f716a61984302800c825b037c096436b868e02621b0c2350c2e15042228098867719ec27842358c2e185411a842b00cd08ee10589411335078e1bb823a82db03840ac82a8823b16040f1816d06ce047447e41e3823a2f4419d87fc823b16042fd80310a92152c1b381e302390d76111800c86b701dc39542c7950228b43368901026b0e9455f813484bb075c1a282a683df1ebc35687a3135a0d1c0a7838082a30dfc0a8838683d7225c0a58922831b0bec5774163850e08120abc22515aa2bd40b14123919602ec44c40a181420aa2079c3911579003e0078986819f030c188405188d2016c3aa400f87c2003c02886a0801f003c06789790bf603cc07fc5fb0a9a152c1f583e705ce09740f740cf801e162c1f0404186c60f42007c00f0cfe01042fb85f90d4d01064c9800f8082178c311892b12b6055c44e84c90c560d6c044891912062b5c427800f068623ac3b982c70eb61c5c09182a9134e24f2020c623125603fc4ad8157008225fc31589670ada0d6c0448919001e033c3b9893d0f16134c1e78540808325c435081570c562274495862300821dd4236800e8083014445a804112fe259c2b6862312b6132407f86a90e9a10141e78309038a11b40c6891882af055c1ad8918819f24ac25d85610cea259c0918111148207243ae85b90f3a033c203415787c218b40ab88b500a225e20abc92b0c46256c49e84bb12fe19d407f81f50af6141c4a683e30c56048c088875d0f3a1d3455680cf07fe25e42db85e3079e0c2406a815703d50d6e2368978851302dc05e828886af0d74593423f8ace08fa1aac5010c1626da197c3ef15a10c3618684b316e90c3631f89890c66253217cc21908650bd604b86fb03b10b960fc832e85c7023c3c885be85bb135443d42db82de06d2166c97711960b0c47242cb930a) (ReplayFast.packedGroup 6 0x17b429487eb048e01bc0ad85a5013e129c088403d9206261c009839d06ce010456a80cf0082261c009809f12060e741b3830f044216ac01e4041801e261c00985ed0bf614a404f806d0b3e07d44b8898312fe157c481839d06ce05342f187f50632010403b804f01a203c41cf811d0c8627343d181d503ae26b4154804b06e60c941918349084e234439280a301c9012e0078987002617ec4b889830bda25fc2af804112060e741b3809f13a616ac08e822102c201dc18c85290b3a02b419588d1029203a44e583f501be003c07882a3130e004c2f685fb0a5216741ce804b023613b405b815d127a104424a40ad801e03c44c38013073a027c481836702260fd2051c55f0c8627344e580f90f56075c05981b30f3a1a540ee404f801e027c036804100ee0c644c380130bf625c44c185ed12fe157c481839d06ce178c027832506462d4c46889e901f227340d181c515c219941c782670616165c061404f801e010403b8987002617b42fd85290b3a0fe404f8971130625fc2af8903073a0d9c0a685e30fea246451180e7139a27843d287ab0f3a1a541fa80ad0a260a3c1958427009e06ec4a6404f8efa075c0ea80ff025a0f741ed809101261cec3aa86f308d2184c11880cb009e0efc05a80a2815b003c18c8987002617ec4b889830bda25fc2af8a23008223444e58903073a0d9c48c80e70f561a543d2870b00ee178c4e681d70a52167c2ce809f029a1fd41fa80ad055a129c4a640ad815a02bc05b889d127a060408b40df89ae127a020c00f130e004c2f685fb0a52167c481839d06ce02c4475820d02c20102058c00f0162260a04fc00f130e004c2fd89711306240c1ce83670c02027c082804102c2037a082c00f130e004c2fd8971130617b44bf855f0bc60f3c5ec86950f56240c1ce8367023a190a04fc00f130e240c009839d06ce17ec4b889830bda25fc2af85e3079e2f6434a87ab0c020c3c188822102c204a40ad806f01f623ac04f8647017e12a4250409f801e260c15d82c90586246446883970d1218ec33689fe80db261c4818013073a0d9c04f806d15aa033a036c00f013e03c44818987002617ec4b8839d06ce18044c1806d01bf03ec47580b185920b0c48c832311a101b60078319013e03c44818987002617ec4b88601073a178c4c180770262030c094815b06160cb4136810500da10c4099894d023602fc06f8a8d0826105c254823f16d622d43d2804901462274058808909c624f2099c00f130e004c2f6897f0bf625c4481839d06ce178c4c184a50cca12a43368b6b09ba27343d288b5038a1c2c0d081a303720a5c468413181e2240c4c38013073a0d9c53a8b7f009a129c08dc00f130e004c2fd8971130617b44bf855f073a05342f187f5129a03fc34a87ab0c8e190c0608a1d167612e452481bf113903c60078903130e004c2fd8971130617b44bf855f073a0d9c0a685e30fea274c0b0822506220104026874b01e201dc44e894d09722dac3d5869501ff031c156409f801e14a44c3801312060e741b3809f0b66290c01e830b008201dc07f811b07ea0ea44d48325078a18f208dc00f1306261c00985fb12e2178c2f6897f12060e741b3809f023a137445a8603002e0a8c0f9852916a6040c089832b033a077c1098215023629c2089c9871206004c1ce8367023a0ea40078987002617ec4b889830bda25fc2af839d0756044c21c83c502ba24f4254878c823b19b433240ff801e261c4818013073a0d9c2f68983094e059c0a1806f01fe27a40c18a4881ff003c4c380130bf625c44c185ed12fe157c2f186430f561a5407f8bd880ef261c00985fb12e2240c1ce83670c0223ac07d800f130e23ac18c80130bf625c44c185ed12fe157c1ce814d0c02178c3fa80eb01ea2ccc44e894d0cda030425c89cd0f4a1eac3d781c50efa1a54356838913aa246436a809300ee0d6c37e8b4304c607640b880cb0e5d01060078987002617ec4b889830bda25fc2af8903073a0d9c30085e30576010447580790566071407580f50a862ccc44e894d0d2a19b425c831e8083003c0208982807b003c4c380130bf625c4481839d06ce18044c1831102c204a40ad84a700de03ec475811105760b2448c803d072d04464c380130bf625c405f80ff951a0f041d440fb801e178c4c18b3305660ae433682bb062902fe007894d130e004c2fd8971130617b44bf855f0bc62f6434a87ab0a0e191c0608b7509522cec27a8520813f261c0098903073a0d9c2d5830f001e108400985ab002e14a44c385fb12e2260c2f6897f0abe0e740a686030bc6240c18c832506562464511810311a21e6c16987e1139a1e943d587af038a1c2c34a86ad052e1b645ec86d5149606c44e984a7129a2a341ee81df05460bd203fc5af00ea16b2020c2c9058624644d488d08027004c020403d8d120222009c00f007a16b448185af0446261c1b3800d083e108c136884f11d6260c1a989190592114c1a1801300ea01fc4b386610cda02fc4a680c10f4626b415489bd01a2027c44e40c1801e19b44c18987132a19144bf8685143902fe24f84a709520344548407f801e00f44c18903130e16bc2d6822300fe246442788eb059202fc33086990cd619b431c800d06862344229849f094e12a40688645135e2e7205fc00f129a01fc48c8983130e240c42788eb0592)))) (q (q (ReplayFast.packedGroup 6 0xaa445c4091917e06041e78063118a01844658037119a05c446388c902ce22f402e87c9118602440bc88c08123039c3d586950ce2156422e84bd0f1a0ed428583df022a1d1439e80b50122032c124418180c61424462417989a2127a08ac3df0e7e1d1407281d30121018e000867b022a1992030c0011196059c02e811b00c601820abc467098e19c4219861704de05e41ea850b012e1ad428b815702ee2d2c567417988ce19c41188433098e10141ff8b4b04c105c6318800082cf000433e87ef1175021615d8ba70325015e021811b000223bc19d891a80ab015c02a407f840201fa02ac0550109057e11e87108043008411a415d8aea2aca092c531024900e601c8072802f130400b40198cde006200fc01f0511056e34783368047008c12641538d1e06aa0a4c4d70d0101d6112807482872694057414184d60dd2090c1210145009e01b8026827b07940364077973201da09dca99011104e652380408267281c1ba413194e60dd2060c3350165010e41f811b0576018416982d9111e010c48881990891010e08d8043018203a411d80f08087000408d8043047629ca021c06105a624340988907098e159432087ad0eee1eac3a6879d05b2223c41f81f502362454233844901de2bfc2538909079e192c1ff8405076e010c35886b30d6a1bb4374851702a605e40e580570b7d04c603082d305b2223c099811a80c30d6445e82df1112231408d814b026222fc41f811b038a0aec45e82df111203bc40f8ae90aca19cc09c83cf1586018209cc11b01de129a098c11b107e22f416f8131111104ce0a5844880c31594030413181de0bbc15a412d813e02c402583d30111003e00782c6823b003c166411b801e235a08bc00f055d044e0078b628223003c1654105801e093a040c00f010100ce00780328207003c4334027801e009a07fc00f17ad03ee007825681eb003c5ea40f1801e28b2074c00f1501037e0078a108187003c50040c1801e28fa04ec00f013902fe00783048167003c45940b1801e2562057c00f0fe102b600789168157003c4bb40a3801e23a204fc00f12f9022e00789828113003c4944077801e252a039c00f131101b6007893a80bb003c467404f801e226a025c00f12dd01060078964807b003c4c54039801e095c0a5891e806f00042f688aa802f15c459640138d0a0b12001c00f044d00064bc800f130e240c4c180130bc60e7430185fb0bda0d9c4b8897f0abe00044b38039002e00f431c88d100060ae415981c503e20bac2a189190d2a2d42001c00f130e240c009839d0bf60d9c0008967000600e401e863911a2260c00b804b113a0b644b8860101a2058407a8b33062225343368041006e0f0c495404b81d601ca020c00f130e240c009839d0bf60d9c0008967000600e401e863911a2005c4b885ed008214e402580650b420ae403c804f01d60c94182404b801e260c106859301a203ac07a892b113a085c4a64041801e0c644c3890300260e742fd83670002259c0018039007a18e4468801712e2260c2f6897f0abe178c0d182430382010431b893d00960714103854305661e2407580f513ce1c2c44e808b1299012e00789871206004c1ce83670002259c01e863911a217b44c180791476063c15d8a2316762b22020c209041e01e201ec00112ce18e400788eb0072261c00985fb0002259c4b889830bda25fc2af88d1058600f41d583c3079224ac116893c807b003c01e898311d623441618039130e004c2fd8903073a0d9c000896712e217b44bf855f0bc6010431b830f167616ac33283a90cda0f3c5f84041873a0d9c2f186650cda190c3d586950a820f3c1d484a70b560584189403d801e240c4758319130e004c3018039002e17ec0f9800112ce25c44c185ed12fe157c2f1803d11a20104025804f064a288c08184dd01f222d40d1859303bd013e01c8013130e0e742108af507522d4c1f280888097003c475803d0082240c01c8013130e0e742fd8971130617b44bf855f0bc624ac025832516a6108418383a902fa0f3c4f1404b801e234418c89870026180c01c80170bf607cc4758971130617b44bf855f073a178c48c8a230206137407c89e1116a068c1e78a8d14e203b42534041801e00e44c38013120600044b389830bda25fc1d583c307920f1c495893d064a288c4e7403d801e00e44818013130e00044b385fb12e2260c2f6897f0abe178c191832b1232288c1e38421168e278201cc9870026240c1ce83670002259c01c8a75062200f433281670c7202ac1c780e8807b003c481898700260e741b3803906220c6453a800112ce260c3a58665113a18e4336863711a22a5449e40399206261c009839d02c2030c4c3801312060e741b38665001e19b44c3890300260e741b38ad50002259c2fd8971130617b44bf855f029a178c3fa86390c6e234409e893d16a60e3418389ff141a12f43d287ab0f1a23ac5f889e70d2a0e8459a85430a1200e2000c00f013e14a44c380130bf625c44c185ed12fe157c481839d06ce053430085e30fea00f42db85a70fd60c3c4e9831706320174123815b00de03ec21d88eb016201040618133129a046c05f800107ba012c32380c10952149c186404b8f4a1eac3be86950a5e150c0d182be8083240c4c38013073a0d9c01e85a7061e18042fd897113a60c5c07d88eb0162) (q (ReplayFast.packedGroup 6 0x40444f410380aa0b24476405580aa246a06ec3ed0aa501560a28051020e040c31986430f561a544c0893f026625cc02a80dd0a820f3c31a88d302aa29e444f40dd92e625a449f87f9020e190c3d786ad0f5a1b7c3d586a90f3a1e9438589e70efa0fe428985e50bce18d446981851622016406e88b704ee06a423181510176011206ec1f50202227c262816b0176043c453801c80ab25a4099897300a218cc49f87f9028a041c08186430f4626b43d586950f3a1e94385877d1302135c1fc851311da031c06e81110a8201541e7863511a62c440a78059068e0aa406884a4829f190c3d586950a822b643ce87a50e16279c17e83d90b72007c14d852b091d03764b4814500a2041c08186330c861eac34a8981026625cc47680c7127e1fe43d786ad0f4626b43ce87a50e161df41fc85130bca059402c8347029e07bc01a82a9070a08bc0ea80dd0c1a008c3f341658c6624fc588829e826705145aa8050820f135c4cc803c811b1554501803c80b3024c0ab8059026501460288635026101463198103028a246c4c08969011a253c1ba8633020626042b5893f095e19043d5879d0f4a279c48d87f9028a0fe4289850f114e041c2868050820f18cc49f8375178e18d405e88d2811b0dd42b5894f127e12bc32087af0d5a1e8c3d586a90f3a1e944f387f907f2144c226816511da02344b985e7114e143c049835b177e04ca046c5e306ea15ac25787f90a76096445388b70a1e096c129825116362efc1318107036202320b2c9ad0e16279c1ba856b095e1fe4289816512e6179c125816d012604cc11b829e82cb14ec287816195ca096a0abc0990126019c06583bd0f5104ce3a88132828b0dd43188144828f1b3c1eb8354828b040c496863312d2005c49f413b836a032c30a4051840606d42dd80510c2d04ce0658469036a1862090c4cf12490396007890f0ce62542053c0e5014e0be40db407b898e055c2f384670266048403d4139818e1a7c12e407b80f6145a00dc7af0d5a1eb43bb80cb0b72006c14e8175063a1adc272409d800a0aec00382cf013a01e2099c5b914b1049e21085ac80af0b4c02b41218bca276a08dc23b12f5045e285809881db0d141b5408b82fe03b203bc22105ee01aa003c13300ee046c1a7800706fd01de003808a80df0a1c120868d00ed00560c584db002a1744037408583d2012c12f80aa802b062c00a85d8800f045c00340158d1e02142ee843b0029047654284bd148901be174868f002a11f421d806e822f0b0c00288d281db03b426f8af2810b0a04123820480ef0cf40c6400782e204cc051811716e2001c09d813911d601dc46f817d0f4a279c55e808480ef046c475867d014601dc0c982bb03160e5c1a988d4822f23b401b811c81370cf4120836904a901de08d800106522352003c1330146064c08b804902360aec00382870b320b54343835708e2086c13287090136066c3ab839b0ba6070a003c0010146064c5b8800711be05843188139024201dc042c63311b501de051811b0a0e01dc0f488e2800f045c02480a302360aec0c584ed028e049c0038475031223b43448085072e0a040a28325067d051e0c984ed0266064c513811a802b1a3c1748526800f13b415d81170092046c0c58127145e05943af809511c6059c00a811b08de001a00ac4ed0092106420d8415028e124c2c980151471059e08b804909da0aec08d818b145e05943af809511c60fa4003c007026501de0c9807709be045c02483f90f9a22e454284bd0f4a1eac3d6877d13ce1a543bb80cd02ce145c2238465091602f4148827500b61e5c3058745076a0f7c2a04167950a1e944f384bd03260aec0b487a7024d058628980c3000a19bc57c40c1851e0b5c060410986660c4207bc1610571039e57e84a1177603da05ac34d061e1f0c417839515b608e2048c68d1541020624180b1009e0204068810880f705d40b7827880c3244c339895480bf266c30283f31382129a00ccab9128d00164658019118a0014000805d8cf62aaa00cc005003222fc030816700ba144c02188bd0ce6155432187a3135a163c45183ed01a622e402f84df00c7129406880ed0556217c2164061800a006445f88a31386232a00cc8cb00ba131c1fc81670a26010c45e8673000a14ec3e48037119a15dc23386490f4a1eb43d789e70eee1ab42858509114603541a180190b6e08cc03088c1157a01a428b817505c5018600289f1006e059c16e827c8033131c33985770c921eac3ce807b003209bc12d400580c623144658037119a05c4463805d02ce22f403080e70f5a1ddc3d5874d0f3a23242ac87c9000a055c2f1809101a202d2048c8cb006e23340b888c700ba059c45e806101ce018c46280050a0e230c3d289e7157a23043d6877707f2128426a827c800b05e404885e30009024603188c5119600dc4668171118e01740b388bd00c2039c3d58695119215642a085070121001645d8063118a232c01b88cd02e2231c02e8167117a018407387a3135a1eac34a80010ce223242ac87c90bca179c2858507109e025c3198091117223042a282a503aa117425e878d076a0284002417980c623144658037119a05c4463805d02ce22f403080e70f561a5446485590a0e02442a085e3016b01744658037119a05c44638167117a018407387a3117626b4335884f0686) (ReplayFast.packedGroup 6 0x2e2c55e8b35090e0224008801781a6000a008c04100521c2c3be80a301ae01f40118319032a0dfc008852f0aaa044c05585fb0062152c1b383e7019d00462db80ab0bf616bc10e86cb038a071c2a6858f0165003602b8633001a00e431a805700860144002801100321e944f3870b002e27dc5c5801b121e24444538b35090e156413a80290059006e02880570c6a010c0088017001a001400d823b00321e944f38951160a225424380e5162a11744af89f70f5e1ab43d586950d521e743858963007a23e41b18507128603bc3c382b9115a27cc0e281ad0a8a07fc1d081a50526029a00dc01700ae18d40218011001a0144002801f01e2006a00fc23b00a1006e00c87a513ce229c5c589f70f561a54385803d16ea2c142858abd162a121c01483b506de28940e7850901b607ac04340178c66014400b86331266004449a855900ae03a448489310c6a010c00c87af0d5a1eac34a800d05460144002893900360a7418e85090daa142c1ad401b8c66014431a800500ae010c006801100321e943d5879d0d2a1eb43bb8931121203a449c89330efa1d343ec89350ab2061403d8507125e24dc36f88f3003e019c00d814d073a213a00fcb0d0bc6213a00dc36312121acc10c8543038a01e415c80d101de224405f8177021a07d40234011801a015c028801112a2141c069894280230044028800d0c6a015c11d8043000a006c2fd8b75109e035402f8186803703c432287a513ce2dd4582845d090e06442838121128e2c8444c4011801a015c319801100a1005e01b8936802324c449b8507125e017c06a400d8c6a015c0288633002e00340988011097a2dd2008c055006e03c409e8a1b0f4626b40218005095203ec039891f002224d412e87a50e1624cc4988b0f11e6142c00d831d01f20a640d18509092e025c36b8b490556071457080e68037286c3d189ad04ba1e9449c877d030a1eac34a879d12621f641fc84970036109c2dc8b0d0e6e0bf43f38219034622a404b83ab07660494024874107be15140e28ae1009a0f94197847e8037019c084401187da018a006c03701e2010c002864502061e943d587a30f5e279c3ce8695135a1ab4006803d00362e2c008890f12a223844b1895f0a16142412e8b15003e1f8c08f83b100d2075428381150a89007e18d85151591004607886450f4a279c00d8b8b007a1c2c4538011121a11742438275032200b2008c6450f4a279c4538b8b007a1eac34a870b16ea0dbc22e850b00b62c54243801103221e4c1da8a250b7a142406d849111c60d140e88034803700f407886450f5a1ddc3d586950e9a1e743d2870b0efa24c448488db126624d449c80d700f6006c32287a3135a09743d786ad0f5a1ddc3d2877d02ea141c14e831d0a2e0e1c28483470c1e184404b89e10fce1d04052401b8c8a1e8c4d6825d0f4a1c2c06b87ad0eee1df4284850b0212024c085801b0a2e0a34092837b06fa028414c400d808600dc07886450f4a1c2c4f3877d020600140198b8b162a121c006890f122a00a42b58024801b19143d289e716ea121c0028b8b0bf6040c01b850b003e23844b188f90a12141c4a180590c8a1e8c4d6853b02c21ebc35687ab0f3a2d2c00681b5057a03b41bb80211591007e32287ad0eee2dd428587a513ce121c58a845d160a2e2c38587a30206229c3a7815f076a00a41b7803b00ce007c3698753011a125c07180611116025446c4061935a0184154873703c5023632287a302321cdc1e680618b6e16bc284821d012607443614059811a03d2019c043006e03c449888db11e6141c49780c5001b17ec34c8361052a003200bc0570c66044400b863500ae010c028800500321e943d589e70e161a5408289f717162dd447e811712260184472896112d62c54243803d12ea142c06b88a7076a142406d40198c8a00cc072401780ae18cc088863500ae010c00c810500c2258400b8a6b124a025409140198032015e0288057025601641bf412b80ae02aa06bc1b3063601f202bc05100ae0cec097405780a2017402b88fd0952014433d86330ef61afa02bc05100ae017601f80598cf619841bc839c80af23f4028805910260d0c33d866100ba18d400280570c66045c141803d0886115c32387a50f561e8c3be89e70d2a26b45078937171625d4472896112d6061415480c702ae034406b84a509b6226202cc05d0c6a014400285130c6601641af88fc80b3015c01e86470f4a1eac3be89e70f3a1d3434a8a0f126e2e2c4ba88e512c2251c4b581470a1e031c28689130ce2016202ec05100ba087c47e41178cf204d2084c509022d0416319893680672dac01940e9926219cc484405186ea014431983210c6a014408286330c62010c07486450f4a279c49f895d11a62c1444f8487102e09cc4ae407f80fe0422082c631020a25ec02886330c6a0dd4003860901d21fe448d893f12ba25a419088d3025611740a087a5017a02dc0af878d00520c6c1de81cf144904c646d84bd11bd044649b84bd12a9041602881048207050c3e44055921212f4486405186ea014402a890480a318cc028897b0c6a04c431889690282191c3d2870b13ce234c49f891b0ff218244538b8b04ea0dbc0e7405580a225ec2e1805505d2196c110817280ab170c254868b0cba0ccc23c851c80a318c41ba891b00aa014416f8103021f))) (q (ReplayFast.packedGroup 6 0x1df44f3870b141e25a446988b7127e25cc5c588a714da1fb40e74013802a046c0094015802e004c001800d0b86006c194834d0f7a00540488ad500ea088c09f8b8f01920bfc0f8886e802f0034009868d002e006c194834d0f7a005401182ed01722b4c15c827f0732067c1428228803723f400bc00d0026000c01b85c3120a0ca41a687bd002a024456a8075027e2e3c06482ff00ca03da009c00d1526005a001c6310c6a000a008c20b002623f2001c003001a004400d801f12f5006e006815300e218cc00980270036008200ec20b006e23f2008c0030022003400e801f841623f200ec00312f600460088037106d006e006868d0316026c0b14003801202ac008800906ea017400140118c6a18c4319801b004a25ec014801d003e006c012800d00e200ac48f892112ba25a4496893f157a279c3d286470022001a014c01b004a00a44bd802b801a0a1c2cc868d08ee07e42e180530b620bfc5188a328053007c00d802500420dd200ec01b005218cc00e4029801a062c03782fb09b6056c0d382e4803b006c0068153003e0094010801c804b00bc0064023801a0ca405a402191a624b449f8817113e2a244b9401f8036003400f81e912f5007e006868d0bd6170c158401d86ea0174055401b80120034042801780120dd2002c6310009002600680090cfa00641c94005801a00245498009000a01744ba800d001200140fb86330035001600b8633000a0024006834f11fd006e004800500ba00345b9835311f90016004801b022200245ba8007007a19bc32187a50efa283c00d870b000a24dc08e878d12c200341b981910049006e006867d00331be43688338802f00240f4800c801318d4004401195762412004c631130225a42b5800912ba030c319893f150a1e94385877d0642234c3fc800d06e6004445b80c1003500464c089690ad600244ae80c30c6624fc54287a513ce003400c8017157a24b40088832802f00244ae88d30186227c59c87a513ce005a00dc1b1004900664b489810ad6234c00480c301be1e9438589e70efa001c4ae87f9001a0dcc319893f06422e2c08e80b70f1a00a40124017960a0dc200ac00d069a2f2a008c0ef0022022c180836c8023137c4cf4009801218cc49f84af129e0034262889f098224b40c584a90d1e25ec0a4887700220da4174865904f627c41cc4011801a062c3478520801f0034347806b06622f2c174801c801318c4319800f0c6a006c49f88d30012040400c8a77113d00264b4800912e6003431a88d3130218cc49f87f9001e006c1b980070c8e00cc3d2877d13ce03345c58016801318cc006897b0c6a003c008810102f62d54004401192f6003401f801105d2196403b8330802318cc49f800f12f6003431a88d30036001c32387a513ce2e2c4b488a70f561aa4385877d11da26043fc868f0652004432e85b7002a22dc0d882c1052e2c4c0224015927e003431a88d30062005440b8a4f113d0076008835c8037041c07f401985b2043a007c633001a1a3c007803d12f618d449f8981129e25a44b9801b003200fa00dc8d30ff223b400388470f4a1eac3d1877d13ce1c2c34a89ad019a08dc06389d502ae03840ac8ae680330034194834d0f7a02a45e58ad505da0bac11181f11771003e007897b120a00341a6833105d2003434787bd0152006417680b880330034435868f06520d34198865d03da0a2c35d81ae801f18d4319800d06e6001c00782e904561fe449f8981129e25a4469856b0c8e151c2b487a5017a0ef400bc15f011e00aa007c635000e0034347800f12f625a446981410c8e1e943be803f0652004432e80310b6e2a1c45b4011801a0ca41a8865d062204a40d7400f8c6a001c31980ff0c8e1e944f38302801b18c402886350c66015c006800f002202c403684bb011201cc07d8041015a027c00c814b009600140518007002e05d405e831d162204dc3874017802e04e4057850b0a12055c085809901261dfc03380cb077a10ba00cc4bb012a0222007c00d00a2003c008c0370155003e00680410022012c0288057016218cc036800f015a18d4002809f007a0064019801d05a2013c00f87490ee2000c0a5808908ce006c28b401f801a014431a8005015a0074168804f057618cc02080570162004404f803d0032012c036877d13ce03345c58b35090e09d401185b7015606541bf8363056603ac54e839d024e01fa00ec63300a218d4002800d015a010402b80b10022027c00c806d00421ccc3cc8003003e02c404f800f0a1202b4285804b006602bc0da802d003a019c0278219029604b2019c5b9077a0914453402d819a06cc18d8ab6803b05dc05d89eb01e603f452881b10039008602886330c6a001400680ad0082015c0588011013e00f400c806d13ce1c2c5c58b35090e09d401485b701560a5c18c837f14122ddc0418075073a16b200cc04b00da02bc05180070272007c28585090126005c01d81570f02229a00bc0cd0e1a035a008c051001a02b431a853b002202741bf401180a2015c00686330c6a0014554806d00221b7438a8799002e027c036800f015a007c00c80f500060254040401f817a0c743884019814602c404f85090a160064001401b8776057423381c917b5006629d8041015e02ac2fd8161161a036409d8089012603741a28a1e802302c402080ad13ce) (q (ReplayFast.packedGroup 2 0x160018005001600342e18091001e0ba42f781bc800b000c006801112f5000e31a800d000a19f400c8003015500161ba80038c6218cc002800d003a2dd44198005004a0c8400a8005004a004c003800312d222dc49f897b05e22eac15b87a4802b001401283210026001c0028025000610fc30486470f4a) (ReplayFast.packedGroup 0 0x8003000e0014004805d06e9001e00280090155))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  intro h13 h37 h41 h45 h46 h122 h173
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u62 := (R u61 (R u57 (R u45 Z3111 45) 57) 61)
  have u63 := (R u61 (R u57 (R u45 Z3117 45) 57) 61)
  have u53 := (R u61 (R u57 (R u45 Z3122 45) 57) 61)
  have u29 := (R u61 (R u57 (R u45 Z3124 45) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3943,(R u1 Z16 1),(R u1 Z16 1)⟩,Z975,Z1821,Z2846⟩,⟨⟨(R u71 Z309 71),(R Z4011 u62 62),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1200,Z2062,Z3296⟩,⟨⟨Z528,(R Z4087 u29 29),Z528,Z528⟩,Z1423,(R Z2377 u109 109),Z3512⟩,⟨⟨Z772,(R Z4164 u63 63),Z772,Z772⟩,Z1610,Z2676,Z3780⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3959,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1039,Z1884,Z2908⟩,⟨⟨(R u1 Z370 1),Z4032,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1316 u89 89),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3321⟩,⟨⟨Z576,Z4106,Z576,Z576⟩,(R (R Z1506 u29 29) u62 62),(R Z2484 u111 111),Z3602⟩,⟨(R (R Z840 u89 89) u113 113),(R u1 Z1644 1),Z2698,Z3854⟩⟩,⟨⟨⟨Z161,(R Z3977 u63 63),Z161,Z161⟩,(R u70 Z1097 70),Z1952,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z450,Z4052,Z450,Z450⟩,Z1378,Z2237,Z3378⟩,⟨⟨(R u70 Z670 70),Z4124,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1533,(R (R Z2615 u49 49) u59 59),Z3645⟩,⟨Z892,Z1720,Z2780,Z3901⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3993,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1152 71),Z2019,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z493,Z4070,Z493,Z493⟩,Z1395,Z2259,Z3439⟩,⟨⟨(R u71 Z723 71),(R Z4148 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,Z2653,Z3715⟩,⟨Z926,Z1772,Z2805,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,Z981,Z1829,Z2859⟩,⟨⟨(R u71 Z313 71),Z4016,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1210,(R (R Z2139 u41 41) u46 46),Z3300⟩,⟨⟨Z550,Z4091,Z550,Z550⟩,Z1457,(R u47 (R u45 Z2384 45) 47),Z3546⟩,⟨Z781,Z1617,Z2680,Z3786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3965,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),(R u6 Z1918 6),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u65 Z405 65),Z4037,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1345 u25 25) u59 59),Z2223,Z3335⟩,⟨⟨Z609,Z4110,Z609,Z609⟩,Z1511,Z2541,Z3610⟩,⟨Z850,(R (R Z1687 u105 105) u113 113),Z2736,Z3861⟩⟩,⟨⟨⟨Z187,Z3981,Z187,Z187⟩,(R u7 Z1116 7),(R u47 (R u7 Z1976 7) 47),(R Z3078 u58 58)⟩,⟨⟨Z460,Z4057,Z460,Z460⟩,Z1382,Z2241,Z3385⟩,⟨⟨(R u70 Z679 70),Z4128,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1558 u29 29) u63 63),Z2639,Z3653⟩,⟨Z902,Z1727,Z2784,Z3907⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3999,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,Z2033,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z504,Z4074,Z504,Z504⟩,Z1405,Z2264,Z3471⟩,⟨⟨Z739,(R Z4152 u63 63),Z739,Z739⟩,Z1578,Z2657,Z3722⟩,⟨Z933,Z1777,(R (R Z2832 u53 53) u63 63),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3951 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,Z998,Z1837,Z2875⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4021,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1283,(R u122 Z2155 122),Z3309⟩,⟨⟨Z554,Z4096,Z554,Z554⟩,(R (R Z1477 u89 89) u125 125),(R (R u47 Z2407 47) u63 63),Z3570⟩,⟨Z789,Z1633,Z2687,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3969 u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1073 6),(R u70 Z1935 70),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z425,Z4044,Z425,Z425⟩,(R (R Z1370 u89 89) u123 123),Z2227,Z3351⟩,⟨⟨Z633,Z4115,Z633,Z633⟩,Z1516,(R Z2564 u49 49),Z3614⟩,⟨Z860,Z1698,(R Z2750 u125 125),Z3866⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3985,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1129 7),(R u71 Z1994 71),(R u122 Z3195 122)⟩,⟨⟨Z474,(R Z4061 u62 62),Z474,Z474⟩,Z1387,Z2251,Z3403⟩,⟨⟨(R u7 Z694 7),Z4140,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1563,(R (R Z2644 u113 113) u123 123),Z3689⟩,⟨Z909,Z1749,Z2788,(R Z3911 u29 29)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4003,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1174,Z2043,Z3282⟩,⟨⟨Z513,(R Z4078 u29 29),Z513,Z513⟩,Z1410,Z2272,Z3483⟩,⟨⟨Z751,(R Z4156 u62 62),Z751,Z751⟩,Z1585,Z2661,Z3759⟩,⟨Z947,Z1786,Z2836,Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,Z1849,Z2885⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4027 u53 53),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1292 u25 25) u58 58),(R u47 Z2188 47),Z3317⟩,⟨⟨Z560,(R Z4100 u62 62),Z560,Z560⟩,Z1481,Z2473,Z3577⟩,⟨(R (R Z814 u25 25) u49 49),Z1637,Z2692,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3973,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),(R u70 Z1944 70),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z434,Z4048,Z434,Z434⟩,(R (R Z1374 u89 89) u123 123),Z2233,Z3372⟩,⟨⟨(R u70 Z661 70),Z4119,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1520,(R Z2590 u113 113),Z3620⟩,⟨Z873,Z1705,Z2765,Z3896⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3989,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1144 71),(R Z2005 u111 111),(R u122 Z3201 122)⟩,⟨⟨Z481,Z4065,Z481,Z481⟩,Z1391,Z2255,Z3427⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z4144,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,Z1567,Z2649,Z3708⟩,⟨Z919,Z1758,Z2800,Z3917⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4007,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1184,Z2051,Z3292⟩,⟨⟨Z522,(R Z4083 u29 29),Z522,Z522⟩,Z1417,Z2368,Z3500⟩,⟨⟨Z760,(R (R Z4160 u53 53) u62 62),Z760,Z760⟩,Z1591,Z2665,Z3763⟩,⟨Z954,Z1799,Z2841,(R Z3937 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3944,(R u1 Z17 1),(R u1 Z17 1)⟩,Z976,Z1823,Z2847⟩,⟨⟨(R u71 Z310 71),(R Z4012 u62 62),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1202,Z2117,Z3297⟩,⟨⟨Z534,(R (R Z4088 u29 29) u62 62),Z534,Z534⟩,Z1424,(R Z2378 u109 109),Z3515⟩,⟨⟨Z775,(R Z4165 u62 62),Z775,Z775⟩,Z1611,Z2677,Z3782⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3960,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,Z1890,Z2909⟩,⟨⟨(R (R (R Z391 u13 13) u25 25) u41 41),Z4033,(R (R (R Z391 u13 13) u25 25) u41 41),(R (R (R Z391 u13 13) u25 25) u41 41)⟩,Z1322,(R (R Z2220 u105 105) u123 123),Z3328⟩,⟨⟨Z577,Z4107,Z577,Z577⟩,Z1508,(R Z2485 u111 111),Z3603⟩,⟨Z845,(R u65 Z1670 65),Z2699,Z3858⟩⟩,⟨⟨⟨Z162,(R Z3978 u63 63),Z162,Z162⟩,(R u70 Z1100 70),Z1958,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z451,Z4053,Z451,Z451⟩,Z1379,Z2238,Z3380⟩,⟨⟨(R u70 Z673 70),Z4125,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,(R (R Z2616 u49 49) u59 59),Z3647⟩,⟨Z896,Z1722,Z2781,Z3902⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3994,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1153 71),Z2022,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z496,Z4071,Z496,Z496⟩,Z1402,Z2260,Z3456⟩,⟨⟨(R u71 Z726 71),Z4149,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,Z2654,Z3716⟩,⟨Z928,Z1773,Z2806,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,Z984,Z1830,Z2862⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4017,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1212,(R (R (R Z2140 u41 41) u46 46) u58 58),Z3304⟩,⟨⟨Z551,Z4092,Z551,Z551⟩,Z1462,(R u47 (R u45 Z2386 45) 47),Z3564⟩,⟨Z784,Z1621,Z2681,Z3787⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3966,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1057,(R u6 Z1921 6),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4040,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1346 u25 25) u59 59),Z2224,Z3337⟩,⟨⟨Z612,(R Z4111 u62 62),Z612,Z612⟩,Z1512,Z2560,Z3611⟩,⟨Z854,Z1693,Z2742,Z3862⟩⟩,⟨⟨⟨Z189,Z3982,Z189,Z189⟩,(R u7 Z1118 7),(R u7 Z1977 7),(R u122 Z3090 122)⟩,⟨⟨Z463,(R Z4058 u53 53),Z463,Z463⟩,Z1384,Z2242,Z3386⟩,⟨⟨Z682,Z4129,Z682,Z682⟩,(R (R Z1560 u29 29) u63 63),(R (R Z2641 u113 113) u123 123),Z3654⟩,⟨Z903,Z1733,Z2785,Z3908⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4000,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1168,Z2034,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z506,(R Z4075 u62 62),Z506,Z506⟩,Z1406,Z2266,Z3472⟩,⟨⟨Z745,(R Z4153 u53 53),Z745,Z745⟩,Z1579,Z2658,Z3724⟩,⟨Z939,Z1778,Z2833,(R Z3929 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3952 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,Z1846,Z2880⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4024,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1286,Z2161,Z3310⟩,⟨⟨Z557,(R Z4097 u53 53),Z557,Z557⟩,(R Z1478 u125 125),Z2435,Z3572⟩,⟨Z790,Z1634,Z2689,Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3970 u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1074 6),(R u70 Z1938 70),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z427,Z4045,Z427,Z427⟩,(R (R Z1371 u89 89) u123 123),Z2229,Z3352⟩,⟨⟨(R u6 Z644 6),Z4116,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,(R (R Z2565 u49 49) u58 58),Z3615⟩,⟨Z863,Z1699,(R (R Z2751 u113 113) u125 125),Z3868⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3986,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1130 7),(R u71 Z1997 71),(R u122 Z3196 122)⟩,⟨⟨Z477,(R Z4062 u63 63),Z477,Z477⟩,Z1388,Z2252,Z3422⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z4141,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1564,(R (R Z2646 u113 113) u123 123),Z3690⟩,⟨Z911,Z1751,Z2790,(R Z3912 u29 29)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4004,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1176,Z2045,Z3283⟩,⟨⟨Z516,(R Z4079 u29 29),Z516,Z516⟩,Z1411,Z2275,Z3488⟩,⟨⟨Z752,(R Z4157 u63 63),Z752,Z752⟩,Z1587,Z2662,Z3760⟩,⟨Z950,Z1789,Z2837,Z3934⟩⟩⟩,⟨⟨⟨⟨Z35,Z3956,Z35,Z35⟩,Z1003,Z1850,Z2896⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4029,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1293 u25 25) u58 58),(R (R Z2194 u41 41) u59 59),Z3318⟩,⟨⟨Z561,(R Z4101 u63 63),Z561,Z561⟩,Z1492,Z2478,Z3578⟩,⟨(R u65 Z821 65),Z1638,Z2693,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3974,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),(R u70 Z1947 70),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z437,(R Z4049 u29 29),Z437,Z437⟩,Z1375,Z2234,Z3373⟩,⟨⟨(R u70 Z664 70),Z4120,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1522,Z2594,Z3641⟩,⟨Z875,Z1707,Z2766,Z3897⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3990,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),Z2011,(R u122 Z3203 122)⟩,⟨⟨Z484,Z4066,Z484,Z484⟩,Z1392,Z2256,Z3432⟩,⟨⟨(R u71 Z714 71),(R Z4145 u62 62),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1569,Z2650,Z3710⟩,⟨Z921,Z1760,Z2801,Z3918⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4008,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1191,Z2054,Z3293⟩,⟨⟨Z524,(R Z4084 u29 29),Z524,Z524⟩,Z1418,Z2369,Z3501⟩,⟨⟨Z761,(R (R Z4161 u53 53) u63 63),Z761,Z761⟩,Z1595,Z2666,Z3775⟩,⟨Z955,Z1800,Z2843,(R Z3938 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3945,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z977,Z1824,Z2849⟩,⟨⟨(R u71 Z311 71),(R Z4013 u63 63),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1204,Z2132,Z3298⟩,⟨⟨Z538,(R (R Z4089 u29 29) u63 63),Z538,Z538⟩,Z1427,(R Z2380 u109 109),Z3517⟩,⟨⟨Z777,(R Z4166 u63 63),Z777,Z777⟩,Z1612,Z2678,Z3783⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3963,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,(R (R Z1900 u69 69) u109 109),Z2910⟩,⟨⟨(R u65 Z396 65),(R Z4034 u29 29),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1339,(R (R Z2221 u111 111) u123 123),Z3331⟩,⟨⟨Z578,(R Z4108 u53 53),Z578,Z578⟩,Z1509,(R Z2486 u111 111),Z3608⟩,⟨Z847,(R u65 Z1673 65),Z2729,Z3859⟩⟩,⟨⟨⟨Z163,Z3979,Z163,Z163⟩,(R u70 Z1102 70),(R u7 Z1965 7),(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z454,Z4055,Z454,Z454⟩,Z1380,Z2239,Z3382⟩,⟨⟨(R u70 Z676 70),Z4126,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1539,(R (R Z2618 u49 49) u59 59),Z3651⟩,⟨Z898,Z1724,Z2782,Z3904⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3995,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1155 71),Z2025,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z501,(R Z4072 u53 53),Z501,Z501⟩,Z1403,Z2261,Z3469⟩,⟨⟨(R u71 Z729 71),Z4150,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1575,Z2655,Z3718⟩,⟨Z929,Z1774,Z2812,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,Z986,Z1831,Z2863⟩,⟨⟨Z315,(R Z4018 u29 29),Z315,Z315⟩,Z1213,(R (R Z2141 u41 41) u58 58),Z3305⟩,⟨⟨Z552,Z4094,Z552,Z552⟩,Z1468,(R u47 (R u45 Z2393 45) 47),Z3568⟩,⟨Z786,Z1626,Z2682,Z3789⟩⟩,⟨⟨⟨Z88,Z3967,Z88,Z88⟩,(R u6 Z1069 6),(R u6 Z1924 6),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z421,Z4041,Z421,Z421⟩,Z1353,Z2225,Z3339⟩,⟨⟨Z618,(R Z4112 u63 63),Z618,Z618⟩,Z1513,(R (R Z2562 u49 49) u58 58),Z3612⟩,⟨Z856,Z1695,(R (R Z2747 u113 113) u125 125),Z3863⟩⟩,⟨⟨⟨Z190,Z3983,Z190,Z190⟩,(R u7 Z1120 7),(R u47 (R u7 Z1978 7) 47),Z3096⟩,⟨⟨Z466,Z4059,Z466,Z466⟩,Z1385,Z2243,Z3388⟩,⟨⟨Z686,(R Z4130 u62 62),Z686,Z686⟩,Z1561,(R (R Z2642 u113 113) u123 123),Z3656⟩,⟨Z905,Z1744,Z2786,Z3909⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4001,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1170,Z2038,Z3264⟩,⟨⟨Z507,(R Z4076 u63 63),Z507,Z507⟩,Z1407,Z2267,Z3477⟩,⟨⟨Z746,Z4154,Z746,Z746⟩,Z1581,Z2659,Z3756⟩,⟨Z942,Z1780,Z2834,(R Z3930 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,Z1847,Z2881⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4025,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1290 u25 25),(R Z2165 u105 105),Z3315⟩,⟨⟨Z558,Z4098,Z558,Z558⟩,(R (R Z1479 u89 89) u125 125),(R u47 Z2444 47),Z3574⟩,⟨Z792,Z1635,Z2690,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3971,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1076 6),(R u70 Z1940 70),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z428,(R Z4046 u62 62),Z428,Z428⟩,(R (R Z1372 u89 89) u123 123),Z2231,Z3353⟩,⟨⟨(R u6 Z650 6),Z4117,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1518,(R u122 Z2578 122),Z3616⟩,⟨Z866,Z1701,(R (R Z2752 u113 113) u125 125),Z3875⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3987 u29 29),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1139 71),(R u71 Z2000 71),(R u122 Z3197 122)⟩,⟨⟨Z478,(R Z4063 u29 29),Z478,Z478⟩,Z1389,Z2253,Z3424⟩,⟨⟨(R u7 Z703 7),(R Z4142 u53 53),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1565,Z2647,Z3696⟩,⟨Z913,Z1752,Z2793,Z3914⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4005 u53 53),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1178,Z2048,Z3284⟩,⟨⟨Z519,(R Z4080 u29 29),Z519,Z519⟩,Z1412,Z2366,Z3489⟩,⟨⟨Z755,(R Z4158 u53 53),Z755,Z755⟩,Z1589,Z2663,Z3761⟩,⟨Z951,Z1795,Z2839,(R Z3935 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3957,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1004,Z1851,Z2906⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4030 u62 62),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1294 u25 25) u58 58),Z2205,Z3319⟩,⟨⟨Z574,Z4102,Z574,Z574⟩,Z1493,(R Z2482 u111 111),Z3579⟩,⟨(R u65 Z824 65),Z1639,Z2694,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3975 u62 62),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),(R u70 Z1949 70),(R u122 Z2998 122)⟩,⟨⟨Z440,Z4050,Z440,Z440⟩,Z1376,Z2235,Z3375⟩,⟨⟨(R u70 Z667 70),(R Z4121 u62 62),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1523,Z2604,Z3642⟩,⟨Z882,Z1710,(R (R Z2777 u53 53) u62 62),Z3898⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3991,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),Z2016,(R Z3208 u125 125)⟩,⟨⟨Z486,Z4067,Z486,Z486⟩,Z1393,Z2257,Z3433⟩,⟨⟨(R u71 Z717 71),(R Z4146 u63 63),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1570,Z2651,Z3712⟩,⟨Z923,Z1763,Z2802,Z3920⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4009,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1194,Z2059,Z3294⟩,⟨⟨Z526,(R (R Z4085 u29 29) u53 53),Z526,Z526⟩,Z1420,Z2371,Z3505⟩,⟨⟨Z768,Z4162,Z768,Z768⟩,Z1601,Z2667,Z3776⟩,⟨Z958,Z1812,Z2844,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,Z1825,Z2850⟩,⟨⟨(R u71 Z312 71),(R Z4014 u63 63),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1207,(R (R (R Z2138 u41 41) u46 46) u58 58),Z3299⟩,⟨⟨Z540,Z4090,Z540,Z540⟩,Z1456,(R u47 (R u45 Z2383 45) 47),Z3524⟩,⟨⟨Z778,(R (R Z4167 u62 62) u63 63),Z778,Z778⟩,Z1613,Z2679,Z3784⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3964,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),Z1905,Z2911⟩,⟨⟨(R u65 Z399 65),Z4035,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1344 u25 25) u59 59),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3333⟩,⟨⟨Z579,Z4109,Z579,Z579⟩,Z1510,Z2487,Z3609⟩,⟨Z849,(R u65 Z1679 65),Z2730,Z3860⟩⟩,⟨⟨⟨Z164,Z3980,Z164,Z164⟩,(R u70 Z1103 70),(R u47 (R u7 Z1967 7) 47),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,Z1381,Z2240,Z3384⟩,⟨⟨(R u70 Z677 70),(R Z4127 u53 53),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1540,(R Z2619 u59 59),Z3652⟩,⟨Z900,Z1725,Z2783,Z3906⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3996,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1156 71),Z2028,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z503,Z4073,Z503,Z503⟩,Z1404,Z2262,Z3470⟩,⟨⟨(R Z735 u111 111),(R Z4151 u62 62),(R Z735 u111 111),(R Z735 u111 111)⟩,Z1576,Z2656,Z3721⟩,⟨Z931,Z1775,Z2813,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,Z1832,Z2869⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4019,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1269,(R (R (R Z2142 u41 41) u46 46) u58 58),Z3306⟩,⟨⟨Z553,Z4095,Z553,Z553⟩,(R (R Z1476 u89 89) u125 125),(R u47 (R u45 Z2395 45) 47),Z3569⟩,⟨Z787,Z1629,Z2683,Z3811⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3968,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1071 6),(R (R Z1926 u37 37) u46 46),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z424,Z4042,Z424,Z424⟩,Z1365,Z2226,Z3341⟩,⟨⟨(R (R Z628 u69 69) u109 109),Z4113,(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,Z1514,(R (R Z2563 u49 49) u58 58),Z3613⟩,⟨Z858,Z1696,(R (R Z2748 u113 113) u125 125),Z3864⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3984,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1127 7),(R u71 Z1988 71),(R Z3103 u123 123)⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,Z1386,Z2250,Z3390⟩,⟨⟨(R u7 Z691 7),(R Z4131 u63 63),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1562,(R Z2643 u113 113),Z3674⟩,⟨Z907,Z1746,Z2787,Z3910⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4002,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1172,Z2042,Z3281⟩,⟨⟨Z510,(R Z4077 u29 29),Z510,Z510⟩,Z1409,Z2268,Z3479⟩,⟨⟨Z749,Z4155,Z749,Z749⟩,Z1584,Z2660,Z3757⟩,⟨Z945,Z1783,Z2835,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3954,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,Z1848,Z2884⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4026,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1291 u25 25) u58 58),Z2170,Z3316⟩,⟨⟨Z559,Z4099,Z559,Z559⟩,(R (R Z1480 u89 89) u125 125),(R Z2461 u46 46),Z3575⟩,⟨(R u1 Z795 1),Z1636,Z2691,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3972,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1077 6),(R u70 Z1941 70),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z431,(R Z4047 u63 63),Z431,Z431⟩,(R Z1373 u123 123),Z2232,Z3355⟩,⟨⟨(R (R Z656 u13 13) u46 46),(R Z4118 u53 53),(R (R Z656 u13 13) u46 46),(R (R Z656 u13 13) u46 46)⟩,Z1519,(R u122 Z2585 122),Z3619⟩,⟨Z868,Z1704,Z2753,Z3881⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3988 u29 29),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1142 71),(R u71 Z2003 71),Z3200⟩,⟨⟨Z480,Z4064,Z480,Z480⟩,Z1390,Z2254,Z3425⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z4143,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1566,Z2648,Z3707⟩,⟨Z916,Z1754,Z2794,Z3916⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4006 u53 53),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1181,Z2049,Z3291⟩,⟨⟨Z521,(R Z4082 u29 29),Z521,Z521⟩,Z1415,Z2367,Z3491⟩,⟨⟨Z758,(R Z4159 u53 53),Z758,Z758⟩,Z1590,Z2664,Z3762⟩,⟨Z952,Z1798,Z2840,(R Z3936 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3958,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R Z1028 u5 5) u29 29) u53 53),Z1881,Z2907⟩,⟨⟨Z368,(R Z4031 u63 63),Z368,Z368⟩,(R u122 Z1315 122),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3320⟩,⟨⟨Z575,Z4105,Z575,Z575⟩,(R (R Z1505 u29 29) u62 62),(R Z2483 u111 111),Z3598⟩,⟨(R u65 Z830 65),Z1640,Z2695,Z3830⟩⟩,⟨⟨⟨Z141,(R Z3976 u62 62),Z141,Z141⟩,(R u70 Z1095 70),(R u70 Z1951 70),Z3052⟩,⟨⟨Z448,Z4051,Z448,Z448⟩,Z1377,Z2236,Z3376⟩,⟨⟨(R u70 Z668 70),(R Z4122 u63 63),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1532,Z2613,Z3644⟩,⟨Z886,Z1715,(R (R Z2778 u53 53) u62 62),Z3900⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3992,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),Z2017,Z3246⟩,⟨⟨Z490,Z4069,Z490,Z490⟩,Z1394,Z2258,Z3437⟩,⟨⟨(R u71 Z720 71),Z4147,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1571,Z2652,Z3713⟩,⟨Z925,Z1768,Z2804,Z3923⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4010,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1198,Z2061,Z3295⟩,⟨⟨Z527,(R Z4086 u29 29),Z527,Z527⟩,Z1421,(R Z2376 u109 109),Z3509⟩,⟨⟨Z771,(R Z4163 u62 62),Z771,Z771⟩,Z1609,Z2675,Z3778⟩,⟨Z973,Z1820,Z2845,Z3941⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
