import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s1473399 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (lf 105564995961004) (lf 14966972615) (lf 68726792429645)) (node (node (lf 10604445847) (lf 105565196386356) (lf 10604445847) (lf 10604445847)) (lf 33539064504365) (lf 53332287332425) (lf 9445818463007429755056)) (node (lf 6375612447) (lf 106115691323553) (lf 123709890928797) (lf 8658067569)) (node (lf 10994520702001000833058) (lf 114912455598217) (lf 107598678076773038304280644) (lf 3244331))) (node (node (node (lf 647199) (lf 3359091) (lf 647199) (lf 647199)) (lf 33538930286629) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 7969822186296669536392) (lf 131953878499386) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557187741) (lf 52233044189211) (lf 7852564533)) (node (lf 53330676293661) (lf 6644342851) (lf 6510338079) (lf 17248952545)) (node (lf 1417261) (lf 113813212455107) (lf 7449944135) (lf 3359035))) (node (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (lf 1396149973103820838) (lf 1744981) (lf 909391)) (node (node (lf 102815008776339) (lf 138551887888456) (lf 102815008776339) (lf 102815008776339)) (lf 9298023808194401697948) (lf 120960977551514) (lf 8389615675)) (node (lf 2885984291) (lf 112713432342723) (lf 70925010329693) (lf 3547567)) (node (lf 12685025453) (lf 6241787981) (lf 132506789388489) (lf 3342667))) (node (node (node (lf 117110136316053) (lf 125354526933016) (lf 117110136316053) (lf 117110136316053)) (lf 34638710399019) (lf 5973368855) (lf 141303419363561)) (node (node (lf 6241624093) (lf 128658162139236) (lf 6241624093) (lf 6241624093)) (lf 106115691405487) (lf 68725987057693) (lf 141304224653533)) (node (lf 125906229436579) (lf 598087) (lf 9445746397716005191840) (lf 3227925)) (node (lf 12819243183) (lf 8707854109071898132676) (lf 130857723322538) (lf 3539287)))) (node (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (lf 434227) (lf 1712209) (lf 139104396091627)) (node (node (lf 31337759301653) (lf 123157382692916) (lf 31337759301653) (lf 31337759301653)) (lf 68723570860061) (lf 123709622493385) (lf 958515)) (node (lf 10805829783) (lf 106115557105825) (lf 139103053717661) (lf 8657969217)) (node (lf 102815948431523) (lf 8560262142083443769540) (lf 107598678076771388835266596) (lf 3260721))) (node (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (lf 93091568025196665124454420) (lf 1080978823360118984) (lf 9298240007368016167084)) (node (node (lf 32437673631771) (lf 119859653066816) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 104576584825608357357961290) (lf 2105529)) (node (lf 123705863954589) (lf 13624713411) (lf 6376087631) (lf 1157563658807279808)) (node (lf 7315234859) (lf 129207314784459) (lf 6644359207) (lf 3350935))) (node (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (lf 1396149972701069334) (lf 102762974726248130400632852) (lf 131957436268750)) (node (node (lf 837756402579759250) (lf 128657088397396) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 53332555817037) (lf 8255266907)) (node (lf 6644129827) (lf 125907840311491) (lf 123710025212121) (lf 3195149)) (node (lf 15906349229) (lf 7315628109) (lf 59930565173323) (lf 3211601))) (node (node (node (lf 954862087250813074) (lf 1474612) (lf 954862087250813074) (lf 954862087250813074)) (lf 105016045559979) (lf 1540282755513466950) (lf 132507057856721)) (node (node (lf 14832345243) (lf 138554169589866) (lf 14832345243) (lf 14832345243)) (lf 864796144299262110) (lf 105181121531399715726917660) (lf 140754468831420)) (node (lf 125356406513826) (lf 13423403202) (lf 827491) (lf 3490073)) (node (lf 12819226791) (lf 5302214727) (lf 1941613) (lf 3277149)))) (node (node (node (node (lf 1245321) (lf 3457387) (lf 1245321) (lf 1245321)) (lf 483379) (lf 62128917192777) (lf 130307900350669)) (node (node (lf 101715094462601) (lf 138550545711156) (lf 101715094462601) (lf 101715094462601)) (lf 68723839311917) (lf 119311307448473) (lf 811091)) (node (lf 12819095707) (lf 9445602264933595545760) (lf 9298167940976811278492) (lf 70926889394241)) (node (lf 129204361715875) (lf 8560262142083443769480) (lf 128108474179749) (lf 3473717))) (node (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 103366442524836) (lf 6107603027) (lf 9298240007367613317292)) (node (node (lf 10404368998033204142098) (lf 131954281152576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557138589) (lf 122610379350219) (lf 17248887001)) (node (lf 123705863938201) (lf 46734143692867) (lf 123710025195727) (lf 3219847)) (node (lf 4094009381) (lf 981897982156300482) (lf 1612349146718060582) (lf 3547567))) (node (node (node (lf 10182981046451145187346) (lf 1245208) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 4362543129) (lf 121510599237829) (lf 1974385)) (node (node (lf 1946378261) (lf 125358956118106) (lf 1946378261) (lf 1946378261)) (lf 532543) (lf 68725718605909) (lf 70926889492573)) (node (lf 93469629776035) (lf 125908377215173) (lf 123710025179345) (lf 3326221)) (node (lf 3288719399) (lf 14832738507) (lf 109411845445267746617638954) (lf 3424597))) (node (node (node (lf 1677910035) (lf 1736788) (lf 1677910035) (lf 1677910035)) (lf 104466222637226) (lf 1540282755110715414) (lf 141303419314385)) (node (lf 12684861589) (lf 96718788228421268288241712) (lf 123709890977949) (lf 8657952863)) (node (lf 319523) (lf 44535120453701) (lf 876643) (lf 3244315)) (node (lf 1450033) (lf 7449862223) (lf 68726792478821) (lf 3408225)))) (node (node (node (node (lf 1679517) (lf 3408241) (lf 1679517) (lf 1679517)) (lf 3959840787) (lf 123709085573321) (lf 139104396091621)) (node (node (lf 101715631349897) (lf 119859250413626) (lf 101715631349897) (lf 101715631349897)) (lf 95507501207548606221221916) (lf 15101272217) (lf 8389566565)) (node (lf 14966841503) (lf 1597507) (lf 6510338139) (lf 17249050817)) (node (lf 1053937981860438178) (lf 58829979623499) (lf 1062977070777794724) (lf 3408183))) (node (node (node (lf 3422773267) (lf 3416479) (lf 3422773267) (lf 3422773267)) (lf 846777897163456660) (lf 680003) (lf 925807)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 139100905971885) (lf 122060556427466) (lf 140753059381432)) (node (lf 1008894837821505688) (lf 55531042054213) (lf 123160269275294) (lf 3350935)) (node (lf 11611234469) (lf 5167996997) (lf 7047258185) (lf 3424585))) (node (node (node (lf 117108525670547) (lf 109961363914776) (lf 117108525670547) (lf 117108525670547)) (lf 12416622745) (lf 120960776315028) (lf 132507192107241)) (node (node (lf 4093911069) (lf 125359358771296) (lf 4093911069) (lf 4093911069)) (lf 4228341807) (lf 53332555767885) (lf 114852675792889672658288700)) (node (lf 1315079681447600162) (lf 1026937276696404162) (lf 123709890961617) (lf 3260687)) (node (lf 4228243495) (lf 15906513101) (lf 131407546245291) (lf 3408215))) (node (node (node (lf 253975) (lf 1917034) (lf 253975) (lf 253975)) (lf 104466155389082) (lf 5973385241) (lf 9445818464107210014896)) (node (lf 1302559) (lf 141300197744829) (lf 139103053766861) (lf 1720445434587758654)) (node (lf 1400875) (lf 110514274869385) (lf 7181459491) (lf 3178789)) (node (lf 106114751783085) (lf 16040730831) (lf 62129722662989) (lf 3375461))))) (node (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (lf 131953275027628) (lf 16040714439) (lf 68726792429613)) (node (node (lf 10604437650) (lf 109963242962996) (lf 10604437650) (lf 10604437650)) (lf 33539064504349) (lf 53332287332377) (lf 1007733)) (node (lf 2080595991) (lf 141300197744817) (lf 139103322218701) (lf 8658067553)) (node (lf 10994736874783114616866) (lf 128107668906181) (lf 107598678076773038304280612) (lf 3260715))) (node (node (node (lf 647215) (lf 3391859) (lf 647215) (lf 647215)) (lf 93091568025198314593337380) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139101174472891) (lf 51133398278171) (lf 7852433461)) (node (lf 53330676293657) (lf 5033746499) (lf 6510338127) (lf 17248952513)) (node (lf 3288703019) (lf 120410416455883) (lf 7449944103) (lf 3391803))) (node (node (node (lf 84672462880915) (lf 3359103) (lf 84672462880915) (lf 84672462880915)) (lf 1396149973103820822) (lf 51132995624981) (lf 909359)) (node (node (lf 120407194820755) (lf 119860995244116) (lf 120407194820755) (lf 120407194820755)) (lf 9298023808194401632412) (lf 122060489179290) (lf 1007723)) (node (lf 2886000675) (lf 117111478853827) (lf 106390194929471084095537232) (lf 3383707)) (node (lf 15906250925) (lf 7315529805) (lf 15638241481) (lf 3391821))) (node (node (node (lf 117110136348821) (lf 128653061865496) (lf 117110136348821) (lf 117110136348821)) (lf 94905178124558541550665770) (lf 6376071191) (lf 132507192074449)) (node (node (lf 10805813403) (lf 131956697071716) (lf 10805813403) (lf 10805813403)) (lf 106115691405471) (lf 68725718556749) (lf 141304224522429)) (node (lf 125906229502117) (lf 581699) (lf 9445746397716005126304) (lf 3277077)) (node (lf 16040468655) (lf 5436465223) (lf 1071986469458493610) (lf 3391835)))) (node (node (node (node (lf 1597603) (lf 3506535) (lf 1597603) (lf 1597603)) (lf 3959857203) (lf 62128917192783) (lf 132507057873101)) (node (node (lf 48932092846101) (lf 125356405981236) (lf 48932092846101) (lf 48932092846101)) (lf 35738221977645) (lf 15101272277) (lf 1007715)) (node (lf 12819112095) (lf 141300197728417) (lf 9298167940976811344076) (lf 8657838145)) (node (lf 129204227498147) (lf 7969930299079227113608) (lf 107598678076773038304034852) (lf 3375413))) (node (node (node (lf 1695919) (lf 3539315) (lf 1695919) (lf 1695919)) (lf 103916265447573) (lf 1080987069898670284) (lf 8855504637150434525356)) (node (node (lf 50031738724379) (lf 123158187999296) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021037) (lf 104576584825608357357961242) (lf 1908953)) (node (lf 123705863954585) (lf 13624729795) (lf 6376087583) (lf 3162371)) (node (lf 3288703013) (lf 120410416439491) (lf 7449665575) (lf 3375425))) (node (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (lf 1515577) (lf 102762974708232082422267924) (lf 131957436268718)) (node (node (lf 981871590655615122) (lf 131955623329876) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362592315) (lf 68725987057755) (lf 8255266875)) (node (lf 11208532131) (lf 125908377182403) (lf 123710025212113) (lf 3244301)) (node (lf 8707709976289488486564) (lf 100344827939109294114947140) (lf 59930565173291) (lf 3342673))) (node (node (node (lf 954862087519248530) (lf 1523770) (lf 954862087519248530) (lf 954862087519248530)) (lf 105016045559963) (lf 1540282755513466902) (lf 132507057856689)) (node (node (lf 10805813397) (lf 138554572243056) (lf 10805813397) (lf 10805813397)) (lf 105565935485086) (lf 123709890978005) (lf 140754468700348)) (node (lf 1026919682631049378) (lf 13826064583) (lf 7181475939) (lf 3522841)) (node (lf 16040452263) (lf 6375989323) (lf 62129722712165) (lf 3342685)))) (node (node (node (node (lf 1638537) (lf 3342701) (lf 1638537) (lf 1638537)) (lf 417827) (lf 12396644407632502292552) (lf 130307900350637)) (node (node (lf 119307817394325) (lf 105565599039546) (lf 119307817394325) (lf 119307817394325)) (lf 68723839311901) (lf 14564368537) (lf 811059)) (node (lf 14966579355) (lf 9445602264933595480224) (lf 9298154428528259072156) (lf 70926084087873)) (node (lf 129205167055019) (lf 8560262142083443753096) (lf 130307497435301) (lf 3506485))) (node (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 103366442524820) (lf 5704933443) (lf 1957999)) (node (node (lf 10404369013426501156891) (lf 138551351017536) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139101174472885) (lf 122610379350171) (lf 17248886969)) (node (lf 123708011454621) (lf 55531042021443) (lf 123710025195679) (lf 3227907)) (node (lf 7315234853) (lf 1053955576194228418) (lf 1612349146315407398) (lf 3178821))) (node (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (lf 35737953542169) (lf 119311307415701) (lf 111225898279995991999184976)) (node (node (lf 4093878299) (lf 128657491050586) (lf 4093878299) (lf 4093878299)) (lf 4362592303) (lf 51133398294557) (lf 68726792364093)) (node (lf 1351717) (lf 125908377247941) (lf 123710025179297) (lf 3162383)) (node (lf 4228259887) (lf 15906480331) (lf 109412288176133265261412394) (lf 3473749))) (node (node (node (lf 2080579607) (lf 1785946) (lf 2080579607) (lf 2080579607)) (lf 104466222637210) (lf 1777753) (lf 141303419314353)) (node (lf 14832345237) (lf 96718788228421268288241696) (lf 121510733455565) (lf 8657821759)) (node (lf 385063) (lf 40136939708425) (lf 811075) (lf 3277083)) (node (lf 62126769446957) (lf 100949364644900102929465414) (lf 59930565189709) (lf 3440993)))) (node (node (node (node (lf 1679533) (lf 3441009) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 132505178595529) (lf 132507057823949)) (node (node (lf 6789122479188201341064) (lf 123157785346106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 95509714830349899919622172) (lf 14564270233) (lf 8389566549)) (node (lf 8191210140627843104918) (lf 4765294659) (lf 6510338139) (lf 141304224686305)) (node (lf 1053944579064430763) (lf 58829979607107) (lf 127558718357668) (lf 3424567))) (node (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228276247) (lf 679955) (lf 7584211023)) (node (node (lf 102814874558611) (lf 125357748158536) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971869) (lf 999920078253801626) (lf 1024123)) (node (lf 1008911880453079196) (lf 55531042086981) (lf 122610177917086) (lf 3449251)) (node (lf 12684992683) (lf 6241755211) (lf 7584161865) (lf 3490121))) (node (node (node (lf 117110136283283) (lf 116558433779736) (lf 117110136283283) (lf 117110136283283)) (lf 12953526425) (lf 118761551593620) (lf 141303419363565)) (node (node (lf 6241394717) (lf 128657893703776) (lf 6241394717) (lf 6241394717)) (lf 4228341791) (lf 68725987057749) (lf 114852675792889672121417788)) (node (lf 1315106069726666786) (lf 1026937276964839618) (lf 123709890896033) (lf 3326223)) (node (lf 7449600047) (lf 14832738501) (lf 130307900137643) (lf 3424599))) (node (node (node (lf 87421443301523) (lf 1966192) (lf 87421443301523) (lf 87421443301523)) (lf 1548349) (lf 6510288969) (lf 8892402629997261095088)) (node (lf 2214846491) (lf 106115691389105) (lf 139103053766813) (lf 1720445433782452286)) (node (lf 58827831877675) (lf 114912455614601) (lf 1876069) (lf 3227941)) (node (lf 132503030849709) (lf 13893198023) (lf 62129722662957) (lf 3391845))))) (node (node (node (node (node (lf 141841429446674) (lf 3408231) (lf 141841429446674) (lf 141841429446674)) (lf 131954281685166) (lf 16040845519) (lf 110016382146554406048989228)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 48933972287513) (lf 958563)) (node (lf 6375858207) (lf 106115557171377) (lf 139103322218653) (lf 8658067521)) (node (lf 102816082665643) (lf 128106595131529) (lf 107598382910851810972958756) (lf 3309867))) (node (node (node (lf 148439304618014) (lf 3424627) (lf 148439304618014) (lf 148439304618014)) (lf 93091568025198314593337364) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 7969822190145161560200) (lf 109964048269376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665325) (lf 51133398212635) (lf 2105577)) (node (lf 10625612834976808796184) (lf 6644359235) (lf 6510338079) (lf 17248821441)) (node (lf 3020251173) (lf 120410282221763) (lf 7449894983) (lf 3522875))) (node (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 1396146674166186006) (lf 102762974726248130400632900) (lf 132507192090831)) (node (node (lf 120409073901723) (lf 123159530176596) (lf 120409073901723) (lf 120409073901723)) (lf 9298010295745849426076) (lf 1810525) (lf 1007707)) (node (lf 3422871587) (lf 125907571876035) (lf 106390194929471084095537184) (lf 3178761)) (node (lf 12684992677) (lf 6241755205) (lf 16175145161) (lf 3490127))) (node (node (node (lf 810733705035423890) (lf 131951596797976) (lf 810733705035423890) (lf 810733705035423890)) (lf 94905178124558541550665754) (lf 6376022039) (lf 132507192074417)) (node (node (lf 10537361557) (lf 138553766936676) (lf 10537361557) (lf 10537361557)) (lf 105565935583406) (lf 68725718556701) (lf 139104127525053)) (node (lf 98967590576290) (lf 647239) (lf 9445746397715736690848) (lf 3326229)) (node (lf 12819226795) (lf 6376005711) (lf 129758144315562) (lf 3440987)))) (node (node (node (node (lf 13020446866) (lf 3391851) (lf 13020446866) (lf 13020446866)) (lf 3557187619) (lf 62127843418185) (lf 132507057873069)) (node (node (lf 84628054252200188107210772) (lf 128654940913716) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738221977629) (lf 123709622493337) (lf 1007699)) (node (lf 14966595743) (lf 7121298999747529801888) (lf 8265136760400524181660) (lf 70926889525345)) (node (lf 129205167038635) (lf 8560226109437932765320) (lf 130307766132933) (lf 3391797))) (node (node (node (lf 13825851550) (lf 3252619) (lf 13825851550) (lf 13825851550)) (lf 101716973625493) (lf 1080987069898653896) (lf 9298240007368015970476)) (node (node (lf 50031738707987) (lf 125357211287616) (lf 50031738707987) (lf 50031738707987)) (lf 139100906021021) (lf 104576584816600607743361050) (lf 1908921)) (node (lf 123708011454623) (lf 111063963566275) (lf 778319) (lf 3187075)) (node (lf 4094042157) (lf 129207314800843) (lf 1612349146718289990) (lf 3440961))) (node (node (node (lf 46732801187861) (lf 3506559) (lf 46732801187861) (lf 46732801187861)) (lf 4362543157) (lf 102762974726246480931749908) (lf 131957436039342)) (node (node (lf 981886983952629915) (lf 138552693194836) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362592315) (lf 53332555816989) (lf 8255135803)) (node (lf 11476967587) (lf 117111747322053) (lf 141302345490653) (lf 3260685)) (node (lf 1433647) (lf 14027432139) (lf 109412288176133265261609034) (lf 3375445))) (node (node (node (lf 954862087519273109) (lf 1572928) (lf 954862087519273109) (lf 954862087519273109)) (lf 103916399583387) (lf 1540279456575832086) (lf 141303419347153)) (node (lf 12684894365) (lf 105015844126878) (lf 123709890977997) (lf 139104060407996)) (node (lf 125356406571173) (lf 13826056386) (lf 6778806339) (lf 3162395)) (node (lf 16040583343) (lf 6375989319) (lf 68727060930667) (lf 3318163)))) (node (node (node (node (lf 147339658756124) (lf 3285391) (lf 147339658756124) (lf 147339658756124)) (lf 417811) (lf 12396716465226540220488) (lf 139104127639757)) (node (node (lf 101715094446217) (lf 109963645616186) (lf 101715094446217) (lf 101715094446217)) (lf 68723570810925) (lf 15101272265) (lf 679987)) (node (lf 12819095703) (lf 9445602264933327044768) (lf 9298167940976408625308) (lf 17249050865)) (node (lf 129205167022243) (lf 1663051) (lf 129757943210180) (lf 3522869))) (node (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (lf 101167217803412) (lf 5704933395) (lf 7584211051)) (node (node (lf 87421711769747) (lf 116561655005256) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472877) (lf 121510733373595) (lf 17248755897)) (node (lf 123708011454617) (lf 46734412161093) (lf 123160269373646) (lf 3260675)) (node (lf 7315365933) (lf 1053962173263995074) (lf 1908841) (lf 3342661))) (node (node (node (lf 117108257235091) (lf 102264782405656) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703129) (lf 121510330671253) (lf 111225898279995991999184944)) (node (node (lf 6241361947) (lf 131956025983066) (lf 6241361947) (lf 6241361947)) (lf 4362592287) (lf 68725718605901) (lf 114852675792889672658419804)) (node (lf 55528894275619) (lf 954875284611965122) (lf 123710025113761) (lf 3211535)) (node (lf 7449485359) (lf 14027432133) (lf 109412288176132714901618730) (lf 3490133))) (node (node (node (lf 204823) (lf 1835104) (lf 204823) (lf 204823)) (lf 855787295844155546) (lf 6510288981) (lf 132506789224625)) (node (lf 14832607389) (lf 106115691421881) (lf 139103053766869) (lf 1720445434587889758)) (node (lf 1368226) (lf 99135754527527676485877828) (lf 811043) (lf 3178785)) (node (lf 1369129474381430828) (lf 14027448523) (lf 59930565189677) (lf 3490145)))) (node (node (node (node (lf 13691617436) (lf 3457393) (lf 13691617436) (lf 13691617436)) (lf 33538661834789) (lf 132506252353743) (lf 132507057823917)) (node (node (lf 7969714099905612644488) (lf 125356808634426) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557187765) (lf 1008925627771322520) (lf 8389566517)) (node (lf 1318945) (lf 5033730115) (lf 6510338127) (lf 141304224686273)) (node (lf 1053944578930204834) (lf 12175256455500821782594) (lf 129757741613220) (lf 3506487))) (node (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (lf 3422871575) (lf 6107586627) (lf 7584210991)) (node (node (lf 120407060603027) (lf 128656283091016) (lf 120407060603027) (lf 120407060603027)) (lf 7084401006900703232156) (lf 122060556427418) (lf 8389615723)) (node (lf 1335331) (lf 11953868503918762827842) (lf 1843297) (lf 3482023)) (node (lf 15906218155) (lf 7315497035) (lf 62129454227529) (lf 3162443))) (node (node (node (lf 99516339658901) (lf 119856968712216) (lf 99516339658901) (lf 99516339658901)) (lf 105565532881048) (lf 120960574849172) (lf 132507192107217)) (node (node (lf 4093878293) (lf 131956428636256) (lf 4093878293) (lf 4093878293)) (lf 516143) (lf 53332555767837) (lf 114852565098911132447113276)) (node (lf 99517413499043) (lf 1026937276964864197) (lf 9445746397716005191888) (lf 3522835)) (node (lf 11879702699) (lf 15906480325) (lf 131407411765419) (lf 3473751))) (node (node (node (lf 86871620378770) (lf 2064508) (lf 86871620378770) (lf 86871620378770)) (lf 35738222026805) (lf 6510288921) (lf 9445818464107209818288)) (node (lf 2214846487) (lf 106115691389089) (lf 123709890928845) (lf 1720442135247568958)) (node (lf 58827831894059) (lf 119311039013061) (lf 59930162520133) (lf 3309861)) (node (lf 132504104607919) (lf 14966972619) (lf 68727060930637) (lf 3424613))))) (node (node (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (lf 131954281685164) (lf 8781650092566125297862) (lf 132507057873125)) (node (node (lf 18143619768341) (lf 119858847760436) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860077) (lf 53332287234073) (lf 958547)) (node (lf 10805829787) (lf 106115557171361) (lf 139103053717709) (lf 8657969249)) (node (lf 129204361732267) (lf 128107668971721) (lf 107598678058756990325784612) (lf 3211569))) (node (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (lf 93091568007182266614972436) (lf 1008921229322191048) (lf 9298240007368016167116)) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 52232909905947) (lf 2105561)) (node (lf 106113677910173) (lf 13356277955) (lf 778331) (lf 141303419248833)) (node (lf 4094009387) (lf 129206375243971) (lf 7449894951) (lf 3277117))) (node (node (node (lf 29138736029715) (lf 3408255) (lf 29138736029715) (lf 29138736029715)) (lf 1396149973103722518) (lf 102762089264516544363790356) (lf 132507192090799)) (node (node (lf 120409073868947) (lf 125358553464916) (lf 120409073868947) (lf 120409073868947)) (lf 9298023808193998979228) (lf 53332555817045) (lf 1007675)) (node (lf 3422904355) (lf 117111747289283) (lf 106390194929471083827036192) (lf 3178765)) (node (lf 15906218149) (lf 7315497029) (lf 131957033566408) (lf 3178833))) (node (node (node (lf 954848893111279762) (lf 138548666662936) (lf 954848893111279762) (lf 954848893111279762)) (lf 94905178124557991190806554) (lf 5570617367) (lf 141303419347177)) (node (node (lf 12684861595) (lf 131957099724906) (lf 12684861595) (lf 12684861595)) (lf 105565935583390) (lf 105180088500219139439820828) (lf 140754468831452)) (node (lf 125355869642914) (lf 113812943986883) (lf 9445746396616225063072) (lf 3408153)) (node (lf 16040452267) (lf 7449747535) (lf 130857655943338) (lf 3490139)))) (node (node (node (node (lf 17717329929) (lf 3441003) (lf 17717329929) (lf 17717329929)) (lf 3557187603) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 84628054252196339615170568) (lf 131953475846196) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723839311925) (lf 14564368585) (lf 1007667)) (node (lf 10671579287) (lf 9445602264933595545776) (lf 9298167940976811344028) (lf 70926889525313)) (node (lf 102816082649251) (lf 8560262138234951729288) (lf 130307766132901) (lf 3424565))) (node (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 696403) (lf 9298226494919463764140)) (node (node (lf 10404224882845128286226) (lf 128655746220096) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115557138605) (lf 104576584825607806998102042) (lf 1777849)) (node (lf 106113677893785) (lf 1613893) (lf 778271) (lf 3195139)) (node (lf 7315267629) (lf 129207314768067) (lf 1612349146718289958) (lf 3522881))) (node (node (node (lf 10182836931263069331474) (lf 3539327) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3825639449) (lf 102762974726248130400518164) (lf 131407344681134)) (node (node (lf 2214830107) (lf 123159932829786) (lf 2214830107) (lf 2214830107)) (lf 4362592287) (lf 51133398294605) (lf 2072701)) (node (lf 11476983971) (lf 125907840344261) (lf 123710025212065) (lf 3293453)) (node (lf 3288719403) (lf 13758980293) (lf 109412288176133265261609002) (lf 3391829))) (node (node (node (lf 1237015) (lf 1638472) (lf 1237015) (lf 1237015)) (lf 105015911211163) (lf 1540282755513368598) (lf 132507057660081)) (node (lf 14832378013) (lf 1581121) (lf 139103322218715) (lf 1153060608667254972)) (node (lf 1368103) (lf 1646665) (lf 6778806307) (lf 3195163)) (node (lf 8781505959783715651750) (lf 7449731143) (lf 62129722712109) (lf 3375457)))) (node (node (node (node (lf 1417373) (lf 3375473) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 132505178595533) (lf 139104127639725)) (node (node (lf 119309428007061) (lf 116560715481146) (lf 119309428007061) (lf 119309428007061)) (lf 68723570810909) (lf 123709622395033) (lf 13651140117477859147826)) (node (lf 14966579351) (lf 9445602263833815416992) (lf 1826911) (lf 17249050849)) (node (lf 837765199746654370) (lf 43435877294147) (lf 129757943210148) (lf 3359031))) (node (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (lf 103366241058964) (lf 745555) (lf 7584211051)) (node (node (lf 102815008792731) (lf 119860189937736) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472861) (lf 122610245001371) (lf 15638143161)) (node (lf 864779649745649816) (lf 55530505183301) (lf 123160269373598) (lf 3326211)) (node (lf 11879686315) (lf 5436448843) (lf 7584161893) (lf 3375433))) (node (node (node (lf 99516339626131) (lf 105563317338136) (lf 99516339626131) (lf 99516339626131)) (lf 12953526453) (lf 120960776315076) (lf 111225898279995991730552880)) (node (node (lf 2214830101) (lf 138553095848026) (lf 2214830101) (lf 2214830101)) (lf 516155) (lf 68725718605853) (lf 114852675792889672658419772)) (node (lf 55528894341157) (lf 1026932878649893058) (lf 141302345490593) (lf 3244303)) (node (lf 3154468903) (lf 14832771277) (lf 131407546245323) (lf 3359063))) (node (node (node (lf 188435) (lf 1867876) (lf 188435) (lf 188435)) (lf 103366643761306) (lf 5973385289) (lf 9445818464107210014928)) (node (lf 8117414157133615939732) (lf 106115691421857) (lf 121510733455517) (lf 1720445434587889726)) (node (lf 1425575) (lf 128106595147973) (lf 7181459523) (lf 3277089)) (node (lf 1369155862660497452) (lf 14966989007) (lf 68727060930661) (lf 3514795)))) (node (node (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (lf 33538661834773) (lf 123709085556937) (lf 139104396091597)) (node (node (lf 7969822190145161576596) (lf 128655343566906) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115557187757) (lf 1794139) (lf 7852564565)) (node (lf 53330676293663) (lf 5570601027) (lf 794719) (lf 141304224555201)) (node (lf 1053944579064422562) (lf 12175328513094859710530) (lf 7047241799) (lf 3522871))) (node (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (lf 4228177943) (lf 6107586579) (lf 909419)) (node (node (lf 120409073885339) (lf 131954818023496) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808194401697964) (lf 999920078253801626) (lf 8389615707)) (node (lf 2617548835) (lf 11953940561512800755778) (lf 53332690051153) (lf 3514795)) (node (lf 11879686309) (lf 5436448837) (lf 16175145189) (lf 3244363))) (node (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (lf 1531963) (lf 990910679573102740) (lf 132507192107185)) (node (node (lf 6241361941) (lf 138553498501216) (lf 6241361941) (lf 6241361941)) (lf 516127) (lf 68725987057741) (lf 114852675792886373586534460)) (node (lf 125905692565667) (lf 1630279) (lf 8302034753247350751392) (lf 3178773)) (node (lf 11879702695) (lf 15906611405) (lf 130857723322570) (lf 3490135))) (node (node (node (lf 10201784466) (lf 102266661453876) (lf 10201784466) (lf 10201784466)) (lf 68723839311931) (lf 5973286937) (lf 9445818464106941382832)) (node (lf 4228128799) (lf 141300197744825) (lf 139103322218709) (lf 2105473)) (node (lf 58827831861283) (lf 128107132035269) (lf 55531981545509) (lf 3162411)) (node (lf 132504104607917) (lf 16040714443) (lf 68727060930605) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p1473399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16fc43b4a21890210c45104a9781ce007254ac6a30d42231a549c0e709811d4e418875295230ca41d94a8f8b5a269c2c04a8d81e22642514c697145211a2545c6a110ed2a2610582228fff11143ff8586950f08244934a858d7a17c436a4a838d762842540c6bb0da929fe2db85808fa320bc3e847fd905e1ff253bca77109529f6168820912d2093453c4a7b8d7617dc2c58a530da91ee641787b894f320ec3cd82428f3f1ec43cf4a77901216b253ac6c30ded27ee2b485f713f529ce23485ad14e320243ee4a3588f628d2537ca2d0de925a6147869d0db1207640f881c8fab1f544b4822494db0b3437b4a6b8c720d844d786f494d301d412887d705a2299e515824294cb15ac2c14a63848624d412047578eae00924c3c9870a891fd63fb87f494c31af42f686d48f5f002406387ae94bf048c3eb8a5d94ae151252dc27b0db1296636082850db125ee360897a94af26ac3f74a558c721bd2529c9591069294632988439086293e4228816949b19342ef4a4b80c20292524c9b70db1291e4db86f4948b18d4521c5710b5929061048222947f029c2554a3d80b608da50dc6c3143528ee4ac87cc9473012c1134a37890228d6208854294671c2416889b314630904517c8490f3720bc3cd4a2d9092201e417880694571f7c3fb879c94531f6441c8822944f10bc512c361067211a44928444935b26b450c4a238d4627fa3ebc07508d51d0e3e680750e861f5c2354a1d943a0892510c3390889287e2178444943b26ac3c54a1b8c6e1bd24dac70b1369267e2b585eb0c6e1c1c4cf8582943310bc2244a1789de1baa50ac53b0ac51ebe1d984c28e831d043d74a138c7e16b2508c51f0de923c647887fc941f10443294a0d8c7e16ba505c3370b0128261658242940f17c436b4a058ad617cc19d858090670d7c1c6849c86e711b41b9808e8e5f20cc39747498e920092481c8451205280e104824292fb012c4be47478e8e0052500c5170ac527fe21789fd809611224fdc3390b01243616482708e5b1cb448649f986c211a24fbc83f0e7e11224fac04b044927ce19c85810ffe11120bfc17b02fe12ac25480ab015a0e6c1cc89088f7b20c43de42c186520f3c1ad42bf8582005c15f49778e3a27c44b8861f12ed27c637586e90a1226424f7c6bb0db220d43a1884311f9264e211899292e30adc4b849ed87b20f542ca49eb93d6140c31186e693d725e437386e90a0a25c24f4c9390761279e1ef801d0a0a18ba4f2c3db06a9278e1ed835a93c321ec4efc86f0b7a21da4edc9d70c4618944ed49dd93ae188430f89db923a00744ecc2b70dd5275e37386e9056a24724eac5b910dd247627d891c93a7125c2b247ab81de0f7c3d549d18d8a26ca4e7c681139b078c33b49cb838e00724e4c5e90b29271e28c8544938b0b5c4c549c3838a00724e0c2d10ded26fe37586e909f624024dec7f90c7226ee3a188430df926e636a89b792ca20d24dac51f13670b4437c49b18a3e262c4d7c95d08d11f6e41787da935b249423449ab908a1f5a4d4c1c50469269e4ac87f893470aec15c89a287cf0d842d643e587ca0f9a4d2c455046d268e30f801c8eb70a741184739804a1ce43ad49a1850a09924cfc9950de91f3e3e788390fe1267632086f49337031c13c49998c3600724cbc2b30dd526564b287f892df25bc4aa49938c361a024c8c61f0f55263e478878e931b23c43e8458b8c7215a42d645858b0a1a142c5498b8a3e1be24c4c6f5130f25943f7498583d200b2490c92110850f9e1f386f48f1b20e43c6498392ca1bda3fdc8390ff51eae310801c8ed31fdc3b445b38c7e16ca3cbc34d08ad1db63cb88450f55113e418876c87e31be41f886f6888f111c343844e8edf20cc3b743ef88d20fbc37a4981855209ca4bfc353003925f6217844a92f709fc36c49798c4a00724bbc5070dcd20de41c883692eb24143c5497389d612f23cac7410f2925c615a801c8e7f1cfc3ea496f88961ffe3ff881f0fa525b6113896b8faa25a63fb879292cf20e43e74965908a210a3d0c7430f41258e12b83168f771cfc3dd49618c1e1ba24afc6fd12bb1f6c41788488f0720543c1495b84160a141114959908a200a4abc3db0039255634f83390b0d254e2b4858292a30abc00e493987a224e239dc209108621243a1873b0f161eac3cd822505e6021c121494f839e06024a6c7bd10621eca4a5c59b0b2e0f7430e801c9293166c2cb83dd06a9251e0ca85e6928b15ac2f585ce928715ac2f885cc928307b4016493f8d3a0a3c38286d6927b0f4c0de801c92770f4c260493987a61b9a49bc0c5005924d603c80771269202640f8808926b05c40b988f591ea0012499c045089124c6139892f823212f2496c0c7097924ae171827292530ff4016473d8e7a1ffa493c0750485249649087d692470d8445c49218e861f3248fc1650b39241e0028157120d247627c801c92370ab44804919855a0aac00e49178bc2179c48ac1c912270f4c00e491183d205423aac3a900391d263aa8731802a1cc43a4490f8c6a16ba486c72b0009242e1d785e492130014483c0150e5620c43a34905908a1e5a481c8030b59240630b8615003923fe14e827291fb0b5c37b48fb851e1b5a47cc339117123de1d5832c91eb009439788330ea923ce3aa802491e31cec41d48ef8652177a476c0e50039) (ReplayFast.packedGroup 6 0x220a5c4c36114e503ee07d887496f716fc2cb40fb96ae03ec239847b08fa2dec45b83510b86166c2ca8a070c46272a5bdc20b08821b1c21b8b7b10da0b3413e898b1092211c427878f0eb21e8c3a0826304ca052405580ad17121ae412582f1044a073c0d180510ec61e0c2b881829713170c4374b7b971a2e245bd85c30ec3096c35c40fb96ae1b1c5c88872819f08941328b1905e6033c01980fb016201443b0877097270b5c1214b918416110421b8b9110da0b3413e898b1092211c427878f0fb61d643d1874108d2098c1328b19064a052405580ad0e5a1d7c028824d04492e465bc8b8f90f22e362b8863f0fbe2e2e42386f497132de445e4b6796ce21da5c3c2db05b21d225b3cb5716ce21ca5c2c0510e6a1d8a5c1c6c716fe2e061088b6496ff1b1c5944b6796ce21a25bec0ad12112d9e21b86c704162d9a5bdc86316f32da4284850716ef24044b886e896eb1b344394b738fea11a43d9c7b30a852dc619f80050f691ece1928449088a01241b883bf0f652dbe10587de96db11d443a4b6b81fa00dc06780ae96d31b9c37582b712011ece19f87b30aea1cb25b3cb5d108e2ca25b2c7df108d2d8e39b877696c3136419d844496bf0e7c39987be96bb15a43ef40d78862131c2a1854507ca00943bb8125019e035c25584490fa21f923b7c76f11e52d6e36386c511312d663638b2c96af147c29388ce96ab0fdc200839096a70b2c13f82f096a306544cc4b4f80c60ac41194b4d80ea11ba5a5c455065213025a4c10d02712d1e0f381eb02a12d160ca8afb0bc12d0e57d85de968300ac1fe85e7104e065a59fc6c10d7a227a59ec40107fa0cb259dc8651546216259cc11701012cde5948854966b10041b64a0d8ae22832596cb2916592cce31a85cc9663044c0644b2f8ad217c42c04b2d9366224a595c56b0b012a0e54188e70be2238a594c2d70df12c9e202864d0a6f009c29c45358a6e00a429a46618cc2199c2ef4b2586860e2a591c11701052c461288850950717b42fb88e094f7236426588d0944f01d442e4a0788b603cc22b483189e620c24fdc6bf0d8222624f9c203038606dc2f049eb86520d1c41c482f800e20ba422c019019120e62ef88270c6120960a68824906312c427b8827003920be02d882d846a08cc0e2816690570ebc1d484b106ae115a414c3af0659209e2ef81bd0bcd20960dc81648e3b1c7458848238e0229ea410c69f13e5205638f89ea8fef1a6c4fd47e788ee289a3f1c7031505162e2db858a8f531af450340158f520052002c7a900091d963d48764804b20540124737902a1cda39ac8150e691e2640a87888e6720b4399477b905a1dea3b0c82d0ec11dfe418877e8eb320bc3ac47df9072208a1e5c83907951ec641c87e28f4720e43d14751908a1d4201dc7b100751e963d887a48ed71ec43b543f38fee0fca3e2c7f70fcd1f0e3fb87de8d2f20ac34b475d90521a5a3acc8250d2d1d4641086968e9b209c34b43f38f8a0fca1e5c7c3079500ee3ae803a804b1d6401240158ea200523a5c74b00291cde3a68014800b1cdc00247358e6a0012399c73300092c861ef801c82ff1b2c0bf4a7b8b6e29ea4cfc6c3133d1cee127873a8fff1a7c3ff4a8f8ad22a3a4f9c5b913e527ee2dd89fa944f1a7c51349dd8e3a27723f6c69d0fd92a8e3868aa2940f1a645034b1f8d8e27122d9c5710b652ade2db8ab694b31a7452c4a058d3e28124adc69d12b523f636388fc927f1aec49f49438d7a250a0b5c1b902d52b7638c8adc963b095c3ad494f8346253a548c3cf15211cae2b485730aea00140ad872b10621de258dc6110b2d2c66091825305e52c5e07a851500360b1a58ac3ad09712c4e1d685e496230a8c3d5c7ab062d2c3e1518a16961b10141fb867e961719e41fc868096130dc4329481f875a101a408c81f10212c1e2ed84c08f1f20bc3c74b058a4e230a406c83910192c0e0718310960306140f74aff8c22177c1e7859495fb044c13947ab8dd21eac3754afb8c16183400e4af9831a09c23a9c75300492bde0de819894870d8452147ed89c20a5c36c452585be149437c474f802a1fb43a74af58a4e10dc2344af38d7a2bc62f686d695df132c4614aed8cf20f6433f4aeb906e1f62574c13306252b9e35d86d695cb15a4463472f8e5e0012571c19304e12b8613d827095bf1a543eb4add85461ba256dc03f01ca01aa0b5c14d02d52b66204835f0721053e0a7827095af210c32a4ad58d7e132c36a4ad380ea216a568c95d0fad2b3e0dc8270959b05c42ba85ae959718fc37a4ac9832a09c2563c3450b292b1614e831095830d7c5604ac3820e038c09c412d825a031408d4ac188120e2a527c6531007293c4014abf886e230a55ec727084a19fa55dc6550dae20dc40c4ab9869e16524ccc27904e2039c48b46298c3a2662313c627003618a255bc5690c7216ba55ac21105ae0992559c019002e18aa558c4f50dd6299e25e84b90392039c49c801c85cf299c55642e585ce009c17240d990761fcc27086d901b21512557c2df0a5e1be2556c07508fe11b2555c68f0d2629de53b86f695531424283801c954f140c282801c8a3b14742a383e308d12a9600c801b05792a8e20886350b7617b43294aa188ea287a54fc235046203c40334a9d913e09fc4574a9b8e2225a24f9c56913e5208e41186969533)) (q (ReplayFast.packedGroup 6 0x33a5e6c42f08d12dce20886390ca5060e028875f0efe1cb45b9818297970b3437c4bc9891e2eba3bbc77709712f1e3038594978b16745e0c8250bc92d8e4128596899b13345e040fd8a8a150c07e8125081e2d8a5e1c2cd163309f458c4bc1815612aa3bbc1130981009609280250eed2efe072803f00c92ef630786ec97770f243984bb982f21782011c02310d12ede14386d70352098a5c9c21117252ece1668bb285b71be416c82db0db21b542a18221050e0f0c3a44bb5879a109a5d9c27f174b048c1794aef8af21cb23f4c4db15dd008e3f480230d7621d443982d71747132c28d8a59169726dc37c4037820600dc05847e9969621d2273c4e70e6e1fa25a5cba3093e082c01182850d760b5c4388ba50a3e1be442488470f1e20dc3d18a5904ca098c26280a702f22d2c5d8c24f10a12d2e249845908ae2d2c0228055097a13040068bb104512e961058285174a147c37c8849108e1e3c41b87a31512089452c826504c606940a0803309be1d2c3a787370ef61e143b9815b01621ea400f818297630ff40a9853902a2009c0bb4ba584160a143f6883b106a1e3c3d08ba48b97172c0c14baf86a2115a5d6c43b006e11aa5d5c34b08ad2e8e01186bb05ae2e8c43a4ba9889e1d1a5d1c4db14b220d44b2898a973b171443d4ab184160a0c1128049016126fe21a8049089126be404874c87df14b41f745238a5a26bc4ce42218a460882011c02310d1267e27a86e70dd62e7453347898c72223a3b7c4c504f61baa2cfc6eb0dd2189448e43cb8a3e1e0a011c02310e90e5e31f88da81af237431b88da804721f455880d70d8e008a190c265014e12f2140c3210fbd08861f28542834722b42df817b8c7222c2011c51f004502a60c585e0804702a40bd886d059a1be4126884f0e82211c3d188490f1e09f4166849f15120e5c1e5802282f7277443d8637175102a610586f51092211c3c787a303460b6c05481a105020f2c48e8263151205ec126887916d221b2054c59f049a21b44ed89dd10ee21ec2db86f51092211c3d181a305b6167c126886d13ba21ec4ed8877003e212c40e879b04162e8c110826504c602a4081876f0e8e267c3bf818302860922110c27b04421bac374899f09f6240443c4783885e11aa2cfc1a305b61bd44278741072e21b44ed89dd10ee21ec2db89dd10f6276c43b86f510921e3c141884b103a082c3b78a89133e09ec4df8878872f09f408f82f283471bd4425881d108e1e8c424878f04160e5c0d08281123a1b9c1e58a890452092c02588510b3e05ec0d188790b6a183c30486b9093627822cfc2d704c5068e2f481a302f6195443c860910f50f2e140820b02ae069443b826313b60b3443643978dea21243ed820b0f0616d41cb824b0d7211cc21787590b3e11a21cbc49f004621b44ed89dd10ee07de2db887a839f01d4428402390921e3c141884f0e82211c3d1820b059a09f40e782f104ca098c5448225004600cc0a080b10ee21dcc3bd87330f121cdc0ad833303ee13641cb85f9081e0f2a3c1c6f51092082c3c1824d10da276c43b8569085e1d625d4cb7710f12e9e126886c8f071bd4424878f05061e0c544827b04fa1bac374886d09f624044c889db10f221ec4cf88768507082c1418a05809a08923c1c84b103a211c3d188490f1e1ff4105849f0ede21b4166827d039e08941328263004601240a080b10ee21dcc3bd87830e6e056c50281828edf1f444ed89dd10ee21ec0aa8ba30e8e1d2c5cd87590ada15ac2bf873310f201245b484c50899073e4278741108e1e8c424878f04160b3413e826504c6089417880330162073c3b74ba5844a03441324ba38bf2103c3294b9d856e25c449c83dd09822e7422e4ab181ae2ac443e40cf909e1d0442387a310921e3c10582cd04fa033a558cab110e1299e3758a670dcd2dde5b484f909f62dda5d0c9010dd12ac612f8a9389ea1bac37381c915622a4c3078623003a039c07884c108ba2e7e1fe8a90952713d437586e703922ac454980f1003a24e42608b9d807e2cc2549c1c909ea116422e848f07ba0d5c00e8329152525b6025896d13f92e6e21984350e5927f624189fc887f10fc3994b998dd21bac284890096e715dc5b3c43d0fbd2ca62cd8595038e05924f6c9ed084d2626307898915521b9a4f4c8e7082222f24c4c6250dd207140dd859d0bc217941a583ff13d11ef61cf80fb8f7a1d1a06bcb6701f6035c43e476588ea10bc424884d0fa21f6c5b98758873318e44c48a3681af15ec5ab86c701ae2e5c5cc888d110a2224443842f08ea131c5948849108e21343e887db0f621fd4224844508d211ac25484ab0a861514018831b073202ac1b88087067e013c3b287b4973321cc1058b9716ae1b1c5c7c437171d2e5e30786e70dd216541ed8b9181ea143206bc5bf0b862e5406b88851112221c5c8888f110610bc263846914ae28d25cacb95118a11dc45c4b9588ea11ec45a40d78b8616fc06b88c3116e23543f7c42f14d51ece4ae86f481af170c2df843701ae237453588b881af10dc10585c30b7e15ec06b87b308d1035e3ec87c312ce213437c86f5059a18e406b88cb0096131c22447b3886e0d8445a88bf098e18e437a8849109a1f443ac87f50f65035e3e189ab109a1fbc37c86f505b60b6431c80d7119503ee5b3887d01f621a25c8c5c306c2) (ReplayFast.packedGroup 6 0x295e21789f914ae28da605c475024627fc604c7cf0a89301e19d8333121130163a88834980711d421787d7124a27f2600c11d0a892ffe2b88a7297fb0ff42604bfb821a04ea590c1c7164129960ab8a6497f3184c308801c97ef09645fac06104652fce00c80170c5d23ee34e88fa97e317141c94bef86c60d9447a4bed85720aec00e49578dd21b9c15c82bb12ad2fae37486e70b2e03d44e14bc385560ab45e14bdd8f3e1a5a5e1caa9003a0f743734b09952613d437586e705560ab41ee801c94f310bc23c8bc2930710bc23c804b0faa112a483c425072120ae193836c904710942b347878c6619e231ec27304f206ec163453f84e606ec13c441384e609dc0f28af6881b0b441048a79127d0f965eb84eb177e12f441584c086e3043409b433d87720cf219bc69f067210c40fac63d0b0107661e8801c83a7055448341d18d320a5430186d6835b15bc10687de820b1c0435d85f70d3215a42db863903a21bdc37a810503a606b42d68a8f1046201440383c50ff620dc40d89530dae194c07081b10e8e0f943a941ad8e0218e435d81d10dee074c37a85b70ad217dc34c81ad103620643fe883712a6160436a86d7078a03840d881d8835b1aec380863903a21bd41f681ad0dee074c08285b70ad217dc34c86530ea61f1c0fa85810e7a20f436a83c10a7e104a0fac3ed077e147c20941d18c7216dc2b487010d7617dc34c8849108e212c3fe8807106e20744a98581156e1b5436b8655036204fc1e281d101c21cc43a787870efa07d449f8158835b18e42db85690e021aec2fb8699035a1bd4424884b0ffa20745848580835b06b431c85b70ad21c0435d85f70d32206c40c88170ffa20dc4b289530b021b5436b86f703620cdc07081d303b31cc44c141ad8c7216dc2b487010d7617dc34c86530caa10341b885810ff21cf44b2883d0dee1b5436b81d3130603840d6873083a718e42db87010bee07640e98ab7100619524b5c6a3050a1344112896b0891267e12a875a93070fb408288f2921f090c0ec82448f4b011c10782248a57116422d80f512fd14a65a78950864b15c448742d98b1e16441f04149826a0292056c431095502260ff867c803f2eb44cf887b05ae1b1c044808b08820a141058849108e1e3c41b87a314b21b5c143826304ca134427184e50bd217dc2f6817910e61cdc3a78877003e21e2044c6c70a7a022416c8847011718e437b4089850a1b1c10586f91092211c3c787db106e1e8c52c86d7050e098c13280d50bfa17dc27387370e9e1d2c25180ad0ec61df43ac814902b61ccc4ad8229064a2f74044808b08dd135e4c1883485b30a14363820b106e1e8c52c86d7050e0b6413285fd0943035427342d98a5614a414286c70416296414384a109aa135c13287310f4a23cc42782d897c31e944204bdd815a02ac028499f8d8e082c5d6825f10fa21ec38b899f0a2e2f74239849909161254428887110de012c217852710e613bc5f089db16d221dc43c83390ad6112c5f3c73f0eb92f7628b871704be2f9c5ee8be98a4e21ca5f3c5170e2e1b1c1058b8f10f218dc16b86f710921e6c5f38243049e214409a85610a4e13bc4394be78e2e145c293807510e6214427781350ac1267e363820b133e21b4166827d0df221243c78be70932122c428887113eb094c4fa4be7933e21b4126899f10da09f416686c704161be442387a304ca098c424878f044a2a240228033034a2f94438842f0e561d625f2c4ff08b1267e363820b04be1c5c5c78879133e2e345f1c42f10e12f8627786e70dd62a940e482bd01ce03b425f856317bf0fd42144bdd89de158437386eb01da2f6e0e482bc97b30ddc193835697af13ac22c4bd58ac2159c1fb842896c7201c3ed847f16c527660dd8916902b1c9440a850513b12e3e5b4850517a9267e38f899f16f22e3c439426184c21bda31ec73d0e990b6636382d90c7a1bda4bcc62312f12f565b48ba1056a2a9a5e9c5710fbd2f4600a87ca979f17ac2c04bc38096112a5d6c00110d12e9623d8b6386c22ac62d6869108d128ce27082890db10a1e14385ff0dad27163ed87d10f06021c50c47ed8bf619522e5cb630bc1137e1948443879e0d5a0a1c2cd1749040e0a18374816313d422c4001800221d200fc7730f0a242c2f283a9131e054c1148049088602c43ac801f019f05242e540238f1e0892000c6c70206000443884db14b220d44b289c48003040c363802305ae2e8c000887b13161c8c43684410d8e033a000c6c71746262c439828504162124423878f106e1e8c52c87ed0dae09941318bb7098a137c2f485ed0bee029c0bc874b0e6e21e43bd87730bc212f426083ff146602c4000803302b608a2519c0f90a71263e2cb859d0b860d523b8c98f0449075e21c8468828726ac3db4103804621f40a188710a3e1c64436827d059a1b1c10586f91092211c3d187b104c605e408188730862131c3ac84a902fe0e5443c85e50c1e060e2b48876820721b436382cd0df2082c13e88470f46098c1328849093e1f6c3c7827d041611d42178469175a1e0c3ac8325020605243998771049a2ac20a1c51f0882008c43e871910da0b3438a887b0d8e1be44248847109e1e3c3a08bc3179e21cc10586c704fa0b343d18265015a02ac131824d14662a2411281d7028606940c14bcf8d8e110424f80cf849a))) (q (q (ReplayFast.packedGroup 6 0x27e2046c209085e01d40258479049e249c3cc879d12ce1da43e18449098a02324bac975124d33660f5802c998716e46614cc58b7233125d1c7031745000610d800098e3094466e4a1d84122872543c7071a4129961278a868c9716dc63846498bea2992287c6490056192a285c50b0032143a643c693190d306e34f8c1a998715a4661457d8d3e15f2660c6991981302e3518c0a982b1c0460a49c588f2271200fc21b003d2ede3608bb692db1a8c4b64ba38d822e8a5c6c6c3171932ce31a8cd887430e84659496b841625aa3eac6a30fa9260e3518982881b09342064c038d46300a50ec24f1439050e385814297671c445d94d2f8d322cba5acc25f16b132be2b58cae94731a8c51c4bcb8d8e2f2a638c69918e128ce3608a32850f1b041434a658d4229920d6c6a1035927f635189fc899b1b342664b41880a2d02509c5711425344e3608d12950b1a645424d2d8b76291261bc63f14e9306634d8c36956b1c1460c49bf8d4626fa141c6a305050cf63638ab483530c7419e40cf8352033a637c14d18dd34ae1e588cc9a53002c0b24ab185461baa54fc00702c22a7a520c24d14811ede28f836106ea2ac43db4d278b7e1c8c3404d258a36132c2a14d23904a09c2690c51f1435347e237895d1315347635d89b49a371c0c5404d198b4a1f8a68bc6c1050a30aa68ac04b049e0892689c69d050a1b5a688c2d11901343e3918760998b15a46624d0d829a059a685c2a90dd915be2b7813f0b0534261ab800900c9341e51686fa9a0b292437b4d0389b62a02680c51f085e136c2348aeb150133fe5f8882b072133f62b485ae99f705b40a843cb88ea0f2a67cc6990be215ac3d4858304f6054c1184cf78d422eb267ac6ab08ad33ce38584cb13a226dc54049d18e16146c4e84cf18c121b9a677c7db109226d24f5c34b13d533b634d829319d7139436c43358d36138c19a844499d3094434d804b051e08244ba8cdc87df26ac4b283ee99cb1a6c6724ce790921bd2672c849108e1f4441b844519c71b5419789c899c31b0413f86d699bf019c11b4cdd85a2249a66dc3af097133662dd85711925335e0d782f099ab031c13b4cd38be2160a036c09700d92f465e884148f931f2420a4cc18bee33042c04cd19012212c3f14b89885e2e22667c123130d333626d8a60999716ec5074cc9818e1302663c83714c1331626d848119870ce434c88210b021a34660c73d107a1b5265fc7df0f32249a65ec43716ca314a65dc68d0de932e605280a3007a020a65bc06108b132d61c8882b072532ce30883490bbe100c1964cb1855209c2657c5eb0b99110e4778442995b03cc4f28cab8012019a654c1950bc9328611a823101e23282653c231194b0a94153801c994708d411885970b3603c41ee8ca183920072488c5d7038e24444cc4c9f84ee12dc2f24c9d8daa1b642fe82890e8d326e139827901ea06ec00e4ab192b226ac5584c9984b2004264bc49d192b00441c64a2388f2288a649c47f171110fe1ef80f5003910f621e843e9923323c2828aa713220aac3744c8f8dd61b9c1568990991b240415d86ea991711742c9823689131094244855c94171a643008a0a824f1c8c6458311024e0072645c72303fe0c3a4ecc0f513b22aa20eac6f707e203fc0ea88f2991310943938566990f10d41098732990b005440986049907016c03180ca97fb2ff425e47cf88ea1a8c0268c7f0f9e2862614c2090d4230a2640c209049a0902207c40f09b2318a63fc12109ba151218dc0f100c9075e18d81d6845309ec1144c7d87ba0d5a63dc6c50a4e1bd263cc491013931de1e783b098eb039c0644c7385722aa2638c5f712a531be0dc819698db06fc1014c6b81d60c4a634c0e90195319e0b3823698cb10bc53442d58a5e0b5437d4c638a3e150a0e9c33b0666074a500c1370ac50fb623683ed08d502362358a0101192e3e38f8b8e98c312546164c5f8a4e286a62ec65d0ac5316e296899c98b310dc293846a98af048c0464c5585aa1d22629c6c50a4e1be2628c4370a3211aa627c4db143d313621787de989712e4080c4050bbd03fe07f81010df1312636086d6988f051409f8222988b090c515846c886b085421a87de921300c44844c4382de091a500c11d140131061548236987f13142ae4c3d8d7a2f4a61dc4790fad30e634d84d10d7e1b6261bc43109a21122145c28b044606ac178403b809200ea61ac1ed05d530ce147870505e10b3e104824d059e01e41214a058d460a345024c318c6e29d24ffc10901051e4e199873286e710bc23c804b0d46260c112878b0f2626ac3b483728fab012c23c87d513fd1d0e21886a308f227fc2938742985f1b6413d87a6985b1c8c2e286b898571a743b886d680e70b7c03982428f4f146c36286f909560b24053827285370a6c39b87a6985315a45144c27848625d64ba8224829312640a44c25846a0bd411b4c23863a0e724b5c43112d50a6639b87a70531308612d809a92d7012c4b54bdf83c6080a1e0c51914690efe1df83c1143d125e09a85610ac6125c5ef4c1f8e3e1baa60ec2d1048129b63638a6c983720dc36a857d92ce1f7c2be844498331aec4b44c1797361de40ac456d8ada15bc3964c158d7618e455d4c138ac61ac42af4c118eba303e3e18aac948b0d845224a1d8d4610bc23c804b143a1f5a606c47914d1) (ReplayFast.packedGroup 6 0x81417d8301163a32e40324e118056002c70885c30b220d541e78e1c9c5723a446f8cbb1a592ffe4738e230c7e2ffa714ca6f11cd32ce46088eb11d232cc4334e2788d238961b0886e9c470d8445f4e1d898209bc7074e1180160cbc2da835b05820d6400d83d506ee38747084e2191d623a447288cd11be17ac34f8581132a2a1a70fc5690ae2238270ec5310a2e32a416484c104de38640a9816d1a1621f45418e170d761be470dc8490ffa161443b4e198056383a70bc7010e06237270ac7fd0b0221da709c70511613846654850f080d383e0bb81509c1b147c46c4e0b89b62362387c70f0e1a22aa704c6990d36231a703ce0510b611f44624e0588ea11e442f4e0391f61b5445384db1155380605f80f104ed37fe1ef85de9bfb00741d48b429bf717843058afb1b0b32946c2410f822a043c13c4df983d20baa020c10f0082020a3ddc361085e0dd43dd875c9bef006400d82c49beb0f541ed85669be70ae431086e89be32ff454884c09bdf13d42cf86e70c1e25e407380f11bdb2ff42608a9108b9110e5a18afb088537ae00e890912a137a61ed890893a710944e94b7d84321d42055c0ab16f92f861428d1317c209926f3c747089e02ba6f2c6eb056e25e26f1c4c713f9378622d8a0700c9377e26284569bbb10a42b34ddb83c219f24a0c405023225026ecc67f0cee070c100477b8ef61d2a3a2c3af032d003e3a2800e9baf00441c84dd5803a0d4c22b4d8b891a367422c42d9846a08cc41682d91211315e00980a29473058c650859c89b314cc6c5429b980601d451c8a1d09b6137426c8c5702ae0a6a6e9c42f14512eee1ef871917760c4c077801d186706f41384bbb87be070c00e80e904e5254602e8232895b134425646738ce6199c0e54909856225423aac4bd097202fc3aa41d58e0a1aec16885a70ae624220d7c28f0e0a1aec3d6883b109230cc179893f12d206bc0ea80db177537463cd87590ae6298a57cc2ab15f10dc62b383710ab931ce36586c91131268e4f889a3188f1ba463986e692130a3c34e824d04121bdc4248847109e1e3c3cd88370e820904121896911f60a2c1128c4701be0f244844dcf856608c43748997038e0f7c3154a6f8c7e29bc5064b798e322de26e6c6eb13461b9a1c5c011071506460c8802c8ce319c42b04dcb84ee04440654dc985420a7c00e4dc785562aa2648c71b1921335e0da8cd69b8b06241384dc38d321a744454dc1880a00b26dfc6450c8e00b26dec1b5053131a613b8271022231a26ddc27104e606346dcc0bf003936de27b84f3003936d621b851913f136ce0768bf48a5301842944cd38ad6334a6d8cbed0dd236be0e382369b5b2aa43164dab85a222c26d4c68905a2090a53bc6850d0618e42dd8a769b4f1a7400f4da58ac215941eb84288a532fd411a8529038a368e07a82c29b43136c5424c5d8cb63172681c69b0e06340a03ec0e91a7100f601e807c95fb046457e4d9f85a20b5c4598b1d1145367627e85010039321e3478c869b3711ec4fc4d078c72341c55b4d9989e613026cbc7091b2b0b4437d4d938d1e1a3428f8a689b231aec36288d696eb1aec47547ed96ee1fb430786e51202185c07480f316ea09dc11b819502cd2dd65ba886a832f17942ef81e7032d1fb65ba86e9055221aa0f9c1f30fd9363e0f28196991b095c1194b7596ee2dd462dc4f909f62fb45d04b77991a1b9a479c0f304651cc638c8b768a4b21243f9851f0d761f8c38184db0d36149462d86430a86036436c8a8111e60efc0da873096430d445d785950b36281c5904cbb9012212c40587c30c7211ec383851f197627e26c6c51f14d529c61b0847f1a5a11be538846e9b170ea400e84f1017212f269cc10f1a7119b62b0866d0abd36262f6888c9b0f13445404d85817e09da6c1c63f1119360608c8d589aff07fc18b4d7d822a010a6bdc5e9081219da5e8c4db0a3e1f9c23a842f0d762124423884d0fa21f6c41b87f5143e28642348a810db2318c19d80dd06ca180c5e84bb587ea2ed26bcc2d7042209226bbc07b001935d6214855c9ae71aec5238a809ae31aec5408d6f936e26ca6b6c105111d354e6a986789ad715540998afb0cf935a61db84149acf27142a24c978936325a6b2c5e91041358e53689b719c1351e19c8d469ac31f7c42386fc8d7b1af45238a849abf07141384d5d86c218fc5474d5b875e0ea405f80c7003a24440064d598a6200b26abcce11aab26dc5e54d53836e08026a8c4950e0a1c04440888f0b8a1094616825b19ff004467f46d1867211dc217856913f21b443ec4d4f867211dc217856906c216e436887d9100a27e437885ac8da31fec4b385810da211126a6c5c5084a1254616855d04b600445f88391064e278a6a5c3391a930d846a3c5b9151d351621784771041350e2e2849507113506108887e9a7f0f441d941598e961dec0ac4a09849a282269ec0170a2934ee45085f7113934e602080c8976709445d94d378b7216dc45f47f7911e22143fb88829a6b225c02588548fd315a43f44a7f8ad229fa3f4c1f70b590dee3f488c509a2233a1bcc37906f60f82699c3f5079a10aa698c2c1098612e407483db0a2930262418123181227f262bc04b04a6315a690c1931331337607882c68ed310bc23a8a290d2e0d941b1879f14c5040e23a842f0b6e0d8419c84110206)) (q (ReplayFast.packedGroup 6 0xd0c0064ec9897212f426f8e5307061162756ce6105f10bde39282f69d3f006c0cb46ef83da177a17cc0650dde0be474f86ed05560ab400e83cf06923a2274fc0650dde0be474f834b1d0e37c274fc0650dde164417c8ead1d3e0b2419785bf0b86004c7578cc905d62c7475a802d1d7e1304298851716462b6c70b868d1c561f3435686ab014221d4763ca711c0e313a762ca2d186d3afe4968ea109713ab601581e503c22a4466484c1001a09ac05f83491d593a3e01683fd19910be61728e8f0dce0be43764e8f9d3e3a3c75f4ec389163942760c90914793afe1728e9f0dde1644176802b152216fc2e180130d5a1aac25c84c10a2e394c0208c2501423adc75ece7b1cdd3aee34d88709d731b6426d88c915e2232a75bceb31d6b3ad446686a311213ad634e869b11093ace434801f10d52f861058be09d63228c00f88909d5f0f3c19483549d5b072c00e4eab8e12007a754c05700853a9e5168a1294e3232445a885b14e2232a751c8a51a5a22c274fc0291522396a720cc37115d1bbe03286ef1cba3a7c6f880c7017e3a8425c8e4105c23564749c539001a10141fb8343068e007435280890b8d39063778e9f00ca37c40638ea10972145c13586ed017e09bc72e82c9065e0bac0f0800d06860d1c00e81cb02a638b42da816917ee3a8c43e8e410e0a21247494ea58c7e1bf2751ce1f0df221dc42487fd0f3639042c388b310ce1a246384ea18652003274fc6ef1cba3a3e1768e8f1d3e122c22c8e531be13a7e72e8e9d85da00ac29c4e9b90d63a665d68a8b9b862a2a6aec5f11ab93a5e474889110ce18fc5328a2f0df92a3e1b08a8e9d2b016c0064e938dfa3a4631f88ae9d1f00ac54884b89d1b18fc4744e8b9176238453888609d0b1c3c43e4e7986fe0f5421346ef85821bbc73c86ed04d61302741c42f14e51a364b289ab0df21a3443a86c31b3622f273cce830582396c1648e791d0a145c72f832f0b6a399c6ac8e169d131304743c0c700193a1616084b89cf33a0c7168e5f0582396c164832f0b6a171401684b90a62145c43e8e3b10921be43818e7911893a0e37782c1059207b417081e1098212e413586ed1cee0cbc2da8e830b8a39a2741c5c70d4a19f2377c6ef0582396c1764e8186c2374a73cc70311721b4446c46ef9cee0b040158027098212e442283831cf20b9429c871f0dde0bde17b85669cff1b1c361889e9cf30b0426084b90a2e0b2419785b51cbe39e47338e7d90fa39ee380887a9ca700fc7294b3f967e228c36588e89cf3009c2e288449c2f385c475870711bd2f3e47288e9179e23aa541ca830dad21161ac835d0012211273bc37f07aa0d72739c3d50cf9261600c801b05850dde1bb832706b101960328e5d005a261473b8e611ce539de2c88e6c9ce726140328e5d005a37c413586ed152212e428b82e103c207b400582c9065e39cc37f8cfb1c2539ce2da8e729ceb22b4147888a9ce738b443e86f91ce321dc42487fd1c6d33ee2e2867d07aa0d5a4c2c0651cba00b40f2898519f616440a8470f8e1e21ea737c8c111d223ac4338a7180ea29c272ec119022212f267dce61004e33ec72e83831cdd2a2e54588909cdf001c6f88e5308b13976013800b000e0d5c00c80c91be139665418e5d11c9334e34c8cd299f701940058e5919f61644736802d018a046425d8a91075206541aa85e10b821932736c1e91cd7063c0a84cfb9cb2019400582c9065e16d41ad82c106b2006c65484b9023200b44c2818f05c217147348d0b19f539a628b8e5f1cce384e43e87011c25399e7168e1f10ee1be442487fd0b022a0c72ec8e90bd623aa726ce1f10ee161c72e87f91c9a23a272ec5870ff225940828c3711cd396672e85c31cb1399635d86c71145398e37c86f70c7238ba730c1ed03ca178272cc00b06b60b0400c8e588e4f1c9c33e4e5f9c12239434f88cc9cbb002c1aa8019079e396672c8e5b8232044425d4e59800e03242604cf79cae228c4728cf71121395e6e18bad1cab227408288a09ca703940644e518b6a16fc7158e171c9e1a745d68895113e226c45083611976284a727c889111e220c65d8e469c9b259461b4e4b8e0621d2724c70311112a8e5d6886a9343082c4d048039a5a200c5514e47911a34b44414e45885e232a721c571119138fe217889680cb019470ec02b00520bb2705ce0b118d01960158bfd04de0e145fe826b0dda019400582c9065e16d42e28357079e32a425c85170a6238740a98e2d10fa38fc720ce1f0ffa201c71c86990b0d38760158e1c9c7f212437c86fd1c7b1c0c1cb4e3b8ffa201c71b8e3991c222ec1b08a129c6f34bc43c4e2d8d761b0c4744e1b84aa2fd2708c63f11c101960158bfd04de01941c2c5911c1d01967088bfd04d61bb405f826f000e0cbc2da80650a2e0ff465485c707060e141a68459003a38b40a9887d10f62a0c35d87011c362952715c8c11c5623aa2c2ce1f15061aec24b870114aa21243fe88071b8616044708d2d1175125e54188e711c6388c31f8699151d01967088bfd04d61bb405f826f005600a40058007065e16d425c839507460eb41ab801d07060e1422c8e2d02a6057403286a505d621f424b8e3510f6387c54186bb0e02295442488470ffa20342c28b3311c138d67178e311c67147c46f4e31820a3832717c51f11b938b601580290396) (ReplayFast.packedGroup 6 0x2c0a78ec8c51b3622d2635c0f118d53c6e788802c9e3305cc78bc07717dd3c5616588a69e2714cc7854f018192064420284be830f3c441d48f030bc2061c7804f118bbe079c2f24f0f8c722dfc4504efb919a22444be88669df3009c3268ef89d9312e41d684591d923bec013864c9e1b030c0064f0b897e157c08380c89e1304144584f079a262222779c5811c1519ce3398df11de611626acc5331ab13c1616888929e0706442f0418b8316179277cc0b901863be400e4a11915639945084f01803a3bfe02c800c9dfb12e477984c09df712f4476803f1df302a40064ef793f223026a0c2091a813bd646d8c2113153bce0898e529de328b437e4b2f85ae228a4ffc2d7165d20be052882f13fe0282775c38306fe1572597c89d165e227a137c26f11393b1e26f835707b612e2756c8a3059a22ca749c63f14d9308644f82cd115d2c5627a89e2937b13ac4f1467389723b240148a9084df0b2c456423985f21b645428a9c80cb0cbc2da82c900ca0f6c11c8eeb00120ca41938dc1137a19cc2c88345069616fc2878b15002e308401682eb15ba0a7c28a8e2d0a62130c203826f0812072c0f88e7d1cce1bdc5168e929ccf18e47334e938dee212c40e8657117e290c4734e678c7e239a529ccf714a63b02610c013098a0b241708ee704f609ac65282ab09863ad458b8e2d1c261aac35685170a9e020c0518e6f16961b6258ac01300121314164891d003a38b405f80f301de13c42618ecb1c2e145c75a86f91092211c3e8883710ea21f47608a9b162a020c6108ec6962b21343fa88a710f628dc45246739dd62c541a185c704723bac0328b151b6e11542758dc1137a002c73382eb053e19cc64681688ce7019458a8db704723bac6e089bd06520c9c2758e6705d613dc00580091d2619ca733c6a51d592c5611c8eeb1b8226f4193832900ca0f6c197835d1cee17142da8e67002e143c26282c91dda397c28a8b151c260b840168eef8a62101a58ace2d1cb22c52776c2ab0d4a1ba2733c2c9123a007472f80bf09e2130c70b85171ccd3bae11c806507b63ba47758eef0b223bb44c74eef9dd601941ed8ee904720d6c776c3511b6d3bae03283db1dd213141648eeb0b22170c4c784eb09ea38b470b8e63109a1fd443a886f10f6147c51a4eeb80ca0f6c7748239098a0cbc2da835b09d6115427a8eeb194a1ab41194eeb9c2e39641648a8b1c5a2c5658a887c9dd316fc2e283569dcf07940f081ca9dcb17b44584673898609bc13581cb0cea19ca6e0c3290bca3984477826f098604646e04edf8b021cf43fd883d103219544758a8511cd3b560c685e48ce719cc0e58ddb0cca3b46203802c9d9f147c46d4ecd85d626f608c89bc9d5b00ac73c8dda984b2244532886686a339840c685e10bca0eb432642bf822a00b211cc06507b60b2411c8591057e39841a885bf0b86263c275845509ea385c1728c2510d62eb474e869d1da93a764478ed111050d460058ecf06a1152625885df080a19321a8c009075e3ab215fc2390b2201941ed84c505920cbc76f851702320d441a2834b1cfe16fc0098e9d0a6213c42a784ef0a9200b400e81e503c2072c7728ecd057e0bd443d8cb90e023a5a772c90905c9276e38c89da9dc73b8c46e870911553b8e383870b11613b86278801c9dbf01941a8800906523ab2766ceb51d623b747668477112a007c4414edd912e007c4424ecd943e1f343e8896510763b3461b889e9dab230476888ea9da722d44658ed186c229da766ca591d83223c530888c9c8f11dc50f46ef81e603d411b43518472164403286ef09d60d4422a84f505ca30947284cf79c8e223a589c8e9118234b447546ef8472164403283db131d0bfe17e82ff0ac90ba60a8800c8473019411c8ed1023212c437782e91b8223ba174c23900ca3b4425886ef02323b346db8b1309ea13ac1ed83570b8a14e4174800d1c2e10142f18c6f1d8233da766c9e300163b32768c23900ca3b4c76a84551b6e0d0c76e8029004e04540888ed10152385272bcbad1cae228a76ece6105d92c4e0c58b1300593b6e142827f11013856021800c85f322744bd88ac8473019417c84eb1d3a08e26edc1ed1bb508e603282f91b6e13d422a84eb07b61314164832f0b6a3b6c1a185c51c2e38541728257121220bc11c815d001938565458e149db70194769c3db09be3b4c1ab4ed99db2237c38588b29db31c1438188aa9c2b2cfc5d6889f113a228c2f88b1481131c8c044470f9cb22cfc38786d51c2a20ea4a0ce59128126f601481111522130a17cc0650582278c00482f9137a13bc2618e9d82323a724dec06507b60d741978ed90a2e2cfc72f84c5059216d42e28e1f1db623ac4de8bce9db7387c72c8b3f1cbe0b2458a87011142238c722821103e93b660328ed58582278c769c0091d5b0be42614b159c3e1b5441d88350ffa25942c08e110ded25063fd88370daa2f3a17cc0e902220322032c06505f22c547568e6112820d2c72e8edb1dad250675685c31daa0be475789409d97329411b4ead9da6397458a8ed51d5a3a3c17c80651d963b6276dce8f00193b6626f89409daf24b40064ed580ca0be458a892d19b60032769c2f9058212e44a0c9410bbd3b462e2864c962b397417c8e6100ca3b347308b149d9f0464766cb4100592c5658a802c9d3f3abc74f83549d97)))) (q (q (q (ReplayFast.packedGroup 6 0x1945648ed700ca052c5648e89096e09ca763cca9096e1b7a74bc4c104da1792742c63f10f1386e73386f49b7312e425e83cf1b71363616888ae95af286c31b8ad699f706240a84a479cce291a51dceb5162628ec77d4b49917a239c6c688da959f3d5c46546df832a09e2174c14b00ca0ba436f83db08aa36dc562cca5159e3b2a36fc6ab02960ba436f8e85196e019422c8e1b1d8e137c2e3806316920d5c00d87770a7200ac20286a50d5a33ec56282009d173a2c4714e1b80b6018c70d4e8585d2122c5eb805b00c6019479e814b0dbe386c26f83571d8e1ddc1ea8531001a00b40c78271053a0dc439085c69c370d34652801d1b8a003236fc59106a61ab46534377853a386a174c2e913c6170c4f24097846e025c11842e98296019474b8cc91a160cbc2da82e906b60d6473b83771cbe006400d85c51e1600346548f2904f60a7470f8e591cbe3a1443b85810e7a20f436f887c9e5309c40a68f548dbf1ea436f8f1390ea136c4644f0b9992342c6cf800d1952387c716850f1dde00b40c7827104f60a741038e131cce07bc0b785af10fa201441b8a8291e334bc47887a883bf00b466f8b4703be19f26cfc0c50a6612ea174c14b00ca3a5c66485910b7e170c4c780191eaa09ec58e8cc91a163b2470984c104da0ba477c82d11b3e1a6c4534ef99cce38b476986f70d3621244038b1285d33be40b782e89df316d47338e2d1c2621e47358a751b56367c578883b064b201c1924e6b9092201c5064cdf9cd600b24cfc29d133e337a764cca900193b0e2ef8f110c993a5e1e782c1194a164413882731d96031c47681891d41052e0c3814b162a389216ccb2b10f1052e0a581871d2e0b6229bc02b0a6d3a5e2e284df1dd20f6c355837e9caf3b6472b8e31942218fc77a42d9830e0b642e345859c56125c718858486ff3bf422c42d985b2061c1bf8e4d951639321bfc14b06fe1154738cdb716c71ab45b181c504650dfe1c1814b08b20dfc7b14e579ce221f21bfc14b069a0e0c22c8063003a016c16c81871d92003459380a885b3052c2458bd7030e26f416c85c509be3bf216cc1870b8e0b6473e8f5c85b3052c1a6848b17ae0194031801d05b2095c4848725061e06fc11842d98296122c5eb8063030e26f465b837f0d4a0dc20a5c1871cbe0d642e2814b05b2393670b8e5685b3052c0c383590b8a0e0c1608e7713c60b643928eeb0ace04d475b8e650a2e397c7598e7b165e3a5a16cc14b030e0d642e28f5e8297061c1ac85c506b6278c2da814b065e0b0416c82571c2e393477e82329c9b399472f827b1d6e396443e8e670dae1c3e41a896511fa21aa16cc01b130a385c72f8f5b02a6059c0a685e51c3e21f4726870f05ae3cca0a5c18706b217141c1835b00320b0473b89e300ca052c12b87251dd63bf426082d9000e2cc20a5c9e305820d6c00d8019130a081c7ad8167029a052c00385e51e263c2c287853103de00b20c3c1871d861a946f74ec3830e170c4f28e258d4a1b9a69cc86b1cce23f43dcc84906eb1ee4403887506ea32ce7128a12830f16fc2c88cb3030e11542758e1716c63d7259dcb3f1c2e38ac7338a111092211c425879b106e207443a886b1e8a21e416b868916752d8e3568234830f32cc1a985c30b7e16d469c8f65030e3b0c7b18458830f061c239848b10d6385c5d686830d0e2d8c46f88c11b1a23aa5b1cbad0d0e1a0c6d38883111e3634444418788b239f46258ef9097a145c0c3886b10f62eb434186871e52237c5b188c09e5321ac5d686870d0621ec34e888311122d8e23d8a6a830f312c77c84bd0a2e10a43928f290ace04d401681870c6621f435d8b630de93d9669c85bf1ebd3d8e77e8df1152200a47294ec38b863b0a5b1c8491ec222545b188549ec3369c4344f5f9c263d76434886b1d3f369c43e4d3999660d4c2c88d3904ae24241184d39996616fc69c8eb70eee3a7a75bcf111896293269cc5910b7e170c65983531a722a440148e9e9677249c59d4e9f9be2394c35584589a730eb421486ab0d4a1ab422c8cb70462018c77c82c306e212f40dd8b270bc132ce2e185bf0b22263c4f28e9f0032170c75789e5002616fc2c885b51d6e3d7475a8efd0972130435586ad0a2e34e40508eb31cde32cc3808e44996732cc5388701117e11dc5ff4f5d8b863abc2c882571dfa08d275bc5bf1c26261475b8f5b9dfa08da7acc69d10d11ffe21784750ffd3d5e47584db11b93d5611b823104b2019a6aacd5512f53d4e35d86d89ea325ec4db8a6c9e9f18e45364f4d8d761b6476d887f156a224a7a5c6d91db6226c43f8a9b11253d2676d8f1f10fd3d1e59f8b131e8b1b6436a8a9d0bda22844bd88b09e871b1c5e5817b0de93a4e44d8e9311553d0633a83149e7f225416688a49e7b123465b4f3b91d2236c62788c89e731be431f8c209e6f17b432a4f2f96fe3cbc44f4f359142007c4474d899b12223a799c8a31136136c44b4f319e1e1bd2797ca1b114128465088a6d11463cb63f1889a9e03017c6c54c4b875a312a66cc1f9039506460c88cd882030eb40804ef99df2394a74fceaf06aa3a7c2ef85e51e2200640038f0100521932795cb2709713ca679385331df212f2793c3ad0a6212e266cc5e119b20ba21bac8bd13d20d841ba4f2587ce22e2791c7d710c53c8605c801c9e3f0a3c4494b0381ce) (ReplayFast.packedGroup 6 0x1f6c403886f174a237c46c869911be226c6aa88aa832306441948e25047612e2734ceb51c263aca4cfcb951146230446f88cd06c2147c1088dd28ce7124c65b4347891619c211dc3470476064419481df00ca267c01580270ce614e2598c067105919ce339832900120cbc5988e770b6a130474d8e689e73387c79c4b31933e0ca40058009068a0d2401584291eb6143c2608b31002e0674103817503dd3d6e74d84c09de7095c1184e9b8e4a2cc41bf80e30d6e159a339c99f004e00ac29c834b091619ca4cfc5171ab2267c63ace171de5267e6ac832900120d2c26087771dfa19cc63a86b71c2e08cc74d434784760d1c70b899e9d473a8c457499f868e0644194823b03be145c4cf8ef29eaf3bec0058f569de738b419785b51c36212442387fd106e21f47ad8e591cbe387c7798a809eb716d41978345172a0dd21a3c1910652130405f877704760194298802d068e384c77d800b0dfe3ca47abc1691d5a0d042e34f3b919628744324f29853a095c5e7434783220ca43bb8531005a077c03284c1017e08ec1a3899f1e513ce63fe88070b0238e2794c3290eee14c401684c1017e145c19785b51e1639a6734887710fa04146d54f0b9c5a002c2da83450692143c0ba801d1c32399c0c28849109607bc403881d03e22c4c43d865519b317b443c499f86960d0c2e34347868e267a5e7c27103ba0c3a4cfcefb001600245e7829d133e09c40dc8166979f3bec72f8517001605a477d832f0b6a171c5e7834104f6336277dc59106923ab66e48cd999b200721a3c3471d2e061400e423b83220ca411d85c50b7e002475686ab03220ca40ef823b0b7e19ca778cbad114512de59f84b71c7621247394ead86ba006459884c099cf227c478889c86ff2c0c598423b84761c54373423b86fe08ec2c2437f847617142df81910652077c1bf832f0b6a38b428b887d172a397c71d88490dea384471b88010e7e18fc79d437f83220ca426080bf068e077c11d8065065e0dfc76c85c50b7e145c2da8b019c5a21f471d8849108b1bd431f87b886ff00743918dc903fe1ab4187423b8e421b9c0c8823b06fd12de47488c11d5a18fc7788a4286ff0ca429985c50b7e0dfc42284c086ff122c1bf423b83220ca42998531005a3c4403285c50b7e145c19785b5098202fc6738b01096e08ec72f8e1f1aba3a0e47488c11d0623326aec705115a229c36888a48477155471687210a2e07f409a867d0c66397c70f887d1c76212437e8efb0d2a3c2c71b8d5d0ff226ac11d8f1b88ee11e442c4f0b9176324c4304efb9cbe387c7858efb1e3535766ae88c89e3722ec463848510c13c2e72f8e1f1dd63bee71b87f90ea221e42178d5c9dd722ec74088c6896f1c8425b83471d2e3b5e43e8ec78e0a21b275ecd4f1149339e0c885330a6200b43908329098202fc25b80651e2238b42df8e1f0b8a145c005832f0b6a2c042aa8ebd1cbe0d7400d8ce7026e3b1c12c8271105a09ec022887710e23b5c23b88bd11e2230276bc42f08961f344b289ab0ea21be411dc23b0f053b1e163827099cf38b439081fd19cd3af67168721065e0d1c00e81fb19cf19f4319887d1c76339a74bcdc904e12c0619484c1017e14cc298802d0e4216fc5808e770d56159a580c7210016122c1a38567003a05d433a8663160119c6338855e9d0718fc7354e739e721bd2735c36108ee3a0a714c29f19b1386637c87b9143636aa66cc18519b135764668d5d116936e621789f8896f077425b4d5187ee101433e47b9936622ba25bc18503ce39cc00e4385900e0f9a0efc77718963c6a0c8c14b03221bfc37381df125a12e46dc83cf1dd2385c25b8eeb1d7e2a4426f818900560e1225bc14b079e3ba40328e13001a0a7c56441df8296064437f86e7096e2e7c26080bf0eee332428b82e900ca0cbc2da8e2d001a077c7098e170a6200b40c782711b921ee45458e591c3e171c1a6887d1aa21c044718e45041207d23dcc5c306a6004c35586ad00d601040508ebc83bf052c17481910dfe1b9c25b8b9f1992003426080bf0eee01942df8ee900360f540b68e1904e20b1c3dc81de9c33063c01687b98a621616725887c8323052c0c885850f7212e425e8ebf1b722a4413681c51c311ee671287b89c4322ec4718e39197623626e2c8bd11b6239c7338cbb07cd1ee60a5858503222e7c26082e904f63b1c1368517065e16d43dc8dc515162f3e7168e1f1cce1bd442488470ffa20dc5418bce9b8b145c2da859102a205bc5234acf943a218a523ce2d1c52295473588788f73064471682e90b0a09ec28b832f0b6a16fc2e28a8b10fa38ec41d88490dae1bd470885f110f1077e39181de8b0b06440a582e900ca1bb42c28ebf1b8a36e22c2cb9f098202fc3bb8517065e16d47168e971d8e09c40c4818f003a00b429887b9151639642c28e1f069a388452386d51c162b3c71b87f912ca29523dcc01d1c5a0cbc2da85c306a62e5473387b90de93b1e5cf8e889d2f145c19785b50b7e171443e8e2d1c76212456588788323052c76b8e97125a12e425e8755018a07141d6819100193a5e76b814b00ca3b1c25b82ad055600741e78e88896f3b5c032814b1d8e3a2474b806502960ba41e784b70582137c6e4838308b203c431e4e9780ca052c17485c31d2e3abc1e784b704f237240c686ab0c7a03c42954ed78296)) (q (ReplayFast.packedGroup 6 0x212a774c3af18ea336c26180e917f13b962c7861119412b8e0318ae29dc30a1410582629dbf13ac79e458d8b1a0192768cecf16ea1aec45986391b2d3b3e37c86f50c7236aa14fc29f18653ab66db84bc9cf30ecc6644e57865a003271ac8b509b622e2712c20910d138861b088c099cf07141a88ce7177934f6155891c8d1b25943468c371d9d34e6685816312393306652827298eb0ebc19685df08063b0a5eccca9032a05441d685e103d61932580c9b90ded2b8e6db845c94a712f425c80bf074a00724e0c0c7125a14fc13984c31b6e1ffc07a83d10a29157e14f814f19f50c2e2ae830b0abd0e1e2b183870ac1095612a8dea9283191c0c985e09033398457147ff89da3b82387c3ad0c8a177a2c8c63f14e50e0e1d5802c8477006c69e419f84e609dc0f2819883230714163418784ae20b20a5c02d018a130a032c0650bc608ec0a5819107b6061c1ad8c750582130c27784fb123a002c00484c5065e16d46a88383019200a40138ec3040a067c3ff438383220194776891c80cb01940a5819107b6061c1ae8c751cbe0d6c00483831cee0b0411d84c51a62130c27880c90052041c76185651cfe1bfc392887d1cce1c3c11c4065829606441ed818718ea397c1ad8e7705822f6411d84c500ca0cbc2da8d31098613c4062801d1daa143c203802d030a16443928f291ead16462878e591c5a387c70989411cce201440c85af02de07bc0f88edf0caa238a0c3c191138213bc0a58591030e0d1411d84fb0652130c5ca83db18ea00240648029065e354476185b51a7127060c883db0476052c2c8818706520d1463a8009098a019426180e90192007428a8029020e3b0c4e087251b4a1adc18881c10629270673f8e1310fa27047a28ef90d3628ee16b88969383399c41d8835100e25947518a6d10d5195e35586a51b49025e5f680968b2316fc2c8814b047606441ed8065065e170c4c78eaf00120c9c26180e9018a007476a8a470cae0aac352859e8caf03a4004806b0a1e007400984c50b6a14540208eb513823724756802d080e10242ac855b013a3a6c43d81f114761c045298e670cad294e40c883714c221e2523cca51ea92706287800b02ea0024262806b1d6a2704203802d030a07bc0f8887d1c2638b4529842d1076210440387411d46093414782d105e1270675a8013098a15642ad809d138228ee4668f1b147527067098e2d085a23be41d8835100e259475184979cce2702216c6d90daa3b04192828f1dc90c964468ab5115d0ba620e8eee829708ec0c882e909d623bc6a884f509ee131419785b5064a052c00483290686130c06480291d86387c7168e2b092e3304710432583220f6c17484eb11de354427a8db708aa1314032832f0b6a2b145458e251c3e38b44a088471c6a386a174c19109d623bc6a884f51b6e08ec1ed84c500ca16d42c885c3069610b40a582e919ce143c716853f018e12d406283691c56393c58084070d3a00340c28cdf04e205bc13d8a470db238bc41d832510f12c0628783691da123be11d819107b616fc77480090b8a137c27584f51b6e13dc2628065065e16d426188ef1c5a2c040648029004e39e432780891cad2c067788ed910ee21f471d8b011076147c54288da9de31c8c0ff8dc906260c3c12d8ac291df16fc2e284df0476130c0c883db1dd213ac27a8db708aa131403288ef12163c4476a86330c8a19940dd81b9005a041c74d82371de13bee2b483e69de33b645458ef10d763d2c4db8a109c4b36dc673ced5096a14fa521c5f1115908ee0c883db148631d411d80651aa23894673835a9c4b08ec0c883db148631d46a880650b22339c4c74d519c2e178c7714ce780161bfc25884ef09e214c42a78d591c260074761850f19cd31d62df85c506b9290e0c884eb09ea36dc11d86ff0962019476c8e170a6e07fc6a88e790a720224086864f0626286e0dd85e48cc3232c44786a31e6909d66e4827488df290c1b0846e8a9b22f446d8a5711910dd644a889b14ae225a11dc23b032212cc1ed84c500ca0cbc2da854d123a13bc27a86610a6e002c1ba85490a7e067c2f182050fff286c5f681cb02a621d470f88770ffe21c250dcaa313af2a54442869f1115178e38c89d686eb06442a684f50476145c2e185b509de14dc2a48b95065e21ec1ba88491c36286c3458dc48a9b08ec0c8851707b6153471285370bc60d6c2a48c749d370c4c359830c8bc738940c88db70cc20d0c2a6823b0a2e13142da8b270bc6387c7158dc51cce1af47104661832212cc03286608bc7064425888ef0bc606340a54e258a9a08ec0c884b10a2e131419785b509d6356472f8f111c3e38b470d8941108d153611d81910962145c1ed85c30a9a2c9c2ef8e2518ea0d52712c191096601941a58db70cc314fc0a5454d8b8608ec0c884b10a2e0f6c262806509d613c429885330a9a153c1aa801d1d8600b40058e2d0a1e386c4248847100e20dc589866119ce3d1c77c869b1e2a21aa673c1f9062605d40dd81ee8cc33bec78544b791e221e211dc1910b7e0f6c2e2835d09d613d46db84551dd2002c259851700ca0cbc2da85370476326c0cf8b63096e05a45458bad03fe072c778827b19cd08ee0c885bf07b617141ae84eb09ea36dc77484b10a2e131403285b511de242c08086610c6619940c681bb0a7204341898a111092) (ReplayFast.packedGroup 6 0x382c706863908ea10bc5bf8d7313de212442685ff05121f6c3fa87d71f6908e670b8f97020a2374717823881a3034443e42c380c20964249882e81a303441a38e4b0b8a21bc43580d1068e16fc74c82c306c2214443a847f0a3e2c7c4ae8b4c858701842498e71196d03462df8e5f01a216fc43b85c501f721bc6a7887081a316fc43b80d101f616fc72f8e651d0a0b0c2e2886f10e215a439085b5067210bc23b8d4112fa1d643dd84991076102461f8f4c858721ac2df80d101f617147328e5f1d0a16d443782d70ad21c8472f8e6506c221c45f18fdb08ee18cc1618851042230425bec7c30eb90b0e12c849916fa0b0c27881310ac13a162e28f650b6a36844378d411c6225f62b48d6310e20ce421788510ea21f344be88689c631c842e2801304b604d424c80a30aca32e408a8f409b431c840098257121234bc4378b7d1ac711dc23f885a9a5f04d424c80a3197204541884b7d97c615a4438896f867208cc118804502a625ba54cce0b142322b47068d5481f7392c07d49b1914a38d47c18d548ccf0b341c2c361136103ee2e28a99070a399407d4385912e225444d8f331c6d08e65e88b7e81f721d407d8847163d03ee2b485bf1cbe2f8c7df40d190fa03ec33380650e421c8c35886ff0b7e17142da80d108ae131459f83850d3208e441a89651c610e1645d836111c23a9c74240fb90fa21e424f85b50b8a2cfc6b185bf10ee387c07d863f16fa3b645088385109103ee45c8f830e0603ea5bec63f0b6a16fc6b188771c3e2a74725863f1d32095c7ab88051df52a761f3880910963cb2068c5bf0b8a3b645be8e5f0b6a368441a89651d0a034445e8f3f186d0346697889f153a236c61080d09d0b23841378c369a5f0ce42f88d2f0e7a20f468188749c6f147c3f34d639ac613ac245855d08ae19a403240df92ce037c50f4b7d9cbe233445388971192231c7e98b7c9ac716fc2e285b513fd2df62f887051ac525ce19c8e36868f13ac4b9848b068e2df422c49ff9cbe387c59f8c4d1d0a21bc59783e7100a20243fd89ff147610bc19c8fd90e99037e06f844a989b387c59f8e5f1d0a21bc1f38fdb100a228c62688cc9fb70f9c402880910961bdc438842f1a9e1f7c7ecc21111393f5e70f83e71012212c37b4fd58c7e22f27e9c63f11913f4640383e710dd13a631184f90dcd037e06f84e880fb12e403e84c29f9f1e6c4934fb18892309e0268fb0809301dc0248c269f9b21e42b8887110f221a42178f8c9f972ef425e8a97838a2a5a7adc2cb124d0f161e28f5a9f9315a44454e5788060ffc72b4fc78ffe12f226cc7ff09b212e27e2c1b9121510ce21985e0966715c45994fc3875a209a7e0c3ad107134ee1b2893586c624d2161c91703760b0a2fbc10b022a028a17cc2f90daa1b6469d85f704fe22c2626c21118993b867228fbe9bff0ea46ff4be18d822f82662c3df0971041e083802c96fb041c72944478d823b82219cc6f0b3906c657d870e81a315a436084db0db220ec3fe81b1106a1e843e88481067225546628445088e180c34a843304ca098c068814116f92ee613f86c1106e1e8c67082630bd22ee27c6c6cb1f193efe10887de9f7b22ec6dc88c69f7722d4441842f1f193ee644a8e3f13f13c4e77d88b49b432cfc11c8f331c163c4c2f88ce1114e36844554c499db631220efc3af03bd2b8e00b8ae29f6f22ac4bd889a9f6b03f43c14fb3921600327d8c04903a53ebe27a86eb0dce0aa45f683dd07a63ea677e845c841f15a422487cd0fa61d4439e820f0ad23ea27d6c90109f63eae48d86ea9f53254c0e985809f4f10bc5c54fa5977e11627d1c18d19a92e2e3638b8b16df1b1c5b74fa180be2f5a583c0bf160e3612749c51f1d250e961d183a506d93e7e0228db098b7316c5bb4f9d9b6e115a3f5c10511b913a600a87eb09d13d3e47588b31e9e228a7cdc0eb01da08ca7ccc4ed083e15727cbc8cb020a23325cdca8d0dcd12462488cb696fb1d1c5cd8b7d0e593e563058f769f27059c0a68f729f231c6c50b4f798cd23de44c84f8f83ca09ca7c6c20b0ea13e2e1d18f8b07c135ae0fe86471ad53e2e32c84069f13011450c4ded89ea27c467886e713222a340738dec8717154c09a838a9f0f372417083129f0b22f4565c6c315953e0e28f88b881f722f431f86f501f63a9a7c0c87f179622027bfcdc91b753d962118f649efb0f743174f038e1e3c0c016474580161d12781c6471e053dee3ff87549ef303b42b14f77875232a27bac0f3003935f64e08d7d00593dce6c283a90bc93dc61d7870f1282052a6c2cd85003933ae2118cea9edf2fb43754f6d99522b241d48dc88d7b1aec41d81af05a61af27b5c64106ca16b27b4cdb70ea93d9e6528dba87c70f8c2d643c38a8a150c07f87530f8e105419d83c30b012e1e5f686ec933b26745c386f89ecb182c0328cea9ebf180c1488ae69eb70f242c04ceb8c160ea4059c4ed07c100ee227872d016600ea62ac29719d5250e0dc8d0c8d7b33b462a41b1867618042c040fb8d861bd4423880d106e21243fe86bd19a634bc3d48943078a06c407083e901f6308a7abc7fb106e33e27a5c1071e8f038c09b4a39803628e27a2c63f113d3cd602d845c9e173c2c0b1891d17793c2e0e2860f02c22fb41d481969df3247437649e991ce236c4f486529de314cc25e4eed9022))) (q (q (ReplayFast.packedGroup 6 0x31c203ec07d10e91e4e217856912f63d446aa883b0c82190c29787d10eb21d5c222821704321e4a3ddc42f179610865b7884686431e8c19043cd926608cc11a8985152d01f603e8ed91cbe0f3445188cd11ca38cc45985691cca10bc5c08bca879b0f3426d8870879b01f43288e5f1db223cc5088d0c870f10bc2b4874d0e7a0ce42dc8efb0f7616043198d7a80fb01f41c380938e46034412b86b9097a12e4210809312120ea41e983cd1b45108624e8933046624241d483d30842368e1d186770d02078c3274933807e039403340938466024c7298111062101f603e88748d2b1a54499823280fb194403e8723098a1bfc6d18e5f11e637ac7038e5f200223ca6d1c65100fa1c8c72f84c50dfe23cc6f5807d0dfe368c12c8e989b4701f439186ff1d3208ec6d180d1046608c4079851507be0f441eb84c31ca600a40138c6f0bca193c100867a9ff722447fc888091e73fec44b407d8ca201f447950019db228447198c6590ce22cc1088c64942328445e88b1e9fff15a47fec3391fcd3fee46688a71ff3147c6aa48f390ea3b6472f88f3112e37ae4518d0d913a224c5e88d1c91e73b6472f887110fa1aec16b898b17a221da03ec07d04ae0e1a0c3c3df11e501f61c380d100fa041c28a83df07a20f5c26186770d02078c32780291ca60324003818693df2bec28a88f387ae1a0203ec07d070f21d44358e990e0621f203ec0d10476095c35c8d3100fa126c008810715f614540d8874508420db41c64107856223ca03ec47304ae08ec2628013093a37ac00c860b07a237fc0d881971e221794261807d0c66001c0838d0d1eaa026c13d80451cbe0e1c4f788749def275443b49ef885e28643e6896513561f8c358ce331ded0e1e4668897118a1c0c4f740d181a20e1c54984f50d62116425e845701ca01944808f629fe322144458d4511053f963ea885e9fa3222c2f5888c9ef313e448e8bed038e1ba21c3c0d1070e3de438b84ef142e1b9c4bc8fa781ce12f27bcc0d10f6e0e1a749c86910d62eb46e2c6a310e11ede4ed85bf1dc6170c3db866110d62e545d68dc50d0e1b1c53583610a3e29dc16688aa9b8b22d435188828f6f1a9425f459f9cce39fc7718dc50ae23f444248e931c3112fe2cf84e917d90e1e0688fe50f6e1c5c2778a170dce3de40e48f83154a0af431580e701da12fc2b183ad070e10a27c1ca1709de25c449c84b8998b3b8c7c88d3a973b228446588e30d8e15a434f8ff08f6f3f947fc8b9c81bf15a46628b950c723fec06f8fa71f060ce420887b69f4f040c44140df81be22e27c1c8951f063e9a7fdc8b5118a32ec7894ff99fea3fde328889d1116236454a8707003d3fd6662887515471c1c5514ff38ca223143838edc9fe322fc46e84811c5e388c6e94fef90ea1c2c4364fe797ce11127c8ccc515452e765ce80d10b8e1c547f38f9109de3de43734fe781a2171c38a8fe50b6a299c4ee8d3b120713144814d3b913a222c45688d9152a1c2c0004903972a331469d8e37120622e438588a4920715a419c8a1f0fce0d843e686f1120538de462870b114d34ee6628bad112e225471b889a998b1a8434f8884982f1c5c2778a170dce2fb41e98cc48fdf3fbc10d8c5b0dfe1c5c5ca8c17113a22ec70688c70d8e1fba60bc6390b5e22547f3889a8b5f18e42b48b950d8e23f442487db100e3c4c2d685af182e3e0c69d8782982f1a7c3fe833912aa16040d9813f0422305c3ac4fef9fbe228446588e3117e1a7c2b48fdf04221b1c4658ee11c8a1f6423b8f9d1b72399c717871718b5040e28f81029fcf32ec77d4fe581a23f7c2e38fe710f63fb47f78ee31fc93fbe38b8495142e3e645f64fed9fbe1c647f5c2571b9d3fa646483cb11b53f9e0688fdf18b61cc437f887b1fcb21ac7f08fe390e21a7c43b4fe190da21dc5f186c70c7229b42b48b809fbf1c546f9891d1b993f665f1886f1fb221e27edcfdb111d3f765d6887e81a3034443e4fdb90fe3efe3808f6084c31c9424c813504b636940148cb881a303441308fbe9fb315c47ce4fbf90d221ec3808da710d53e764d783e69a8f04147cb88bf1c46351a7a0c5f910f53cfe46588e31a8a22fa796c8eb11ca230476980de9dd304146d3888a9da718e44754ddf8c72238a59dc725061d1fde3fb888a951f0f7c31845f9820a21da130c2610bf2163473885c301a22a3c769824b0d6e095c12c8ddf16753b4e2fc858d04c21aac51c8f9c9d4f21dc742c82f10f939c62758e358916115a401c8c9116a200c4624b3f92123e6c188426190fa39c459f85f90b86034443d87011c6a21bc130886a95e3170c35686a50d5628e43ff84b907eb15741fa83cd08510986733887b19b2098443c4a9d967e385c5ca8e851cce38d46e285710bda304454e82618e0215c46968805101220dc406884b15e209842e74dc59b8a1a445a44e85972a39147178bfe9ce317e40688a8e9c6b1a6c51d8ed2951f170c009858d0d5a1aac7748a391dca16740b08197075a0ea4547801d004e00347cd8057017a32e461fc081008530467c18e351ae52a3e326843292fb2e544508e45117e237416b83848bf325f443e40df885e0ce423b8efb151e20142fd85f901bd25f64be887695330ea427684b892fb0344417c10510f50d1e72a82399c2e397c1a3823915310d1e70b8e5f05de08e447188c711b2) (ReplayFast.packedGroup 6 0x21c41b9869b0ece0214177863911fa2124423884d0fb620dc3fa890f10e925b60b08ca2921f0a1c26d84750a3e28cc7da4767885e1aec70387671136228442a851f0c722b4437a47679c0e1aec1b9863911fa084442487db0f3610bc3ac8cff10be0b5c03a846d07db16a412443738d7633fc46e409381a201f4064800f04ae024c08386290a2a0f6c2ca417d94b2023e4c68a22801f3ad4064807d12da21f4007808f10d500ee03a824f08f21c0431c842f0b7629ac1b083731f3a14bc5568295052e15cc2ba87d90fc200ec4b383350e8d023e7ed80d1105e023c35d8885119628ec42d87010c72299451786f6811f35041428fbf1db62192007c0d1001e01ce417860705961c3c2ca8495084a20ac6eb400f81a220bc6a0817d112e38fc43f889f10aa30f423c804b049e01d43b387990fb2023c039890f08da0fb43a98361001d3b6e16b897482fb0344417872502fa10bc6a08edb111a214c16b8c3d08f201d43cc87d9048611b412583610d7212544414edb850a034441782d710a225d6025824f12e91e9631f8c3d108e29d20bec6bb1a82221451d88c91fa6216c1428a65049e1e643cd878d0f4630f442487a512b6111c21c86fd028205f4296852f11e925b643e807d01a225b435d8e171db6225c78accff11353b6e4b68e171d6a2eb267fc475085e136c28f8ce51e1e1f8a4b6c0c900fa034467f87919a82181c2ca8597065e054c1658edb0f22215444b889b1e6638fc43f824f12d91e4675a8bad1c923c54381879110bd3c5646288851476216c3818b1f145e299276dc49b1a1d33fe6a08eb519fe226c71f889f0e06147c5c64cff9d6a392c5d647ad918a2214190c7030001032643e886b10da33fc06487ad1d76384c35d821105ae0c84734c63910f50c8613f832099d3384c35d8e6714da21241088dea8f5b03443908bc110d61e1e4368ebb0d762c4442882f10f360e1a178c2cd0e0a09fc3d6883b10920bc467086f703e217a43c34bc18932096435c432194da3d4442384c5064103260648e689533158c7a384ba81933ad467f80c900f90b2e30385950b2e3abc5e040c981a23e5c6a08a9916a62b6c02080c90596224c4538857114a220476d8075049e0dca064c49900260274098812b0c5203242ca80091d5e279425c4b53897a130c3ff8eaf0c3a1652165c84105952a663038a990b2a165c1aa882512152106505825110a50b2e6a086bb0596225c43f8ce910a90b2e76d8841059610bc5a983870f321e3461e89f511192d4e429886316a606ba420c8851e2a216c03a88409f2f1c8424a84250aca15744d781310ffe3d6e4a58629037e1a0267fccff10f93af630385950b2e3abc0b18161032d343676c8d0c9bd71d642b888789b473abc6d0cf1118de179267fc07d01a21aec76c887119fe226c7998d7b8a3e11d471f8ce5165933fe068807d10e221d476c86bb08ea33fa686c6bb19ff136c2178ce5163d311675a8ed90d76226c7998f4d0a3e20d44b28b2c96a715c43ac49d390be215c26d8ff8930b0e1c42f49838eda0e1a03ec07d10f90f3623b842f0ad20f323f5c721092a1ae43f589ae908308441268984905f1c9424c87608f230844142824f130516ae17f8419005901f603e8876806f1e6c108833d0eb2098c01b80cf02e635e21c3c21104a23d6a03ec07d105d0b06160838906560fec1b642e786be10241c4407d80fa397c068872105ce092c43883871a9a095c12d8d410b5622744458861117601d414283728b57350443585690d8210bc78d85aa870f21ac43b8e5f00fa0b9c42085690d8221c439080d1085e1e4412c8d410fbe20143f5886f08ee0e1a3f5c721084a274c2ae809917e20e4419389bc8f231b04125872101a226bc78d87eb0f2126be39084250aca15740778137005233fa479c6810cfe1834327484180fa0b9c43880d11cbe1c8423984950d8212643c8824b0fd70b5c108842f0f2715a465f42e790d601f40688e5f01f60b9a2d5c7df100a0e1c43740fb8e421ae424a80fb10ed0b9e17386c110ee034403e87210d72126424a84731cbe27544ff88710f2216ac6a08a991b4116ae2b4842f0d2e1d743ef879f0f86211c16b807511fa09242d5846c8f2308443c842e780fa034472f82e70e421ae424c849508e61e4c46388ad10c222ec2178075042209bc128836118891e4e39086b9092a1e4c3828ebc8f271c1445347918ad2216421783cd935e0e1a173c07d01a21c8435c8499092a14f472f849f0fd60f34456886111760b2c128842f00ea08441b082e6879b127c72f807d0a7a034439086b9092a12643f586c10e421ae424c849508e6397c2b48791079a12f426285590f260844420825111e521063608211108223ce452842f1ff921064bd8f51108218cc3a0867f03e22d4a3c9c6c10f26215a3c8c5690d821c8435c8499092a11cc6a087911102214c21788f28f231e44505c24d049e215a3c8cedb0ad21b04505804b044a1e443c58809070e3eea505c6c110ae216416b81af100e0e1a3f5c6c1118e229c42d8f15116a15a413f821104a216e449387990ff620dc3d18a0b12f612865db84a104c90d1e46f87eb11b101f603e8e171cbe0d1c45188cd11ca38cc76985691cca10bc54bcb810de90d1e03e834694233e5c4634a098eb206ba4c2c1af0f362822011c023035d23ce10887df0f32)) (q (ReplayFast.packedGroup 6 0x34ce3808d32811b1a8c04646d18b721b42662c69b198932f63628cbc94df1b0c53746e58dca2b72207c707081d2d863828b609a9b16e477d4ad188ea2b4253cc6a314f112b621884ac9a97194473349899bde262238dc71b1be62a9c6e6429b849e0a6a35ec7050d791d963518764933f39944cf4bd18e062f42178c6bb05e1350e2e18e50993b1b0464e43cd8d3e0f32699c6511dd12c1e583801c9a4b031c6be46958d121a521c2c47b0709345e00b8f7a9a031a7470146d18d321b42662c7031a01295e2408a568a470d94291438b8aaa0e2a656ce31105d2f3e1708bce99471c147a84c0d8e0a35525ddc42f18191b963728bba990f176c6ad4c778e46353262ac7051aad313e00d8db098471a6c6a74c058e0a35c2488c19512212e5e3448c868f9f13743e7440f88ea103a4fac6a313e92e2e34f8d4a8aaf155c6b54b8785c23ca25b0c6991ebd2cce34e8c5496331a7c5b04ac580362b1258ac4551ec52b4634d8c4e895b1afc2564a678d36361a517c7031a49277e1058d16934311f46c9498593122e5a49ac48d1f41210623b8db88fdf3a3c49647c98d822682397c4311bc516be1ef8dac8b3f11ec6da4547884a350a290c2ef1081147627a8456887f0ee461142d388aa32b2160c32918ed085e0e4843e823f082c35184db0d82301452c41038c1e165a06fc521023e1512068c2d30c861bea04bc51f15950126303870e801f003c024871709de299a024c049001e025c3988217093e0344367821901be1cc477182c10206086c28e85bb0fdd147645d8d370b5d040e44b889b112a040c44e42c1972a2284363859e81bf3b8c16089d7172a18e406f88c71c1a22ec445842f14d622743458b8a81bf34dc06f42c1962a223a10cc60f0b2a368c2cb4217812e012400780d113be316c33382c101a2003c04b89df0cce0dbc39880491c0e085c10c889b1c7e224c42a86390a3e2b446cb42199dc618e470388fd10921e6c651863911fa21243ed879b0432375c42b42198f3626143ed842f100e1e6c31c851f079611a41b283871269085e7038ee311ba22844658e451162219471788e30d8e15a40918bcb0d3e212442687d10fb61d643fa8b6108d2085c10c85470a3a0d8c39787c893bf003c04b873100923b8c74942c184b20b0448e86e30dc208cc1188053037205747d946678c1e3c2c2cb459f91ba228472288b10cce22fa04bc04901a2003c04b86ff145e399c58c8e7f10f6277c2cf886b11fa211c4068b328b3f003c02480970e321c5c5ca807d0b3d2cce25c839510f22ccc2f48ab9170d277e068800f0092025c38c8717198a21ec58c82c1172a277a160c49b097234cc1604ee18d961d6276dc6851759331600780970e2e01246628049001e025c38b8e7f0dfe1c6416b8e6310921e6c65187db0f361c5c38c88511baf0e1c03a83cb11553716444885300ea0f2a67ece071c8a219471787d6999f238c34f8ee0998b381c44d8e3f1142215444f851f15a22a1a651c8a7070e216a60bc3d30c552c6600780970e2e1bfc02480d1098a247437186e1145e2c645ce886b10e22db412c8e6711fa212443887d10466011443b869f1431277e4ef859e963328bc04b800f0dc224740688b19173b058c2cb4b19812e003c02484c50e2e1c6437f886b1cce381c58c8b9d11fa21343fa8849100e1f6c3cd8c17130a22aa60bc42f0a3e0f2c631846908161f5c49ac8610b6e24d467e4b9d9c0e2314453885b1192147c6678a869633237445888651c5e333c5364b159142082c5ce4a2f812e003c38b86ff1d251b2e6e28868812f003c04b84ef182e285c37381c91f063e9c15e4097801e299c00780d109f213ec04b897917d5025e00784f9009203443658a2f04b23de404b86b8945f35044eb8cc504b61ae443a849b1d661c1c5ce46cb801e247427c84c500921b2c7f68ee310e2381c43588770d3e28ba519cb1110d928be4388e67085e23f442487d11f3e1122365c04910ea21ec7fb87071f2115067f988ca8093003c068871500922ab4048c6090e2a1ba4678891d0376242c2778a2f03822c2c1b686790c8e071458a8541093605dc35c838f012202542f28151096a38522a0c71519e218243748fdf13ae3504277827b098a27742a08bad05062e9c3654049801e1c5402484ef142e1b9c7d389908d9738dc1418fe50e161f5442b4049801e27747ef871501a201243658a2f155a25d643a89d71c3e126c35c824b1a8239fc4ba88971126147c168876892eb350473f82d712e928be27c84fb123a264437481c10ed925d64eb8e1f09362eb435c8e37049621d428f87688edb1a0458584268093003c7ef8d4113ba1c540688541155a27747ef80488d971c545334541912e226c71f889310aa147c606404993ae2eb414182d700910a0e444870b110101264eb8bad1c6e21b4126842f0091032658c876d14c901264eb8e1f145e03240248a3310ad0326429888d0192249a024ce1f04fa25d4024885f10c621843658f8d0ed21f343c5854105062a240e98aa0945f221442d8a2f11912ab6274861917d528ce4578a2f94ca03263658bdc81271c0c462407d90de16ec43d400f80fa0344064800f04ae024c392882f0d721254517890909da12e475783d30b2928be118823302c624cc7e3409390fa034403e809310e21aec70b8f1501a201f406480931c2e) (q (ReplayFast.packedGroup 6 0x96424d86b90b863a9a54ac9f510c1296e42889f58fae28ac1c349d392ce20dc3ef8a5b0d290a0e00789d31fbe2ab414189d71759274e28b887d0d3610bc3608ed917022d620bec2d71db205f446f88c1085e1b1c1c2417d8d821a6c108817c933b3b647038c651c0e1b0434d89d3085e1e461088b7d0fad0bc676c888911223ad426d8ffa85b31a6c43e4073920a26ac1678c8108d201c60b88bee8003003c000807310d614c4299851700e2047c34285690ae221c417882d910fa39ec00f44218ad21a4434588e511c622ec380847714d50b6610d879110ee16fc16582d885e3086c210801f05e2170c417887d050a2672178c8e51a66238a038c5310a2e086c03884ef0e2e285c37381c9154a0af407689f50e2e1a44342868b0ad215c417884290ace11cc567860f11ce22bc54a88bc959f15a4348868b115a238c45d8a958e1229aa4facaad19e2387a178c71710460bc430788e71d5622ba178c8ad1d56238a067c74f0f0a033a038c49f0a2e14f403886850d16086c2b4857105e22a544fa4aa39082230254acaa30b7e0b2c4748c21115e2a5445e4aa391ca09bc45688bb152b1c1437c8a7192ba2102178c5170d0a14c429982f113eb384c00f42f1892a15c434287210b8a1ae417889750bd2181c4748c55115d25d6250802c85e3092c2b486930d0a239445682f10f360bde0ea8c1c80e721ac00780010a2e082c03984ef0e2e1b9c37581c912ea276c39889dd12e22a5473f8c1707ba0f644fa82f7085e1d743e1837f908221ba17bc531092a159c17b8307071613041b6800906fd27d673f8fd313ea125424c8a7093eb159c51d81350dfa216c424824f1f9d25d64ba88710d8e10bc43886a304161f7c42382d713ea21ea52cc25d0d7127d631c86fc939f16ec1f349758e2e13bc375821b0dce072415e80ed04162ab43048a951cfe21c4411842f0eba1f7c3e18847108222947ea82cd0df905f6217875d0fbe1f0c423884102f9208e24a882280e7003c000807310f910863c885c5124501ce10d85330a62145c21088711d6a082c360807312ea10bc3ae87c31082273c38088be939f0a144e785c31e81273e417899d8e023cea4bac6c1043610844388eb504161e444ce85c512e92676360820b124625d62178f1b0eba28a43e183610f06074603a885880e7086c29985310a2e3ad400f86c1043610844388eb504161e440e8842f0eba1f0c42080730b7e171445d4073924610bc78d875d0fbe28a43e1884706c23ef40398f849247125421287bb802232d23c8c13504b612643d68541802632e20e8c6c1041610bc3a887df106a211c52c8b3303a2138c4ce442184363ad429e849f00e23b5c217820b04361eec360875d0ea21f7c3e18835108e2104624802d0bd205f421084a18e42171421289ce82fb2f2c452407184363ad410588a7119a09f438286c7181a0b3462a8bcb0792211c41b87a30941000600780010d261a2c28b821b0ad215c4038811f02fa225c44d889d113e228c79987030eca1bd431c88a10b7e1e420bec69100e21a142b4857102fa1502481c6910d1623ac53588c0848318e4432417d8a2e086c12089030f5a05f2481c9dd0a2e086c48185bf05962eb4474870311b5240e5ca88e51c1623647de82850e062bac7a9417d93ba086c703817d0b7e0b643c88867165e1f5c5158a6485b323a41428ace82fb239470588d910c21c0c0be40718ad21a44342851704360b64481889b1126227423a892300e22282491caad188a228a481c6850436240c7718bac920715a4342821b12062ab469d49038436353a16cc8971c6e2eb208fc9db0e62387a000c00f0002047c16c890312450dd6450889b0e0e18e423a842f11463ccc7328e550fc60dd42e18ce49247228444d86a304362a8a481c2d90d46047c10d890313b621ec5d687071fea2362481c6a30a83086c70b8bac85b3047c10d82d91d6a150216cc21b13b62a542a0411f8436277475a8517023e228c71f889711363ccc23a86bb180621543d68fb90fb208243ef411f8436277475a8517023e09043d68b950416240c16c88c0920710bc10586c1124628a41b0870311711eb612d849b185909064ee8240823f086c4ee85170482086c75a811e8edf26dc5bf411f823e217c46f82851439047e105811f10ce2cbc363824f0ed1047e2178703023d090675a87ad11990006000886a80e318e410482d1049a365c424879b0fb60b3c120824308d205cc0b88f16800301c47718000884310847a144dd90520032114ca1d0ede300a048c24d148208940aa8b8480e321ac0078517043621c400086ff1db22ab4038809104510b661b086c71ba508a6556821b1a760b644ea890281232ab42e2809112e901c67038ed90dfe1a8c105842f13ea22ac42b88ad0d8e2dbc02586970ea21f643ca87cd08d6137453c8a2300e213140e982290dd527d621786a3041609f46ab89f50f161b1c3a84d578e16217a000c8710d4600023ddc6a30f7622ca16cc9d50d461b9c6788d570bd21fe4437833905b1355e10d8cf11f992ab638a85bf1559355600683451651248e360820b0d3a10bc08f89231451353e76c8bac9a2b10e41b18a28993b1a8c68a4a6d908e29b226ec6a3009a137422441578bf6055c4a942db8e060b6a01bc2d7006d0a6e23a829a8a4b11d42924bd18d322f42143c2871939) (ReplayFast.packedGroup 6 0x229c4668d1d136e2ad2143c4950b861ae2132c00f0a6614c412b87250b7e033c35c8ebd0aa6154413281fd062a07b433f42658c9e0bb43db40fb801e145c07d828305ae08445088e5f0d8e10bc143842f1cf60992143c8e51da615a46b0426583062e0a07dc0fb10e1047e0fe86470aae0c5c4848f6515d903ee0078531019e0a0c72f86c70a2e10bc08f80fb10821f643f087db0f3e212410882d70fbe1bf42b985750b4e19043218d7900f201dc47a40fb8506397c12b8725001e14c429988c1005a0b5c07d81fd0b6a31342ab8f6512120c5a08fc11f0ad222ec420895d16fd098e24c8cb8806f00dc43540cf8b8a05f201bc869006e033c38b84be819f09942b88289001e21c470985710d221a14363853105b621f416b85171e86211c3d1883710921f6c3cd86930d0a2edc06785750ae61a14458826300ee1cb4399828709c613943a542638d2211c42d48d78819f1a143d188370d262edc4bd8ce104fe33b45dc84e304c619340e680ce85b722bc67488e88513003c29887210b7e2f040be8ebd0f0e23a2132c265001e145c438842f1c260b645c142658e4216fc5e0878710f905f63908495084a049e35c8c99196900de434800f0a2e21c401b8fdf09de1c5c3758b7704f62fb470f8e7f1272399c21782d70dfa211c3d181270d12099405384c0824f0b5c5c086fc806f003c3638e5f10e2145c24f842f024e1a4c2b488ad11ca09fc6068c55059a1c145e584e309ca212442388370f462edc3a3844f0efe00da093c871085e003c28b812702f908e678488ac82fb384c72f8b82824f21c400785171cbe047c43e8721085e1c1445686d1114a17145e0885708f21e4208fc42f1705021e26d8967106e338c5684031806200040be825705e2047c00785170ad215c429b8087119a237c47288e908ea049c70b8b271206170c4b68288824f095c0934087800200c4178817d010e047c70b85710ad21a44342868b0472225c44d82db113908e608f8e170ae21a44342868b047221c40078b2704ae145c16d88db16fe21243ed88411172170c3b38aff121208c40b1825485b7003c59385370a2e11d416d897d0c7229ac5a48cff182216342f4843285b7170c67f428993e62d0457f853912120464086830c810f000401882f102fa15a408f86910d16003c28b808711363ccc389889c810f000401882f102fa0dcc2b885690d221a14345800f0a2e1e0c00785171c961c8c12b85bf0d7211cc04387ad1d7a22f446d82d70709021e43a84db010e339413d82890466011422489670fa21fc441d82da8f07236416b870308ea262c1c2884911761f6c3d683758fae21821b9c56904ae003c72188c7024f181c02485bf0b2a14e475e834f0232242409342f1801e145c0be828305e20dcc1ba889686e70a0c43e86c1001e0bc459382831c2e14dc28b878310e21a6c21783730b6a170c2c68b9510f62a74219863914d617a46084373885e1a6c36083730c722a5a3c1c6c11c2e0d1c72f8a11085e08445b28b1e85e30bc443547138e06225c23a872304ae16fc35c8ce5012e1f8c37c889f0c660b243038ebd0f6e0df42ca42f18506003c178853907ee101429b82ed0f6e397c4388517085e1e0c38947b78b7e1c8c12b86770c362cfc314478390e21a6c360842f10ea0844332c75d0ea21d6439f88350a490bc643887230506095c0078119022e0434188831504f60ac448482af0cca397c0078517085e0bc4389c8df133e11d436387910e231eb443346658b7e18a42ca834f1d5e0f6c3bb42f1801e145c17885b50b8a19946fe89fe85e31c8c35c84731c961a6c21782f10f5a21d400984db01363d4c02289f685e31a6c360842f010e1e4442f40878d36136c7a9883b106a20fc3e887db12ca1fd450c87830a8a021c59b428393b61cc47f6417d85de003c28b887f111205f444786c70c721c1c37a8849108e213441b87f50506276c7fa888a85071f6c383888508ea3ad4448890f09b6359a0bec9dd1d6a22447248bac806305f4348868b001e145c00085690ae200c443f88971136224c44e889f08ea0a0c45087130c7229ac37a88950b86199c4518f3319c900c60be85690d261a44342868b001e145c00082f11dc6267401888770f6e199c7398deb109100c60078b271dc615a434886850d16145c438871105ae00c445588b3070a33fc2e189b080631a142b487110e523b8c2b8869305ae00c446d88df17962ee4423403185ae1a4c34886850d1611d40188f4f1206148c5dd88490b863744433824b154b126c35c499d9dc63b6a018c4750aea15cc2b486850d1609fc26d86d9107620fc3e887db0fea2b4450c88410f06150c01883bf16e10bc6007851705e23f7c43886850ad21c4443a85bf08ea343443e471191ca22b446c84db18190bc644282f1155a3f220bec17d10d50a0e44b889b1126003c28b86511fbe228c79987110d762cb45e8889d0b7e35ea0bec8750002003c4388283133a10bc0be82d71dc6145c23a8aa50f6e199c73f8ecf070a148c424879b0fb621bc1e5846900de0d8c108886d159e096424d896d15d6014c02e8ac700192bae119809f05762fea563c979158d2b3e5888a62954b0004007887105063b8c28b8877154a1a7c7f04aa58d8e3b3c6678846933b10bc77185171a821b1c7c08ee1109105f6141800f0a2e1ca4178899d02fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24047aa83511f251526018802f0c6a1cec3a98231046e0964499827704e606340c982eb0a9200a40068e5d0c9a015c6ff801c8ea7329415283a90a920034063871309860404761473b8062059c4a181c7038a0d4413847138c622a3c49d4269818e1d544e084c304d20ea47ba82328a930ebc2a48631151e0f7466d8777167a14e22a4c3af1d6e31d478885491a6118d61548c5b0c6a1b4635482308c6b059c0e3835115f1104630d8ab885b7006400b862c83e707cc4524241806200bc12084110b7e0b6a2e5c42f09b6297a16dc59905b6002c0b0894b00321bbc15380bf1b0a09cc0c782eb00520ecc72d42db8b320b6c2a64599802e058c4a5454d994a007405f819e89d33294653823302c624cc0cf42db8c360b6a25fc847079f1a6c4e942db8b2a0f3c16d443380a60032208c24109d200c401784bf10e221d421784111c0e38b428f8e1910921f6c3eb885088231ca471682590b4a2e5471584111006232a208ce67085e1a6c20888ab11ba236c45c857105a20d842dd8aab1f39104634d842f1cce1f8c20884db108e239c2b889d288231a6c3f1851f09b6211c663854c848300c401784bf048216fc02483bf0c0e25042cb816102c610447b38ca5003a37041758afd001a015c692441187520b6e1a483db1d1109060178031097e13a41d085ad05b61ab443a88710b3211d42178241116222cc31c8410848311d4217851f0866297c120443388ea10bc28f843314be219216dcca5194e08cc0b189331b0a0074079805705b613022d6c2590b590e8630883a91e223b0c75b85490742130c0638ec8886711d4217851f0866297c52b884710ce216434d86bb0b86021a2d6cca5194e08cc0b1805d003916962e18aa48b3311d4217872909b622cc7698e33082a21243ed8c3b0d62219c2e18259154913963088d84897f12fc15484e50b4a1b8427c84fb123a34e47aa8ca7018e33543598981030a3b342cc45a58552342c4bc86230c4a02fc6c289810826063c49782ea89cb183c69c82f18b3a01942cb4071841a2dc2017c875006201c417884e51d6a21c42d688b3110211d4319842f0af613a428f86430d7618fc0bd81a3115e181c02483bf1282177c2f08087005a0cbc3ec80f905b62b44234802f0f9a16945f7820d0ea116b603884e910e201c417885ad09b611d4217851f0d76172c3c485bf19ca26ca2e5c6bb0a3e136c6b78ab48b5b00c403882f109ca18cc76985bf1d1a181c2e544e58c662ab4733860f0b5a177c2f08eaf031a065448f42f190e201c401882f11092139445586350fc622ca31ac8ab08ea2ab445884e9150e147c45786f50d1616b445285bb171116b630785c3020616541a78ce712323be2272c4e510e9145629f819889cb01c427284e99db22ab477144e585e2212421944e199aa0032219c51f1b2910567198d9485e321b4434887510e21f6c3cd842f08ea147c17844118fc61aec67243bf8b7e2f1a1b9c0bf04f10bde104824d05ee154a178c2f108d10b561048758812313a448c407190d221dc436887505aa21c40388ee30a3e18e43e780910f3616dc23a8569085e147c31c8a7305e30d8c1b2828885ab01c443d428984120b441268a6283e718d42088d2d0b76293a09ec6e71a7a1ba206fc3af0295034636f800c812315a423a842f0b6e29cc1b287f31036212420780d105aa1d4c0f9874680e7201c3cd8209059e1d6421c843b17de1ccc2d6863b0ead01c601880710e2a323c27c84fb1232264437440718ca2037c03989d70062024446688e50da21a3c71683ad00e2131426080bf036101c671988b311be3b64328807081233b6435d807313ae0244217813d115a23647068e0b08ea2a6c605883b10c21f443ed8ad11f7a11a419785c50836126c1af8388827b194409e887480e7194406f803100e614e408981170232145c76c865113ae0a2446f88cd116623942b484330d1e38b403886df098a1ddc1d7800d15fa14fc66e804285131aec76c865113ae02442178515115a1c4c46c413d8d761392048c9d7118e15a4453828f118a3b6414482091a3a0b442a9873b09c2212421c843b0f1e0242039c65100e6037e44288891102222c1b9889080e73b644eb803105e2237c46688b311ca38cc368868f1c5a11d4217865105a201c4262892d19b6003409e807310921bec3198b45002e1d52039c24d0f361f6c1678c8104863c642344071849a0b4423a842f0fce01c43f988490a86037c06886fb0c821d4c3e38415077e1f3448280730006298a038c42f0fa21e6c3ed89bf059e3204234817300e11b462b4843285e30bc476c86bb13ae10bc36888ad11b23834389ce0b08ea302454d8861107620fc3e887db0fea2b447de84690a860cbc2e2849b05cd1b4632885158a2a21d22d4c6f90dea0b242abc63316a1154e35d820905a2093450445158d763b64272c4db07872f443f1898b0a3e1f9c21784750a4615a41048c290eb21d442d082dd0fe61fe41e142f19db200c446384e5118a147c4538ed905120b442628515125a336c2f4800d05e23c0a28ac6bb16963402272c8c5114e3f4c464828f0fc626dc3d444e3914e231c7e988b505a216e47eb443391be23344598e3305a20934104876886e72f4468e42f1804e031425e84c307a22c5c11d851504ee03cc69282db0766002c0cc42db875e06540064289918a) (ReplayFast.packedGroup 6 0x21b42a4887703ee21dc34f8e1f082a211c43c86c3086a21243c787fd10f617ac43485831656082450281d28b973f4444745a1849a280a20ac415159636322a4c24d10d1149636786bb14923b4227dc1c9058d136e1ee835c87873eb409e429b94621bda114c7710db101265f389fc805f21c4017887480631eb445c402f885e0a6c017825700620a74119804504522c7402489dd1cbe11d44a1827704e224cc16487ad07860f3e38183ce878723941e188c0897f24cc4a18276878715a42dc896e853721c443a8229009200bc4ee887d10ee147c38184db0fce15a421789dd1cbe194414d87ad07861aec1048664878737143ec87db12ce20dc292434985aa212214dc4db11061aec1e14269928609c2114c049005e08a41418a11068e11d470b825700620a7411980451cbe2c740a9821b05de097c13484db14321f343e987d112ca1cf441d829b0c962dd436a86011c5e20ec26d86d90daa11d406c8dbc8537377c3f14269805e08a4141887c84771b945584229809208ec4eb82291cb20d1c5088e1710fa38b426d86d509f620d2114c87510e200bc01887191562178c48e81c30476012438c8ab1098a275c28f829b04b61b9416482290e0e09a2114c88f04522192134c25b0a3e11d43a9826910922714428429b88ea1c6455884c505460c3c18b82c9023a09a4383887a84d3147c4c38752847701240178731068e284443e8e1713ae1aec26d823b11c60f0c447423b8a3e1aec26d8639020a1f8c44582090ec901ee104842f18761f643f0878d0ed60a6a024c02f0062276c11d8b1d053a095c0b08163097e16fc3918b870092067c2a680c70c3616541a4800c8093058c0b08049077e181c03d800d04d200b225fc871005e276c018823b163a058c12b829d046612fc43e8e2d1c2e011443a869b08ea136c50c87cd09f7259428f8e1a897f0a741d08dbb003a23b417182e101e6090401643cf8d361aec26d851f0df2248450c4241875a130211dc02f0476276c018824110e221d475a8475079e38b438185bf097e1eb426d8475085e021c67287d90a3e025c79144bf89b611d4217808719ca1f6428f8d9b1f090f3e2178e2d112238cc47482090ae21d743e186b118761c42120c5bf00920efc30389410b2e0b2c4128411068a372466a802d001a0b8c7b6423b90e200bc4ed823b10ea385c71684751d6a15ec733851f0dea212442387d1106e090426d8eb91d82286410f87648483147c217889111d208245c6423b90e221d401782ef13b63ad470b823b04820f3c164803107423dfa1e7c51f09b611d42178e63070a2124423884d19ca1f443ed88370fea170c50c83cb1a06220c45f804d009617fc07e439d817e2fe2120c6bb047700bc4ed887c80f70d246e08f66805f21c4120802f04763f7c72f865100f6127c76c887d1c5a21d41ce8259079e136c25f86d5106a259428f80970f7112fe2f8851f17a21ee21e7c4751db222b44728e0d0b9621821cece2d1db210bc70f847509f612fc1ce84db079e1b54423883b0ffa1f4450c8045046a054c2a48582873b11d47168ed9085e22cc71988e9136a3a342918b8d1092211c3e887db101a2c6423485cd06c60e745cb87be897f3b6423a84fb1c5a10bc70f85a10be2136c28f84bf0f71168623a8e2d1db210bc4598e3311d226d45c685f50be62124423884d0fb61fd42348c7f06c62e5c3a54549998a16843f144fb9c5a10bc70f88d911ca384426d84bf0fc508ee03d82411dc608ec1a38a111c5a3964733851f0dea211c41b8d0310f908ee11d8031005e0aa42a4800709f624740ae8f548a93090411d802f00620aa443a851f1dc601ec438847510ee1a7c00580071c3e342c2f48ab31eaa054c0ae814d1b0a305c65883dd07b20b2472d82eb0ea600ac424836d0ffa1f6c2a485830b6a325c1c4423b9dc601ec120823b1cbe39641a38a111c5a21f426d86d5106a259428f8ed08ea7147c20a470f870a21ba2a4c42f0d3e11a42c185b71c4508ee018802f055201ec11d80c719aa067c20981b90da21ba211dc031005e0aa4771807b048221c411d80bf1eaa250c0b38cb1038e0b2468586e9098a21dc34f887508ea1aa441680450a3e28643e68965082b399c37d423b833e09dc00d80171286291a03dc031005e152403d81b1832a1da46fd8645005a031413b8f951949052e76c86f50d76105203dc02f0a923f7c12080310ed2052c063870f0ea600a403d877f00ae06c435487670d5a3e8c139820113de39720d8c7690e1e00a4063807b0efe015c0228e071cbe329c118801b075209ec6fe8cc90c6613143c18870829700c401785490ed23f7c1208e5f001a0ebc0d887770052131411d814b02ce080428b8afd0dde32941ed882906be0dac2e289ef0d5220b4022887116da10bc4d647839db228643e687d112ca20ec7a984148e1f031c175802d0fde09cc10b870e84d3031c014807b0efe08bc66a8afd04d11dfe06380431672349203dc05300f6010a3b4c647032637ea20aced9082a22ca0d8c02d05d606c400c8f668ecf031c652822b0752010c59c84c28ea7250c0b381c519a918d615486350e773e8c0064635923a342c30a8b068a9309040188549032a18d40a8817703d207ac4cc4635806200bc12085490c6a06540ae8f931b0a2a3c1e98947164e1d5231ac195000e0aa46588277017e)) (q (ReplayFast.packedGroup 6 0xc2c2a784ed0ffe00b40fcc1f91f0d0c2e017803b0a6214cc06d872506d6145c29e849f15620c2c0168e5f14220b845c387870d7610bc1fa87d318761f643fd89670f1a1fdc53c820900962874127832f0fbe089c13d857f1d16064c4148ac909c10c2e01780db0e4a2ac401d851706fe35645c38e671c5a3ad4185807d10f61c0452a8849100e1f3c67b442184b604d424c854084c7096c09a8262882b03ac18b437f81b600ec1d0802f0a6614c43b88f7e84c31c9412d8d2e81b700bc01d85330a62145c29e849f04c2131425984ef1c26036c0168e5f14221e1c292827b0e21036e017826109de1ffc01d84f109da12c425985330a62145c2bd82fd01b63294388802c85fb06345fc85e484c300ec28b837f05fa10847098a111c5a39642f9841504c210bc42488470fb630ec09f87d304b201f47ab8876884300ec28b82fd06fe00bc38b86eb055201f44388e671c3e074c73584e885fb0dfc017803b0a6614c428b853d093e0eac0168e131cbe28440c987871da21084424842f0fb630ec3e9825905fa32946c28ca7038e327a17ec01b07523dcc2f385e9186a2b8417e44219422397c7098ed10d76212421787fd0fee0824210875889d322fc38488a487571c5c1e1437f8076145c01780911c263b4442487db06fe21c209fc8c9108222f206dceb50be638b47098ed1105a0984424884f07923624369878f0f361d043f482d119020934520813f05e6335c0ad80db0ef50bf67098ed11092211c3ed883715ce2a8c46642619c3621244238807106e1fba048c71701221baa01dc02f0a7a127c09e82fd1c5a098472f8a111cb21e1c733803b098a3cfc38089048077127c017853d027a098472f8a110f0e0bf471683ab04be12f426b893300760a7464644d78e4a04d424c856080771f4c2178e671cb2397c6a3880b1176238c104803a87eb171c417426185fa00bc1d58725027a0fd427687ff0026098427484c5121e0b2426b490f9b920a7c13881b7104a2cec356859687eb12f425c80bf1d5e23bc35583f491df1f1c48985949037096c09a8499013d13a612b8a9f09d1135e7168eb50616206c7338e450e02135c7228a61085e232240dce2d1d6a399c03e87cf101733dc441885310160d8460747cf84123f62185ceb51122082471688eb11d23a342b8881a85fb0eac017813d0f9e0bf424f853d1cbe28443c384c509da1ffc6e4830b05c60b8401682c91cbe0d447e085e90c663cfc473c70107b31aec580430b8ffe3e8c564890e85fb127c017853d027a1f3c72f8a110f0e0eac392892d19b6003418582c905c60b8401683ad1d9212ec4a385e904d618cc1fc8563026a0bf449987d3046602344418b8b11150c2e4968cdb001a065424f802f0a7a397c50887871efe3db44cc8ac907b217a4319827b053a0c2c24c87d311ce20ec57387011a8e238a473c7fd0f1e1fdc401c20919391f4e432810510c11f3e01783ab0e4a0e843e78cdb06aa0e741d684290ac6157409986ab0f8e00721ceccdb125a3b241ce84ba8f9f0e8427887ff17f206341a88ed5096a09d21d5c02f027a14f424f8e130fa60eac72f8a110f0e1f3c7168e591c3e399c47a883f11de211c36a880d098a12e41ca85cd11ce041447047cf900613b43ff818d102230d417583510f9e321c41c48119b76326c10b84b50bc9200e49684b91e4e1d54487802d122220640e28bd887571f4c017813d125e0eac00480c7138224b426182eb09da00ac1d943ab805e04f43e9892f12f612e475783ab1006002c0b08af11291200e75783950be638b47098eb5105a2044401883f0bd21b4c424859d0fd21e3c4038153148233da408ce671b5636342b885ed0b9a203c4088807107a1fbe3f78ea2875700bc09e87d3125e25ec04183ab001925ee01784c509da13c43ff882d12df058c523482d8be638b47098eb5105a20fc6d58d8d11de29821d5c4bd09723afc52980bf07561f1c32b8af10d5a1aac009813715b602822f9ce1311d6230445985f311d124be017892f05d639843098f7a925f0e8401789c11b763d9c48f800d0dbe02fc5fc8191131d247e1d78cdb0ffe085c76a48f59b560b4447a490f801a0ebc66d84ed06ba20e44148e5706d5241636a883b100e01f46a38e3891eb0414456483f9cce1bda416c849108e201c41b8ea3162625a467b481b919a230421785bb1f39200e73386f71092211c40388371d462c4c3f7c93f19ed1fa645388b1115e1a6c4778af28be70d842dd85f28fa700bc09e8e130a7a127c01480c5097a130c26284ed0ffe326c757810b0cae1f1c72f8a110f0e1f3c7168e5911de1b523e7c351031a085c13b47c78b36071c2ca47b9818a3bc23dbc0c509791e1e4728d371e59034606f80c51382034206fc0270052037a09ec71709de285c09e8ab1055a24641ec89390ac615746cf8499026d1e0e4488d6d111501b600c80170c61010e063802d00861c44078806c8eff0f7c316477185c200b23b5c71904751d9e7aa8753817e1c467c782768d9f1a0433b81e30401120e4d38a0c864b2a0455a83250be2222a240c481116a120c42c44818902121c42d46b19c5a1bdc61b83251d190f561c8838f07aa10aa332c24317263c12325cf0f0c95050e0a188528c972d6478286fa8beb130c69f84bc8be70b440fb45e39cce105442488070fd107de7628a1283a7) (ReplayFast.packedGroup 6 0x1554211854b0aa215640158a591a4201ac0048e7880d72c8c04e8adb00d603c438843258362145c06f803b005e324406d8e5f0e420c942acc5b509ba38b443e8d5d10de0d6442281fb109113760c982690bc10c9633f867703ba09a45f984fb04e109a61b98afa8363037c01d802f1922036c72f872104d216d40d882c903ca21f435d83250cd21784437835910ee07ec2ac886d1092180c2f886010e0a15241f886bd11190c9635d82c91bb617a4094886f06b207ec26e41b184d216d406f802b06d600ec0178c9101b6397c4e081850cea108c73b81b11c5a21f4437835903f620ec43687050b8e131419245c7805615040f7817500160ecc25c41fb8ffa201c4b98e38830b1c841bf87ff030a07ec33e821704e109a606f8013007600bc64880db1cbe1c8443e86bb04d20b240f086790bd204a443783590ab3387c31e89d5067238ec26ec86d109220ec35d870511f6360c37b416d804e00ac414860d001a05b466f4269805e046c211802719221c844e0808304d213c42ad855900d6027452c42698a8212f405f801d03f619e40f784fb029e05d20d8cb5109b9046e390867f03f61ffc1bf40df81b600ec0178c910e42356406f811b0b8e198c0d882eb13820dfc27684f1194a09a452341b18cb2019433180290afe0dac327810b03623d944148c13194a00347d187fe8b8f00bc01d80db0236356406f85c7084610740168ca5018a1ee413b84f10ffe250c0c687af1ea9171e64887210b8e19c417589c107ea0dfc33e84ed09e21ffc358c1c7148d19c639080290ce2042c609856509da13c43ff84990d6e1ebc523815d166119c606283f504e614fc13c867d054e1ffc49e8d9e8b8f06c47b28129194a19f47b8873b0401046e017803b1ab2037c390811b0b8e198c175810b0d5615922e3c11b005e00ec64880db1ab2037c43e82eb018a042c3388c130b8e1ffc0e081b704ed19c606d803b005e32446ac80df10fa1aec08d82eb059216d433487b9098a1ffc338886f06b221dc19c8e3b10da20ec42487050d6119c60c685e08c7b22b4445842f0aa5171e35d802f0e42304c2b2867d098a11cc2f4812910da21bc1ac88770e0a330a08dc02f0076324406d8d5901be16d472f87210236198c2bf837f098a21f435d802d0c8a21bc1ac8877067225cc400873f1c8d046e017803b1922036c08d83f50b8d17ce6c682d11485171e01785c7083a00b22e3c02f1ab21c8433e812917e613ec2a7827086ff0dfc24c855c8a9f2bdc49e800b005a0ba61b482e88253345c57d411b807600bc6488d591382037c062854f00fe046c094863c8a9f00bc0628499025619c4271c4ed19350d66453870509c5037e06d803b005e3244390854f0b8e0bac01480c50be6193c06f81b106b239740068ceb0ffe32947d145f39bb2108c65282771aa606f43ff87550c5d171e017803b0e42153c5e080db192227041fa85c70afe00b420e8b0b0c8a0dfc5f987ff00ce2b122e3caed0cf232947b3862f17e6071c7aa454f807600bc64887210be629642a782eb0052031425e84c30ffe15646ec88f30c9e17740e082768a9f0fd42a7857f005a107458585c706fd1dc646688e5171623022f9c013007600bc64880db1cbe1c8424c887d0be60b241758029018a04ac08a84bd013a131427684f10ffe01ac3d78fa315f609ec0e086790c661b4c38288a5115a1d9e61188a68da71aec68245f38be60fd61fa82008be7153c2bf802d083a2c2c2ae85c78ffe085c619457f80520344327454f9bb22bb420e8937055f326c25e419d8e0a29f206dc02f00761c842df80db0a6214cc157802d033a153c61a81e103ca264c33c861d1b09153e2a780bf126618a4562801d084627344c9454f84e609e465281dd1325067629985bf0e4229642a8819d186a13a60f0867e855f00bc06d85330a6200ec2df872117820b2c016819d186a078433f89930cf2152c31480bf09823abc1d9800b16510676648819d017e252c0c88d22833b18f413c84f1031e13047578b2881b700ec2df802f0e42036c0ce802b083a0bac157837f09e21ffc3148b0b07eb06dc0e0827086ff158c7a584bc833b00bc01d80db033a0abc1bf802d07ea13b427887ff0f5e25ba1fac721125a0fd43b3816102c613a22a0c92d031e0614274ca5300190fd665282a7084628021bfc2af0b7e3244390802d14b22d4c05f8629129616540c888251d5e09c425c85591bb50abe00985bf19221c8424c8bc116a602fc0208adb0c52252c04e8595032220947578271097230d417581e10ab619fa0cec721077e181c7578f7113ca0d54211855d09322a6206dc5bf005e03145a9403b805e00ec000803710d2036c07d8283027f227445081051145036e0178001006e21a412b8725001e14cc298851713b6108454f807d10e2036c73f8e671ab239bc0ce813f03e22cec16486fd10921f6c2178c3b10a104fe733842f1e362ffc3808a551092212c3ed881d1e6e04fa0cec8710d36399c2878e7f00fa05d413d82af033a0dfc0f881ef05921bf442488470fb620dc2178f1b027e2ffc3808af286ff1a6c733842f1e362ffc3808a55157621242f6830b8fb604fa06dc0db06160dfc0f08e61062e04cc5fc437f86220c3c09981e303ba2fe42f0430b85da19344f9830e81b7242415783a90c22065a01dc02f007614c429980db0e4a))) (q (q (ReplayFast.packedGroup 6 0x1ee43cd883705d621c401581e5025a1b5c13d8cd51aaa002c736836d0e22057c05f801d083e0d3c1c4412d9b1217b421782f7115d037e16480df1cc217a43098bf90ffe02fc388827b0a96145c3aa40df85d614cc06f861309b1046e41f8847106e10b206fc3510ffe1ee2063ce591cce21f4021c6bb0dee211c41b8ae71cea3c241478868807b031c01e89d7005e046c7098a1110fa23d435d842f0252145c02180de8253384c43e8ed1109221ec3cd8105023f22b417b888a8087064c1388193008613b440840439382336c0068043168e2d4208dc03d005e1c5c09e83c30a2e046c436870910f5046e0e9887081b710641b383831ddd031e01e89d7007600bc0638e13142205dc43e88f50d7610bc06d80df9c3e20fc4248e250eb1036e1028e1300d600b429889c101b62b240ca804302a1036e20c85310d7600340b4836719b6207c48f84c50ffe18cc0c681cb0dee17a44dc40c79ab204f2059c857011310bc61d406b8a66034201ec02f00fe00ec2e1803d00d600ac04480b30012031c388853f04f20b1c00c87ff0766037a059cd55031e09c413c8043017e13ec2cb40898056064c69081eb0112266c6aa408981122b22048c345001902260218cde80d7170c03f803d02ee01aa03fc4ef012101ae0168531138201ac1d6839d09e20bf43ff406b80fe02240468345069e164c035800c811b348c2cd40899a46165a03fc07f0b36165416d819080ff0d141a7800d0086165c035ccfb0c59010e4128373032100f606284e30f7100ee017803b0e4200f4000800f006e21a428b85310a66095c13280fb112e2254016889d08ee16e42b4811f1e8a2e2201ec02f007601ac01e8b1d053a095c1198043097e004c13040438e42095c02182e3053a2c74210816102c624cc3ff819f09823abc1df4043853a23fc1888135126500f6035803b005e32443908eb5007a0b2417182e100fe004c43e811b005a3564438841d011a191409480890085023677b8e2d01b6360c31f808d10c501fe01787210b7e00b4298804307fe01fc585861d0c521ffc0998c5c80871074298867f03fe0c043ff8562807b00ec0178c911d6a01ac021803d10fa21c405986330c8e38b477b80db9c3e21bc0b689730ff225641f340b3807601ac021803d005e3244438887d03fa3ad439080db0b6a137471680b30bd221e431f8185025a05bc0bc81ee830b21bc70f818502da120c4b941859716238206fc26d098102ce0fe8727084602ca06dc1fd0e422bb433f80b39b923e1c2aa855b0a8209c201ec1fd005e1c842df803d1326079c74b4043807600bc6488eb500d6010c31980db10fa35642bf802d083a0ffc3228e2d01be16d432c80650166372443c827102f221c4096ce1f025a21bc40785cf1c3e17c40b6c88b085e08247ce40df807600bc648804300d6036c3908d590afe00b43228e2d1c3e0ffc43e863300fe2c2c2f480df10f205b440785cf02f209c20b6c80710ee2754789812d90ee27542a840df842e12e206dc02f0e4216fc165864f0a620ffc03f899316163724574862880ff07fc3ff84b8808700ec0178c9100d600f4009804301be046c6ac89c100fe04b4016808917e6153c74b801b09da036a044c41d0e42022403287ff14a6158c1b481331f16007208dccad0a66098a06fcf651efd010e017803d19221c844178d591382010c03f812d005a107433f867703fe1ffc31780db94a60e8c17440439ab20344016841d025219da01ec02f0e4216fc417803d084637240218d2316f5010e2118dc90c3a18a433787ff026602fc63580f6807b19fc33b81ff0c3618a43ff8dc9026602fc07b85630ace0c447788069007a14c4021406b807600bc648872101b6397c06f806b0236191c0f381ed03c6387c716827104f6329421184ed06fe145c0b685b503f505b67168e5f0e421a042f4816d04d1046e017803b0e42036c03580df039a324472f811b059207840f281850b6a1da4716830b084619a46528d8503423b9c0a9887d1c3e21dc437835912aa1fe4400873d12ca256439f883d064a12dc37883e6896f39041f8842f08ee14bc67683350e910c966ae86f8861700ec0178c9101be01ac06d8721023607940f081850ed238b42da8e5f1bb617a45f982690616145c43b886f06b20ce479c88491aba2112185c1e5061633543888f55038e1ffc2ae856309323d2a185cca504d6085c1e984ba84d33a343b8418595da19e46528d8519aa005c358411b9cbe00bc0d8827b194a108c0c28517023616d426e8e1f1c5a07ee74188771aba21bc1ac8339108a23c41858848823700bc0d88ca50846046a0d8c27304e202fc06389431ea9046e72f802f0e42046c33f86770a2e077413482711c5a09ec43e816d90de0d6477b88771aba0ce425b406b81be00ec0178c9101b6397c03586330c8e387c716887d10de0d640b689d50c7905b643b81fb10da212438286f70be62e2a035c0df007600bc64880db1cbe06c428b8325059207840f481e510fa1aec03585b51aba1be442488470ffa20dc0b688710bc215460fd886e82db16d435d802b06d617a4573827b1cea33540b6886f12e60d620b6cf6506ba05b2035c02f192221f428b80131cbe1c8433f86790aaa15442f48a5900d6335413d8ec70a971aec37c89b715cd0c960d8851701be004c01d802f1922036c72f8721064a) (ReplayFast.packedGroup 6 0x234a240c6a10449118e03a847d18a106c624981b088971bac30b8aa6887f012c242844a8357254c32a856f0356056221ec8c711a2131c46c437b86f6235c46f84c7119910b624088b9090a217a155c6e90dce0aac553420d8ada15dc30241ad835a083430285790fbd008e147802288432fd465b8217188d0fe634c8ce087ab045c29c43c5803a25e455c43c3919a235c26389c68757041446a43a5885e11241bd84c711ad0876004808282ab1fec66981550c9220dc2b58a850f520f1410e82970fbe1d2c21e84e687430fe42028564873b095c5a7438b8b860e0e2478b20814b018c12c84931b6602921b9c20103ba078413841e386fe165401581e306e619da1bfc59516161a041b9c37d13d90da638a895686bb0acc38c86e886b31c5c37486e706a3140c5f642538466329c03189ca83b3094c1688c710f3606ba0cbcbf90b3a058c0b081d9032d0c96078897886173f143a243018dde3d5217fc7c308d90bf646288f911b10b1618783151b9224240e480ed05890bce1088a2885d311d444d42238dd6088c37342cb9196291445a42c7918a210445c42af94322312143cf211d59036e06d888a8507085c6d7426f91d6223c14288a0840f081c2e941a98352253421f40db84de036a136c08d1ed109ae25e8bbf08b909a627a861705561bb2132c5731a290986009809a8453057c2cb422395662f6a107cbc30dd5030e06185f4840f1a2c2e842059e0e226a0fec05b03f9048609082f283fb3b2c15281b904ed068647581a1116107ee0f58cb883e720ac1ea41ef808a131422c41eb827603ac077845883a73ab46db8fa48363015422d41a190ca237445089831765032645188b311be219c0648890831f085c0e389a482eb22c40ba88ae830b2c2428e417d89ea3ebc3758b09063611720bac1f3115505b634e822882d72b8c00e4169912e38fc61d8854816702cc453413d8f361682096c939199104a635d8a490de9047e1ed835c81f70b4445940df8a2a09e206dca6510c1033e04c8010811f0ce45118858811b063430685e080ff233423a88de80d722ac640888880871c64558403d8412222a01dc361185100de171802c801f3c2473a4001805e00ec01e8001001e00dc43485310e4a095c14180cf050e03ec09f403d805e00ec24a803d00d630b43d685c5084a095c491853118ee0bfc021406b805e00f4392803b00d62c7414e8257170e31b414383170466250c09a893304ed01ae017803d0e4a2c3c01d849500d60b8c170807f005a14c420c855d0aca0bfc26287ff026a1ae42da808d0bd20d4472c408d8f060824046887d049e1f4a03fc2e10e4a12541438d8105c20b8c2d5406b805e00f4392803b092a1dac03f806b0c4e023c2988533005a036c06f80650d5a2f3c6e484ed07c2159c1d2838a81bf125441787ba81b7107c2aa8dc903f21d4c00e408f807a00bc392803b092a1dac03f806b0c4e143c4e08f991b920abc13880c5017e05ac00e855f1c52003406d802c80d700f4017876b00fe1e0c508806b011e145c298802d0326266c041827104f209ec56d881b143a031e3e98866811f00bc01d803d092a1c947cc8f7e811b284475a808d10fa1f4c35d870108f21f54025842f11c60a5c107408d90fa1f4c0478a8080ff00bc01e8725007612542e1882f0022010c2988533196a107c2aa8dc9062609c40ee802c8087125439285c31f323724157808d04e202fc1a28825003a0a7c4c7403d805e00ec24a803d0e421714212807f008605f45e08531135d01fe03f853302161592021c02f0076125401e85c50e421ae421280430b8a1c847cb85310a6625d430e86290ffe02fc41180ed04e501fe61a84e905d5010e3f58531196a296404c882309da12cc64d403d805e00f40218ea70e2e13bc15486ea808700f402180c7007600bc03f811f05b6037c652862d12de06f466a40df805e00ec01e8043018e047c03f887d1c5a384c2e182c9092a13b420f834f07a60e241af84b90a2e037a08fc5c30251037e41f8849108e1f6c4038ebb17c621e423885b3047a30f2063c02f0756037c063811f194a18c400b8fa30d61047e27683a91b3e30d417581e50bcd037e1d080c70c261ffc6c281930bb6367c1754043807a00bc06f81b104f60aa465282a51c2621f472f804310ee38b4541883512ca125c784404389da21f41d48cc9023e17a470986bb11ea010c36b8517106a294c4b2800d0aae1bda08fc3a919923ddc0ef800c81bf00f4017803b092a170c03f8e1301be143c7168129025a107c1a78393023e0042096cca5186618b2094c5970b2a05840b1834f0a99047e2e1802f0b5a096400c801b09da0d3c4b6820711de16540ba84b90bd2145c6ac81ef02f2399c37a8847101a21e408dc5710b9d037e1d08f66818f39841a882eb0ffe14cc3aa404391ea152a01ec02f007a0b2406f89d70086046c70980c682371c5c27786eb0dce2464135893a808700bc01e80df13ae0b241d58e13142221f435d842f0252046c09680430f1205ec47d820910761e6c3ac8569023d04b62f48e608237145c21786bb05920bac014864d0f6e13143ff818d0236010c540878902f620ec1048a7d0a920a3c3e8878f0f3630ac1118463143e309c08f411b8bd2178206fc03d059200bc01d84950b8601fc7098eb510fa1aec06f811b107e1314424884710f6)) (q (ReplayFast.packedGroup 6 0x15e65bf889a8aef15cc5b344cd9b3a3752264c5970b2a058c4bf44a580c6140422c4167838e059a0f2c8d90a36234201bcd8f03ca00da1cdc06308b9099e29388d6840f358c78d88b4824b095c03340fd98be21343fa8527086e211c3d884cd101a1e8c31b821105ae01e403b826701fa132425285d5040e15dc2bc85ef015503f6254854501fa0e6c09285ef0eea2bbc2e7459198a6257462c44919b6e1242284cdb71f5110ae27f86ea83b71bd40ed86f8882710dc7ce4357855625e428282ad0dd50c0629385908553095c39286b883fb2f0479e806116c636720f9c60f033f1b9c2ca83db17d503363758505174103060c1875880cf22b454a889c80b7014c03380c10052394c02d40c180ce018c066801b17ee10ac0608231038e004437486a5196903060338063019a006c2158c990d5a32d202dc06700c6033402d8bf700a60304006801102ba08c412b8ee303e613d422a8b57033e1aa4374419f8bd2185c43b85e31582067a0f9cee30dd61bb45fe86b30bd2185c5ab88770bc62b640cfc64b1cce212c40e887b0b6e194a066caa9003a1c9c37640c180ce018c5fb834306ce115c55480c10462071c00886e90d4a0e3a060c34300a6095c64c8ee3071e2c942da86b308121ba45d085e91cfe21ec6a58a510965019e5fb8053046608dc058845908b6326455485090686313c0ae86b3001a07cc01480cd187d014e15484130e2e1c6438a8067000e00240cf830100a6016c1198c6719321acc35a801b08b607f41ab80c103e608f601582ea80a7067c18082c908261ac425f87150e2e1bfc029823c8b930ce442c419f897e019c004800708261c5438c871700a60aa42e480110c461c44139819f177a183c35286a705d6165401481f313c9188e20982a900ce00fc35e419f855209dc0cf8017003606f42868d0a8b93019c20982a900b628f411981630d6a2aa422c44bf80ce002400380010db624b46648f350c6a2e7a180c067000e0aa44c0803f158a319a129c86311a611f421b8a5e80cf014c154825300ce0c0411884bf046508f65ab8e0710ea08f446188cb15a61b1431c862e847b1724430885d10ca1a7c68385690d8a32f431c823d0c5d0c06354841280cf0c040338d0b0c4a183c15482530826014c499819f0d522a7a180c2a90d7a104a129c0671a16104c154830112f2188c031825318821ad422fc59308bd0c0618080670de21a2c2098d0b0e2a1c34315872787ba115a386c90100c61162345c41305521ad434546f18826019c68582a9196209dc08886a90466094c64183dd0dc31a9c28e46d188ae11641ee88ec8603019c68584130552006c354825280cf104c02982a90dc21b6c6348067155206e43684067860205340dc806701e61af6354823280cf019c00e823318ce0f6c359859488270aa437584130d7a1b6e27a800088270aa437486eb07be19d400386c917420074209803f189d1b2600b80f318cd1af615486e90dd60f7c33a8c69037a2aa400e830101e605346334053855209645fa82310466000402e80530d7a06e400e86c90dd20f7c37546c985520964119805d17ea000402986bd046205340dc87190d92009c0cc8901001a00740148715074e2932364c0cb0e220bac13946bd8552372c65846b18e3221b2345c943046119d615486e90dd625844bc862501d21bbc0b0819e8ce3095c43640dd912a216406e88b48cd3146c5e546578d922f4a32ac60f1789112e22582aa84430884324c0250a89112e48d844a8c7b1f0c235462f98b2149c3d94605886e1b142938a6a8b9301d44d08cef0795076610481d88aff147c2bf456f892a15ba2cec69d05a2093410480228adf171448344ad905e1c945df82570d710f1e1b08cbb0b150cfe29e886708fa3b642b7433181ea144a194cde908b5087e0318c8a841b20bc09a8cad04c600a432b41ad90921bf209bca5b10a211e443840dd88f227d2027ccb500522d542ae856501de04da01ac403072100ce10b80f50b3a0f6c1948a1b0039005610b859c800720dc4b386bf086230e436a8445036a03741e387470e6e00543b187b5102600cc001804f043e06b410687de8007000c01a8c1b067d00ce4b38431088a0f1c35f87b106720cc430281ad009e00d401987df0b9212b20d6c967088a0f1c4df81ad0e590fae35f8003006612b405683eb073d17d635d86390e1a16ec23d83e70a3e1a4453545f387ba25c22e9c58d1ce1174608b80a287cf33441f345c789162f5a2bfc47d0afd15be2b7886686eb1a1c34c83748b5722ac42f8387113515be2b788b28aff15b468e456f9c6626844d9856d90921e6c3ed855e8ac721243cd8b928abf2b7c63845598996234427886990a95155e76c88ab11b2237c34c82d10a9515564388551898e21ca2a7c8c505fa10b4222454d8a3e262c2a0c95d179914c626888728a5f09dc138811118691456164827109f70b5c78244f185a222a2276c42f157d13a645984d1114d048e453812310b509fe13f86da816b02d475444e39b223b4c37a44dd93be3c7c61544bb8a7e337413941a390761f9444086bb165a1bd45bf84cb086e12ac25480a7096e1a6c34c88a7115a068c25d827b194a1b6c1a989c889772cb437c82c904e512de35d8a810db20ef40698dbc827b26cc168813d109112ce47e8f050ded125e44488ab05a21682241c6c30d8a) (q (ReplayFast.packedGroup 6 0x1c5409d8309084e037412ec4ed1c3e017412e831706f909762768b571c3e017412e825b06fb049c64d8e7f1a8213ec1aecb650609097612e887906260b2470e827702f20496361863f0dfa3bb408d40dd972a014c2c5823310e20494338882101b90c2608f8621155224740cf860913ce264407980e9042e17a420d83090d92162c119800b00221abc1b6838e861313b45ab805d02d209cc13b8711059205e401682e30906387c1828849108e1d644068209111a360c2e7430596ae1bf431f88af11b6274446941699c3e017473f8d410eb21d7442487c302d21eb427d88750dfa1be43858e9082d339fc70381691e46061e16b8ea4827713b44f38b571c3e03cc07780e9042e131419784db13c60df420d83810012002c35c86c90276017418987ad006e381c13b8d411cfe196c7f386828277387c02e825d013a01bc04181151936350427d8e7f01821d7442487c30dfa18fc7f4411f833e1c5437386e901ea061c4ab83db003a25c448c81bb0382350427d86810cf22c2c319811f1bda114427f845516ae0b0435c876d0bca092c1c08e7f0c9e1bf4013884904ba04ec3cd8c7900de199208fc3db023e0004212850c830f1c5437386e90c32006c0c3850309f2141c1eb830506ba1b3a182c7150cee18cc2768b57098a067c3678add060a0c2435c8b5b10ee11cc6a0805d0ad21d743ef873f0f86211c37e8a3b089201142398bcd08d60d7c03782610f5a3252130c2610939186638a86e70dd203d413d819f003a2fb44b88919038213ec6a086810cf218cc30c84ff09de109402e84ed16b6030442486fd0d0a15a43ef88051a9a21ba342c52711a103066a080c08c331c5433c863309f6067c3b686190a1a2d5c24786b908b6092c0228b5b0dfa21243c784819a8221a424088768c331c546f6802e833f18642df8715033d1a0e02e88971c861e4232dc05d10b6218c2b88fe68cb3369400c80ef1ae91706384886c8823170420845c990f217c443b429f87be085c14f45518aa22a9a2abc1351912315a2a8c2b51afd129e2e4885a86d31c641598b690aae2e821a8cb7706a2033202ecfe300ba1b2a019c4a700650b6603a862e8433146452b405d80ba0b620bfc70710e9035e28d839880bb035c0bf8259056608cc02e897906b903f62e180fc82ff014c27d865306d2194477188710d0600047318b57109221343ed87f502fe170c163886f0aa228da0bfc65306d21944029800116ae035c0bf80fd0432399c1b4865110e21a1403e8b8910dd05fe5ca80fd8bb20f1415d858a81af0da4029865301ae03f428f86870d06194477184fb131621243ed8169026e02ca07ec4fb0ca23b8c34185ab0f36212473140d78ca6381c02983690ca21a1c341871913b6065c5ab80fd01ae217c44d82d712be1f5a07ecb5705de381c1b4865110e21c1c7978849108e1f6c3d883cb02d2289c26387070d0e1a0c3eb8f2302fe03f232ac1190a71194e38b83590c2a0aec4bc436990f60da47f1441585662644335841504650da61b482d985b221c21b4c3690d9518ee3738b910dd10da630c85bf06d216520cbc6750c1e2ddc4b0895701ea065a30ac6e90dd6189455345fb80ae00322ecc6251739175e1bf81e30b2e06fc1004405880a14e22c5c25912a1161e3038b7a8ab30c4418b81e10405155e0798c8c8067183c4b086e701ea00740e28033131d129e30a86e712720f6c32a43e390861bd21e2c5c307890bfe17f875c85eb16542cb8da1104a0b9616083ff0bc10ac638b86e6854f16dc31d83e30ca508f6432807508f21642093c029047904464438881110a149c2688c048217182443e860915f6182c30386470bae191401682a70216044432e865b0cb2183416482b10d061a1c34c8e091b86018c07b8d9d11b21c0c1c288bb091e049a158c60915f6181c2eb86470c8a00b430582a702221764158827705c90ac635d810b0232044431982c905c60ac46a0886b05ea20ec41a89650f421bf443b85690eb2130c4348873094e1f2217ac6bb0bd221a41428d130dba1c0c2628c5d10e90ac632f865b0216258a153c10b0232196c32c86330bd2085c72d8c5d1b2203c413d82c910fa0a9c54585571b920bd435c8559091e2d5c4358bad08ba0ac419785870dba132c46c8d491171161e4dd88348ab32a2c6c8837b0da61b7441a89650562149c37e42b18e06233a153c2a705620b922abced915160b245ab855710fa1564369446d869226ca19dc46908da1464513433387b6116a0d5c05f01ea11620a2c9190e2a141c64740ad8926096403080a0807315a4199833b100e10c43628ab70c72162c3ac86f5028a211c3d8880d015a12a401c83e90e661e043df839f0bd62b5c4a2817f129d055e0a285b70ad21a7c26784d302ae301c35a858682af16dc0ab85fb03551ad60a2820902b11ac645f88c1020a22ea351c27704e2044417543b78c7231ea09ec70b0d8a27444248847109a213c3c787db0f621fd43a080ad095231fc2a18545076e1ac436282d10d460824126813d05162ea45b546b39112217c511892518751ac642088828d171c0c28d8d728c9713dc000429f84e60a7c074801c8c6f122c266845917563bfa31ac45708b20d345df8dc904e5003e147800e8c4738b470d45ef95b612ea1d2c7db0fa213b45ca82c7074a3c722f1ca67131a30622eac19504ed) (ReplayFast.packedGroup 6 0xfbc3f880d9155e076c32442fd9b6e115c22c8df1069a23b20aacf251112055440242fb9c3e399c1f386b0801f23d4007854a857b0cfc46f42b785a22202061c0c309863a846f040c3801200a4061417f975a05fc43d425d98623bd2096c12d000105f6239853d10661532096c12d152605f4370422f81e2071411782bc82fb04b45498b150d4e02c205ec0bd001904b627a804310da21e412e812d0d4e04b437f84f5097e00ec13e8457065e37c405f817d10d221dc35085eb05a229fc4ca883e84fb1b0c43c417d86a625e448c86ec825b1b6c00081850dd6124c48c812d02f9098638b835683d307a40bb40d780ba14f45d68661027a225406b889884bb00ec43d42398e4a21d2103c2d7174505b602e8d41040e08e45d68d3502d908e6381809310be226c216896a840f39247ee41e58e02235445f8865111e2284242896a833f37dc18383311bb9061e11c88b2827b017476e412590ba216419b8860816f02dc13c40dd8a42282c440407b8a362b2a033c855090e226a024c86910d621b443a86a10e162eb201dc12510e6012406e807b033e171400980670586149c01d4049809225dc43840678e2a019c4d180dd809221c2033c04900ce01ec2e2813d0ad2350406e812510e621bc434885110d60d8423f80750d421b3417f404981ba049403d85c5033e110402e818704fa01246488b8f1a82387c12e875d0e7e079443b844100ba21bc4348851067210fa0f2c049030e01ec2e280130e2a04d412d8263093232b42a881170aad012613e807b030e110402e80dd024a171438a813d03ca096c5ab8b95040e2b743738d41098a2d6c0248fff1105079609e827d030e110406e807b0b8a381c0f28d410412010c56e8883098a35920f2c13d0ad2049443981e5033e01ec2e280dd04fa110409288730d8a381c02e875d1fce1cfc17e8261027909f603d81870e2a095c15984150dd109862208339094e22dc3978882840f187c33589710f55061e03d85c510de061c092887283cb131c43a4187830e04f402980dd024a01ec2e285b50e2a098438d8b5708822e540f2820684c3110402e8893042215a45ad852708ee3a02103c56906c21f9c18084c516ee236a0f2c44100ba131c510870b0f9a25944d586691f71061e0928be90075037609281f4809300ec4bb8209027a1a8401d8125033e012406e8b8f04ba0514423886b030e21e206ec03b041201ec024813d0d4204942e2819f0e2a03742628b69028a098206ec715033e01ec2e28125027a082401d804901ba2e5413e8309040e1b1c5b481e481bb2e545ad82d701b909f64388b95041209845ad857c84c32e543ec8e26840f01ec2e2813d098a21c46a2886e83cb07944384049824a01ec2e2819f1922010c56e86e5098a182433582c90e3a096c02441459c3e09743ef413d833e21da033c14510e100ee03d85c510de067c43b819f024a019c09e8493028a15a46a0887310d621b443484370d9a152413e86a100761d4423d878b10ea120427f804508b104f6438807b0b8a21bc0cf88770e2a04f464784c500f617146488b95024a13b402e8a24827b049403d85c5033e1c54438886f09da21dc6a0805d08ee15a41b087e714521314678825c824b1c546f6800080cf01ec2e2819f0e2a0adc09e814509f60984033812510921e6c2d5847b10dd04960a28b5b0e2a27c437e83050c662764678406790d2019c3508125040d09864f884ff17362f92103c26110d621744fa88a8827b13b4439820704be32446478b95098a21c4436813d0d65081e103886d14b621aa15bc6ab00f5051638a814513e10986033886d10d635040b48437175a29a46ab406780ce10dc46842018fb2118a0fac43710e505a63508868824b04945d684371131049621b8125119d050e01480270c9d04ee43a886d0e16262a08fc88910fe050c44040db996621e203dc11f13221c5403d86eb01da2a3415b8dcd191e18242f4819f1cfe13ec09d8ded08b2123c245845d09263bdc197886b060a21243cd80db1e7104ee6a08e1f09f639fc02e800109da1d644248305104621bc43b83cd10e1049638588a881bb21fc44e889b1132225428c803a81b7036c3508881070e214a03dc19f023e182431089e7123a2d5c55484ed027619bc32f899101e603bc0748217098a187c2f4871500f608cc64c82570d5e08040158cb501b901ee70f8b5709da0174262807b024a09740b487df0e9a1d745ca8ff11dee3bac3ec873d0e7e07d42c18fb11e39049670f853516ae13b402e8c9b06e61c4413b82fb05c6066435c802d001611cc1da840706be120c514407b9a8200f412f83730e2209cc13b82c905f60b8c0bc81990d72001c04182610936049444688db10c601ec464435d85a221b20f2ce1f00ba35847758fe706723f52024c4831c3e01743ef875d108e1cfc2a780491c22079437e404980ba01244384309912a208444b404990d221e4428856b00910976639889f0d9a234a09dc11f132203cc3108aa9123a067c30489e7042e131430f85e916ae13b409d825d0d92162c11980dd00160044357835b17e1097638a813b0cfe047c3108aa9123a067c30489e7132203bc07482170c3e17a42768e1f00ba097432781ed03ce1c4418985151cfe35041ae413b823e1884554891d09da067c30489e716ae264407980ef01d2085c262861f0bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x212c41b881d10ea2b5446a8b73116d02460178b5680af183c0178d910c0e068404880571c2e0dec1b9405780ae026c04881a10592022c01b802f17f2183c30387250266035c51d80ed01c6085c080830e81c7181c307802f006e068404d808b00ae0b24048872517f204cc06b8a3b01da184c30880e304060c54080c24b025d03b6080887c81c700ac01384291429035e30986110c0e372456483131652080c5ef81dd1d5e179a02bc09b01220684164808b006e00bc3098bf90c22183c30385e900ae372406b8e9b01c609ca06bc20303ba09c202bc2c91476090407680d70266156474d824b0d6e080c01584290cb2159c28b84c500ae04be0f28b2e80af01746c8887d1e6226dc02b40d780ba364470b80d681db090402e8d9104f60cc4076812f062a092c35b81491c2e0dec5d6887d02da22620a4c19f0ace0fdc2b0412f80fa07c4101802b004e10a4097853b182504be02e8e170cc2305443e409b8c0e024403e801303420174164808b006e00bc3098bf90c22183c2f4887b025e096c04d823d04820b1418881f104f603c40a48e17182a3ac2120c05d1b221bfc39280d786f62eb406b889a847b096c6e486a50ab1026e045825b17f204bc048801303420b24307802f1b2200dc30986110c0e20bc285837b16ae13b45ca823d1b92026c1868adb0406077413a423d9c2e017451d8eb119ca3cc2048c1a100ba0b240458037005e183c30385e90b86024451d823d105e385c5d68eb105d2098a11ec5c303420b240458037005e183c303809114762cbc08087010de6223c432826f143904067b0810110fe226410fc4d10e8502465fc86111b922b241398b29017602420d0c38b0c0e18445fc808b03a200bc30785e9034107463928501091604cc5ea41a180fa364470b81a111d6235c76988c111be146c1f18a0e834321d443d85f510dd022e30785e90c0e00bc01b835d1c26364443e886d10f621a449f883512ca022a07bc05f09260272074c46b13f2074205ac5010c6d026e07b8041013501660b0815080af27ec36a4037806e016430885ad005e2fe430786070bd2015c05a819509e2149c7098d9101d23b3a0cace131b22081431c81158dee03a64238837034221f205ac0630a02122c22f8eca80af00dc30880590b5a183c6528057057a00bc3038e131b22184c5fc85e9016a09cc13880e911da02ec2ed821f1d96003402e837b09da381c2c986d5065a20ec43a835f0fb60cea05ac059006e18442d6860f194a015c15e86071c2600bc6c88bf90bd20b2409381950326176c1758115016a00341208ecb00c608f2120c60f057a00bc3038e131b2217a42c9858f065a0dac1c1823c832b00dc164861100b216b43078ca5057a181c709802f1b222fe42f4827701d2087c11e4057832a05845648e6d0d4500de02c86110b5a3294307802f1b22184c5fc86070bd20e7412b8b1d00ba3e6c54f82330b260904022805711da1bfc392800d04ee09cc1bd85db006e0cb45ab8367074a20ec42486d509c50dce43a887b10e221bc5ab839883a701746c882571c2613ec43e81d304ab14c443841d39cd22c0202cc60f005e36445fc86070bd20164262821701e61bbc119859304ae1abc70984fb140e21ec43e805d0c722c0202cc02f0c262fe4308860f0c0e17a402c8ee51942164c1cd8f9b03a6242412a82410e4a381c37f887d04c70dec5ab84ed1b2208f47988ce51475090618b8263062108f602e8e6306f626e20e9cd911c2621f40e9887a80b3183c0178d9117f2181c2f4825904ae1abc3568e1309f60164252820503a621f2102c8cb047a23520e9c6390966211c41b81a190e2299c43940598c1e181c70984fb005e36442f482bd0342398c423883710ea17d4681886f070621c2017cbf900d20164017864b15c6018c2c984590d5e08d2033c2c906210166303887b17f20164000849302110166307860700d2385c02c8e650c2617a40008db7048211cc0e98baf0a2e3cc4424879b00ce08141b4cb2f1849019e03388948483184c6db860f0c0e01a470b8bc90482237c7198ed31182240c65d89ce86370b5c5f042418c2601646db8bc90c1e181c0348e170bd2081444a85f51135081631c8bc911fa211c4258837103a344c1028ccb110504064298da710a901a630987ff00d2001c31b800080d32fe408080690002018c2e341018c26184447685c7000101a630987ff17f212f428b8001126a171c5fc80eb008a184c3ff8f2700b2184430786070bd201a45e4848b0852159c37f872509f6040474e88911102315443f41019cca3cc410484fb01ba212426e879b184901663098bf9017e04040008db7048224d42e3863700b20c6c2ea424184822fe405f86131b6e13045fe85db0caa09e2120cbf9017e184c756800082032fe405f861306d2176c2618bf9017e1844652871115fa00b4080824104ae041a1b4c4e51ee504060808611024e3d9a1abc2b3132e1ba40798f7912f2071c48083df13ce16bc286430f87be0c4418780ef03860072131c1e118d9083613e87ed006506c62938a7118a5042602f84f708b102b612d813504c6174410640a580c2096400980a5015a0b0c1a98bf5138608d2056c0ad04b2124c52581090362020a19bc4df066d0cfe265868a866f27ac63e85de86130da46e743078d8a11b2182c51f0e061f344b387d112ca) (ReplayFast.packedGroup 6 0x6f402e84ed0a2a17041a4883e819f061400040cd90d61b1c434887b019603344808217026206ac2b0805d09da145c19840cb9cce083c02e84ed0359026604a887b0716015c02e80bb10d2098443585c1003d00de2f4804f083e125435c824b012a00dc52c8f6f00120e2c02b80010c5a074c0ca81bd03922432004c5e90c4e18c400b81c7037a072411b8515013209c429786a304ee39b44138027007e321c00440999c2621ac43e8187032e0fe443b4037842e00440278419083e125435c824b012a296401b838f06da0cac04c87c700ae18543bf40998016085c26285e90d92059c00e8237037a32ac28a84ff1c26189c413852f10d621f40c38197019500de10b841f019e02642878037019a0d6c0c78a8e819f085c005834506861b240b38cab046d026604c83090ca6278a04cc419083e02641c5805700020b6c28940998c4e2a3c4de83b1104d013e24a8181012a21ec027809910fa033c02b85f8819f02ec3134099892a1ae404c855d0ace033c0d34099892a1ae45e08095009e085c55384ef09fe14145d08615037a13b402e8e67035a1a8c015802701c214ec04c8564835b09f45f481ac809f125435c809504720c3c2ae8565098a033c1c98391064e03841fd8403009e2f0443d831309fe2fac4f14313862a21f2187c239092a1ae41878011193202642b3809510f6145c18982ab09de13fc5ad886b00ba13b45f588690663007c0d6870902f50c4e04a84c510f6125443e831307fa0e8418ac5df10d21a74137431390fa384c26285171da21aec4238869106e1a747a686d904de09ec40c8afd00590c3e24a81a68473125435c809504720e4c0088c99013221ec2b38565098a140c27e83d10a2e384c02e8eb310fa006c292826f10d20a3c654818702ca2c6a11cc019092a1ae41ed8df50aba0dc404c81a796aa038624a8cb4812b1714390842501c2025400d83dd0d9d02560708095034e12542e287210d72109411c88230aba0264095813116aa15bc0168327094218a41ad423981c2025424a85c50e42069c5e08425007600041988513002e04c436785650472181c1878dd90742193a11cc0170d9e36441ad8bf30472002c5a0802b161a049c1fa42398a2e0174276853b004e2bf46ec86330359088e00d83df0d9d03862a38721084a12542e286b9034e2fc404c85650802145c2b3809500ba2f0401d8001166a3644276853b0016009c08c811316523764319864f035a03843058c9a835b13ec06081ac812b069c24a85c50e421ae4212822308b602545f842238e4217140d384950d7210941a1834d044615bc04a80990b8e362c2b28239061f00ac013853a847337641d083b111e6193c32f81b70bc9088e415802b080637620d3c4250e4217140d340e1884a1c8425083f50d0102ee07084410176088c07080bb061e11042e1882f0002233c28f8238861f21ec070844104eb000413a42238002235a070c87d0b86088c187882f071621ec3808e671192229c2f682d114ea0384423430f87162312111c87b1cce0e2c000805d119a230c46485ed067d02ee05d8222847321ec38385c304fa188c04388468447110402e887b044608e438084d114c220d44b28c5e847308e4111844100ba10c473385c311be224441782091c2603ec53a8657108d08e643d82590b4a21f4220805d09a208e413742238882017443d85c311b623a441784d104dd02ee218887b0b8609f4383851b098e02ec31188e908ea339205dc87b0e0e188c4238837017621f2107c4ff0e2e068c71a820f04450c2627f87171c6a10ac1ac83dd17d90c063e689ab18b107ae24981eb00aa027217dc07505d311fc2c842cb8e2e112a162c2c50e2212f449484c0858b031449842af93c20bea11ac23502c614ac11942a7876e28b455b429986c211fc5a6427f86c2229213ac05d04aa09be1ae8e6719b2239a131ce131da221243cd835d048509067b0887c847b09ec142827110d5065e41d879b10a208444934033832e00ca10fc8c9116a16ec16541cd9c3e384445d83e711b1069e24a81818022013a0bcc4d102d9051e0328e70823719e4585864e81c309f400084ed00ba20dc40686d71502087c13d80e10c7e15c408d8c3d042208242e68179034e051c43583bb0e9e0a643c282ef03020734351421f9192299c46940b58b2e13240b181610169086626382188407124c68741f18996146452e859e83cb122c3d68013015907464d089b508fa147c2b641a38e2e13fc24584570dd617cc37341a18a36131c21885b70e0e0edc42487d1007211120cfc0f11201008621886bf095612a41f580af00420e7a0b6c96700063062011c69d0045052628f81a2810f1a6c043412f8d3a154a08ac03b0611044602e8110820315a415340ed8a3e347a071c5710601035e02e82ae81971b0413f40bb8d36333204dc53309b1020e398812c801b02ec006405580aa003201fc03f0019002600480ca800f001c041409189d222a2045c47f0c09015e2f48607005e00dc307808b00ae024404d887d071621cc6298847106e299c438409b8b86385c417838b01361c0444788651196087c46a409b89da235c4668c2510ce1e7403a84790a4e18f2048c0570116183c0178bf90c22181c2f480911cfa39a40e88d9102290246307887d006e3d6430786071c2e01f402b802f1b2217a404886f9108e)) (q (ReplayFast.packedGroup 6 0x8544b387b11092111437e826f04c6000401d88d484df000446b82638952190431f83b9063a2d7a12fcd911db2381c5ab85410df1097643588fd1092211c3cd804706d108e62468d8b00be1332117c71f05460aac14f86ea845b0acc779420b9e1a3bc20d6c2e3018a09e20d2c02f0e26063413b415b817e0b120a0cd9d003a0d3471a413d835a2a4a06ac6290c3a3c02055c4cb10e9011e0238e7b1b4d011e06a886d045a04f4245878d050a1a7410581e5176208940228bd70f1a0a1434e820b176208944ad87a3106e1b044288873067a0b5c0238577088e06940a080ab0e5a13543bc86dd0c02056a116c8750d3a0c82115c24f0ac62dfa09ec00110e608ac06a878d0d3a082c10d825f045a229c463813d0b7e081c462882f10b613b4127865712b623240a98586827b232c380813c845b20dc1428c390e0221ec142883718721bfc21884d110ee20dc14286c10d3a1b742f4878d12ce16fc2ca8597065e054c2228a8908e6092c35c422b8d821a74105856909da1f7a06ac20b0d3a20dc55a893f0f460b341158705045a1f2406a83c9176e0bbc10d825f045e127c273853d009108be41b8ab50f460b3411587c90d821a74105887309462d72116c837050a110461c800110e508ae41b893f0d3a082c3d182cd0e0a2edc55a83c90f9203543c6824d0e9e256c223877d0282056a106c31f0501081600d80170a2507ce062892a83af0b8478883a91efd074e3bb8539097106b60d68dc7173106b67d586e6835713ac3dc41a789ea1bb2058c86b1aa22eb40d380b1025a393c34e8e2a834f21ac4ed824082530714078801c81630bc40d381290e5213d4058822f0dd904a61788da1034e35441d48a93035636dc22c812911da3ab20d5c86b02c609020d3c6a715260bc46d0830b0926354443583a9057a04a46d3886902c6058400e80bd1d5904a61788da1075a14dc637864d0bc102ce09480b2832f1bd40c086f6832b1a140448860824721ec43e80370bf1045634285270756235a05dc0371d4e095c38c81148133125415440378002048c01b80990176399c438885104fa01d423c862f10e5048e01b8e7c8133000400681230b86095c4b680570b2e16540b1834f068a242404c801c8247170c081400d801a170c00081230207015c0814123806e0174091400d800200320bec865070e22c2091c871024621f413a88d4824721f4268826f10f500360068e6704fa00dc0918e1302fa235c466886708f20b620becbe902f9060629384f082fb003401b8e13024609f470c88490fb6211c41b80b304aa0174168820514c223240448862801b015c2e185970b2a058c0b08181069e00741a2812702fa3294006827282fb00dc0be418180020b04761417d90d6000443e886d10f6017412a86391945048e01b85c30176048c02b80010b2e16541a783450b5a013c6d08c6f00560b02091c0370176170c02b80010207165c2ca8825069e0d1402740378b86060400081031cce09f401b817d1fde06540cb8122832b000401b8195032f155443a4195806e170c0c080010206065443a41038206183c412859505ca17920cac49b000200dc5ab817d1fde170c02e827d1c32212442687d10fb61fd4438817f954211d4197854305ce2f32038c84d0fea21243ed87d1154211d420781d7137e01c43b2412396ae13b40088123119e231442f888918f6248451141238dea2484703805d0dea212442687db0fea15142a1846908120d7c1c6832f088a048a0bec17f006e00040c085c30e322b743b582a3008607cc106862512f20b2426280ef1cce13b45ab86fd0ab22124426825b0fa21e6c3ed87f51c0e33f40c787070a8610240be888514ca216a0bec7070022017450f832f02fa0e4a0c7c6b3118905fe01b818100ba05fc43540378b861c5c40a8036830b2eb437f87611fdd06062e180530302199c09641818b8617641e282bb030208c437786a90dd506062e185d9078a0aec0c786530b86014c0c080fd0309063e12b871906ae08ca0c2c86b1fde13ec36382051c0e13b45ab825d10921f6c0598b5714b50606081860f1b421654160834f068a00ac637804e82cf01845fa845b069a32920a7c2590002124403089a917e9032e4b387df0f221a5414e886a813317ec64640338e2e2624019404f8bc217941ff83b0806f025424a804f083e00dc04c82ab06b2033c5f586e70dd221ac27d887b154e141427f86c710d2032c0dd805d09da030448b801f109218cc38486fd0253149c4544099892a00dc0278419083e1ae404a809900020e2c73885c7068601140c3887d025216744344129894a08ac1168e95003a03340548b1519f607a40a740cd968e193204cc09510f618e4439887d092a00dc0278419083e1ae4125809910d2096464c80cd09da096404a8e130a4e31ec42487db0166096409b886b194a04a42cb859502c2058c1168345003a00346608711057e3852094c7d301122842066c0951c2612541c584a50fa600742938c7b086e01d442482630ffa1f6c344821108e221ac1af838f065e0b0476a85c914fe21da04cc09501320e2c2fc40999c2621b434e828f04aa149c0944037812a00dc24a86b9178217a4027841f049602640668e1310fa2a2c3c18187127e1aec104800f05a2103441d852d08ca3742066c87b019e0334165891904fa387c315820f10d2) (ReplayFast.packedGroup 6 0xd2c2288455008209dc70a886b01421db435480b11672030c04040b19aee080c0fd40a19d3e393a020c0c900021154228805f0696163405e82f10026057c0df8163003600bc09680411e1a3a1c4358bad016207ac12d80a0816302c43b687231eb20af2064c0bd00be0bc40af81bf02c600bc096800101da16346f8834b007e3a1c22c886b0d4e0dfc12040bd805e04b402f80011b6e03dc05e80ed0b1a37c41a9801d11da02fc05c845910d61a9c357824103c6175c1768b02817b017c01780f7000236dc09685e9019237c41a9834b0b261b4400e86a70d5e124c05e80bf01be047e54881d281bf21ac16b8d41014e09f40158e1d03362c0c0a882bd01ba05bc5f08d83053503262f4805f005e03dc0008db7025a09f422e8457008a1a9c35586af0926166c1358bbf0a2e14dc2608bfd005a0f4c1d98119021a04a400580df062221ac27d80c91ce603747a4884f13be1d0408f40f7800236dc07b813f098237c41e9816a827f00046db86d10d561abc4b6812b15c61174477803f03a62cf425c412b86a6164c65040f780020bc40b080ed0b1a37c41a580bd099103b667a8594805f017c000802f05e203b46db81df1896074c1d4801d01ee018c0b08281017a0f5475640f78002017c01780ed1b6e312c0e983a905e2007441281650bc204ac43580f7050e3f2c6df824081ef18cc0098b270a720f54086803b01ee0974434412b9ed202fc32a86de81db017c000802f05e2058c0df81b902be07142f085e51216069c3198bb509c221ac16b8bad012e349c74f8e9c812f21ac095887c80bf000413480ed012e06dc322836b00be183409f81d31daa17940c5886b1b4206ec0098e99058608dc16988291d2904fe02f80ed012e06dc6df863304d2177409f80c5035a09e413b82c9023209ec15284bd151613143698e3311ca23040a58a2d1a9904fe04b81b70bba137c1d780ed0c8a017c00d84270c1a191c134800110d604fc22d8e9900020b9474a413f8d4e1aac3578681037e07041188e9880bf03b404b81b71b7e18cc13480011b6e1ddc1d484df0bba0b6c00e828715c6017c700851710d609745bf8883027e21220dbc09701da00040aa81b71b6e07dc0e984b90bbe14241058b4083ef025c07681b71bfa00040aa886b04d2137c5718e98836f183441385e1176a06dc33e86a50cf50556000826d011a20c46fe80bf09820b1407882da812f09a4000844104fa387c04b88df117223641cb88db06c216e434c8d4d03ee055440282d11eae095c455409784d2147c04b88e511823a344748e2108f616e42378a6f047e07da04bcef7012d073645281d110b104fe40387db053235344304097839a1a642e48269027e21ac15784c51a3620d44b28096855f1a642e4851f04fa0004157886d108a0b4442488470a961ff479c883704f621e419782c508ba115c357849319f22efa157c2af012f025c43c42af8d32172470f80011092211c3fe8f39106e160c1978ae702a6117422b827b163a124c156cbbf058904fe0e686990b92147c58f8e9918aa2124423886d0ffa20dc12b8cf910f103b6134834701da0abc71540ed84d20d1c358847b00020b9c1568493018e074403a818705c604fc73282d706c203b2171c00105c6006c1d48d990eaa3adc0e98b2708020f744a3845d11ee00fa171cf7f05c20b8c0168fc1075a3caa173c51f0002131427982b9163e21ac7688f7f05921bec37c86bb1da50ae642687f5146a21ea156c2690002115c19b84df1e5509a6000803b025a13d409e86a70a3a137c75b84c10c2e1b420d0c4750341016e02d848f05722fb4554879680b7123c02d415b855a1b6c0ad410b84d2007205bc5e50bce2bec08580b71b7d0b960ae8e0e85b7117422c848f09bd082e0058c7c822f16541a9834b0136165c390848b0286046c6ce84cd08b238040758116823707140df852f04e20b8408d409b809e178415f8dbf041608a404d4029805236fa16cc443011a367471a42cd8b7e18a426442cb9d2a2c54111c6a31cda09c204cc7ad0129019e3d687230b8a026470282570d7610442cc8ce51212007437c8c8d01d6019a102cc8d0b2a186c48441e790d604ae434886d008e1c145364117874214ec2b041138e4216fc52c8029022e0e8429d8112822f156c07782231eb60072089c7210b7e296401486b900760e842b2802d0cba079c2ca85970226081469489e48227004c6ce8455038a0274297851500de350443580a390fa092c43480470f32090a014c499002602b4390803b0c6600a40a1812b0596028c35681130aca158432e82bf1b22045c2c38595104a0b042f242bf89d6000208bc03b10ee21bc3198d4d1012212c0cb886d0e0a0b4413386fc8227126400980ad0256145c2998119022e044c6c8809d097613ec37e8849100e21bc15f805705e90afe6a68876814704ac390849901460afc35c42cb82561c8424c82591782028c15fc663022e1592159c2b305771c1443e42b3915a22cc3b388a485570a745e7422183b6036411041dd85c209c40ee830c85470c5c0e18558853f046429d428f8e42015c1df8677083a0b042ef41b58d7e1c0c2658ad50db212a425581b5077a034c6424285865e2f1a067c00109161c5c0674281817a385213ac2b30dd109be4df80770601098e384842f0882017423c808917761f643ed868f0426))) (q (q (ReplayFast.packedGroup 6 0xedc43b884907161f6c009886f053202b442840018002005c37f801f027a00bc0158e7c805f005c37f8001003e04f42c2401f825a21f400b801f057e392a00fc12d002e007c76b402d9d1a1c14748401f802e1bfc000802d08ae11646f8801f00ca1ae412b825b177d007e000802d08ae116458a8df1003e04b400b86270da2071c58e8bbf10fa0794725402d803e04b400b86ff0002122c35586af091e385c017845d005a2ff425e84c10a6e14e40868119176a193c188867701e22452016c001002e1bfc096801f09161aac2478e17005e117424986af158601045df80350092031414e81dd005a0c5c0ff801d0746105c1f040498002005c37f812d003e122c355848f1c2e00bc22e8efd1ca62ed40a18676806b000424980170dfe04b400f848b0d56123c70b802f08ba2efc35780350036071c65040358002124c00b86ff025a007c245848f0d5e2b0c0208ef708e600741e984b90a2e392c4608e8d11d2219c03a846e805f137c0e9877709720fdc2028b0d0cee070c7be401f825a005c37f80010716007c70b8fef0b7e080c01786af006a11746f8835315860104314894b003a06fc3b6404181ce02fc05c8b03062e07841764035805e1abc0968017003e385c2df80011fde080c37f84530b2a1f1c2cd861b0c5203dc09488ed01d609ac5fe8655062100be0968017003e385c2df80011fde080c37f845708b21ae46f88257177d007e09680170002171c738848b0ba637c4256803501ca18a470940178002005c15f85c71ce2122c00f8df1162a031401785e90da207240e381bd04e201042e98bab095a00fc6fc8150808309f4738832f019e07a467d8e871d7e0d0c6ac85171dee0b84422887d10ee0104424402f8002005c73882bf003e37c413e832f0916171c0678147095a00d4017809509be3bdc25c88770a2e211443e88490b92010634c8f38806b03945d584cd045200fa017c017019e3a9a00fc02f002e00ac15f8f270002122c73885c7019e007c2528edf0012077c75b8e95075200740ae80cd015100261ee801d0392071c118824b04ae002200fc02f002e00ac15f8f27000239c42e380cf15161e0c00f886b035600b40c98e01006a0f7400e81c9034a36ec64381ed107100d615f8f27000206ac01681930056171c06781df1d6e398440c81d70bc20ea425d8129019a00fa017c01700560afc79380011ce2171c06780690ba60d4c17880b5104a04a42f0864d10323d72015c001091639c415f802b00d2174c5d583530b0e02d4412809a805700042458e710056042404c8029088500ae0008e71057e3c9c415848b002215bc1f284df094a1ddc6df8b42802f00bc015801710da053c42881d110e9005e000802f071600d427a88771d0a000401a8db7002e00bc1c584f51d3221ac0c68a8b0c9613140158afb011a02dc4a0890b0c6636fc29784b1096a05dc087827b0322034467d82c91c2a015436982bc806b00ac000802f091e00d400b838b08b20114020805f0102012443b40818002056c085405f8f0621f42ce818680830004017848f08b200ac00b838b00763a6443581551b7e031472e84ba80570004017848f006a005c1c5808300563a644358dc90082116417182c5177e17141014041802e0004017848f006a00ac041838b1d3221ac6e481f31b760b8401683ad05922a2c2628db71f863b5431985e907b221f201ac4f30f2d00ae0418001005e0e2c2478257185a3a9a00bc001005e123c020801700be00bc00b814f00020e2c040827d005613142e48a33006a2124423879b106e1b5434c88ad10c201d46d44035908a02c468e88748057000424782fd0036115c22c8df106862c5401f8ca5031205741114017800200bc1c580810082171424782fd025a09f454580170f5a0614435802b006a131408f8456806b2a2c2e480bd0da900ae2e28001091e00ac20d812702ee0fd429f803507120d0c74381891abe33ea01ac41b06ce100c743867b038e33ea00bc02f00821714000848f05fa005c00d812d071602840ff872300223a644358dc903e604e40fc802d083600d433f40a1825a0004017838b151602042e4827d091e028405ec83512ca211405882d1027502c628f88aa81431b5436b84c504f63d241568458810304b443e405f84ae30b2020c12d10fa09f40968001005e0e2c1a3851f1c36211c41b88490ffa189c72c8e67091e0bf400d8e1f00822a2c3c18e4d001e35cc36b8dc9098a115c22c82c5065e01941a18bbf007e096c0c486b9047a0c0c0e581530b1221da020c27d025a00041c5851f1c3621243ed8e59091e0bf400d814f018e074423e818706ea095c4848d73046608c4262815d08ae0d0c74a402f8002017c017812d017a01042f4861d039206f40e381c31c56020411882370d5a095c3e3834b059502067338e4f010209dc43588fd008e211a040ce4f014e020418d886a8103393c34e8e6704fa09c4164868d07b220d426288fb02ea02045df8ac308b21a9c357831681031a7413e868d107e2124403879b1cce0f6426288170412124c43d8459175600fc67d816f049202043d284670b6502064f485bb1179010605e802f025a017c17881630372071406484c5008216542df8e671a86393c71582710d3a0b2443d8cd907b1010606480bd00be0bc400981c502be06e40df8163003600bc09680010b1a) (ReplayFast.packedGroup 6 0x302008c6390d8a1c2437b884b103a21243fe884709da017470f8759086a082401e85cb054e16dc53f852702ae00e2005c71700761b14000800909da0174329805306a221ac7338e1f0422149c6b04007800e002400084ed10e20174436887310a20b445f48f1b005e002c4fa821b0dfe1c1443580110cea21f2008c25100ea0b44362852718b216445dd87d90fc21f6c38287090d26084c3fd879f1092098c12386fd099e134c2d18017002222fc01d88c0802f238c01d88e480230ce44aa858103660562003c49900120004003825900221c8435c85bf0076000400b82d10302229445380910fce22b200bc03b0b7e0acc000800a802321ec43682d10021001e0048001000e21ec03e8869002e008c008886c80470b4427d84f1114a229c13084771c26181200bc87706ba15a431c805d0412004445488a50d8a104a008c709001721cc43781b110e1001e000800909da00ec00382b300160d7443b85690022229409788828023004444381b1110900462768569025e21b2005c0fb11ae23040d888cc800f00ec0098009000216fc00389491296161c2cb83190bd2002c27d801110f9002e098803b09320024000800b013a03cc2f7866d024e0a7a005c00b043a009c57b810e802304446c8886b03ce011c0168799108e0fc41448e40800f126439085bf0d72092c000803b1b22002441280110bd2015c30d80070252011456d82771a8221f47a481e7022200b461540118b7e1c840048595002206fc36781650846002c1aa4007904a126439085bf0d7200ec00986290c3a04c40b2809d00de001c087886b1a8213ec05140118e4216fc4c98825007600242ca867906aa18cc014800b02ca046c04b40098002122c004872100220e2c2df80170046010406a82390b2a165c114834b037e015433c811308b101060118017001200442df872109162962011c01700220e2c004803b0002079443e8023005f2fa4434885110de299451582988047005c712801710d200441c5869d10de002416b886b00460794000803b1b2207d41b0885110f201d423f857105fd008e00b8009002216fc000828f00ae161c4128116802f0044004848b094a0b32008c0090022122c00b82a90b8a16d439081fd094a000401d8d9110e62fa443b887d10a221bc0fa85690d3211fc1b08c9305e6038c319886b05b221e200bc0090e4200440fe803b00020254436887310fa21bc42882d10e0a0bea008c00900762a2c00881e510ee21a42b4800110da21cc5f4887d0e0a10dc1834011802e3674004803b151600046c8802303fe00d40088527086e00bc4348851041221dc2b487df0fb20a64437402f8b8a10942b78abd08060382011c0090076008c2b48fc911ca22b40ec88608047037400b8d9d098a002401d8a8b0002364401180351102215c2938437041232fc3ac82c909f61f9451f853e804700ec43482d1151608240118075144e219c3828cbc80470b440ce8022802f0004004803b1b22122c22c8045002e00bc0f2886c805f122c22c8bbf0002002401d8d9108ae011400b80350e4200bc5458869086e2ec400881cf0412000401d8d9100821f8434b84710ad20d7c1b0856f1175010610487950f3e08941218b9304f60b24139886a806b0004439402f8a2e149c24485610aba22a409a81330846342200bc03b002e099c293859d110d008e54588e511ae22442b4843704122f742d0401780760aec168803b15161be4424800f0b3a221c7e48e251979003e54588e511ae22442b4843705a900262458001002e00bc01a8e13022a061c76882d1108e20dc004878315160104104824d098a11640228023001d00260248017006a384c000802f022a3b4442487db0f36061c168848b094a002422c8673018e01d41c382510abe091c435847f02de1ac40a083431d2a057467d40098092002400b80351c26000401781151da2211c41b88490f36061c6c884c51b3a115402c80c718e21a24027887c80b313f42458259014a059c294404f80020be46028ac50b92049c1608ed48093002400b80351c26000401781151da2211c41b88490f36061c2458e3508b613146ce804100c2031c03a838704a236a443582a510fa30142e4818d10321a8a020c2d10f062a2c1048ab5001f239446b85691979002600b80351c26000401781151da2212c40e8849100e1e6c42381871b22122c2f4806d00820024262804f08b601643c18a8b00920824007820d10f62394080828880b3061c0308a33018e21f403a8da91809013e2f48001022a0cbc22a828300910026245802f006a01b42f48001022a005c22b832f009219cc00440499c263b4442487fd0f062a2c007887b14fe2392020cd9d0e4e007201ac02f09162f9438b830909fe1b9c375819f041d00be245802f17ca1c5c27f8615064a1b9a017c38b00fa005c70980011b2200bc01a886910fa1a7443d8639032e21243cd8807159a01040b9886d03aa01ca020cd1104fe16c201ac0171c2600046c8838b091612940528235099a28cc00d8a3902c60d2c0958ca704623a5443584fb03760164108804f02de399c14d402f8716005c00086a90d5a00bc5e0801e805f092c70980011b2221a443e887b06ba18e434e820910e60a6c65e81d510d900ae000838b003f39f4439887b10a2022c43740178346122c000887b10fa39f44398be9020a)) (q (ReplayFast.packedGroup 6 0x95c00080091b22001c5ab8633072e007c3ed88490af21be414e808d0b520b246468273062203ac476803f074e2d0a00fc8b900330a6416380a510bd00463288437000200246c8800716ae004437a8849108e1f6c6cd846311822164052805d116a2e540bc40118e46095c21b8001001236440038b570c6600444608fd50996004c3ec87f1108e118c58f898b10b221ac1648377053a0c445ca8c008027132c00080091b22001c5ab88370f6212a41ca8b430bbe0e742f4805d15a900463918257086e00040048d91000e2d5c6cd83850fb20b2416b87b110d623fc155875b053a029c5818271095e05340dc8199072a2d0a006c437000200246c8800716ae22444448e490996003400888831b360e143ec87db05ae1ec4424886b095201ec3f187a7072a223431982a11685004632884cb086e0dbc3d6885300ea118c23e87d90fb618bc2c885230f621fcc32182df0e7212a451787cb1ad1003600380091122392444480011b221e0c3c4888f0fc617d442388830716170c043888480130024108886b00a63892004c00100121b144394009807600040038b5700123fbc767884900220174276875900262d5c7f78ecf10921f6c276805d0eb221343fa887b001a2e5478e82c70032131c1e088830ad21d9200cc9f9116d00360068182802700ec0298013000e3fbc00084fb10f613b45ab8ecf109a1fd442487db0fa215d42b98569002a03f43878874802b017446c843d118e234410c84750796103c50f807716e1004e435800109da001c5ab8fef1d9e21243ed81370165004601d80090002001c5ab8fef1d9e21243cd801100a600542d588490fb600ec3cd805310d600540be8807000e00045ab80130c7207342dd8ba4802b124c12c867317ee1b8c21040138076001c1c5805a802300ec0048001000e2d5c7f78ecf10921f6c008868700260b4415b88ab1b360052009c009002200ec000800716ae3fbc76788490f3621ec00988891156125c03586a1059e01dc0b8817311b22fbc1c58a771171005635080188027004400a8001000e00ec5ab80091fde3b3c42487db00221a1c6cd838b10dd004601d80090002001c5ab8fef1d9e212400987590fb6004416888ab0ad2366c00cc8ad07162292008c001000e2d5c7f78ecf1092004c3ac8441109e1d043cd878f002222244558497003e299412680770ebe0a2c3958a41044e0a3402840118eb21f6c00c87590f361e3c0038fef00022d5c008801f8fb61e6c2ba85730e5a01dc00dc3ed08e10066000800716ae3f241c58d9b110500465d38a650882090c03b886d0ebe0a2c00880510e56089a009cecf109e1d0442687f510921e6c3c7801b086e10ec21c88cf115213c446a8d110b420934144863902e2119c230828b0022102c396874718c60eec1f94011851a0482004c03b0002001c5ab87190026006400484ed16f2004473386fd1092211c3fe8807101a21ec733842f0d2221dc21b88cf11a60f1c2db85eb165632bc7b581a8803710dc44340198e32017400880150e3200445bc803b1fd500560b48876801300ec0098e690011004e38c82c905ae08ec43540098002001c5ab8d610dfa21243ed801301120022009c0131c3e2de457240138e3200040038b5700223c7472185c3130900460098507155225c431286e8801300ec43d87190012004c2628010802737943734011802215ec220803b10f6212440387db0e3200040038b57002a18ec56e86e90032006c49c8013078a36841638cf70e0e0ae4038401580761c644bc862501de005412d8850802b085c2ac40118e32095c13a8997020e25e2004c001000e21d443b81a110e5001e000800900ba13b4003801100762e3c40a827d1cce387c00a801f17d2358200fc011000e0b2416b822f10d50056008803b0012001c00a80bb1c4900560038011102a2e3c70f827d00761c94000800909da017400a84c5154e0ad437485e9038e3cfc1168ff104121d743a6873f0f86202410f8021032a007c047804b08990086392825b026a0a8a00fc125032a16f442c4015800e004440a8b8f1c3e00ec733827d0e4a000400484ed00ba307c1588043132e09ec2f4886b1a82051416b86971ac220143ca8517160a1a1467b84d71a6e200c092401387b60052008c00910e200044398011000e1c940048001002621a443e82550e86214412d87ad0b4a3d02009c01110d221bc29382090002364400484ed00ba0d8423b88411ba609943ec85710aea21f4002c47712ce1ec429384d1008e306419a826f009a001439a87c10ee60082008c02f0012001c0088ef70b6a004c01180271e360004276802d01d21f644b3801f00ba21cc43e825518321114022832f040900be00480070022004c01180271e360004276802d01d21f7440487d912ce007c02e886f10fa095406d87e7088a21dc19783be805b00045f4401f8012001c00880130046000400f40238046001a014c7e51076212425584a916fe12da013c00910e1008e24c80ac8023095c6308122800f00244388001000e21ca005c24d035e1e6c17b400786ba1b14000800909da01740088527000e00ec005817b11021bf410488471ac2195c2b488af006622b2003c0070012008a008c00700120044011c095024500460038009007621ec01b800b0e2e00ec3628001001213b402e86390e121bdc42480110896) (q (ReplayFast.packedGroup 6 0x240008d911a3a211c41b800d0022004c2658a9b10d1004e00880030926001c00480051db200046c8888712d207bc2ce40118006124c0048007000232dc5fb806101ea116c052834d0a21003668e8847106e21243e88003000e00240028ed9000236445ab805d06f6303460286d9153609ec1488293001a221c461825908ea3e24119400d800e00240028ed900023644423883706f6017436c827b10d613b43d88b57095612a405383bd04e61c4417580f91bce001c000800906f613b402e8847000a3b646c8821500ee006c3ef4003800e00240028ed9000236445ab82bd001a0174276837b1c0e004442e885710b6217c1688d1d079e097c42380170005004603a80110fae16443ed82d11156004c014400d800e001400482bd1db200046c88b57002a004400680191112076445540198afe132c0098880802b001c0028009057a3b640008d9116ae217442b885f086e0b4468e84cb070a211c0e688370f620e2c25584a90fa621841ca86990ad22d845428cf3197a303436c82530bd2180410a82930bbe1d1c6df844f01f202ba006c21b000e00240028ed9000201d4008800d002a15fc23e8c510fb621240a4401580ea22ac45c82d105d100360008007000a004421b80750436002476c8d9116ae0e2c24780150d32003426284cb08b2115c455806306860d342b482d11366094474a801d170621240ae886b0f36310c67d4015915a074446c4011919e15fc454400d80ea10dc00688ab11b226cc60285f10c02180c42488470fb620dc3d884710db212a41b2836305261ef2006c43700ea15fc23e801118a10016004887d000e392c00080091b2200d421b801f0a460034104800716ae1a74132800505de0064010807900ee008c0ed83b70eae21ec3998575145200541b0803110bd007e0068001000e2d5c1048035086e00140048d910032008403b8023076e007c43d847b10de1eb442840238d3a21244238759106e1ec42bb85750daa1b642548733052e0a541de874a804300340038035003221d434e8437041200040048d91040e21ac00d87df0eba1d6442387c5107630ba00dc4370002001c5ab801b0fb2211c68c8470803710dc00080091b22001c5ab88370f621b64255827b014e1e9c139884905921e6c3ed801a803f001c43a4019806a001c0554005800a003434e8035086e082410d8001001236440038b57010a01d412780210456006400f886b08e611f423f84c511722f2431a8a7b05921e4a010c0071c95007e006803505de00040048d91000e2d5c0098874803310dc235862f0fb21f843ef879f0b4e0912009c69d041210dc5c6807508fa118c00a862f0fb215a431c88370f6206d2002c00d006a00040048d91000e0dec0098b950d3a10dc10482ef16ae099400c801f0e06024c16388b90fb21f7c61e85750009007e5ca869d086e148c00f88c51e3a22d43ed81f1070a212406c80ff05ba009200fcb950d3a10dc00f82c711721f64535816c803f09bc21b852304121a7413280150aea15a43b28733155e076c3ab40198e8621c2009c007000200241bd800d0d3a00d421b820904360bbc6c88b57002617143d68e07031e1c0c5c680150ad2006460188c70206232200cc0071c0e0004004837b1b220c1442d886310c20a1450f40158e0610dc65e87df0eb20b7c3ec87f1108e118c110401390f60414006800110f6001c0048e170d3a00d421b82091b220edc4248847109a1f443ed87590aee1fd42ba803700290036000800d10e500463ed8028801b00340088e69000e00240088e1704ae10dc0008d9116ae1bd442487db0026237c6cd84631182219c24d80190245004e00080091b22001c0088e1716ae1bd442487db002611cc010801f08c611fc1a3838b117100860918b94803f002412b801900561f4a00cccb706ee01841998528802700040048d91000e004470b8b570dea21243ed8847086e2bd443d8013002e2fdc0308493065219ca00bc7b1106e01741bd8a610daa1b6425584a90bfe17f4069832307d21ef2009c001000e2d5c3eb87d301d20e2c01b401184ae00040048d91000e2d5c32880110f5a30b4239848f00ba005c00c80130dea18bc423807502f22b4a00cc017000e0004004801104ae30b4247837b08e61eb421b88df10ce01d423185910fb21f6c59787b110920a743d34013802e001c00080090022095c616848f06f601746c88b57002609ec14e86d90ede21aa009c0190c66005c0088257185a123c2398c8d0462011400f80130bc617a44a185e08027005c0088257185a123c3d68437000e231442d80130401007e2e485e31fa5006600b8007000200240088257185a123c1bd84730f5a1714391843716ae10444b68599121200746468f9b0bf60c441a282c9178e1644746806715a5005e00885c504ae00240038017082225b42cc80191212007464685fb068a2f1c71e8e8c802f001c00080090022095c616848f06f6017423987ad0ca210dc6c88b570042237c43388cd002e007c2314021800e0004004837b00ba095c6c88b570e06024c42f88d90112007e2b480cb0fb1006600380010012095c616848f06f611cc2e287231b222d5c2088599121200746468f9b008a0c4416486fd109221f43e8870301ad0046008800700121612008c001001236440038b57002222e400f86f510921f6c00c401f8e46) (ReplayFast.packedGroup 3 0x1000e2d5c0048d91000a3b64001800b11be22cc46b80fb136a10dc1c28849109a23043e887db0fea126c006805d06f601fc4668d2b078628640bf806f023a0114356809e801b0024005800711be000446b8437000a3b646c880fb070a230445989b5109200441c5800e801700140038001001a233c455843705a2004c00888890d3a002a009c001000e2d5c0048d91000a3b6400688ab1366211c3d8883710921f6c3cd88cf086e000c02e837b0a160b1c60282f71f6e1b6425584a9093617a4444827b014e0e5412c858b04e61c4413b823304620bac0dc814d086617dc00e834106f20cb2006c00510da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1473399 : (runProg 6 (evenMask 217) (s1473399,get4 s1473399 0) p1473399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h20 h60 h84 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z4033 u20 20) u84 84) u91 91)
  have u43 := (R (R (R Z4038 u20 20) u84 84) u107 107)
  have u51 := (R (R (R Z4042 u20 20) u84 84) u115 115)
  have u63 := (R (R (R Z4047 u20 20) u84 84) u127 127)
  have good : Claims4 f s1473399 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1210 u72 72) u84 84),(R u71 Z2002 71),Z2770⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z4050,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,Z1486,Z2234,Z2911⟩,⟨(R u7 Z695 7),Z1621,Z2368,(R u63 Z3266 63)⟩,⟨(R Z1025 u5 5),Z1838,Z2562,Z3521⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3833,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1280,Z2049,Z2794⟩,⟨⟨Z577,Z4086,Z577,Z577⟩,Z1510,Z2280,(R u57 Z2955 57)⟩,⟨Z755,(R u1 Z1650 1),(R u43 Z2389 43),(R u124 Z3307 124)⟩,⟨Z1057,Z1879,(R u51 Z2600 51),Z3589⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3879,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u27 Z1344 27) u59 59),Z2117,(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z618,Z4111,Z618,Z618⟩,Z1530,(R (R Z2327 u105 105) u125 125),(R u57 Z3112 57)⟩,⟨(R u1 Z798 1),Z1720,Z2438,Z3339⟩,⟨(R u70 Z1097 70),(R u6 Z1920 6),Z2685,Z3670⟩⟩,⟨⟨⟨Z463,Z4025,Z463,Z463⟩,Z1430,(R u43 Z2174 43),Z2890⟩,⟨⟨(R u6 Z653 6),Z4148,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1562,Z2345,Z3198⟩,⟨Z880,(R u51 (R u43 Z1754 43) 51),Z2484,Z3415⟩,⟨(R u71 Z1144 71),Z1952,(R (R Z2748 u113 113) u125 125),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u27 Z1220 27) 57),Z2011,Z2781⟩,⟨⟨Z530,Z4055,Z530,Z530⟩,Z1491,Z2260,(R u57 Z2918 57)⟩,⟨(R u71 Z717 71),Z1627,Z2374,(R u63 Z3273 63)⟩,⟨Z1035,Z1846,Z2566,Z3548⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3840,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1294,(R Z2060 u72 72),Z2801⟩,⟨⟨Z583,Z4093,Z583,Z583⟩,Z1514,Z2297,(R u124 (R u123 Z3085 123) 124)⟩,⟨Z769,(R u65 Z1673 65),(R u63 Z2396 63),(R Z3314 u127 127)⟩,⟨(R u6 Z1067 6),Z1886,(R u51 Z2610 51),Z3613⟩⟩,⟨⟨⟨Z431,Z3883,Z431,Z431⟩,(R (R u27 Z1348 27) u59 59),Z2140,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R Z627 u69 69),Z4118,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1534,Z2331,(R u57 Z3122 57)⟩,⟨(R u1 Z811 1),Z1725,Z2462,Z3373⟩,⟨(R u70 Z1103 70),(R u6 Z1925 6),Z2706,Z3690⟩⟩,⟨⟨⟨(R Z471 u66 66),(R (R Z4032 u20 20) u84 84),(R Z471 u66 66),(R Z471 u66 66)⟩,Z1456,(R (R u43 Z2191 43) u59 59),Z2897⟩,⟨⟨(R u70 Z668 70),Z4160,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1584 u127 127),Z2353,(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z895 u66 66) u84 84),(R (R (R Z1796 u67 67) u107 107) u115 115),(R u57 (R u51 Z2490 51) 57),Z3437⟩,⟨(R u71 Z1153 71),(R u7 Z1971 7),Z2753,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3806,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u57 (R u27 Z1229 27) 57),Z2028,Z2785⟩,⟨⟨Z561,Z4061,Z561,Z561⟩,Z1496,Z2264,(R u57 Z2926 57)⟩,⟨(R u71 Z726 71),Z1636,Z2379,Z3280⟩,⟨Z1043,Z1850,Z2583,Z3568⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3866,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2070 57),Z2805⟩,⟨⟨(R Z602 u5 5),Z4098,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1519,Z2304,(R u124 Z3095 124)⟩,⟨Z778,Z1695,Z2410,Z3320⟩,⟨(R u6 Z1074 6),(R Z1900 u69 69),(R (R u51 Z2619 51) u59 59),Z3620⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4015 u20 20) u84 84),(R Z443 u2 2),(R Z443 u2 2)⟩,(R u27 Z1381 27),Z2154,Z2859⟩,⟨⟨(R u6 Z638 6),Z4133,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u63 (R u27 Z1541 27) 63),Z2335,Z3172⟩,⟨(R (R Z840 u89 89) u113 113),Z1733,Z2466,Z3380⟩,⟨(R u7 Z1116 7),(R u70 Z1940 70),Z2723,Z3710⟩⟩,⟨⟨⟨(R u43 Z478 43),(R (R Z4037 u20 20) u84 84),(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R Z1476 u89 89) u125 125),(R (R u43 Z2196 43) u59 59),Z2902⟩,⟨(R u70 Z676 70),Z1609,Z2359,(R u63 Z3219 63)⟩,⟨(R u51 (R u27 Z913 27) 51),Z1800,(R u57 (R u51 Z2499 51) 57),Z3445⟩,⟨Z1163,(R u7 Z1978 7),Z2758,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3827,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1235 57),Z2042,Z2790⟩,⟨⟨Z570,Z4081,Z570,Z570⟩,Z1502,(R u124 Z2268 124),(R u57 Z2951 57)⟩,⟨(R u71 Z732 71),Z1640,(R u43 Z2383 43),(R u124 Z3303 124)⟩,⟨(R Z1053 u69 69),Z1860,(R Z2590 u113 113),Z3574⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3875,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1321 u122 122),(R u57 (R u43 Z2078 43) 57),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z610,Z4105,Z610,Z610⟩,Z1525,(R (R Z2323 u105 105) u125 125),(R u124 (R Z3104 u122 122) 124)⟩,⟨(R Z787 u72 72),Z1707,(R (R Z2433 u107 107) u127 127),Z3328⟩,⟨(R u70 Z1089 70),(R u6 Z1912 6),(R u51 Z2650 51),Z3654⟩⟩,⟨⟨⟨Z454,Z4020,Z454,Z454⟩,(R u124 Z1417 124),(R (R Z2166 u105 105) u122 122),Z2886⟩,⟨⟨(R u6 Z647 6),Z4140,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u63 Z1549 63),Z2340,Z3181⟩,⟨(R (R Z866 u2 2) u20 20),(R Z1743 u66 66),Z2472,Z3386⟩,⟨(R u7 Z1127 7),(R u70 Z1947 70),Z2730,Z3718⟩⟩,⟨⟨⟨(R u43 (R u27 Z493 27) 43),(R (R Z4043 u20 20) u84 84),(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R (R Z1480 u89 89) u125 125),(R u43 Z2227 43),Z2907⟩,⟨Z686,Z1617,Z2363,(R u63 (R Z3234 u59 59) 63)⟩,⟨Z1004,Z1829,(R u57 Z2506 57),Z3488⟩,⟨Z1191,(R u71 Z1994 71),Z2765,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1212 u72 72) u84 84),(R u71 Z2003 71),Z2771⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z4051,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,Z1487,Z2236,(R u57 Z2915 57)⟩,⟨(R u7 Z697 7),Z1622,Z2369,(R u63 Z3267 63)⟩,⟨(R Z1027 u5 5),Z1839,Z2563,Z3522⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3835,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1291,Z2051,Z2796⟩,⟨⟨Z578,Z4088,Z578,Z578⟩,Z1511,Z2283,(R u57 Z2956 57)⟩,⟨Z758,(R u1 Z1653 1),(R u63 Z2390 63),(R u124 Z3308 124)⟩,⟨(R u6 Z1060 6),Z1880,(R u51 Z2601 51),Z3591⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3880,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R u27 Z1345 27) u59 59),Z2124,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z619,Z4114,Z619,Z619⟩,Z1531,(R (R Z2328 u105 105) u125 125),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u1 Z804 1),Z1721,Z2456,Z3341⟩,⟨(R u70 Z1099 70),(R u6 Z1921 6),(R u124 Z2687 124),Z3672⟩⟩,⟨⟨⟨Z466,Z4027,Z466,Z466⟩,Z1450,(R u43 Z2177 43),Z2891⟩,⟨⟨(R u70 Z661 70),Z4149,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1563,Z2346,Z3200⟩,⟨Z889,(R u51 (R u43 Z1760 43) 51),Z2485,Z3417⟩,⟨(R u71 Z1146 71),(R u7 Z1965 7),(R Z2750 u125 125),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3791,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1223 57),Z2019,Z2782⟩,⟨⟨Z543,Z4056,Z543,Z543⟩,Z1492,(R u124 Z2261 124),(R u57 Z2923 57)⟩,⟨(R u71 Z720 71),Z1629,Z2376,(R u63 Z3274 63)⟩,⟨Z1037,Z1847,Z2567,Z3563⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3841,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1307,(R Z2061 u72 72),Z2802⟩,⟨⟨Z590,Z4094,Z590,Z590⟩,Z1516,Z2299,(R u124 (R u123 Z3086 123) 124)⟩,⟨Z772,(R u65 Z1679 65),(R u63 Z2398 63),Z3317⟩,⟨(R u6 Z1069 6),Z1889,(R u51 Z2613 51),Z3614⟩⟩,⟨⟨⟨Z437,Z3884,Z437,Z437⟩,Z1375,Z2141,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R Z628 u69 69),Z4119,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1535 27),Z2332,(R u57 Z3123 57)⟩,⟨(R u65 Z821 65),Z1727,Z2463,Z3375⟩,⟨Z1105,Z1926,Z2707,Z3696⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4034 u20 20) u84 84),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1457,(R (R u43 Z2193 43) u59 59),Z2898⟩,⟨⟨(R u70 Z670 70),Z4163,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1585 u91 91) u127 127),Z2356,(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z896 u66 66),(R (R (R Z1797 u67 67) u107 107) u115 115),(R u57 Z2493 57),Z3439⟩,⟨(R u71 Z1155 71),(R u7 Z1973 7),Z2754,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3817,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u57 (R u27 Z1231 27) 57),(R Z2033 u8 8),Z2786⟩,⟨⟨Z566,Z4077,Z566,Z566⟩,Z1497,(R u124 Z2265 124),(R u57 Z2927 57)⟩,⟨(R u71 Z727 71),Z1637,Z2380,Z3284⟩,⟨Z1045,Z1851,Z2586,Z3569⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3868,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2072 57),Z2806⟩,⟨⟨(R Z604 u5 5),Z4100,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1520,Z2306,(R u124 Z3096 124)⟩,⟨Z781,Z1701,Z2412,Z3321⟩,⟨(R u6 Z1076 6),(R Z1901 u69 69),(R (R u51 Z2620 51) u59 59),Z3632⟩⟩,⟨⟨⟨Z450,Z4016,Z450,Z450⟩,Z1387,Z2158,Z2880⟩,⟨⟨(R u6 Z641 6),Z4135,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u63 Z1543 63),Z2336,Z3178⟩,⟨Z845,Z1736,Z2468,Z3382⟩,⟨(R u7 Z1118 7),(R u70 Z1941 70),Z2724,Z3712⟩⟩,⟨⟨⟨(R u27 Z480 27),(R (R Z4039 u20 20) u84 84),(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1477 u89 89) u125 125),Z2223,Z2903⟩,⟨(R u70 Z677 70),Z1610,Z2360,(R u63 Z3221 63)⟩,⟨(R u51 (R u27 Z916 27) 51),Z1803,(R u57 (R u51 Z2502 51) 57),Z3446⟩,⟨Z1178,Z1979,Z2759,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3828,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,Z2043,Z2791⟩,⟨⟨Z574,Z4082,Z574,Z574⟩,Z1505,(R u124 Z2269 124),(R u57 Z2952 57)⟩,⟨Z735,(R u1 Z1644 1),(R u63 Z2385 63),Z3304⟩,⟨(R Z1054 u69 69),Z1869,(R (R Z2591 u113 113) u122 122),Z3575⟩⟩,⟨⟨⟨Z391,Z3876,Z391,Z391⟩,(R u27 Z1334 27),(R u57 (R u43 Z2080 43) 57),(R u51 Z2812 51)⟩,⟨⟨Z612,Z4106,Z612,Z612⟩,Z1526,(R Z2324 u105 105),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z789 u72 72),Z1710,(R (R Z2434 u107 107) u127 127),Z3333⟩,⟨(R u70 Z1091 70),(R u6 Z1914 6),(R u51 Z2653 51),Z3658⟩⟩,⟨⟨⟨Z457,Z4021,Z457,Z457⟩,(R u124 Z1420 124),(R (R Z2167 u105 105) u122 122),Z2887⟩,⟨⟨(R u6 Z648 6),Z4142,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u63 Z1550 63),Z2341,Z3182⟩,⟨(R (R Z868 u2 2) u20 20),(R Z1744 u66 66),Z2476,Z3390⟩,⟨(R u7 Z1130 7),(R u70 Z1949 70),Z2736,Z3719⟩⟩,⟨⟨⟨Z501,(R (R Z4044 u20 20) u84 84),Z501,Z501⟩,Z1481,(R u43 Z2228 43),Z2908⟩,⟨(R u7 Z688 7),Z1618,Z2365,(R u63 (R Z3236 u59 59) 63)⟩,⟨Z1013,Z1832,Z2541,Z3491⟩,⟨Z1193,(R u71 Z1997 71),Z2766,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3786,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R (R Z1214 u72 72) u84 84),(R u71 Z2004 71),Z2776⟩,⟨⟨Z527,Z4052,Z527,Z527⟩,Z1488,Z2238,(R u57 Z2916 57)⟩,⟨(R u7 Z706 7),Z1624,Z2371,(R u63 Z3268 63)⟩,⟨Z1032,Z1841,Z2564,Z3524⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3837,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1292,Z2054,Z2797⟩,⟨⟨Z579,Z4090,Z579,Z579⟩,Z1512,Z2285,(R u124 (R u123 Z3083 123) 124)⟩,⟨(R Z760 u8 8),(R u1 Z1656 1),(R u63 Z2392 63),(R u124 Z3309 124)⟩,⟨(R u6 Z1063 6),Z1883,(R u51 Z2606 51),Z3596⟩⟩,⟨⟨⟨Z421,Z3881,Z421,Z421⟩,(R (R u27 Z1346 27) u59 59),Z2138,Z2835⟩,⟨⟨Z622,Z4115,Z622,Z622⟩,Z1532,Z2329,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z806 1),Z1722,Z2458,Z3351⟩,⟨(R u70 Z1100 70),(R u6 Z1923 6),(R u124 Z2690 124),Z3686⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4028,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1451,(R u43 Z2183 43),Z2892⟩,⟨⟨(R u70 Z664 70),Z4151,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1582 u91 91) u127 127),Z2348,Z3204⟩,⟨(R (R Z892 u66 66) u84 84),(R u51 (R u43 Z1763 43) 51),Z2486,Z3420⟩,⟨(R u71 Z1150 71),(R u7 Z1967 7),(R (R Z2751 u113 113) u125 125),Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3803,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1225 57),Z2023,Z2783⟩,⟨⟨Z550,Z4058,Z550,Z550⟩,Z1493,Z2262,(R u57 Z2924 57)⟩,⟨(R u71 Z721 71),Z1634,Z2377,Z3278⟩,⟨Z1039,Z1848,Z2579,Z3564⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3854,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1309,(R Z2063 u72 72),Z2803⟩,⟨⟨Z599,Z4095,Z599,Z599⟩,Z1517,Z2301,(R u124 (R u123 Z3087 123) 124)⟩,⟨Z775,(R (R Z1687 u105 105) u113 113),(R u63 (R u43 Z2399 43) 63),Z3318⟩,⟨(R u6 Z1071 6),Z1892,(R (R u51 Z2615 51) u59 59),Z3616⟩⟩,⟨⟨⟨Z440,Z3885,Z440,Z440⟩,(R u27 Z1376 27),Z2142,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R Z630 u69 69),Z4121,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u63 Z1538 63),Z2333,(R u57 Z3124 57)⟩,⟨(R u65 Z824 65),Z1730,Z2464,Z3376⟩,⟨Z1110,(R u70 Z1935 70),Z2721,Z3707⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4035 u20 20) u84 84),(R Z473 u66 66),(R Z473 u66 66)⟩,Z1462,(R (R u43 Z2194 43) u59 59),Z2899⟩,⟨(R u70 Z673 70),(R (R Z1586 u91 91) u127 127),Z2357,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z897 u66 66) u84 84),(R (R (R Z1798 u67 67) u107 107) u115 115),(R u57 Z2496 57),Z3441⟩,⟨(R u71 Z1156 71),(R u7 Z1976 7),Z2755,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3823,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 (R u27 Z1232 27) 57),(R Z2034 u8 8),Z2787⟩,⟨⟨Z567,Z4078,Z567,Z567⟩,Z1499,(R u124 Z2266 124),(R u57 Z2928 57)⟩,⟨(R u71 Z729 71),Z1638,Z2381,(R u124 Z3301 124)⟩,⟨Z1048,Z1852,(R (R Z2588 u113 113) u122 122),Z3570⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3873,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2074 57),(R u51 Z2807 51)⟩,⟨⟨Z607,Z4102,Z607,Z607⟩,Z1522,Z2311,(R u124 Z3097 124)⟩,⟨Z784,Z1704,(R (R Z2429 u107 107) u127 127),Z3323⟩,⟨(R u6 Z1077 6),(R Z1903 u69 69),Z2647,Z3641⟩⟩,⟨⟨⟨Z451,Z4018,Z451,Z451⟩,Z1413,Z2161,Z2881⟩,⟨⟨(R u6 Z642 6),Z4136,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u63 Z1544 63),Z2337,Z3179⟩,⟨Z854,(R Z1741 u66 66),Z2470,Z3384⟩,⟨(R u7 Z1120 7),(R u70 Z1944 70),Z2726,Z3713⟩⟩,⟨⟨⟨(R u43 (R u27 Z484 27) 43),(R (R Z4040 u20 20) u84 84),(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R Z1478 u125 125),(R u43 Z2224 43),Z2904⟩,⟨(R u70 Z679 70),Z1614,Z2361,(R u63 (R Z3232 u59 59) 63)⟩,⟨(R (R (R (R Z948 u67 67) u84 84) u91 91) u115 115),Z1820,(R u57 (R u51 Z2503 51) 57),Z3469⟩,⟨(R (R Z1184 u8 8) u20 20),(R u71 Z1988 71),Z2760,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3829,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1274,Z2045,Z2792⟩,⟨⟨Z575,Z4083,Z575,Z575⟩,Z1508,(R Z2271 u107 107),(R u57 Z2953 57)⟩,⟨Z739,(R u1 Z1647 1),(R u43 Z2387 43),Z3305⟩,⟨(R Z1055 u69 69),(R Z1874 u5 5),(R (R Z2592 u113 113) u122 122),Z3578⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3877,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u27 Z1336 27),(R u57 Z2081 57),(R u63 Z2815 63)⟩,⟨⟨Z613,Z4108,Z613,Z613⟩,Z1528,(R (R Z2325 u105 105) u125 125),(R u57 Z3110 57)⟩,⟨Z792,(R Z1715 u2 2),Z2435,Z3335⟩,⟨(R u70 Z1093 70),(R u6 Z1915 6),Z2659,Z3661⟩⟩,⟨⟨⟨Z459,Z4023,Z459,Z459⟩,(R (R Z1422 u84 84) u91 91),(R (R Z2168 u105 105) u122 122),Z2888⟩,⟨⟨(R u6 Z650 6),Z4143,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u63 (R u27 Z1552 27) 63),Z2342,Z3183⟩,⟨Z876,(R Z1745 u66 66),Z2482,Z3410⟩,⟨(R u71 Z1139 71),(R u70 Z1950 70),Z2742,Z3721⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z4046 u20 20) u84 84),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1482,(R u43 Z2230 43),Z2909⟩,⟨(R u7 Z691 7),Z1619,Z2366,(R u63 (R Z3237 u59 59) 63)⟩,⟨Z1019,Z1836,Z2547,Z3495⟩,⟨Z1198,(R u71 Z1999 71),Z2767,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1215 u72 72) u84 84),Z2005,Z2780⟩,⟨⟨Z528,Z4054,Z528,Z528⟩,Z1490,Z2241,(R u57 Z2917 57)⟩,⟨(R u71 Z714 71),Z1625,Z2372,(R u63 Z3272 63)⟩,⟨Z1034,Z1842,Z2565,Z3546⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3839,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1293,(R Z2059 u72 72),Z2800⟩,⟨⟨Z580,Z4091,Z580,Z580⟩,Z1513,Z2289,(R u124 (R u123 Z3084 123) 124)⟩,⟨Z768,(R u65 Z1670 65),(R u63 (R u43 Z2394 43) 63),Z3310⟩,⟨(R u6 Z1065 6),Z1884,(R u51 Z2607 51),Z3602⟩⟩,⟨⟨⟨Z424,Z3882,Z424,Z424⟩,(R (R u27 Z1347 27) u59 59),Z2139,Z2836⟩,⟨⟨Z625,Z4116,Z625,Z625⟩,Z1533,Z2330,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z809 1),Z1724,Z2460,Z3372⟩,⟨(R u70 Z1102 70),(R u6 Z1924 6),(R (R Z2696 u84 84) u115 115),Z3689⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4030,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1454,(R u43 Z2185 43),Z2896⟩,⟨⟨(R u70 Z667 70),Z4158,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1583 u91 91) u127 127),Z2351,(R (R Z3205 u122 122) u125 125)⟩,⟨(R (R Z894 u66 66) u84 84),Z1773,Z2487,Z3433⟩,⟨(R u71 Z1152 71),(R u7 Z1968 7),(R (R Z2752 u113 113) u125 125),Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z3805,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,(R u57 Z1226 57),Z2025,Z2784⟩,⟨⟨Z551,Z4059,Z551,Z551⟩,Z1494,(R u124 Z2263 124),(R u57 Z2925 57)⟩,⟨(R u71 Z723 71),Z1635,Z2378,Z3279⟩,⟨Z1041,Z1849,Z2580,Z3566⟩⟩,⟨⟨⟨Z368,Z3861,Z368,Z368⟩,Z1312,(R u57 (R u43 Z2067 43) 57),Z2804⟩,⟨⟨(R Z601 u5 5),Z4097,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1518,Z2302,(R u124 (R u123 Z3088 123) 124)⟩,⟨Z777,Z1693,(R u63 (R u43 Z2401 43) 63),Z3319⟩,⟨(R u6 Z1073 6),Z1895,(R (R u51 Z2616 51) u59 59),Z3619⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3886,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u27 Z1378 27),Z2143,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u6 Z635 6),Z4132,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1540 27),Z2334,Z3158⟩,⟨(R u65 Z830 65),Z1731,Z2465,Z3378⟩,⟨(R u7 Z1113 7),(R u70 Z1938 70),Z2722,Z3708⟩⟩,⟨⟨⟨Z474,(R (R Z4036 u20 20) u84 84),Z474,Z474⟩,Z1468,(R (R u43 Z2195 43) u59 59),Z2901⟩,⟨(R u70 Z674 70),Z1587,Z2358,(R Z3210 u122 122)⟩,⟨Z898,Z1799,(R u57 Z2497 57),Z3443⟩,⟨Z1158,(R u7 Z1977 7),Z2757,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3826,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),Z2040,Z2788⟩,⟨⟨Z569,Z4079,Z569,Z569⟩,Z1500,Z2267,(R (R u57 Z2929 57) u59 59)⟩,⟨(R u71 Z730 71),Z1639,Z2382,(R u124 Z3302 124)⟩,⟨(R Z1051 u69 69),Z1853,(R (R Z2589 u113 113) u122 122),Z3572⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3874,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1320 u89 89) u122 122),(R u57 (R u43 Z2076 43) 57),(R u63 Z2808 63)⟩,⟨⟨Z609,Z4104,Z609,Z609⟩,Z1523,Z2317,(R u124 Z3098 124)⟩,⟨(R Z786 u72 72),Z1705,(R (R Z2431 u107 107) u127 127),Z3327⟩,⟨(R u70 Z1086 70),(R u6 Z1909 6),(R u51 Z2648 51),Z3652⟩⟩,⟨⟨⟨Z453,Z4019,Z453,Z453⟩,(R u124 Z1414 124),(R (R Z2164 u105 105) u122 122),Z2884⟩,⟨⟨(R u6 Z644 6),Z4138,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u63 (R u27 Z1547 27) 63),Z2339,Z3180⟩,⟨Z863,(R Z1742 u66 66),Z2471,Z3385⟩,⟨(R u7 Z1122 7),(R u70 Z1946 70),Z2729,Z3716⟩⟩,⟨⟨⟨(R u43 (R u27 Z490 27) 43),(R (R Z4041 u20 20) u84 84),(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R (R Z1479 u89 89) u125 125),(R u43 Z2225 43),Z2906⟩,⟨Z682,Z1616,Z2362,(R u63 (R Z3233 u59 59) 63)⟩,⟨(R (R (R (R Z949 u67 67) u84 84) u91 91) u115 115),Z1828,(R u57 Z2505 57),Z3472⟩,⟨(R (R Z1186 u8 8) u20 20),(R u71 Z1993 71),Z2764,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3830,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1275,Z2048,Z2793⟩,⟨⟨Z576,Z4085,Z576,Z576⟩,Z1509,Z2276,(R u57 Z2954 57)⟩,⟨Z749,(R u1 Z1649 1),(R u63 (R u43 Z2388 43) 63),Z3306⟩,⟨(R Z1056 u69 69),(R Z1875 u5 5),(R u51 Z2597 51),Z3579⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3878,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u27 Z1339 27),(R u57 Z2083 57),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨Z616,Z4109,Z616,Z616⟩,Z1529,(R Z2326 u125 125),(R u57 Z3111 57)⟩,⟨(R u1 Z795 1),(R Z1716 u2 2),Z2437,Z3337⟩,⟨(R u70 Z1095 70),(R u6 Z1918 6),(R u124 Z2684 124),Z3665⟩⟩,⟨⟨⟨Z460,Z4024,Z460,Z460⟩,Z1428,(R Z2169 u122 122),Z2889⟩,⟨⟨(R u6 Z651 6),Z4145,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u63 (R u27 Z1553 27) 63),Z2343,Z3184⟩,⟨Z878,Z1746,Z2483,Z3412⟩,⟨(R u71 Z1142 71),(R u70 Z1951 70),(R (R Z2747 u113 113) u125 125),Z3722⟩⟩,⟨⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z4049,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,Z1485,(R u43 Z2232 43),Z2910⟩,⟨(R u7 Z694 7),Z1620,Z2367,Z3264⟩,⟨Z1022,Z1837,Z2551,Z3517⟩,⟨Z1204,(R u71 Z2000 71),Z2768,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1473399 ok1473399)
