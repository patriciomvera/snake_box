import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s1473396 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (lf 3288719399) (lf 1695823) (lf 132507057823949)) (node (node (lf 87421443301523) (lf 105565599039546) (lf 87421443301523) (lf 87421443301523)) (lf 103366241058964) (lf 6510288921) (lf 8389566549)) (node (lf 12819112095) (lf 106115557187765) (lf 6510338139) (lf 17248952513)) (node (lf 2751782947) (lf 5033746499) (lf 7449944103) (lf 3424567))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 8781650092566125297862) (lf 7584211023)) (node (node (lf 50031738724379) (lf 138551351017536) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 122610245001371) (lf 1024123)) (node (lf 123705863954589) (lf 7084401006900703232156) (lf 106390194929471084095537232) (lf 3547567)) (node (lf 97318121808009) (lf 116561924366530) (lf 132506789388457) (lf 3457347))) (node (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 745555) (lf 111225898279995991730552880)) (node (node (lf 2214830107) (lf 128657491050586) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 68725987057749) (lf 114852565098911132447113276)) (node (lf 6644129827) (lf 4228341791) (lf 8302034753247350751392) (lf 3227925)) (node (lf 129204227498147) (lf 12175328513094859710530) (lf 131407411765419) (lf 3359063))) (node (node (node (lf 117108525670547) (lf 119858042454056) (lf 117108525670547) (lf 117108525670547)) (lf 417827) (lf 120960776315076) (lf 8892402629997261095088)) (node (lf 14832378013) (lf 35738222026805) (lf 139103053766813) (lf 8658067553)) (node (lf 99517145063587) (lf 141300197744829) (lf 59930162520101) (lf 3457321)) (node (lf 7315267629) (lf 6241787981) (lf 68727060930637) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 6375989319) (lf 139104127590605)) (node (node (lf 10604437650) (lf 123157785346106) (lf 10604437650) (lf 10604437650)) (lf 1396149973103820838) (lf 14564368537) (lf 7852433461)) (node (lf 14966579355) (lf 103916399665325) (lf 778331) (lf 3162371)) (node (lf 319523) (lf 13356277955) (lf 6644359207) (lf 3359035))) (node (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (lf 1450033) (lf 1513262256791076940) (lf 909391)) (node (node (lf 87421711769747) (lf 1867876) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703145) (lf 999920078253801626) (lf 1007723)) (node (lf 106113677893785) (lf 9298010295745849426076) (lf 123710025212121) (lf 3178765)) (node (lf 8560118005452542083208) (lf 125358554316997) (lf 1925227) (lf 3162443))) (node (node (node (lf 1220629) (lf 116558433779736) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 6107586579) (lf 132507192074449)) (node (node (lf 2214830101) (lf 128657893703776) (lf 2214830101) (lf 2214830101)) (lf 94905178115550791936065562) (lf 68725718556749) (lf 140754468831452)) (node (lf 11476983971) (lf 106115691405471) (lf 9445746396616225063072) (lf 3162395)) (node (lf 129205167055019) (lf 129206375243971) (lf 129758144315562) (lf 3490135))) (node (node (node (lf 117110136316053) (lf 131952670539816) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 990910679573102740) (lf 1007733)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 139103322218701) (lf 8657838145)) (node (lf 125906229436579) (lf 106115557171361) (lf 107598678058756990325784612) (lf 3244331)) (node (lf 11611234469) (lf 7315628109) (lf 110016382146554406048989228) (lf 3424613)))) (node (node (node (node (lf 17717067785) (lf 3391859) (lf 17717067785) (lf 17717067785)) (lf 7449600047) (lf 14027448523) (lf 8855504637150434525356)) (node (node (lf 119307817394325) (lf 138550948364346) (lf 119307817394325) (lf 119307817394325)) (lf 1396149972701069334) (lf 52233044189211) (lf 1908953)) (node (lf 8191210140627843104918) (lf 139100906021021) (lf 778271) (lf 3227907)) (node (lf 11678318759) (lf 55531042021443) (lf 1612349146718060582) (lf 3178813))) (node (node (node (lf 1695919) (lf 3359103) (lf 1695919) (lf 1695919)) (lf 35737416605737) (lf 132506252353741) (lf 131957436268750)) (node (node (lf 120409073885339) (lf 119860995244116) (lf 120409073885339) (lf 120409073885339)) (lf 12416622761) (lf 53332555817045) (lf 8255266875)) (node (lf 864779649745649816) (lf 4362592315) (lf 123710025179345) (lf 3293453)) (node (lf 58827831877675) (lf 1630402) (lf 109412288176133265261609034) (lf 3178833))) (node (node (node (lf 29139004497941) (lf 128653061865496) (lf 29139004497941) (lf 29139004497941)) (lf 1080969475564880044) (lf 51133264076821) (lf 132507057856689)) (node (node (lf 6241361941) (lf 131956697071716) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 123709890978005) (lf 1720445434587889758)) (node (lf 55528894275619) (lf 105015844126878) (lf 6778806307) (lf 3178785)) (node (lf 1053944579064430763) (lf 129207314768067) (lf 68727060930667) (lf 3440987))) (node (node (node (lf 954862087250813074) (lf 1474612) (lf 954862087250813074) (lf 954862087250813074)) (lf 93091568007182266614972436) (lf 5570617367) (lf 1007715)) (node (lf 4228128799) (lf 35738221977629) (lf 9298167940976811344076) (lf 70926084087873)) (node (lf 125906229502117) (lf 9445602264933595545760) (lf 128108474179749) (lf 3375413)) (node (lf 12685025453) (lf 15906480331) (lf 132507057873101) (lf 3359079)))) (node (node (node (node (lf 630829) (lf 3539315) (lf 630829) (lf 630829)) (lf 16040468655) (lf 16040714443) (lf 7584211051)) (node (node (lf 7969822186296669536392) (lf 123158187999296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825639449) (lf 104576584825608357357961242) (lf 17248886969)) (node (lf 53330676293657) (lf 139101174472877) (lf 122610177917086) (lf 3416479)) (node (lf 89464347826477860678582308) (lf 117111747289283) (lf 7047258153) (lf 3408193))) (node (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (lf 97318524526761) (lf 696403) (lf 1974385)) (node (node (lf 837756402579759250) (lf 131955623329876) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953526425) (lf 68725718605909) (lf 114852675792889672658419804)) (node (lf 1335331) (lf 4362592303) (lf 123709890961617) (lf 3244303)) (node (lf 10994736881380318609451) (lf 58829979623499) (lf 109412288176132714901618730) (lf 3391829))) (node (node (node (lf 10182981046451145187346) (lf 102265856147496) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959857203) (lf 102762974708232082422267924) (lf 141303419314353)) (node (node (lf 12684861595) (lf 138554572243056) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 121510733455565) (lf 1720445433782452286)) (node (lf 55528894341157) (lf 96718788228421268288241712) (lf 7181459523) (lf 3227941)) (node (lf 3020251173) (lf 5167996997) (lf 59930565189677) (lf 3318163))) (node (node (node (lf 2080579607) (lf 125356405981236) (lf 2080579607) (lf 2080579607)) (lf 103915996881045) (lf 1540282755110715414) (lf 811059)) (node (lf 4228112407) (lf 68723570810925) (lf 9298154428528259072156) (lf 141304224686305)) (node (lf 1026919682631049378) (lf 1597507) (lf 1062977070777794724) (lf 3506485)) (node (lf 15906349229) (lf 14832738501) (lf 130307900350637) (lf 3539303))))) (node (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (lf 4228259887) (lf 6376005711) (lf 132507057823917)) (node (node (lf 86871620378770) (lf 1523770) (lf 86871620378770) (lf 86871620378770)) (lf 846777897163456660) (lf 53332287332377) (lf 8389566517)) (node (lf 14966595743) (lf 106115557187757) (lf 794719) (lf 17248821441)) (node (lf 3154452519) (lf 6644359235) (lf 7047012391) (lf 3473719))) (node (node (node (lf 13691617436) (lf 3375485) (lf 13691617436) (lf 13691617436)) (lf 16040452263) (lf 1712209) (lf 7584210991)) (node (node (lf 50031738707987) (lf 1736788) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 122060556427466) (lf 8389615723)) (node (lf 106113677910169) (lf 9298023808194401697964) (lf 106390194929471084095537184) (lf 3383707)) (node (lf 128104984289417) (lf 125358017388738) (lf 15638241449) (lf 3178821))) (node (node (node (lf 10403094675) (lf 102264782405656) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 680003) (lf 132507192107241)) (node (node (lf 1946378261) (lf 131956025983066) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 53332555767837) (lf 141304224653533)) (node (lf 87650737709102135901454371) (lf 516143) (lf 9445746397716005191840) (lf 3277077)) (node (lf 129205167038635) (lf 113813212455107) (lf 130857723322570) (lf 3408215))) (node (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (lf 417811) (lf 120960776315028) (lf 9445818464107209818288)) (node (lf 12684861589) (lf 68723839311931) (lf 123709890928845) (lf 8658067521)) (node (lf 125905424130211) (lf 106115691389105) (lf 55531981545509) (lf 3522857)) (node (lf 4094009381) (lf 7315529805) (lf 68727060930605) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 7449731143) (lf 139104127590573)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 1396149973103820822) (lf 15101272217) (lf 2105577)) (node (lf 12819095703) (lf 103916399665309) (lf 6376087631) (lf 3187075)) (node (lf 385063) (lf 13624713411) (lf 1612349146718289990) (lf 3391803))) (node (node (node (lf 148439304618014) (lf 3473789) (lf 148439304618014) (lf 148439304618014)) (lf 35737416622121) (lf 1513271052884099148) (lf 909359)) (node (node (lf 120407194837147) (lf 1917034) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 120960977551514) (lf 1007707)) (node (lf 123705863938201) (lf 9298023808193998979228) (lf 123710025212113) (lf 3195149)) (node (lf 8560118009301034123400) (lf 1630279) (lf 67627415085163) (lf 3195211))) (node (node (node (lf 29138736029715) (lf 119856968712216) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 1744981) (lf 132507192074417)) (node (node (lf 4093911069) (lf 131956428636256) (lf 4093911069) (lf 4093911069)) (lf 94905178124557991190806554) (lf 68725718556701) (lf 140754468831420)) (node (lf 93469629776035) (lf 105565935583406) (lf 827491) (lf 3195163)) (node (lf 129205167022243) (lf 129207314784459) (lf 130857655943338) (lf 3539287))) (node (node (node (lf 117110136348821) (lf 138549740404776) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 5973368855) (lf 958563)) (node (lf 1302559) (lf 68723570860077) (lf 139103322218653) (lf 70926889525345)) (node (lf 99517413531813) (lf 106115557105825) (lf 107598678076771388835266596) (lf 3260715)) (node (lf 12684992683) (lf 14027432139) (lf 110016824881924623630434348) (lf 3457381)))) (node (node (node (node (lf 1245321) (lf 3424627) (lf 1245321) (lf 1245321)) (lf 11879702699) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 119309428007061) (lf 1572928) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 51133398278171) (lf 1908921)) (node (lf 1318945) (lf 106115557138605) (lf 123710025195727) (lf 3260675)) (node (lf 11678310562) (lf 55531042086981) (lf 1612349146315407398) (lf 3277117))) (node (node (node (lf 13825851550) (lf 3383707) (lf 13825851550) (lf 13825851550)) (lf 62126769446957) (lf 123159329751244) (lf 131957436268718)) (node (node (lf 120407194820755) (lf 123159530176596) (lf 120407194820755) (lf 120407194820755)) (lf 12416622745) (lf 53332555817037) (lf 8255135803)) (node (lf 1008894837821505688) (lf 4362592303) (lf 123710025179297) (lf 3326221)) (node (lf 58827831894059) (lf 1687751) (lf 109412288176133265261609002) (lf 3211601))) (node (node (node (lf 46732801155093) (lf 131951596797976) (lf 46732801155093) (lf 46732801155093)) (lf 1080969475564880040) (lf 51132995510293) (lf 141303419347153)) (node (node (lf 6241624093) (lf 138553766936676) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 123709890977997) (lf 1720445434587889726)) (node (lf 29140078370853) (lf 1581121) (lf 876643) (lf 3277089)) (node (lf 1053944578930204834) (lf 981897982156300482) (lf 62129722712109) (lf 3490139))) (node (node (node (lf 954862087519248530) (lf 116560312827956) (lf 954862087519248530) (lf 954862087519248530)) (lf 93091568025196665124454420) (lf 1540282755513466950) (lf 1007699)) (node (lf 6375612447) (lf 68723839311925) (lf 8265136760400524181660) (lf 17249050865)) (node (lf 810742502202319010) (lf 9445602264933595480224) (lf 130307497435301) (lf 3391797)) (node (lf 15906250925) (lf 14027432133) (lf 132507057873069) (lf 3408231)))) (node (node (node (node (lf 147339658756124) (lf 3252619) (lf 147339658756124) (lf 147339658756124)) (lf 11745452199) (lf 14966972615) (lf 7584211051)) (node (node (lf 7969822190145161576584) (lf 125357211287616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362543145) (lf 122610379350219) (lf 17248755897)) (node (lf 10625612834976808796184) (lf 139101174472861) (lf 1843297) (lf 3449251)) (node (lf 89464347826474012186542088) (lf 125907840311491) (lf 7584161833) (lf 3440961))) (node (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (lf 106114751783085) (lf 6107603027) (lf 111225898279995991999184976)) (node (node (lf 981871590655615122) (lf 138552693194836) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416524441) (lf 68725718605901) (lf 114852675792889672658419772)) (node (lf 2617548835) (lf 4362592287) (lf 123709890896033) (lf 3260687)) (node (lf 102816082665643) (lf 58829979639883) (lf 131407546245323) (lf 3424597))) (node (node (node (lf 99516071190675) (lf 105564391079976) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 121510599237829) (lf 132506789224625)) (node (lf 14832345243) (lf 103366643761306) (lf 139103053766869) (lf 1720442135247568958)) (node (lf 10773132750418941878306) (lf 96718788228421268288241696) (lf 7181459491) (lf 3309861)) (node (lf 7315234859) (lf 6241755211) (lf 68726792478797) (lf 3375457))) (node (node (node (lf 204823) (lf 128654940913716) (lf 204823) (lf 204823)) (lf 103366442524836) (lf 1777753) (lf 679987)) (node (lf 6375858207) (lf 68723570810909) (lf 9298167940976408625308) (lf 141304224686273)) (node (lf 1026919682631073957) (lf 4765294659) (lf 127558718357668) (lf 3522869)) (node (lf 8707709976289488486564) (lf 15906480325) (lf 139104127639757) (lf 3391851))))) (node (node (node (node (node (lf 141841429446674) (lf 3375473) (lf 141841429446674) (lf 141841429446674)) (lf 7449485359) (lf 7449747535) (lf 139104396091597)) (node (node (lf 10201784466) (lf 116560715481146) (lf 10201784466) (lf 10201784466)) (lf 4228276247) (lf 15101272277) (lf 7852564565)) (node (lf 10671579287) (lf 106115557187741) (lf 6510338127) (lf 141303419248833)) (node (lf 3154452519) (lf 6644392003) (lf 7449894983) (lf 3506487))) (node (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (lf 16040583343) (lf 62128917192783) (lf 909419)) (node (node (lf 10404224882845128286226) (lf 1785946) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 999920078253801626) (lf 8389615707)) (node (lf 123705863954585) (lf 9298023808194401697948) (lf 106390194929471084095471648) (lf 3178761)) (node (lf 8560118009301034123428) (lf 125358554259650) (lf 16175145129) (lf 3227973))) (node (node (node (lf 10403111059) (lf 105563317338136) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 679955) (lf 141303419363565)) (node (node (lf 4093878299) (lf 138553095848026) (lf 4093878299) (lf 4093878299)) (lf 94905178124558541550665770) (lf 68725987057741) (lf 141304224522429)) (node (lf 11208532131) (lf 516127) (lf 9445746397716005126304) (lf 3326229)) (node (lf 102816082649251) (lf 120410416455883) (lf 130857723322538) (lf 3424599))) (node (node (node (lf 99516339658901) (lf 125355600674856) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 118761551593620) (lf 9445818464106941382832)) (node (lf 14832345237) (lf 33539064504365) (lf 139103322218709) (lf 8657969249)) (node (lf 99517413499043) (lf 106115691323553) (lf 107598678076773038304280644) (lf 3162411)) (node (lf 7315365933) (lf 6241755205) (lf 68726792429645) (lf 3375461)))) (node (node (node (node (lf 13020446866) (lf 3482023) (lf 13020446866) (lf 13020446866)) (lf 4228243495) (lf 7449862223) (lf 9298240007368016167116)) (node (node (lf 18143619768341) (lf 128655343566906) (lf 18143619768341) (lf 18143619768341)) (lf 1396146674166186006) (lf 123159866671256) (lf 2105561)) (node (lf 14966579351) (lf 139100906021045) (lf 6376087583) (lf 3195139)) (node (lf 96218610196643) (lf 111063963566275) (lf 1612349146718289958) (lf 3440955))) (node (node (node (lf 1433759) (lf 3506557) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 132505178595533) (lf 132507192090831)) (node (node (lf 102814874558611) (lf 1966192) (lf 102814874558611) (lf 102814874558611)) (lf 12953526453) (lf 122060489179290) (lf 1007675)) (node (lf 123708011454621) (lf 1564735) (lf 141302345490653) (lf 3244301)) (node (lf 8560118009301034107016) (lf 581699) (lf 59930565173291) (lf 3244363))) (node (node (node (lf 46730922074131) (lf 123155503644696) (lf 46730922074131) (lf 46730922074131)) (lf 864788446912544936) (lf 51132995624981) (lf 141303419347177)) (node (node (lf 6241394717) (lf 138553498501216) (lf 6241394717) (lf 6241394717)) (lf 105016045559979) (lf 105180088500219139439820828) (lf 140754468700348)) (node (lf 1351717) (lf 105565935583390) (lf 7181475939) (lf 3244315)) (node (lf 837765199746654370) (lf 120410416439491) (lf 1941613) (lf 3359067))) (node (node (node (lf 810733705035423890) (lf 102266661453876) (lf 810733705035423890) (lf 810733705035423890)) (lf 93091568025198314593337380) (lf 5973270551) (lf 958547)) (node (lf 2214846491) (lf 68723570860061) (lf 139103053717709) (lf 70926889525313)) (node (lf 125905692598437) (lf 7121298999747529801888) (lf 130307766132933) (lf 3309867)) (node (lf 15906218155) (lf 13758980293) (lf 132507057873125) (lf 3506533)))) (node (node (node (node (lf 1376393) (lf 3473779) (lf 1376393) (lf 1376393)) (lf 11879702695) (lf 16040730831) (lf 9298240007367613317292)) (node (node (lf 6789122479188201341064) (lf 116561118134336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4362543157) (lf 51133398212635) (lf 1777849)) (node (lf 53330676293663) (lf 106115557138589) (lf 123710025195679) (lf 3293443)) (node (lf 1384489) (lf 1459212463857246274) (lf 1908841) (lf 3350935))) (node (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 131955422773452) (lf 131957436039342)) (node (node (lf 120409073901723) (lf 125358553464916) (lf 120409073901723) (lf 120409073901723)) (lf 106115288604825) (lf 68725987057755) (lf 2072701)) (node (lf 1008911880453079196) (lf 4362592287) (lf 123710025113761) (lf 3162383)) (node (lf 58827831861283) (lf 1663051) (lf 109411845445267746617638954) (lf 3342673))) (node (node (node (lf 46732801187861) (lf 138548666662936) (lf 46732801187861) (lf 46732801187861)) (lf 1080969475564863656) (lf 102762974726248130400632900) (lf 132507057660081)) (node (node (lf 10805813403) (lf 131957099724906) (lf 10805813403) (lf 10805813403)) (lf 104466222637226) (lf 139103322218715) (lf 1720445434587758654)) (node (lf 55528357437477) (lf 35738356260913) (lf 811075) (lf 3522851)) (node (lf 1053944579064422562) (lf 1053955576194228418) (lf 68726792478821) (lf 3277149))) (node (node (node (lf 954862087519273109) (lf 119858847760436) (lf 954862087519273109) (lf 954862087519273109)) (lf 103916265447573) (lf 1540282755513466902) (lf 1007667)) (node (lf 2080595991) (lf 68723839311917) (lf 9298167940976811344028) (lf 17249050849)) (node (lf 1026915284316102818) (lf 9445602264933327044768) (lf 129757943210180) (lf 3424565)) (node (lf 12684992677) (lf 14832771277) (lf 139104127639781) (lf 3424615)))) (node (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 16040714439) (lf 925807)) (node (node (lf 7969822190145161560200) (lf 128655746220096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362543129) (lf 122610379350171) (lf 15638143161)) (node (lf 10625756950164884652056) (lf 139100905971885) (lf 53332690051153) (lf 3482023)) (node (lf 128104447402149) (lf 125908377182403) (lf 62129454227497) (lf 3522881))) (node (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 5704933443) (lf 111225898279995991999184944)) (node (node (lf 981886983952629915) (lf 123159932829786) (lf 981886983952629915) (lf 981886983952629915)) (lf 864792845361676440) (lf 68725718605853) (lf 114852675792889672658288700)) (node (lf 2885984291) (lf 516155) (lf 123709622460577) (lf 3293455)) (node (lf 129204361732267) (lf 58829979607107) (lf 131407546245291) (lf 3473749))) (node (node (node (lf 117108257235091) (lf 1376296) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 119311307415701) (lf 9445818464107210014928)) (node (lf 10805813397) (lf 104466155389082) (lf 121510733455517) (lf 2105473)) (node (lf 10773348923201055662114) (lf 96718788228421268019740704) (lf 1876069) (lf 3375401)) (node (lf 3288703013) (lf 7315497035) (lf 68727060930661) (lf 3408225))) (node (node (node (lf 188435) (lf 131953475846196) (lf 188435) (lf 188435)) (lf 103366442524820) (lf 6510288981) (lf 13651140117477859147826)) (node (lf 10805829787) (lf 95507501207548606221221916) (lf 1826911) (lf 141304224555201)) (node (lf 1368103) (lf 5033730115) (lf 129757741613220) (lf 3359031)) (node (lf 1433647) (lf 15906611405) (lf 139104127639725) (lf 3457387))))) (node (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 5302214727) (lf 139104396091565)) (node (node (lf 10604445847) (lf 119859250413626) (lf 10604445847) (lf 10604445847)) (lf 3422871575) (lf 123709622493337) (lf 7852564533)) (node (lf 12819095707) (lf 139101174472891) (lf 6510338079) (lf 1157563658807279808)) (node (lf 335911) (lf 97322144410151951708749891) (lf 7449894951) (lf 3522871))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 62128917192781) (lf 7449960495)) (node (node (lf 10404368998033204142098) (lf 1835104) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953443865) (lf 122060556427418) (lf 8389615675)) (node (lf 123708011454623) (lf 9298023808194401632412) (lf 106390194929471083827036192) (lf 3227913)) (node (lf 8560081976655523119240) (lf 1026937276964839618) (lf 131957033566376) (lf 3342661))) (node (node (node (lf 84672462880915) (lf 1245208) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 6107586627) (lf 132507192107217)) (node (node (lf 6241361947) (lf 125359358771296) (lf 6241361947) (lf 6241361947)) (lf 94905178124558541550665754) (lf 68725987057693) (lf 139104127525053)) (node (lf 11476967587) (lf 106115691405487) (lf 9445746397715736690848) (lf 3408153)) (node (lf 129204361715875) (lf 120410282221763) (lf 1071986469458493610) (lf 3473751))) (node (node (node (lf 117108525703317) (lf 128654135607336) (lf 117108525703317) (lf 117108525703317)) (lf 3959840787) (lf 120960574849172) (lf 9445818463007429755056)) (node (lf 14832607389) (lf 33539064504349) (lf 123709890928797) (lf 8657969217)) (node (lf 125905692565667) (lf 106115557171377) (lf 107598678076773038304280612) (lf 3195179)) (node (lf 11879686315) (lf 7315497029) (lf 68726792429613) (lf 3391845)))) (node (node (node (node (lf 17716936713) (lf 3359091) (lf 17716936713) (lf 17716936713)) (lf 7449468967) (lf 100949364644900102929465414) (lf 9298240007368016167084)) (node (node (lf 84628054252196339615170568) (lf 131953878499386) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1396149973103722518) (lf 1794139) (lf 2105529)) (node (lf 14966841503) (lf 139100906021037) (lf 778319) (lf 3219847)) (node (lf 11275657378) (lf 1613893) (lf 1612345847780524070) (lf 3522875))) (node (node (node (lf 1695903) (lf 3539325) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 132506252353743) (lf 132507192090799)) (node (node (lf 120407060603027) (lf 2064508) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 1810525) (lf 8255266907)) (node (lf 123708011454617) (lf 4362592315) (lf 123710025212065) (lf 3260685)) (node (lf 1400875) (lf 647239) (lf 61030076801067) (lf 3490127))) (node (node (node (lf 46732801122323) (lf 125354526933016) (lf 46732801122323) (lf 46732801122323)) (lf 1080961229026328744) (lf 46734814781461) (lf 132507057856721)) (node (node (lf 4093878293) (lf 128658162139236) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 105181121531399715726917660) (lf 139104060407996)) (node (lf 29139809902627) (lf 105565935485086) (lf 6778806339) (lf 3277083)) (node (lf 1053937981860438178) (lf 129207314800843) (lf 62129722712165) (lf 3391835))) (node (node (node (lf 954848893111279762) (lf 105565196386356) (lf 954848893111279762) (lf 954848893111279762)) (lf 93091568025198314593337364) (lf 6376022039) (lf 958515)) (node (lf 2214846487) (lf 35738221977645) (lf 139103053717661) (lf 70926889394241)) (node (lf 125906229469349) (lf 9445602264933595545776) (lf 130307766132901) (lf 3211569)) (node (lf 11879686309) (lf 14832738507) (lf 139104396091627) (lf 3539301)))) (node (node (node (node (lf 368669) (lf 3506547) (lf 368669) (lf 368669)) (lf 12819243183) (lf 14966972619) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 119859653066816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825639465) (lf 104576584825608357357961290) (lf 17248887001)) (node (lf 53330676293661) (lf 139101174472885) (lf 123160269275294) (lf 3326211)) (node (lf 26940786663461) (lf 1459221259950268482) (lf 7584161893) (lf 3375425))) (node (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681343016) (lf 131956429430988) (lf 131407344681134)) (node (node (lf 120409073868947) (lf 128657088397396) (lf 120409073868947) (lf 120409073868947)) (lf 12953526441) (lf 53332555816989) (lf 68726792364093)) (node (lf 1008911880453062808) (lf 532543) (lf 141302345490593) (lf 3211535)) (node (lf 10994736874783114616866) (lf 50032947060803) (lf 109412288176133265261412394) (lf 3375445))) (node (node (node (lf 10182836931263069331474) (lf 98967321215016) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 434227) (lf 102762974726248130400632852) (lf 141303419314385)) (node (node (lf 10537361557) (lf 138554169589866) (lf 10537361557) (lf 10537361557)) (lf 104466222637210) (lf 123709890977949) (lf 14093889000143992897598)) (node (lf 55528894308389) (lf 35738222010417) (lf 811043) (lf 3178789)) (node (lf 3288703019) (lf 5436448843) (lf 59930565189709) (lf 3342685))) (node (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (lf 101716973625493) (lf 1540279456575832086) (lf 811091)) (node (lf 6375596059) (lf 68723839311901) (lf 9298167940976811278492) (lf 17249050817)) (node (lf 1026919682362613922) (lf 9445602263833815416992) (lf 129757943210148) (lf 3473717)) (node (lf 15906218149) (lf 15906513101) (lf 130307900350669) (lf 3457383)))) (node (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 16040845519) (lf 7584211023)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 3825541145) (lf 121510733373595) (lf 140753059381432)) (node (lf 106113677910173) (lf 139100905971869) (lf 53332689952801) (lf 3514795)) (node (lf 128104447402121) (lf 125908377247941) (lf 16175145189) (lf 3547567))) (node (node (node (lf 5570256915) (lf 92369177608216) (lf 5570256915) (lf 5570256915)) (lf 106114751783081) (lf 5704933395) (lf 111225898279995991998988336)) (node (node (lf 1286173) (lf 125358956118106) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 53332555767885) (lf 114852675792889672121417788)) (node (lf 3422871587) (lf 4228341807) (lf 9445746397716005191888) (lf 3178773)) (node (lf 102815948431523) (lf 12175256455500821782594) (lf 130307900137643) (lf 3490133))) (node (node (node (lf 99516339626131) (lf 116559507521576) (lf 99516339626131) (lf 99516339626131)) (lf 483379) (lf 121510330671253) (lf 9445818464107210014896)) (node (lf 12684894365) (lf 1548349) (lf 139103053766861) (lf 8658067569)) (node (lf 95119098552483) (lf 106115691421881) (lf 59930162520133) (lf 3408169)) (node (lf 4094042157) (lf 5436448837) (lf 62129722662957) (lf 3440993))) (node (node (node (lf 253975) (lf 138550545711156) (lf 253975) (lf 253975)) (lf 101167217803412) (lf 5973385241) (lf 8389566565)) (node (lf 10805829783) (lf 95509714830349899919622172) (lf 6510338139) (lf 17248952545)) (node (lf 2751782947) (lf 6644342851) (lf 7449944135) (lf 3408183)) (node (lf 3288719403) (lf 8707854109071898132676) (lf 139104396091621) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p1473396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16744f84a7184be0cf41634a6f803e00743084a6d89b61b341a6c4a7094607e406c892300450d2e1a6802d0695032e41487df098e1af4065852294d70d1428886d4947319d433c8a390da529a643188cb111208d4198835894cf13bc276802294cb13a4275802294c7007c010832094c311f44f64a5f84fe09ec071806e94bb2234171889c94b70fdc2194a598dde28c252bc29b04be0cbc1444811902219f252ac6890d0e22d24a9c15712a6267a529c0d909551cd640f873492a7254c1364a5187160f52527c58b132e1592526c0e3130927d633e89f508e5292e12c826c9493026c04e80410111291e12b8910948b1a8c2ea86b894871a844f04a418d421ae251fc5970ac91eee40e87ba8fd320743f44a39947220e251ec33704ae28c414a8a3a942f1a842ee897f142e1ae251dc8290f020a2a3c3c79f0f0d28e63fb858a946f1aa43694a3588e6162c3e3c7f70f8d28ce4fc86d094630bcc34186bc901720344054a2f87a61722516c3310da5289e2e78a26945701ec14e87c1066e27dc1454a2985be1b2a513c54d0acd289633c828894470a2c48e82888e731ce4015497992f2148a3f0c7e30fc1288635185d10d71257e00480b712bd286e08c87c11436148a50fc2df0d79287635382e90d791d863538760943726643ed4a198c3a1b4250bc93f104520c641888059066201250ac6350b85284e034809c9423269435e4a0f934a1b42506c8250fb9282e12b826c9413027c24c4a0580922812503c063050128161c78464933f1a1c0ab893a8efb267c3be49e98d5227a2501c1970c7928060c3858c8e33061c33e858d0e3220424ffc6e7066e26744fec28913f720dc3c0c81d0f0127e641b87f5903a1fd24fbc7c90fc61e124fac7c3104e20424f9c68913a11f0603d84748e471edc03d87230f8211d24f5c9eb04dd27c611a863c93df0b7c13649ed887211524f5c9990ee127a630d86d093431ba44d049e78872115a4f2c4d50d99257e1ea84ac8f3b0cc44af47218e421e724f1c6250b15278628186d093bf10e4260845713021b0246fc8df0fd12776312858c93b7110c38549d9865e0a2a4ebc5d50d751c36410870c8e571cac01549d584ae0a2a4e9c05104dd25ae029896a8e531ca400d49d1887223de02984568f530cb416a470b8e1623da0dac05304dd06c60d881b50932125c05080a3077a0ee447946d78dce0cc436b43a7903e1ea2192c38b07da0e9a191c325003a0c8a4b2c6fb139e1efc3028964939f1b3436584ef1309273635086bd10461c8c41888e8930f10c44c347bf86361efa4e5c3f707e615d24e3c9c7139313a430486c8938f259c36486cb09d61efa4e2c3fd004613ac30949c387f20e824dfc9bd0c12182c4df49c1937a181c30289bf9212008c18d86cc937b1b243658319121126ee2cc885c9213138448449b988321044332497581c20ff44ba49b7844606aa4dac6ab133926ce10c865c936307dc01149af8b9a15d24d6c33d12f526ae0fa802293530cdc36949a78d7226964a88822934715d436184609343140c4ce499f90661f924cec3370da9266e4a284728f8b20743e2499990661f024cbc93f0fc9265618f831d132910162018404932b18140114993860209ea4c8c2e9058d1ee63dc88270fb9263e31486d0931b1804011498b862e1b323b1c7210ec526264a887e4930f180433349858c0a25d24c1c8df0ee9260646f87ba92ff18742a5858a92fb152c2c7497b8a061b524bcc9510fb5242e11080328f23242c4184405880a1b4217fc79105fd1dce413877292ef254436947e7904e1f9a4bac6070045164e312859292e71df441987968e93207c3a449718daa103436947378056029c39b874b90421d2a4b7c30d05ad25b61cf802292d710e422c476185c61af238ec71d0ec125a633e87711066203a4b3c60b0045259627686c8904b209c412496392a21dc24b0c8ef0ee11c6638c87f292bf140436a495d89a2129a3bdc7210ef5256e15b824b03551efe18c80228e3f1c7c3df495984e2255e3df87e30ef1255641387b892a71fac3bb4951906620c24a7c4b50d79253616287898e461e224a5c5f50d9525261d78473081a162a4a3c6db128b1f1440e883692871d3c3b5c8030ed5250612c82e904d924fe41987f0927b0fe4011493b8a96159a49cc3130045248e1f789228e37095c41888370e461c6c3b887970f0209bc1ad808d051524de3d4881f0f4524d62bd857707f6180c01149338af615dc1fd83a09263072c2e5492f8a9a173c2d9492d8a9a17542d8492b844a00ca494c68305e61b8c35d492787e207b4011492587e212aa491c3f10d91248605a8032923b01fc03e891c923f1e0c3fbc80d0fed24760c4818b11c7238c002491b8092115a48cc2d7122f043c2534915816e129a489c41700651fae38e87ea922301ec145490f830e0a22486c7c112171c8c3db48f18afa15d42d1817282b300140ac88f09213137c0114907862223b2482c311061e008a481c5c50b9624060fc88ff87e2008a47ec221029523ee1e580228e571cdc387c01b0e1e1caa47cc6190b1923de384800491eb0f442e448f3800a23c600d8709103e1ca2477c8330ef923b62fe85fb004523ae18082d691d30cf436948e78bba239617986ba91c700ac38688210e6d238639b802a91bf1c6c41448dd8716170a46dc0d70045) (q (ReplayFast.packedGroup 6 0x1ab42208b3511260cc4170897b106e20d441e87750e7a1e2c39082c5058e050405080a316a61a7c149835904de07fc0eb80590e861dac2a981b696a7167c456885d16a308d41508358966b2cec59a4b4f85721a7a161cb1105852d3614b890e85871ab416188a4969709bc1638add06b6030401c80ed014e01643a0874c968f0cf414542c384b2112c22082c3168e216c19882e112f620dc41a883d0eea1f1439e878b0e4211cc16282c715ba0e0c0a080a101461c2c39f805916930a541374b479666219c59dc55316752d1641a86d08587110412c844b05860cc415082e112f620dc41a883d0eea1f1439e878b0e42292c137847308ea0b1c56e814f006e0e0c0508b3685870b0c2a98b3511250b0e2208259089627d43e6873b0eaa1f0c3ee88350ee21ebc23a86d50da20b0c0a686251686187446a8b33113d2d0e2ff8b418b3e15da3a9c75311512cfe1a0833f0e551d4e58888a50ea621c259ec6ad15e52cee3e6883515112ce641b825f0e792c8605188f28ea711043568b20858703e419f86d108161cbc39a87430ea62ce424c852301420b0a59cc259096e12cc39482e504e6292c01b82a500b12cde02c870b0e7d2cd659988aa85870b0c08d82a514952cce59184ef09da2cc647687bf0d952cbe3f08473165b1e8c2904b2b846a205a594c397000a1e9a3d1c38308ae115402783df0f452c9e12c87cc964b03bc01e80c101492c8e36486cd063623b23d1c3970f46155c3854b2184b2152c58fcaf3163b1f3441a4b1b92460e341fd83f90d912c6638b8752962f12fc1c98454962b10ec25885210a461014397875302360304064849908ae1eec3e849638662207c4b186d4903f0b8440f4b138d5a1aac4434b118a06142445e4b0f84be0a22586c32f05c60d62585c1cb13192c26035831504f904ce0818132960f087c111814a960b2b142e14b038062105c2e5881b03992c0635386a31119106e20d841707192bfe086808693bb154c4ee4afd919212d44604af795e62bda57dc10901712be62a585d50ac92bde4ce888095eb15342b24ae795ce23542ea88d095e70cf436a4af1883e18d4577c02d0a2d2bb6086808895d718644644ae985360a7441f4ae78ba217744674adf80f6212a40aca43102a2b7c35c4ae588ca039423048e789b2239a56fc6bb05d221dc25a887494871a943538886942f093c0f981e70b89277e1c5839912e920ce003883293af1a9c50e86b90bba21e24e3c01f017125fe238828c92eb170c40d86149033051c40c495382ae2502473c49b09ba206c011483380c6209e13f827d03ea05d2410c3d10796126c1d18460902b205444386a50d71207e12c82a102ae09b240ec3d10719206e2e181ed0b9520660f48172902f097c197829b030e0a244b98358902b222425a888690271bec4ba48118dbe285a407c59912a5203623e89de90071bf44e347e38dda239a3ecc6e114851f4e2cb897e8f9f1a8c4eb479584262b7a00dc795003500163ca80048e8b1e543a2402b8fb200aa38ac7d90e291cbe401872e8e2f200c38b471390061c4a388c81b0e211d6640d87588e83206c3a0472790361c9a3d5c8210f551d9e41087668ecb207c3b2473d903a1cf23e6c82710211f2641387ce8f17209c3c5473b90661cea3cfc8330f99050e3cf81428f1f1e7c3c7440f8fc6103a3d7c7e30fa51e863f187c8870f20341c3467d903219f23aac8170cf91cf6409867c8e77203c33e4733902a19f2207c7af081d0e1e3d0838682871d540a1402b8e7a00aa397c73b0055006e399801a8e5b1cb400d47178e5e006a002c71700091c5638a80048e271c4c00247118e2200120d8c6b10361285e2cb8a168e370a6438d49538d0e254a527c54b149d277e34089de93831bec4e048e78cfe239a028c68300a12afe3418abe8daf1ab436b49d78cfe275a4d6c6ad1359164e2a9859294eb165c53a4a1d8d0628724cfc599133d2506341894091d31ab447449298d4224a2496c6a312592a6e37b8a9a95c70ab44c94a8585522a12528c3ed14a12b860b0816b039d1c262a585550aae00140ae8709103e1d5a56fc1e704a12b7608c82a306b52b6e1e784a295b3004c0d581ad028a064a4bac30712ea0dda56bc5ef0d952b5620f84130cc92b4e32f84150ccd1ff640687fc95a316fc2554775903a1dd2567c50911611fee41387fa959b03541b84acb8376089a564c5f70b860fb42ba4ac782120b5a4bac6cb12ea1b32562c5f10be6008a561c1c305a91cd639a802a958307b40e74abf898e0bec35e4abd868a141c36a405180a20bec1374abb81a209ba398c01b0fb21cc255cc509088211ca55bc6a3156b174435d4ab3896a22c2558c53d0ccd2abe32f83f70cc92ab60818374955720943e14aa981c2008a553c12d06e52a9635086ba9547152c45a470d8e1a00123d2c81b0f492a860e482d4953f0b7c16a4a9d8cf61f0254dc3070d952a6602180d700e52a5e0a482d4952b20c431e4a938d4a12d435c4a9180f62122547c9450f812a360f482d4951706242ab858c951318943684a8783960b52542c16f13252a0e16f836e95030c041b84a7f81fa03540994a7d824e02d40884805802606b23f8c8050fe129ee22088b094f318f435d8825100d263616e82d501b2240a307c6031319183630680210c1d29de351892e94eb152c30e858c94e7) (ReplayFast.packedGroup 6 0x12dc5df40ef8a461484077811b084e2c625e1c33115bb0b8456e4bc18d5a0a845a54bbf814212625dec10909550e0e1c184729777035c021806c977309641708add058e1e2c3cc4abb84b22aea5dbc5f50d9d2aee1738aba976b0fa43874bb38ece06da4e9c25905ce274a5d8c1af0b892ebe17586bb03b60b125d6c341067e2382051c0a310e12d1e12f8b46974f0cc41718b9182320d6a228c55b0e15028e22880a30d422e9c14b8b90956713045594b9188a2028c3508b91174f218c430833d17492e46453845101461a8419e8ba717222e940764bab943a2ea625a88a4974f0964174833d174a22c42608a1d10461e244a882c50da61b544b8820b0a0e2e525d2c4b50a0228745abc9a50da9253608d87350ea103d607a803d014d1f562a585990ad1114622888a68e9b09641748a1d0d760fa44a68527018e0344163826f0eea1e32293c4cd0e2e1f52228c45101460cf4293885c8e6f00940db45278d420a5c293462784e600e402c45279146123c12c82e90e6e03b441488230eea1e244a8826f058e1b5401c8507014e1d343a0850500b103b639b825905d2287435d84af098a253431386d5106e20d441d87750f161f84525826f058e0b140a7804908c611ec387873116b61ecc3b68025004e03b40db85d10a4d189e313873784b20ba439b45278856149a39bcabf1052208c3ba878916ad014655f898300a11416282850704b20ba4313882910461dd43c4895104de0b1c16286d300961cda313c5050a0e09641748a1d0d7613144a6870f0e6223843ff86270da620dc41a87750f162d6c163462784b20ba4313820b0c460b142f4878d0eea254a4a6c25912992e8e2448846974316b40db4b9f87d610ca5ceca4b16ce2e6e0a788f297270e742304b5b84b22d9c137871700721d3c053445181461a8419e8b9310c62d6c14b825905d2144436a8837106a1dd43e288250f1609bc50e82c7089a114407a847496b7218c2478b9b052e0964174862b16b61b4a5cdc863091e0a5c5cc45af84b220a441187750e7a1e2416382c5028216bc0db801702a6029c0278272973309641748b9512e22d6e41b88350eea20943c58b5b16ce287416384c9171a2e5e3a48728972b0964174872f0e6a1d3c5ca8a1d0d7613242658729129b2d9c0ed894d0ee12e5612c882910461dd43c48b8d058d2e4e2608a1d1723208c4a8897a971f01541394b8d84b22d6c137804f014d2e2e21f804f08ad2e263fb87329337143c4cd898e96ef14145bb40a3814621c25c3c54d10f52e164c286ca9707187443e4b8190f6186c43e4b7f895e0b7c3664b6d95a610ca5a1c6cd0d96182c4844a698aa2153c38649598a062d82051c0a3057e2db4466895914a622ca4acc6ad10c6123c15f8b7f11320cc417082a1023a207c52588c7029a2564369883d0e422d0c534495992b215dc2fa85ff16f91d2e31288c8823b0a8417083310d5a09643b887790ee61e244a8871f0f320b1c16286d30daa0d6c1ac80f70416103406082310e6a23843a887290e960474053805308fe11144f383e508b12dfe3568259137e231c0ab89c1137a2cc446585cd119216742a685670fca10e439d4b7d95d6232a21ec43d087e1c325b6c6ad16d906063938181001e066a5bdc2c716f3027c253420f840a083c0cc4b77880a14825bac29710b92db65b6885c96d726144768b6a9287029c4a181b696e70afc57b4b719136167c5b7c61d113d2db628181d696d7227430d889e96d30cc44494b6785ca054c525476b8e9a1d3c3b581b70e222d9621e85590e792d8e0e085c496c310e423a4b5f85c204541ad4b5d88721cf25adc25905ce2d6602a826e96af09bc06182c696ab1d2c3b381b7059200e40534b4b907a1c8441a878b106e1dd412c833105c22d2a39bc20b0e6d0d36366834d0d912cc659184df09c22cc2536c8ed0d95294e26d86cd0d9207e45368a530bea182401180d901c612ac2338b53882e294259acb35058d294e26d86cd0d9207e45368a5301c6008c49184ab00862bea529c1f909b6119c1fd83a300460e2c5294b358f1e20f24acc59f0c3a232a227c2710cee113c2b448f780a62564241c48311ed112659787cd08921c42277c6cb0d9a13bc47645eb8bd6006c4004a058fce1dcc2b48a0504e12cbe2ac8447888e1f32596c57b0aea07dc0b949cb939610ca579c23506b11d4e0c389dc874f0f04161c3a70e51028e3568b110ea6157405182c311762314466887f09620964579874588fa10e441b883b0f761f14597873c87731f8429042c38aba2c4435682c3165a2cd443d887310ee21d421c847d09622bcc41b883510761eec3e287c90fc2115c22a847308ea125c24c8523006e0dec1dc80a1011a0e5c02b87450f4d2cd65968b110d5a2cd412c88b1118210e459d4b3584b22cb458886ad08822cec4554b2d8bea1b24365857507f2039c27942c3962a0b0c4384b15914e11f445142c3858622923edc9450da10b0e453844104b2167c2ae82c30fb611ca161c7c30f42255441d86d50da20cc430e82c31172014c25884568fb7110445188ad09621874368883710761eec39e87e116590b0e3d0899910761f6c36a86d106820cfc30e8b151171028e3a980a3115d07fe390883c83af2bcc19e8297030e075a051c0a310e1075e4fd8b0e8147229c58882c308f6120445282590896))) (q (q (ReplayFast.packedGroup 6 0x1d32224c2e90d5a0964224833d0daa20dc41a88250f16287435d82eb058a0b1c2f085d1052e1dd44a0814f018e1e04398876d036e081c587450d88521902224c2e90d5a096428d833d0daa20dc41a88250f16287435d8baf058a0b1c14b80c707d21cc43ff872d0eea0ba412c8953128209bc2f4814f007216b4388844916ca149a25ec50d0a160ba43568259143a0bac24884bb097a0b1c387878f11c220f419f476b85d21ab412c8b9916b62cd419f446f85d21ab412c878912a20b1c19f897101ee2e521e0c78f105d028e051885c83af1c7c3aa41b5854606d20bfc0150135047621c885e81471ab412c862703ae05fc08e88d911420cc417082a10145047627e82bf0dea04741e084d50d921b3453181f90642036406f84a90a8a104421a43c18d5a0964288850f0a12225c19882e105421e743cd87990f2e1dd43c58951149609bc5b382c7067e1b4c0a780c30ed5047612c851b113e0b84237848b090a214c45c83c10a120472237c6f509fa0afc2378509118511be26a85430d921b3406f843d83f20c820bfc17f115d060e268846282ff22b414b8703087a1ab412c85110a1e142419e8a69106e1dd43c0828b161e11bc03e818302fe1cf43d5855911c51eae3d5894302ae0b7c5254a69867a142428785110d5a096419f88e90c361eac0ab894305be292c3b888ef05162384237807d14d21cea4a1c94313ca23023d5c943119d10f614b870304b22bcc41b87810d5a144428785090f560cf41458b0f08de01f40c1817f0e7210f439e4af38e0614243d5861b11d1289e27586cc941b150c2a484130869280e0f589029307055c51349678e06250a0ebc6ad03ad250e59184eb1285028e051879c92c71fac399419b82ae066a19fc6ad067e188c369494d8c12259a3d5c7ab137e23024a1cb2314da0c6453248158aa61f323dac01b0f691eae4a5831b10051e7e2e7856481471e6c3cc87970eea1e2c4a88b6714960b1c05182c48f3b0b84579445980a61162153c2a7174d1d9e26382ed0d790bae17587378bc61aea046c7c50f762d8404689e68e5f29d42ee8a031275189e00b887086bb0a9c08c835c8bbf177c31e4621871616be1f683a28a4b2eec233450586622e4221ec5590e210d0626d8462828305045d0422b8eea09ba00bc017114d028e4b886d3029e03dc105805191c2186c5d9401790ba08ac17486ad04b2028c00b833d174a0144380843d09822874411878912a20b1c36a89710da603dc1a0443d8d5a2e9444a82a1169625ea1a0c25910461e24162820b058e20a43ba802b0e5e23843b6874f0b5e10fc21e80a7029e2e3a028c0510a060ba435682590daa20dc41a8775104a1e2c50e8abf0d760b1c1628baf098a130455985cd035e1cb445c87410ba2177445b88b511ea17241e582a5029a189a152c3a10af901463568ba500a20d0436a4051854a096402882e9106e20d43ba88250f160f044a08b67143a1aec16382c51172053c26285d10e622d6c3b6873687830a940da43858c8222b21c1c98304dd03064a68522802f08ac00b850301810d063568259054a0144280850481831ab45b48ba50daa20d441280c08193110c23940178a0608ac0648017106a20945d540178f3a1ab436886210daa0cfc1a089e9045603241c1835305d2096440a8829104620b43ba87890f3e1f845d488a5175a1d9c3d58385002e25321c2c525084e110439e8497070a0f0240ac6ad057e287455f8815098a178c59f479d81461c04456438385d21ab412c82a500a22cf441b88350eea1f14412826f143a012c2628b9d0902110c1c1873c8a0f2874506852081db01242578462819308ac59e8835104a1ab4247833d01830a5c0764017802e096406480c104e60b240a781b6845721740518b2f115e1ab412c86f70de608ac283889306620b84150823506b21e6c3cc87970eea1e2c4a8826f14962d9c16386d50da625c4061814f01ee1404311876b8c362d5447045078d5a096445c88c3113e1e74280843b09620cc4170883512c61e2c3e488d1058a06c424b81af11aa0ed42fa85c88457123c2838837106a20f43c5872104562f24449422b8eea1ab412c88b9113e0cc417082a116be0d641378a4b058e0b145b3822b0072053c3b58b8c8a0f123c356825916d62dcc283889306620b8415082350da60d64311861b0f361e643ba878b16ce09bc52582c7058a00e4061814f12852dce3568b7296d71ab444f833112f52cbe5b58b2f115d274e15289d316ce1c3a597c44b01461bdc3798bb9178e20dc41a883d0eea1c845978bc517930cc45a8c2e116a12cbe3c586ad04b2230c44f833105c20a841ad835904de292c16382c516ce045c1158039029e016439f87650e162cbc0db4bc78d5a2f1c1988b110da92f1e5e280a28f3b1ab4461879d113d2f0619886d49773028c37b8bb9107a1c845e1889297730a9437986f7178e1ab412c86d50da625c42808507112e230c1708bc31772188c3cd872f0eea1d3c4e9826f0096029a5b5c8af1792123c22586ad01461bdc5b586d31782224a5b5c4db01461bdc247844b0d5a09645e5897b106e2f043ba884509120a5c231804900ce09bc5b582df0d9d2f2e05186f71126136c247844b0d5a2f045dc86d5013e13f42534bc9814622bc5e3c331178b1bdc4494bbd977a128a5dfc5ed0ae92c6640c85c8896f) (ReplayFast.packedGroup 6 0x17bc3644c578f8a20dc4d049df873a277a62ac0070171314e34082f706f7132c35e422f845e0dea628c29d0d02014c179825712c23122626c6811899313e41b86d0989b20dc41a87bb104a1154625c6b9071e26ba206c6a705c61aea201c403081a18ea624c3371221311e1e884a2988b254447786d50cea2442621c1e106b1310605b82da987717542b34075812601d23dac7b5085517762ee8c3b0ac9046608c8978987f02dc2554c3d93f21b4a61dc7eb10561ae25c4c25f171130e63e6877f122130de2208b1d17d530d60348462986717dc1cd85c3083a0e32618c30d05a930be2e785b092ff19ec4bf45af91ba16ba616c753111930ae07289c3001201ba614c1cb0b91308613f827b01c63082613c27b184b0c241858022984709fc13d85770af6038c1fd8c2183f2008a47ec5bb03ee23f44c64c1f85b612842e442ed8d721af42f082ed0e51307616b82dd01ce07ac01149f388fe27ca60dc3fd01ce008a275cc1909d629944c2830f0d95306636686c90622261260bc8ed063e1b3260ac4670ae60a02501c0e71406299a102c6d312e203c410288e0982710fc13087109823006c40085e8981f018c03580ba96bf2d7c25347b988fa1a2402a8c0d0f72279a5d9c2570d0e2eca25fc257052a0a22213c427097e0e42606c1170986148a605c0e300d9302642b887d10de21b443b8817846a1bc440b437b84661caa064c37b0191301e1fd83a2980b1aac28486d098070fb41e9425183e20942600c31d14cd2ffe2ee893a97fb07a40e64bfb81ba0dca5fcc0db01752fde13e8281056205d219dc51106761b621c8c5030a4105661c9839102b12fd6098854497e711dc2048474841f0614107858c97e3169434f46478a1227a2118c6470a890556118815503312fbe287898e97db1104284847497d71aac28486d497d3110427f847497cf13044f64be5894603ce20f85c281e303c407986d497c71a0c11a82f314f12f8635386ba827f04fc09d826c887f098c21f87cc91e700dc4794bdf861a0a025eec1cf153d2056351881497b711fc3e04bd98d0212e435286bc83bb10ec25c845682a70bbc0a9826c83730bbc13681dd06b1050e0a182ef03712f5e37784c114392f56112834e97a70bcc19b8257052a20dc41e81978eea1e04390826d0512065c5e74bd18dc61a8425c850916ae15425e7c2f30dc60d625e6c257052a0cd403f828a9737054c5cd4b598d120bc45ac4bcb81fe02224e8c3910e211c8e21d868908fe2744284872297931af416f8bb8978f1a0c1c186ba8e6f0be439b4079868a01e41454bb98a021aac36a8499065a027c16b4bb38a9627d24b0c96104dd142e245850a8f5709fc1af82808f3b0df41df479388761eaa17ec7170f260bf22cec59d0f392eae15c80948f57014c3d547198c32154c38c4ba98432093a1f0c3df07c227b25d3c23f044d2e8637e86cc97330cdc1444a2d8d5a28b22afc8250d7225543e6855f08a915463508a308a9f153c2a8870a972b1a8430e8a789723151434b854093d71a2421c847f00a627ac3e04b8f88fe28aa5c6c393072223ca5b5c73b10452d9e23e84390f8224342414b658226148a5afc41709552d6e2fc85f700452d561598b4b80d209f259ac01f003a184a472c68311c91f1e23b87c70b1d2cbe1d683af11c52bce18e831f004524f636586c9063a0c7c49e4a698d961b242bb80e7135528ee18783111475293e3c3867c9477299c01183fb0d91260e52984db0d9a1b24187831107f6008a22cc43908fe11624bbc6170cbd258e16b82dd03d60caa4abc2d703d60b724a1c2e3165523e616b82db043a2b02418c16f0aed204619b8257147624a23f8c59d0a9a186c2b28a730fce201a3cec6870a9a258c4c1476f830613445dd84a7104212aa397c6e70dae20c4539451d820604c21cac3d9072910a64b18564880b17e42fb827b04fe08de0718022841b0fbc011415982a20562101c67f05f2179c35d42018aa2096c3e640fb8dbe1a842ee867f0a96165c30e82010da61b4407d8203041a162c52788110fe61fd41f287e7104a202449d86bb0c76034c0f18729080a1cd2106c6df0c3a1a8410086d304061b442cb854b0bba19fc11b8809100e1fa4412893b0aca1ae435d83e501a6078c10642378d421b7c30e82010da21024369820301f6165c2a585dd0cfe18ec39a87b1046e15943f5882b0d720f8428e8428846f10241ef85030851080630e85970a961b7c35085dd0cfe20dc41a88390fd21fd4412880b1276159453a872f0d721aec31e81e302760f9410080d30e1e1cc43b7875b046e24a40ad420d8e1e1e72101c61d0b2e1b7c2ee820d040629d43f8863c8f571a2417484b904de255c22b479d881203ec470479985160834146425d80960974137478f88c61194073896c8ed72c2449c474d8aa623e2285c12f013912f639d877104e111be2188548889310ec24c433f8492198a013c02710b9028e09e81d9036d009e0518627089222b419e802680a325dc4114027852e009a014c0c70a4d009e19f82e90d5a09640138051067e11bc3b8802888df287425c846e80530cfc50e84cb099212e4288876a804f1ab401380290a162e6219fc2e90d5a096428d878f097a014641488230eea1e244a8894116ce0b14163833f0da6053c07b8050897b1ab425e874c8f1f1ab42858971134a)) (q (ReplayFast.packedGroup 6 0xf2c5824d018b8a17c45628cb9984a32e2082c10b020a0b7267fc221069d011608280450111289e00f80210651200e37e8a27100511be382846e863b0c7430386ca99fb2d7c52884aa99f7136c5a186c90bea253406c80e319f32d7c2558a5108cd33de5828ac50b5d33d601188fb0cb12c861fc88fa814302845904be38ba22f8a1e0c2e918e60f0416340a58e521d240524cf38d9a0c6c4a6406d88ca2b940364cf1895e1182677c4350a9133b610b86629257107c087892a99d7199432e81f304991d663ac872c8e4b0f442ef40118e4a0042674c761058e339e2578b7899cb008c1cf846099c707bc1274cbf890e304c2314c0182e230842be4bcf8a2a32fa554c3fd0dee2aa41b980e100462ed60f682d495530ff40f9802301b60b5a49cc2b706de0dc41228aa88cb3019413e464d8cb219340fd48fb862a24e2102c4a7094602c447d40d18dc61a8419b85870aaa03420f0c2f30dc61a843cd8829106e2f3c1ad89291462078410280cd17692b0e3c0873d0aaa288a4cac30f158514762a4851d0a7d1abe35886af110d23ce4e78995027f1b2c60086c881a30bcc341829504ae1b4c41b8835107a1dd43c088250e420a241458a3111ca06e4137813f01a20fa44794ce1862e09ec365898b03ee0ff4308435d8de20d72519c62514662772599c6f716650d7611a835c99bf058413d4cdd8d9a26543644969903e1a1c2a58968838f071c01946578cae150a66dc2db020e02ea182c3050606008a66cc30f14cd13ae37c84ea99af14244524c4383ca310a66ac1bf05a9334e33f868310f1334620f8032999f18b43178032929f123c521894e85fb079417e4bf985b60b540838bf8999b0b5416b81c3199702c40114c6389ba13640114c3b81be2d2a1aac06906a92b1e2a68c3a8fdf07d40bc476b95e61b2c0fb82808ec705bc418857b07f63082322c337113d163e34180268817150c2a383f508690d565a5827f0ed607d40738326850707e40fb82828463191411842ff8d021b84631408381b6322a020c0410105083e0878ac683bf0cdc19e88a115c6224207cc297030e16642a5868702ae15a43f287ef127e23bc3b1877b18c2163c144828d041e06641368271081603e40ef8355019e1cd417f4c1389c6139c01146758cea304a664c6d913f23182633c61d18ce29d2663c4d9095533163738a2b866e1b62339c6750ce6140c5154cc38d421aac4624cc18d4223622efc5c90b86087c0e642338466177a60bc4df09c22bcc5364abd982e1b22470c6f716611c3e41b87df0a061a843ec86e109821a0455e8bef0c56148406586bd148223841f081e50e1d2fc615b870117e132fe1e5802309ae02ac2534c8b820a322a329c5430ca6150265ec5d110f532ee25c8a40997302c416d4cb78c4a21ea65ac10b008d1ed6260850308fa10e43508837106a20ec3dd87c5104a1f844f689e708e6290435e83910726033c1d785e70f692e7e2088b9e99670cf412f8290996302040064caf886a14fa507c6a1141e2902656c6a1148232ae4d2899c9953197c0f3824c994f14d40968ac50cc5329651689a50819328e3e688350db532863518a0f1489327e01a870a993b0f441e580b1016e008c47e800c9937144c0194c99881a325e4d28bc0992b18943fc4c9384be21b2648c3ef07a9276614a89d8991f2dac35c4c0990de21b41718c08991b007427d4c8b808a02e263fc59711592ace4428053108528fe2a58a3e8c33165c4344335956622cc25c88bc86670c9425684a301b60fe427d414381c60caa015c29504ae11f421c85970a962ecc33e87330f9a31241d783ad0ef61fdc3e1832f06660cd45b08739005601f448e87110eda31840a88619028609b2624c43908fa27d433e83af075a1e1c511496192c22442619c22300651e8e33b87a28e33166c38c47f18b9e1fc25d2c6e11749005e134801697ff0a7462449eb84ae27aa523c6e518fd18ce14c8a468c63165c5ff44f58c6200c431944f189e2007c27a47a38cd61e8a502c6871409304e33c8c128abf1a142af45dd8cfe17725f1c6ed17c52e5636f8b948fe31b9c3f8408d88fe0232013c269004d2ebe3538bae91ef1a2447b4ba58d4e2e9259dc6a916750f0e1e18c328f2709643c94811852a2042153c6e9054d2d9e3448b6693d70a644f545058dd2141257cc67f15f130be2a68c2e97831ab45e047378d061cda5ffc67f17fd054e15081528ecf1a9c3b342eb8d4e0baa100c68704012f0e3748bc289071a2424144b78d6612da581c41f1605278e2a989e298e71a9c6394a458cfe29125c5c625146d077634081dc8aa31b8c2a84a718d122e2a40fc687103d0e563568a7083b70df41ca414183b605025fec14717f9322618386cc990f001c0b48a5e94170a545054c85866e061c25f4bd38d062f4a641c59f0e02199a640c81905a931fe28189e898fb1a844d04c7b8dc2290263cc5850fb131de35382e9178d31d6029829904dd31ce34182e90d7531c619b84be98df1c045a74c6d828e05d2635c30d0d9d31a612b828c98cf27e436c4c6594221b4a631c4c114812aae2818439098211cc5558a4098c3152c2c6495988fa256262fc67f0baa15343e7856705be053413d47f985360cdc2a58599030e16343fc87f70f0e20e45cc86750da5317641b87c516c1316e3488460936b1ba428089b498b3) (ReplayFast.packedGroup 6 0xd846d786cf061e0c4401183ed073636ee61f800c9b5f16846a083611b5e0e746c68cfc9b5f16846a0857106c236ec6d7832d071e16542cf85a3002a36fc61f8d37069e2b8c6e180331b9612ac28984fd15da2a6468a8d5b1b1622bc41b87b70d261a443fa80991b7a373e4518d0917cd372e48a8da9094536ee018821d042e294461f84ab001a0b3c058839b1b75364e0198417187d0d861a58d930d920d843674d939b5e364c6e54dcd890a35426e5c6b1069636bc6a0857106a200c4528859f0b4612ac58087ab1b8936b66e18d150c4e36b44484dc991ae1d4c4354dc78d7a130445b8ab5117137166e18dc5115a1b7c44888d7117621ac43f82591afd37166e186b11b01370e6e188bb0d1221fa6e1c6830d0221ca6c0cd8104ae009c4468d0d10b21c644474d8190fa21b443d88731b02215a1e0c259078130b661688589b832244013887e9b7f0fb41c583a09b7b232c4648d8910c536ee0fd80229b7321c401388829b6f17444554db580be011a6d9c9f913c536c644685d1111d36be0178a511aad36b64388da78b1e220a6a1cb8b113935062d08d411ada369c67e80b7059e02c43678da90946350c1a38c9b1b5713f41c785950a2e003420f84130732008c345833f115e169c6968d9782d634a26a1cd411b4e168467e80b71b52128c27e82cf0d9e02c416982bf1ada0cb41c7834f042e00341cc802303f6350c2d3816b1a2634426a1c14d1a6e16542d2817716aa36ac4578d430dc620dc6cb4dab9a2e1b546b088370fd21e046a18569114221543378bfe9b530e2c0064da79a8235b46c9c3511b26369c2428463160233f26d3cd6d1b4b0d446d1c0310a2d36863138d9999a636626cfc8d710fe215431286331b3b27ec36d4d9b84b21e244c84d9991a61a1c43f4d978db63656312889c9b2700c452884a29b23189446b4ae79152224c5738d170cfe15943f5882b081a220a157c2af04f9363e1f984329b0b18842514d41864a36146a086cf059e12aa6c5c9510daa361e35488aa9a83361c1928d57065a0e3c2ca8d371a82362c27e80330a2634543a54d8d816e00326c5c325094535062d08d851b0e34dc15f83251aae35d4196838f0b2a16941d480330042128c289841f02ea13f43458663049a2b8c6a08d249b13061c3a64d879b0a0afc192832d044a0d1c10b84ab09460b3c3678d75071e342c27e8d871a2616542d38d171a6e344436a8d29106e05343f48d430f3d361e34586629b0b0c946ab89c7064a12aa4c4c8d311ae15344c44d838dc2229a6aac6ad0d522232580c0431aa91bc646c88a10de22332358cb0111221ac446b4d8184be35fe21c87189afb22bc6bdc6df1159345668a88d90dca23323a5cd171a161b5441b88350fd220943cf8ae70e951e7e46988d70f3e23626bccae70d75271e1d283a90012271a6bac3f3075135ae1f986629a77007c01083268b4316846b680331ad635c46ac8d3a9ae315c46b34d3b9ad616846b6803319fa0b3c3678a51094613f415f8347042e0894005832d071e35c468886dd1ade344e68988d90dce2282688cd171a6e165469d85a51aea234c46b88d910fe1b542e786871a2135de3f485649aeb2b9c66986d5106e20d43f488250aca1aec6b9c89b05e621e269dcd371a4a1b546b088370fd234ea6b8c00b0d1635bc66f85a69adf198c1f983a29ad716846b68033043a242c6b5857102951bae37588ac9adb043c08384a69ad73564016800b000e0e8c00f80b919f935a634385689ac72b9c6b188d2958f19fc5634d67844235960e2814a8fe313f46858d651a26234c46b886b11b21fc44504d138dbe344a6b2cd371a2e358436a88370fd215945738d6391ae173c46c4d6190ca233c5c589f90ea5357e45b8895116a22e442f861b0ff1357635086ad1121356e36a86d30c3a347a6acc225043a1712685cd0b11a61a1445d4d57821e041c2524d5581ae02e22d0c02f0b42354e01883509aa3167c2d18d4f915e345443886831a4d353669d86e1118d352e37088769a9328cc46b4d4784b226426a2c439117134f60c388629a4f189c4414d0d887222123a5c5650d72343445a45a18062349c5af82d30e9615c42d08d188e972d7c16786cf1a4e002c196838f0b2a0e8c01083ed07e630a425184fd0a2634f40a68d37115e1d2c6a1cd170fd222a433f85689a7b128c20f851309fa30a42d28b5f059e1b3c15f832d0b2a34f45718d250d42350669f874b906e1b5436d86e10e9534fe3f48d3b115134f62d28031065a165412686630dba1a6413d8d370daa20dc3f488a9115e34ee68b8cd31a7315a457c887b02ae219a69bc6a10d52235a69ac2ab169534ce31288ce9a4f00c45af82d31a4e34c62b88d2f8b463462693cb5f059e1b3c1c78d2709fa105c61485950b4e22bc6968cdf8562337a696cd1715ce1a8445686df143220dc3f48cd31a5715944544d29856209ea693c00b09460f141d14d2591a621ac43f80f984ae03e2691c5031199348607d8d0e9a3f140c4654d1d9466235268dc07b108d34660c8814a9313236446b88d3117623342e786850aca26245234d178a96154c4674d158dbe1b844654d138dc6227a688c9890ac9343e28188c69a1b130446346eb8dda1bac44c4d0b8cfe1a0445a4d099a12212424088b29a1311f423f884c9a0f02c407182da9a0b0ff42e14d038046)))) (q (q (q (ReplayFast.packedGroup 6 0x168c2cf85711c7237146df8571055a344413f4e398d62168c2cf8d131a7638e46e18d809c73344414046f18fea22ac6c4885c8dd71bac3784817902e228271bc8d90982232a71ac4c1115d38ce140827b056601ba64bcc970ec138c635086bc9c5f1d844d28a2c9c5b18745164e2b8d421af46ef886d0aa2220252bc18714ad38a635e8ddf111221b452c88809c4f377c707886c9c4b1ac44578a5d8d7a1ae452e85d1111e1d8444f49f98d5a2f045b786d0925737244fc892a8b5f22242d78898854f223446b88c9113a219c15388509c47196c1ba4b6996d2220a710c4871869387e46b88c917ce22da1c2c6d50c4a0e12703cb3d1c0e223270ec88f004e21f270dc88d004e21ea65eccbd10f9386644888890982221270bce030da1381e4f4888e93c3278451688910fb222225f2c067197d2d8e1e78be4837b06f4164c23b03f5071e0e382c881e70f3c0794abb96c62c02293cabb0a4d35066df83a11a82170c2e48e05003e001c703802f0c693856709851516c6129a709c3cf0a26128a164c5c518663782104c7c110a106de16482c7041206da708c0ab0045383e1798880959b03645664bfb81c62fea706ce050065056e3ac815a9c17062c03e8b2e9c130cbc44a4e078172071c20f84a89b7338141e58dcf0b8a06f46dc4e058b86087c2e44e038c3a2cf44474e01837a00340c6814a92d722ec43f896b10a92d8e016863516c537f6059800c9b0b08fc1b74b759b0a33f45ba84629937145464d4dcf838e17126dec1c10b912d8e05580b316c6008a4f0c8991aba27826dcc0231b5701840064d1189462dd42554b6396c60032649c25719252f2e464838512f52dd60848b0095b70cf44484833813a20cc5e580989257224446b862511d10d2e1a5888a8c9b18841d183f9094516be3128a2c870b2234198889c86c3055c43f434b865e226a169c38f0b2a0cb41b083f906962dd41c5838919a22b6c2d78571073a167c2d184f50c9a00744958033069e2a6c18184fb1a6e144c256842105a6108c0fd82291afa0e125d5c6df115d0e161c28b578c3a2d5a1c2c6d31072202c1c24b578c4a2352495c4af065a0d1c6fe82df059e309418784ad1b8634dc68984fd115e2d5c35e464d802a0024257832d1212008c69b80b101ca038426b84ad1baa345427e8dc30daa20dc41a87bb0fea20946de8dc91bda296444980891756373a2d7c34b16ea334456d83890716002c004836107f212bc1c7892b09a2137422f84db18c6193421b85af00660d3c18184f51b5610822d7cd371a2a358c19685950b4e34440b58d990b5e22ba688c347057e0cb46ea8dfd1a220b3c27e84ac8c9b0d2c5ba83611256318c22f84d119a22b6c00585a51b720d3c181864d02ee374e156827c8c9b0d844958c6306962dd46688adb07160e242688db9069e0c0c26d84dd001600246d5864c9b731a2c6dc4d718a2610825bac34b06c20fe46ff8b751ba615c4152852918c52dd61b083f91bfe0d2c1968dd30ae2168c15284d108be136c6318adb1baa34dc68a8d71069e0c0c700849f10e20b6c0df8d5b001a20dc023878100ee095c5ba828a9c030cb42d184db18c60d3c18184d11a2a34dc21b84af076222bc43886831c0213f424e82db037e003402380771ab6362c41b88230f02095c14888ab030e28844344e0189ea37626b8c34b06c20fe46e98571054a13446b84dff8b3e0e8a6fec21d042e07ea6fdc5d1113d193625682d3059e07ec32d864c99a30e2c2e48d5911ba0b4c256810f19a1378e0e185c88c9b19340fd8ced0c96376621080329baf140c4644dd1869e2b6e0878ada9ae300c40168d710a2e257c0064db98062363c67647ab90fe18cc42a45299ab2070c2e285c906bf0f3c31a434b86c20fe46ec857106be3564294859f0b460a94268845f09b634541a587ab1b4b220c6f486268a53002c6e885289813126c2e1841f0c691686604887e8a5300241e885a086bf37642b8836107f20cb46eb84fd021e378c1ce8d550b3e168c00a8da50a26135c29784d50a5200cc011821d042e07ec6fd8db906460d7c4568a490dbe367a6fdc8fb069526fe37b89be9bf337e446586e7113137e637286e9113d37de45188830c4e37d634488709bdf135c0114db19bde36c435c4dd786c2375c6f14db99b8636e26f9c8a31be31a044574def943a37b643e8a2110f537ae07280e70501378e6ec857106c2378c268845f09b60d2c3d58d509bd322bc6f3c68310e1354e0178d529bcb01ec4214de393860d826f0c14b0019205e17088169bbf0ba4171886e9bbb011c0064dd986c224ac2688dd91b4b043c6d24ced844a33b22eec8af115a17744544ddb9bb6233437488a09bb71b8c3708898867f1c0419f48179122233445088d9102e21aa6ecc3611ba6375e004838b0b41374e1b083f9074516862d084ac95b700bc0838a51095924ae1b083f9075116be68b86b91052208c3f489510aca34cc36945a181b6041c05c43618b420d8456d85af1ab224ac1ce8d6d1b5e364c006492b9ba60d846df892a9bab30941404dd395b60d842d08c471b5f2454006492b9256170a56dc5a11ada0d846ac8daf1ab22b6a6e8c10f1b5f2c0c0194adb95b600ca6a0cdbf1b5e0e822d7cd4106c235b46c28033083e16bc2e14d4186c208942d78d409b5f00842ef4d41844a170a1b0c5a11a82) (ReplayFast.packedGroup 6 0x228c3f28999050a34c623f8846989f342c68b88a91a721f9439d893f8872228a407c6ff127e0afc005838f0732008c565823d026238840bb8d2503f61b8c16f889b113a216c43785d5052e095c40745698dc6224a1b0c1bf0a2a144c01986ff071612ac058893f05a638142cf85a509fa002c1c785950cb614d462783a9004205d41b082d505be358445588df115d0a161428b6086c3342c69b8d170dfe090c57186630c2e1b4441b87e91a7e22a41b08568989f0afc69b86ff071e0e64011823d0376198c30b8acb026238846928d3f189d2b2e18282d48cb70e2c25580b10a2a144c01986ff0b3e196c6ba86910a91196e37f85a5001612141cc85490046063c32d86491595195e32b85409a5f25441c2c3850da13466439815710bd27a636a8b0713d21912164c1bb059106760dd819d03f53356019824d199524fe109893e9997104c20f8662960f267444e493f8376087c6b58022838f2ef45b18e0c837f34b40e386dd0d9224fc48a84a319962c1c6e58a510c4206fc0188d30960f34b41f68dff05a6344c0068303150d24fe0e386dd0d9235f4696838f0266071c36e86c91cae2d4c61f800d095602c45de82d30b2a167c2d28dff00420fcc0bd893f05aa2c1c195493f857e071401985131a4a35343f2893f13bb1b844648d3d13b9071e69681c719aa346425184a71b96332c52882d103ea00c4697864c9a3337146968cd5038e2d4c255813305be396416884fd071e165468c8e5d1cbf36643cfcd371a2e2d5c3688837106a1fa44128d790f3d397627e85950ae2052c0be8e4a9cb727ac4284d499a6e3522725cd371a3a286472588aa9a33071c696813319aa39645a984ab05a202c45de859f0b4a37fc01083f3065605ec583cb070062346272ac5d511552c1e3808b0699ab071c696813305a61b3c72a8dcb19aa332a72acb53177a13f41c785951caa396416a81c50066144c6908d419a6e16542d18b571a821b4272ccb531b75395627e82bf071e16542cf85a51a4a34dc69f88370da236be31288aa838f34b46d78e55122a128c2538205016a07d41e781c69cab36bc69682d31caa395c188830f00460fb46dd4e579b5e0b4c6968e551b7618841698d2d0266394c6df83ed09420b7418281c30d22258c071878e9b5f34b41698a871b5e395c1698d2d1c7e128416b4e5785a634b4543859f1a5a18846dd4e55985212840ef4e5389560b442e44e51831a089a727cb570da1332e25184a707da332a71bc33711392a564f4861b152935de0df814a833b0674113436186c221aa395c7370e5535be71b88b8951b0bcc55a41df83960b72099cd2d05a6077c09983f908be318c540cc25151a3752099c69103be118c031800d071e34b40ef8c6b1c9e394461a82d308c6193427e8621185235dc0358133074600845de85170062107c5404d6191360cdc6b04a818b4a1a2c3498d6f150209326bbcd371a2e16546b18d1516ae1b446bb88ae9ca3077c242818300c601ac1698e211a5a393c31083a30c9a2ef41f98513001a00cc0e282d506021a2c28e4e4f8ae20e7c3498c269a6b0c0469a41df9386077a049c281012609ea0efc1df0749237e57c88df0f9d2c1e0198d65160e08543314e4d90be225464a88b6864b02d428a84a483bf34b41698325187e15c42cf82a5003e077c7194de18d02228a0efc2df15c630fc6358e4909560b446f981df02fa37820efc59516ae34dc68988ab1c9628dc32281df156a20a43a6c7f50e99392e41b87f513b935966b280329c9330a40064e478b86381431a432587da0c94612857105aa0b5c6ea80b711b606fc6d44dcd8cfe22a2577c03115dd0a9e6ed82a7179727843128bca9a5b37340de862107460fe47234d21915e22b46908d2c9c8f1a447224d77915220dc33f8d769c8b34442314e4191a6236443588a11c7b18743fc4cfb8d26205c0fa827c854f24ac41b883d0fd21fd43908c2d054e2be467d4e1581f622b26e6c1bd074933ee19e8d60837b06f46e6868b19f537360de89c31b8b1a2c3644d4f91062d5c4748d41906e1bc637888ac837b15c46a081bd08be205c6a74db99926224446c886b10fe2b6c0c3861d11d20a5c4fe4da58b1e21f442b8841030e187414f833d13fa23a26a7c4d11aa12f8e3588d15115e2d5c4f08837106a1e043fa8825185a297419e866f1c79205e349827e837b35041cf85a30b3e15c46e28817037a373471d8462837b06f42428d4e837b118c6be81bc9577280442b41bd9b4a2d8c55d84a709fa012421a87031c2a15240968023006636e40de861705be22bc64986a10da220dc3ba88710d06163c137829710b1205e6e28d41073e168c2cf85710b2a344c40b86b112562f8c2c78ddf10fa215c595886e9c77344467e8a51005e2c025f1c859111e21b4440888d0c3a2f8a40bcd131c76121472045a18b42205c34186269c87215c52b886e9c772d8c2318d13086a1a2c71d8e418b42220c2c788169c772d8c70a854901ba04c402e81c7838e00326e2cd41073e15c46e282ad11f609ea6e2cd410b3e371471f8bbd1c7538fe7028b63142937162b8859f1a820e7c6e28a51005e38ea71ec911108d38ee67e8b010d22118a6e2c3cf086a1a44345869308c630d413d806b15760c9c28e84a703d62bc42e24d418b3e15c415289c31a82371271cc33d110537163588dbf1386)) (q (ReplayFast.packedGroup 6 0x370c3258305059200cc21084230a761fb44568229115e1b7c4038b570c81201e40389bd904a28844554817984a38ca325cdc3095e22bc6898d370c961e7e411895111262d5c4d4464b8d7a1ae46f6864b05e637ea3a6c18710bd192e43d8551113917762178d70854f05ac13f413382ee067409984d1054e262426d84dd095e0e3c2ca864b1a5a00241c584ad017200bc7238d171a6e1772325c19d07f204cc26882a709b6318c22f82d3071e165454088171a4104ce0ce84d1054e262426d8c6302ee0fe425782d30b2a15c41ce84371a5a04cc3cf84f51a6e255c05b849f016a0ec445788710c961084341800d0376359416a817d05be392c35e8d1f10521d34455464b89ea0ec46ec42a782ee06741fc859f1bfe00242d280150c42134426d8c6308be137422d84af05a60e3c2ca84ad0c9634dc4de8c8b017200bc01680fd1b1e18dc04b833f054d26f615f89bd1bb62a046b08d251a7e271c4148503148a23224dec70104920c141b9836f057229fa325c59f0c4205dc256819d07f216946ff84d109b6318c22f84af05a6237447a8e051bc6185c316864b03d607a401980fd0fda0a046ed8d991a9a1a8471489a513c1205e631879f9bc6127c4ab4177833a0fe440b83a902ee06741fc881711be262416985710b461e7c15249899a2a07546fc479f80161b7424d84d509ae144c2978c9b1a26008c72384f50f3d237e2cf83a8902f067426884db18c605dc36e849b05a6376c68a8aef0492332c6c78517067e040c31b837303d61722378c8b910fa1a2470e452d90d2061c68e42d9860a0b6211fc81710e105de0ce83f9047e136c0bb83a884a72954439868510f1075637b89bc82ef067411f84d512121bc40058aef09b605dc1fc85710b46302429681d5137e094c0fd8af31bed205e34488a28a5b067411f8909093a0b4c4ab423f833a0fe411f852d07511fb61b9869906d914b6296819d18c608fc0bb84fd095e2bc43f688af11562d5c65088a88de3067424e82d30de11fb60ce849b11ba171c0e18d2c8a5b08fc0ce83f909a20ea211fc177033a126c27e85a30a5a2bc42e1823e8de3255c696452d8b4605dc0ce849b09fa0fe425782d309a2135c28985150a5a14bc1d080231c8e00cc0058d3709ea393c41a88250de21e7c6f98e248f3f08ec1b9818f03d6089a378c5a31ad505de0ce859f07f20ea426884db18c6117c6ff800b0b4a127427e82d3071e165457786f1183a075467d8d3902ee3664313824903f6353416f88de8de306742cf83f90752134426d8c6308be16946ff88f5038607a440b87ec8cb720dc32bc781037f220c42e8a57112506760df838b1b8a067425142c1891230d2142c4850cad09563588dc711921ac452e8ab51add06760ce8285037e0e2c0e382d3058200c401685170de20b041c58255005a196a1b0cd171a550956160838b001600241cd8031086a168c1b084f509562bec00e81d304aa063c113436186c212aa3a5c2ad04f50d863818afb06c2035434e85488de30b0401680310a2e0e742428b7485831ac427e838f0b2a326c68a86f115ce26246858b571c9e22b43cf888311561d2c41a82c10ff629dc4544ae78b4608fe68a823e8de3326c1c58009073a34541c7859509562dd457d86970d3a2b3457388ae833b0a140ce8d150de12eae26088a68de306740df838b177a0a140e382d31b460e2c25580b109fa002c1c785950de2350468583a90f3e00845ee46f1871e16541ce8399004634842d38c251b2d08fe69b8e4f106e1654378419d837e0e2c25580b1177a0a1427e82d30a2600cc0ce86dd1a2633543f88e0d056e08fc1ba836f025e0b7c4388bab150538367068d12950722e44f588528fe30c041568e1e833b06fc1c58bbd0a2600cc0e382d31a6e12ac058828509fa0e3c2ca8a83033a1fc42d18d631a16345c72788371a571fa469547f187162ef42898033095602c41c785951ad61fc46b08e4101f619126b5c00b073613d40c780230376089c31ec1f105a908e66db863c833b0e3c2ca839d0732008c2d3823909ea067416f8c251cbd2a0e27e838f0b2a1c0c66a8d6b1a16383415b823f15061e7a70fc2d504260dba706c5a71ad715c41cd82c9860a0b240114cd587322b2c0dd8022850b06fc1c582850b3e002466a8691037e0e2c0e382850b3e2dd26a6c627112134e635888af1a7e20dc1c24cd58752007c57d84aa91bf223446f888a8fdb36646934361959a2bea142c2850de61b22142c2850fda376c2d2859f037e002c1b083a9004205d457187ed050a0e3c15f8d831a491fb62cf8361075200840df838b177a0a143f685a50a2e00c43458cd48fdb0a142cf81bf0716071c1b085a500160ea40108175071e16545718d37057e13f46928b151a16345c69f88370da234cc69c87ed0e3e189470f4361837e0e2c25580b10732008c5de81c7050a0b4c1c783611bb60afc2d2859f09fa165428b89c7184a1a2c16a81e71995271e69b8d251a7e20dc407c6d10c4a2c1a1b0c0230e020c14124869306dd0a1637f86c9037e0a141c585150b3e0d8432dc9c709550d862428e44850b06fc1c585150a2600cc70282d30b4a167c005838f0b2a12ac05883610cb6203c1d4802102ea0a14627c569115d0a1629a82bf1a6e1bfc27e8243025e2b8c33186171a16345c6928d3f106e1b6c62788a91a72) (ReplayFast.packedGroup 6 0x2924759c087008d2e2e6d98b8b141d3ac631a8e809d5f0f2c26984a292bb25744574ea7850a169a6b4c8b910be250c44a495d850a20ce70a88a8850b0a14457445380d20acc2448832850b114c1428d8308a60a142d2859f10ba229c4418da112ba211c19e818700f60a7c4d689fb051d25760348489186a33ec63144539aba167c6858ea708a61b8c449859f1152220c2a585a51c463ab2229c59f1152220c2cf85a512ba3a9c6ae8d0b08a6152c45181bf087239f43bf44539106152c57c85a50b2a3abc42e88a31cae21c43f288230ee209641748157143a09cc2298d689c471bfc2d28015057204bc245809b0a8e29240858e229d5f152c37f8015055a23ec7558ead908e2174451807b0872097c0c38a4f19653aae097848b0136292408583709d4f360c7534ea991262e2c6d98c969d4f3a94441859f1a1618e445388a31b661ed459e4ea58b3e22a24aec95d115d3a163f3882518bd25762ca859f12ba22a4358848f01a7229c6d986e101a525762d2859f0b2a3a84142c4d112ba12141428e8508c53a8e19e88849d43345c3588d0b1713217445588a3110610e45c487529d3f189445b4e9d8cfa1e1c0df4e9b8c12137c36440838946020c2564e99853e0a3273ac0551ce921a644f8a5710d13a5e44e8a5710cd3a560178009079a02e42564e93976e129c6d8c1f501b2008a6cdc32f122135c66b883cb0b85339e2a588789757366c411499184b220943c58db119ce264220ec41d08322eaa748c807094d2f3e4038bcf09453a3e0f488f49d033a042e24e8d879e25d2745c3af12070eb448e4327920607ac1934e899a8a39f2682c3cb1a090f0635383c09d0f0ff425140fd81fa00ca742c0fd16013a0e442874d161d34b63538d2c9d032ff42be4e7f958a192a5d8c2e30d4e20943c5840d058a17345d84e7d84be1f3273dc07f165d395e45188710872395a5f0cddf17c1071e1e881c6948b00745224e7981de2d8273bc1c31cda23d40064e75809e0562739c4db0d9a1b241868af307f60fc4738cd1108cd15962a58564927723b42708907920e1b322b2c93b02b21592737c439168939b60e18c409cd72424361824506dd052610d814903252d163568b45164f1ab45934def80ce060a568c0b115a232e2154c2a9062e37bc48445af8a0616ba60bcc17157939a663184609ccf03ec46544cf80361f5c2674e2d91b2228471688909ccb037406f827c9cc722e407d88ba9cc329343644c298be230a272fc175028e368a72ec6f913c9373e6e78033001a07246204dd78c9e375c4c2444f84ae1aa42a58157052e1d4c22787f29cb3087416b4e5784b21cea321c3c50c860ffa653c2430c5e329a321c6430841392e02489e69c8306ec16a4cf989b6273c62c86c9130a293406c8cf89c4b0c141a38372889f1f9c3b9844f0f99387e4558a898d522a226d9c503114d034e45586250da2034c6d94e1d90da2f044374e0d860a33326ffc24b05521c1447d836e95f310c457c4d7f8be635fa6fdc3fb0c2537be0b5827a9b9f192c6e780328e4b002c3924dcf8c5e373a0afc15f038207ea15ac2b5025e0dda6ecc8070409375e06f854498530f2c6144dc581ca008a65ac9c7196a00ca6d1ccb9079617226c7c3d10c9624ac0bb4d8b816212b265cccb900452b1e2188ac69aff0c2412381c302d607ea3d8c629075e162a215cc6304090f8e6128ccc81e3148c29080f10e6a1ec4215839307c615926b8caf30d9d2cfe4c78b3f0da92be62f88133158d179e2f382f5154906160c2862b18c12b1e2f883cb09a60ffa1bdc2fb06f51f3e0f48c6c85870e4c2f2856481a71aa436888350ff6209441b87e919422b1c57c87cf125a0f940f180d3080e0b0c3ce4d6f81fa35ae06a81309a9f095c3e64c01804230026a6c06308cd35066a0817112122eda6a0c1f50bea05a457983cb0bbd34fe28a84a693c71ff441c456f96f2351a204c3d11542311c25680db16b510162b784048807100c20488090fea278a69ccc2d18c61492522c06b148934b61748259058934ae2688e208adb15b40994d219a3a330435088a10c3a331268ec6d50da218743224cd586062ed2646c835104a22bc645c89311ca21c2616cc63094d2f765c588ae97570e340064b8b9756228a5bac25710e10c3e1878908923f061c3a98257123e2e6257dc9511b162e2c6eb4ae785ba089c4904ab598d605c44844aa187a20e342e1841d1c8d29de61481cb02960f3c2e282230c6929764d386d2948b318c23349e1894e128c05883c70045271e05b891512ae0b5c2568c63100e039c1f784fa85570aac67a492b8c5e07242e248df9ab22a82403c4d31bdd192e1e7862d0b850b4e0fa8c628593008464641bd85ae0b6c10e81ce833b07d41954177806602d42564133826606741fc83a9033a0b4c26a8133059206f40bb84e1071612b41fc88df0b46002405c802f1312391c2ca8d4e85a706741fc817702660b240de838b11be168c00484af05a6165425680db0172008c27d802f01fa391c325870308161a741b881f106e9192e6aa8d131256192c6f98a5c8c972d5c41488230fea25444498a2d185915c6348868b0815024e57980928593167c2b8813302ee06741fc82d3054a36fc0048389095a036c05a80231bc6205c164830f0d162d0a320c8b310c635fc46442c981b613d4257859509f6))) (q (q (ReplayFast.packedGroup 6 0x16a4340855d17ce0e3c2ba8b5b017e1e2426086a70d0221c472b825914e215542ab8713000a1c543a787a70eda0e5c00c83df036e141c07b80a68dd72c54069889309821a043b088290f761e045f3838f0af605bc0df42558dd6377c3538c930d02095421c88290e7a154c4554e978f021cf42a98e969d8705a44994ead9b7e38567028bfd0b912d3e23e8b4e9b371a845a7c4c1087231344d64b0d904625445d549d98aa61cf20ffc8b3112a21cc4248331178607fc4bd49d385862132041c083115d274612f829513b10b26381848b169d020e04188a881eb1e0412f83950e7a0b1407a8141031632ca041c0831c290b0e12f829d1b35020e68580830526228c4e882ad056e0ae44548c931106152c35389bb087234c439d87cd108e1f943b887c30fe60b241618949175a21744e9887093a3220c4548d0b0106152c35388a30872274415982bb19263a724e8c6a713a12ac633386650be618da4e8c84705260cf412f82c98872152c61c40839106020c0698d0b05921fbe37f869f0916004c29e88a90d4e152c7564629849606ac0d681450fde05e41bb81f7156114f612581ab035a05140c982230442199429e8374859315a4454808301a6228c37f869f091611ec68589d10592129c25785390c522c3414e8892961b224c3b08e2f105e185c390866504522c32314c6a70c5221124e8c54b0d4e1bfc34f848b19263b0c437884108722742761cec31d930a5414c88449d87377c2a586a7108e014c1378e570ee100a65d78029058d250e4a188ca925b22d449688b696bb2d7441b4e67919a399c463408381060a0a731ce63116936c639e81e093b307843c089d8845708ac0f049d184be1f343bf8bfe8c5310e42a587611c5e325c41486290c5614443dd873d0e721154132826713a134ee21c8bc117bb2c9c41a4bcb97ba3b0a164cecb04fa09fc69d8db08107020c1644bab9bb62f2a041c8a701060fac2538bdd013e22bc35086e110e2220c19e8bab14390fae38080d3055a1a7c25384a3091a3b2447d83cb07e20fac1e2865d0cce086431b4ecb8086035c0374ec984fa0244580810706e1246e33d891b04f93b1e59784728107020c38082c899eb21fc67a886e9d873b0c4424ec58dc222ba041c08305913b0e45d889519eb140c64b4c95918e218c44c8c9511910b264418ddb1a163aa445740839a16020c67a82ad056e0b24734c8c7116621dc43188c90b32113a67ac0d319ea092c636c31518da13ea18ac3fd062933d60418ec11d41020e069808304960adc1f78c6d81ce03841bb43ef958a13ec18ac3f50ccd020e04188a7059322bc164888b0dc23a2a164c6e11b41020e06982ad01061a7a07ec31501ca09f2041c47b055a0b242578015091a33d400f85f107de341473f85df1c0a172425680830c2e001c07e8c6d1c66025416f80491a1633c473488a69d8326ec4544e6993ce1edc4a887d9115d33c645d888511661b844e640d381a633c452984db0d2e118c253846101ae04cc4768e3a94e721e442b8a7310dd37de26f890915e607dc3654cf181a633c46fb86f509aa2794364894d1c0303642534df781a633c46ebc9bf0b3e37e42d18df70d162d0a2d7cd551bf222ac32b88370b5e27a25a1cb431d362bca678c0d319e2380437a84d513ca1b246eb81f91cba298c19086110953036406f84a90a8a0f3c21a4e5d93ca13543df89230945242e1bb8d530202242a700ccf101a6165472e85a5115a22a4598cb311cd136ce700861d1b6621c2598ce010c721bdc598887116ae36ce4518db31cdf1b944534db38a96220c6d98e6e9d7f18e44458879118e295437280269cbb034c2d386f31d7e397426a8dd70d913afe06985a7138233c4753cea71d7b222c43c889b118e295437480169d4f3a2c74ac8a70dd2224a745cd271c031a1c342887299e3034c2ca8e871c0233c4154c6b105523a2a743c6f509aa27943648af307e23a1a745c8a91cd337e473442a98dee0aa44c54e69910638f630e854b162a23a441b87c50fea228c2c5858d1b663a2c5b04e0181a61ac44564da78d621bdc670c2ad19c133c606986b10b4d33264458859111222344408503046a173c54a4be3918e218c71e88988e5f1874281872e823b219408e86ad0c3a28b42a58b389713343c356825f030e27fe14d89fe92bb226c42d8b6f067a140c0c38cc88d631bcc18e890919b91366313886c81a7034c45742858e06122c09782b9081600bc52440d3850a034c4ae8871115a1b7c2d18da6881308840c943998c3a23621afc61d11a10c9e381836e854f0ff430a4283906622ba069cb8901a615b475c85a3050a1654204828305261a7415682b319e22f8a141c0d30ada2e243488c011cd1034e7538b89050a165414186b10c1a04cc75c848f1152034c457428385620a1415386210c9a04cc25183990c2a117c14142a785620a145228e95054e00340b08cdf0d22118426c8c6311f630847008dbd06be0c9a153cd4d00c60a9c6314e95903a3a541d94ebb80c6003275cc4d11d6f1214230494390c6250c44c4d699ad22212758c8fb1cca0dc25c4c8af1d621ac44ae85a30b2a3784455855317113ad6349868b0d22300440384a3082314fc20883eb08693ac64ae82850813168c00a856d0d261a442048c01080a15f40b485df079e0f2c7588023005a0034732805f015e) (ReplayFast.packedGroup 6 0x1c344568ebf0dca3a2a197c90903aa07cc0fb84df0f7e0adc735890b034907fe1298d171aaa133c6fc8c93065e07fc19e84390f9a20d46ad47678de631643a3c4d50e8d133e00286f3099e13544f286c91c022612047c6f3011d133e00286f301a6133c3a3c4df09c224244c286cb03e213ea386c2531cd113ee5b68666899f1bcc1a6432f910a222468688811086140c5c742e790ee1ba443741b395ba25cc319408f9d3617fc53440838dc222ca008c8ad0b362172002c08301a6001400882ad011e0b240d988fb09a6128c6df83f10ae906ce13d827d02e23b2c748408f915e220c0698083000a023c68a88a303661a04173808b06a618744748837106a20ec3e288250fc20cbc45343eb888a276a1f2c16918450cbe17584c108fa140c3b38e7885cf10e43508d0905ce222444788430a06187454786d085cf342435081b30c3a23a412f88370f8a1e0421c873d0f66213419e807b08ee0b962c4829083671a843d988ca811f034c041800500220ab41f580fd0c1e13ec1fc857480f3096421c8a1d189a20a46ad8bef0f761cf45d68a710aaa155c38640119b86001404180d3091e324c197851b0592004444888bb10fe215423f829900f62b6c5a3879b0efe0b94173895513e625ac1f284ce80230044441887101a60b2404786a11926123c17480790dbe10e439b408f8d4221cc45c8ea310921b7c30e863313f61b4a03cc86910a5004606980f701a60b2464981b3110a3434436888d1086205423f8053053201ec3a3877f0f86023c03c879918d22fcc39a8187002121a619e879a8367034c16481b3192621c417480d305920cf4423879b80a60a644b0425d8c4a205441a8a3683671a8464988731d4622dc74f884905d218cc14c877f0f021dcc3c58815106e09744a08d2d08861b6c09e81b30a1e1444471432f915e020c069832f0d4234543cd88850f6622223cdc083065e34543508dc301a6123c3cd84390f66232c43b87378c3a0cf436988350f16209441b82e9139a132c26487368f6711f421c84c10a06313470187d88f3734546e188b310e622e417489ad0c3a33c441a84af0f162de41ca450d91123434286888c865f020c06980f7065d1c5645988731d46212437089ad13f618ca197cc931b860cbc4448d0d111a1b84286c50316750cbe0698083000a324c3808dc3065e10e428682b90ade092c6c186268adf31b425184a71b7e26e42ba89cb0c1e199456682250c6d14366e1850d0c4e1b846a588c9109a0cf440a877f0c651436380824b056e31b425184a7137229fc52883770aea0364307432f8d4222cc4398ea31d3e1f6437082e9106a27343c584af0add08b61618a5710aa21ac1598762800b001445740f781ee1baa05cc48b065d0016041800501721c5468986a101a608b4440888f0c3a0cdc36988370f021fd45d588590b36061c14d8a25140108b60698083000a02e438a8de11a261a8428d879b113e22545b7843904be23a441b88390f021fd439e880b0aaa155c5d5885b0b36061c659859100fe01f423683af165e1c34626822d0f661324286479b81a6020c00280b90e2a378468986a10f362eac12f833d12ee185c30e8bb10efe21a24bbc2e313211e6e6898bcb0872344c3508b57145a329441b85cd04be20c474b471581a61bfc29388830caf224c6f08bab0d422ba432b83310dc60b8c3cd8829106e0d6420686d3045217344bb452789160acc34f40b98172344c3508dc3000a020c64987150a4e3434440886d066e1e22293c6a1091e377c293889f112a21bc5b78439067a23a44e68837106a132c26488250f161cde39b8c730e521d243b280f48a4f377c64986a10a36034c247852708722c6443e861d165628b46528e2f10ae20dc2e685e10bc612bc265873d0aee311c39485550aae058c64f800c9633123c28d85270872324c35083310f1126465168e2f106a12bc3c58b7a8f130a540f087810e7a034425f45279bbe21cc70488b90c3a273414a81e1194a0fa43ba85e30a4d1c5664986a11b861c54686888110da223419b82950f111c5664980b91a26370c4c8889516de227421c871511d1264605c8dc31a26264443e8b81163221ea4c8cd130d422d5c1988a2d132220d25e5c8b9116e3a7c58cc5d1194927662a28d6b094902e66e180050172020a375c5ed0aea15dc6df8b188173034c05c432f85761a7a05cc6eb13a22a6402280b9065e224a05cc6ff09161a7c15d8015012e04ac092860f017215d40048dbf1386128a4e8c4a7095a201c6df86030ae90cbe14e832e8dd717b407b8eaf0aea15dc1d0881911e90a76764829d10810cbe64986a1065e22144368c5110850cbe6ef86eb065e10e44a182c30efe1dcc40a81b510f5250e42088510f1327640f046eb90e63824424807b13a10016457888301a600143c48ddb01061bac4a18bab85621d8a375c083000a228c6ed86ea8f13220c0698083000a1c4c58a88a30d02095421c825f0f111c4e2f685750aee36fc0b881690bbd09566ed8d9a800b1c4c6e18ddb11062c5404180d3091e228c12a88a71bbe1304715882910461eec00247138106034c58a83df0e26229a3c4c6a11756232438ac81510691c4e6e18ddb098238ac411895110521eec3508be7071e15d42f68baa87bf370c6ed8bcb116503de2f685750aee36fc0b681630bbd00666df8574800b)) (q (ReplayFast.packedGroup 6 0x54524437b8d4e096421c873b0f9a208c41a8a1d06f6080c2648b3e8c530adc3148bf0805309a46e1851b091e00a4627843904b22c64353834d8f9a20d45b942e1913606d4427412384822c5a014c2691b86096444a88bb05c21b8c3568a250662274c5e083e9106a20943c5802880f3001409186790ce213f4134854b0aa60d3428f8079110a2224445888d1122386437087450da2187438a888e80f319c41a6866b0a96154c52382691a2a189c45188a90b4622bc4538b151a2a01e252dc61d115901e62608078948f270413488a90b3e1d9c07b862711ae1b8446447a391ae0ba472d47678e020adc1258ad50a2e043c556434d869a220a38ac59f01ed0f7e5fe85c4869b09a433587151bf2189c2a9854b07be0d342d182a911550d361a688d087bf37e445184fd07bd1c562a9854b0cd619c41348715011e345c75e85a50ecd1c5613488a31bb6189c2d2871501ee2c3444e88d717ae232238acddb1d52234a28fc9bf11c2345a283c54b11510f7e457854b114e19dc335867104d211f42608e290a0e20a43dd87c50f4611ca091c00507be220c45184390d12048c12c871511c2355439e8837115a39bc27e8e4e8247220c13489c10a3e048c38ac8af1b062b42091c2b91382370c38088bb0106189c12585a515aa145c08781228a3f09a44e084fd0e2a09a46e1851f109a233417489ea8a3f096428f885515b61ab414c8c488a3f10e4370851e8e2b1c5445d43df91060f7c6fc800507be228c27e868908722f744fc474793d62dfc5b34417852a282c1378151166d0f7e44188a307be376c4498439011e1a2412c84170b4a1d9c6aa87cd106a2684453441784d23a9a1efc00511461a241ef84fd04d22bbc31385a516321bcc19e8767148e1d1c44987970d921b34170898501b212ac20b863714b61994114829506b12c663448d3b1141023e2cf808e8acb29c42b243df87be220a58bc5a50cbd2b7632f8a5b0cc90f7e35a8ddb15a21ad413483de95a310e428f88a693eb110c1d689f48ddf225437788b295571a2463a4aa9906a28b2261c68900aa130c22b412382460dd2547c61d168903d619e80f48e1f11f43874a479aaa34ba382cd371b3d0bb633f870485d70bac176444f8d12113a519c681148d27263558c368f37095c3cd46a38dda1a8a4b5c6a914651b1e3638a9a884f1b9421345e78dc6179a401c59b1b111ed623e896a88b31a2422c46f98c722d5a18ec6f9063a299466e46fd8dfa200c4e487be8e8b1a243a247058dc21ed22b2c6870ac90bb635382ec8c531c143144a8d95a2008a540c0b71969246e337891a94c700746ec4a478dc22aaa4cdc3af13351e6e344879a946f388c16446a38d462a32512c6e3192d276e21c8b8e8d8f1b1c55449d78b7e32724e9c6e319311dae010876a939b1b8c65648fd839623f233ac66f0ce91ee626187b8884f11f421349b999a6275a0dac689036914de29b8ca68fe30d1c3f845e78cfe179a0c2c59903090dee341837a93231a1458b497780422a024b9c45f1c7525ae3408be692c31a0465d493f84b231da339c4810ce5247e2438dee91c7364c48a48818d4e351a14ec3530539216626d84608f3b0f643ce479988be30aa1c5c38b18051c360fc8c1a8a3f096434484c10d4e2dac50e4115822a147c76344cf867218ac36c44a98a062a22069c5ed0c9500ae01c81b6800b0014267802b0952034a2d7c8a7112621c45e188468953238437a84d51d0e27943648a63095223b2069c4cf000a00ac06982a911c237e445688830a1b22a463f8e3c869b36cc45442a98bea15d47568576812717d46a0857680570aa40698005099e024c37b86f5069a00ac286816f0b5d14362518dbf0af50aa600284cf01261bdc37a834d055222b21a6c00501261bd436e8c93069a221443686890a190d3604986dd099e2d5c47488371926228c6aa84391156154c6fa873c865f34246a288531a3e1f020ffc8d10d0a3a2208cc89505862122015c00501261bd437b86dd099e034c25789090d8a1b0c015811903fe0acc19782a98552165c45442a9855216ba197cb571196223c45c88d11a8a227c46a8d1f0d0a11f45168b3b106e1eec48d41198056024c00286c31212034c08c81ff82e215da08cc02b0126001426786c5121212bc37a86f70dba04646cb879882332d5c68481ff023223a441d87e1106e1fd43e28781065e274c44c432f8872140c4ac839108e610943e0884f0b2e240c63041199a1222cc44a8849116e140c08c8a4683ff232c44f88531a3e0464516402b800a242404986c30dea1bdc36e84cf01a600ac0ff86f116ae0cbc70d8627110221b442c82950b36247a197c32f110a1a24436432f867a23a441b8781065e1a24721432f912a21cc14a8e8283ff05b42bb402b84a635540ff888511162224440886d111e140c01541ff96ae094c68b8c931aaa23a441b893f0e79024e002809309aa3a1c4f286c903f239747008320812700141a6800501a6137c2708093129a29a2049c00509be133c06981ff065e0acc6fb80930d3d0cbe6aa825311c60cbc3868d8112171b9445648e384a6324c68b8d551bf2228c5ab88e316ba23a2471c8ad111631fc59841ff800a137c26781ff1bee2bcc6948da70b5d21a65b486d2902b226c4328b8911a11e666fc888b111e165c66441ff899e001406981ff065e) (ReplayFast.packedGroup 6 0x37e426785030c3a1ee411944cf88fa165c2a584390f8a1fd44a489590fa6240c53a441783fe22b21f0c257066e0a54511430f8d920c3c365433b87a205da154c1df001908ce2a5847d0872165c51a83af0fbe202441b8427099e0cec39a82330e5109463fa878104ae2f3439e8443088a2cbc388858b0c3e1ce20ffc02903fe1bcc60c84df09c224145c241ff8c720944457863904a607fc15488a883ff094c45a854b112a0bcc4598ddb03fe095c63e833705ce1c6c2638837088611143ba841684a321cc43b886f10f2094443f42eb852a1e043e28bcd097e0a2c705847285530aa445342e78d42095c19b82951b610aa63508ddb098203c617687d912f6140c21c847d1336152c12b8bb30e7a1cec2bf83430fbe1f940784115822a148a136ce7504d909561e78d8b1cfd09461768c7c845b0f440e5800c83ff22cc44a88bb18fa26942a84093800a145428982ad0e06167c34f87130a6614c4049824306ea089433240938c6e0d4404941fd800a13f40fe8037067a097c7318d0b0d5a10e40ff85071af605ba0ffc8d30732152c65141fd806e342c1568703000a144c28a88af00661fbc12185950b4a3a8429b8af911f60dda0d4c48b149103d6441887101ea06a437a8b42835306a42a98251000a13f468989f9106e1e040ff84fd1a2627e441b87810aa61ab428988ab055207f411688a083fb0cf427e89f9106a1e2c41288370f8a1e0433c866b175e07f412a42a98b4606fa12ac5570aaa19ac44f825500fa1c2c38882eb0992132c39642558cee11e42c48cb283fb19ac3c588250cf22ebc3b0840d05c6314c5d884c9058a18d40fe859c84a31bfc2cf85270e26195c46b41a98352001427e8d1313f220dc3c081ff1be210e4689816e83ff22ec08c8d690566168c3b141a98dfe167c2938657115d03d6438800509fa228c07a86b109aa1bd455e8d171aaa2d5c21c8715067a2ce436d40f5800a1ab468588a309fa123c21c81a90cf2152c44d88d305c628944e983310dc62f0426484cb106e20d4412878b175e1ca43a4876501e906a64518439000a13f40d48d131a1605ba0d4c8a3000a13f437f84391a1606a42b488a104be276c3e688550efe149c52b85a510d506a621c816f8d5a097c58f411d898225544128c4b0f6903de0b783e500f306b40d48215032500a6014801900f2147c4578019005201e407b851f1a2a154c33586710a0e228c453800515e22bbc456861d11561ecc5c5856d0b9a3a0207bc019005201e443885530a9622a42cf8713115501e64388883006e01e445740938b3e1c04156865d0c023ac4307407991461a043538439114e097c3aa873b0e7a1c7c411870e806f26fc4708da68053220c03c85530a9619e433b866b0ce2001427e801901ee37e401480371152375c0498385106e094474b4037800a2bc46fc866b09fa228c01b8ea9114100de3358df90aa619e419e8037119223345e08bb1106900a6439802919ce21ec6eb82a8806f22bc23e85570aaa152c335867105c6130435e8829105a1eec3e287e10f6a279c5b08521006e0f8459440f7800a13f408e86b1114619ac2a581ff0b3e376c33880f711322d3c45040f78cd6152c0ff859f1bb6154c33c86770ce20b9c418825510c603dc5e04255867a167c6ed847d04aa21ac5e0899b05362b0c41b42e78cd617342f689d311ad07fe469889b118e1304512411d90e600a40478ce680f3220c00c88a305ce001427e850d00f2226446588631a7a1ab412f89fe80f3143400c800511460b9c43880791bf213f408e8dd70126355432d8d1c823b143400c800511460b9c438807915e237e457784fd102a07fc342859712ba047437c872f0b9a30246b846f98df21fe2286c01911460b9c43880790a1a0946158800515de375c0b783e503260694128827a8a1b006400288a305ce37e427e850d03ff1ab468e81ff106901e603c80048e2b1a14454437b8f8227dc161434d92aa20943e68a1f12350b9e00284fd00f21ac404782e704a61ab470e8439106e324c39e407989fa01e207bc9fb14ad01e66ed88af0d4e1a0412f834c8053376c43b887f1b86130467a4019800a01e401488830a26145427e837b0a3e19ac338854b0aa6228c07b8507115e35ec00c40278b460b24541401985d2009c2d182c915061e8c30e86d1106a209435d85cd0032391a07bc2690e2a22a42cf80f70f450dee1bd84d50dea1b242a985070bea22aa2cec7310eda05021bdc4fd0cd6144c134854b0aa60dec68980271152168c45789f9106a20941348be10b9a15d46df8e4711550dee454859f01ee22aa014c883000a01e4289851509fa0964014837b137e23844e08a551aaa13d44518439115a1ccc3e686f90fee1ff441a88ab006622a42ce892f0db629d442e81af065a05f45d3437b86f6228c3448a47151f22b4373889292230af434f437b8dea135436682690d9207e419080bf05be096404785ef14aa35541bd84390f9a20d44498daf06621b6a1a6c43906990dee52a8259112a22d474f83310db620dc3ba87810e7a0a544888443088a105a014c00500f222bc28a84fd06f635ec13480291146370c38a86a704b210e469887550f42346c5b0437b84d213f44518dc306f6291e21c8a8f11590dee35382691146370c12c837b1d4a10e43e68835115203dc70f4715859204bc15c848b0b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x235c4d08d9113362cec41b88350f761f143fd899108e616c41d683bf0cea1eb21aecddb08fa0a9c69b84391a2e15fc2ea84c10a060d74583457f88fa34dc6ed84391142348c46b89a1167617642eb8837106a20ec3e287e108e630341d686750e591386519857f0fb10a9e69b84391a2e231c4698d3309820d743ec4177823a0a0c0bb8029006a0c34153800709c224240b28e32854f04740bb803500520c3466f85831bf2017c6af8533000e345c63585cd14de38cc0a6814718620cb41f788370fd20a9a0bbc11d02ee0a0a1f7c50306650a9e3428c7f0acd05de0148035061a017c0bb80b7188206f447c81e90b0a1b2a0bbc029006a0c346fc805f023a05dc6af82a7016238cc3e78175186207dc1968c6b0d9612bc29986850b0611f434788270092140c1f745839bf22f8c465453391a221942cd8d6087df279c3db895106672d5c36c42a7837a0b6c010801d0f9e205a0bbc029061a34a40b58909099e06f463583fb07e202d425185890019017e0148035054e017c040c1cb0b1634043168033016a0b6c6148c2480bf00d415386b1023a00a42c585f102ee02dc30f8333005e02042ce805f0a661a3c2c186931cda0b5c12683ef1ad914ce2c5861f005e02dc040859d00be01246848ddb1a16309c13d802107960b7c6818c3f0c2e12bc2998895116a1fe442f464b9142234c3fc886a8be300a401a82a70b161ac46ed811d1a160ac46bf8177016e187c0178081059a34242ce8d29184e012407182df0be20f2c6818e530c2e12bc29988b3112a22ec3508a11134114ce6ed89e70f6e1eec4a888291c6214ca30fc0b7069e00cc47182d70e1a192a166c0b7005e02042ce82791882083c166459d816e011c57f8a808103016c040804682ef00a401a82a70b1605dc006458b8c5e0724680417787a200d415380290b1600bc5de8177041e30941fc83b3103914ce6ed85331141162e019834f1cfe007c1f14583816e309413a83cb008e2bfc25643338f9e05d40fa8c40846b0c3411a8e6d00190a9e08e8029006a0ccc0e58583054e29dc0a5858b03220884111898c8b17398c2e68d2905620b7c13f80491cce22bc350880c854f00a401a811d0666160c0e5816102ca397c65c82a707e224c457882048b07072c003830d1862337c16d80b111da38cc2948e5e866700a401a85830b3a162c13d828105663b2c16d82d7038607241a78333005e00346b6863500be3414011458b984a0c241e58333001a02dc2c584ad01e6391a2cec0290b3a05d43e781f703ea14a416a459d80520ac40b58333001a02dc2c58da3059a03cc28b8e47041e0f2c612458b8c2a0a9c49242cd816e08144e384ad059a0f2c6e2827c86670f441998615054e0fec6238bbd0b13106c28b433387a238fc5508e0518120cca2c1c30d182e160c2c2c68f04f5160e2c1817503ee14a44ca458382d608d64848c6b0bf62a32116c9f110b904760148035045a04742cf82348a6f10e42608a1a846b14dc11a800b02d224d400f8deb061602c465c82d7038a0d3c01783d51aad08d629b8235099d14de00e81711269133e6128023016206f21f6cc25184e09f40b88ecb037908d6300823486bb20d41a6c681069908d62ba83ed06b904761168537005200d408e8579099e22cc44a88b9116e217c45d85030ba2166c11a8a94899f133c453450d8412200c41f44cf9a6e140c4f488370f8a133c28184391a1238d43e0850d1089133e69b82b3162a22bc45188a70d0210e45ab87d9099e130441a88d50aa60d32267c6810fb213044de8834845b00a401a811d045a167c06984170bda24ac2bb816902e2133c1f18c25004633441a7820f001a017c54044cf87960d761cd83f91b7508b601a80290af2047429b83c307c60cb4175822d05261a4c45384cf112a22e442f88490a060d746228796899f38d423e84390a1a227c450861d099d08b66128c2704fa05c47658cb90046039402f822d09550bae15982ea878717dc1e58e051c8e38fc60483c3095a02dc72445798b462eaa286c47d0872140c50d884685d73094613827d02e2019401141ff8bee32e208ecb43061a04740ff86c309be13844848ab51c66309c05b8c410d3225bc0dd8dd10af107fe1868c6b129a182430580b1197225bc47c81c5122e0d3a08ec5f5156a03262be81330aed023e53887450192143201ac8a7005207fc175808f1b86228c2c188a110de11f430b84390aba14dc281862b0d4218945b78b71113a17b406984171256170c2e2811d00660e3c3e180eb045a1ed423980350f6e1614597825b0e75160e0ff8537114607fc1758583098211f421c85030d4216245c1859f189a26722c4c6a10a06130465585508b0700a40ff82eb011e185c1cc859f1b222b2420b85ed11ba0e82047c617011e2d5c2fa85c30b8a36fc0e181cb11e10bae44982eb114d147e4ab81ce85d70bac41b81ff0a3e14de6ed808f1bf114ce6918a2a8a3f140c51542eb912621c445388a305d610e423e8257052a1f143c085031732160c23942eb914e228c21c847d0fea095c5458503066e0baa286c25b1651133e3ec86a11899105e2cf8bbe875f095c39e42339d3624120ffc1ff1bf2105c439887710de21e4673887d0b2e10e423e8b830a0628d41d787df181a08ca1d7c3ad075e1f143fa8959123a29d220bc8a91126229c451841703fe) (q (ReplayFast.packedGroup 6 0x16c43fe882b091f123c449413180520c3c20182a5099e0224098800c899f00a425784d309ae201c1e684c182e2205a1e6c8af1a6e344c6e184c10992191471b879f144104c625384a31b96278405883cd07de168c2b88eb50d261a4400a813115320262152c029054a0d3c6ac85f91bb10a961e18029138e33341f184cf001a077c0588b5b033a0a92267c3d1188e201c3868de28997191419b84ca883b00341e88c4709a60ea44ba881d083a0eca265c0fb113513265ab86d2898320d44128893115e28c443844a996ae1b4c41a8825112622bc247c92910e1120e44a889f113a1a043cf8ab6887f077c1f1895705ba16fc478440380520c3c689802f016a129c25684af09a6201c60e8dbf020215c41f78d0b115e0fdc69b8d630f3e1ae21fbc52903861c3416d43ef8af607dc2ba433b816a34fa154c325016a271c1544325805a00bc19d430f8dea13544f2830f19120c4448283f71246151429f8325091604c21e3c7f5140101d643581871a91011e05b8033008e0d7c0718074877f0d1c01943ad8d8e32221cdc8911142295c43543839c6602c41afce5905b50d7643f88a1190a21aa199c6670cba08641264179915236bc3fc885c80f305e403c432f9b86212445d887305e61c6a195c89b14ae2192181c505108103de2d182b101ed0bfe2568c91094d05660eb82cd0a662d5c0ac87f90c3105662998b570d0a345c129883505fe1aa421f8839101620dc3ba87e90a5a173c539856715ea095c5ac815885ff1fe443342cd852a0a6c42b4255852a2752129c333151238da0ebc85b113a061c4b541d58d6a1a845088d2082eb07e419540f192760c3a069c3371125023671f82ed0955017e4fe86d280ab0e0c35e403583ae120a014c8a3114e034c01a82ad00520c0413e804900be1c043f88ae300aa270423e808d01e20b5419688af0dc20bfa078cae10f9d02361808ae3010202340ba85f31ced034e45188a700be015401a89c1115e22a437089c11a1618e426088710d4203c2046c9c10e02092c2d282b70ece31b46238255040a129c2f98303016a373a02fc055006a017c01b8e631cce11f468a82ad00520c0413e80491a162b8c0a6826906a60afc04684c113ce1edc3de87bb12a21fac41480d30c62330435c85e51a3e20a426086bd0d7211f406582fc81a70d7c3ec408d806a017c01b88ae80bf015402f8253011a358c7338e631a2a22bc69b84c10d720eb4411408d914e228c01a80290dee32240ea890903e6017c02a86f7191212bc1298503059a0ae4363832d01a61b9404640d390fa1d1c429408d85720adc281847d08720fbc06988370f8a1fd4046850d065d0b3623e86f7191212bc183836f06ee0cb4089890b01a7140c4bc83ee80bf015401a88e11cce398c4578d1504a61a84260805f11a203c443e405f8a061a84260861d01f61f6443c82570e89015601a8029137e01545718301055a05a40b8835d0b3e1c043f8805f037a133c05b86010aea0e6c006405f82e205a406984170bda017c00682cd00650d764518035137e00a402a8a8515c605a40b882ad060209f41ae81bd016e22bc2678d371a2a012434083bf11962bac4648863001a17440c3859b0c820de41e3839b12d6098c1308711071a1444201873907560d0c51c43bf8d0211f426089e70f6e0eb64a885031c9d0d7618083c3199a008c46d8349068e0394153803285ff1a0435084c10a061b543c889e6854f0f3c2554055806a01544df8dc3054e0bfc1ae88b310e622dc45d885f01061d3412b84a9052e140c41b8b3b0f021fd44bf859286bb229c4578d370dc2167c260847d087231341a6c5031c3d0bfe01a87010b3e26fc12582b70ece15ba153c59f01a617b437587010b3e092c08ec9cb0ccd01564518035137e345402a8d371b86047443b88cb119223342e885530872095c12e8b3b0e7a323c1a283430a1e20a426484cb0e5505de62e8a88823b345469b847d1b8615745ab85030da220dc41a87bb104a22bc2608dc71bda279c135874480ab228c01a802907860c146668029006a0d1c1a4832d054e05dc21c89bf1a2a370c02a8d5b10ee218c019883704ae0a5c2008ac280ab00d41a989bf1b86345408e817700aa0cb401483c31c19015628184c108fa356c41b883510761eec3e288250fc2279c4ac82ff10e222b402a80530bc603ba176c0b116b50a9e01a8177023a26fc45385a30872345423e84c1189a296c3ec41778d42047601a89bf115d017e1cd8cd107c500d601a811d00be05dc358834d054e22d445d86ef1c990a9e1a6811d006a05dc3588d0b0c72017c2478ddb075a34dc64a82a705660d7426082ed0d72208c4a8850309522c1a176c5d50a060bb458343ad9b22192a1aec47d1bb6226c4698d0f0a6e213a1a6c11d006a05dc3588d0b00be345c6ed8d37069a22cc44a88b51d3e22dc45d85030fb217546508837106a131426387e9104a1fec35d85e7125a0b7c3968d290f4a05340ed856a869b00d40bb86b100be34dc6ed8439056204746858d170052123c1538899118e232446683370c4a1754369825d106a098c13088250ff6290435d8c530bce16c425784c905be1cb41da8c3f19be1c441bc800c854f34dc6ed84391a2e11f4153835d075a13041a686b9106a20a43f487bb13ce012413f814d09c2159a1d6c47d1a6e376c21c88a11a46) (ReplayFast.packedGroup 6 0x3ea0bbc005005213ac01384fd0dfe167c05c801301ee14542898033006e03c4120898700a202c46e182dd043603ee0d5829301f619e433d8177112a0b9c439417784ae21bc420887b0dc601ec23f817681f734dc6e180f101f622543718337065e267207dc0fb108a27ac43740fb88720cdc4ed894281e3228419b8704806f17b44954027800a167c01486ff004e00dc018842f069e03ec078808d09ae201c3078ad3033f079c31e40fb885e167c37f80b9011a135c403860f048e2b4a046c5451ade129a01bc029000a009c01b808d01e203ec019819f09a6135c403895f0981067e37f8915033e0e0c0b481710345074e48a81c50376068e4f0800c833f3094185843117e903ee078859f09d61bfc019891113a202c430789350aea067440c8dbf05aa128c29c8cec81e300542cf84eb0dfe122c29389d10162011454c860f126a025c2ba819d103236fc16a84a317aa0d3c10b853b0cc90236014859f0dfe02e400980330482261c02884d70162129a028c2410b3e183c011812302da30cc0d340378dfe105c2f68dbf1b1e270c1d084310a7e122c4ec40278b3e00a405a89d0800b00a4013801901ea21c400281fd006e222c44780fb11210016014801901ea21c41568703000a145428984fd137e06a40098c8701ee004445180511aaa2d5c64d88af011a03c41148327065a1b6c41b87c50fea10e44558bdb0ea620fa078cb57115a1b7c50c8839101608e2046c8a30d022d5c27a8d550022063c16f831303a602341148227065a1b6c41a8825115622b436f8ab6811b1a045ab88ad0dbe36dc53c405180a2023407882171ab20ddc0968b5a81e30dc41b7812d0432084c5ad85c4811b0d4431a8a1706dd014647d8313079617dc2ef4027805201442898515011a1c0c013852f09a6201c019823b1c49009e01480510a261454046870309fa322401380331a16398c1a387f1115e1a8421c80f107ee2f6c3e189550ee621c422c825700a60a643e682710ac622a2078c70305920ae4097848b1492169c0d18374804f00a404687031912014427e80f119361fc41a388a31a6e1c0c6e188af004e067c15b8d8483530b2415c812f091629242d18014804f0b7c0d488a30b460b240ea86df004e21f20eace4f106a20944388aa51cb6174454141a99146067e21c82ec82b30ae409781a8827703741bb40f1811a01441e180290a2a144c1df8e0c816f1c0c15c8eaa811b00a402885150a2613f404684af093a135468980b70066342c45781d5019b0b7c1af40b78052023426a880700a2135c269849b093a145428984fd0aba02dc0668c2506be00ca05bc1c316b61722046c02900a2144c1d9851509fa0234078813b0066344c6858e631a6e358c4578253048a0a1421c8837106a0b7c3f487c506be2f6c45580b1016e12841fb8e33056605340ac800d02c20044742853282b3345c1c6838f0ad622a209dc05109fa03c427a808d0052144c1d985150dea1b3436482df06220c3448283f1187e2bb4039813b09162c6c25582cf05a2067c0ac889511721b9c6af4159951e05620cfc2bb0d3e02640d1819f15cd056627a800d006608b40088158845b0aec728869f0346026209dc8a310e227ac42340f1811a00a402885150a2613f407880331a26342c73181c9115e348409d883708721f145ed83f7056608b46128cb9184e07dc60f422d80420f2c6d185cb0b9a2f5454f82848277398c6858d131a421a8441b843910e2095c283873c81e31bd4078408d80a213f4014855d0466344c0468d37115e2d5c69080cd107215e440580110a5a224c45585d1045903366e188af1a6e344c69083cd048a20dc41e83e9197a1adc3ba87810e42120c19b8bd3097e0a54505813b06b6310c0ae80cd0eb10236014823300a2145427e83c3011a36fc250843f069e35641af85cd05be30946e182859a26348441a8825154a22ba122ce4f106a209424742338dea08cc36641318e0604bc245854280a300a4028830f05050146152802902621c0c187841109a6201c1228015050a0fb412284af094a0cb40284245856e168c122816d05922012252c3050e0624e466a82d503ce206419386930aed104625384a3016236fc20e8691082110761f788ff0ae90fb61568c8707d9014669b8dc3115e10745ab8d450dbe01446a28a21087222da20ecd371b860bb6438885d115a095c38c88aa854b04c4014830f05da107425380b50549107645784af09a6201c182841d06920d1c019832d1a1614a474685cd0c2e22b436f849f8d42297220ec8071cda2a1c20e440384ae2aaa1fbc85301f6213a176c02902621c0c1e183f7188e0e8417683cf086a151429f812d0d220fbc01142ed988e245472482ed09490fde1e184d7100e2d6c0e185291bc6127c16c413180520c3c68984030262342c45783f71a6e358c68b8b57099613243cf88350d721fec25784a3076a16c446a80fb119d0fde15284d3100e070c2548bd5069e14a41fb89d712e912a66668c1d0e1a127c2e442a5922a128c7098205083a00cc47e88df03ea29da098c40300520c3c1528131001202dc4e38915095a0d3c269803107a904c6014830f08060a9426784a31b7e04c4254800b02d23ad449944a99b7e0ed44578d371a26370c1e684e1095213242e686b7106e15f42418775029a282c43844e196ae191471b85530ba2))) (q (q (ReplayFast.packedGroup 6 0x1bac31b8513083201cc4c38ad3060a2a9c30740738492201c2514051800a00a427580270082011c00a8051011a044464d89c7010a29f40198175166a05e40398aca82ef22ac454844f10b901ce01084d300e505d621786ff067e04cc40389e10a8a0ec409686430045044651b851502b1023657c8e0c80a300a402084eb0dfe0b2464d89c700a2021453e8033085e199432e8249100e184c039c9e1078a05da028cc9b055200cc21780fb0cb9011e37f85a50c5202e4009404180521bfc2cf82c9002600dc0208431060a011c6408b40808f10c418286030c1e1954403812d01622fec07440418cca197412486010c1e201c182812d016203a42a2854906e234fc03880410a26011a01bc6ff056e14f45f84027800a00a4275805100e6009c01b858b02f501ce0288037000a00a4275802700e618bc0bd407380a200dc002802909d6009c685808d09fa044419682170442087445786a100e615a436a8835104a063401883b30b9a2a9416f8c4101022be41d4817480e700a427588af09fa005468586ff0cca197c29a85310b9a24440398c4105be15a40c7c6a10daa2694552407395da025c54c807301c60d7a088c051006e001401484eb004e05ec07bc1c90b8a2b1405882dc811b014401b8005005213ac01386ff01ee023410e88af0222193c0c6c5c5010104460c68cec811b014401883b3006e001401484eb004e271c0468d75022205ee04088ae811b1bfc0468807037608f4331870d05a903de0288037002a001401484eb004e1bfc45780f7042e063432f4175805a00c440e85f3001a05ec6b240f7805203dc218802d09d61bfc4e3808902ea135c29d853900e6025c488417583a6129c0588023047a197c1138175152e063a088cb0b103a003207bc6ff0cca08f4403808c80a300a40028c9b00a21bfc07b81110c920d3c08086910a8d044607b8029000a13ac013803719360144457834f016a04040ce8b910222201c0f881e705b5067601b8027000a00a42758c9b00a222bc07b834f0c9e0cec403808103861712088c19d005103de014800509d6009c01b8c9b01ee033445780330c5a020207bc029000a13ac013803701ee0444014819f085e00ca0cfc8af0052326c0cec6ff0cc6063607d8080811b0234245853e82f32b04493800b006605de1d885dc81f7298c56240f7806e009c002802909d6326c45782a90103224c371817880a300dc0138005005213ac37f805101ee0d3c01780b501f618dc1928081074a35b40068ac7100e309473640fb99d610c461282db195207b40ce40f78052001437f80510a4e00dc01384eb138e044407b80cd006610bc569862d011a2cd4403806f12ed03de557865f184a0f8c3098b3503ee38ca028c037000a00a427586ff01f62444028834f005e02d425384ad100e14e46758ab10c6e17040f882da80a3044402880cd006610bc56980f7011903ee01b8015000a00a427580271a161bfc24588af01f60cb41a7802f016a049408584a7012e12bc26984d7100e01cc4af8e6d158a0b7c0f8865f0c2e15a4091c6a118c903ee07d8111833e093207dc051019a00cc2178ad30a7e03de403870d1769033601782a90c6d01466758aaf085e248407d4037800a00a437f85a50172004c01b85130a2a00cc120805105621a7c0d5853104461992028c005005213ac37f85a5017200dc27e85130a2a00cc1208013004e03341968bd519fe08740918aaf034e17340fb802301620b6c16f8051112a22ec4398a9110210146685805116ea224c21c86a113b61e2442040cd89d61bfc12085a5019a048c557811112c60b740e48b34806f00a400286ff0b4a02e400984eb006e00b41208177056206ac0d68cff031a05ac4e380f682ef001401b8241005a00a437f85a50172004c01384eb02ee2f5467f8123155e069c0fb819d900e08143094177800a00dc01486ff0b4a02e400984eb048216940668123155e03ec088c0b1004605d472040fb983a129a066c02d0062087c61982dd05aa069c058819c806f00a400286ff0b4a02e4275803705621a7c066834f138e297c0b5816101ef201c0d140cd805e02d425388070a72091c55840378052001437f85a5017213ac01b834f006610bc04684d7100e091c56981ed02ea0b5201bc005005200bc01b8637016a169427586ff0676135c40382470cbe07b40ba82da806f00a400280370be62f3a01bc029000a00dc19680b5005e1bfc2d280b9002613ac2538bcf095e091c0e18ab10cbe0b6c29c861705be07d434f81a7052605f402886a1019a22544398a9101e31b8c51e40cd90e21a8412b879b00be1b8c4224051917621fc3cd8854806f02d437f85a5017213ac4e38085022204844b140278052001437f859f004e144c28a8037019a00cc02880f117aa085c10e89870cbe180c65c40f181e202c4765860f12ee008c21889b3130d03c616b82dd184a084c4c340518a2a167c37f89110a6201445ea82170cc9033601b8029004e145428980050b3e1bfc29386eb006601445ea82170cca261c32f852b0c1e02c42558dbf07aa002c596405189d601440588935033a3202028c96305ba135c0e284ab1b7e2cb201bc029004e145428980050b3e1bfc05c8013006609044c3805101620334002802909d6009c28a85130dfe167c05c801301ee00cc01b82411b8613f4078817719fe) (ReplayFast.packedGroup 6 0x51c05d805b1d9606f40058c8702d21a6449941e1861a0f2405d414780de31ac05d830d028e2534304806b03c22f7c34d81ab8ae611a20a3c2e100de31ac27b8147017631ac37981ab0c22086e1fd8460835723b40358462828f02ec37986f70f2a016c186869b0d2e09ec0f08013028e1f3c2fd81cf043606aa27bc0bb05c201bc635830d18620b6c08384f704fa078460783fb09f31a3442c44f785b61a6c27ac46108c60fec46d42e180de31ac05d830d00421a3c0f0406f8176016c18686c309c22fe40378a6703d21612037c2e1028e07a403780e507931a3c13e406f80de008c13e8bf707f21a642ba40bb861a1b341e480bb09c3136c00243c9861a1b2c36683fd09ae001c1e48a6d004623e4021876a879300740728bf681770c3436586cd07fa135c5fc81ed14ce008c17080e5028e2fda02dc30d05662d2c13d827d000a019402d84e103d2008c05d86cb07fa1b3205dc30d056609f40328b4b000a016c270827b028e07a437b80bb005a073c476800d004600bc37983c9142902ee05d835f069e0b5a270c30d19b630c226bc30d0d961b344a5894d0c16036c6f581690379134e15688928077220c423803b114503065bb80c0899f1e8423a43c7830e1b4c02f88370cf20f1a265c25912d113065f685090fb512fe0ab8a04895301ec3398c5712b10bfe12b82fe887f140c21f44a58b4a256a115c683066e0a5412b822a887b139423143e785921c0c5dd82ad0d3d0e5e37d8ad684d7146c42a84811bb610f212dc0e709f108065908464819f01ac60a4057859204bc51b8159005e15c201dc47f06f5000e41289550d4a10ec5ec86b908aa079406783e70e521c5c00d87430f4e2004001805704d6080412d87cc8007000c01d855f072d08064aa845507ce29c4100870a87730ee441d449d87f61efa24dc56d1d71123e086809a89070fe427b4459890a060a21fc481087d10f621e8854889f226442682c3111110f621e88a0887f105463e443d9a4619cc4ce8415906e1e043e28a9d17fd05d63798c19061a1b2c4c28deb01b605d2208c2db05aa041c5ea43ed865a0b545b443cd961e379414743c3897229721dfc6d30da214241d8c337112d0ea621c8a7a874b228425c8894815302a46da438399860e643684365927e383c5e3414392ae050c16b42fd90521f4443786a115ee1b4459e84b50882126424b809f05fa1a0433f889511362dc41b282df184a1afc1cf89ae86cb2bdc36a832d05ad0bf63508a410d7a0f7406282fc82f3267419b8179106d0d7643b8899066e09521adc6a90d5623021acc07b09022fa20e2c48903890d2e0c38c68866b22d445f84b1118d0bce19a88c5119a12c445d425b8a9e15642f442018402096c2f4855b0f9908ae179822a827f2d2c61a870d027d0cfe0868516867710e422b833509622312197c00901110cae20a841f0a8d0ca61568b08813b01ac159848918760272193c24d0426085c16a4325823a00c410c89cb0cb90476569811c86231bcc49e430f862e1bdc365430b8dea1b2c36484e915e5078613e8c2700d626c20cbc2f30d060cdc2a881e1032e20ba17fc2a3066e2ffc3c081e0841b2d6c2be817102d208342ef42ef81c62532176ce8f0e490b8e421840310d90b866f58e3284db25543b9826d08a90b463fb8a00859f0bbc1ac42a985c633a2152c36f06ea0c1447d81f901be0ca2113c6cd044e1b22142c77f18d1094e195888a848b384461640f781ee21e2102c2050b6d076e0ed89370f3903de1a580f6848702dc21542418a4a129a11dc55513e908e631083a30b8e0fcc109866082d7091c0b581ac8467004c0d34231802a0252116c1670aed089e537843c843b28ec36640b381660bfa102c6710b6907f646c886b13e2228208bc11706b5075609a8a4883a72cbc3e34135826a03740708462838b017423241b3912222844668855036621fa0e1c6210b9506a64c188588347136c73986cd1306302c23340558d0601520cfca45004506764998b2d02e600841d0418d910a34345ed8842804f009c44a40cd819a21e20bdce65026905e63c0825482ef248c61f41758f9e0b6a088c337114103ee28f82dc81ef18cc42740f593e6211a066c8b5011a0b8205bc1c30be61712049c6f71911023612b8878810b0c141b840738dfe169405c40518aa616ca023c59b13e1010668988d9114221fc1ae886b07320b3412b87830b36061c3fb858d0ce2017a01bc2571639009e422843917b500660c3861d00bd00160148005004e006407a8871012607f4441402780520014013804115c60c04156827d008e01440098ecb05b61f3c2d2803680a30b2405b85a50029011e37f82ad008e0d241808ae3035205a40b88ecb100e06f42558dbf082d011e18088eb06e204bc7654041804e001401486ff00820d241a38073008e00cc64d88a3022218b407d817500a101ce01486ff0b3e00cc2898051083201cc56986030c1e201c096823080a310bc289866504920d94403854480830014014802700a2010402388a3010a18bc0884085800a009c02880410052011c45180850b2a03dc046408584861bfc5578665060a389429a853b03a60b52020c24300521bfc2cf8041130e087c5654051800a00a42758051004e02140238c9b019a00cc31688a3022322a44dd808d82ee21c2042c0290dfe167c1648013006e)) (q (ReplayFast.packedGroup 6 0x223435988c080a3016c4c280e50c0e299c48480bb0bde27143868b110752039c37981610cca185c02d860714ce242405d85ef138a261407080db0e1a18142e6817b0752345c03280510c6e089410f835f06e60fb46aa8137992604da0bdc3a9162202ec68b8065060e3554649873d106e38e436d416180b6181c5338909075202ec2f789c51622345c032898501ca038406d870d0c0a173437984330062039c02883071aaa324c6a981d10e7a0dcc1f68837012101461d48d1700ca01441bb816080a30ea45888d1700ca014415c8161828e30746aa8c9316d204de58e809080a30af44558373065a354c16d81af0d52189436d89e300a1039e00e853509a609f2048cb110db6189444e88c9136a2302031c2b104f9016e37986c90d96039c031802112460c5427484df09da0fd432e8219042a0c3c00e833305621a7c23d805b02f604dc01780910c6e385413f405b803a1bcc36484df162613a4588830f16d2185c36d88370f8a1eec158801d0d9213b403284df075213a458889230d96039c257847508e601dc1d58b1b00b601244f388a280b7086413f8e1502c2068431b800d012a016a10ac6f30cba185c1d48b11095e02ec10a8a9b06ce092c1b5869f1626115c43c886511160a5c0c3833d1b3a2c3a22bc47b192601942a587550f9a1c7c3d088350db63a8c22b804908f611d403b82318462123210ac0e706660c1c19040638de61b2436580e70176008c57987bf120a07ac0fa81f116d2324c32f8ad30c2e143427284d500ca0ea458982150466018c41b86db0a7a152c74e453d8a1222fa031cc9300c508ce0398232842b08540c98637001628ba286c6f309f502ee2ff859f0de602ea1bdc84110de21d4436850906f5085611182150cbd093608e824d0aed102e205801f01c232ba1fec3fd0e1a14320bfc12f02fd0ee614f831f830e017a188c41907150196451868500ca22a211fc3b91781083603d829f0f8227dc5a342098dea02e2032c23f00ca37ca077c00b1d850196077820905660c5c13e8065129a0c3a104c31f062218e46fc8669003a2da46ad88370f0206c62bc81be81df0c4400e831f1a1203bc0d885030cda19a431c8df916d225ec41b87c5031a009c1bd884683632da431c8df90cd2113c3c088371ab503be18f8d09003a0c4431c866d0cd21bdc4df820d162203bc5be884d11120cf44a387c081df2c441a98d09062218e445186e51c0e20dc41a87c50f9225640c68adf09621b9433686690f8208240d880ee89af043c28b44d38076134a18fc6f5061614ec18f894c862322b418884d682770c5c4c28651027609f226bc71511450c466f98311047d093619281ef04990c462ff859f062215d2106c4d70bea2af44a5893d01ce083229dc6cb0d9a182c5324539883e145a29bc5090db514d615986588a6717b45a0453186e20ddc10b824e830316643968181171914be429807b08fe0b820a3c02f028d14b643a886f10e6142425c89cc8a572b7c40888968a53095c4cf877d121d149612f8a4f161d13fe37088bc806f00dc4ce447788e611dc27f8ade8a430fe4232451f80ce039c23144f3920a1bcc2768c188893122415980690131041e16d82d5020e0d3a1ebc61d18090c1e45388a3000a12bc278801d060e13cc1d482bf162a224c45281798dd21aac4da8837106a20ec41e87750f921f843908449092e3034290852307ae21c435583370d12095c14a817903722e5c592426d8d12255428f89e70b9a28a4136451f8fce25542b2451190ee21344f9890d17b513ce0028b10860f001445288a71146001427886f715360ff41838939065a0adc27980e106ee092c5888511106e22b437281bc8a23007428888710876095c34486ab0e79144637b854b0aa622a44a588aa8a031b842808a0e8a1f1374002450d85ae335406d80228a0b12142548463172636aa27bca9902850cee3dd8b15114e0cec45144b792c226040ee44b383960b6a223c555088d12a66098ce4892b15dc2ba817112d911a6035845189ce118a1e4c501114d0ef64638501117d0c3652186ba82d7004c0b542cb80d6119a102c5a509122b6208dc509118903be323883b0fc2142422088350f9212dc3fd878b0c36097c19e807f00fa0b2c07784b3092a16e410285590ab6174c05040ef892e148c07783bd0236174c3a884510b650b865f5894517d90a1e6318e7084a7139436642118da2084436a41e1855a1c0c34f40bd8a4e38840348cfb182502ee364857507f229a2037c89710c2207c45f40638f021cf42a5825280b700bc05e8eb2803b0c3405d806f000e002400e805b00c609f45fb869b00420e8c232414780620d3a02dc01d028e0cb405d8bc5046a1bcc37a86dd00b60a1a0dec6d903c21b5200ec23500de002400380bb0dea0c3417081bd003a2edc2fa868b138615d20dec0bb061a01bc02183c8803b0c3416d81bd003a00840f684f318d50b8603780bb061a018c503827d02e21a6c5338462846b01bc0048007000a138448a8c3f1a9a08d45a9414780de001c186896f008625dc5fb406f81761bcc37a805b061a051c0378bc505c209f476582d7065a001436e8287962234244538287116222e454886ab0c3a1302143c4a9109e212c429868518ce152c35589c90c3a0a1c26042e18d1e02ea0f0c6ab0c3a230a037c1e100de31ac30585f5061a) (ReplayFast.packedGroup 6 0x17e44038b5b094e13f4002891f08b22d6c06e80490bf2201c70980610bee17d42f685cd00e2121421a85490dba1c0c4388d5d1c2e095c5b4803b106e0d943c087aa80c317e45ad80b101e600146318175123e11642828061181612ca0bac17516b602c42fc8c6309562d7c2df84d705b905d65ad80b10bf230b400240f396b602c42fc81750b7e12b45ad80b10bee30941af820f006603cc15382ad01f905d60ff8da281e703cc2fb814707c5056610b8ce281ff019c26e846280af0ae40978159091e015a04ec0690566005404e80ff08a60e7c5a589ab04fd03fe22482b30912284c07f81c501110556310815482c312d4280415593be301c2e1415384ae152c14b8599097d04ee0c382970b32066a09bc54b17d6272441b826104c61e043fa828f1cf625f201bc6ab006d03de07b85a5000a121437f869f000a0aec15884591d7213445dd8cfc8233169415b8bf10e02092c102803115b90456158848900d230d415782d304fd03de073828281670a54449406d84d62332017c33710dd002600484ad1b5201b2004c009005e02ca073c00501ce294c07b84f881f3038c0fa8279064103de0738a5312e61a341a040af815e0032073c8ab01ce00d445640e781ce1a3407386dd09b608d401a8d8708c20e3c67e80b101ee21c431084a309fa393c41b87e911521a1c2e78a3e81ef0e7c4a689050d9d039e270800503521b34244890502ee068a070c221032102ee032851b1a4d0246437885717060cdc1e3408b84ae020e150819680f30cf45d2405580ca324c03c80830c4e2acc02a40838dc2020c42688891a121e4a03ccd4b09b1013e36f88b8807b289c1b4825b19dd00ee14e8ec910dd00d601d8091007a169400a80bb009e00d403c80e108a6229407b8882806b00d44b288a2809f013c03c86f311e501e601a88a2809f00d402780e11145013e01e85a510ba022c2a58c93007602440c388a5110621c4423807b0d661a1c14b8a4f051900d601d8091007a16942ca80bb0896019402780e7006a13ac4b38c9301f21fcc08a88a510ba34c4284875300f1045601a804f007a169400a82b902b2122c51b810d02fd00d6073803b01222c4401a40e7807a013c37982ad062e04ec3654035806a21c2027c03d01222294355803b0b4a02ec02784eb063a039a027c03d0122229435580bb0b4a112c01d86f3114e0f24258811502ea013a08ac893114e1ba4454854b10ba01944418bc1106e20ec58a87c50fea1cf43f0823f030a099c13281148077024406640358076259401e8257007600d471c81190b4a095c5a6885c806b024401e85a5017613ac0498a9b0d8e12bc2e685ef0ca20cb44098293057200d208cc08b007600f42d2877f0fce046454d85cd042904660458687007a1dfc3b9895504ae00ec04885a501761bcc07c896716460e5c58a88a3114e12bc16f888310ba29c4261899108aa2c9c14b837f173903e668b81610f99022e05d88a8809f22a4438885d11261a1c12b8157052e061c19b8b990a521dfc2e6877313de1b2a01dc091007a169405d803b01c2324c4548871110622940df868708821acc2a58a4e8077228c3798119183212bc01e84eb162a0afc04883a900ca00ec04585a50b2a02ec31c86b5115221c442e8893114e095c14b818701f2152c1c9804f0eee1dc43bc87eb0e3a1fdc39d871f133e055463085ab098617aa027c39302ae054c5ac827104da013c3af81808233024401e85a50176220c1d488a501ef1acc073c8a910e2220c42e84cb112502463798cf9000900ee01e85a50de6039c01d80e116d203dc32d80e116261bcc4e786db0122185c5018c5881ef273c2728e61087900ee1d488a500760afc2758c19162a12bc451889302f2144201dc03b1125039e348803c81c31bcc27989ce819b110445240bf8d0e21c203cc88d10ce0834428405b805e00b431b405190ee21b4181886e807b00f402d89850de601443668a4d0636337460c85ef0b9a02ec6aa8b6900f233e4231848508ce1224760838f1106024441b878101c20d8203ccc931a2e3554032800507523a7201ec05b0bde1bcc0288c191aaa337464980bb0c0e1b34526807900ca345c00283a90e7a20dc4c2831b16d200f41048090807b016c2f786f300a230646aa8cdd192602ec30386cd149a01e40328d17000a0ea433e87870ef61cf441b898506362da406f82df017e018c08c80911a620ea401e837b053a100c422407988c6119c34a84890026301c0058078807b35545b480651926033403180f70e7a19f43c68787058a0464073814d027a076439e878d058e19f43c385cd0a4a0a2c0be803d046619542a284fd171a328c2c0842881ef05ec066854d113a21440da88b681cf292c43840e181ee1a1c43782c31081018e171888480a3014402d898501ca181c5338909017617bc4e2870d01c2092c1838b6902c20ea403280bb00c6345c09b40e18176016c2f78607138a24245888a67075201444c280e501c2036c38685cd0de6039c0d08d17075201941ad87cd0fe6086443c887b10ae16643a942199152019439987eb042b267c42e41a199260c9c1af82d705b60d8c1a481cf0d3e001c044823082f72e1c43c403586b63b0468b80650f9a20d445380351a660ef436d403580ca1ccc3f585671a3221c40bd8867107e153401a417b82ae23dc42341618d5e)))) (q (q (q (ReplayFast.packedGroup 6 0xcb40328095056e04b41b882df060a0c344148775067a018a027c0bb108e014c02a40478b9a17b42fa8b5b0052009c01e80cf02c2168c2fb86dd01721b7468982b7025a037c02380ef009d011e023832d010a2b6a077c4b90dbe21f4391885281bf230c36f88c4819f00f42d18027005217e45ad85f50bda033c24480670576118c65f869f19863454588870710e222bc25785cd0d06290441189511c2e356c19683fc819f009c0148b5b0bee17d42f685cd01be05e46618d13019d037e45385ed0bea00a468a88af1622330c01385cd114a037c4118951004e00a42f685cd0da22e0c34181591159037e6f38a92819f22bc04ac0950a1214ac43a40959a3a20d44128c8a80ab12dc452401980322182023c3a9118a22ec3d588550f0a01ec23f8509099d00f601e810b0bea00a4661802716b617dc2f685cd00aa011c6bd887f10d60e6412b8297121e1e0441b8cd70db5011e661809502f2011c05dc06510ea2e0c1e18872808f296c0bc8cc30da620dc41a8781104a011c0674055807a17d40148cc3004e17b468a8055012b21fc4358399024101562fa85ed1a2a004401e80291986009c02a866b0d062e0c61e8aba80ab17d42f68d15007a00a466180270b9a015436a8837106a1e04412809510ee011c43140959526229202ac0291621011e12b8b4c807b042c2fa8029004e17e45ad85f70bda0cb40bd8095007a01546848dad060a2a1c0238b2d033a36fc1c480df01761a3c1b640df886e0bcc68a80650b9a044c06a811f05b207242de8033084213f406f8a41115d037e41687e10a46229a02ac5ed0bea00a4013817b012a042c01e832d0e062d6c09680bb1d46015466180f301dd02ee2fc85f70bda0c145438373165a093c5d482131b7e172a01ec09502f60cb40858027005217e45ad85f70bea17b42e6803d060a011c3f680d505ad011e127821305a900f619680bb007a36b409685310fda1a741278031086a102c2a484fd095e011c02acd7b15b5011e0328cc301de385c4d28046807b02ec0328cc305be096c06f812906ea0a4c34e803d1a2a0bcc31380ef00aa221a01ec03d0a92104c2a141298022330c114824f006200b421a81290a322e42094c0651a2a1bc45ca80ee812b17b4008801502f60194196810b004e17e45ad85f70bea17344568129057202540bf80bb054a0dc411482df01c6142c68a8b951b8102ee03286dd0e06189c05d888882ff0ae4182868b0a61025608582b916b604a400a817b065a17d40148cc3004e17e42fb85ed059213c41798b1107522c540bf8305012a0db454c824f04260b620bfcd1500ca3a8c6e08c4d1c2d03ce6498da501e621b444384b90e4505ee2f685f716b6042c0bc8027005217d42e6816082f31c0c2738485025a28320b0c8af10e222b434188a702b3229430e8160821717d42e685ed0052009c00880d31a26330c020810b16de21bc42d812184ae0a5c18f410b915a0b3404889291046254430e86d281d3019c244809681b7346c23a40ad89ce141204ac0e9008a0252054cae9108a0a7c42d406182d2052a023ca430d71009e0ac80610af217dc175802916b617d42f685cd015202b406d83b10a12036c322861d1a26330c68e8837106a20e43e288251016009c02380ce81b7344c661817b0c3a1b4c41a8839104a202c067859b008e07f444b89611129033e435885f12c22182056c06b09ce12140d58dd4815305642fb806105d617d4612817900da00a42f68d13198617e45ad85cd01520b5c16a80db11b602b42df80cf1baa003403282f3075234242b986b9071a20a445383ab0f8a11da054c06102b217dc17585f5184a05e403685ed1a2600a46618b5b0b9a0cb40a3817f039216fc1a7810b015200340c08dd500d604820c0c57307660e320bfc159065a17dc03082eb0bea309403685ed1a2600a46618b5b0b9a0b6c06d80cf024105e60e58169150e359c083415980c215e42fb8c250bea00a46618b5b0bda173419482ad15c60194732827d02b2012436e870305e62c4419d8829106e1ae41c140ef912221ac42a8adb04be0e641dc40618bea00a46618b5b0bda17342bc8061095e1c340728deb04fa15cc15686951a262da457288ad02fe019430e8a5c80c300a42fc8b5b0bee17d42f685cd00c210146108573059639942bc83a901de23ec15581590e062c4468486dd02f22244435820d10a905e61798b110752330c0908e17189a3a8a0acc37702b20dc2090c0651ab60bcc4d340ef80ca330c6898b6902fe03bc27e8b110242108c45681790c3a21a441a8839104a202c35d863b0c7e166c1ab885a82431514346854081df019470b818f106e20d416f87c5104a14d40c6840d004d01862bc85f50052330c5ad85ed0b9a0a4c15982ad0d2a1a4c3478d1316d20184234817b02fe05e4211853f0a9203bc58181210a3105fe1cd89fb1c5905ee45c852f118505e630e8869106e20d441c8781104a202c741863b12c2166c43040618bea17b46898b690052330c32d8d5a80532d6c03880610052143c522806b0ae6118c34a827e80c317b403088ac82ef2b6c3d540618bea01844574175867a0f02030c0610bea17b40388d150b9a220c30e88e9106a2094639887081e721042c7884280e317e44038071000e1414002407196b603cc038800500d61162079c5f90bee236c22c800480e3) (ReplayFast.packedGroup 6 0x1a0c2428bf10226007c13780390186053c024814d104a2e6c38884bb0ed21b042e685db0146081c10582890f0220dc36d8b41090a060c29e40258ee60ba43418259003e09bc4a0878b104a1a9c41f8861072a0cf402584471a5a076409e80a10e1612ec3ab86c10bca057200fc269032e0a6441f4017829a055c11f88628003229c03788250dc231cc2e680010b3e005c0a68576802f01bc00088250d061a9c17486e10d7a12bc63985cd009e006c3b9825904e60124233839f1126167c38084fb0496005a000c8250d061a9c17486e10d7a31cc1f48abf00de18e43c58259025a16a40008c11067a2eba000c8250dc231cc09685a90d061a9c17486bd07d22afc15f894f00de013c00d8203003e225c39887170eda1d0c000814d02ae08fc430400188961e2c3b986a705d21a0c12c8a4b04e60a64000401f904a1b84639812d0d061a9c17486bd095e1734037804f0ee6096415f81c7004a09cc024846702660e8c310805d0c9a007c0108233198e2ef420f8c55039a070a012c8250dc231cc34186a705d21af425782030b520fa455f82bf129e1e2c12c81510ac21cc438b876d0e9e06dc04f84a709fa1a0c19e816f1a5a00fc0518025014d01be45388250d061a9c17486b51a2a1af42578c730b9a013c3b98259057e253c41980170b46229411b8467073e0e74037821f0aee2bc457783de80df013c41286830d4e0ba435a8d150d7a12bc15f894f114a09643b98c730b9a08dc233878b072a027c67e404f800a013a029c01b1125013e00d8773104a014c03788b1117e225c0278095038a212a04ac8b10d4e1a0c164859f075202e4461404f8d6a0bcc027406f80a6228c41282e917b21b7c45682e9104a2f6436e843b097222a441282e90d4e1a0c36085cd0ee625542cf85750aee0e3c0a68455149611ec149869e80a71a9c34182590a960ea43e6404f89fe287200dc78b104a1a9c34182590dc60cc42a8888100a6006c2ae804f00de00142a58239116101be37183310f161a0c412892900361574096806f04b20254440809f0aa212bc25585cd1a5a06bc02984fd0aba1b8c1a982690b8a2f04667883d0a2a1c8441084890b5d01be12c8683104a154449485cd0f160cc469681af00a6006c2ae812d095e1dcc17485c50b9218b41c5846700922d22027c3530ee62094174825908962f5c0da8bd9000a1dcc41282e90d6a01bc45e8073009d006e0298639104a15443c583311102031c49483e90d0609643718baf0ee60ba414a826f0e621ffc2f4801b089a097200dc8251252014c31c868304b21e2c19886e3175e15441f48881018e1dcc14a87310ffe17a44a08d2d0b5a1d6c09e815d032a006c3eb88250aa21e2c1988881018e24a41f486e30d4e1a0c12c80170f9a146c24984cc80a720942a8878b06622204063892907d234b434182590dc62ebc3b986a705d208c401c87310e5a1ca43ad876d0e821d2445687e300a6292c1518059033a1134053802502821f32029c13d02ba154406383310dc622b40298b5101461e5c012862312a2029c24886d684631a0c1378273054204f445687310fc608c211fcbf10b4a0adc1258489100908e624987cc846f0124139814d019105ae2d2811502d508d66c682da843f087c0644233977a145c25142318eb60572113c22719b213ba113c9070d91088626d86ce81f3220c4c486270cde088407c80e71bd1088644189bf043b36946dc421983ea08da07cc0c9043a086438384db068203e436742198192385410e89890796294c1108c6308c6086446d8c2c8443220c0b681710b4108763468a530192385417684891312220c1e5806d0432087c2c7887102e205a410e421f82c605b410ec023015e30b210cc0c91c2a0f3c5778bfd0c6a17120c2c1850c560ce461e408f90761f8441b87c50f76298423e8427011d0856134858f1b7108362e285c908320f4a0d4c1a9000900be4378875005e215c3718beb13f6243a0ffc4e50dea03cc75b821d044d07f627286f51d6e094c18583fb15e5072e00e888283931edc4cc8bec826b122409a800d012d07161748402837f06fc1af84a7122612aa0dfc0b5123106ae16d8882805709fc0b8878f04f9000602c80010055068e355809190de215c43e86e70b360242088c599030e061409b409190de0b340484041822201020d0c023182614fc1f98460833b12e43768760833722943598e7c832f0a5c14f8840831b1bfc242869e800712e40014181803e10c41fc851c82ff04cc75c417b823e169404e4179800a03dc08c41618cbe2b4c31b4159806a22ba096ce55115104a62bb849502e205a405641218b36243c33c8a0081bf18742cd86e701bd047e2448c6e822712145f8801500ad042e33989a10902140c20a40f38dea139424284610d9a127436440ef822a001206fc2a104ae0cdc0c3890f00be1e0c33882d0819f038c476400392aa000c0ee40bb96b6125205cc6df0e6d025635382a88113140c17e40858d060b9a031c0650a590176317823880ab14545e740538d061a8a006c05d0019010e021800c800f001c044404f9092212c5ec8854808f218425c885e804f00a45ad85f70bea17b42e68027007a033c0b08047115e01942d1804f115a0b242968cc30c3a014c472882312a226a2029c065112e0e942848a0e809f330c451804f0e060252027cd31009e)) (q (ReplayFast.packedGroup 6 0x39c2e6805119fa0e7c1ce857309ea008c3468695091202bc058803114a208ca018c883067a324c04f8d870062354c0e88acd029601b401d817d078232dc02f40518b9a00fc01480b7000a318c0738d8708ce1184024868d0d221a54244857b04822eec27e8aef09562d7c01983f107aa043c0818219001603ec1b8888316d206cc1c2803b1c4e20f449f872100a102de0028c63016e03542558cfd07e2067a06ac00518c613d4348869507ca030c5228467083a010c119841b0945030e1cf8573184102de00280c902d201ac2b68cfd073a02bc24a406b98b615d2014c03f000a00a406480b718c6071c5b182330796008c061806b02d204f4057833f1859030e002803f005202dc6318b6304660f2c0e380c902c20054011881902e6171407788831926030c61682451d26011406a8ccf01d20872061c617002a2bc428b833f020600d407480c281df10ac05884d703bd02de01f8005005203240b6817103de07a40b381f50b8a172447a82210c2e2e7c11a88830096320c02ec21510e1012e08688ae807f00140d781b500ba02dc31683b301de00842f98433007e08cc6f185c91b7a220c70a814903d6079c02580151b42114c1408799103a3aea025c5a50cce1a3c0d2403f81de06d402e80b7199e185c0d785c1007e02d416e82db065a043c16f8309094e36642578123115d00fe02e80b70b8218841e881b50c5a03bc01084330be618bc30b81af000a220c19e88e9106a2094083846108ca12bc0258d991b4206a401f8e2b0365012e0028ebb02ca052c0258190820f1a3434886950cce091c0f781f104f63682077c1b500ba02dc6678617035e00146318bbd079618842e0819d004629140338d070187030c43840b780ba06d400280b701de318c08382330946170c0cb8286820f01740da80ef1a06001463180b711060cf40d78b9f0c4206745728a4500ce1a343488da11b3234e432e81a909fa17340d98ddf031d03be2f9881b0b8a2e7c0f386630d16198205bc005048602dc4738d03016212ac0df80e30339017645381af115e140c68b8d87036a06bc002812d00ba1654760819502f2203c41b88350fd220940db810b01de0aec6cc8be10d722a9444184af098e131416f8d7308c20e3c310856b046605340f180310e52041c0a481a5048e073c09c815b07d6353a0dbc4890217211c085889280bb04b42818d171b0e06d400288a90cfe06dc0bc880f106e20d44a88361104a01741c786b9154a12bc16f846708c212240e18e2682f316945f88179056e092c08f8205002626da0dbc8a90cfe04b40d781b7110607142578c7b104625441a641c58cfe04b42818d87000a07140eb880f066e20dc41a818f0fd20d8441282df11560e3c0df846708c21a542448c5f177507161a6867f025a345c0028837106a1fa41b088250ace0e3c552814d08ce118416f8ae30912070e5dd81be836f22a433f812d0a0626b46d089d3106e20d40eb87e9104a0ab462f88aa836b0a0c0d7c005006a039c26d80390d1a21643108e3f095617f427a41a982322fc415b824b0c5e08120cec62108cd065e581800b180d058610f816d02c60cfc25080231b563772084c575073e0e7402a85770dfe121402d8095182612a42318d0701ba042204ac1f503de104416a834702c1015610685c50286333c04a822d00a9026e04d8cce8307167c307849482ef3aec4b981071ace0b52092cdd30aea180447d410d91060494438810d1125049642b885b00021b8c554410d97a61b8c5164109865614642a1408d806a0232017c293005e00043bf828a8137122c00a8057006a185c092809b021204320a1c4d10009043601a86ff0a860236257808b90e222bc42e808b1125020e43c808d1136219404188d28213122c00a8057024a13f428a810f021a0424661809702862da432d86da8137049437f848b0566149c04d8649021a151a0b7c9970acd032e37188ae8183084406580c082d70d1c16a821306d9057e1bb81f30a610576087851882a31bfc01384170cba10bc1c585c2829f1a9437084b515261af424b849903ca0f740628c108283001424286f5035104f60578ddc822b0c5c36540c794e201f40e440c3910623a441b88350f0200040bb40b9914a12e43918846815b31c444940a789c611ba051c487197e019c25440a1862e1d2a04acdfd1a7d01be2ba8577073e058c0b680ad004501763f288230ace1aec0a682df1a51014e0b1816d0a09013e15d8069169630d408a84650a3e120a025c2b102d500fe5f88035022a03fc0068323158a008c123815e8073089c52940258c1e180c5f2401b916a12e445f40018ee62094174868304b2013c000848500360094137804908c612bc6bd8a1c804b00040298703009e006c242878b104a1a9c174868304d20a4c34f8025067a34b445681af0dbe26e46398d79095e17342e485c51d6e05fc1884025890a1c0c149869f0b46005402b801e8037013c000848500361dcc174868304b21bfc01280391136167c34f8293128209bc0a68049007d00e6000804f003600943b986a705d21a0c12c854b0f9a00e442d829712a500e6242826900e600ec13784410092060c44b40258002013c242878b0ee61a9c174868304b22fc4089801f128209bc0a68049030600944a9803f117e111c1ca833d007234b201fc4850b3e114449a40398ee6) (ReplayFast.packedGroup 6 0x220a015c011090a001445f889710ea044c5f8801f15be21840c3803e803300d400c811b0a1208ac43a40299b32234c462887f0a96110412b8a4f04a9006601a80cb066e00d46cc86d5106e0064115887519ce2dd44e440199b32234c462887f0a9611041d740118032004414140219826086c01140198022121421e86f503fa139436486cd019e07fa008c485002210f437a84e50a760bbc3644011805200146618d130022168c2bc806f0b9a009c5ab8c8d077d004600880291a2600146618019004202440208683115a18741df88370f021fd454580ad0316061c42d80d104a100860148d13000a330c2428469013a00ac25480a9004230040b8839d0186309c13d8ebb11062da40f5806104be08340be8b5700bd006600880291a26001466184850d1e1a4c00c84690a4e02ec42e8b57006100661498d13000a330c0488041115a18741df88370f02034c30e868304ae0064487805f1392034442d402981e600a415b82b9115e35ec01cca5b000a21740088cc30063335c018402981e635f40148195000a03cc6618703090a005402b869f0b2a001466b8a5b0063061c36888370f021f143fa858d0b2219dc33c818701b6211c2368e9880532174242870301e61a7c004c5a30505001601880430052002436e8005007235f2021c0091b06002436e8005006200e4457403f82a60a12018c0e7006222ba019c07b053e0a3a018c0090dc200c40a188a68063039c6c380090dba0014018803f1bb6344c22c8eb9090a03dc4b9838f19fa0afc05a86211d82128c27e85130066010c695818111b606ec11e8045184a0fb42e680510db620dc3fa83611b9a3722028cd910dc63652022c1330d3e09dc13a81fa80870204692403f80121b74002803f08c2118c67e804302661a7c15682b91775010e002803f08c2118c4b982bf19fa0e3c01880e70012173430684f517e207dc5718d991776349408986e11a96010c00b88c6807f00c407380090dba001424286910d2a345401f8467008a2d7c25384ab15de145c081810f173e18dc1b8865d01c62402022c00500121b740738031090a1a4468a803f08ce122434a8a7f008a2eec0288055016a0c040b5803306ee092401183c5085a0ffa02ac00500121b740738031090a1a4468a803f08ce34445808b9f00b61972028c0050912002436e80e7006212143488d15007e119c5dd869500a200840fb8c2080a31734002848900121b740738031090a1a4468a803f08ce2eec34a8a7f008a05e401183f1050e264c0a688af115219fc021cec11a2e22a40b789dc807f18841198bbd0946104c29c8ad50cba07cc6fd403181ce002436e80050062345474a859f023e00fc34a804308ce33f41cf8a7f008a183c49a802303de13ea022c0d9016202ac5668377042e0d42021c03f0d2a039c00480311a2a167c0028e95023e1b7422e857507de15ec300860f016e086446d80dd04822d7c26b8370807f039c00480311a2a167c0028e95023e1b7423084630d3e33f41568bba8063039c004800508b23ae4242849b19fa0f9c01f80d70c1e344a004c0050012050c22c8eb9090a00c467e8973016a01442e684f503f207dc0f682d5008a126c5c983e7008633fc0a540459b0e3ae41c7814101ee03846bb8dcb193613f47608347101e01d46b08045106d014600280091d72050c0188cfd1b0e0e3c2428459028205fc1f3803f01ee188476084a31ac213f44078075106e04b4022c67f06c100fe06b8b93095208b40214031800a002475c8143005200c401f86211c7d00fe01880090052050c7098005090a3ae40a083fb0c2a07e401f86350b7608946668e44807f00240148141006200140aa8eb88063002401481431c2600142428eb908b20504038849b073e01bc0648129002a206410c85c50c6a237c4418c931aba36e42c7821d00ae0242014c005090a3ae40a1802900e2126c5c9839f0a6601bc094881900a900a60028485005201cc2d2818d05621dba014c005090a3ae401480ff013633da014c0051d72050c242876f0c4211a45de8ccf16090026002803f0052039c01880090b9a180c0fc81ed03ee07cc457804504f60a0434982ad07de0e740bb404596ae21c402282db110623a40008834808b21c404f804502ea220a022c8710d062d5c6c382d5065a2bec24f8823095e23944498045177629fc231868d0d2a0dda022c6831b0e132441b87f50f022d5c24f84af04ae12242318b93008635dc0be8291115609742388592801300c401480e7007e0014064814d02da05c40f481f500a212bc00485750b3e1a445ab8d5110e222bc23282d504ae1a0c024832d115a2bec24f87710ba209c414b886680130144018803f019205b400a81f502ce07a40f78171004200a407380050ada0e7422d845f008a0b6c6ee888300ba13ec347806b15fe0024043406b9962047c0ea404580a2001422f845b007e0e742b68031019205b400a816703de05c4010802901ce01146fe8d8d1106189c035813505720262035c0f909f61c046f3806c80a300c401f80c902ce07bc0b8816d0052039c002806b0ada33f41ce80431b1a118c4418c930d1a122408e821c806300a4073803f000a318c05b8031019201ac2b68cfd073e0e7401188db015e02c4055846302c6220c649868d0d2a122410e8325049a0d445664031807e00a405b800518c6))) (q (q (ReplayFast.packedGroup 6 0x22f444b83b1118631c412a829507c218740c4847108d606e400584250e161ca41c883db081d002e1788116801300d4002800116221bdc008801500120ea4599800b16ae1b6c41b88350fd21fd43fd88ad16ae10e433b88a9088223042cb85cf15ea30bc3d881da8033110443a40158dee019400580130dee002c599803519c1004e05f88a8801300d40088a5b0011004637b832d067a0eb44414009800a00045888ca30db600240088d1716662a8a008c6f71146002e00884ed14ce1efc30586ca801300d445686f7001600442578008802333cc36440098022157401a88ad000a000458888a7001221c2008c6f7055a04544c580fd1299002e37b800500022c4468b8b23095e002c156811501fa23b2005cce70a96231c004c6e5011d000600080090dfa259c68b8d87006a1c0c00280110752019400584af14ca0c6436581f703e6028443882570eaa1c7c45180f50e060ae409782b502bd002e00080090dfa259c68b803516ae361c381800500220ea40328ba10126262c16f888319260cf433e8ca30ef613f456788710262100c4234009800a004c00481950032005400588af017221c2004c01111460014452801310e20004457885d09721c8c42382c900e60022009c0110026005400580191a6200141d4801f01b61f0c4aa87cb0f0e1f246618065004226ec00d8187114a22bc42384b903ba125c03d829f08aa0134146837d07b20984594401b802200040098ec10b2a005400580191a6200141d4801f01b61f0c4aa801b00ca2184435804703ba1154024838f02490086009885d0022004c00a800b003234c400283a9003e036c3e58787108e061c03d829f00660a341a283430cf2098413181d2803f001466b401b800a335c00980150016006469880050026004400080150016330c38183a901b61f1441b8d7d055a06f470b832d15c60c043f88ce306dd002e0058000802715e4000801317e20a0a009c57900021a44245801305060ab4381824b094a06b40a28409032637fc1118aae80330044451400b8916015a000c0010022224c45188471a620014452807b066e0b8437186e702b222b2000c0111146000403988ad0c3a001400883a900ca224c4528a8f066e142460288350016168c2bc820910e22f44457400b914a0a0c454854b006e066c003c1cb10e100062458011000a000415980070dfe1a7c0698035189e224c002885d05360194452859f17d620dc3fa81111151001e4568893066e217430e829b19ae331441b87810fea0482000c005000222b400381a310e9001e44980df10b900060028011075200d400088af000e152c449808510e1001e00d8082800300d400a8011000a167c0038933126a14cc2bb83790b9a002c5b48001115d002e095803509160044002800b012e039427b8653028e0572005c00b065e00b456081048003018c6618883021a0004028877f106a25c41f08d42800f122c37f859f0d3e0a4c00280351986004440c80190b9a009c30080070432012454c82db192622bc713810d00c601445e340198b3e1bfc0088575003207bc19981730862002c1d040079032122c37f859f0d3e00d400a80050c1e180c0958173012e01dc00381051106324c5b4802f115d006637f859f130e206401a80110aea197c1d086170136002c0b980950095004624280110032167c00f8021005201cc01280a30aea08b41ce800d011a118a014c021003e004400c859f031a0a4c37f8035090a0014009891100de009c30784e708c6014c07180dd0a92194c217865509fa14640d3820f02fa220c5b483cd0e0a1dfc00088708043007c4388005003200442428bf1006a22bc014885d0b3e06341498cc304ae243c3bf8781000220dc4418021114a36bc29b4029800a007c008848517e20cf4441802116ea00d4661802910e21a0c45580cd0aa619f2014c01f10e21e1c242801117e2044c00c859f031a0a4c423885d00f60d2a010c01f002200642cf800502a200f429988190211007e00c8011090a11a40c140198022006401486ff017a001401a8cc3090a007c0f082ad0b2a00ac0c380211ba609ec0a687cf115222bc42380cd0a9619fc14f8031033208a41b78377065a04042928c0f035500c6002875f0eba066c47788830f5200ca010c48508d2004437f800511f60c4c05381a10042049c1b58ccb0a3100ae008801910ba00a62d282b10319007e42e88a9030e004476086ff003202f40548005006a330c4578893114a19fc19b86e3030a04da00cc011006a0064257801f00e6044c045401f802200d46cc800519861214014835317e200ac2208871003e211c12b807b1152152c33e8787051a061c42e4029802200d4014854b19ce234c44d82ff109d00a601d8019182612bc00880351b3200146618029005621bc42285090882095c61c873d065a2da43e88a0912ad00a601a8871066e366412b802900f62b7c42a86e3139100a619b80f1005100660028011006a330c2428463009200640188113112500c60028011006a330c24284630092006401584411b322eec01f886f113600ec42282570a9601ec018867c807f12142318bbb000a004401a8cc3009200640158d9917e221c4220801f04ae001401a8cc3007e01ec41f884f02ae152c25e403f84ae001401a8cc30062141c33e403184ae1dec3c3826f05162d1c16f832d05ae) (ReplayFast.packedGroup 5 0x12bc57e84b508c611844268067071e005c463802717260e7c106800d0382008a00bc55d0a96399c39d8bf1002e1f943ea88628013000c341800b04ae00140038cc300022c4403d82990012006c24088a680131b84004401b888211d426087c30f961f343c3858705190056341825708822cec03d848106b2004426087c30a96187441287c9029d004e001800b000a001c661800105e60d4c5888d8311462c5445380c70882266c12b8683047600442ab854b0e8a1c4453582110e710046370844113921f3439e83450f861f7441a83590181000e00280031149002e00288a4800721c40018a5b000e22bc0028007198600040018d1516221b4441b87c5001611ec58a801106b2229a008c001000e3454156801107ee15e401c4011986a34d4034852106a9002e0028007198600040018d1516221b4441b87c5106a110455c88ad001600445aa80690912080416040118f92209403282f314421ae435e8499092e178c2f080c50702101c1d3400b800a000458880da8007001c0018ec50013000445340038002229c31c8005000e330c0008b1100121b4441b88350f8a0d64457884702f601944518b150005002638082ad088200140038cc300022c4430b88af1b5e12d400487c30fba20d41ac89ad12f6211c441832d1a6a0c041b88b1516c9002625a8005000e330c0008b11104a1f2424b83b5160a170c19485cd00ca2a4a003c00904ae097c0034009800a002435588a4801300d400280011622002474a8d1d106e002c03283a90e7a00445888e951a3a20dc1d480650e7a228c45388a5096221c42a58744802300d400e80011d2a00144568b111a3a20ec3f088370f8a1e043dd85570aaa152c0d88065118e0cd445a847d12b2109c4f6807d1651002e01a8009000a00045888e951a3a20dc3c0800b003a0044227810b0023122415982c116aa1b1409f400b8012034c00088a70012224c0088013000a000401a88ad0c3a2c440048e951a3a20dc008866d0f022ffc335883d0e4220ec41c8847114a21c42448c71179a095414a80df0312062c03e800b10ba2cbc2d182bb0d3e268c1c7801514461cd41c383b70e5208bc1674015800a22940008b1108021094207838b077622ac0138e46802300d400480d3000a00045888e951a3a20dc008873d089620f439087810eea22b400a887711320d7400d8633052a037c03e873f03721c24505827105e2016200ac8710e7a1e043ba80011d2a0014588801500371f143c085570aaa1c2c03e801985ca11e200ac0b30c66112c145807d11261cfc0dc800b00b209c448787088023347441e872110761f8441b87810eea006422084450886)) (q (ReplayFast.packedGroup 4 0xbd417b800b10ea22c4159847d1c9609f2005c001000e000c6ed8005198620d441282f300ca1af416f888307521f245888499092e027c1ee82d706be0d3c07580a50002001400382f30752019441a80031bb6330c131807d002e1f32004c0010006001c0368ddb000a330c588800d0012002c007887705fe2262007c43f096a0054437400d8002000c085884c801709a400080070006376c002807b0012229c21f848117d21f1441b8088801322f421f88968007001c4578001002600245d18d83000a001c661800b0882003c4cd800304ae0004588868304762cec1a9800d003201fc03e801b04221ce438885570022229a007c0030d0600140008b1104ae002c2208b3b0012004c0038cc308f6003400c807f00fa006c368821107ae263c30b87390e4e22b408c800f003a167c08f8846803b2174454813b02a61d7a00dc683106e20d439e88250f92111c2ab86b90d7a125c38882fb05f20f74396401980061a0c00280011622095c00584411676003445386830882095c0028007198601e444180170f9a1d5439e88350f5e20a45e44017888200140008b11002e1f0c41a8c7908f1005e2208005000e330c0008b11104a1f2435e849905be027c5dc82d7106e0cb43c087c500310036004801300061a0c005844104ae00140038cc30002) (ReplayFast.packedGroup 2 0x1c4578001114e000c4498007000a330c63e8835104a002c0068009096a29644384009801a00242448001000e000c6ed8005198621d451880ed045500360048489000e0004027809c801731f441a8825106e1eec0048001000e000c6ed800519862c4403282f3144a273435e8a5905be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1473396 : (runProg 6 (evenMask 217) (s1473396,get4 s1473396 0) p1473396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  intro h36 h60 h100 h123
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z4065 u36 36) u91 91) u100 100)
  have u43 := (R (R (R Z4103 u36 36) u100 100) u107 107)
  have u51 := (R (R (R Z4107 u36 36) u100 100) u115 115)
  have u63 := (R (R (R Z4112 u36 36) u100 100) u127 127)
  have good : Claims4 f s1473396 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1116 7),Z1958,Z2791⟩,⟨⟨Z501,Z4077,Z501,Z501⟩,(R (R Z1320 u89 89) u122 122),(R u43 Z2230 43),(R u57 Z2952 57)⟩,⟨(R u71 Z720 71),Z1508,(R u63 Z2385 63),(R u124 Z3308 124)⟩,⟨(R u51 Z902 51),(R u1 Z1653 1),(R u51 Z2601 51),Z3575⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3868,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),Z2005,(R u63 Z2814 63)⟩,⟨⟨Z590,Z4100,Z590,Z590⟩,Z1386,Z2317,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z769,Z1528,Z2456,Z3339⟩,⟨Z989,(R (R Z1741 u66 66) u100 100),Z2686,Z3627⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4016,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,(R u57 (R u43 Z2076 43) 57),Z2884⟩,⟨⟨(R u6 Z635 6),Z4135,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,Z2341,Z3183⟩,⟨(R u1 Z811 1),(R u63 Z1550 63),Z2483,Z3415⟩,⟨Z1037,(R Z1875 u5 5),Z2742,Z3716⟩⟩,⟨⟨⟨Z454,Z4039,Z454,Z454⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2164 u105 105) u122 122),Z2908⟩,⟨(R u70 Z674 70),Z1482,Z2365,(R u63 Z3267 63)⟩,⟨Z873,Z1617,Z2548,Z3512⟩,⟨(R u6 Z1073 6),(R u6 Z1920 6),Z2767,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1124 7),(R u7 Z1976 7),Z2796⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z4082,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R (R u27 Z1344 27) u59 59),(R u124 Z2265 124),(R u57 Z2956 57)⟩,⟨(R u71 Z727 71),Z1512,(R u63 (R u43 Z2394 43) 63),Z3317⟩,⟨(R u51 (R u27 Z913 27) 51),(R u65 Z1670 65),(R u51 Z2610 51),Z3589⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3876,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1163,(R (R Z2033 u8 8) u36 36),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z607,(R (R Z4106 u36 36) u100 100),Z607,Z607⟩,Z1412,(R Z2326 u125 125),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z777,Z1532,Z2462,Z3372⟩,⟨Z1001,(R (R Z1745 u66 66) u100 100),Z2700,Z3661⟩⟩,⟨⟨⟨Z421,Z4021,Z421,Z421⟩,Z1204,(R u57 Z2083 57),Z2891⟩,⟨⟨(R u6 Z644 6),Z4142,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1453,Z2346,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u65 Z830 65),Z1563,Z2487,Z3441⟩,⟨Z1045,Z1884,(R (R Z2751 u113 113) u125 125),Z3722⟩⟩,⟨⟨⟨Z463,Z4044,Z463,Z463⟩,Z1269,(R Z2169 u122 122),(R u57 Z2915 57)⟩,⟨Z682,Z1488,Z2369,(R u63 Z3274 63)⟩,⟨Z880,Z1625,Z2565,Z3521⟩,⟨(R u70 Z1089 70),(R u6 Z1925 6),Z2776,Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3835,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1130 7),(R u71 Z1988 71),Z2802⟩,⟨⟨Z566,Z4088,Z566,Z566⟩,(R (R u27 Z1348 27) u59 59),Z2280,(R u124 (R u123 Z3086 123) 124)⟩,⟨Z735,Z1517,(R u63 (R u43 Z2401 43) 63),Z3321⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1701,(R (R u51 Z2619 51) u59 59),Z3598⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3880,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1174,Z2051,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z616,Z4114,Z616,Z616⟩,(R u124 Z1416 124),Z2330,(R u57 Z3123 57)⟩,⟨(R Z786 u72 72),(R u63 Z1538 63),Z2466,Z3378⟩,⟨Z1013,(R (R (R (R Z1796 u67 67) u100 100) u107 107) u115 115),Z2721,Z3689⟩⟩,⟨⟨⟨Z433,Z4027,Z433,Z433⟩,(R Z1213 u72 72),Z2130,Z2898⟩,⟨⟨(R u6 Z651 6),Z4149,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2356,(R u63 (R Z3232 u59 59) 63)⟩,⟨Z854,(R (R Z1586 u91 91) u127 127),(R u57 Z2497 57),Z3469⟩,⟨(R Z1054 u69 69),Z1895,Z2755,Z3737⟩⟩,⟨⟨⟨(R Z471 u66 66),(R (R Z4051 u36 36) u100 100),(R Z471 u66 66),(R Z471 u66 66)⟩,Z1293,(R u43 Z2185 43),(R u57 Z2923 57)⟩,⟨(R u7 Z694 7),Z1493,Z2376,Z3284⟩,⟨Z889,Z1636,Z2583,Z3563⟩,⟨(R u70 Z1097 70),(R u70 Z1941 70),Z2782,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3841,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1146 71),(R u71 Z2000 71),(R u51 Z2807 51)⟩,⟨⟨Z577,Z4094,Z577,Z577⟩,(R u27 Z1378 27),Z2299,(R u124 Z3096 124)⟩,⟨Z758,Z1522,(R (R Z2434 u107 107) u127 127),Z3331⟩,⟨Z973,Z1724,(R u51 Z2651 51),Z3615⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3884,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1190,(R u57 (R u43 Z2067 43) 57),Z2859⟩,⟨⟨(R Z627 u69 69),Z4119,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u124 Z1420 124),Z2335,Z3179⟩,⟨Z792,(R u63 Z1543 63),Z2472,Z3385⟩,⟨(R Z1028 u5 5),Z1860,Z2726,Z3708⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4034,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1223 57),Z2141,Z2903⟩,⟨⟨(R u70 Z667 70),Z4163,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),Z2360,(R u63 (R Z3236 u59 59) 63)⟩,⟨Z863,Z1609,(R u57 Z2505 57),Z3491⟩,⟨(R u6 Z1063 6),(R u6 Z1912 6),Z2760,Z3756⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4056,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1312,(R (R u43 Z2196 43) u59 59),(R u57 Z2927 57)⟩,⟨(R u7 Z703 7),Z1499,Z2380,Z3304⟩,⟨(R Z896 u66 66),Z1640,(R Z2590 u113 113),Z3569⟩,⟨(R u70 Z1103 70),(R u70 Z1949 70),Z2786,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1118 7),(R u7 Z1967 7),Z2792⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z4078 u36 36) u100 100),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1321 u122 122),Z2236,(R u57 Z2953 57)⟩,⟨(R u71 Z721 71),Z1509,(R u63 (R u43 Z2388 43) 63),(R u124 Z3309 124)⟩,⟨(R u27 Z903 27),(R u1 Z1656 1),(R u51 Z2604 51),Z3577⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3873,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1155 71),Z2011,(R u63 Z2815 63)⟩,⟨⟨Z599,(R (R Z4102 u36 36) u100 100),Z599,Z599⟩,Z1387,(R (R Z2323 u105 105) u125 125),(R u57 Z3110 57)⟩,⟨Z771,Z1529,Z2458,Z3341⟩,⟨Z996,(R (R Z1742 u66 66) u100 100),(R u124 Z2688 124),Z3632⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4018,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,(R u57 (R u43 Z2078 43) 57),Z2886⟩,⟨⟨(R u6 Z638 6),Z4136,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,Z2342,Z3198⟩,⟨Z814,(R u63 (R u27 Z1552 27) 63),Z2484,Z3417⟩,⟨Z1039,Z1879,(R (R Z2747 u113 113) u125 125),Z3718⟩⟩,⟨⟨⟨Z457,Z4040,Z457,Z457⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2166 u105 105) u122 122),Z2909⟩,⟨(R u70 Z676 70),Z1485,Z2366,(R u63 Z3268 63)⟩,⟨Z875,Z1618,Z2551,Z3515⟩,⟨(R u6 Z1074 6),(R u6 Z1921 6),Z2768,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1126 7),(R u7 Z1977 7),Z2797⟩,⟨⟨Z527,Z4083,Z527,Z527⟩,(R (R u27 Z1345 27) u59 59),(R u124 Z2268 124),(R u124 (R u123 Z3083 123) 124)⟩,⟨(R u71 Z729 71),Z1513,(R u63 Z2396 63),Z3318⟩,⟨(R u51 (R u27 Z916 27) 51),(R u65 Z1673 65),(R (R u51 Z2615 51) u59 59),Z3591⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3877,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1168,(R (R Z2034 u8 8) u36 36),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z610,(R (R Z4108 u36 36) u100 100),Z610,Z610⟩,Z1413,(R (R Z2327 u105 105) u125 125),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z778,Z1533,Z2463,Z3373⟩,⟨Z1002,Z1746,Z2702,Z3663⟩⟩,⟨⟨⟨Z424,Z4023,Z424,Z424⟩,Z1207,Z2117,Z2892⟩,⟨⟨(R u6 Z647 6),Z4143,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1454,Z2348,(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1582 u91 91) u127 127),(R u57 (R u51 Z2490 51) 57),Z3443⟩,⟨Z1048,Z1886,(R (R Z2752 u113 113) u125 125),Z3724⟩⟩,⟨⟨⟨Z466,Z4046,Z466,Z466⟩,Z1275,(R u43 Z2174 43),(R u57 Z2916 57)⟩,⟨Z686,Z1490,Z2371,Z3278⟩,⟨Z882,Z1627,Z2566,Z3522⟩,⟨(R u70 Z1091 70),(R u70 Z1935 70),Z2777,Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3837,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1139 71),(R u71 Z1993 71),Z2804⟩,⟨⟨Z569,(R (R Z4090 u36 36) u100 100),Z569,Z569⟩,Z1375,Z2283,(R u124 (R u123 Z3087 123) 124)⟩,⟨Z739,Z1518,Z2410,Z3323⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1710,(R (R u51 Z2620 51) u59 59),Z3602⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3881,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1178,(R (R Z2059 u72 72) u100 100),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z619,Z4115,Z619,Z619⟩,(R u124 Z1417 124),Z2331,(R u57 Z3124 57)⟩,⟨(R Z787 u72 72),(R u27 Z1539 27),Z2468,Z3380⟩,⟨Z1019,(R (R (R (R Z1797 u67 67) u100 100) u107 107) u115 115),Z2722,Z3690⟩⟩,⟨⟨⟨Z437,Z4028,Z437,Z437⟩,(R Z1214 u72 72),Z2135,Z2899⟩,⟨⟨(R u6 Z653 6),Z4151,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,Z2357,(R u63 (R Z3233 u59 59) 63)⟩,⟨Z856,Z1587,(R u57 (R u51 Z2499 51) 57),Z3472⟩,⟨(R Z1055 u69 69),(R Z1900 u69 69),Z2757,Z3739⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4052,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1294,(R (R u43 Z2191 43) u59 59),(R u57 Z2924 57)⟩,⟨(R u7 Z695 7),Z1494,Z2377,(R u124 Z3301 124)⟩,⟨(R Z892 u66 66),Z1637,Z2586,Z3564⟩,⟨(R u70 Z1099 70),(R u70 Z1944 70),Z2783,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3854,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1148 71),(R u71 Z2002 71),(R u63 Z2808 63)⟩,⟨⟨Z578,Z4095,Z578,Z578⟩,(R u27 Z1380 27),Z2304,(R u124 Z3097 124)⟩,⟨(R Z760 u8 8),Z1523,Z2435,Z3333⟩,⟨Z975,Z1725,(R u51 Z2654 51),Z3616⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3885,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1191,(R u57 Z2070 57),Z2880⟩,⟨⟨(R Z628 u69 69),Z4121,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u124 Z1421 124),Z2337,Z3180⟩,⟨(R u1 Z795 1),(R u63 Z1544 63),Z2476,Z3386⟩,⟨Z1032,Z1866,Z2729,Z3710⟩⟩,⟨⟨⟨Z450,Z4035,Z450,Z450⟩,(R u57 Z1225 57),Z2154,Z2904⟩,⟨(R u70 Z668 70),(R (R Z1479 u89 89) u125 125),Z2361,(R u63 (R Z3237 u59 59) 63)⟩,⟨(R Z866 u2 2),Z1610,(R u57 Z2506 57),Z3495⟩,⟨(R u6 Z1067 6),(R u6 Z1914 6),Z2761,Z3758⟩⟩,⟨⟨⟨(R u43 (R u27 Z484 27) 43),Z4058,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R (R Z1317 u89 89) u122 122),Z2223,(R u57 Z2928 57)⟩,⟨(R u7 Z706 7),Z1500,Z2381,Z3305⟩,⟨(R Z897 u66 66),(R u1 Z1644 1),(R (R Z2591 u113 113) u122 122),Z3570⟩,⟨Z1105,(R u70 Z1950 70),Z2787,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3826,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1120 7),(R u7 Z1968 7),Z2793⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z4079,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R u27 Z1334 27),(R u124 Z2261 124),(R u57 Z2954 57)⟩,⟨(R u71 Z723 71),Z1510,(R u63 Z2390 63),Z3310⟩,⟨(R u51 Z905 51),(R u1 Z1659 1),(R u51 Z2606 51),Z3578⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3874,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1156 71),Z2019,(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨(R Z601 u5 5),(R (R Z4104 u36 36) u100 100),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,(R Z2324 u105 105),(R u57 Z3111 57)⟩,⟨Z772,Z1530,Z2459,Z3351⟩,⟨Z999,(R (R Z1743 u66 66) u100 100),(R u124 Z2691 124),Z3635⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4019,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,(R u57 (R u43 Z2080 43) 57),Z2887⟩,⟨⟨(R u6 Z641 6),Z4138,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1450,Z2343,Z3200⟩,⟨(R u65 Z821 65),(R u63 (R u27 Z1553 27) 63),Z2485,Z3420⟩,⟨Z1041,Z1880,(R (R Z2748 u113 113) u125 125),Z3719⟩⟩,⟨⟨⟨Z459,Z4041,Z459,Z459⟩,(R u57 Z1234 57),(R (R Z2167 u105 105) u122 122),Z2910⟩,⟨(R u70 Z677 70),Z1486,Z2367,(R u63 Z3272 63)⟩,⟨Z876,Z1621,Z2562,Z3517⟩,⟨(R u6 Z1077 6),(R u6 Z1923 6),Z2770,Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3830,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1127 7),(R u7 Z1978 7),Z2800⟩,⟨⟨Z528,Z4085,Z528,Z528⟩,(R (R u27 Z1346 27) u59 59),(R (R Z2271 u100 100) u107 107),(R u124 (R u123 Z3084 123) 124)⟩,⟨(R u71 Z730 71),Z1514,(R u63 Z2398 63),Z3319⟩,⟨Z925,(R (R Z1687 u105 105) u113 113),(R (R u51 Z2616 51) u59 59),Z3593⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3878,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1170,Z2040,Z2835⟩,⟨⟨Z612,(R (R Z4109 u36 36) u100 100),Z612,Z612⟩,(R u124 Z1414 124),(R (R Z2328 u105 105) u125 125),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z781,Z1534,Z2464,Z3375⟩,⟨Z1003,(R u51 (R u43 Z1760 43) 51),Z2707,Z3665⟩⟩,⟨⟨⟨Z425,Z4024,Z425,Z425⟩,(R Z1210 u72 72),Z2124,Z2896⟩,⟨⟨(R u6 Z648 6),Z4145,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1456,Z2351,(R (R Z3207 u122 122) u125 125)⟩,⟨Z845,(R (R Z1583 u91 91) u127 127),(R u57 Z2493 57),Z3445⟩,⟨(R Z1051 u69 69),Z1889,Z2753,Z3733⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4049,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1291,(R u43 Z2179 43),(R u57 Z2917 57)⟩,⟨(R u7 Z688 7),Z1491,Z2372,Z3279⟩,⟨Z884,Z1634,Z2579,Z3524⟩,⟨(R u70 Z1093 70),(R u70 Z1938 70),Z2780,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3839,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1142 71),(R u71 Z1994 71),Z2805⟩,⟨⟨Z574,Z4091,Z574,Z574⟩,(R u27 Z1376 27),Z2285,(R u124 (R u123 Z3088 123) 124)⟩,⟨Z749,Z1519,Z2412,Z3325⟩,⟨Z951,(R (R Z1715 u2 2) u36 36),Z2647,Z3613⟩⟩,⟨⟨⟨Z368,Z3882,Z368,Z368⟩,Z1181,(R (R Z2060 u72 72) u100 100),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z622,Z4116,Z622,Z622⟩,Z1418,Z2332,Z3158⟩,⟨(R Z789 u72 72),(R u27 Z1540 27),Z2470,Z3382⟩,⟨Z1022,Z1852,Z2723,Z3696⟩⟩,⟨⟨⟨Z440,Z4030,Z440,Z440⟩,(R Z1215 u72 72),Z2138,Z2901⟩,⟨⟨(R u70 Z661 70),Z4158,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1476 u89 89) u125 125),Z2358,(R u63 (R Z3234 u59 59) 63)⟩,⟨Z858,Z1589,(R u57 (R u51 Z2502 51) 57),Z3486⟩,⟨(R Z1056 u69 69),(R Z1901 u69 69),Z2758,Z3746⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4054,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1307,(R (R u43 Z2193 43) u59 59),(R u57 Z2925 57)⟩,⟨(R u7 Z697 7),Z1496,Z2378,(R u124 Z3302 124)⟩,⟨(R Z894 u66 66),Z1638,(R (R Z2588 u113 113) u122 122),Z3566⟩,⟨(R u70 Z1100 70),(R u70 Z1946 70),Z2784,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3861,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R u71 Z2003 71),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z579,Z4097,Z579,Z579⟩,(R u27 Z1381 27),Z2306,(R u124 Z3098 124)⟩,⟨(R Z761 u8 8),Z1525,Z2437,Z3335⟩,⟨Z981,Z1727,Z2660,Z3619⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3886,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1193,(R u57 Z2072 57),Z2881⟩,⟨⟨(R Z630 u69 69),Z4132,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1422 u91 91),Z2339,Z3181⟩,⟨(R u1 Z798 1),(R u63 (R u27 Z1547 27) 63),Z2479,Z3388⟩,⟨Z1034,Z1869,Z2730,Z3712⟩⟩,⟨⟨⟨Z451,(R (R Z4036 u36 36) u100 100),Z451,Z451⟩,(R u57 Z1226 57),Z2158,Z2906⟩,⟨(R u70 Z670 70),(R (R Z1480 u89 89) u125 125),Z2362,Z3264⟩,⟨(R Z868 u2 2),Z1612,Z2541,Z3508⟩,⟨(R u6 Z1069 6),(R u6 Z1915 6),Z2764,Z3759⟩⟩,⟨⟨⟨(R u43 (R u27 Z490 27) 43),Z4059,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R (R Z1318 u89 89) u122 122),(R u43 Z2224 43),(R (R u57 Z2929 57) u59 59)⟩,⟨(R u71 Z714 71),Z1502,Z2382,Z3306⟩,⟨Z898,(R u1 Z1647 1),(R (R Z2592 u113 113) u122 122),Z3572⟩,⟨Z1110,(R u70 Z1951 70),Z2788,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1122 7),(R u7 Z1971 7),Z2794⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z4081,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R u27 Z1336 27),Z2262,(R u57 Z2955 57)⟩,⟨(R u71 Z726 71),Z1511,(R u63 Z2392 63),(R Z3314 u127 127)⟩,⟨(R u51 (R u27 Z907 27) 51),Z1661,(R u51 Z2607 51),Z3579⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3875,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1158,Z2025,(R u63 Z2821 63)⟩,⟨⟨(R Z602 u5 5),(R (R Z4105 u36 36) u100 100),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1392,(R (R Z2325 u105 105) u125 125),(R u57 Z3112 57)⟩,⟨Z775,Z1531,Z2460,Z3353⟩,⟨Z1000,(R Z1744 u66 66),(R (R Z2696 u100 100) u115 115),Z3641⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z4020 u36 36) u100 100),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,(R u57 Z2081 57),Z2888⟩,⟨⟨(R u6 Z642 6),Z4140,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1451,Z2345,Z3204⟩,⟨(R u65 Z824 65),Z1562,Z2486,Z3433⟩,⟨Z1043,Z1883,(R Z2750 u125 125),Z3721⟩⟩,⟨⟨⟨Z460,Z4043,Z460,Z460⟩,(R u57 Z1235 57),(R (R Z2168 u105 105) u122 122),Z2911⟩,⟨(R u70 Z679 70),Z1487,Z2368,(R u63 Z3273 63)⟩,⟨Z878,Z1624,Z2563,Z3519⟩,⟨(R u70 Z1086 70),(R u6 Z1924 6),Z2771,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3833,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1129 7),Z1979,Z2801⟩,⟨⟨Z551,Z4086,Z551,Z551⟩,(R (R u27 Z1347 27) u59 59),Z2276,(R u124 (R u123 Z3085 123) 124)⟩,⟨(R u71 Z732 71),Z1516,(R u63 (R u43 Z2399 43) 63),Z3320⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1693,(R (R u51 Z2618 51) u59 59),Z3596⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3879,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1172,Z2045,Z2836⟩,⟨⟨Z613,(R (R Z4111 u36 36) u100 100),Z613,Z613⟩,Z1415,Z2329,(R u57 Z3122 57)⟩,⟨Z784,(R u27 Z1535 27),Z2465,Z3376⟩,⟨Z1004,(R u51 (R u43 Z1763 43) 51),Z2713,Z3686⟩⟩,⟨⟨⟨Z431,Z4025,Z431,Z431⟩,(R Z1212 u72 72),Z2126,Z2897⟩,⟨⟨(R u6 Z650 6),Z4148,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,Z2353,(R (R Z3209 u122 122) u125 125)⟩,⟨Z847,(R (R Z1585 u91 91) u127 127),(R u57 Z2496 57),Z3446⟩,⟨(R Z1053 u69 69),Z1892,Z2754,Z3735⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4050,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1292,(R u43 Z2183 43),(R u57 Z2918 57)⟩,⟨(R u7 Z691 7),Z1492,Z2374,Z3280⟩,⟨Z886,Z1635,Z2580,Z3546⟩,⟨(R u70 Z1095 70),(R u70 Z1940 70),Z2781,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3840,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),(R u71 Z1999 71),Z2806⟩,⟨⟨Z575,Z4093,Z575,Z575⟩,(R u27 Z1377 27),Z2297,(R u124 Z3095 124)⟩,⟨Z755,Z1520,(R (R Z2433 u107 107) u127 127),Z3327⟩,⟨Z952,(R (R Z1716 u2 2) u36 36),(R u51 Z2648 51),Z3614⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3883,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1184 u8 8),(R (R Z2063 u72 72) u100 100),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z625,Z4118,Z625,Z625⟩,(R u124 Z1419 124),Z2333,Z3178⟩,⟨(R Z791 u72 72),(R u63 (R u27 Z1541 27) 63),Z2471,Z3384⟩,⟨(R Z1027 u5 5),Z1857,Z2724,Z3707⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4032,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 (R u27 Z1220 27) 57),Z2140,Z2902⟩,⟨⟨(R u70 Z664 70),Z4160,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1477 u89 89) u125 125),Z2359,(R u63 Z3235 63)⟩,⟨Z860,Z1598,(R u57 (R u51 Z2503 51) 57),Z3488⟩,⟨(R u6 Z1060 6),(R u6 Z1909 6),Z2759,Z3749⟩⟩,⟨⟨⟨Z474,Z4055,Z474,Z474⟩,Z1309,(R (R u43 Z2194 43) u59 59),(R u57 Z2926 57)⟩,⟨(R u7 Z701 7),Z1497,Z2379,(R u124 Z3303 124)⟩,⟨(R Z895 u66 66),Z1639,(R (R Z2589 u113 113) u122 122),Z3568⟩,⟨(R u70 Z1102 70),(R u70 Z1947 70),Z2785,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3866,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R u71 Z2004 71),(R u51 Z2812 51)⟩,⟨⟨Z580,Z4098,Z580,Z580⟩,(R u27 Z1383 27),Z2311,(R u124 (R Z3104 u122 122) 124)⟩,⟨Z768,Z1526,Z2444,Z3337⟩,⟨Z987,Z1736,(R u124 Z2684 124),Z3620⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4015,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1194,(R u57 Z2074 57),Z2883⟩,⟨⟨Z633,Z4133,Z633,Z633⟩,Z1428,Z2340,Z3182⟩,⟨(R u1 Z806 1),(R u63 Z1549 63),Z2482,Z3412⟩,⟨Z1035,(R Z1874 u5 5),Z2736,Z3713⟩⟩,⟨⟨⟨Z453,Z4037,Z453,Z453⟩,(R u57 (R u27 Z1229 27) 57),Z2161,Z2907⟩,⟨(R u70 Z673 70),Z1481,Z2363,(R u63 Z3266 63)⟩,⟨Z872,Z1614,Z2547,Z3509⟩,⟨(R u6 Z1071 6),(R u6 Z1918 6),Z2766,Z3760⟩⟩,⟨⟨⟨(R u43 (R u27 Z493 27) 43),Z4061,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R (R Z1319 u89 89) u122 122),(R u43 Z2227 43),(R u57 Z2951 57)⟩,⟨(R u71 Z717 71),Z1505,(R u43 Z2383 43),(R u124 Z3307 124)⟩,⟨(R u27 Z900 27),(R u1 Z1650 1),(R u51 Z2600 51),Z3574⟩,⟨(R u7 Z1113 7),Z1952,Z2790,Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1473396 ok1473396)
