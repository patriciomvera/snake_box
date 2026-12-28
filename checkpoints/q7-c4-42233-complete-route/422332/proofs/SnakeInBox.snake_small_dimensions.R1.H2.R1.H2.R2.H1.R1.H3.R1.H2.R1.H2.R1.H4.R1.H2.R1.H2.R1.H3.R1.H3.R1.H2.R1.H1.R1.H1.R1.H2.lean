import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 17047486560) (lf 56628540137507) (lf 56628540137507)) (lf 13624729795) (lf 53332690051153)) (node (node (lf 1433759) (lf 1523717) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 119311039013061) (lf 66527500509225)) (node (node (lf 1253401) (lf 1785873) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 132506252353737) (lf 1892535)) (node (node (lf 12819095707) (lf 131953610063926) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 119311307448473) (lf 3383707))) (node (node (node (lf 73733) (lf 3539287) (lf 73733) (lf 73733)) (lf 1384489) (lf 125907571876035) (lf 141302345441441)) (node (node (lf 10134659219) (lf 16107217008) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 120410282221763) (lf 136905372803241)) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542169) (lf 120960776315076) (lf 141304224522429)) (node (node (lf 106113677910169) (lf 116561118134336) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211759) (lf 122060489179290) (lf 3326223))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (lf 128104984289445) (lf 47834058006599) (lf 130307497435301)) (node (node (lf 117108257235091) (lf 13422878792) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 15906480325) (lf 1135039063399366828)) (node (node (lf 981886983818403986) (lf 12483625000) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288703145) (lf 53332287348821) (lf 141304359002361)) (node (node (lf 1351717) (lf 136352864600136) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 139103322218709) (lf 3391779))) (node (node (node (lf 1679505) (lf 3539321) (lf 1679505) (lf 1679505)) (lf 95669055742114) (lf 8486466154191170060422) (lf 66527500755045)) (node (node (lf 47832447000599) (lf 2080775) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 1712209) (lf 141303419314353)) (node (node (lf 12684861589) (lf 116560312827956) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 66526963769417) (lf 9482770504547611443392)) (node (node (lf 125905692565667) (lf 131955757547606) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744829) (lf 123710025195735) (lf 3359031)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 16913301604) (lf 100616656707747) (lf 100616656707747)) (lf 55530236715075) (lf 106390194929471084095537232)) (node (node (lf 1187857) (lf 14227767301) (lf 1187857) (lf 1187857)) (lf 401455) (lf 119310502109321) (lf 128108608659625)) (node (node (lf 84628054252200188107194376) (lf 15302008932) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855785096552431766) (lf 8855446076609906933904) (lf 1693423836756508760)) (node (node (lf 14966841503) (lf 12886425664) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 136903761928345) (lf 3293449))) (node (node (node (lf 1122437) (lf 3277151) (lf 1122437) (lf 1122437)) (lf 26940786647049) (lf 117111747322053) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 2080773) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 1679437) (lf 9150666052579048063144)) (node (node (lf 7969822190145161560200) (lf 116558433779736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953443865) (lf 990910679573102740) (lf 1153060608667254972)) (node (node (lf 123705863938201) (lf 126456722931776) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405487) (lf 1567305453124812828) (lf 3227925))) (node (node (node (lf 79791760533807327459983364) (lf 3457383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521225897) (lf 56630687948871) (lf 129757741613220)) (node (node (lf 117108525703317) (lf 14362402902) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 5436465223) (lf 925799)) (node (node (lf 6241394717) (lf 117659019165736) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 53332287348809) (lf 141304358969537)) (node (node (lf 55528357404707) (lf 14631469140) (lf 55528357404707) (lf 55528357404707)) (lf 9371810785588483047582) (lf 139103053717709) (lf 3211559))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 44535120453701) (lf 66527500755017)) (node (node (lf 84022336846697872777953286) (lf 12080783412) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366241058964) (lf 62127843418185) (lf 1085497268139327664)) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 123709622509781) (lf 3195139)) (node (node (lf 125906229469349) (lf 15034171488) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744801) (lf 140202833862871) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 16913317990) (lf 127005875314855) (lf 127005875314855)) (lf 46734412161093) (lf 106390194929469984315408416)) (node (node (lf 663569) (lf 1785861) (lf 663569) (lf 663569)) (lf 11879702699) (lf 8560262142083443769540) (lf 136904835915945)) (node (node (lf 88520954912905) (lf 16107315312) (lf 88520954912905) (lf 88520954912905)) (lf 31339772813337) (lf 1531274456747122756) (lf 13872528070709319761976)) (node (node (lf 53328528793625) (lf 1786042) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472861) (lf 122610379350219) (lf 3260685))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (lf 89464347826477860678565896) (lf 7822338331541218279556) (lf 57731139018789)) (node (node (lf 46731190542357) (lf 1187975) (lf 46731190542357) (lf 46731190542357)) (lf 91882494582086001678942224) (lf 14027432139) (lf 139104396091621)) (node (node (lf 120407060603027) (lf 125354526933016) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 1540282755513507862) (lf 141304358756543)) (node (node (lf 8265006124671624773776) (lf 17047224384) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372703) (lf 139103322218715) (lf 3408153))) (node (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560081976655523119240) (lf 118210990497987) (lf 6912794663)) (node (node (lf 7822122132367603810436) (lf 15301927012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 778319) (lf 7584145455)) (node (node (lf 85837127663781805736280084) (lf 131952670539816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 48934106505241) (lf 141304224751857)) (node (node (lf 55528894308389) (lf 131955623329876) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260897) (lf 9298167940976811344028) (lf 3178801))) (node (node (node (lf 385055) (lf 1187845) (lf 385055) (lf 385055)) (lf 12684992683) (lf 99135754527523827993837576) (lf 62129454227529)) (node (node (lf 100615582834835) (lf 12885426193) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973103861798) (lf 114912858317001) (lf 2089209)) (node (node (lf 4228112407) (lf 12483739702) (lf 4228112407) (lf 4228112407)) (lf 35738221977629) (lf 123709622509769) (lf 3285391)) (node (node (lf 8412526040113757855876) (lf 16644784248) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9445602264933595480224) (lf 122610245099679) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 17047617648) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926090784102505085681668) (lf 141302345490641)) (node (node (lf 1712273) (lf 15301910628) (lf 1712273) (lf 1712273)) (lf 12819226795) (lf 8560262142083443769480) (lf 132506789388457)) (node (node (lf 119307280490633) (lf 2080785) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023607) (lf 121510599237829) (lf 136904835801273)) (node (node (lf 53330676293661) (lf 16107651184) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401632412) (lf 122060556427466) (lf 3211535))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (lf 101716705222823) (lf 8412670172896167501956) (lf 195719848296484)) (node (node (lf 83418980732527781374738436) (lf 12214919222) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751783081) (lf 14027432133) (lf 139104396091565)) (node (node (lf 120409073901723) (lf 16912678936) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 14967054551) (lf 70926621089889)) (node (node (lf 11208532131) (lf 123158724870216) (lf 11208532131) (lf 11208532131)) (lf 105015911309487) (lf 121510733455517) (lf 3195163))) (node (node (node (lf 630829) (lf 3424633) (lf 630829) (lf 630829)) (lf 96218878664867) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 30238247673875) (lf 16107233392) (lf 30238247673875) (lf 30238247673875)) (lf 1387141674337476628) (lf 13893198023) (lf 13577380161131920359472)) (node (node (lf 14832345243) (lf 100067638165556) (lf 14832345243) (lf 14832345243)) (lf 9150449853405433495704) (lf 53332287332377) (lf 141304224686273)) (node (node (lf 95119098552483) (lf 14631485526) (lf 95119098552483) (lf 95119098552483)) (lf 96718788228421268288241712) (lf 53332690001999) (lf 3391797))) (node (node (node (lf 1695889) (lf 11275378728) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 128106595147973) (lf 57731139051561)) (node (node (lf 118209782161559) (lf 14227767313) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 132506252353743) (lf 2089191)) (node (node (lf 10805829783) (lf 14631223350) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 123709622493385) (lf 3449251)) (node (node (lf 30239724216359) (lf 126458870415456) (lf 30239724216359) (lf 30239724216359)) (lf 4765294659) (lf 8265145767599913156766) (lf 3391811))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 126459138850916) (lf 56628540203047) (lf 56628540203047)) (lf 111063963566275) (lf 53332690051105)) (node (node (lf 1695903) (lf 1523845) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 128107132035269) (lf 132506789404901)) (node (node (lf 84628054252200188107210772) (lf 1786001) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12819292327) (lf 8265082710607389065360) (lf 1761463)) (node (node (lf 14966579355) (lf 136351656640566) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 136903762026649) (lf 3178761))) (node (node (node (lf 172037) (lf 3195229) (lf 172037) (lf 172037)) (lf 26940786663461) (lf 117111747289283) (lf 9445746397716005191888)) (node (node (lf 10403094675) (lf 16644087928) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 120410416439491) (lf 132506789159081)) (node (node (lf 7969822190145161576596) (lf 12483493912) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023605) (lf 120960776315028) (lf 140754468831452)) (node (node (lf 123705863954585) (lf 14631305280) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211743) (lf 1810525) (lf 3522835))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (lf 128105521160357) (lf 56630687899719) (lf 129757943210180)) (node (node (lf 117108525670547) (lf 14227767303) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607917) (lf 15906611405) (lf 1080994217999302828)) (node (node (lf 1286173) (lf 105564391079976) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 48934106603593) (lf 141304359002353)) (node (node (lf 29139809902627) (lf 16913072200) (lf 29139809902627) (lf 29139809902627)) (lf 140200551833775) (lf 123709890928797) (lf 3522851))) (node (node (node (lf 1286277) (lf 3187075) (lf 1286277) (lf 1286277)) (lf 102266259734699) (lf 8486466157489772093574) (lf 57731273498697)) (node (node (lf 47830836371475) (lf 2080903) (lf 47830836371475) (lf 47830836371475)) (lf 103366442524836) (lf 53331750412361) (lf 132506789224625)) (node (node (lf 14832345237) (lf 14631206964) (lf 14832345237) (lf 14832345237)) (lf 104466222637226) (lf 53332287234073) (lf 9482761497348356702400)) (node (node (lf 125906229436579) (lf 136353804124246) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744825) (lf 123710025195727) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 17047519332) (lf 127004935774371) (lf 127004935774371)) (lf 46734412128323) (lf 106390194929471084095537184)) (node (node (lf 139273) (lf 14228168788) (lf 139273) (lf 139273)) (lf 4228243495) (lf 128106595131529) (lf 132506789404873)) (node (node (lf 88520954929301) (lf 15435874321) (lf 88520954929301) (lf 88520954929301)) (lf 1515577) (lf 8855446076609772716176) (lf 1693423836756508728)) (node (node (lf 1318945) (lf 13423296584) (lf 1318945) (lf 1318945)) (lf 106115557138589) (lf 9150593986187843240136) (lf 3178765))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (lf 89464347826477860678582308) (lf 125907840344261) (lf 9445746397715736690848)) (node (node (lf 29138736029715) (lf 2080901) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 5436448837) (lf 9150634525732254580904)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (lf 66524816023593) (lf 1761367) (lf 139104060407996)) (node (node (lf 123708011454617) (lf 131954281152576) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405471) (lf 1567303803253391388) (lf 3162391))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521160329) (lf 98530627489893313900199942) (lf 1062977070777794724)) (node (node (lf 117110136316053) (lf 1785863) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827497320592) (lf 6376005711) (lf 925775)) (node (node (lf 4093878293) (lf 14631108648) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 66526963769431) (lf 141304358904033)) (node (node (lf 55528894275619) (lf 123159530176596) (lf 55528894275619) (lf 55528894275619)) (lf 9371806279240076607646) (lf 139103053717661) (lf 3227943))) (node (node (node (lf 1679517) (lf 1105925) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 40136939708425) (lf 66527500754985)) (node (node (lf 84023517438318590189256710) (lf 12215001142) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163456660) (lf 62128917192781) (lf 1153054011597390000)) (node (node (lf 2214846487) (lf 136351522422836) (lf 2214846487) (lf 2214846487)) (lf 104466155389082) (lf 119311441764553) (lf 3219847)) (node (node (lf 125906229502117) (lf 15302606948) (lf 125906229502117) (lf 125906229502117)) (lf 7121298999747529801888) (lf 140202833862815) (lf 3195197)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 17047535718) (lf 100617059360931) (lf 100617059360931)) (lf 55530505183301) (lf 123710025212121)) (node (node (lf 1187977) (lf 1785989) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 101715631349909) (lf 16644186232) (lf 101715631349909) (lf 101715631349909)) (lf 66524279136309) (lf 12544200349672429617172) (lf 17249018089)) (node (node (lf 53330676293663) (lf 15033909344) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971885) (lf 122610379350171) (lf 3293453))) (node (node (node (lf 73735) (lf 3440993) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 8412634141899923931268) (lf 195720049893444)) (node (node (lf 46732801155093) (lf 10201653272) (lf 46732801155093) (lf 46732801155093)) (lf 97318524526761) (lf 13758980293) (lf 132507057823949)) (node (node (lf 120409073885339) (lf 126454038577176) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 1540279456911376406) (lf 17114587327)) (node (node (lf 1335331) (lf 116561655005256) (lf 1335331) (lf 1335331)) (lf 140200686117047) (lf 123709890977949) (lf 3424537))) (node (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118005452542083208) (lf 127007083520195) (lf 1612345848116068390)) (node (node (lf 7822230220957683957892) (lf 15435874311) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661720085) (lf 14027448523) (lf 843855)) (node (node (lf 10805813403) (lf 136350717116456) (lf 10805813403) (lf 10805813403)) (lf 9150449853405433594024) (lf 66526426882073) (lf 141304224751841)) (node (node (lf 55528894341157) (lf 136353669906516) (lf 55528894341157) (lf 55528894341157)) (lf 35738356162593) (lf 9298154428528259072156) (lf 3211569))) (node (node (node (lf 9961593105864873607174) (lf 1089553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218155) (lf 99135754527527676485877768) (lf 62129454227497)) (node (node (lf 118207768879251) (lf 12886089792) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973103861782) (lf 132505178595533) (lf 2040039)) (node (node (lf 6375596055) (lf 105565330604086) (lf 6375596055) (lf 6375596055)) (lf 1423172670715166748) (lf 123709622509721) (lf 3326211)) (node (node (lf 1368103) (lf 2064602) (lf 1368103) (lf 1368103)) (lf 9445602264933327044768) (lf 140202699612367) (lf 3440961)))) (node (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 16913465464) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 97926681079912863791333380) (lf 123710025113761)) (node (node (lf 1204243) (lf 15435874309) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 8560262142083443753096) (lf 136904835899593)) (node (node (lf 119309428007061) (lf 2080913) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 121510599237781) (lf 1153058409375531192)) (node (node (lf 53330676293657) (lf 16644522104) (lf 53330676293657) (lf 53330676293657)) (lf 9298010295745849426076) (lf 122060556427418) (lf 3244303))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (lf 128104984289447) (lf 1630279) (lf 130307766132933)) (node (node (lf 83418980840616371454885892) (lf 1523719) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849705) (lf 14832771277) (lf 139104127590605)) (node (node (lf 120409073868947) (lf 17046896664) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 14430036119) (lf 70926621089857)) (node (node (lf 11476967587) (lf 125357748158536) (lf 11476967587) (lf 11476967587)) (lf 105015911309471) (lf 139103053766861) (lf 3490077))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102816082665643) (lf 118211393151171) (lf 127558852591782)) (node (node (lf 47830433718291) (lf 16644104312) (lf 47830433718291) (lf 47830433718291)) (lf 1387139475112755220) (lf 14966972619) (lf 141303419347177)) (node (node (lf 10805813397) (lf 12483723316) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 66526426865737) (lf 141304224555201)) (node (node (lf 99517145063587) (lf 123159664394326) (lf 99517145063587) (lf 99517145063587)) (lf 96718788228421268288241696) (lf 53332690001951) (lf 3473717))) (node (node (node (lf 1302663) (lf 12080685108) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 110514274869385) (lf 66528037642313)) (node (node (lf 7895918115861830975622) (lf 14228267092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091735) (lf 123709085556937) (lf 2089175)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 136904298930389) (lf 3482023)) (node (node (lf 56628003282983) (lf 131956428636256) (lf 56628003282983) (lf 56628003282983)) (lf 177026070249539) (lf 9371954918371161194654) (lf 3195205))))) (node (node (node (node (node (lf 548883) (lf 3457353) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 131956697071716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 53332689952801)) (node (node (lf 1695919) (lf 12885991488) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 114912455598217) (lf 136904835916005)) (node (node (lf 84628054252196339615170568) (lf 15033171985) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819292311) (lf 8855378520966094717072) (lf 1144050660230742198)) (node (node (lf 12819095703) (lf 16912924726) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 136904298930377) (lf 3211529))) (node (node (node (lf 303109) (lf 3277149) (lf 303109) (lf 303109)) (lf 22542605918217) (lf 125907840311491) (lf 8302034753247350751392)) (node (node (lf 10403111059) (lf 2064389) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 113263389532354) (lf 136904835670185)) (node (node (lf 7969822186296669536392) (lf 105563317338136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119913) (lf 118761551593620) (lf 140754468831420)) (node (node (lf 123708011454623) (lf 123158187999296) (lf 123708011454623) (lf 123708011454623)) (lf 1432179870104141854) (lf 53332555767885) (lf 3178773))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (lf 128104447385737) (lf 47834057990211) (lf 129757943210148)) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607913) (lf 8707854109071898132676) (lf 1135039063399170220)) (node (node (lf 2214830101) (lf 109962437656616) (lf 2214830101) (lf 2214830101)) (lf 136902151184565) (lf 66526426882133) (lf 141304359002337)) (node (node (lf 55528088969251) (lf 17047289928) (lf 55528088969251) (lf 55528088969251)) (lf 7084410014100092207262) (lf 139103322218701) (lf 3178789))) (node (node (node (lf 1417349) (lf 3219847) (lf 1417349) (lf 1417349)) (lf 1417261) (lf 8486466157489704943750) (lf 57731273498665)) (node (node (lf 47832446984211) (lf 10201735192) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524820) (lf 62128917192783) (lf 1153054011597586640)) (node (node (lf 14832607389) (lf 125356405981236) (lf 14832607389) (lf 14832607389)) (lf 104466222637210) (lf 66526963769369) (lf 3162371)) (node (node (lf 99517413531813) (lf 16913186902) (lf 99517413531813) (lf 99517413531813)) (lf 106115691323553) (lf 140202833862875) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 131956831289446) (lf 100617059377319) (lf 100617059377319)) (lf 55530505150531) (lf 106390194929471084095471648)) (node (node (lf 270353) (lf 14362001413) (lf 270353) (lf 270353)) (lf 385063) (lf 128107668971721) (lf 132506789404841)) (node (node (lf 101715094462613) (lf 15436226662) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558581) (lf 1744981) (lf 1693423836756377656)) (node (node (lf 53328528793629) (lf 14228602964) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472885) (lf 9150593986187843240088) (lf 3195149))) (node (node (node (lf 1351813) (lf 3342687) (lf 1351813) (lf 1351813)) (lf 89464347826474012186542088) (lf 125908377215173) (lf 9445746396616225063072)) (node (node (lf 46730922074131) (lf 1187847) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446953) (lf 6241787981) (lf 9150666052579047833768)) (node (node (lf 155033153011739) (lf 14630977560) (lf 155033153011739) (lf 155033153011739)) (lf 66524816023577) (lf 52232641372183) (lf 17249067231)) (node (node (lf 7084274890716363292816) (lf 136352327729216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117051) (lf 123709890978005) (lf 3227927))) (node (node (node (lf 110512261243017) (lf 3441009) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 98531217785703672605851654) (lf 1892455)) (node (node (lf 117110136348821) (lf 1785991) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497287824) (lf 6375989319) (lf 925743)) (node (node (lf 6241361941) (lf 125355600674856) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 53332287348761) (lf 141304358904001)) (node (node (lf 29140078370853) (lf 125358553464916) (lf 29140078370853) (lf 29140078370853)) (lf 1581121) (lf 9298167940976811344076) (lf 3457321))) (node (node (node (lf 1679533) (lf 1089543) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 44535120437257) (lf 57731273269289)) (node (node (lf 84023517546408279781031942) (lf 1523729) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 62128917192777) (lf 1153054011328954544)) (node (node (lf 4228128799) (lf 16912908340) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 136903762043093) (lf 3227907)) (node (node (lf 6641602578041397330052) (lf 15436824678) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595545776) (lf 122610245099727) (lf 3277117)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 136355548954736) (lf 127005338427555) (lf 127005338427555)) (lf 55531042054213) (lf 141302345490653)) (node (node (lf 1319057) (lf 15033475168) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 8560226109437932765320) (lf 136905372803301)) (node (node (lf 119307817394325) (lf 2064401) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558569) (lf 1531274456747122708) (lf 16711884985)) (node (node (lf 35736342732825) (lf 15302344804) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971869) (lf 121510733373595) (lf 3326221))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (lf 92919941079177) (lf 8412670170696942895236) (lf 195720049893412)) (node (node (lf 46732801187861) (lf 11275395112) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783085) (lf 14832738507) (lf 132507057823917)) (node (node (lf 102815008776339) (lf 131951596797976) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974297) (lf 12617996333166656798742) (lf 140754602934462)) (node (node (lf 2617548835) (lf 117661166649416) (lf 2617548835) (lf 2617548835)) (lf 140200686117039) (lf 121510733455565) (lf 3490073))) (node (node (node (lf 368669) (lf 3375481) (lf 368669) (lf 368669)) (lf 8560118009301034123400) (lf 118211393167559) (lf 15638257863)) (node (node (lf 7822230220957885309060) (lf 15436144742) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464596172608667668) (lf 14027448519) (lf 843823)) (node (node (lf 10537361557) (lf 16912810024) (lf 10537361557) (lf 10537361557)) (lf 9150449853405433594008) (lf 53332287332425) (lf 141304224751809)) (node (node (lf 88253503491431971867082756) (lf 16913170516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221944865) (lf 9298167940976408625308) (lf 3309873))) (node (node (node (lf 1302673) (lf 1187973) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 99135754527527676485861384) (lf 66527500738633)) (node (node (lf 100615985504407) (lf 13422362641) (lf 100615985504407) (lf 100615985504407)) (lf 1396146674501730326) (lf 123709085573321) (lf 2040023)) (node (node (lf 6375858207) (lf 109963377180726) (lf 6375858207) (lf 6375858207)) (lf 1423171020843745308) (lf 136903762043081) (lf 3350935)) (node (node (lf 30239321546787) (lf 2080986) (lf 30239321546787) (lf 30239321546787)) (lf 9445602263833815416992) (lf 140202699612319) (lf 3522881)))) (node (node (node (node (lf 873787397950718084) (lf 3473751) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447494) (lf 17047683192) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 112713432342723) (lf 141302345490593)) (node (node (lf 1543675923) (lf 15436128358) (lf 1543675923) (lf 1543675923)) (lf 855780697969082534) (lf 113813212455107) (lf 128108474212521)) (node (node (lf 119309428072601) (lf 92369177608216) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136281) (lf 119311307415701) (lf 141304224653533)) (node (node (lf 87045020344130017658339344) (lf 2064570) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9298023808193998979228) (lf 999920078253801626) (lf 3260687))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (lf 128105521160359) (lf 47833655337027) (lf 130307766132901)) (node (node (lf 86321931657363) (lf 1523847) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 15906513101) (lf 139104127590573)) (node (node (lf 837756402579759250) (lf 98967321215016) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 999917878962077846) (lf 70926620958785)) (node (node (lf 11476983971) (lf 126457259802696) (lf 11476983971) (lf 11476983971)) (lf 140200551866551) (lf 139103053766813) (lf 3277089))) (node (node (node (lf 1286289) (lf 3473785) (lf 1286289) (lf 1286289)) (lf 102815948431523) (lf 127007486173379) (lf 1908841)) (node (node (lf 30238650343447) (lf 2064391) (lf 30238650343447) (lf 30238650343447)) (lf 103916265447589) (lf 14966972615) (lf 132507057856721)) (node (node (lf 12684894365) (lf 105565196386356) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 48933972287513) (lf 141303419248833)) (node (node (lf 125905424130211) (lf 125358687682646) (lf 125905424130211) (lf 125905424130211)) (lf 96718788228421268019740704) (lf 1576312652513787934) (lf 3506485))) (node (node (node (lf 1433735) (lf 12214255621) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 128107132035271) (lf 66528037642281)) (node (node (lf 7896026205551489900678) (lf 14362001425) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12819308727) (lf 132505178579145) (lf 2089143)) (node (node (lf 14966595743) (lf 125356540198966) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 123709622493337) (lf 3514795)) (node (node (lf 56628540153895) (lf 136354475212896) (lf 56628540153895) (lf 56628540153895)) (lf 13356277955) (lf 9371954918370892693662) (lf 3227973))))) (node (node (node (node (node (lf 548899) (lf 3490121) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 136354743648356) (lf 96218610196643) (lf 96218610196643)) (lf 46734143692867) (lf 53332555735073)) (node (node (lf 927837191354318982) (lf 13422862408) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 84628054252200188107210760) (lf 15033573472) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12282290327) (lf 8855446076609906966672) (lf 2039929)) (node (node (lf 14966579351) (lf 17047142454) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 123709622395033) (lf 3227913))) (node (node (node (lf 565253) (lf 3342685) (lf 565253) (lf 565253)) (lf 57727112241161) (lf 125908377182403) (lf 9445746397716005191840)) (node (node (lf 84672462880915) (lf 2064517) (lf 84672462880915) (lf 84672462880915)) (lf 35737416605737) (lf 119860593524939) (lf 9150666052579048063176)) (node (node (lf 7969822190145161576584) (lf 109961363914776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119897) (lf 120960574849172) (lf 140754468700348)) (node (node (lf 106113677893785) (lf 125357211287616) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405495) (lf 53332555767837) (lf 3195157))) (node (node (node (lf 79790579942186610048679940) (lf 3408231) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 101716705222793) (lf 56630687883331) (lf 127558718357668)) (node (node (lf 99516339658901) (lf 14362001415) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 1695823) (lf 1135037413527748780)) (node (node (lf 4093911069) (lf 116559507521576) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 48934106603545) (lf 141304359002305)) (node (node (lf 29140078338083) (lf 117661971955796) (lf 29140078338083) (lf 29140078338083)) (lf 9371810785588751483038) (lf 139103322218653) (lf 3309861))) (node (node (node (lf 1679493) (lf 3416479) (lf 1679493) (lf 1679493)) (lf 3288703013) (lf 1646665) (lf 66528037642343)) (node (node (lf 47832447049751) (lf 11275477032) (lf 47832447049751) (lf 47832447049751)) (lf 101167217803412) (lf 53331750395977) (lf 1153054011597586608)) (node (node (lf 8117414157133615939732) (lf 126455917625396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 66526426767385) (lf 3187075)) (node (node (lf 125905692598437) (lf 17047404630) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744817) (lf 123710025195679) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 136354877866086) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 106390194929471083827036192)) (node (node (lf 401425) (lf 14362386518) (lf 401425) (lf 401425)) (lf 516143) (lf 119311039013001) (lf 136904835915977)) (node (node (lf 119307280507029) (lf 16107044881) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813353) (lf 51132995510293) (lf 1693419987324829752)) (node (node (lf 35736342749209) (lf 14362820694) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 9150593986187843141784) (lf 3244301))) (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (lf 89464347826477860678582280) (lf 125908377247941) (lf 1876069)) (node (node (lf 46732801122323) (lf 1105937) (lf 46732801122323) (lf 46732801122323)) (lf 91880723694654925561987088) (lf 6241755205) (lf 9150666052578913616040)) (node (node (lf 120407194837147) (lf 123155503644696) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 1540282755513507910) (lf 17249067199)) (node (node (lf 8264866511433774596240) (lf 16913006656) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691372719) (lf 123709890977997) (lf 3375385))) (node (node (node (lf 6198790635083801870468) (lf 3457393) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123428) (lf 113812943986883) (lf 7047274535)) (node (node (lf 6641530511650192507012) (lf 15033491552) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827363070096) (lf 647239) (lf 7584145487)) (node (node (lf 6241624093) (lf 126455112319016) (lf 6241624093) (lf 6241624093)) (lf 136902151184553) (lf 66526426882121) (lf 141304358772929)) (node (node (lf 55528357437477) (lf 126458065109076) (lf 55528357437477) (lf 55528357437477)) (lf 35738356260913) (lf 8265136760400524181660) (lf 3522857))) (node (node (node (lf 918828892453732484) (lf 1106053) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 99135754527527676485877828) (lf 66528037642341)) (node (node (lf 87421443301523) (lf 1523857) (lf 87421443301523) (lf 87421443301523)) (lf 34638307581975) (lf 101553901283135817486237712) (lf 9445818463007429755056)) (node (node (lf 6375612447) (lf 17047126068) (lf 6375612447) (lf 6375612447)) (lf 35738221977645) (lf 119311441764505) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 16107913328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602264933595545760) (lf 140202699612375) (lf 3277119)))) (node (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 16913399920) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 141302345490649)) (node (node (lf 1450129) (lf 15301640197) (lf 1450129) (lf 1450129)) (lf 11745452199) (lf 8560262138234951729288) (lf 132506789388489)) (node (node (lf 101715094446217) (lf 2064529) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558553) (lf 1531272257522401300) (lf 141303956054201)) (node (node (lf 53328528777241) (lf 15436562534) (lf 53328528777241) (lf 53328528777241)) (lf 7084401006900703232156) (lf 122610245001371) (lf 3162383))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (lf 128104447402149) (lf 8412670172895966150788) (lf 1603338648727093284)) (node (node (lf 83417800140907063963435012) (lf 12080701492) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849709) (lf 15906480331) (lf 139104396091597)) (node (node (lf 120407194820755) (lf 136349643374616) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297269) (lf 1540282755446259734) (lf 2105473)) (node (node (lf 159431736459299) (lf 14631370824) (lf 159431736459299) (lf 159431736459299)) (lf 140200686117023) (lf 139103053766869) (lf 3522841))) (node (node (node (lf 630813) (lf 3408249) (lf 630813) (lf 630813)) (lf 8560118009301034107016) (lf 127007486189767) (lf 15638257831)) (node (node (lf 1237015) (lf 16107044871) (lf 1237015) (lf 1237015)) (lf 1387141674337476644) (lf 14966989007) (lf 1974385)) (node (node (lf 12684861595) (lf 17047027752) (lf 12684861595) (lf 12684861595)) (lf 9150418326558640242840) (lf 66526963769429) (lf 141304224686305)) (node (node (lf 88255274378863047984037892) (lf 17047388244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96716463925156082222497824) (lf 1826911) (lf 3375413))) (node (node (node (lf 1433745) (lf 10201636888) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 119310502125765) (lf 66527500738601)) (node (node (lf 118208171548823) (lf 13422960712) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835849238) (lf 132505178595529) (lf 2039991)) (node (node (lf 10805829787) (lf 116560447045686) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 119311441666201) (lf 3416479)) (node (node (lf 56627600613411) (lf 125359358771296) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 9371954918371161194702) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 2081020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111478853827) (lf 123709890961569)) (node (node (lf 1234000593027235859) (lf 16107044869) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1450033) (lf 120410416455883) (lf 136905372803273)) (node (node (lf 6789122479188201341064) (lf 98966247473176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542185) (lf 121510330671253) (lf 141304224653501)) (node (node (lf 87046200935750735069642768) (lf 2080954) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1564735) (lf 120960977551514) (lf 3293455))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (lf 128104447402121) (lf 56629748359235) (lf 128108474179749)) (node (node (lf 99516071190675) (lf 13422362631) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 14832738501) (lf 1135039063399366860)) (node (node (lf 981871590655615122) (lf 100066832859176) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297241) (lf 1777753) (lf 70926084087873)) (node (node (lf 93469629776035) (lf 131954818023496) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866543) (lf 123709890928845) (lf 3359011))) (node (node (node (lf 1417361) (lf 3506553) (lf 1417361) (lf 1417361)) (lf 102816082649251) (lf 127008023044291) (lf 62129454243941)) (node (node (lf 47830836387863) (lf 2064519) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447573) (lf 999913480378728646) (lf 141303419314385)) (node (node (lf 14832378013) (lf 109963242962996) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 66526426865689) (lf 9482770506747171569856)) (node (node (lf 99517413499043) (lf 126458199326806) (lf 99517413499043) (lf 99517413499043)) (lf 96718788228420168508112928) (lf 1576312102153994270) (lf 3522869))) (node (node (node (lf 1695879) (lf 12214902838) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 128107668906183) (lf 62129453998121)) (node (node (lf 7896026205551422750854) (lf 14362484822) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639143) (lf 132506252353741) (lf 1892567)) (node (node (lf 10671579287) (lf 126456051843126) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 136903762026697) (lf 3547567)) (node (node (lf 30239724199971) (lf 16913268832) (lf 30239724199971) (lf 30239724199971)) (lf 13624713411) (lf 1843297) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c030805f16861b1c3744b5584d6099c1ef4b5381c20bd21a4c349108b1b244884349908a0d225a6c19307460f72422c91b0e86245a1a4c811069221125a5c097012a0c8c1898b3311e50d260e0853f012e024c32e86610cc618c412b891311ee0d242bf858911d223ec4728b498166145a422c83b0c5e18cc5a58913108a0c2c04c8097012a018402f86eb12361b1c37e88eb06320c4c4798a9711d121160e08b4911ee2d2c489853f012e024c38788550f0221145a6824d03e6194c2218b51969e246a5a6c53f169223dc20a88fb1696244c38788550f02211440c87e1081218bc04c809700c2017c375891b0d8e2d343298443169f1bec47f4b4d92361b4c0e0853f0dfa23ac5a8839f169e0d344728b4d05e52d46328891b0da622b443880890e6a1bec2eb88ff14f614d25a7c07700ea0e7c1e28b4f11d20e0c393851b05d12d3e47588ad10e20224168835505e615bc53d88fe969b22b4438808901b2037453b4b4b8132025c35086ec9693026404b86a30dd92d1e0e88634968b1974337891112362d0e04c80970e861bb25a0c78b00b52cfe59b88f6967b0eb41f84b3b8166145259cc693065e239a59bc675082a18ca52ec76714b92cd6221852e96672cb44754b2f965e217a598c66f12212cbe55a8514965b0ecc1f94b2b875a23ba409c4150c66204c2884b2987fe12cc21b4abf8eb22c9c55c86b7157d2c9e39387250b962b6255cc39115712c9625e84b90c852c865908b238b8a1aec3914b2195821c8c39285c715712c7e25f8430963712fc21b438f871e1aec35e8b1a963b0e3c35c86b71637298c0378b1987221c9a1c7c7230e4a0e3c5314b17962e26f433c894e962f198c332894494c716f45314b1589ee1bb2589c34d0356049a588c38d05c92c3e35886e4960f1c3c57f8b06961b0c8c585c73d0e192c2653f8708960f15145624b05840e094a402c85110092c0e55b870c96032adc3854aff9562215a57ec27b00dd2bee558851295f31e0440c852e912f21a440c488d95ce225a43ec88d01c221f437e88a895ef1e7442587ee8fd721943f54af58d722bce1c98724957b0d0455e4af18f6e1c443bf88608f430ddc171477580e61dd43d04aef89da183a418c81110ce20c2446c88d0df622a2576c13b06d52bae359806e95d30e3439347cf8efe1f3a547c83f151d2b9e01380250c6d2b96216864295b31adc56c4ae38886194a570c29b010d2b7e3bc88328fd31fa41b94add90ce1f6256dc86710752b6635c806e95af217c56ac8370f692b4e214852095a31de442c4acf90b2216c3f94acd83120f223dcc8650f712b2e1be836495930e0c1b24ac785c21922562c0270046145a3e6c4f90dd51dee3bd87cc9587108c2904ac18d7a01ba55fc5c90e452a96116870f154a1f3255ec2c507e92aee2d6859a8fbf1dfc3ef4ab9871e01ba55bc85710ce1f6416d4ab58efa205241fc517102720fc4288812956720dc3ee4ab190ce2042557c1e9049d2ab6549885495572164554c85b10992a9e4028aa590a221723e5c8530f952a8e3a38722954310b424d4a9f8e6e0fd2403c85f08e21df44034a9d889213442974a9b8f36200e429880295330cc454b4a7d94fa1f6254bc38d07e92a5618781fd05b6194c3eb8a9390d22112548c4bf00dd2a3e20a8636951b0e240374a89896a2a22545c6470c8a130435a806e9507191c32284c10861293e25b827300dd29364f489ff1506293c5268a8b1506166c4f44a4f95162a0c4f4859b13fe2a2c500835d149e1cd2545c9e9151604cc5008907150627fc44a8a8d070a01bc54787230df21adc540ca8113f12a3e3968a00951b27a45458a8313fe2936526872a951727fc5008895120e27a454188cf14ce0efc39683650e460e1c1c2806f096e167a544c4b70e452a1e12d8366950727fc4f485bb120e22542de806f070a2804541836304e61c94527c74313f61be45274a858a2210ec2028402950727fc4f485bb120e22542de806f070a280437c872f13f21c9435c8a818d9227ea53fc83b14fb219c42b4a7b81ce039453b4a7990a2212253bc20104062916522800894eb02a428a4a73874201ca538c0a905b529be09d859a94db21743198a6b8ef620fa534c0e105e52996298851514ca2062533c5f50be6021a532c781101d296600481d314b1298e2dd806e94c31e6452fc05b0f1b1dac3c64a5d8eca002252dc00914b3016c3b288630f15295e178885514ab21a43f04a538cde18d2526ca01149a1c9c529872d0b31294e48388cf0272021c1df8133112a12dc0378a5184e60d8a526c907119e225452684db0946127c2cd89ff1402264c09d8133003a01bc12e838506c61cbc3934a4f8d9227e2526c5990be62802525c37706c929262278a478946100a522c0730ed221943cc4a438f3201ca520c7090e1a199c18c89aa947f19bc3854a3d8196149251dc6670e1128e60f48646946f259c3338968945b28b45124a35864625ca516ca27145a07a4519c97314630cac49f4a2f939e199c4e84a2d944e0c6c18c81e9128528ae29f8a210a4210b4514ca2913b615844da4a298a96153c4dc4a2786160b8c512ca2312e60c8c4ac4a2386260c644ae465f9446281c507865f1429288e5118a030cce2812511c6610cde2832510ca211446271c2a589ca9447155c2a289da9443274c4f1854113f9) (ReplayFast.packedGroup 6 0xcfc06981288a6f035c47d88ff0132025404980751162018443a88eb01fe0064050812906160d444738b390fca1df440f85310a6e150c21d88f709321a6c21b849296730bd40fe86f312190d2e04a809300ea22c45bb80fb12261bdc07e834b025103ee06b88ff0132025404980751162151429888190f02203c42a8511080a03ec07e812906160d1c5bc40fb880a23fc2a280fb003203c44728b7b167223dc20a890905ce07a44738b73865e2dca59cc099012601e4458849b092619742328b390e1d2dee04c809306160ccc5bcc70f11ce1974340849b11ed03ee04a809300ea22c407d80ff066a04a25bbc0d711fe01d445880a9014203fc37b89130a8a29925bac89710a92dce340870e96e31c3c386865d0e762db6376891096d719f44884b6981c214c25b3c49911ed1c5638a82d8951f1794314478b882a144238ac8970fad160e2db8902866f1bc448d40d58d2214fc05480d511ca0cdc47d85830b121c5447b45838d220354472833711f602a429f89130b06241c2c388f70cea1054547458392260354472811b012e02542c187370e7a246c4798b2b07e5160e348862f0a7e1e2c5844337823614fc2c180cb0b02244c47488f70cea2cfc19b4b5786da1caa19bc70f0e121cdc19b40d581aa245a5a2c1910c1d2c26584863481ab1a4429f891b0de2244c06a87370e8e1d0c4798911065a19bc3888b3f94fe18d206ac10101aa01dc02f805d10ea1c9c28d80d1002e028c130836911dd2a7e2d88726908f12942d0483f8e861c923fac7430e451e2e32e866f16ad035608080d5122d1dfe3bf87f481ab01e4030805d10ea23bc481838301aa033c28d8019014612942cf4715882a20fc31c4691838202ec48987150d22239c0e88b6711d11c5605d871512251a862f789028d23025c04982570d421a44318c91106931b2448642118e7e13b436c40bb8176245a076c6610e1102ee29f80bb0eee211c42b80ed11e6070404b809304222434330870f0e120c2c196832b0e7a23944738907049a15cc2c381f311fe2b8c47b4211968a1c3c1858319065623ac47380970126084412640ed8382245c07688e706920c2c5a2870e8693025c04a809304ae197438787090e6e0fd41c688e9066f2d2c48d40ed812e02540e8867711d20e34387870906162a7a05dc34911ce1e2c1a488e701da074447481c10176239406582e881770d2447381d111d20704174834911ce07444748b3f01760cdc48980ed0a7e19dc185870f10aa1e043f0885f0efa1ed4054863101c22aa63f988ea8ee3016c3c887710fda0dd23f9c6fd123518c6185853f020a040c022822511ee15e4483819b11e60cc417a88ea8ae30bd4112810481db0cdc48980bb0692239c33b81d111d220ec40881c10a7e017443a88fb0cf215c448380ed16d20b9c171841501520db447b85150b0e2394068832f01361c3c42c885f122e1de43be838d0fe61ed431888f281db20441a488e7039e07140e888e9066e20ec489867711f6070429f807900c2017443a891701da23945b585a315520ba40688019014612942cf890296d719e43198515081e15b2554c34911ce1e2e0e88aa911d118c62d181c5039e22b44388099012a0224207850f00121d943b3878b00b60654084890304520f7c39b86290bca246a2b8c52b038217fc2c689170c6203b608d871681770cdc489883b11fe2dac48b81c110760d2447381d1039e071419b88ff167e02ec47d89130cee204429f805d10ea03b405480d1013615c433c88ad10e20224319840f00121d943b3878b00b61dbe2d385148543101431940ed8692239c0e888e903821c5a05dc8e511fe239c489867711d214fc286856b0ad223dc4838b7110b2217c3bc877d0fe620cc3da80bb06b214fc33b8569120e15ac47b804501da0ba428e851b122e18cc209840916d903b61c689168177011418588e9115a21c404482ed066223cc0cd873d0212041c054809d05d20db41ed83df02e20a8407687ab0f5a1d9c3b787a50f3602ec039814d09c618425b8c30b0e1d2dbe0fe865296db0c2c45688710112149c05482df16de1c4442f877d0f6a04245b6819714b52dbe39b872696db0c2c084810503360364479833111d52cfe59f891696d715dc2b788f7166e23ea59fc34911ce074447481c10c6115c64838571167d19e620b8632866f0d2447381d111d220ec40881c1066e19e25b4c5170e3302a417346798c6619e447b857f11f614fc28b80a915520ba219bc34911ce074447481c5039e20440e0853f115a21c4044805d10ea0cdc47b857f0b0a162447d890711ca105c207856d0a2a169c48b805b0f161d9c3b280090136034438bc7b305d115b64568871011202b40588a5a866f0d2447381d111d2070404c8097082a23ec19b89110ada1c5c38c86ec8adb18bc030805f0ada1b1c318c7b305c515b6173851b122e1d4439143378692239c20a88fb0b062394022857b120e15b447f863103a223a40e0853f09da0cdc5b3c2e31553245c3d9c38311dd0cde1a283370aeb066c479433786160cdc1a288eb11e60384156873f020e1b6455487b28adb15d42b688f7082a23ea5b2c099012e1bb25abcb5712212d8e337863286930d245ae4b618a6611ae23581048f9300243e48b5f90ca1da25aecb5b12192986530807296b71be448d4b5981c214ca5abc91b0132)) (q (ReplayFast.packedGroup 6 0x1cc57b83a497831d344eb4bb99772275a5dfc1c105ad2ef60f487a09777275c37d89c697731d1c4ea4bb783e609325dac74913ad2ece37e89d6976305dc0a981ae975f1d7428086ec95d710ac32146c18d6a2baa35fc6bf00da1b02400c86310012eb603580690d852eae2db87271753166c2cc827f02ae2a240374ba78cd2110c3848b750a692e9607085510a652e8e3868ba194fa0b5a5cfc5cb0b9201ba2e2c5c50b8e01ba5cec5d90c1e13242974b9b80d601b41cb4b998a821442556c6610e162ab43294a83950600bc3234b97897a140a5cac1dd0c892b8601f8ae0972723340434b8f805600bc2924b7d91b6021a595c6f10df6278a428c1570b3d1e5e431879690930ffc252483b8056058456c481b805600bc2934811922e03ee07d8b5c8fcb073419dc36f05ad03ee2d18b51066e240c2d889070b6e14ac51080fb12260cec3f288f31212198439e80ed10ae219c41d80ba8fcb240c2db833716a214ac2d885a301f6244c4838a210676246c48489130cc21644387885710ce20ec34886348b231d1c18585910fca23aa19dc9090cc223ec04b8095012601d402e887500c2246c42487370e7a23cc59588e510220cec5398437165200642d0813d075a0df41f8433b8676035c29948119036206443388691022215428a8b7d0e1d0cee04a80930242049c054833b06860d3447588e9171e239a424c661115a022443880ed16e2217442a8405081e21444348a731092206454e86530a6629ec5b64b91855a1b62539c099012610ec2218a72970315fc5c0483d90b620f25c7c1d115292e3648385ad11f51f9e3fb87e696ff1984334890911ee15ac5bf4b8b91ca03e44754b898df6246a5c3c34d07d52e1653c881c9707026404988b100f2126424d841f08c9184e2a4861296ff19743348b7e8ed70d043b54b818d362a825bfcaa111ed2df6054830b02512a8604c809315412dee21d852e909f21444274b77888613b42374b718e122dae57f851095671ac404c80970ea21a543774a9783d21a243234815902a2acc16c4345812e02541a28a9696cf1a243214b3985e629ec178459186162d2c2c888e88f371e6c0394b2b8766025c04a85d311d20e3459583f09667110c2994b2f8d06190a1d9c32d063a0c9c47988eb076623a2596c0a901ae047a56fc6b1107d2aa604c80970cba1bb254dc3270e192a6632e867b1686244241ac83710692a1600c813b108d29ce24988f6905f1be41a446a1912e20ba07dc9170d4203ec03c80750b6e17042fc46a18d42246a3f2c097012a1d1c596433f8e72158433d8799067e1c223bbc777107618ca3ccc73909da15843044781818a0ba21a5c56506951df61a980cb06b117a6202849281f7018402e80fb123617a42f785ce8ef3155c384476b83d2095a3b4ca9b00e51d9e05982da8ecb1554309c4ed0c11174e2af80b3165e1c3a2c8c097012a0c2c18c8a9711e50ece04b8095153103ee48d806100ba03ec2ea85e50ba503ee47d88ff0bae168c03c8075116221d407d89070bf21f942a085910b261bc439686fd0df21ccc489858d11d624341d9876710aa215c30987810eee206440885310a2a035c0548765014e06cc00e4767812e02543b383f311e60c643be476786160d0c3be88f28ecb0b440808541115a21c404a809310aa215c42c87810eee1de440c8811106614c429785110a2a02741fc80a90012047c3b283430ece23cc3d2873d016e051430543b3922623ac2a085d70b4622b44388089116221d447483130766215442b86130f021ddc3f08819102214c429785110a2a035c04e80e707f211240548a77014e0bc400e81b3001223bc3b483650ed60df43cc8a7311e5184e42a88570f021ddc40c8811150a14ba1d9c70d0e6e2d9a05dc0bb0c6903ee47d88ff0bae168c04a80930c26185407d83370766244c479854514ca1df442a88570f021ddc40c88110a2a02a40908b7711c9299604a809306160cb409388e48efb026404b8b7087671f9456f88fb11fe0cdc489854501f6175c2d18097012a018402e8b3911ca2aa448d85e51666174c3878b6b11d202cc532851501c22054475877d07661f741f88b7986da0b625b5c65d0132025c04a838d07ea0d0447386ed16d52aa62a288550f0220645b48aa88fcb2b7c47d88ff066e244c2a280fb0bae168c03c8075120e17f43f288f3167223945998b6710aa1e0440c8b7796d22db637e88ea9667025c04a830b063a2cca5b3c099012e1c3c386865d0e722db259cc54501320254049812702420d3418580a911ce145440788110f021ddc40c88570a5e1c3c21d865d0d022d9a3f2c545012a024c39e87e495bf23ec47f83371226151407d85d70b460254049807900ea018402e87370c2a241c2fe85d50e8e23cc3f2c34b11ca049c090830b015214de597870c86970cb40cd870d0c160cfe56f885881f723ec2eb85a300f201d419f89070bfa03ec378891281f723fc2a080d7013202540498a650a6202a440c80fb0f0223a440788550166144458688e5080a23cc094834d06162de219fc0d711f623fc2eb85a30132025c04a80930c2a0d2c474833f122615142988a65103202a4059878111ca203c42a81290a220c2c202870f0cba126c47b867b16d90cfe47d85a30bae0d2c47480d711fe0cfc47285470166299219fc0950126017443a853701e2) (ReplayFast.packedGroup 6 0x61c07f40538126014a45ec92d01c225e245bc8b713b6154c49748b98a4a058c29048b78a96159449548b590c6152c43548b1802e22c2459c9fd13c6153449b48a78376229a458c0c5115f0b9c172827b03dd229e13781ec9127073c31a48758eb62c8205dc66f01750076450801c90d7223c4354869911621a2433c87f10cd2196453886490c7225443148539146214a425c8ab109520de4438836905721ec415482390ee208a40fc89d103d1fe644c87f88fef21e43fb47f191061fc23e1c8930f8521be1d38aca810f21d404347c190ea1f023dfc8730f7d00ee014803a806321b401847bb803e1eea029c02900a5013e014804e80a300a4028404981160122023c08b008d012e045804a809300cc02440478066011a025c0330095021e4378086802b005404340138026021a008c011010d007646c801c90d7232400e4869918a0072433c8b90039219646f801c90c7233c00e485391b60072425c8e3003920de460801c905722dc00e48239166007240fc8d500391fe6468801c8fef22d400e47f1917a00723e1c8cd00391f06458801c8f7f22bc00e407d80fa007203dc07b00390106020801c807f00fc00e403b80760072018c03100391eee435801c80ff01fc00e403d807a007202dc7f100b500263f8800880e720ac039478990561e223c8c84b0f211dce42587728edb214c3b647ad90a61eb23d4c8530f511e1e42987868f6f219441147a790ca1e9a3d5c8630f550fee43383fa836f219c0db479590d21e523cec7f70f39027e3fb809e8f471fdc3db4151906e05423cfc837103d0fee3fc83fa836f1f040db479d8f8606da3cac7bf036d05463dd8150813f1e8c04f40738f3e01ca3c8c79d00e5016e3ca805a8f1f1e3c02d47738f22016a004c77300111db63b68008976b199c32e866b12a207a433489bf085a191a5d3c54f174d204e331881294f700d453d4a77806e29da2e9c3270ba50d2e39e834a963b1d6458e4a2b8e0e28aa5a5c665168d2aa63a18aa8961b0c2c5a54b078a8a2c1a158c54b161903ae01a80ea833f023c158419d811a067205cc08d033d008e01180b8855f023c15741d5804a07520ebc02503ad03a601a80e8840b00dc102444b8072112a226c0390899106e013841a8833009c20c404980420122023c021008d13be04884ee8097008402540b7804602da5d9c34117790d163aa8344972f02645cb4b1f805e2c7a58dc02f1635142604c850888cb0104232446180821182231c04108c510d6017843480a700ec029450b8132142a281c0990a05141e04c85068a0b026428240cf8056033a068c02b01a1034e01580d28593025c16442c7812e0b1a166c09705990b3e04b82ce835b02540d6404f8076013a028c03b00a106be04a81ae81fb00f407e421d807e087210cc03f043103fe01e80fe886300bc21842cb812e0b2a0f8c02d03e106c604a81b0843700fc10d421f807e087a21bc02f086d10ce0178432887300bc21c41ef805a07ba0f6c02d03d92ec604a8bb0975f00ac5e7484989662122594c02f1651299e2a98b688643066c19083da90b705942ea885980da0e721a7c34f075a275a419c04d024d1f8602684988e93013409446cf94fa1c321a7c6cf069e0b145e589d314ce28ba1a7cbc90e921b3c32e83ed069e274c3f089b30cf619d44e889cd0dce1ac44ea47e18e920fb41a6834f13a61b3c4eb83f10cba23ec1b286f917622ebc51747498e922eea3ecc25b05391d264eb86d70d9e1d244e986f9145d1e5e0c183648e371e5c03946cf97722ecc4bb8bb513a6275c38d8bb90d9e272c47d888b13aa0df41f682bf0b8a1c9a367c6cf17722ed44e988fb0bfe1ce44e889d5058a0df41f683f1069a2ec41b247d384e60982367c9d717722ecc4bb8bb513a61b3c38dc30b069a1f4c49446cf97722ecc4bb8bb513a61b3c42c896106261c2c42b885510ce21a43ec87e11066272c37d89c710b60ae438d485b918a23ec44583ed07e60db40d582d7125201440e080e117860932419cbb513a62ee436789b317920fb41f782c5031620cc4e8485997720ddc1f682c513a21be446148338ac213b4384885910b620cc3078bd18bae1cd25e0c28f051a0bc23c9c05b10561e4a5dac8fb11160d3c5da8bc0978f1b9c25e86ec978327541be87250e4e0fb41f782790986057c0374b5f85de040a367cbb312ee1b3c185834f069a274c4948bb90fa6275a40ccb5f00111f4e39a86fb0df2175c4e389cf0aa60384387885510d21f8440c82f50ca214d23c6c2af00b61e343e94bbb978227423fec8530ff92ede143828505e11ed61b683628d9f2ee45dd8bb312ee1b3c49480e11796274c2a9831d0e1e215c43387d910aa21a43f0885f106e1ed45db82b90e36275a3fdc8650ff52ede5d9897707da0fcc1b6837703162edc4b046cf8d9e0b144e888c314cf1be44eb48c38d92273a38dc8c511f61cd453389c88d9f2ee438d89d3009a2ecc4bb8bbb0a560f3447c88c307da0fcc1b683770356258451083130d9e1c3a38dc6a50b121c6a5dbc2d705ea2f1c0e08bb68d9f215c42a886710d21f643f082d70382095c12686930d4607cc4e789d105ea0bc407386ce979f028c0aa80d2979b013408f4bcb8de2275a0dec1bd06c52f261be89d4978f010c026892901c20c740834bc584de0d8a5e1c1f305e91b3e36786d115ef))) (q (q (ReplayFast.packedGroup 6 0x1d4c393406780ce22aa57bc1cd14bd228e5ba85328f3f00bc01585fb8b6e149a2f5c00b001e0034434857d187d15ee007800d001621a42bd8c3e80cf003c006800b10ca21fc03385fb0de2228a033c00b001e00343788853001a002c0078cc30df6223c2eb887f00ce208c6548b690f3e217c65e870e80cf0034005800f10fe330c2eb8cc50df21bec65e881f111e2304654870f10aa225c6528067010e0a0c44b83cd10e621b4298852f01ce112457b4067801a002c00787470bae018c015802900ce06842f585f502422cd441b85810b9e1c9c1be8882994b003c006800b194933162eb887310da003c006801f00161be437d8cbd103e223c654870f10aa295444b82f105e6080c10080e701ca32142974cc390fe00ac014800f001a002c0168cc30e6a0e7c1da83b70de21bec42986f9111e03fc2fd8cbd103e087c654870f10aa295417882f303fa038443c8877069a09341f2811e99870034005800f0e8e2192660c0e70a6132f6007800d00161be465e881e997f17d42cc4ca9805e00ac007800d001614fc2a28ca8997b00bc016865d0cc2191c44c4cbb875a0df41b145fb86160c4c2fd887a8ecb1d943934cb9864e313265bc5450a2932d625584ad0a2132ce65883db0292051428a4cb1829e32be0a58514995b0d3446f4cab8eb61c9a1d7c20d075e0c2219dc1d3067532a62928868994f143c16d4ca58be61f0a651c00d0016003c4324ca18a02126a64fc67703a2327659f870a9937035c0c5811e99330b1412b4c978dfa22aa64ac2ad0455324e40f8c918d92007238ac54701661c545b44c8f801e003400587658b621f0a350cb350d421d92646cbfb03a6072c645c0b51913105c2078a5a990f136c2cf4ba5823e05f60be81b0970b15a4291482183a618d240ec06b00d21b1a3f3c533170a194a117c1fd01c2110c3368045174a2074410877b0f461f9c117810707a60bda642c44708922912641c393072a01ba548c7250e460e4c1ca8a909903317450c4afd8e4a1c8c322816515f931fe1c28387173e01bc260872298fb151c05988150a2d31ee1fe846498f31b2450c4c7782b20da263ac27306d131ce1b2827106d51f4e1b2836905321f4a638c1e90c8931be1798c6307461c6a636c17d035931ae1de836290c7241c009801110c529660e58a5898d300e452f8c6498cf0d0c3d04c65899a05d45214c6385e60a2c17a4c61887a14ca055c0ab05b12a365658a8c98bf1a74026849698bb1b24509463d8c7a18fc2624c5b8cee1c2a62cc013002a00f2294c02b005e14a262bc5670aa2278a62ac4050a41314e048808b08ea23d2628c2c30dd5313e3ab8726989b157c0598a9b14fb29f416c4c4b8a8a14c2624c0af0ed9311e23c83fd086531162d685228ce719cc5a34c438b8e1c9a560c6bb15813106208846e987f00ac017888b0b8214a261ec5c10a4530ee01c80350a6530e602d880c986f15e42d68c00986b19f43854c3385521b62618c5a316ad30be194819b07b930b62908c2b87fe12cc2194c29917e149a613c7870f1d309621e852e984706640a6860a984302a42934c1f8ad61482538c1c114e130762b78522983716dc2914c198c8a192434d843089d702442754c139826166260bc6830d621912309c54909da184c0a4860e982b22fc2cf4c138306167a0cec19d0f221ef25e4c60f095a182a45fc1550146033a019c03900662f2445f4c1183860b6a607c41108e930364748011002a004c4154c0b8a96279a604c1750bb2290a603c01310a52f2e2b28a9a80472f2c0114c05813a14c2601c42d0c953006216852097ff070c52d4bfd884e14825fdc0af0a292fe6267852e88171c6c2058a42975316dc3918727175221425fbc36d0e4d2fd639387250d7a298a205cb41081620625f9c71b14861e6c3b68b4117c6102a116c04904590a36144828d04552fbe2ab870d10ae2ac45f74bf18e36290c5a08be3082e144a5f7c71b0f36290c5a08be308161db45f6c0af0a6d102e205851097d7064c1ed4be9816a0b625f2c015002200fa5d5c04508e92ea61c88ab9151213042cf8be50a4d21463938ba90e45206e2db87270e4609fc40d8bab10a21aec037815702c2167c2938be789b62122428c5b70e4e1c8c13f881b175621440b0806f1512167c5f2c0a311a9214613f85b71036148c293857f098210cc03783ff10a12f8e2d385a514bd2f762d28bdc97c3156459d4bdf8b4618220fdc1fb03ee29125eec4e70c112f6e0e0864a97b30c943864bd78c8e190c13e81ec964b2c942814bd5855a0f6257ccaf910a92f4e28b82db080a070432344e389c629825e7c42708052f2e3d4878e979313b42394bc3812202343074bbd898e1c6a5c9c90317252eee0ce87730f792ee62d284170a2124f65dc832b064624f25dcc943064a257249fc93f06360c944ac493f927a0c4c49f44eb89d613945304b218902121c3744acb819a0e2c172453581c214d2497c92f127e0cbc490492f863a0c6c48e48e3941619dc4ab48df82fa06ba46dc6c100de10bc32444dd89ba136c20148d9830e03f246ac1830279035606a890891a318cc3fc48cf92ae284c5b78986919b02042fe45fb805a00ac17345f78bf6020c2fb48c980fe01ec2fe45638ac623242b08567125d23264dc8565124d158e4fe89370ac62702462c429092522ce45b88b29183) (ReplayFast.packedGroup 6 0x14a45f1417b90fe0194055887700ce22141868063005600a417980d702f60482043c87f015621dc0338885061a00ac01483a1176e318c1ee80d7010d00be43f83d7111e019444a800f001a002c429854b00ce221439e830d0e1a217c41a8855112e2954055887705a21e7c445802f04420d4c0da84ad074207e417844ad80ce221443f830d07ae223c03288950a961cf4386885715ba1f9421e885514aa11c442f8835156221cc436801f14862fbc5f18a5f03ea32d417a812d0c1106d62a5802b005217645ce8c9b189500be1eb806510fe223c44a800f001a002c429854b00ce221439e830d0e1a215452a84ad10f2019c442887f061a0f5c4478065112a003c006800b10a6152c39e870d10ae2b743cf888b087a215452a847110c21dfc01782f305e2039430f8753040206d23cac3bf06c51d4e2a5870d10aa225c439886d003e2fbc2ec852f190a11143e482048c3f0dbc16b861b84ce0f62017c3d700ca1e7c2c5846700ce221443f830d111e2254007800d0016214c2a5873d0e1a222c42a8a5508e2225c439886d003e027c07282ef025a14bc37c881f190a3244017802d0d46191c44c81cb0f2904b62a5873d0e1a217453c852d036a32f4329409f80ce221443f830d07ae223c03288950a961cf4386885715ba10f442a8a5508e221843bf8897156221cc436801f05ea14c42998c090bb21ee43cd812d1006027c2f5851107f229dc22645eb90e6007c3018be306de14a65aa82d682d3152c439801f05b205a428a409f815e027a0bdc18b036205ec0bb85288af71cf42a58371033205e2294c067110a21fc186800f001a002c1ed836d0ea50f5e37d88aa82d30dbc5f140659156002c007800d16c2019437888aa80cb15ec445887f015621dc0338885061a003c006800b10a61514032858711560f5c387885514aa11c40b484ad87420bc410181b488e30c341d180e705e505a6033888510fe0c342bd888b001e003400588530a8a02ac43b80650b0e22ac1eb870f10ae2b7421e8855112e2174402888705a221cc436802b005205a43c28a43088214bc29984cb01ae039423784730822101c023822106a6047c310861f08e20b5c1b6872710c911c6439886d003e07345ff416980ce221443f830d0af6222c007800d0016214c2a280ab10ee01942c388ab07ae1c3c42b8add087a215444b885d100a221c439886d003e05a43c187870e3611042978533099603942378411080e1e3c40c836f038e0b5a21ec37117d105a62a2870f10ae2ac4439800f001a007c005816906da0dbc4328a5f0e8a104428885a30e4d0f5e4438669036b1be444e41698a8a1c3c42b885d15ba201416c82d7015e21cc436801f036a20640e181c7008e05a20dac873003e101c21e851108de11c42568af7008d068e436801f05de06d429441798e1a2b3c1ed416994be32d4607408783160482032c2d100ce02ac43b852b02f20d4c110857b1116003c006800b10a6151443f8885061a05a439b873b114222ac43285eb110e186c0c581a3102a0e7c37c881f197a1c3c42b885510c22b7452a877f05e60bc4073820300ca1c9c39285a30d62204c44c4065873e0b44442887310da0194031836d072e0b5c1eb83bf04ce067c0438bbd0fa12056007800d00161cd437c8cbd0bae207c3eec70f16ea2cd230dc02b0052002c09080ff1182061439a4169844215ec445854510fe14ac055887700ce2214186887310da00ac014801f00161c3442b885510c22b7452a88970efe328c30d812101ae03fc3ee8c6305ea14c4299816906da133416c82d70f3602bc0da87cb190a081230dc00f001a002c3f8818b10fe019c442830d102a0db41ed839f11561d1439a802f0052003c006800b0bae186c297843b09261be44438443103d20560558877034622ac0328063001a002c3a28a9f027e0d941b483bf04c11f76295800f001a002c07f817f030a1d4e1b287f08bd700bc01486a3194115ee0558877001e0034005850d0bd621920bcc02b0052002c092812902f203fa055c00f001a002c05588648a53318440c40ab8016003c0068067110a21fc186857b10a61d4c44a87dd0b462054055836d0e4e1d1445540ab90e621b4015800f001a007c0058c4d10d214a45c2853f0af2223c54d888701c2215c42a8add14aa225c05582d705e6318c17a853318c22da40da881918c92056017802b001e00340058737115621945fb86fb197a149c447888b0a8a02cc53e870e8fbb003c006800b0f86002c006800f00ce221443f830d0f3e222c4328753112a1f7439b88ab153e0db440a8b608fbb002c006800f00ce221443f830d0af6214c3cf888b0abe02cc29b479f801e003400587c30f3e21923a9c00b001a003c43288ab0fba222c3a98b618df621aa3eec00f001a002c3ee457b801e00340058865001e0034005857b0dea21aa2bdc57b112a003c006800b0ea621a43eec79f0f851d4e43f80e10a9a019c442819b061a21cc00f80b302061ec43d78ab115ba295444b8b3b05b20bcc63185310a6616942d3858586de31a22bdc87f00ce2214186800f001a002c37a888f01c2328c3a9857b0166151c61f8715102a0b645b085d70b461f7441b8ad50b0a040c0c58626987f328c6478c3e96c3151c0598c7d05b21f5c3ee889715aa2d8240ac0b30a8e205459d4c3f801e0034005836d10ca)) (q (ReplayFast.packedGroup 6 0x160429143b39226246c46d891681ab244c06a865d0cde0eca06ac0d5122d15b610c89070a7e155c5c68bbd11f503e61a3858101961d2206ac62f01f6244c02f80d500c21ee206ac219120e0354486891b16861a2c47b85610d1a239c31780fb01f2215c56d8633166e18d4202881111f503e610c890701f23324479873d06561c4207cc07700ea01e46068b0d0e1d035648d8219120e03542a58b4e81ab193431780fb044a239404c80930ada215c42e885515b629e444b80d511ee18cc31a84050d22124c24d843b17fe1a8c32988e7169607f447488eb01f22fa206ac56d10ae2b6c31780fb0c662cdc20280d511f515b648d8219120e1c3c38485910e7a23ca1d9cb651221089648b856d044a29ac42e8b5b121a086448383371226159433083b30e1d15b61128a6b10ba2d6c48d862f0432241c39b89170e861d0432f89130aca1c22112c225122d0a1e1ed83df050e067a112c22516b6243431780fb0ada23dc3318633080a03522b6c90d0ada1a442bf89130cc218d22b6c56d1236243404c80930de2126c5c18913080a2dfc319456d8c5e03ec6628099012601e432e86350c661a442028c3f09250896317891701f6086448388fb0ab2331c488891b122e1d0c5ad890d066e244c1d986610e1e217c56a885d14f219e404c8093199623dc31a86330d221014207849b09261a8c21d88e70ca62d2c44981c5044a23a42b68109199215d2665c8fb066e2cdc4894cc98e8e2ba2663cb5b06912ffe21d807700ea01e447f84650a5e10045ff4cbd997a126a662c41f01ab148406a8526902318bc40886910a41330e00c80ce997b12641fe843699530f4c1154ca594be1e140244ca383e206fa532c219120e1c2c384853f0a962992650c32b18b5326e04b809304ae06e412a42198432245a64bc0a905b2032c4744c8f812a024c02e8129024e02840694a73915a022443888c9854a2322416c855112e215c55880950126151453985150a6602a406b81208bbb1dd441685dc97f313445fc4c8d83c60ba2481c0d105d1086648d890300ee01d403c8218971702cc47249038b62240a532c31914ca0cb45c588fe990f245c2c8891a990719d420a8c5898ff19bc5844c7d83822c22630c0bb122131663848c4d94fe18da61fcc1f08c930e609d8368971b240c5a8854b0a8a2e320a2c145187213ba607c80b09dd2ffe2eb859917252fde09d859e97eb087c1284b3d812e025459e47b98d861c8a10cc7b9172506f60de821897d302540498335024d2f960948127014203fa5dec0cb0a452ea624c8c7b09352e861c18362845b215452a82f501ca0384178817110ba1dec2218bc1190a1c6c0e2878304592e7e2ad878a971f00640684b3185ce0b8c0b08b30970b0b8c1c0c37f070201ba5b0c2e705c61914323816109822cc613f806e964f19bc3844b1d86ca0dac0b2827100dd2bf6261816500dd2bde0a9813e95b32afc2e385c510ea2b061c28724957f1c9c391838710e92ae6293864105d12aa628085790c452a4647580130022005443346ef8eb20b143774a8f81960b92546ca3f14fe2d8a545cc870b3520c62a080b514b620c428a4a7791ca004c00a80111045298e18682f094b706642d3860a94b305840674a4f890e2c7a3dcc7450f71236e5548b3091930aac53048ab87f214ba005c00b152122860058c7e913b002c54648998016320a44ac00b18b1223e0058ac09117002c57e485180162142443c00b17e922160058be49107002c5d4487f8016236a03ec00b00f921ee00588c880f7002c03d403d801600f203fc00b00fd00fe005803e8083002c020487980162e7a360c00b0d81171600585c490ef002c593487580162b62439c00b157d0e3e005838e90db002c43a481980162ae240ac00b1639204e0058a628f93002c52747c380162a2a037c00b00dd1f06386870f0e722aa448847b981320254547479f991a14523b2c4c108651d4e25b84a48bd7160406745858b02048204ec09d14b90b2e13b82ca8a53055c09e43d787ae1d1c42543d780160f5c1c6807d0a5216141a082c904f21c922c2c00b0a520f5c1c6807d0f822ba4392827909860b2403786c302c607a417545298a52212c1d687f08a530e341f683f1068614a40af87268a53002c1c6807b0eca06ba256c15b07e10f5e00587c1163a1f0a145c31317421c2a142c417081e29620fcc533099a14c20d1c6351126068a0dac1cf0347071452d417b83a20b6a0b4c1cb05b504b6070810281572bfc28b409f9562145a043c36f03a60b52033cadb1695019642b8adb168d018e42b8adb166d00be0cd8102805b1514386400b992e002a015c28b050a0f62014cab10f15007e30884cb09dd003e1c182e8801b151c5b4400b803e21ec015800f001a002c01682e910ca0e0c441401f91561bc4017800b001e003400f8b8f10d1007e005800f001a019c4428065112a214c39e887f07ae223c2a5830d0e1a215452a88610efe00bc0bd8087112e215c56e8ab110e621b400f843d00520bd42988533013e30240b485eb015e14440d184110b0a0b5a014c3d7111e002c007800d0fe2019c4428065112a214c39e887f0a960c34386885514aa21843bf802f02f60e7c043847110be20d444b885715ba02ac43b887310da018c0158029003e035c1778121025a062c0d88177173a182c1b28a4306da) (ReplayFast.packedGroup 6 0x25e3328892812b00e4632409386720eba044c569187901e624b84d5093501de02e80130022005440f40758182029a032c05d15c1017e009888480bb0194484834911ee18c43f9891703de0f3403c807700ea017c606834911ee01944848219120e025c04a809311d60c3419b89130e7a017429f870d10ae217442a885f10c22ac456e884f14aa225c41a877f068a23ec21e809f020215dc47f84710132101428b8b990152168c2d2853b0c8a1ee4488891b01120b4c1d986030c0e312c06b811f06a609440f98a6307a61b643338224876707bc10c8907173a29cc1ef408980f201dc03a805f181a07bc1868219120e1cf4386885514aa11c442b8add087a217c41a889710ba213c45680970126022443882d706de0ecc5f188e704a207cc53183a107a22e74521453b80f201dc03a805f181a019448481c10c822d5c16b409980f201dc03a805f181a23ac0f7830d066e244c10c89070e7a017429f870d10aa29541a488f7068a23ec04f857711fe11c442b8add087a21843bf889700ca242445680990126022443886470c8612540e087b908760b5c33189110a5e0dbc2d28be30bb2180c5398a4307420f721a2c1ef00f201dc03a805f181a23ac186833712260864483873d00ba14fc386885715ba245c1a488f700ca242421685830c8e070461082da813f07bc02f833711ca01e403b8075181a23ac18689130432241c39e805d0a7e1c3442b8add00ca242405987670382191c202809e80bb2d6c19b806512120d2447b8aa10132024c24d84050f4623ac0f7807900ee01d402f8c0d061a244c10c89070e7a23ec2ab870d10ae2b7424c83cd012e025402e8c7b068a0d5429d81210152034c16d801703822fd23d1c1ef00f201dc03a805f181a23ac18689130432241c39e88fb0aae1c3442b83cd06a6027c6478b8a8eab1e8c40b46f586fa1c9a2b6c4050c950d160328909069223dc34e8097012601dc12a8c9b043d07be48b88ef11e607bc48d4061885a149a02fc05f066e244c1a288e700c20cac479434580be0c2c1a488f700ca242404b809303d21a7412b4061866e244c643805f8dea23cc1a287b31236244c5c486f511e60194484834911ee086404c8097012a024c02f80610ada126c32187b90d8a33241c685830e8e16341a183f48adb1bd4479856d0eaa332448b475580ca24241a488f7085a101410c805d00c21f042ea471781520b9237acb51122e0cdc4898219120e1cf42b687b3105e23ec386885715621d542028b990a2e168c054871700ca242432086f48eab019448486430f721d52417c7b30432241c19b89130e7a1fcc475856d00ca24241a488f7085a2a842c185270c86191c2c080a90f7207a4472891111ce066c070867d15e2040a3d9c06512120d2431888f68deb1ecc395456d869223dc03289090432241c2b68913170223ec2a086f48adb086448385650ada2392318c6970d0e18c21a4c349122d1a1618682d686931d543dc834911e61a142028065121208644838ab31226158439e891b0fea2a642d1858316e223ea3aaccc7122116463aa87228693246c3788913122e246c10c89070ac21a1420285910f822a8c3dc83488f83086448385a316a2160c3e088fb10ae2ac45cc482d95561c4237ac6f511fd1a165ae868500ca242432187b910891a16416891300ca2424342890d0d2a2112416cb5b121a21145c488ff121a110c10c89070a92197403289090d321fcc47588e706361c3c42e8a7916dd204600b80ce8f73019448486b1122d0d161a289168d23158438446639236245c03c807700ea303442b8ab10432241c2ab8b3b11ca0d2442b8ab10432241c5cc84050a561434383806512121ac432186830d2e24342c5882c876721743bd8857156208644838557011221c433e82ad172208441188cb519490d264178910844b1be448641ef8e8e0df459e40fb81660c4416c40d588de180459a40bb868e0b9a032c91b0de2246c5b680fb122e18bc02f80bb044a0e7c477806511d20e0c5d082e3037607ba032c91b01aa245c3a388f30176239c48983b30e6e019453242258176239c48d80d5122e1d1c4798913063203ec1d9873714ca215452a885715ba08944728095012601dc03a8079069230340e882f3165a0b6a1a4c91b01aa245c3a388f312260c641d9873714ca21843bf8743122202ec47382ad07b20db41ee8219120e03ec42e884f10ae2ac411288e50ada0b9405480cb11f62e4430385148177246c06a89170e8e23cc1a481f312260c6407d83b30e6e299442a8a5510ae2b6c3a18911044a239404a809305ea035c05d81268aff0e0c39543498126025c07d824d0382246c06a89170e8e23cc48983b30e6e2cfc53240fb91de244c1d9891b01aa245c3a388f30e6e299442b8adb044a239403b807500f203ec4758335067a30345a388e681f7246c06a89170e8618bc07d805f00c20d2447483830afd0d2617689130766246c06a89170e8e23cc39b8a650e86244431782d106a6198c47d86910f7223dc40886930691204604c809300c232f23dcc06312251a4648d80d5122e1d1c479891307661cdc532885715b61d0c63046639236035448b87470616244c1d988f30e6e299442b8add15b61d0c488862f01f60894472866306da325c05d85228cc7245c48d80d50e8618bc07d805f00c215fe361872a8aeb)))) (q (q (q (ReplayFast.packedGroup 6 0x280449d893d02f1118611d8ccf0d2e118266ac6970be61182667c23b003610dc594843500da12e434586a3199d3346668896e99a717cc2cc4ccf8b3e16641ae85ed0bc617cc6674cd1943a255c50581d118b1333e042872b199a0e9c3824ccd858e1d7c3754303837e0c0c382428d9412237448a8a1112aa2614146896c9997283422189be998f06fc181821c88c3118431f808500361c0c2cc859b0dfe127c1b08431037e1a7410e4cc5941225b410c895484772a2c1ae872b0476287a605ca011816287265ec657037d32962f18c9f943e3276395872306fa1d8264dc35d192f1cac50f476385c60ba41a380d0847717cc3b186f104751d8e32c849f15e119662ce835d0e5508ee3b1863f0cb22a2c216842f06c20d7409986f90d5a06fc037823b050119663b1863f0be60ef404286f90cb21a7410e81bf06c2166a32cc01b086212cc2cc44618c7e006c21884b30972167426f836108c219640df47638ec60d7454547638be61d8c37c86a90d4e120c64b84870c46155264bca8b08520d84099806f03b20a0411d81be990f285c50d873913fd1f8e3f188570e12260c49b833913c52256643896a8ec717cc2cc83ad0ec61cdc2f983bd0106006c202849f09a62ca42198579188a189444a80cb191f286c6438a17135e28241918a8c990f25644b4896514462a32442c381110902960bf80a501fd3216035806d0735320e34b8ae49617155c5854c438aae151450085e113cd2d960f4834105d521b63ad8c4310d91da619386690e1d133e0098b6488970b143468254845b07f4267885514aa08b417a82f11782112c0b8876898f72a2c424859e98db149c29080a90a7e1b3c16c4c658b6e221c391888f02ae0584630ca8b0b3e21242934c4f8e6e1cec4d8838f143d310637586e5052209b434c82c6987f076c3dc4c2f897e0e2a610c579061d301e34481dd15052ffe33d832b055a20b25f4c56f17792f760f282ea97331f441574b8d819623ca416c73b0ac220b41084b8b8e760cac5ea4b89965212525c2c74316610c3e34388da84e3060c1b5830f04e20982551caa30e4e0e4444742878faa0a1a5c1c5251172033a5c0c20d06112dfe30b86150a41117e22f804096fb237c1f84b6f852a1baa5b6c72315fe313a5b2c011002a212a153c61b054e08c2056c0ad00492d864d8873b14312d763a6873496b70054008801310d52d4638d87838f06012a567c5650cfa2b3c58e4b4f80de10bc2904b4b865e01143888ad702092b3e56787108c43014c092811f0c42162a5a3c66106261c3a5a1ccb51881228e2a288a311d52cfe1c1857f05ca031c43a4b3d8dc21b6c140438b87160e240374b3b8e7a0cb40bcc19b02f12ce659c89250632248259cc32d063a25ca599c62d18da188a598c87715fe1c9439185c911312c7639f8b1c965b07743234b1d855a30ba586c7270e462bfe35b8898842f085c10486ac95fb223c395413f86d2060409f437b86f60de40374af18e562b861c38ad9870a01ba55fc7270e460e1c4474ab3870a21e2550c74312212a66171877d05d1244e3ab89129527259c4e7894f126603e44de461b84d6186a539c13f00de06041c2825d06c515d6060857494cb29944a6866b140529963308677129d017602e8afc94af017458e491b80ba2cc248bc05d1709244e02e8ad89223017455f490d80ba2d82005c05d0015228602e88a09133017444c488f80ba223a445c05d1115214602e8850910f0174443481b80ba206a441c05d110521fe02e887e80270174009401180ba004200ac05d002921e602e88788d83017436045c580ba171241dc05d107521de02e887690eb017443a487380ba21ca1c7c05d071d21b602e886c9033017440c481580ba2052409c05d10251f2602e87c88f8701743e1404f80ba013a028c05d00a101be02e806e921319ac0fe8a570e15241e330882091ff017402f8011002a004c020865a91f7198431948f780ba16e42da806e91e715bc29248ef865a154c38848eb8a8a1c2244ec54f16650e6606583989087017444c8725107309f417447e980ba005460347df80ba17cc2fa8b7c8f9f017443c86c48f2f01740f48c710c8e1304598438180ba0e021ccc05d151e0b9c44e827b02ca0e622e1c05d00de204c2508598861f06243cb428d861e07f433281d10c6e20e44218a9314aa1f3c3ef865305e20bd4146822b05ae0b6c267817104d20f3c0a5871b0fd116fe02e85bf0b8601ba474c5491669239e3378c9c8fe301740098011002a1fc2472c3191671236e02e842d1802190c32388b9098609f403748ad83fa19b4329489582b606b2442c13306d121c63518344908b0c744ac482f835618aa40bc2b70dd51fce0c486288fcb2bfc387424780ba091c02747c181de01ea3dcc20b04a51ece13d83628f4726540e889408e2b01a42ea466380ba004444a463192d21b244b345d1896a12922e6c6c91421160e26984b10a0d155659485a10b32056425f85d48a7728443648a1687a301740098015002221921d9c465075f125c24c84b9086d0d260268256868b013412a405f80ba017a117c551045d0ce61888a68866f01740aa806e836b173403585d0804b00940da4285804a0a12117c315045d0c7e01c8c8483f700dc0fd42258ab6320a10cc325193d07be1888714833b02340ce409f863e1f9204cc55517b9) (ReplayFast.packedGroup 6 0x1a8c2194a4f825e293c69a8a809a2306246884d438e060f240c281890a7934d62db8a1e949f04bc54085b71a6a293c34486990a75293e0978a810b5a16dc68683ad149e35064ff8a1b0e7a26ba527cd0d077a04bc5278a81078234d421680530b5a0eb42dc81b10a3e12fc31f8d0906a604a437d85b7143634341de839f0cba338469fc85514aa27944b68985067224e269ac12f150216b468683ad0b720f040d883bd11ee16dc28f84bf080a10cc24586fb1a7e09ec1378d3504c609bc13d81e51a8134d63518d351a830b941b48359014a161269fcd09075a0ef41318d358d161a8c1464a81825e197458d8b1f0d0e1a5c69a8d3b150134f612e88649a7716c450f4a81963610145404d399a4621a2540cd130b46287454089d70aae2dc2005c4bf02c6245c2ea800b07c61d8269bc813070a221a69ac12f16362c7c34b86871a1a2c6c29d8813070a1cbc4434a4f8a32293a689c737143e0e3c6894d3386362422689ca0114321cfc4d84d0f8b6601ba686cd0d025e343c00c83ff1a2534b617482e3066a03420b1c16302ca0ba2687c12f1a2e343c31f812f0cba2c7c343869d0d2e34b44cf4d319442266c5b8898c9a5f157c2a2892a9a5b12fc60c85a30df626742d88d291a4e2884202899b16e233fa694c747071d349e51084050e6e002c6938d291a5727f450a873f135934a649e8d249a4f27444e5873f134134963f28510959f0cb4567482f8e9e20ba691c54516e134864d78a1b0e76285a68fc33505cd347650489ff13ca152c62c4d1b830a0604053807a9a330e2c1724d0f825e343c68bc5b7133934564ff854b13c9344e68585a09a23020c0c088490b41343e0978b291636006468585a11a1b1ccc4cf4ceb858633aa55ac9cd16e2281a420c84114d62ad442e87090a22274a685c159030204f2684c38105d1337e18c870a8fc716642cd8c2b0606337a1e5ca0712d618dc56d87e2825f04bc1e54d0794de33ec2cc48078022136c5fb43e1884a0bf448b43cb87960f844ce4769943a33e43854045943a27144ab896f1426279c49d84430ed201144034d059366153c4e34d038a9e15144d94d0189660ffc2184ca387160ba21e5c99f0796328a67fc9cf19fb1b244e84cf193521b244d542fb82420bec0944ca38dfa166c2cc8181109202141e2412f825e31ec09d8cfb06ba1cac6518cf1143d1d7e3af86eb0d4d33c61df8cf099f721241ff807e8f471e8c4ad4cf9930e0c4c4b74cf7932a266c546899899eb0d1c1724cf3890612e42814cf199a60f4251aca3513060c344d64a35944628d2677c8eb0ab626d2676ca1914021ce450e4ceb8eb21baa674c9e7143a326c53f88ea9937282c50c8b631439090e50e824312dd0c0e0518302988727543bc89fe82f3120c25c8438825f04bc0bc8ca300260efc64d8c7a825f05e46518013025e18fc6214ce5942a338e3648a0e994706240c0859a8487282c50c898706262a32097c081025e006c00b8c7b027a0c0c0358cdf086504be0bc812f048618fc651801302720624424859c99470a6c599c25f037d19661df83c10025090e09781790036101421b8b29086a01ac03684b9090e122c32c81890026019412f83bf04861a9450f857f1945090e0c4801307720efc1d4825f00ca005c50f857f01a606fc0f882430d4633942fe80ff024a2ccc39b8ce299cf2ce43854ce58bc2167c3b0835d0e51338e50e8ca1941626c450c898706322a3232cc6590b3a04e400983bf143d2a2e4ab8ca1136104be0bc8a8b0c7e21240974217927e1c42097c217025e06246214ce1927e1c2a66cc957143a25bc1928957142628744848986825f16740978c438026019414c81be9517006c21b8b2900d6085a37bcc4313ad0f2e39887231339098e6438c8e842f085c0c481810b39085e00b813d0b3d05e60bc821719b2098c2438083002e2a2c1818c1b143d0c0e0aa813c84c705e466c8ce10c7e020c04283cb0e02005c545813d0dee1c0c03482630605152651489c113c615244fe4ce1810605e400d8017086601ac09e8a8a99b3085c0bc80850106005c2f985991516127c09e806902aa055c131872b19b2337e243852299bb28245b18a1699b3006c219863f19b2336e37c853a99b31a643418695837e1bf410e421782f2006c34a8217093e10c43438697192d02ae055870899af0494093815b01a5325e4cc877d8d92265a2c8c9d112d22d2449a421782f20214041877d078e085c2c88a1e842f05e434a8083010a1df41e583c70c7e325c10b842b143e335640c872a999f0e2c663c33105c5085e00d8431042e06fc0368262992f020c0bc80850efa08ec1e3477d82f2020c00d80170be6118409e806b086211e424184de8d2b05e404280831652005c00d843700d604f423083c7143e0f8639583e10e4511862f9859c8477205450f4179810a08ec545836102f218fc34c8683198d05e611d801b02f21a7c21984b319a6326c54542f986862a3a0bcc23b02f22a2c1ae8c97151604cc041801b0be6334c24f84d30866121c24586a30df60be41adc74b0c450be61de806f075a06c4291877d17ca22fc0ef891682f308ec00d81790d3e1a5421a417984760214041801b002e0e7c66786970c7e1a64218806b19aa11842f685e3143e15fc40a872b0e46034c1e4836d06b61cdc0df830105f218845108a1d1362)) (q (ReplayFast.packedGroup 6 0x14c1e587010d0618fc05d84311a0201ac5fb859f0b32034c2eb86f90dfe195c50f87230e56327430b875b0c3a0db41af8353025206fc4118869105621ac0f78866846f08dc14e490392ca2552444c24105391a3e583888881770f2c005868f017612fc28f88f70ebf0e045e28d08817702ec1e5857f024d02ee1e5857f0d1e240c243851d163e30ac2198a4f17ee01b425c8c570ebe2194609857f0a721be42c785fd010a349c66681db0175333666686ae9a4f0ddc17c475f8d561d7c0ed88648ebf1aac1738d4f017609242c785ef0ebd315e34783cb1206121c28e8b1f185635ba58fc63f085e3422481c3cb0afe35c43478523018a0f2c2bf886507961a3c005857f177a148c06680c512062c7c259842900a21aac6098c571a7a334c50f490398ae18fc217887f0702240a62bcc571a4d34f60ed801304be081c15d836305be0932693c6a708522c7a62bc42f163f0e0403789039a7a0d8a347c3cb00161a3c25f8b1b163e0e04343869706ca04ec69345398a72166234fc2e902360b8a347c3cb0afe240c21a8c570d3e1a3c29d4c57879615fc62b8a1e9aeb004c59982930dd535ce00982131665315e481800b0796315c32e84050afe2fdc6b98d7510ca05e46698cbf0df6004c12f836306ee35042cc8d7b038235e26bdca091442316450d4d7980262ccc1498d778e5a1baa6bac903079615fc32e8a1f0df633726b9c3cb0016315c6b7c57f1ade287a481c3cb0afe049c1e5857f120635c637c8a1e96672ccc00949038796002c62b857f1ae22fdc31f8697086201ac4818d73143d240e1bb8c67120535ce65f8697086212e431f83cb17ee16642f9872d10ca1bac6208013052606fa1adc5e506b535c61e5857f143e0f2c0058c5717ee15fc69384050cba1bec6b88b77990e28845bb8a1a9ae3002c62b8d6f8bca1662693c63f08560e04684836306ca0cdc12e8c9298af12cc59483810c7e0d8c1b28d0902760cdc12e8cfa919b02144664c199a22148a1e5c3cb133d206e6888c7b10921d060418302879726741e5874110361c8c39284bf1636204c13d8c188797267c1e58c57133a16dc58f86970d3a16c42d184050cba34a437d8d27133616dc2d18c51931a348c4c744d78e9a314439a84d719e52dde384885d100a28444f28a1713fe2ddc4e14d658e6e1cd24a4c9d51a4627924a3c94911d6251a62bcd65133d03564eb85570e12215444b885d100a279c691844301a924ae2f085988aa724ac62b8553136935b62be8bbc954f2a9c5d54d6b830e05fc2ce42b5856a0a026b4c96f064626c26b3c33305c535964ce87f51ac71be464b4d2f8b36167c2f988489253277c5b489328a8f24a44f189d30a8e24da494cd2f138e154c4944cbf8106212465f4d6193021b244bf4d5f90ba29e44564d5d86a6047a256c1610959356e5e189049ab30fb41f8834d1761354e4248a7d8be61cd20a6c0ab029a2dc23f1ca7d0e150286050803c879726743f183cb1aa6267a6abc1ef126d355668e8cf6939b2a344e64d538e5a1c8a6a7c34105cd353618983271241352610381be969327544b68b491271351e0ec81be9a8b1614092834d036133762028b290b3217946438a2114361c2442b8adb19b9350e0f282e29a3b28d444a4d118b32060c2cf4d0d86060ba2675c9e514222cd44e14ab598f6306c0c1c18306050f2e2cc83cb165124ae495854f124d25665118a3512b1293e6158433097e16624b2c1d112d91f8e2db8b1a87d30af437543e78be617d41e843e1802204f21e5c5990fc6020c42443a79412270c5088a1b13ca110c59c8aac85fb1d0c4ce412f870a287a005cd0d001604bc37882fb143e0e14389872485f7204c50f41278de2287a005cd0d025e12fc2d184050cba293c00c83ff07fa3444093863f0842109c1e588130b6216f41c28887156a005417d850b05fa002c3b080d3074e0f9c1f483e305020d842d085ed01fe162c38281230d12287449f8d4e85fb0bf426f42fb949e343468881270c7e04bc1e58813070a2ad400a85bd0b62109c21083fd07fe00642d184050cba1a6440a883f12ca014c1e481b10bda0f842c58a1d01a624f417d8d4e87970f2c66d8a1e956b0a6414a828092cb16841b0835d05021b8c6a643cb824e04bc25f8d0d149e0ffc1fe8d11084e287c1df8d47002a135c27c85a102b21752093cd0d149e34441fe83ff025e12fc09389650b5a16dc20f850b079525960978179024e293c1fe83ff1a1a168c202865d1a2235242d88965156a2dbe5108ced10812ad655a83a9002a17b426f4ab590260e142d887610e4925961df8d4487970f2c50f83bf1a952106420863315690f2e50f82fd877e17cc00a424592fa0c4c4b24127825e049c2db84051a1a293c1ff83fd0b5a16e428f851911ee107c6888a1f00320e7c32e83bf077a0eb437d8d47002a35040d8854901fe1b8c26b86f90b421aac1b0835d0502070412281e5024234741e541279a92343409788130b7a16c425f84390d46122c2438179149e0ff41ff84051a2233ac1c28d470cba2dbc6a183c900320eec0d887250e6e288432e82fd060a049c06882e519a12dbe14c829516de0a0439b81c1143a35465058a0113ae155c62c4d4f93ae34bc6924d4d967a2dbc6a5c4df002935266868a4f07fe0ff40bc8a1f1a8f0efc1e08d45802a17cc26f4a818d32) (ReplayFast.packedGroup 6 0x27340f742b3902e011429c85b10b7a204c0f78593097e002c3508b7705661be467642b38e6e1aa415989fd142a1cfc4d682bf17890ace39b8ced0be617d400a8a8705662c7c5e2c81907e232b41f64b778e6e01142d88813110e0e3c1c28b339a562c7e4c9873d149f1ce44d546a1808a14e42d88a4f1442168c202865d1082205c02285390b62293c0f785d70b46101432e8421160e1be45108b1f13fa274c4f18a0f142a1a844e04b1f99fe348c4f089db067e26d2583c045097e002c4cf859314ad27364e6899f150f0e145434817902e011429c88130b26002c5834817808a14e42d8881303de17cc2fa874319e6205c00a4b07933e0e141b245398a7217bc50f4539808a293c0f785a3080a197450f85f50a72252256cc12106b1293e02285b7133a01142c984bf0016295a519cd35008925264a48a1a83df01142c984bf0016295c1e540d584ba0daa022c04503de03524e6c5ed0be200524b2c36305220fb24acc63f084a0ad61bd82b500dd03560938045808a0ffc06a8598912b14a4686448b85022cf4371862881ab01141ff801901aa122c2cf8c130a521caa444c9b30ac2272a245c99d01ab122c17f80d48f672d8450e43e9943a08de500873d1361035602283ff0b3e04cc24588891826002c06a85f3002a1be455086a70d5210740378385056608da06ac48b01aa3274245804507fe167c099888901aa10143d989d70cba178467440d5808a0ffc2cf8133091622243d9857f080a197406a868d07d11ece395842315b1035602283ff0b3e04cc24588890afe304c1fb84050cba1ecc25484b9083a108c355889506da0df406a801512ca17f450e87030bae2564385885710be2b6c41a8919115223844eb8a0b12de26c45008d510dee296c41081cb0f1e31243f1496585761d5c37540d58bda178c50e89c51426035450048958e56122a3d9c04507fe167c09987b30915222621287b395b21caa245c04507fe304c2458a1f0a7304a42f985e5002a350467981d6891701141ff859f0266304c32e8a1f0be617bc2f2801519e614e42458cdd083e1be4353448b808a0ffc2cf8133143e17bc2f28c130be6005467986f90bae19743d98a210916107450d8c430f8b215444b8cea8917122c03747b38a72107c21186ab00de0acc6bb4539880a1084213842500de122c37c865d16ed122e15b8d76856b096c15a443599de1c22219c55b137108de12d823705010c1e519812f86320c6c4a14045808a04bc0f7c7130e4504be09380448253287c2f28c86808b011439b8723060d034e16386ea808b04bc0f780d3086601141e580bb001619740948be70b3e304c183848b0d4610d4395887311420d7c48986e10b22004c2f68a1d1ad214e22c8c207053914e63858855112e271450085611426175c59a89e689170c1c1e5812917ce167c09981ef01a6011405d865d0d561cac202838500de10a41f4ca1d0dee3342183c0d3143d04a606983cb0866002c094421d927a1c2a097c0d3143e1cac00583cb03de011421980d302522f9c609859f143e1aa41af8c9d0bc617840098705040e22246b94129825e1aba069c433008a0f2c0058d2f0272034c09486a31856334c009825f040e0aec14e412981a60f2c219804503de02ec00586ab090604a43fa8d2f026610141f3825f06c6075c1ce82b7053a084c14641d78e9a0fa2094c3cb00161abc12e87b30f89034e1e58d2f026604e42198017008a07bc05d800b080a197435486a7090e122c37d81290bae17cc2f2801304be0d8c1b681d7070a32ec03781b10852034c51086fd043a0bfe39b8722843b029444a8d1d024208744e989831aae278a10ec70b10ae2ac42c889cd19722a3449841d79a5e04e409485f30026081c0998cdd085201bc0ec8656825310142cc86af1aa61bf412e873706c60e141bc8c8e808b07bc1e580bb080a197431f8433002e075c34c869700a61f145278723102a244c395873706da0e141c3887f0d5e05f468080d30b3e304c1af81bf025202142f6821d0a92162c17f830719ae0112094cd730bfa0d4c29c812912ca2872527c1ef0c7e10cc0eb86990f8a287a4b2c96f13ae32e449d47c5879632fc3e285f30bca1cb46798d748f8b1664357884904ba021434a41d7879610cc31f81ef03ae287c64e872b070a1abc2f185e10bce35cc38246af8b32166c259813300dd075e1e5843303de02ec00581d70b321cb4391853a83af34bc09986fd036618fc31784050cba12cc6a9884900de1cdc04284c704ca097432b869506c607cc110869d06da0e141bc8d011ac2286c4ac870b10ae217442a8add100a295431882f505160b6401a82f103ae02a40b887c50a4614fc629828f0e3510ce1e58d0717ce2fdc219884b15422192219c3cb1a0e2f9c5fb884b079607bc697813b192507be1e580bb0cba07bc357868b0d1a10d4615843318f62fdc03681f10df225946b8872b06be32f24b2c40510a620ac3fc87f703a20c9431b8a6b10ba1c2c39b8a1f11421ca2357c1ef0796002c4b28c7b027204ec37c884b0d5e1a4c5278c9f0416178c009882304be2222357cc7b02661abc214806f025f0974097836292cb07bc1e580bb086e10d4594806d0d262fdc609859903e21be44258ca510472ccc10a801283df0f2c0f78c7b085e04cc03786f9143e0e14395465784ba06fa0f7c6870d12))) (q (q (ReplayFast.packedGroup 6 0xf4403e829d09421b8c31e41ed847e0d8c09d813304c208bc037807d0942100c37d8462837b011432480d30d3207ec45382dd03da0f2c13187370e9a07bc09981bd06d5098e0f688a709aa0efc1d6835d04c60b1c23084d30dd513560dc836b026604e40f7843114fa004a218c2bd05390f2e26a83ca85bb1a6445381fb04f6078461c822f06c6098e1df83c107a108be2188cd2837b0e7c1de821681a71a5c34c81fb008a197432480d30e961d340de81eb03c623dc26e82e105ba098c397873706d61bf437d8549014a188434d8a0f12a627044d68983165608bc49b469b8e1213ce2798a111386110c4f244f390ba29e45088955138622b44c2426386be1cb413144dd847e04ec2ca86fb0e5e0d8c130808500fa118c20141bd8e9a1d2c34c88a7037a23dc42d84d58e5e0d8a0dec69904f61cbc34d40d3808a192434c81fb037a07ac0f184dd07020ddc25d8c4109aa0efc06944dd847e04cc2c9806f09761cd41df83ad01a506f634c81fb114e13740de81ed11ee0f2c42d83ad09ab0dac2c9873487970da41b18133077e0eb432c806f058e13cc37541bd8d32229c0fd827504f607841e58c3918d61a6c1cf83bf075a0f0426a8d410379135600a84a30dd613545e744dd8d32229c29c827504f60d8c1df83c10f9a0f4222dcd370e450eee1c2881283f7284c0fd8c78877314dc4eb41fb943e244c40a83e90d32011432e864903821c4c453896f143a07ec0f081b910261c8c39586df0dc20db41c3828b00de261c262849f07721c520fdc65d143e244c40a83e9143a1a6402286490e2625bc10e8855112e217453c8697138a28042b08d6912ae284c45381ed04f61cac4438c390b4616dc36f884b13ae2fb41dd84dd03f50eee350839f19b20ee61dd83b9099d07ee1fb88a91232131c25184df0876116c32989e703f6176c59a471586d60a7409c80128e2715fc0f588128d4307b413d869b914e0d8a32bc36d051518fe47b85268c57166c2cc8133094201ba313c13b14de31cc1b285a111ee14e40b284b50ba917ae47b85b38a4e17ac2904555949201fa2a3c629091a189a29cc5af1a1d142e2d6852089af1c244a3870b19de0c944b044398a42149c065858e886f005c09d8a6f018a098c2da81eb1a1110ce63988f68863128c03f43fd894600521e5c06d0e290e9e44485570865098e2d084b5070208fe1b283690532098210bca1112aa286c4d78985065624220f7c27b073906f6433881f10a634cc3fb404580161bcc00586f9008902ee00a81390b4101160058045097e287c2d885b7017610e43458ced0016011450f85b7017616c437f8a210b46101432e88408177011450f85b70b62002c05d86ff0b46101432e86831a2634c205dc045143e16dc2d8800b097e168c202865d017610e434586ff16dd02ee0228a1f10260e142db85b10b7a002c0f784bf0d061a1c443850b1a0210c43b085a107fa25641d3400b80161bc411f400b817606f402281ef042e16c42d1800b080a197411f86fb14423594420423f933e02ec0de8b29008a12fc21b81ef042e168409c8813070a05e4623800b0795085e09380bb037a011425f8437003210e42438179165207bc2d184050cba15542d085b3143e1bec10b813d02ee18ac39b8948842f002c02284bf017606f40f78555143e1bec2d9806f0872121c0bc85a3080a197410b86a904c61d3c1bd882f057e0fb42a3830b0682286c3f28b48842f1d2c39a41bd837a1bc410b41bd842e06f400580450b4607bc05d823f0df6120c202865d16ee31444cd44838e861cd223cc0531ab90ad644c869e847f06f44ce4217933e06f611f86f10016011415a881318e6165410b82b50176120c23c804510260e14443873703de12fc2d1800b06c6137c12d81bc842f0ad402288130b62085c05d81ef097e002c68084310a160ff42d08139070a0f2e29c8362856b085c29d42639a42252211fc0bb03de011425f823f0d3634042d0815900de287c1c28713110d08fe10b863f017607bc02284bf0b46002c50f88130b7a16c41c28d13110e1d8415a83cb08f2120c13181bd8842101432e8a85047e1a7421084870c7e1c0c15981bd0cad0f2e68084310a160ff42d083a789be04e400a426389be1654639423f847e04e406a807a847f1fa40098d3916b5085e05d81ef008a12fc00586990d2e085c680843100360ff437e8a57102e086c0ac8139002a01bc15b87d8842f18fc05d81ef008a12fc34b8d0108620ff42d08159027201bc50f8385110e1b7c29c8b3c817702ec3788a32817701142d685b711ee12fc00584051466085c11f86a7083e0f2c05d8c730276219412e836306f61bf4131423f808a16dc4ce800b03de28cc02284bf042e311c26b83ff102e23dc20f86ab0582146437d86fd0b4202942d685b70a3e04e43508d41002a096c14e81f3047a08fc09283a6902f1cd436f84de89af28cc37e8045097e085c2db840501762a041464217808a16dc29d80450b6e109c05d842d0b5a002c51986fb0a920f2c31f88f7097e197434c86fd14ae04ec26b8d41102e09740df81f31056085c50d482b90ba29e44f289c315c6284240bc7f710ce21ac41b8853103e20ac5ec84431abd1cfe2db853a8d430b041bd8d5906c61b7c29cc25b1a950ace020803d0a7907be0f786f1160d07be15985ef001601142c985391026) (ReplayFast.packedGroup 6 0x216c38542fd80521d0c17e812f1103215c56d88f885fb1b6c02280290e960bf4440897693bb07941c089091a12359c1858347128302a444e48bb934e27dc4ee897d103e24c244ec9af13fe26144f2881f127122063a1865d0dfa282442dc8a5122a28444e1898513ca102642e8a790886194c3698855112e215c56d889d0c66102453d42fd8df600a2048c02905fa267404885e502a316c4428409180520bf44ce8975155202443518afb0bae17bc32e888102a2216a440c9750b46204c57a870910be20d4415885715622b6c4ca8881117626244c98c51131a25044ad8a5b082e103c5fd81a295f7024435182fd133a21444098af510b52af637e83c4812300a417e899d12ea1974554870910aa225c37d80910bae2af2571ca03166a27720a8c7f515fe054255ec997131e2cd44c54a7590261ae453a409180520bf44ce89750cba2aa43848857156221442d18090878b020c04283c50e69211e1f08015108d25661fe84a4812302444ca45478bca151c2cd815312b12aa637d8a2085fb0bf401449778cba1c2445b85490d4613cc10e412f8e961974384870b025e0e9a40fc19b025904be51086a3103e1c0c0978976953f1b6c022874b0cba1c2437d84d6950300a437d84ad0a4e148c243858f0d56069c1a683f290b7216c4ca4a7d8b360c0c2934a75902616ec1608a518a061baa1e5c069079510c61da8430906f00445ad8077166a20da524c3b70bea1cd251ec0f30079207e384870b0ef22884097881e8f431e844cf4a33815e0a12014ca13005231e241dc6f51105209e2db87270e460e0c44c84c1096e344429340678e16215c5588adb11ce18cc0e98417050a016c0338bfa8fef160429047dd893e128423246e18a0e124a0fdc1e500dd055e5c682ff185e0be2095c05b00cf209c2d4406386260bca014ca1f102a287c50e80630b6e05441b681570e6e1b6c022802912de35a46364029943e018c2db815102ae1b6c02285270eae1b8403386a3005204ac170863f108210e406582df1a2217b42f88051049a12842678207007d055e2db815680c7019c35189c5143e00a40fd8a0b1426287432e89d70fba28041f480630ef11f7637b85d70fee17846b487dd13cd019e50f8815133e07ec50e8029143e019c4ab83e9141604ac10c896e8257287c1c1812b0fd1019e4ab8a0b142619743fb896f064a019c3ab85b10a7e1bdc60d8877101720ec39146b78da629ea21fc7590e520fd40d3887480cf1c3c03388568053287c40a802885ff16045de4029933e10fc50f81fb14260e1457088130d6e202c17f80289017287c21f8387070a170c4098a6f10962b8435b8045070607ec2cd85eb0b3221441af835d02721aac24f86e10b22133a014ca1d070635a44d880291226280221fc43f133d05460a88726887f287c40583e9140226c450e8a1303f604ac3f48d69005221dc0a8c6db0e5500a64b7865d14162874385885715b6208456e88e1115224644eb86790aae00a42d38b4102a21a8c4e28415044a072c05580af087e29720a8c96f1416255c66881d1194d00a650e85570cba1c2c42b8adb141619e44b78add15622384454891900522fec0a8480b8eae2a7a3f4c57f0db62442095c9b103f6282c50e88e11152246432e85a30b6e16ec40985bd0b62275c50083e90ef2155c42b8adb15ba19e4095896f1ad22fb40148151938a1a8c4ab8cd103a2103c3f481a2825719744eb8a1d0ef2215c558855702560da41378a751a1104ae50981fb1416275c1328a1d0aae19743bc885715622b6c33c82d1146604ac09d81510d5618360f2876282a30b4432e877910c21dfc42f883504ca238445489190dae119c351895706561b54369860d033205441ed80a9073e1d7a306cb4114be1ffc38d880b02ea1832519c8a9123232bc3b8429985320d924e6c25b06c525d62db887702af1c8c43a883b02ae31824acc5010a8e188c0bb85870359218e00a8862928f0dec1d483f0923b005c06848fd95f6215a239c34103ca0932048c98b173e2632045c091011623f42218472887f10fc1fd490986fe350a482c07f0949011e02384748ebb1d740d28abc91f3282450889c313aa105447d4885910a01ba21ac4351a0a1c22444c8990e4d21ae3048a5f0992202c306486780b6297c4068a4309de2d12306ca4309de064c306485b92b608644a04853811a023c1ee41458b46204c28a860b0c1209940a2484191321caa415cd5b11f2155c482481f8e0625ea40bc67913a9201e01c80370ca5142e2bc850a8543197415047ff94be1dc45f58a428fef16c43ab8b6c8fd302d41b882d48fb31d5c39447cd82ee054c0d647138a4e160445f46e38ffe106236fc5ad15511a86250807c8d370cac196891c83f707ec640463f818a149a0fdca1f0d6207ec4cf463d874e1c22310c6b10b621d5c39144f38b0228f226ec0f10079135e29f8a21147a22ca26ac0c705d511864af831312e90f2e066863e85bb18ec00542c786f22942131c8f70b35086e03e83d083db04cc1ce41bd9a8213cc26b40d381a607ec0228649037a078c0f683bf0782086c4038a6e843708bc1e841ed808a19240de81e303d6034c34b81fb03da0e041bb82630dbe131410d872d0b35086e1c0849f03c604ec09c835f0435098e0fd826306d63104258859e84c704ec09c835f045e086e37e86990436)) (q (ReplayFast.packedGroup 6 0x28ca3afc06d0ebd206e28f881a9657006c603457b864615ea58fc543166911ce15f8472960f198438747cf89861f3a57fc325182106f63a681bc8e27179438949498b6e14824a0c949128128d61688a3486630cc458845538e0e154a57bc17715ed017613f805c86930d341a44afb97e21e6c0e4876c811f02d42d38cb6811b023404783de95c7176c0c9860a920f2ee44838a9d16821b5438d4ac7880a1442494c92912fd2af625b86c2953f23e4358888a950724340f4825704a60ae410f4a8183d2359a486c1e3121929d60f18a8281a3028c0aa80d08cdb19b44a64a518de2267a0a8c99f0de20542527c5bb1026226413e87249467221c47c889894532bfc39349dd8536087a370c04100fe1b82497c41513890876008821c8e33070438c47e9837200fa3f2c19b02110f162a287e5196d05463f48737005226741e281510e2624bc354415193361fa439b899d02a220544c9873d131126962db8850878b26743f48029078a1a8c4cd87131279252639d873d13f5250652789a4927b266439c8992878b26743f4873700520f1438986a7125f0e3c59948f98d7616ec39143c580521bf44ce881500521fa439b899d02a221441e28a748123024439a48f5816a28ca45bc8130e3a07ac32448818a4e0f2c4478ac70e55216e63f8998906f277c36489e0902f264c4c48971131e207c49147e98016325a389c5b10e8a214236ec7130a41151e2578632812316b4048448b86823462069c2bf07d5002e014800b01a6122c22d8a1a8917034c4cd41bd876a1cd2069c00b0d321a5c014865d0916116c2a385d70be617d42f785e514521b743848855112e034c35986c102661bf43f483bf06ca0e041bd81bc8fd3004c00a88368dbb00a42f285ef08b61a5c16e80d30d6a1b0447b88b90a4e03242c7445b8d62116a310c3bf07a1151e014800b0d32122c37e85470e6a0e7c1d682168a8f1b6c06944b58782189c03d445b8e86116a131c6b50d8204cc131448b80161a5c01484b50be617942a386b10e861fd4245883e8a8f00a425a85e500161a5c2f78a290bae19743e28708896b002c34b8029133a1ac431087431a521fd441f8abd0917204c2dd827714a10f860bb815307c110d60f588f708710d8624f806e830312d42d040918b36149c0c08302801700a404888af00150b9e1df8aa11026164c63942a190261ae4560400b8016286a097c11502360fca048c99b0017024400588151411002e01480910e9a002c2f2881503462672005c091102a0244014812f075a002c32e8aa90e12217c41a8855112e1bec4f282a10d56119c5ae85d71056229446e8a1112aa14bc37e8447130a0c6c11642a193ca0eb43a686a31422270c5e88b34825f024440a899c801700a4048874d12ea282401480910e9a002c2f285ad0dbe1664615812f03470eb439a412f80521d34097400b80521bec32e82e70d56068c15088570e121c2c00586fd127d0a86048802903460eb4173874d12ea2b6c15089550e6a17cc2fa83d105fa0d841bb821912d90d86014874d076a0af454083ed07e2237c089852685cf00a4048874d12ea1bec32e86a30a921c2442e8855100a29e444b808b03460eb44528a111386279422186d30ca61cd437e85d7130a2e9c6128a7a834700a4048874d12ea2672097ca4914f90246048812f03461b74504802901220d8437e812f03461b7417386fb0cba10d435584670a8e168c245863d93aa15144f2448b8e12217453c88a511ba245450889af13aa25544c28949063207f4207822d0ca510d60148091025e068c36e82e70df6197435184348117242c04588f486c300a4048812f03461b7417386fb0cba2aa4384885710aa217c56d8897106a122c35183610dfa28242eb863c8dbb2bd440987e88c7b356c4f288a511ba28444d789d513fe255440b89850a62296c36a8097153a039c530436189161a8c1738029025e068c168809106c22824014865d15521bec38488610efe215444b885715622b6c4f288a511ba245450889af13aa27fc4aa881706561b5404b8a9d0e6a0e7c65987fe89171974014812f05ce2aa4384885715b6068c04888f906c32a8457a881285cf068c097809100520b9c2f285ad15761b7c6b68599027204cc35581ad0c521b742588735070201bc1b081e509150b9e014812f12ea02440d186fb0c7a1a8c37e800b05ce2822005c8b709ae0bfc065800b098223dc13e8d0885cf1974384885710be2b6c56a82a109e60d6449782e68c7b197435585490e12215c42f8adb15aa28242a482a1087223dc2da89dc843b004c00a87f88347024431e86a3043a216c32e81a31411087645780288347087442b8add15b624f431988a511ba24544ea896d12aa205c207817b015e02d40d1463d90b600a437d80910cba18f421a85b1154110d644084348c7b00a4048863d115f2a8440986b9070a20fa31ec65d10b6220431e485b90b61a8c09789751989216e32e8029025e25d437d8a09135e25b419186fd10b510ce57189ba85fb164c219412f80521d0c17e8afb115e04bc37d8a090052217453c86a308ce1bf43a1865d114a237448a8a11135e27944c28955063207f43298447045922be35186fd0db601143a58743153e13cc42f8359125e2b5437d84d705cf250429388af05ce077c47b4afb80521d0c17e86a3198925de1cf821690b7) (ReplayFast.packedGroup 6 0x33e09785990b3604cc37c86f109c6002c62186f109c625d421c812f0b32033c2cd813902661be400586fd02320e7c1e8849f09a601bc10b82c10e5e1bb20f8c6610cd226ea08cc6f112ea04bc2cc859b027204cc53786f90016149c29088bf023604641e8849f09a608bc037825d19a60d8c0f8869489c71be429d86f909c6325a281c88f00de1cac13d864489c704bc4d280cf0b36166437c8a6f026604e4218872f07fa0d8c570849f188d10c61af87c90e55033e09780cf073a06f466d439d8e8e2692067c6fb019e1be4378800b12ea04bc2cc80851092166c21c899d010a0efc0998c4906c62f0c1ce8859056e2532067ccdb010a14240978599109202042cd86f90de217ec4a48a7d0152055405183bf18922e84067856f08622b44447807d0c92190c0ee86ac88630efc37e87b5197d0916384885d100a022c42f8835109e215c56d889b11a626f44ef89f9141a280c276833f0c261b6430785470d9608f60c988c8825f1be437885f30bea179465d8975025e16e447b85b50a06091439b8d4107a20b0c35b83b503ae0174360827307da1aac11e8430848b32ec4ba86f1143632ec37c86f1001617942f9812f11ee09143a682c31695091665d86f90de2002c2f285f3025e16d428188f704ca16e42d189750bde15242eb83e705060adc5a586e90e620174360827304fa0a7427187090e1a2994185820d048a32b406582ea825f32ec4ba812f13390b760768a7f11f504be65d89750bea17cc1e88cbb12ea1794378866d1a820eb439b85f30bde1be435b812f008a0b1c26082dd0d8d04be1d686f1057a149c290812f0b1d19b665d89750de219b450d46b78e9a31aa336ccbb0df21bc4005866d0e5a32ec2f285f3164a1b9435986c102662e9c642466d997617cc2f286f90de2002c3968b4b0dfa25d42f785490bae19b415d83e68cdb19b4384885d100a022c42a889714f21ada5d3c5f3026605842cf82991942129235bca11114a27944e18985088619a45d38c250d6e194a669c2c104ae09f437446598026097c32c836299a30d1c3cb4cbb99b632ec666c72d18c932ee65d8d6291071d1c4414cbb8df21cfc37886f90cbe17bc2f285490e5a1bf46668405197a04a465d4ccd8872149c054853b0dea1c9c1b68cbf9282197c2a48ce50e12289442b8add05b218c24a0c9411a5532f6450872699773394657c7090ea3215c56d86330ea104de09b85d0995b2ce438646718cf626ea122c2450e1911863388a06848b118433a8244994f18ec02244e78e8a2692271c85f106a270c6ad88a511ba27fc4f289af0c161824571819909ce138a652c99d12eb1d0c4ba4c07818a12d25e8c985141225b4481828a948f291c00a4b8787a20bf61df82fc95a3223c3958bd1180d27de0d08b86929b140c374484d940e26ec4fb8bff129920f6156883d109a08444e0821912bd25ae50a8a0512d208644a8483d907a2b4431a8ce103a225aa25acd0906fe09bc1b440fd803204ec25a80fd14de146c0534b83929214845c182fd0c4d32862f985f50029327e00880150075057e0d8815b02be148a642cd2f0a4d12b636489a886070c0c256851b035e167c1f88c850949324e25680ce992304e41e0808104c1141e25d850691ff23fc032865a91ff23fc32d807d052e2bb2647c52f13c10986130836a98f3279c4b78987067224ea0c0c13b030229ba42cc06b10b12a1612e8368830306045424bd593622f544ab4c6b857a2d2a523c45d148d31863798b6c8857166c099888f0c861cac1a8c42b15c10d1635283510689315e26c849083db1c541b1836b04ee07b2262c4a109892c5e5ca8555084201fa1f2c4f90bc61bb416183e50a7218a2336cb17137619b45014c5394ae166a628c27317860da2624ca6f04be096c315807c988f004c648807691f323e43934c439882190c25b806e9883191c13e864286230c443b34c2f841a095214cc29906d130462de88748ba316842e8859a980f1cac2628ae097d70c341794bd987920d8a5e8c4a115c12f3e2de8813111e2f160f3864483e309ec0f84bc384fe0e725dec4250c8517562d081330ba92e5e3598aea8d8b01ac03486c4970301a40f587c296ef0e040378133047d2dbe27e8494910b0e0448b82e503d6031c0374189870615fc44786bb0d7a04cc4428ac90fa6097c1e481890b351e0e32480450c8909866398260854b0e8415283dc820f1e0c0834887910e23e647c8ae096db1bc4093c12714251f9e0c9860e824f1b2409386f114311d4650186c9140900de01c8035006e1f9a1ddc72307761c92093c70714a2049c3a882a18542244257ac90d0527095c1298293043d28a63a18af5102628a43fa433d867a2e025a5c6ed172e1b9a5a4c93b16d2261a434c011002a004c4344b45897a141a528ca5113351dbe15f81e706911406280858706b5199605a876e845b19941164b438a8a1e7a59ec04d1679050600b8140910322dc4404ab58b6e2ad2567c739159d2cce2b38b3284e306241384b238eae2bd42e28b0c90db1d6c4368b2310311ffe42987fe90cf2f0c433479f804e1e7a59ec5811a891b8601d86e094e72d8465045438a862d0a0a0ca7302811b762db86dc92cb0ea44b24ab5956a252259dc5451a492cd62a58b3a96671a045a5482d8cf620b2138c08104e1210e03688429063169c41848b7916e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5c3e683630f5e0e7c52a8a6880f3138c13780750de201e420f842903aa1afc11c88f70a32147c37c84b51a12197c09d81c103be0acc3fc88b5161108e603a84290702341c357878904ba077c1b18281122e0eb411c82cc83ab138c03a807908520e0420282d104de119c378850d0b6e166c1ce857f05fe1abc5d8827d0dfa13fc54c8a270df61be405482211166197c388885710be2b6c56a840911f622ea03cc4e300ea13cc0ea86bf0ada23dc2da875100f2155409d8c0680f30dfc315825d03be004c1b18281122e34241d682cd048e146c12480788aab138c2b688f706fe18ac3a881d500ea15541e8462b877e27322b6c1d50d7e1bc413784e30df201d427985990b3618fc2c181390c5601b41bf878907fa2414252825d03be136448b82810ada08e611c8d468f1331243ca462b8b3604e42cc85830a4e01d460f863f09e61bc419b849f0fba15b421a8013040e076c62481be886b18ac43241d58de209bc27186f90cbe01d427982d108ce14342db859b073a0e0c2bf8c1f0bf61bf42cc813917622ce455e827304fa135c054871104ca0d8c54c885f077e088456a83fd081222ec3f28b09036607543e3878908691f962db857f0b3218fc25b89048e7f192432e81c1160103f603a856b0b02005c07e4695810a01d421685551882078412e869d0d29138e03a826f0e7e10b4271889a8e7f1cfc3f2489b8b3629bc09985b28ea30f0409c8c728e7f1be439f826f0b3604cc2cc858314de01d437885b3080a212437d84d90df2197c3a886bf008a3314657853f0fc222ca3a8c6f100ea29bc2cd81330b661be432f86fd080a0e7451287510e15220e3648a028f9b066c18b812c84df1bc413787cc903f2b5444e4509869626ba137c5091a2e09ba284c26f0b6e17d42f98b8684df09bc284881f133a09bc284881f0bea01d46008581085a0f2c0d785f311060eb41bb836307a20a4439683f0910709bc28486f90bde28ac40f807518021604216852701521bf459c89e5142224e44d7889d176a2b5c477481f80ea10b44404509903e26741378075085a149c6008581117e167c2a785ef103e1be40548a2b05320db437e850912d2353463645098a12215c3848a3b0e1a28dc189897e8a9f17d42f98075194200442a784a4903f33341374817908213fc36147e58de21f3650a86f919c509be378826f143601d439683e48f6b0e0432c43e58b6e209c391872707ca09fc361426f84de16dc2fa85f307a209bc2bac5b705fa267227fc841113220e2137c26f133a13fc2ba475f8e22217c56a88168e6312bc25586088d5718244ff466d88a6100a2bac26f00ea19b42ba86ab080a267437888830dfa2ce467b46b78c66197c337865b041e25aa355c0190be6149c68884a5096e26744418b9b0e5519b613785f50d5631ec46a85290cd91aae03a826f0a4e16cc0b0866d975a17ae395899c8adb1aa402784948a9f01ac21485b284df17d42f985ef0bae01d41378ca10022004c5ad821d025e007445a866f0e12215c42a8adb112e23442a782ff14ce29da2a7c4050bea17cc008807507a217ec2d9806b174d09be1378cda8a132b744b68d4d05b109be137872d077509be35f8bad04de13fe3968826886b012c27f86c9086a278227fc97b12421f944b944358d9227ec49a881f135510264fc8a9313be25fc40f89a884df0efc2fa85f300ea09bc1f284a515c22fdc32c807c87cb10a425b86dd0b3d09be00c841f0bd61b7454342179852166a097c6fd152101d6097821700ea1cdc13789a50a122672137c12f042e16b42cc80750e6e26943788d2104de102427f4217825e01d439b89a50123267439b89a50de2068c6a040758df601d410b812f0df21bc421a800b0a121d3c2d6859901221cd41f288488a8f199c33489be8a131d3c0d14217825e01d427386f11436085c09780750b5a166421a874b04de13fe27c8849012110d6097807509ce336a204cabb027216b42cc874b04de13fc27c84a507fa0ef61df873484df1d2c55d85ad06b618a42be87cc842f1bc4097807509ce2aec09985ad0b321be450889c313ca14ec334854f00161c2410b86fd1886102203ac6f100ea286c03a812f0df21bc44d2874319c901d637d807484a30b040f28256819f07ac2b64075819e16dc4ce86f9025e033c03a822f0e7d01d606785b511ee16e437882510a32147c03a83810ebe12d468482e507820ef405281e50362014c56c4075819e094437885490b6e23dc09786f90a12002c137839f077a2894336870d04c6109c42a811914aa01d219cc13b0302168426986e904da09dc61c407593ca26bc4c2896d10ca0ce45f5813b1272035c03a426f8df21bc4005812f0c4e1bf43368263084e046443242518de2152406785b70b6a23dc09786f90a12002c13783bd0a8e0e041288263086a192a128c54904a21c34656830b151d094642e8a79142227944e189af130a28242218319115a2ab44aa81f30582350c0f28251068e01422a3c6f90de2002c2a3466d944a1024386426f8df21bc400586fd0a8e0e043af83630196096c137826d04ba01445fa8a988a8f28943868c4108132844452891513ca270c4c28a0903e21022284c0cf09c716dc66d40cf8df6138c4ba899d0df21bc4271800b025e166c2cc8133042e033c117c74d0345085e6158d070d5e1b0408cc1e10c89) (ReplayFast.packedGroup 6 0x1bf402085270152148429f8075183e0f2c17f85990de201e40eb897504b213dc24f84d9092a01bc1c0825d809e350c12dc30b073909662cd813900f225d4310859b027201d460f863f05fe166403c89750df20f443c482130702013c27e87dd0929084e62487890576164435083808083011403c8975008205f44ce41ef8e9a212427b8b150dca076616186c682fb08bc03c4041886a01d402084290de201e44ba804503ae1bf40be85b911ee147c14e825b03de1bec45982130dfa1bc41aa807508520a7447b841f085a01e40eb89750c4e31cc2ca86f903b20f4427b807f09be097423d8cd304dd07661aa807d03b20964137425b8dfa01e44ba86fb014a03fc6288338835f1bf431386fb01fd05f602286fd00ea010421684050de201e44ba81d70b32166c42484d90df213dc37d817d116622fc0d78213873e286c69f8cac835f1abc683825d00f201d41b1827f04ee2c84291417d8b021264026828c826f01e43a68075149229f42dc88f70b6a0b0c58a884681fb04dc423404180f23294022807901fa08bc02040fd8de201e403a81d704c62b92020c6f100ea01e40eb804502fa1bf407e825b0df616d40d78975053a010207ec07912ea01d407e8212808322cc1aa88f703ae0f4427b804105821ba413e825f049d0106027849508ae113c020825d04df286c204836d12ee0d8a12fc1f3143632b442a8a5504dd096e0d780450de201d403c81d70b02096c2da8213053a097a109c1810276084c2d0425f808a01e403a86f103ae06bc2c0825b0dfa16e44ba825e853b04e41e08a5684bf16040d883d109ee126c248804d0876115c12f86fb06a602a407f812284bf286c5048a6512da28444818955152a261212dc5990b3629bc09c83fd0426004c2528041193e13f4462421389ee315a0d7c07912ea06bc4ce41ef8362160427141af80f205f447b82b70b7201140de86f100ea075c4ba86f9077e1bf412d829d03e63104315836d00ba07bc37481af06aa2e0c24782570812286a0d7c58114362894204804d092e282421d843682fb01140ea8074808b1bc403a807903ae17cc2fa8045002206bc5f3817d018a0b3447b8213056e0acc3a686e684271bc403a8079008a17cc2fa8011035e2f9c0be82cd05fa168c2eb89750426097a166c42918f62fdc60c813100de0adc1668b20842701140be80c50de201e44ba8075035e10a42f985f5002217bc2eb81d705fe168c47b82fd056e0acc1cc86e9061613841bf8d151335075e345800a835f01142f7807502fa18fc06284f30b26029c37e88d882fb01140be85f30bea15d4008417d8be601142fa8011086a035600c807912ea01d409d8bf7077e0d9425284fd096e075c42c40458bea17cc03c897507a201d40d78429083e03542fa85f30bde175c03c89750de201f43da881b0712168c2dc88f7056e077c12c82b31946084c02286e902fa2304242858504bd0e262f985f500ea10a420f807d0f6a206c5f3842d00f225d43788c7b05fe1bf446a85291832225440e82e50902076c0eb8358835f06bc0f6c5f30bea01e44ba83d0835f03541e585f500ea13cc0d786f10bae01e44ba81ed0b4623dc15b82fd04be1d341da838907e10dfe1bf870d14350dfe42f88350d55097e4cd89230a1227fa0f6c0d5079617d403a84f3035e01e429381ed0e9a0af41da83f305be0fc20f6c0d50a4e01d427985ef0de2135c03c897501521bf450d8cad16720dfa06ac5f50be601e44ba83d100ea0f9420f807912ea01f40f688f70b2603544ce41d9856e1a8c10381d9049d03561df80d484270f0c109829c83db01e41f28be700ea10a421689750de207b437c874d057a0ed400586ed0dce120436382c7183107b61f28075083e01f403c8975133a31ec03c8075085a10142fa85f312ea0efc32c813304be07bc0f688230426081c14643e58bea17cc03c897507a201e44ba83e51339138e59e835302450f9617e83e4886f2ab45084435994a01e2204ca6517a10f9603c897500ea14842d985270b0229640aa829913390e7650d8cad06ff207c42f42cd84fe09f43c042b380ba20e2137c9e5127225b44c2832716a5091e34e8b2c82533534422891e80f301d437880790e6e04440948c870b5a15e42cc862309ea2124285411198ca0f9203cc07500f216b42f28579157630dc27385990d7e091c4248045010613d426c86230c4a12643a78153035a0444622424780f2142c03a40798de201e44cd807504de10b403c82470852267440d85b7102d09be03c899d00ea091c279807904de1bc42db839d183e17ec26b80a90df21bf44408b390cbe1d7a123c079133a01d4123842d00f2101413786f1073a1bf46aa42498d0e3102123c0791a2e01d403c826f0b361b744ce4239869a20ca0eac7f7042d01e613784e300f210dc37c81d500ea10b447b85b503d60dfc3a8862b0d2a342432c80150a361b820eac26f00f2138c03a842d0796075437c84370b32166c2938139047201b41bf862b0d2a256211cc337096e10d40f1864883ab16dc447857e80f3138c13786f100f2075450d8075085210143788a0713fa16dc1ce82ff0d5e26b449b86fd09fe1bec4c180a913c622cc37c87cd0cbe1ddc3d841d58de201e4271826f14361bc403a84f3126e27f42db839d070615fc60f85fb0dfa16644d68abd04e6278c26b80a91306)) (q (ReplayFast.packedGroup 6 0x32b407f804d10e2094412b8297040e2ddc1b1806b05c22e9209ec9d510ae215442f8adb1562225c41a8ac50a5e312c61d882b050626bc50889ff1412296c3308679027a198422480e501ce290c18f81b714bd075e2fa85f3172e2e043da8b7682fb005c00c82e713aa077c37c85ef00320b9c00b85d71442275442b8ab1158a215444b852f1876217c41a882b149a312c52a828312da26bc5088449088e1bf40be898482a7198433c882100b6297c4068a4309de1f9a029c01902a628a44ce801902a628a450d801902a628a42f789e503ae054c1df8017003228a42f786f9001628842fa85f30bae07643e2802d061624340298aed06c60dac03e83810b262c9435984250989014e1df8a21052e0a4437e8cad155e014a0ecc7c50e1207c44de86751405075e0a98017003228a44ea415383ae26740eb80190df2002c2f9874316960aec54f815283af00641738a1b00320b9c2f789e5002e175c2f786f903ae07640efc02d0dfa28920ecc019002e0b9c2f786f91442215444b85ef0bae33aa0ebc9d31396271c4d089cf136625841588855112e23a20e4c3bf02762bb41b28291070213f4374805d096e2fda0a9c017131a266c4ca898b0f460892029c0530b162f940d8815302ba0d920a2c6f916d900ee2758b908033318437c8ce50bde1be441b81450bde1be401d801714420a0c2eb80190cba072450685470cd625440f486fd141a227c48789811482215444b85310a5e2da407380e5126a0c7c1a3804d03660a4a0e4c65d0cce19ec33e89a9137a253c37e81e912fe0c643868855112e24a41a3804d15e900660a2862f0bde1be401d82d1002e288414185d70032274448788d713f626ac50688eb10aa217c44b8835153a14c429788e914b6111c0e386fd1301071e475885f106a215444b8b6901ce039452187a70ff602dc05587310835006637e85ef0df2071c00b8a210bae23ac42a889710be20d4415885715622b1442e884f028a00ec1418019039225c4396888702790726364846711d6217c41a82d113f226a452d86cb01fb23ac42a88970a6203940738b69187614bc521879b0f4e200c05b844d115602aa00cca21187614bc67880190d92296c4de809901f9071e37c80d4828b17bc37c8145106d06de0e48b08828b1be432f80170bde28843848855112e175c01d8cff10ae2ac4562813708ce217c41a882b15b6071c4fd8a0d140a2a7433c8a17028a26641c181b6838f1be43be86f900760efc2e68383008a06de3968726826f1c2442a889719e2091429786c9199503f62768441042208f43074091802e263201dc6f919ca17bc37c803b08ce005c2eb8091026e266407e8a1682fb29ec0bdc449156220c423880e5063e290c0db81c717c6297c65a8608826f04dc37c877c826f005c2f786f90bae00ec23380910d9204da09ec6fd130904de50880fd8e5a221a06ac01711850246510865f192e01e6384885f106a20ac42a889714aa215c56e8ab115b60a0c1df809113a2235c44f89fb13c226ac4b48a05141a323c0478bb90a622a74191882110d6219c06b8b4100f224d438d8951067a11c44c040918c621c2442f88351056230c4418837011731fc384885715b62b9c4108b6310aa225c5588c3b189623d4526808f050a038c3658bf080f307440bd850f18b100ee6b183bf0be617bc2eb80170df21cb437e84630a76011401d8a210e4e1c8c1b68387111e32fc6728cf10cbe3584384824510ae217442a8adb100a29e444b808b0c62201c219828b19fe23d435b40758a8e26f433d8a0c808b204c2c98a868077336c37c872d11f21a9a00cc9f9139626e458f89da802f01d403c80170bca1d2c36f401780f225d400b8091003201e44ba86f1002e350439b80750e6607b415e803b085201141c585b905f22df201dc3cb09e6237c1f883f307160b7c2da8526803301e44ba80170122006403c8975002e2f9c01d899c808b005c5f3803b103601d4214842d00f225d43788d410e6e148c24084870dca0764376403b8bea17cc03a8429083e01e44ba86f11a820dec01d8bf70cb2086a00cc07912ea005c0488017003200ec21a404187e2044c1f6403b8b2623dc03c89750de235041d6837906c9006603a81d50bea17cc01d807912ea1bc400b8d410e6e01d439985210a4e1604688854f057a324c00c8302807701e44ba86f1002e3504117807912ea1bc400b8d41075a17cc03a85210a4e160445f859f06ca153c06a8a58802f01e44ba80750de2075c0228041002e06f43a6803b085a107c214817d071607bc2cc85a10b7223dc1618b1501fa0f8468583f08077011403c801700ea06f437881d702fa04da00bc041002e16e447b85b500ea04f420f851f086a01d437883810dfa342425a875105ca07940ef813b03620d6401d803d0b0904f603c8975133a01d402084f3002e16d447b86f100f2075c4ba86fd0ea21bec1c0862b07a213dc09e8d09056609d4374413d916602a428d825d0935005e02080450de201d403c81d70b32166c17f825904b6206c29184890df2206c424808300ea10a421680790de21bf400b835905ca22c42944017909202140418017026233ec0ed8894802f01bc09e81e50582005c5fa425b8de2010403a82ff008a096437d88b300f225d42148d070d5e1bf41c081df05d20b8c054825a84b301e44ba899d008a) (ReplayFast.packedGroup 6 0x1dc0fe865114f625441fd8347081e0b8c0f48a0480ef0394070871b0f4a2b143298447088614b418f8a5b0f3a02dc57d81c680e300b442a88970072023442b8ab1158a21843bf885f106a295442e8a7915ba023c0e4807104020bbc30f8bee80e32ac456286530a5a05ea031c8af141900ee00b89d1115e263201cc449042500ce37c877d0dae1be441b86d70df2005c5108033070600e432f86670cfa28bc0a98a2d135225fc4a7802d03d2217c00782e315aa02a41a387cd126500e601986d70df2005c51080391186081c67886c9070628b400b88c3149a0064008897f0076131c3888855112e023448588610efe295442e877b10ae2ac41c182d10d9a290c3cd87eb0f0e018c1cf8cb300e22e2c5678375054e2ffc0244071929e07a41718a69068e24ca031cac90266223c2bf85a3158e22da01cc0330dae1be400b8a2119fe081c25680170dae33fc1c18039098e018c18c8a2718fa25f2031c6c90e12215c5588ac510aa225c5268383121625fc501808d18fe01c40e0839f0742003c5648a430152055409d85370ec62f8c0e7894e80730064008803880671be425686f9002201e400c80330cce19ec33e89bd129e022c01dc21d00ed00ce0088019002e288437c8a250e1a215c558885d109e215452a889700f2035401a8a4d0072131c5628add0dae1b243668631121625fc238808f148600ec4a78033011626f2019c70d10ae2ac4047885514aa11c4562885f106a2174402882d0066232403180990a5a150a01dc09f0075022e34e8bcf14de166c58b8133111d00ce233882d05560f4c5f1803280f3005c51086d70df2197c46184ad002e28943868855112e00d4526868f0032004401c84c701160a3c03c408b910601c638688610efe214c42b8ab119662b6c63f86790422186c03885db01161ffa01cc039043b04e41e08c530b76166a01cc6c900ed00d601c80350a66231a10dc71b14ba03940fc42138bb214ba108c70d10c21dfc63f861b10ae2b6c3378ae70cf2214c42a8897156232cc52f86cd17f2290a103c039006a228c46341f18cf619f44a241ef882a19d411280ab038207b6054800e83bf1044530413d80a628545028675137d014e0298461138100ce3848a2310ae217442f88611562201441a877f0066184415284ed09d626d4047895e80331bc400c40538cde19c200cc05300321bec4f240538df6004400c86f900a620da00cc019027a286a0ebccd112710726451865105e9051618c89a6827b04f400c899c827b14ac37c8017003228840428011077e04f40a2800b0392075c0ec8643109212fc2ea41d98d821acc0998c5283af02142cd85990266212462141c9839228443308a08839300440de89af14221c2442a889710ba29e454e880710ae2ac45628adb077e004404081af0dfa1b5c3138283122a27fc4c28a09011a1dd4521871b101a06044b681b70b462f8c2cc8097042625520dbc70910ae2b6c5048679122a2ac4562885f106a2dc428a84150152270c2778611031606640cd8b411272025c4aa83471799060633c8821011e297a0bec70910ae2ac45628cb1168209ac584415393f2199c4fd41458032336a09ec019026f005c4ea40918f86079c037408d8bb63302018c3191461006637c80190022014c6b1401980221be4029801919e20df401840798d921c2442a88971876215c5588ac515b6242c5018967011a022a029c00b00a5006600c89990df21df400cc6f919ca0f3400880790031007604885470cce19ac00e89508123283433d867d137a00744a74079910e0efc042818100621c841c3871f070a312435785c30c9201f40dc871503ba0b3a00cc0190a561be400b8a210cbe01e2046c90b140619e404840798e12215444b8c3b10ae2ac456288610efe2b6c1e682830022005c37e803106da2b841c184a9144a023403c8091149a176c3648a0512d204be0478906812327e450189670bb61764410808f14c101e6295813708ce01e2029c74309060a543738c1110a101162c18b8880631e243158812803b1a745e7842a8033024437c8017139e00441df848319f9004663085f50be600641e880190be617d437c80770fbe218c02280170be617d443485ef16b615040098ca100221efc3dd80310bae2a44364801d14523034189870d10aa225c625801710d215045488a29181a0c4c386885501ce215c5588665112e2b6c3f8845b120e0872022c2ed025d00660a2801900a629440228a1a80a717bc00c8053027a20544f2413d8bde014c37c883680a717bc37c8017144200641da82830bae014c40a874d057a002c37e8bc70dce1bb427089d502a60c2c09e870c82a70fb41f9837b071609fc0ae839a827b0f3442a885f112e20d46258c3b0a5e28444ff8985089218243078b6901ce169c0ce40538df214ec00c80451332006437c877d008b1d1c1da837d008a1c9a00cc6f10bde04f44c78019027a267200cc5ef002e04f45288019144228a437e8a250e1a005c2eb80190bde288437c800b027a29443a18a29131a014c23386d710ae215442f88351056265c4c9898902fa225c297844918762ac45628adb0506256c52d8153132905f658786b109c22f7c391413d80320b9c50d801905ce17bc4f2801700320b9c1df80530bde1be40058a210bea175c0be81c903ae275409e802d11d60c2c53282bb0dfa))) (q (q (ReplayFast.packedGroup 6 0x1974512867d0cf6175c00286f713ce255c4e2870d10aa225c2978b4908761f82021c005143a01c4512870b10aa225c52a885d100a213c42b8add1562175c00289d7130e26c437b89e712de2d24238843d0bae14bc21d853101ae0014267828312322384454864d17f2290c3cd87b71006010c4e2844d0d0e0fdc32d821511fd010e0458d230a2e16a40548cb50242010c23a408b88d2104446486d880ef001463285b70ec2185c5bf8ab5085e31ec65381330a0501c60028a19000a287c0028a0b01aa033c0028a0b000a287403b808b0b62179c2f185e10bfe175c00289d71152238448c8987136229cc37b809d13ce337c2028c7f10aa070444b8823169201c44b7800f070615fc05f87d31096165c336407199be215c56e831900e1022e04580cf800a267a045c0050ec2175c1dd80cf0e4e0e0c04540d58cde2872045c7610e4e0db40458a0b143a289451f88e710ae217c56e88351056275c470896f11ea0b62067c5931026017463a409d93ae24bc5054077800a267c03b8005143e16b404e8827197a1c9c4a485fb15c215f45448c14813b00145bf8405011729cc50e4077800a1d8403b8a15142e26ac4c083190b6e209c65e872712d201e61b68c6c80ef001450f80050ec216dc0888827197a1c9c4a485fb06da2b840548a891826167c5fb835f117e15bc4668a4710f601dc0e081bf041628044b7807912860744505407980a6213441e895680ef014c4b78a0b146a0b543ed8a6b0c690016378800480c70c5c49b403b84f209fc1f8403783d6191201ac12b1682027465b40178d1231c2002c00500c5002e4a1832f1249001637d803b133a002c01a803b006e005c37c8a110c7a279446e88a5122a275400285e500ee0f44263807909f21bf439a8985073e0eb44d783190116168c29c80d514122c1c0678855088e295447240d58d6a1e0c13a86ea819f19845838b3b10ba21542078a79112e194c53d853281171bf44c280050bca1cd41d689af063213e4263807711ba229448a801713aa16642cd835b0c52127c099835d035a04540378501023a0b9413289c312da19a4221870f10ae217442a8ab115ba201452a843d0a861b542388a6080f300142f281a31a41002e01d899d006e00d401d86f9000a179466d800b00ee0f4427c86ed0dca09e429c85990116166a03bc0050bca0f0409c8c530b5e166a038c43d00cd018e01d8a1a806f00dc4ce803b8e26001201bc035000a17941de4035800a1d2c3a28cda800b1bec37886fd006a00dc4ce83e7000a350439b81a2806f001401a8d410e6e321c1da82bd037a00ec01b8005006a350464381bd0bae1be400b8aa9133a3504643873700e2286c34c893f00c501c615e8bc70dce0dec4a386c10532069c5d840638cba1a5c3e2870e806f001401a8d41076a1cdc64381bd057a00dc01dc99d06ee292c4b283f102660d0c46f4037806a279437c8017155200ec5288993006e275201dc9e5149a275450d8037941226145088661006e2454452806312d900d6378803b102a00d4528893d000900ee01a8989000a264c39e899a806b00ec01a4063968e215c42a8adb1562225c047808d120d00d663080050e6e0a844a040058de2001200ec6b50dd100462028512800b1bec002801d1339001600e80050df20eb40088a110d922d7450b40198f1e2d043b6821b01ca318a002c01d14361bf400e899d003a279400e8985002e288400e80630df2285c0058137135e01e450b8319005a215452a801114220064038866b0cd225544e18077073e00141018a6305ee25b407081d6800b0c640168855112e00d448a89ff0cd6255442f8ad514aa001444e8cd112da193c5314005863200b442b8ab110c21dfc6598855112e023401c8ac514aa2b7452187a711ca29a40028007016e187c5f940778c4e01da038c319005a215444b89ff011a00e448a803510ae2ac4562885f15aa004436a8a43019e0e7c06a889d00e225b46998cd112a9035618c802d10ae2ac4430877f1966215444b8039011a1b5452187a7158a29544728a69000a01c405b40cf83b2190c2028b710b462f8c13286ae8033006400883d1192204e41e0836b06ca166c0dd81650f8501e64d78985063200b442a8897006a215c5588ac510c21dfc56d8a11002224544ff8a090072023433086790daa290c38d818102fa25b403c80cf073e32cc1ec87ff04ce2c22067c083101228243308915035e06dc2d18be30b361664132808b82660d8203cc01900220f4464881390036174203bc1d9162d018e00e86f90b99007600e803b00c620544cc40638df200743be803b8e8e0eb41be8725058e204c37a40339466168c409871d019e348a00ec6fd003a294401988af142900ce37c8ce3003b00cc00e89e1115e263a00ec0330df2005c510801d12e200440a8803b1326265c031802d10ae215456d8ab115ba225c5628035011a266451488ed12b601dc4c4843d120e265203bc743153d0076019801d115e260200ec033003a018e5128319145226aa00ec0110df200cc0318017144200ec526802d10aa225c01a8077115e007432f4077805a215444b8039011a215c5588ac515b61b5403b89ab11e228a422d8a4312ba06044d34077915e243c03889690706243c0388969005a215444b8039011a215c5588ac510be20d452a885d14f221840e480e1126a) (ReplayFast.packedGroup 6 0x14541f78ab10e6e1d1c42b8709143903e61a78151139103de0c280a51ad627cc66480f59592267a06bc18501a6035c050841d092612ec25e84b11ad627cc1c6872a81af061406981870d3a1a8c00d80cf01ae03d42498583097635ac4f940f580362ca458d8d6b019e27ca06bc4fb09262c6c31240cf83b60e343b140138222043c1a6804d0026020c07b80f503422a0c07c80cf00360eca067c10f069a004c0d08749018e03dc08880f5009a020c5d4817f030a0a4c0f282e100de12ec25e83650bd5004e0678111021e0d3402680cb017e031c0858013014204dc24b844f08a2198c07f82b9185d004e00d81db121a2c1400980d708aa0eba09bc0a1083a0e2c03782bf026d0446087834d009a1a4c0b6817b0cc6115c08880bf0e021bfc07f417b8d260d340268c3f021e03bc0c281a100f61d2422980c70932125c25c80d38716034c037416d841e0ae412a416b88ae0596278849482a70ddc4ce410f821e033a0a2c34d162104de08e825507d60c0410f411d810a020415c825500ca0faa088c34d009a1d2424c8497034e12e407ec38b17ba01ba06bc03d01fe076c1048252819f0d3417283771622267204cc6870c85022e50f8b2316c101c663089f480cf0b9448b80cd04fa01ba029c005132100d60028a1f023a00cc002803500a6261a01ac5b70b3226942cd8035000a14fc4a48c1b080a12cc40d86af19aa09f416383e3122e090a029c033134a16dc2cd8599006a04441e6800511c224645058a010cde2c9c63f885710ba217c56d884f15aa326c20289490bf602a402984d100ce119c60f858113ce24ec2ed831d01c204b408286050db21b341148b5080cf19bc0028b2710ba213c26885b718fe28044e284ed0db21b24366826714261bfc500891911c2279c21c85db12de1c6c10c8b9880a700145058b2710ae2b6c64d840510be20d43378033134a16dc2cd8599006a0444500873100a6271460f808a80a70014593885f106a21744278c7f0cde0444500891911520f3419f84ed0c1e1b64366814904ce022c3c6831b019d00d6002876100ce28640028053130e30ac4a4853f0069019e2db80050af2142c60d88490966206c0aa8083010a2b842188bd8806b00d4002806710be2b542ff88e1123226c45398319080a13444a485fb0afa15a4054893b13ce04b40c786cd0bb9019e59381450e2100d600289b1141629cc18c8b27080a215442f850b129217ec44b8ad5138a15f42b480a91276279c070846b0a6900ce0028a1d000a28640198737000a287c5b0838f19da04442d88ae90bc217fc2eb88a911c2246450589d70dee279c67c896f0cde1c3c42b885515b62ac456e8897193618d433c88210a62103c47a81cb006a010e65882d88067001450e811d00ce010c002803310da287a019c005143e01c40338043000a261c019867b0cfa199c32e80051426255c04c83410f2d026600286ff13ce1bdc4eb8a01079a175c67c80d7005900ce0028987026e0e342eb8099000a275c37b8005138a246416886c90d961b3450986870dfe279c01980fd0e56050c44741378bae02641e6800514021bdc67c876901af035c42a408d811a279a06bc89714aa271448c88e10d921b2c3668a130d0e1bfc4f3808d0a5e1e4421d87ef0cb607cc1d282f081330f3400280d7071a119c1d3870910be20d4415885514aa21744278a0113ae0cfc27680990b46169c307872b111e1b6436486cb0d9a284c0a9893b026e031c18d8b6512ad054e14f88e1115204040c880510e362d0415489570d121daa09bc8e1079a01dc0ce40d788ce0e9c384885f106a20ac42a8a5510ae2b7445488e11402275c67c896f067e13b404c85a70c1e01dc5e086cb033a1c6c65c876704d62d0203bc16d02d60bca038c005143e01c40028067008604dc67c896f01ae19ec4e2830f00ee14fc36740d7800a010c033813712de33e450083cd0ed2215c56e8077138a158437f80050bae035c4f341378b6e0e34440872b17ce31ec447864105d204cc68840d78e12217c41a8855112e215c56e80051402261c4708cf912de01dc4e284ed0c26183c046852f16d21104366819c80ef1a1c216864714e217ea033c005143a001450f806701ae01da033c0051432010c08885b10eb62ba42ff80051152238448c8a0b13ae1bdc67c896f048619bc5938c7f00ce215c47a8ab119621f8a088c75b0b6220ea06bc043000a035c50c80050222001437f85d714421c2442b885510be2b6c5588897106a20ac51088e1130e282c50089d713ce326c63f853116920704072813712de319c4cf4137811e0a1206bc0d7023b001450c40d7800a035c088c66f1415035e02185b70bae00144c38a0b1402022c2f885ed099e0a0c0678cf9063a03565f4893a819f001448c88e1115216dc51f8a8d11ce217442f8405109e20d460f8949138a14fc2b784ed082624ec30786d9032e0644365826714c1022e002898718161c2442b8adb16c610144a485fb011633e418e80cb1275022e4f38855112e302c42b8adb1402217c41a8a5510ba213c1e6808b12de267c6938b4881172d8c41086730e62261c48c88a91782022c4e285811691022e27686130f1a1b62021c04300ef001450c8071800a3172021c0051432001450f8005133e01c403b8005110e1d8430e86170c3218542ff85e10bc6179c0c48043143a)) (q (ReplayFast.packedGroup 6 0x1ea04dc09b00f5084e1948c94842311542bb853c841f00144f842098abe02cc055418b90c21dfc42e884f055a2e441ee84e103161892098c13100f5081e0ee8d488403151457c802c83e715145b5802c83bf032c68f400980121b8a0ecc06b175a21020ebc16104f60b841cb41c98d9227b20e3cabf10f21af456041bf8546077c5d541bd8d9227ba093c8770b82202c61e405380a6267a053c0a700f5028e1c1800f06d2028c0aa8126830b130c02e8184836f252c0028956836b06ac2c3862c836317043ec40f98e4e03e43924187872a061a0d7c963000a25ba0d6c01b14e906960f48017111e1c7c26a41a3818e0cd4172408381ee1caa01bc6bd006d01fe041807e8343020c04283c6831325244fa4187975a1c92038c6f100e106161b282c702b201ba061c0c300f50606216824682ff154c4f189370aa227020bec5bf169d05de0bb89ea82f70eac08e41778cde27ba0b5c34102ee130425b84bd098618fc0b5838d05c62a3c0ed807b0cda100c028845d08be19540b6811d02f61bcc21c417b8eb606943f983ee82f327ac63f89ee82d705dc26084c30c7e2a5c1a0816b0416076c35f868d058a093a0b5c17902ee130454b84b7068201ec336816b01960b8402886bf0d1a32620bcc177098212dc1a082e505c603140ed807b080619541a082e303b60b940628a8f02ee130454b84c3096e19b4201852100a2117422f816d023a1afc379875d0b1d05de1a08acb071602fa0b5c34105ca122c02e81658982149a0aec6a90a0e126a0abc26d0591052e065857d1879008e0e5800302d20b5c0a5802282a70ccc48488790afd054634e8cd0828b19d4348413f8b821c9a09bc54b0c15017e02f888f0b8e0e1c393407f810a0f22034c38306d208fc034806d04e6173c2bf407d8982148203dc07f00fa01ec08e4127870604fc5d041258e722bba08ec4cf000a2e4a08ac6b10fe904462bc85c1180103be077802c821f21d4066808882170c6458540ff8162145207ec0cd157103de25f82e902c6147c2e740f58152032c28a89d681e727d460d881b129103c648080051231035600289e881a722f44ec40cf82ba05dc0d840bf9a8601ba05dc987142607f417a40659402159406a8c0a80bf1c9439183850b89011638c8516807b145c4eb402988a6108424a401580de223c5754013869a013400980f1002a1a4c0b68c3f00ca01bc01482c508960d24022805f0342047c05f803d08a61fa2022c4fd02d6130437440298176054c1a68029017e0b92014c0bb01e201940378015069a01343498c3f008a00a42298864808b10744324029817600541a6804d0d2630fc4328029009a005434985810b0e2a5c022866c817703c4032806f002a0d340268693187e03dc0a280bf07ae114c20e849480cb00543498064802b03c401485770b02161c2c4834d009a00fc1c680f501761a74246847f002a03f403780bf022a079423980cf01a6359c4ee4015869a2c441c6853f069a045400a82b907d60fd414d83a9076a1cdc12681c101e5005608a80d7071a14fc1a6801505c603fc0e0824107d60fd41d5873701e7287442d8a0a802b02fc06783d7022a0e3400a849d0d3e02fc1eb8015071a0d3412083f50e8e17dc26f40bb807e0e3407880290aee16042c48013069a013405d82bf057201bc0a280bf022a033c1eb80f30d3e08cc07f870507620c2207fc747076e0fba05dc03f069a2c44078834903ca01bc0ed834d009a095401f838d005202fc08a87e9023a02ec07940f7871a12ec25e872a81eb0e3407880290b02161c1a682c50d46205443a843f0dde12ec2e740f3883a00542278164817708cc05d821e81e3004c1a680c7034e2f3205dc3b113ed00fe04989f2807b0d34026825100de0d3402682c509fa21c424a841d007d00a6014803d0127001450f406583ca0afc1a4403d93e600a60098239034201341a68125017e032c07b8b13071a033c1eb802900ca00f4306806e80cb114422780418bf200142fe4029809a0d340098125017e032c07b80cf07ae08e40d080bb08a6113c00a80930082001409385c3005207941494041802601341a68125017e032c07b80cf07ae08e40d0844f002a024c15c845108a601041da8065068a1c12020c04d069a004c09280bf019603dc06783d704720684227801505720e34020874715ee03d205dc04d069a004c09280bf019603dc06783d7071a2c4c29e803d00de07942398c67057e333c1a48693043e0a5c0a886a30502013410f829b010a2d142f480a906921974352804114421cdc67f80ab13e100f620e849709261a8c2788b4509761caa009c34d009a043c08880130d3a1a9406b80bb02ae03cc07b80ff071a033c01e845105c60794037841d01e2124a07cc4c30b9d03de1a680c7034e1d22078c179080612c426984a681770d3400980bb01e203dc07c80c7021603fc1c68d2d04820c141f540ff8222004c35280d713e503e605d811100261a9406b833113e503de08780f68177043c05d80f78196149417f84bf091502ee08880130d4a035c087834d009a02ec5f2810b162227ca077cb751895035e00280288177004c35280a50222043c1a6804d0106020407781850342061c3a480a9018e034c03680d708fa119420080f7017617144178a1e817703e407f80bb159206d207fca210b4619740a881b5071a) (ReplayFast.packedGroup 6 0x215c42a885f15ba295441a809b1402287c2db85bd0066223c4eb80990f06155c4e281c109da0b6c3668611016a01dc365819c8137001469d4073800a08ea02ec0050d12017202cccf900ad01560028057000a01544b780590e0e035c02ecbcf143d01660388957064a287202bc07114390156002805503d60bea02ac30b05c601743c1403591320b8c174830b015223f43864033994e204c35e80050b6e275c2d88a01097e2f3c01b888b00e2255c4b78737143a0c942ab870d10ae2ac40028a01143a16dc4eb85570b462b1a009c0a30026275c059896f143e0e3450e8ced130e0c743868857156200cc2888405116e1cac447859b0266267a009ca1d19da261c18e83b8801328746768a190cde1c2442b8adb0c5e287c0518a0114a618cc0e0801300aa13b4004805712de016401a89f480b328746768a190cde1c240518a1f10ae2ac41c68059127603fc4eb4057943a19bc384885715622464470879f05a22714202866f0e12217c41a8a0113ae27d42db894903aa307c2c085d713ce24ec0cb81368013286427689c50286015c20281c1143a19bc3848855112e18bc45488e10b4618042d389f513ae17ec4a48035183e16044b78cc313ce20440e588ab0136002202ac055143a2864337870910ae2b6c319840514a6070442f88350c5e0f3448c88e103160a2403985a30292169c30789f513ae175c4a4803512de085c0e8856f055e279c3e885db043500d61c68cc7006901ce337870903160a2402a885715b6294c0e0885f106a2ac41e6891911c218443048197031a134449d80730faa0abc10c896f071a01661a180f505d5004e50c8a1d19da19bc384885715b6294c0e0863310be20d442a8a5501460f345008919115223840098059095212bc20684ab0e6218440c584d102de0a240ce879b00e61f541578219038a0cbc111896f0eda333c4c380d905e9004e50e8a190cde33b4384885715b618cc2028a5310be2b5442a889710ba213c5588a1f01460f3450089191152238400981d103a6255c1178b410f1e138427684e510021e1c4e2804b015a275c20788f5050a1454300860701c6279c3648a130d26116424a804d12760c9c08440e38a5e14c4071844d0da22fc2056c4ed138a22a448c878f0ffa1014286841902d602a4056893b0b020622056c66f0e12217c56a8855112e0c9c056416b8bf627d2056c8a911c204240c8860509d622ac36882328027286450e8ced0cde1c2442b8adb14a607043198855112e217453c8a1f014628044b7838d0026331c4c380ad07f20be4171893b0682233c37f8b5913cd02b60e0838d198e261c286866f0e12215452a885d109e246445488e1015a0c2c1a0834312ae24ec0e780250f1e03643fe82f50832088c276818a815b07041c68cc7130e143433783cd123222a447082eb0152032c056893b0f1e1ff420c84ed045e009406c8b32815b0e3413281cf10f2255c395816b18b9004e50f896f0146286450e8ced0cde1c2442b8adb14a6070400981cf12ae0d043d040138cde1c2442b8adb0c66275c2078b370c5e02744b78a53123222a43c78787071a275c05681c10cde1c2442f8ad510ba213c42b8ab1079a280448c88a90a2a084411b8957045e012c0098d670c0e24ec1128986846f0e344eb8857156202b428a85a30e56070448c88e1004a08dc49d8c6700a508de4fa85a30382217c56a885514aa040419780d10b3e12dc667898701b215c2108c00f00a502b60e0891911c202a417583410686255c056893a83171c2455586d8830f19ec34840a38146287a086c0cd111d028e4cf8ced0ec228740518a0b110e27d2051c9b1143218bc337818b12de0e0c0c387250e4e130c037827d056609cc48b80a317420da41858827073e1c2c54680d110c204341a3877f17a9062e337891911c20c8c3858a8d11ce215c2028add13ea043416c80a90bf623d44eb410d86da04344eb85b70e4d05862db872a81bf09ec0b0806e81b7037c06d8a4482bb279c00289d8808b2b6c55880450c6d043600284170dae0f345b0891911c204344b78d6906de0dc44738285046e08f2086c0050c5e143404e84050cde1b5c1e68b610e0e0db44cf818b0b4616c440985bb14021d8457987791086293c48d827310ae02a41b48ab1196e164c06889e7056a0d1c08b810d0dfe08440ae423d9402155c5f685a30317001420b866f0dae0f345b0870706da246445488e10e4e1d842ff818b1256279c475854510ae31fc558826b19621dc40958b42831718bc36b836d0e562eb400283cd0e0e1c9c3b0850d0cde2d844cf84b70f922af4132827d046e25bc48b800f06d22e8418580d10d3e165c1cf8a3f068e062c4ab42378bfe19bc00286d7079a2d8448c88a906e20c8c09588e705a61b241e2823394261bfc4f3422f8db2099c144878c81fb21e41c9887903d60ba443c81eb0b96223c28f86488107071c07e88790b6e1c740f580830c9103f62bf80fd111d08a619a8a8e844b0c7408440d78d12035a10fccb70a222fec645421d8a2e1d540824043816a010a10dc4d105121c6a0a2c67514da051208cc0af05b5030661e85c101922ff4447817d023203020dfc55d037d01960328a1c824b158409240398a8200e210ac54d0f99022e0458236818b0014627407b818a01ea09ac13500f502f605e807a8183030403d413b8276)))) (q (q (q (ReplayFast.packedGroup 6 0x27d401789f304b21d0c586806900a5034e4fa802100e227c412c89e9005e27242ab89f300e6268c39e8991001e07040f481790e8601a4550402193ea02a403889f104b227a401789c90aae27cc03989a30e7a034c2d185a50b4e1bf44bc83190216215c42f886115b62ac456a877f0a2e05544f5841501ea1c9c3a189ef14a607040bb82e304420d1c496819b02122d540104155843a223c35d815500a622243978ac882ef01c44f8802f139201cc4d1825913d21bf44bc810b10c21dfc42f8ad510ba1dec18c80a901a6168c2ab89f3129605dc0e7872705c6061c3a181c1018e27bc4968b1d0cfa084c0cd8b5e839f27cc1c18990830f01c44f8825913d200bc4e4855713e601cc4d1873d0e560b8c447887504b905de4a5807113e200bc4e48073134609644f486fd12f2042c430877f10aa295442e884f063202a406985a70b46155c4f9873d11220b7c1ac872b0e4e031c3a1888f13de05dc0bc89eb055a2e445e081cf169a0842069c07113e209644f4802f1392155c03989a30e7a14dc18c86fd12f100be03889f104b227a403989a30e7a061c065892d0aca0cb4386885f15aa00bc4fa86fb0dfa034a0c3c9f513e6061c07e89eb10f201c44f8825913d201cc4d1873d170a27bc029800f0dfa07040f2830711cd061e4fa81870df627620c3c07113e209644f4807313461cf42a58187019624b4196870d10be2b5401788bd04db1bf44fa418784b227a403889f10a9627cc29384050126061a10ec57f00a5061e4f5807113e208740c3817714d908764f98b8513e9024e2938093085e190442042058292303a0d1c07113e201cc4d1832304b227a439e8b0b05621c3438589c913b2158410289b712961bfc056821c817f22640d180be84cf132c0dd40b782ae091c3d480b682eb1cf40c9817507b508c63c5801f00920f541184263819633d2017c073134609644f4807113e202a4065892d0aca00ba03cc0790e55038e3a180e281b30fbc1f5875901b101ce4f9899100e627d20ddc5df030a20a20c7c747154505062e58140830f09644f4807113e227bc39c81870e1228ec4db81bb02ed040e39d83230e16215c56e843c81bb063c06e810282eb05c40ba8c4a810f143c043812a84bb07040bc425984b2264448989f284b327d4124c9ef03931be40e4422781a2003a0bdc3a902f508764f5866113d9081603889f10d0219ac33b89b713da01ec4f541f989f606d20f1cac304b107561708522828f051c30841bb80f627b20c0c7430d6220fc48884bf15c1039e1d1819681bf215444b8bf88187039c179817501dd02de28b814d016d004e03d868708ce275c4fa86ff143e261c49d89e701c2004c4b780b300e228742af81290c9a097452a889718f20bd46318b4903f214cc2eb817503221f2c401844d000e0fe44288205043a1cdc11380aa817b0d3405e811e80f701ec0c0842d0d0e092457280df0f9e01840dd80c30df2005450f41bb81be01ec343842d0c8e114c0dd82350cb5037e34380df15c906c62eb89f511ee075203dc68715ca01ec06fc6b11ae101ee37c868711b62b9403d888f085a092443c85270d76160432380cd114e037c45f8369133d01ee03d81b083773084216868715ca00a433684d3168901ee343842d0c8e078c1248ae50f9e1b142938c430cda01ea0d8c68711b61604216824915ca2f5c3e786c50361058e0ee86890f710566049851d0c91038e071887681f3148c29080c9085e140a071cab3154101a61c180f901c6058c0ac81bb00d1097e39b8b3080171a6c005420384060e84178425d901e1f5c5e9425b8312203212ac3ff0c8505765058a8d143105062e488790b6e2b840a08a8481ab0c940e88ab718b502160ae854b01aa1c1c6054081810a020402041b19022149a087c10f0361031634e85cb018902b634e8255015a031644780c484b301ec291422f871a32aa083c22f020d09562168c1e849b03240b3420f841e2872039c747075a01ca0e2c1c5026d03c60c6813681b703c45dd40c1818203c406d421f81e2030410f41bf81e203040df402381e2008a123c0c101e2322200cc0c101e20062122c0c101e21772121c0f10f1904be06080f1025d090606080f1119108f607880c111e904ae078812a845b0304078822c847703c43b84025818203c40124237818203c4142423381e203045a1422f81e20304637409581e20252112c0f118d1086e0788be2843303040788bee833b03040ce4217818203c42054211818213aa0f3c0c101e230220e2c0c114b9065e06080f11485064606080f10f35063607880c10e35062606080f10ee9061606080f10f2105be078877282d703c43c9405b81e2016a0abc0f10f1d05260788a5e826f03c45a040f58706014a071c38318ee03e2004c00914150366148815681af168c2bf40c18182232a062cc0303ce21e2060c00511c1012e68189b50ab6271a010c0f10042309c02540ad8ad610b445c409b8afa0302049c0fd0a4e10bc44c82e880e70df437a81850e49007e00f860a80bb28042ab89d680ab01bc2df8ad28067159c5538b728027001400980710136028c3418a1f102600cc62040138026024c01988b68027001411d80051a6a001402a893b013628042d189d70ab201c40094055800a25bc4c3805d00e228744ab8101079a01542d188e100e6286433e80c50ed2) (ReplayFast.packedGroup 6 0x172402881630616077c065819304522fa402a81db0a4e12cc21184dd014e033c08f823506121bf468d81a10082098a02ac07100aa2e14045c9b10656255a02ac16300a21bf405140518296078c59185c1011601c40058051038207a40ea81d70a7e0cb4105405183ca01ac036830b02c601c4005805503c62c8c38080510d7605640be405180a204540c08253041a0b2a0ebc071164624d40f2806b00da002c02a89270cf6078c1c185c1011607040eb81e903aa149c498853f080a31620f1cb230b820794045807102c60c2c11482e30382002c0f481db03c614fc105832d126a31fc498420b935631fc4d341e580e2058c185889904520b9417180cd00de079400541dd819a21d2045c08b00e1063e591824a8303014408a825682c70c2c031816300a505b612f824882c70e0c547403180620c1c0c0415582aa22fc034829109662dfa0aac5230a4e185c259826282772d9c14b842f10f23352073c3a101cd04a603487c906cd03de615852680fb16ac0b7882480cf04240e7817b07521bd41f180f70282148c03e8067117e0a4426d806881ef042413c8263052206fc147813300ce0964447881101ed048609d83688223169c2d2837302de1fb2071c1dd0416093a05ec75b04f61ca2014c689009a161c0b68163168a047401487c10179028602687490472058c050845304d903161c8801480b3001402c40ad826601a2030c07b024204a401f80c500c210b434e8647038228e405480ad01c604440aa81af0492071c5814155825200fc0628061085a1a7432381c1147202a405680e30222071c0c78213160625ba094c0e3007e0314030869d085a28e445f81550252083c437805282ab01ec090c1210d920552071c69d01c502b6056803e851709ec131425982760a4212ac27b0afd02f60d380bc81230a2c09d872b177a2b8200ec699172a0074099813b04aa190c04884bf04c5007634c829104b20a341428255094a01bc26982c100390a6e55f8725050a2b8214bc68917890a0e146828500dd09e6141827902390a563928723050a206207fc5a701fd060e131818300d109865f388490e820a420f8c58115a5020613080810521064e1c1822881e306640c980f0830f15ac291415f83e2254434089be806300c40af8315030d022e002808a824f15f409340238552008a081c67b02050a4e03684fe80d3167c03442918b3601a209dc13b00d104c60988068851f128c034428d8b7a01a2145c59300d104ce0998068827304e40344289894201a2142c5bb00d10a0e2f8806885031784034427b8b6201a213cc5ed00d106fe24f8068804719fc0df40018002008a093c757024d09de5398056848f09bc46740558af20152048c6990121024e07e809281bb0c5c06e40338d0200ca060c87d018106961a381a4804f009c12340f3800a03ca05fc335017d09d634e876e80531a1c01442739ad2015a137c8e300ad09b62108c5e84c71664034425d8b3a01a212cc5a100d1083e0028d6880e301c410740a380e2028a004c0710011092e03887b2827b01c409e417f80e205fa032c07100c909260388940845701c421c421d80e20fa210bc0710ed1084e0388cec842301c464d41fd80e215220e7c071193907260388562838f01c445941bd80e2162a0d1c07106b1061e0388952830301c44d6417980e21d820bbc0710b190586038835682bf01c44c1415580e228520a0c0710b1d04d60388704825f01c4356412180e2283a08ac0710d4d03de29185270ad61d92031c0711672260c03189ac81c7160446d40838106026e38189868107287c04d8a19122621cc4d8893b00ae0c640418a0b01c625bc039885715ba03dc05480c905b221d41b6816100d101ce03883e900ae1c2c3308073142503de50f893b0ade0552071c0710106282c489887307d2015c5f48b8d0706098c2db840501ee238c54581c11899020e48980e30706020a071c07100ae244c50086b1190627142b0887313620c6417683e912de1c3442b8add01c602a45bc812e81c701c43588c8310e6244c2b78c1d11e617242e58427028228f4053813502be048c09084790496024204dc071127615bc50f80570dae1c0c08a896f19f2038c50581c70e6e026c051837d025e055660d8068825f02a4064888f0e56147c39f86428137071c39b80890136170405480c90cba1f8c4478b56822b01c4693814b0145038e31786d71276287c07181098b6e01a2071c56f00ae14842028cbd0e6e0572010c0fd0e4d0016002802080fb130c03e40678702019a069c241061a0f7c152836f01e101ce38686ff010901a601089f4805f0c8c19d402180e6268c03889f104b227a40108963132207244f789f30df6276407189c90aae00bc4f581a310aa225c52a885715622b6c44886fd12f211c40978108805f27cc0108963034621843bf8855112e215c56e8ab100e6268c03889f104b227a44c8832311221be44f6802f1296027c36a86c913de038c56f811513921bec1b685a30aae19944ec82d717f600e40ba81c3042d00be37c89ed005e27cc01089630346215c56e8073134601c44f889910646092456f81810d320db45df864a805f27cc35881bc804327cc03989a304b227a403889f1005e272401089f501a6252c1958b0b10ba1dec03489ef055a09b433e89791322003c0e0822b03fa042637c89ec80d3)) (q (ReplayFast.packedGroup 6 0x217c41a8ad5115200b436b821d05a20e0c0f7805f04de255c03180210b4e0664659801f0742096a010c85715b6224c0108031863221843bf885514aa215c5588adb05e60bc401880e503ea02da031c101042a068c38b405f938a1a2c1108063127601341a38251187e017a031c85f15aa215452a819b01c2041a02fcb3f070608fc142833705c9005e33c80168063186c31a402d8016028a00dcabf05360a344474017904204da005c06b19021bfc036800a801f0e0c540400b801e002c00b805900c60544018401780ae014c50c8c5d049600044eb89e7005a215c56e8ab10a8a003c00586870002275c02f827b002e006c447871f12de004c09981a902ce02a45e9401b84f60e0c040825506ca0a6400d87d2802f005c1a8809880371aec566807f0036129412e40718992132c100400f80a6003c37f8c80801f17fc000800f00ae092c45489b113ae286450589e712de09cc337815d0e16239c20b823d10ae0f1456e843d010d01560958232801f095402b8001175a09ec1c1800b049626c44eb8a191416279c2a2866f0e1231fc42b885d10aa070456d884f112e003c171863300aa044c08d8117080a0d1c4ab8b9109c2189424985d716f5012e3d5818d074203a2005c00b00a5005e13d872a8017015c00b800100160a0413d804b05220d74028c13315f9012e02f827b00a21cac131829115c20e1c1af8d01027206fc14486ff023a0964103812f1885002e005824b000201c2005c383002e0004140827b04aa098c14884b701021b0c149827d01a20b8c2b9800a802f015c00b824b000225bc4d88273009628644e286cb1902279c4eb88a90bfe01d4380898680eb1c34430877f10aa225c52a885d100a213c42b8ab10cf6040c06186cd030a064412287bd0f0e2da405c80d3082232d45c8804680a3223c38f8082802f015c028805f049600040258017143232044f380010e1227144eb838304aa020435e888f047e1b340d98b2b191a06dc05480c701be02ac03e893a802f0e0c32e815f00ea06b40d281e9002e089c3e9408181ea095203ec40701822cca039c1eb03d90146028805680e3083c04e815c80ab247406887d280a30004125813d00961c24505885715b60274319400b83b20e0c39580010016044c31284bd0a0a134c145400b971e247412c4001800a000410e806b049500060028057000a267c028800101121ac4005820f02121cac570842f00f10146005896e800300144cf800100a201c4005805104e6282c03988610efe217c41a800113ce015c0288085140226c4454800b12de14340848055014e24ec0cd8081073e15ec03e832080e315ac0058109014e307c038852280fb0dbc03e40a78b0207c42918ae10192029a040c1090016033c5708387085207c429388bf10220202067c109014e020e099836480ab042400585d7052204cc053838515c210a40d84001933e000400580510a1a042402a85d712de015c45489b104e6020c5058a01138a159454d834b033619d442b885f15b620d4410807d1846053c3f1407d8c162f2403e4055819e0a44131856f00a90006029810900ae002c4b7805103fa083c386885715b6282c4e286751042279c50089b11152217c41a8855112e2b7428680f7014e0db457084a905b202a42918527028230ac08082630002175c6128c23180a071207bc133019a149c29080c902810226051805180a21bf4035808881eb04cc447408980da01460028051024e0222067cc2d04c50226028857d0b82022402980cb8a4203e4217863b15e10226028857d0b82315413b405180a215e400585c10a4230f4038c8bf01990146028806b9226014a028c05100ad015645f80f680a3002c028805500a5014602885c10e4e1cac447806b0266267a035c291019a2dfa028c00b00a2267c02ac5c115c2055454488a1185201a2028c00b00aa1704393872b00a2267a02ac5c101120a0445f829080a326c44e2813d02aa1b0c1328bad00b20144035839f12de04a445f8c6d00aa148a035cce710aa295463c405199ce215c56d888d10aa295442e884f18f225bc50c83cf06e21b6436584e9130e00860a480e680170014005818f02d9002e07a80050212002c17f806a80170424005806b030e01ac00580cb038e01ac00580cb004201c4393872b014e148c29381790db6101420f847705d2033409881b90cb60142066c06917ce0a42065c5c10af2148a005c00b02120334053c0a310ea1caa005c06b0b8215e4005818304c21482005c00b00e217042bf8093122601ac2bc8521080a0572035c109000a01ac381872b0e4e01ac11480cb014e07740bc40cb80d62c8c036c701190101ae036806b136201c4005872b1646024c09e814b02fe1c444c38a0b127622a44e28a1904ee279c42f80e1082631fc56a81c1133e003c054812d020a03740ca846d03161b2c1204093821a024a036c02100e21c9c3958a01141627140a2840500d9029e0a0852280d701c4005806b0ad2043c290840502ba02240668afc80d701c45f4802103921c9c395806b080a1bfc028ca0b05ba284a010c02100a205e2036c22b00d7149c29080cd0ad2032a02ac6171856098a028c6b101fa2104049872b00d601b4170887e80170014053807100aa002c0f285c900a201ac0b1838302a61c9c065c87502f1029e038805512460cb44c4405583ca) (ReplayFast.packedGroup 6 0x41e681090a4231b42c089c509da104c00f814f028d003e4b78a0b143219bc0018213042e215c56d8a5300b205745588a01115224ec2b2802113ae199456d867910422b740b782370fda003a010c96f0006084c02c815d080a042403c8527175a22fc661829100d2136c3a9401f89da19bc0c58bc10486074c13482d6803b00041a188850d760a140e74019869a1a241488263175e340462181a70dfe06f40528122802f04240e780cb111e15bc07b400b81fa00041c680930e55001e000837d00a20a42001c00110da001c00189d70abe24ec2ad89c500a600041be81ab0eb609ec05e81f9036a1b0c27a817b0075001e000886d000e1c0c005400794162864337800313ae0004003805912de1c3c42b8adb15ba0844529823d16f209ec655400f80020f34057811905b209ac1b9400b99021c0450c800700b2000c2ff88a913ae279c505896f0cde1c3c42b8adb15622b741088a530cf220840218054800f09ec1178000800700043ad85c10dea0a54436813f04fe2af440c818302c9000600280570002002c02e80030e06014c00b80030e02284c4f3800b140226c4454802d000e1ac410e800f041e25bc386885710aa217c4308ab115ba225c41a877f0cca00e400c8b1f138a00744ab86d5003e065c04f821b02921cc40f9401f95c630c40ba401d8d2e1ac45ca802104e2024402084f709b61ba403482c1050500663868855112e00e442b8add1562199445485d70bb600844ab866b0daa065c0c88787013e086c0a4821903e6174c20881f703860124552400f805a1ac4007857f0116255c2d1828d050a19ac1e2807300dd000e00b8007005a002c10e89b11402261c08588571562006400f896f0cca04d4029852b1426261c085885514aa0c64101885715ba22a4012801d12ae02ec699809f07461b4c0cb81910432086c3d6834b000603aa00ec01b0d62007434c8b9504f2024414c836d0e421a140668bda804b175c0108957017605cc26881ba80431ac400e401f80a600b400386b1001608742bf85a3051a0a1403781eb006a10143244019801628044d889870216215c56e8ab1005a001c3588c17165e0704202801912de1a141b6872b0b46144200cc51101ae014a00bc00113ad001e02b800b043a00044d889d71402282c2ab8007021603b44c387011425001e42f883510ae2b6c00089d7001628042ab8a0b136222a401686d7043a005c52d801f041e25bc0038a130cc219e4410816b02921f5400c805b013621843bf86d70daa067c5a686d3032d00664eb885715b622a42ab885f106a296c33086791042215444b86d713ce2c7c01c82050c1e1b5407840078dfe193400f896f0016083c00089d7136228042ab885f106a087400b8a5b10aa225c42b8add15622b6c50588a913ce2ee4100802f026e200401086750e02261c0468019000e072c0b4844d00e2182428786388033215c56e802f02922154107889714aa00642228bc1032d00864eb85571416215c5588bb910be20d452d89e7040203bc42a88970e02261c046800d0042072c584402193ce0394454885715ba00bc0a4813710c21dfc42a889714aa2ac44eb8019004e111401e8c59032e012c169802b14c5007e00b885715622b6c00089d7001628042ab8a0b136222a401686d7043a01140298bb903de0084509801f033624ec03a8957012e1b5436980f0804300044eb800b1402155c50588571562005c0228bb900a60b444d8885f106a087452d8855112e21743bd88a9005a1bfc4f380ef04021c044c38b4901ca02340068075004209bc4ab8445173a009401882ef1951011642a889710ae00044eb800b1402155c50589b1005a0c2c045832d063224ec4c38701017e284c330870313ce01142978405013a10ec351804d16dd007e42b8adb13ae282c33086790aae217c41a8a5b1152183c03186d30409005e430877f10ae2ac456d800113ae002c5008557141626c4454802d0dae087402f8a130cc219e4029806b041e25bc3328821002e05ac0a4805b0faa1e14023801f13ce1c0c4c386d5033e2d34369818c803f215c56d86610aae208433c86d5003d01ae0058a01136200b410e800100d6022c1968075127501ae4eb8a0b0aae07bc42b8adb1426198433c885d14f222a436b806b127601d44ab80970daa007c4f38703130e091c699822d044a103c0a6401f90be20d442a88970bb600e40c4819701e2203410d801e80d70b4442b8adb13ae282c50986610cf22ac42ab88a9033603fc0358063047605244f386d503ce2cd203ac383068e33d459f82e3018e0a140fd406b85a214ac4eb87031416284c330819b00c6215c56d867910c21dfc42e8a7910be155c45489870daa01d40358149044234cc04a824680c721843bf885715b6018a03ac19b106a2b542d380b10c220374133406b847605ac143406396aa18d202fc70100bd016e2ab885715622ee442f883510ba1dec33280d503a2016c0ab80b318b22e8c406878700c5017e37f805e80c7143c118404790ba201442b8ab10aae19d420a8b9f04121804023405f9362261c18c800113ae002c50085571416215c5588bb900a621843bf8855112e295456e88a9043a279c04685d9004206bc332802f026e05240c680e7176e298c1ee81ff0c06087a010c9b1130e0c6400089d7001628042ab8a0b10ae2ac45dc88610efe))) (q (q (ReplayFast.packedGroup 4 0x213c33e84ed18661b3442a8a5510ae2b7400d800106fa223c38e818b0286069c09986cb02ce02a416d8aff04460864178817105e9005603d8016800f32040008013069a003c344801904ea00540628283034e1cac0508029133e02b426d80068033003c344805912de000c109801f00ba1c3442a889710ae2ac44eb8013130e280450c89c50cf61bfc4f3808d011e006414b86450506070432b872a80330164386885f106a040400083cd0d7a037c14186cd003206742eb8124803f0004009834d001e000c5008a190426042403089c50ac219ec2768c810d1204ec447818b0722069c064829f049a149c07184270261004e4c3800f12de000c5008a191152084c00083cd12762f2c42b885d15622b74427801f12ae267c0b0867d0d92284c00989c509da00cc6198405004a275c07d811117c10096000837d0212019c3958527111e22fc0ad80d906cd007e0018a0112de084c49d8bcb10ae2b745588565130e003c00f89d706220704640893b12de275c05986890c8e101401e401f9902003c03081090006000409d888f0dfe050407b80f2801f003c0018703010a0022007ca19141619bc4b780030426261c02c821710ae215442f8a55106a0574007801f00430174004401f94161014500801f0a7e0424290401f880a2b6c3398add1152) (ReplayFast.packedGroup 3 0x1a004c0070006008408480650011001e036800f12de000c5008a191152084c00080590026001c4ab899f0cfa30d41be885715622b743648a13002a275c02e80170d0e0044054801901321cac32284210506229c0f081208033006c000837d111e1c740d3813302cd004600083cd05b61f8c0e081cd0222004432340178006003c0098007133e28644ab8987042601644b78c3510ba1b24509801500ba275c42f883510aa2954402884f10ae2b74558800106fa19f40808a0111520f344e284ed0d9a30cc00b872b0b461e64308807700321014208864901b6070405a82da803311bc28984cd016a067200bcc3510ba)) (q (ReplayFast.packedGroup 2 0xc0048007001600744cf400b8012003c4ab89870016000c02e8213143219f43848855112e215c55889d7000e2804454893b009e1bfc4f3808d02ee003407080ff0bae1764451843b00222714343803709320a0c2c18262802319f4384885d100a13b4011818a801f002400080071766267a005c0090016) (ReplayFast.packedGroup 0 0xfc00180010eb20a5435c887505062c62001c00500ae00140368a1918ba))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h21 h37 h49 h53 h54 h122 h123 h181
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u117 := (R u53 Z2700 53)
  have u55 := (R (R (R u53 (R (R (R Z2723 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u61 := (R (R (R u53 (R (R (R Z2725 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u61 (R u57 (R u53 Z3110 53) 57) 61)
  have u63 := (R u61 (R u57 (R u53 Z3116 53) 57) 61)
  have u45 := (R u61 (R u57 (R u53 Z3122 53) 57) 61)
  have u29 := (R u61 (R u57 (R u53 Z3123 53) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,(R Z4146 u63 63),Z913,Z913⟩,(R u65 Z1679 65),Z2437⟩,⟨⟨(R u71 Z311 71),(R Z3911 u29 29),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,Z1836,Z2667⟩,⟨⟨Z527,(R Z3997 u45 45),Z527,Z527⟩,Z1365,Z2054,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u71 Z726 71),Z4073,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2264,Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3724,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z951,Z1722,Z2480⟩,⟨⟨(R u65 Z396 65),Z3932,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1168,Z1883,Z2691⟩,⟨⟨Z575,Z4017,Z575,Z575⟩,Z1387,(R (R Z2164 u105 105) u122 122),Z3200⟩,⟨⟨Z771,Z4091,Z771,Z771⟩,Z1539,(R (R Z2328 u105 105) u125 125),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z990,Z1751,Z2586⟩,⟨⟨Z451,Z3956,Z451,Z451⟩,Z1202,(R u70 Z1950 70),(R Z2801 u117 117)⟩,⟨⟨(R Z631 u69 69),(R Z4034 u29 29),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1412,Z2224,Z3291⟩,⟨⟨Z845,Z4110,Z845,Z845⟩,Z1576,Z2367,Z3479⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3864,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1053 u69 69) u117 117),Z1796,Z2649⟩,⟨⟨Z484,(R Z3977 u63 63),Z484,Z484⟩,Z1312,Z2011,Z2903⟩,⟨⟨(R u70 Z676 70),Z4052,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,Z2240,Z3315⟩,⟨⟨Z878,Z4128,Z878,Z878⟩,Z1617,Z2409,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,(R Z4151 u62 62),Z926,Z926⟩,Z1696,Z2456⟩,⟨⟨Z315,Z3917,Z315,Z315⟩,(R u55 (R u7 Z1120 7) 55),Z1840,Z2677⟩,⟨⟨Z553,Z4002,Z553,Z553⟩,(R Z1369 u89 89),Z2062,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨(R u71 Z732 71),(R Z4077 u29 29),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,Z2269,Z3357⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3754,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z963,Z1730,Z2485⟩,⟨⟨Z421,(R Z3937 u63 63),Z421,Z421⟩,Z1176,Z1905,Z2695⟩,⟨⟨Z579,Z4021,Z579,Z579⟩,Z1392,(R Z2169 u122 122),(R Z3208 u125 125)⟩,⟨⟨Z778,Z4096,Z778,Z778⟩,Z1562,(R (R Z2353 u45 45) u62 62),Z3415⟩⟩,⟨⟨⟨Z163,Z3789,Z163,Z163⟩,Z995,Z1763,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z460,Z3960,Z460,Z460⟩,Z1212,(R u7 Z1965 7),(R u55 (R u53 Z2807 53) 55)⟩,⟨⟨(R u6 Z648 6),Z4038,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,Z2228,Z3297⟩,⟨⟨Z852,(R Z4114 u45 45),Z852,Z852⟩,Z1585,Z2372,Z3500⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3881,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),Z1800,Z2655⟩,⟨⟨Z495,Z3984,Z495,Z495⟩,(R (R Z1320 u89 89) u122 122),Z2023,(R Z2908 u119 119)⟩,⟨⟨Z686,Z4059,Z686,Z686⟩,(R (R Z1479 u89 89) u125 125),Z2250,Z3319⟩,⟨⟨Z886,(R Z4132 u45 45),Z886,Z886⟩,Z1623,Z2414,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,(R Z4156 u62 62),Z933,Z933⟩,Z1704,Z2461⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3921 u45 45),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),Z1846,Z2682⟩,⟨⟨Z564,Z4008,Z564,Z564⟩,Z1378,(R (R Z2138 u41 41) u58 58),(R Z3078 u58 58)⟩,⟨⟨Z746,(R (R Z4081 u29 29) u45 45),Z746,Z746⟩,Z1523,Z2304,Z3376⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,Z977,Z1741,Z2557⟩,⟨⟨Z434,Z3942,Z434,Z434⟩,Z1186,(R u70 Z1935 70),Z2790⟩,⟨⟨Z613,Z4025,Z613,Z613⟩,Z1402,(R (R Z2193 u41 41) u59 59),Z3247⟩,⟨⟨Z789,(R Z4101 u63 63),Z789,Z789⟩,Z1566,Z2358,Z3433⟩⟩,⟨⟨⟨Z189,Z3830,Z189,Z189⟩,Z1000,Z1774,(R u55 Z2613 55)⟩,⟨⟨Z469,Z3966,Z469,Z469⟩,Z1269,(R u55 (R u7 Z1978 7) 55),(R u55 Z2813 55)⟩,⟨⟨Z656,Z4044,Z656,Z656⟩,Z1421,Z2232,Z3301⟩,⟨⟨Z860,Z4119,Z860,Z860⟩,Z1590,Z2378,Z3545⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3900,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1823,Z2659⟩,⟨⟨Z503,Z3989,Z503,Z503⟩,(R (R Z1344 u25 25) u59 59),Z2038,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u7 Z703 7),(R Z4063 u29 29),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1493,Z2254,Z3324⟩,⟨⟨Z897,(R Z4137 u45 45),Z897,Z897⟩,Z1637,Z2421,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,(R Z4164 u63 63),Z945,Z945⟩,Z1715,Z2469⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3926,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1150 71),Z1850,Z2686⟩,⟨⟨Z568,(R Z4013 u63 63),Z568,Z568⟩,Z1382,Z2154,Z3098⟩,⟨⟨Z755,(R Z4086 u29 29),Z755,Z755⟩,Z1531,(R (R Z2323 u105 105) u125 125),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z982,Z1745,(R (R (R Z2566 u49 49) u54 54) u58 58)⟩,⟨⟨Z443,Z3950,Z443,Z443⟩,Z1194,(R u70 Z1944 70),Z2794⟩,⟨⟨Z622,(R Z4030 u62 62),Z622,Z622⟩,Z1406,(R u123 Z2202 123),Z3281⟩,⟨⟨(R u65 Z821 65),Z4105,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1571,Z2362,Z3443⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3860,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1031,Z1780,Z2630⟩,⟨⟨Z477,Z3972,Z477,Z477⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1997 71),(R Z2885 u54 54)⟩,⟨⟨(R u70 Z668 70),Z4048,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1426,Z2236,Z3305⟩,⟨⟨Z872,(R Z4123 u45 45),Z872,Z872⟩,Z1609,Z2387,Z3564⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3906,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),Z1828,Z2663⟩,⟨⟨Z510,Z3993,Z510,Z510⟩,Z1353,Z2045,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 Z717 71),(R Z4068 u45 45),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,Z2260,Z3333⟩,⟨⟨Z903,Z4141,Z903,Z903⟩,(R u1 Z1644 1),Z2430,Z3623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z4147,Z916,Z916⟩,(R (R Z1687 u105 105) u113 113),Z2439⟩,⟨⟨(R u71 Z312 71),(R Z3912 u29 29),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,Z1837,Z2674⟩,⟨⟨Z550,(R Z3998 u45 45),Z550,Z550⟩,(R u123 Z1366 123),Z2059,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u71 Z727 71),Z4074,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2265,Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3743,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z952,Z1724,Z2482⟩,⟨⟨(R u65 Z399 65),Z3934,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1170,Z1889,Z2692⟩,⟨⟨Z576,(R Z4018 u29 29),Z576,Z576⟩,Z1388,(R (R Z2166 u105 105) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z772,(R Z4093 u45 45),Z772,Z772⟩,Z1540,Z2329,Z3410⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,Z992,Z1754,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z454,Z3957,Z454,Z454⟩,Z1204,(R u70 Z1951 70),(R Z2802 u117 117)⟩,⟨⟨Z633,Z4035,Z633,Z633⟩,Z1413,Z2225,Z3292⟩,⟨⟨Z847,(R Z4111 u62 62),Z847,Z847⟩,Z1578,Z2368,Z3486⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3866,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1054 u69 69) u117 117),Z1797,Z2650⟩,⟨⟨Z487,(R Z3978 u63 63),Z487,Z487⟩,(R (R Z1317 u89 89) u122 122),Z2016,Z2904⟩,⟨⟨(R u70 Z677 70),(R Z4054 u45 45),(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1476 u89 89) u125 125),Z2241,Z3316⟩,⟨⟨Z880,Z4129,Z880,Z880⟩,Z1620,Z2410,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,(R Z4152 u63 63),Z928,Z928⟩,Z1698,Z2458⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3918,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1127 7),Z1841,Z2679⟩,⟨⟨Z554,Z4003,Z554,Z554⟩,Z1375,Z2063,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z739,(R Z4078 u29 29),Z739,Z739⟩,Z1519,Z2270,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3756,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z973,Z1731,Z2486⟩,⟨⟨Z424,(R Z3938 u63 63),Z424,Z424⟩,Z1178,(R u6 Z1918 6),Z2697⟩,⟨⟨Z580,Z4022,Z580,Z580⟩,Z1393,Z2170,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z784,Z4098,Z784,Z784⟩,Z1563,(R (R Z2354 u45 45) u62 62),Z3422⟩⟩,⟨⟨⟨Z164,Z3823,Z164,Z164⟩,Z997,Z1768,(R Z2593 u122 122)⟩,⟨⟨Z463,(R Z3961 u45 45),Z463,Z463⟩,Z1213,(R u7 Z1967 7),(R u55 (R u53 Z2809 53) 55)⟩,⟨⟨(R u6 Z650 6),(R Z4039 u45 45),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,Z2229,Z3298⟩,⟨⟨Z854,Z4115,Z854,Z854⟩,Z1586,Z2374,Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3896,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),Z1803,Z2656⟩,⟨⟨Z496,Z3986,Z496,Z496⟩,(R Z1321 u122 122),Z2025,(R Z2909 u119 119)⟩,⟨⟨(R u7 Z691 7),Z4060,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1480 u89 89) u125 125),Z2251,Z3320⟩,⟨⟨Z889,(R Z4133 u45 45),Z889,Z889⟩,Z1634,Z2418,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z4157 u63 63),Z935,Z935⟩,Z1705,Z2462⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3922 u45 45),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),Z1847,Z2683⟩,⟨⟨Z565,Z4010,Z565,Z565⟩,Z1379,(R Z2139 u41 41),(R u123 Z3083 123)⟩,⟨⟨Z749,(R Z4082 u29 29),Z749,Z749⟩,Z1525,Z2306,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z978,Z1742,(R (R (R Z2562 u49 49) u54 54) u58 58)⟩,⟨⟨Z437,Z3944,Z437,Z437⟩,Z1190,(R u70 Z1938 70),Z2791⟩,⟨⟨Z616,Z4026,Z616,Z616⟩,Z1403,(R (R Z2194 u41 41) u59 59),(R u123 Z3256 123)⟩,⟨⟨Z792,Z4102,Z792,Z792⟩,Z1567,Z2359,Z3434⟩⟩,⟨⟨⟨Z190,Z3854,Z190,Z190⟩,Z1001,Z1775,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z472,Z3967,Z472,Z472⟩,Z1286,(R u71 Z1988 71),(R u55 (R u53 Z2818 53) 55)⟩,⟨⟨(R u70 Z661 70),Z4045,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1423,Z2233,Z3302⟩,⟨⟨Z863,Z4120,Z863,Z863⟩,Z1595,Z2380,Z3546⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3901,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1093 70),Z1824,Z2660⟩,⟨⟨Z504,Z3990,Z504,Z504⟩,(R (R Z1345 u25 25) u59 59),Z2040,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u7 Z704 7),Z4064,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1505 u29 29) u62 62),Z2256,Z3327⟩,⟨⟨Z898,(R (R Z4138 u45 45) u62 62),Z898,Z898⟩,Z1638,Z2422,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z948,(R Z4165 u62 62),Z948,Z948⟩,Z1716,Z2470⟩,⟨⟨Z368,Z3927,Z368,Z368⟩,(R u71 Z1153 71),Z1851,Z2687⟩,⟨⟨Z569,(R Z4014 u63 63),Z569,Z569⟩,Z1384,Z2156,(R Z3104 u122 122)⟩,⟨⟨Z758,(R Z4087 u29 29),Z758,Z758⟩,Z1532,(R (R Z2325 u105 105) u125 125),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z984,Z1746,Z2579⟩,⟨⟨Z446,(R Z3951 u29 29),Z446,Z446⟩,Z1196,(R u70 Z1946 70),Z2796⟩,⟨⟨Z625,(R Z4031 u63 63),Z625,Z625⟩,Z1407,(R u123 Z2216 123),Z3282⟩,⟨⟨(R u65 Z824 65),Z4106,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1572,Z2363,Z3456⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3861,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1032,Z1783,(R (R Z2643 u113 113) u119 119)⟩,⟨⟨Z478,Z3974,Z478,Z478⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1999 71),Z2896⟩,⟨⟨(R u70 Z670 70),(R Z4049 u29 29),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2237,Z3306⟩,⟨⟨Z873,Z4124,Z873,Z873⟩,Z1610,Z2389,Z3568⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3908,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),Z1829,Z2664⟩,⟨⟨Z522,Z3994,Z522,Z522⟩,Z1354,Z2048,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u71 Z720 71),Z4069,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,Z2261,Z3335⟩,⟨⟨Z905,Z4143,Z905,Z905⟩,(R (R (R Z1661 u37 37) u41 41) u49 49),Z2431,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3656,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,Z4149,Z921,Z921⟩,Z1693,Z2444⟩,⟨⟨(R u71 Z313 71),Z3914,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),Z1838,Z2675⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,(R u123 Z1367 123),Z2060,(R u123 Z3050 123)⟩,⟨⟨(R u71 Z729 71),(R Z4075 u62 62),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2266,Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3746,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z954,Z1725,Z2483⟩,⟨⟨(R u65 Z405 65),(R Z3935 u62 62),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1172,(R (R Z1901 u69 69) u117 117),Z2693⟩,⟨⟨Z577,Z4019,Z577,Z577⟩,Z1390,(R (R Z2167 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z775,Z4094,Z775,Z775⟩,(R (R Z1558 u29 29) u63 63),Z2340,Z3412⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,Z993,Z1757,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z457,Z3958,Z457,Z457⟩,Z1207,Z1952,(R Z2803 u117 117)⟩,⟨⟨(R u6 Z644 6),Z4036,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1414,Z2226,Z3293⟩,⟨⟨Z849,(R Z4112 u63 63),Z849,Z849⟩,Z1581,Z2369,Z3488⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3868,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1057,Z1798,Z2651⟩,⟨⟨Z490,Z3980,Z490,Z490⟩,(R (R Z1318 u89 89) u122 122),Z2019,(R Z2906 u119 119)⟩,⟨⟨(R u70 Z679 70),Z4056,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1477 u89 89) u125 125),Z2242,Z3317⟩,⟨⟨Z882,(R Z4130 u62 62),Z882,Z882⟩,Z1621,Z2411,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z4154,Z929,Z929⟩,Z1699,Z2459⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3919,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u55 (R u7 Z1129 7) 55),Z1842,Z2680⟩,⟨⟨Z556,Z4004,Z556,Z556⟩,Z1376,Z2117,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z743,(R Z4079 u29 29),Z743,Z743⟩,Z1520,Z2272,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3757,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z975,Z1733,Z2487⟩,⟨⟨Z425,Z3940,Z425,Z425⟩,Z1181,(R u6 Z1920 6),Z2698⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),(R Z4023 u45 45),(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,Z1394,Z2188,(R u123 Z3243 123)⟩,⟨⟨Z786,Z4099,Z786,Z786⟩,Z1564,Z2356,Z3425⟩⟩,⟨⟨⟨Z187,Z3828,Z187,Z187⟩,Z998,Z1769,Z2594⟩,⟨⟨Z466,(R Z3962 u45 45),Z466,Z466⟩,Z1214,(R u7 Z1976 7),(R u55 (R u53 Z2810 53) 55)⟩,⟨⟨(R u6 Z651 6),Z4041,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,Z2230,Z3299⟩,⟨⟨Z856,Z4116,Z856,Z856⟩,Z1587,Z2376,Z3512⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3897,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1812,Z2657⟩,⟨⟨Z500,(R Z3987 u29 29),Z500,Z500⟩,Z1322,Z2028,(R Z2910 u119 119)⟩,⟨⟨(R u7 Z694 7),(R Z4061 u62 62),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,Z2252,Z3321⟩,⟨⟨Z892,(R Z4134 u45 45),Z892,Z892⟩,Z1635,Z2419,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z4162,Z937,Z937⟩,Z1707,Z2464⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3924,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),Z1848,Z2684⟩,⟨⟨Z566,(R Z4011 u62 62),Z566,Z566⟩,Z1380,(R (R Z2140 u41 41) u58 58),(R u123 Z3088 123)⟩,⟨⟨Z751,(R Z4083 u29 29),Z751,Z751⟩,Z1526,Z2311,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z980,Z1743,(R (R (R Z2563 u49 49) u54 54) u58 58)⟩,⟨⟨Z440,Z3946,Z440,Z440⟩,Z1191,(R u70 Z1940 70),Z2792⟩,⟨⟨Z618,Z4028,Z618,Z618⟩,Z1404,(R Z2195 u59 59),(R (R Z3261 u119 119) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4103,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1569,Z2360,Z3437⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3858,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1002,Z1777,(R u123 Z2628 123)⟩,⟨⟨Z473,Z3968,Z473,Z473⟩,(R Z1290 u25 25),(R u71 Z1991 71),(R u55 (R u53 Z2819 53) 55)⟩,⟨⟨(R u70 Z664 70),(R Z4046 u62 62),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1424,Z2234,Z3303⟩,⟨⟨Z866,(R Z4121 u62 62),Z866,Z866⟩,Z1601,Z2381,Z3550⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3902,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),Z1825,Z2661⟩,⟨⟨Z506,Z3991,Z506,Z506⟩,(R (R Z1346 u25 25) u59 59),Z2042,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u7 Z706 7),Z4065,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1506 u29 29) u62 62),Z2257,Z3328⟩,⟨⟨Z900,(R (R Z4139 u45 45) u63 63),Z900,Z900⟩,Z1639,Z2424,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3721,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z949,(R Z4166 u63 63),Z949,Z949⟩,Z1720,Z2471⟩,⟨⟨(R u1 Z370 1),Z3928,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1158 u119 119),Z1879,Z2689⟩,⟨⟨Z572,Z4015,Z572,Z572⟩,Z1385,Z2158,Z3198⟩,⟨⟨Z760,(R (R Z4088 u29 29) u62 62),Z760,Z760⟩,Z1533,(R Z2326 u125 125),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z986,Z1748,Z2580⟩,⟨⟨Z448,(R Z3952 u29 29),Z448,Z448⟩,Z1198,(R u70 Z1947 70),Z2797⟩,⟨⟨(R Z627 u69 69),Z4032,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R Z2218 u105 105),Z3283⟩,⟨⟨(R u65 Z830 65),Z4107,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1573,Z2365,Z3472⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3862,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1035,Z1784,Z2647⟩,⟨⟨Z480,(R Z3975 u62 62),Z480,Z480⟩,Z1306,(R u71 Z2002 71),Z2897⟩,⟨⟨(R u70 Z673 70),Z4050,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,Z2238,Z3310⟩,⟨⟨Z875,Z4125,Z875,Z875⟩,Z1612,(R (R Z2406 u45 45) u63 63),Z3569⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3909,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),Z1831,Z2665⟩,⟨⟨Z525,Z3995,Z525,Z525⟩,(R u123 Z1355 123),Z2049,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u71 Z721 71),Z4070,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,Z2262,Z3337⟩,⟨⟨Z907,Z4144,Z907,Z907⟩,(R u65 Z1670 65),Z2433,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3658,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z4150,Z925,Z925⟩,Z1695,Z2450⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3916,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1118 7),Z1839,Z2676⟩,⟨⟨Z552,Z4000,Z552,Z552⟩,(R u123 Z1368 123),Z2061,Z3052⟩,⟨⟨(R u71 Z730 71),(R Z4076 u63 63),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,Z2267,Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3749,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z961,Z1727,Z2484⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3936 u62 62),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1174,(R (R Z1902 u69 69) u117 117),Z2694⟩,⟨⟨Z578,Z4020,Z578,Z578⟩,Z1391,(R (R Z2168 u105 105) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z777,Z4095,Z777,Z777⟩,Z1561,Z2342,Z3413⟩⟩,⟨⟨⟨Z162,Z3786,Z162,Z162⟩,Z994,Z1760,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,Z1210,Z1958,(R Z2804 u117 117)⟩,⟨⟨(R u6 Z647 6),Z4037,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,Z2227,Z3294⟩,⟨⟨Z850,Z4113,Z850,Z850⟩,Z1584,Z2371,Z3495⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3875,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1069 6),Z1799,Z2652⟩,⟨⟨Z493,Z3982,Z493,Z493⟩,(R (R Z1319 u89 89) u122 122),Z2022,(R Z2907 u119 119)⟩,⟨⟨Z682,Z4057,Z682,Z682⟩,(R Z1478 u125 125),Z2243,Z3318⟩,⟨⟨Z884,(R Z4131 u63 63),Z884,Z884⟩,Z1622,Z2412,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z4155,Z931,Z931⟩,Z1701,Z2460⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3920,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u55 (R u7 Z1130 7) 55),Z1843,Z2681⟩,⟨⟨Z557,Z4007,Z557,Z557⟩,Z1377,Z2135,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z745,(R Z4080 u29 29),Z745,Z745⟩,Z1522,Z2274,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3758,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z976,Z1736,Z2541⟩,⟨⟨Z431,Z3941,Z431,Z431⟩,Z1184,(R u6 Z1923 6),Z2699⟩,⟨⟨Z610,Z4024,Z610,Z610⟩,Z1395,(R (R Z2191 u41 41) u59 59),(R u123 Z3244 123)⟩,⟨⟨Z787,(R Z4100 u62 62),Z787,Z787⟩,Z1565,Z2357,Z3432⟩⟩,⟨⟨⟨Z188,Z3829,Z188,Z188⟩,Z999,Z1773,(R u55 Z2601 55)⟩,⟨⟨Z468,Z3964,Z468,Z468⟩,Z1215,(R u55 (R u7 Z1977 7) 55),(R u55 Z2812 55)⟩,⟨⟨(R u6 Z653 6),Z4042,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1419,Z2231,Z3300⟩,⟨⟨Z858,Z4117,Z858,Z858⟩,Z1589,Z2377,Z3515⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3898,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),Z1820,Z2658⟩,⟨⟨Z501,(R Z3988 u29 29),Z501,Z501⟩,Z1339,Z2034,Z2911⟩,⟨⟨(R u7 Z695 7),(R Z4062 u63 63),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1492,Z2253,Z3322⟩,⟨⟨Z894,(R Z4136 u45 45),Z894,Z894⟩,Z1636,Z2420,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,(R Z4163 u62 62),Z939,Z939⟩,Z1710,Z2467⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3925,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1148 71),Z1849,Z2685⟩,⟨⟨Z567,(R Z4012 u62 62),Z567,Z567⟩,Z1381,(R (R Z2141 u41 41) u58 58),Z3097⟩,⟨⟨Z752,(R Z4084 u29 29),Z752,Z752⟩,Z1528,Z2317,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z981,Z1744,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z442,Z3948,Z442,Z442⟩,Z1193,(R u70 Z1941 70),Z2793⟩,⟨⟨Z619,Z4029,Z619,Z619⟩,Z1405,(R (R Z2196 u41 41) u59 59),Z3264⟩,⟨⟨(R (R (R Z814 u21 21) u25 25) u49 49),(R Z4104 u45 45),(R (R (R Z814 u21 21) u25 25) u49 49),(R (R (R Z814 u21 21) u25 25) u49 49)⟩,Z1570,Z2361,Z3439⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3859,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1003,Z1778,(R u123 Z2629 123)⟩,⟨⟨Z474,Z3971,Z474,Z474⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1993 71),Z2859⟩,⟨⟨(R u70 Z667 70),(R Z4047 u63 63),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1425,Z2235,Z3304⟩,⟨⟨Z868,(R Z4122 u63 63),Z868,Z868⟩,Z1608,Z2382,Z3563⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3904,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),Z1827,Z2662⟩,⟨⟨Z507,Z3992,Z507,Z507⟩,(R Z1347 u59 59),Z2043,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u71 Z714 71),Z4066,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,Z2258,Z3331⟩,⟨⟨Z902,Z4140,Z902,Z902⟩,Z1640,Z2429,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨Z950,(R (R Z4167 u62 62) u63 63),Z950,Z950⟩,Z1721,Z2474⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3931,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1163,Z1880,Z2690⟩,⟨⟨Z574,Z4016,Z574,Z574⟩,Z1386,Z2161,Z3199⟩,⟨⟨Z761,(R (R Z4089 u29 29) u63 63),Z761,Z761⟩,Z1534,(R (R Z2327 u105 105) u125 125),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z987,Z1749,Z2583⟩,⟨⟨Z450,Z3955,Z450,Z450⟩,Z1200,(R u70 Z1949 70),(R Z2800 u117 117)⟩,⟨⟨(R Z628 u69 69),Z4033,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1411,Z2223,Z3284⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4109,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1575,Z2366,Z3477⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3863,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1041,Z1786,Z2648⟩,⟨⟨Z481,(R Z3976 u62 62),Z481,Z481⟩,Z1307,(R Z2005 u119 119),Z2902⟩,⟨⟨(R u70 Z674 70),Z4051,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2239,Z3313⟩,⟨⟨Z876,Z4126,Z876,Z876⟩,Z1613,(R (R Z2408 u45 45) u63 63),Z3570⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3910,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),Z1833,Z2666⟩,⟨⟨Z526,Z3996,Z526,Z526⟩,(R u123 Z1357 123),Z2051,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u71 Z723 71),Z4071,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2263,Z3339⟩,⟨⟨Z909,(R Z4145 u62 62),Z909,Z909⟩,(R u65 Z1673 65),Z2435,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
