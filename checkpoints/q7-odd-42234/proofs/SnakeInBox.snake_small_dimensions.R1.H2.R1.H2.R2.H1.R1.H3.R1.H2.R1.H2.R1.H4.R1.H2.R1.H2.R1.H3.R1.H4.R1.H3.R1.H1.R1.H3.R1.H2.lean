import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 70927023808625) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678565896) (lf 16107233392) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1450199766641705027) (lf 123710025195727)) (node (node (lf 139273) (lf 3277079) (lf 139273) (lf 139273)) (node (lf 91277957943850287122169894) (lf 116559507521576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12175256455500821782594) (lf 57731139051561)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136281) (lf 139650862661696) (lf 66524279136281) (lf 66524279136281)) (lf 132505178595533) (lf 69826572574827)) (node (node (lf 1318945) (lf 1105925) (lf 1318945) (lf 1318945)) (node (lf 139101174472885) (lf 139654620758136) (lf 139101174472885) (lf 139101174472885)) (lf 123709622395033) (lf 1024101))) (node (node (node (lf 1122437) (lf 141304359002361) (lf 1122437) (lf 1122437)) (node (lf 8560118005452542083208) (lf 12483436602) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 954873085387358340) (lf 53332555800657)) (node (node (lf 1220629) (lf 3375401) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 117659824472116) (lf 35737416605737) (lf 35737416605737)) (lf 1679437) (lf 1117024664621465768)) (node (node (lf 120409073885339) (lf 3408225) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288703145) (lf 128657088397396) (lf 106115288703145) (lf 106115288703145)) (lf 121510330671253) (lf 132507192090831)) (node (node (lf 8264866511433774596240) (lf 14227767301) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956063) (lf 999920078253801626) (lf 1144050660230742198))) (node (node (node (lf 79791760605864921497911300) (lf 9482770506746634698944) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361715875) (lf 15436226662) (lf 129204361715875) (lf 129204361715875)) (lf 118211393167559) (lf 7315726437)) (node (node (lf 30238650343447) (lf 3424567) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855301943827497320592) (lf 123157516910646) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8707854109071898132676) (lf 130857723322570)) (node (node (lf 6241624093) (lf 3539307) (lf 6241624093) (lf 6241624093)) (node (lf 1414164371881812010) (lf 126458467762266) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 53332287348821) (lf 62129856946225)) (node (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (lf 9371810785588751548574) (lf 121510733455565) (lf 2072701))) (node (node (node (lf 918828892453732484) (lf 3227913) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906218155) (lf 116558433779736) (lf 15906218155) (lf 15906218155)) (lf 128106595147973) (lf 1908841)) (node (node (lf 1253401) (lf 3506497) (lf 1253401) (lf 1253401)) (node (lf 1396149973103861782) (lf 128655343566906) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14966972619) (lf 110016824868412175078228012)) (node (node (lf 6375612447) (lf 3449251) (lf 6375612447) (lf 6375612447)) (node (lf 68723839311931) (lf 16643981412) (lf 68723839311931) (lf 68723839311931)) (lf 66526963769369) (lf 141303419347153)) (node (node (lf 88858040197222780681601030) (lf 13422878792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691389105) (lf 9298167940976408625308) (lf 1720445434923434046)))) (node (node (node (node (lf 1204359) (lf 70927023743041) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 16912539772) (lf 128104447402149) (lf 128104447402149)) (lf 111063963566275) (lf 122610245099727)) (node (node (lf 1187977) (lf 3490073) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 11275108392) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 7969822190145161560200) (lf 3424599) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279119913) (lf 13422592072) (lf 66524279119913) (lf 66524279119913)) (lf 132505178579145) (lf 62129856897103)) (node (node (lf 35736342732825) (lf 10200743941) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971869) (lf 9150593986187843141784) (lf 827445))) (node (node (node (lf 73735) (lf 141304358969585) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 13422960712) (lf 32438613270563) (lf 32438613270563)) (lf 43435608825923) (lf 106390194929471083827036192)) (node (node (lf 99516339626131) (lf 3162411) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494582086001678942224) (lf 126455917625396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6241787981) (lf 1925227)) (node (node (lf 120409073868947) (lf 3391845) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280873) (lf 139652204838996) (lf 136901614280873) (lf 136901614280873)) (lf 120960574849172) (lf 132507192058031)) (node (node (lf 1335331) (lf 14630821978) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 122060489179290) (lf 13872528070709319761976))) (node (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053937981860438178) (lf 16643981329) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7896134315035445444742) (lf 13134568226422339960868)) (node (node (lf 47832446984211) (lf 3178809) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916265447573) (lf 131953610063926) (lf 103916265447573) (lf 103916265447573)) (lf 6376005711) (lf 130857655943338)) (node (node (lf 14832345243) (lf 3342703) (lf 14832345243) (lf 14832345243)) (node (lf 105016045559979) (lf 138553095848026) (lf 105016045559979) (lf 105016045559979)) (lf 53332287348809) (lf 62129454063665)) (node (node (lf 810742502000967812) (lf 10200743943) (lf 810742502000967812) (lf 810742502000967812)) (lf 1581121) (lf 139103053766813) (lf 141304224653501))) (node (node (node (lf 9961593105864873607174) (lf 3260685) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992677) (lf 10201366552) (lf 12684992677) (lf 12684992677)) (lf 128107668906181) (lf 57731273498665)) (node (node (lf 84628054252196339615170568) (lf 3178821) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12819308727) (lf 139650460008506) (lf 12819308727) (lf 12819308727)) (lf 16040845519) (lf 132507057873069)) (node (node (lf 86441664369572614550798358) (lf 3187075) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714830349899516968988) (lf 131956831289446) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 136903762043093) (lf 132506789224625)) (node (node (lf 100617059377319) (lf 14362402902) (lf 100617059377319) (lf 100617059377319)) (lf 106115557105825) (lf 53332690034719) (lf 1720444884026638398)))) (node (node (node (node (lf 1597587) (lf 70926889590849) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 10201735192) (lf 128104984289445) (lf 128104984289445)) (lf 55531042054213) (lf 140202699612319)) (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 129206509461699) (lf 136904835915977)) (node (node (lf 50031738740763) (lf 3359067) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279021593) (lf 136352864600136) (lf 66524279021593) (lf 66524279021593)) (lf 8855378520966094717072) (lf 69826438324303)) (node (node (lf 87045020344130017658339344) (lf 12080685108) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1564735) (lf 52232909840411) (lf 2040023))) (node (node (node (lf 1122439) (lf 141304224686305) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 14362484822) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687899719) (lf 141302345490649)) (node (node (lf 117110136316053) (lf 3178801) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 138550545711156) (lf 132503030849709) (lf 132503030849709)) (lf 14832738507) (lf 1630363545496281162)) (node (node (lf 981886983818403986) (lf 3424615) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136902151184537) (lf 126458199326806) (lf 136902151184537) (lf 136902151184537)) (lf 1540282755513507862) (lf 140203773485231)) (node (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (lf 140200686117051) (lf 68725987057755) (lf 16712016089))) (node (node (node (lf 9887797121271134814212) (lf 3350935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703019) (lf 17046683665) (lf 3288703019) (lf 3288703019)) (lf 44535120453701) (lf 1612349146718330918)) (node (node (lf 100615582834835) (lf 3522875) (lf 100615582834835) (lf 100615582834835)) (node (lf 103366442524820) (lf 105565599039546) (lf 103366442524820) (lf 103366442524820)) (lf 7449731147) (lf 62129722712141)) (node (node (lf 12684861589) (lf 3457393) (lf 12684861589) (lf 12684861589)) (node (lf 104466222637226) (lf 128657893703776) (lf 104466222637226) (lf 104466222637226)) (lf 48934106505241) (lf 111225898279995991730552880)) (node (node (lf 56627600613411) (lf 12080701492) (lf 56627600613411) (lf 56627600613411)) (lf 35738221944865) (lf 139103322218701) (lf 140754468831420))) (node (node (node (lf 1302663) (lf 3211535) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 136349643374616) (lf 3288719403) (lf 3288719403)) (lf 8560226109437932765320) (lf 66527500755017)) (node (node (lf 84122774184073) (lf 3227975) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558581) (lf 119859653066816) (lf 35737953558581) (lf 35737953558581)) (lf 62128917192783) (lf 139104396091565)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (node (lf 139101174472891) (lf 131957099724906) (lf 139101174472891) (lf 139101174472891)) (lf 136903762043081) (lf 8892402629997261095088)) (node (node (lf 8486322021408760414342) (lf 15033491552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9445602264933595545776) (lf 69825498701903) (lf 141304358756543)))) (node (node (node (node (lf 73733) (lf 70926621089889) (lf 73733) (lf 73733)) (node (lf 128104984289417) (lf 12080783412) (lf 128104984289417) (lf 128104984289417)) (lf 117111747289283) (lf 9371954918371161129118)) (node (node (lf 10134659219) (lf 3277089) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 136905372803241)) (node (node (lf 102815008792731) (lf 3539291) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107974297) (lf 119860995244116) (lf 101717107974297) (lf 101717107974297)) (lf 1744981) (lf 110620845065368920025317422)) (node (node (lf 106113677893785) (lf 12483338298) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956091) (lf 1558297154224209946) (lf 2089143))) (node (node (node (lf 1122313) (lf 141303956250817) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 15033573472) (lf 102815948431523) (lf 102815948431523)) (lf 98531217785703672605851654) (lf 9445746397716005191840)) (node (node (lf 7822230220957683957892) (lf 3375413) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 109963377180726) (lf 132504104607917) (lf 132504104607917)) (lf 15906513101) (lf 131407546245323)) (node (node (lf 1946378261) (lf 3359083) (lf 1946378261) (lf 1946378261)) (node (lf 9150449853405433495704) (lf 138552827412566) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 122610110881991) (lf 9372026984762097385646)) (node (node (lf 55528894308389) (lf 16643981317) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866551) (lf 123709890978005) (lf 141303956185273))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 90673421238059478307651620) (lf 100065759117336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 99135754527523827993837576) (lf 15638257831)) (node (node (lf 6715326495144419672198) (lf 3375425) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 119859250413626) (lf 1499191) (lf 1499191)) (lf 14027448519) (lf 59930565189677)) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 139653010145376) (lf 1548349) (lf 1548349)) (lf 53332287332377) (lf 141303419363561)) (node (node (lf 30239724199971) (lf 12483354682) (lf 30239724199971) (lf 30239724199971)) (lf 96718788228421268288176160) (lf 9298167940976811344076) (lf 2089087))) (node (node (node (lf 1695903) (lf 3326223) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 100066832859176) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 62129454227529)) (node (node (lf 101715631349909) (lf 3162443) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953558553) (lf 128655746220096) (lf 35737953558553) (lf 35737953558553)) (lf 62128917192777) (lf 1135037413930401964)) (node (node (lf 12819095703) (lf 3441023) (lf 12819095703) (lf 12819095703)) (node (lf 139100906021037) (lf 136355548954736) (lf 139100906021037) (lf 139100906021037)) (lf 136903762026697) (lf 1024121)) (node (node (lf 22542605918217) (lf 15436144742) (lf 22542605918217) (lf 22542605918217)) (lf 9445602263833815416992) (lf 69825364451359) (lf 70927023841401))))) (node (node (node (node (node (lf 1204357) (lf 70927023808609) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 16643981319) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 140202833862875)) (node (node (lf 270353) (lf 3375385) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 117659019165736) (lf 11879702699) (lf 11879702699)) (lf 12175328513094859710530) (lf 66528037642313)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953542185) (lf 116561655005256) (lf 35737953542185) (lf 35737953542185)) (lf 123709085573321) (lf 62129856929871)) (node (node (lf 35736342749209) (lf 1187845) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472877) (lf 139654889193596) (lf 139101174472877) (lf 139101174472877)) (lf 136904298930329) (lf 1024085))) (node (node (node (lf 1220741) (lf 141304359002353) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123400) (lf 12885426193) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 954875284410613892) (lf 106390194929471084095537232)) (node (node (lf 83418980840616371656237060) (lf 3424553) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62126769446957) (lf 119858847760436) (lf 62126769446957) (lf 62126769446957)) (lf 5436448843) (lf 1080992019110232232)) (node (node (lf 102815008776339) (lf 3440993) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288703129) (lf 131955623329876) (lf 106115288703129) (lf 106115288703129)) (lf 120960776315076) (lf 132507192090799)) (node (node (lf 8265006124671624773776) (lf 14228168788) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705591) (lf 122060556427418) (lf 2039929))) (node (node (node (lf 110512261243017) (lf 9482770504547611443392) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167055019) (lf 15704662122) (lf 129205167055019) (lf 129205167055019)) (lf 127007486189767) (lf 7047258149)) (node (node (lf 47830836387863) (lf 3473719) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855301943827497287824) (lf 12214632502) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1695823) (lf 130857723322538)) (node (node (lf 10805813403) (lf 3342701) (lf 10805813403) (lf 10805813403)) (node (lf 1414164371881811994) (lf 128657491050586) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 48934106603593) (lf 62129856913489)) (node (node (lf 99517413531813) (lf 1187847) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588751483038) (lf 139103053766869) (lf 8658067565))) (node (node (node (lf 253969) (lf 3178765) (lf 253969) (lf 253969)) (node (lf 11879686309) (lf 117657945423896) (lf 11879686309) (lf 11879686309)) (lf 110514274869385) (lf 62129454243941)) (node (node (lf 31338296188951) (lf 3522881) (lf 31338296188951) (lf 31338296188951)) (node (lf 1396146674501730326) (lf 131953878499386) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 16040714443) (lf 110016824881924623227781164)) (node (node (lf 2080595991) (lf 3473785) (lf 2080595991) (lf 2080595991)) (node (lf 35738221977629) (lf 16912449636) (lf 35738221977629) (lf 35738221977629)) (lf 66526426767385) (lf 141303419347121)) (node (node (lf 96218610196643) (lf 14227767303) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744825) (lf 1826911) (lf 1720445434923302974)))) (node (node (node (node (lf 1335431) (lf 70927023611969) (lf 1335431) (lf 1335431)) (node (lf 101716705222823) (lf 17046683655) (lf 101716705222823) (lf 101716705222823)) (lf 1613893) (lf 140202699612375)) (node (node (lf 1319057) (lf 3522841) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 126455112319016) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 136905372803303)) (node (node (lf 1269787) (lf 3473751) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 126457259802696) (lf 35737953443865) (lf 35737953443865)) (lf 132506252353741) (lf 62129856897071)) (node (node (lf 53328528777241) (lf 10201636888) (lf 53328528777241) (lf 53328528777241)) (lf 7084401006900703232156) (lf 1794139) (lf 696373))) (node (node (node (lf 188423) (lf 141304224751857) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 14227767313) (lf 58827831877675) (lf 58827831877675)) (lf 47833655337027) (lf 106390194929469984315408416)) (node (node (lf 117110136283283) (lf 3260715) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494649641645356941328) (lf 128654940913716) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7315529805) (lf 61030211084363)) (node (node (lf 837756402579759250) (lf 3424613) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614280857) (lf 119861129461846) (lf 136901614280857) (lf 136901614280857)) (lf 990910679573102740) (lf 140203773485287)) (node (node (lf 2886000675) (lf 15033475168) (lf 2886000675) (lf 2886000675)) (lf 106115691405495) (lf 1810525) (lf 17249018089))) (node (node (node (lf 237585) (lf 3195139) (lf 237585) (lf 237585)) (node (lf 1053944579064430763) (lf 16644186232) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8486466157489772093574) (lf 1892455)) (node (node (lf 47832447049751) (lf 3391803) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 136351656640566) (lf 101716973625493) (lf 101716973625493)) (lf 7449747535) (lf 1941613)) (node (node (lf 10805813397) (lf 3375473) (lf 10805813397) (lf 10805813397)) (node (lf 105016045559963) (lf 139652607492186) (lf 105016045559963) (lf 105016045559963)) (lf 66526963769431) (lf 111225898279995991999184976)) (node (node (lf 810742502202318980) (lf 10201653272) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356228129) (lf 123709890928845) (lf 141304224522429))) (node (node (node (lf 1302673) (lf 3293453) (lf 1302673) (lf 1302673)) (node (lf 15906218149) (lf 126454038577176) (lf 15906218149) (lf 15906218149)) (lf 128106595131529) (lf 66528037642343)) (node (node (lf 84628054252200188107210760) (lf 3342661) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 105015642742935) (lf 109964048269376) (lf 105015642742935) (lf 105015642742935)) (lf 8781650092566125297862) (lf 139104127639757)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (node (lf 106115557187765) (lf 136354877866086) (lf 106115557187765) (lf 106115557187765)) (lf 119311441764505) (lf 141303419117745)) (node (node (lf 127005338443943) (lf 14630469639) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728433) (lf 53332690001999) (lf 17249067247)))) (node (node (node (node (lf 1597603) (lf 70926889525345) (lf 1597603) (lf 1597603)) (node (lf 128105521160357) (lf 11274616849) (lf 128105521160357) (lf 128105521160357)) (lf 97926090784102505085681668) (lf 9371954918371161194702)) (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 50031738707987) (lf 3391835) (lf 50031738707987) (lf 50031738707987)) (node (lf 94300641405253634983526424) (lf 138551887888456) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 8855446076609906966672) (lf 69826438324271)) (node (node (lf 106113677910169) (lf 12214255621) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 1558297154291458122) (lf 2039991))) (node (node (node (lf 1237127) (lf 141304224686273) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 14630469649) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687883331) (lf 141302345441441)) (node (node (lf 117110136348821) (lf 3211569) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 139650057355316) (lf 106114751783081) (lf 106114751783081)) (lf 15906480331) (lf 1630363545496281130)) (node (node (lf 981886983952621714) (lf 3457383) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136901614182553) (lf 128657222615126) (lf 136901614182553) (lf 136901614182553)) (lf 1540279456911376406) (lf 9372026984762366017742)) (node (node (lf 93469629776035) (lf 15436128358) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117047) (lf 53332555816989) (lf 16712016057))) (node (node (node (lf 1286289) (lf 3449251) (lf 1286289) (lf 1286289)) (node (lf 4094009387) (lf 17046839422) (lf 4094009387) (lf 4094009387)) (lf 48933703852103) (lf 1612345848116068390)) (node (node (lf 118207768879251) (lf 3277117) (lf 118207768879251) (lf 118207768879251)) (node (lf 101167217803412) (lf 109963645616186) (lf 101167217803412) (lf 101167217803412)) (lf 7449731143) (lf 62129722712109)) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (node (lf 104466222637210) (lf 131956428636256) (lf 104466222637210) (lf 104466222637210)) (lf 66526426882073) (lf 111225898279994892218925104)) (node (node (lf 30239724216359) (lf 12214255623) (lf 30239724216359) (lf 30239724216359)) (lf 35737953509409) (lf 139103322218653) (lf 140754468700348))) (node (node (node (lf 1433735) (lf 3244303) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 138548666662936) (lf 3288719399) (lf 3288719399)) (lf 8560262138234951729288) (lf 66527500754985)) (node (node (lf 101715094462613) (lf 3375433) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772813337) (lf 123158187999296) (lf 31339772813337) (lf 31339772813337)) (lf 53331750395977) (lf 1135039063399416012)) (node (node (lf 10671579287) (lf 3359103) (lf 10671579287) (lf 10671579287)) (node (lf 103916399665325) (lf 136355146301546) (lf 103916399665325) (lf 103916399665325)) (lf 123709622493385) (lf 9445818464107209818288)) (node (node (lf 8486322024707362447494) (lf 819207) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933595545760) (lf 69825498701855) (lf 17114587327)))) (node (node (node (node (lf 172037) (lf 70926621089857) (lf 172037) (lf 172037)) (node (lf 6789194545579406164104) (lf 12214255633) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747322053) (lf 9371954918370892693662)) (node (node (lf 10403094675) (lf 3227941) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688749) (lf 105565196386356) (lf 62125695688749) (lf 62125695688749)) (lf 1053962173398221003) (lf 132506789159081)) (node (node (lf 120407194837147) (lf 3342685) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297269) (lf 123159530176596) (lf 136901614297269) (lf 136901614297269)) (lf 121510599237829) (lf 110621361574202983892762670)) (node (node (lf 123705863938201) (lf 12885426181) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211743) (lf 122610379350219) (lf 1892567))) (node (node (node (lf 40134926082057) (lf 141303956119745) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 819217) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 9445746397716005126304)) (node (node (lf 1237015) (lf 3424565) (lf 1237015) (lf 1237015)) (node (lf 132504104607913) (lf 116560447045686) (lf 132504104607913) (lf 132504104607913)) (lf 14832738501) (lf 131407546245291)) (node (node (lf 4093878299) (lf 3391851) (lf 4093878299) (lf 4093878299)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (lf 14967054551) (lf 9372022478413690945710)) (node (node (lf 88253503491431971867082756) (lf 16644087928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 123709890977997) (lf 141303956054201))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (node (lf 11879686315) (lf 102264782405656) (lf 11879686315) (lf 11879686315)) (lf 99135754527527676485877768) (lf 16040911015)) (node (node (lf 7896026202252887867526) (lf 3408193) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930775) (lf 123157785346106) (lf 34638441930775) (lf 34638441930775)) (lf 14966989007) (lf 68727060930661)) (node (node (lf 2214846491) (lf 3375481) (lf 2214846491) (lf 2214846491)) (node (lf 35738222026805) (lf 15435874404) (lf 35738222026805) (lf 35738222026805)) (lf 66526426865689) (lf 132507192074449)) (node (node (lf 56628003266595) (lf 12885426183) (lf 56628003266595) (lf 56628003266595)) (lf 96718788228421268019740704) (lf 8265136760400524181660) (lf 70927023595583))) (node (node (node (lf 1695919) (lf 3424531) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 102265856147496) (lf 4228243495) (lf 4228243495)) (lf 58829979623499) (lf 62129454227497)) (node (node (lf 101715094446217) (lf 3195211) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023607) (lf 131954281152576) (lf 66524816023607) (lf 66524816023607)) (lf 101553310987325458780586000) (lf 1135039063399170220)) (node (node (lf 14966579351) (lf 3473791) (lf 14966579351) (lf 14966579351)) (node (lf 139100906021021) (lf 138554572243056) (lf 139100906021021) (lf 139100906021021)) (lf 119311307448473) (lf 991333)) (node (node (lf 57727112241161) (lf 15704342535) (lf 57727112241161) (lf 57727112241161)) (lf 1597507) (lf 69825364418639) (lf 70927023841393))))) (node (node (node (node (node (lf 1335429) (lf 70927023808577) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 16644104312) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 401425) (lf 3424537) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 119858042454056) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 7969822186296669536392) (lf 3359063) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542169) (lf 117661166649416) (lf 35737953542169) (lf 35737953542169)) (lf 132505178595529) (lf 62129856929839)) (node (node (lf 53328528793625) (lf 1089553) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472861) (lf 136903761928345) (lf 1024053))) (node (node (node (lf 1351813) (lf 141304359002337) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034107016) (lf 12886089792) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 954875284611965060) (lf 106390194929471084095537184)) (node (node (lf 99516071190675) (lf 3457321) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 123157382692916) (lf 62126769446953) (lf 62126769446953)) (lf 5167996997) (lf 1117020816129196200)) (node (node (lf 120407194820755) (lf 3490145) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184565) (lf 136353669906516) (lf 136902151184565) (lf 136902151184565)) (lf 120960776315028) (lf 140203907735783)) (node (node (lf 8265006124671624741008) (lf 14362001413) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216705583) (lf 999920078253801626) (lf 8121032793))) (node (node (node (lf 6198790635083801870468) (lf 9482761497348356702400) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167022243) (lf 16107044881) (lf 129205167022243) (lf 129205167022243)) (lf 127007486173379) (lf 7315693605)) (node (node (lf 47832447000599) (lf 3506487) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 126456051843126) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 1071986469458493610)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (node (lf 11584834534455803985946) (lf 131956025983066) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 66526426882133) (lf 62129856716849)) (node (node (lf 774711505958748292) (lf 1105937) (lf 774711505958748292) (lf 774711505958748292)) (lf 9371810785588483047582) (lf 121510733455517) (lf 14020102025498287898684))) (node (node (node (lf 385041) (lf 3195149) (lf 385041) (lf 385041)) (node (lf 12685025453) (lf 119856968712216) (lf 12685025453) (lf 12685025453)) (lf 119311039013061) (lf 66527500755045)) (node (node (lf 48932092846103) (lf 3547567) (lf 48932092846103) (lf 48932092846103)) (node (lf 11437260579666835849238) (lf 136351925076026) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966972615) (lf 139104396091627)) (node (node (lf 4228112411) (lf 3506553) (lf 4228112411) (lf 4228112411)) (node (lf 68723839311925) (lf 17046683748) (lf 68723839311925) (lf 68723839311925)) (lf 123709622509781) (lf 141303419314385)) (node (node (lf 100616656707747) (lf 14228185172) (lf 100616656707747) (lf 100616656707747)) (lf 106115691323553) (lf 53332690034775) (lf 14093889002892771967038)))) (node (node (node (node (lf 1597575) (lf 70926889590897) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 17046757502) (lf 128104984289447) (lf 128104984289447)) (lf 55530236715075) (lf 122610245099679)) (node (node (lf 1450129) (lf 3162395) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 128654135607336) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 132506789404873)) (node (node (lf 50029859676187) (lf 3490135) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524816023593) (lf 128656283091016) (lf 66524816023593) (lf 66524816023593)) (lf 132506252353737) (lf 69826572574767)) (node (node (lf 53330676293661) (lf 11275378728) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401632412) (lf 52233044189259) (lf 2089209))) (node (node (node (lf 319495) (lf 141304224751841) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 14228267092) (lf 58827831894059) (lf 58827831894059)) (lf 47834058006599) (lf 141302345490653)) (node (node (lf 99516339658901) (lf 3457325) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 131953475846196) (lf 97318524526761) (lf 97318524526761)) (lf 14027432139) (lf 59930564976683)) (node (node (lf 981871590655615122) (lf 3539301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288604825) (lf 123159664394326) (lf 106115288604825) (lf 106115288604825)) (lf 1761367) (lf 131407411994831)) (node (node (lf 11208532131) (lf 819205) (lf 11208532131) (lf 11208532131)) (lf 106115691405487) (lf 53332555817045) (lf 17249018073))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (node (lf 1053944578930204834) (lf 16912449553) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8486466157489704943750) (lf 61029942616103)) (node (node (lf 84022336846697872777953286) (lf 3440955) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 138550679928886) (lf 103915996881045) (lf 103915996881045)) (lf 5302214727) (lf 62129722712165)) (node (node (lf 12684894365) (lf 3408241) (lf 12684894365) (lf 12684894365)) (node (lf 103916399583387) (lf 15033204832) (lf 103916399583387) (lf 103916399583387)) (lf 53332287348761) (lf 111225898279995991999184944)) (node (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 35738356162593) (lf 139103322218709) (lf 139104127525053))) (node (node (node (lf 1433745) (lf 3326221) (lf 1433745) (lf 1433745)) (node (lf 15906349229) (lf 128653061865496) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443769540) (lf 62129454243913)) (node (node (lf 84628054252200188107194376) (lf 3162439) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 855785096552431766) (lf 116561118134336) (lf 855785096552431766) (lf 855785096552431766)) (lf 1712209) (lf 139104127639725)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (node (lf 106115557187757) (lf 138553901154406) (lf 106115557187757) (lf 106115557187757)) (lf 123709622509769) (lf 9445818464107210014928)) (node (node (lf 127005338427555) (lf 14630838362) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728417) (lf 69825498701911) (lf 17249067231)))) (node (node (node (node (lf 873787397950718084) (lf 70926889525313) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222793) (lf 11275477032) (lf 101716705222793) (lf 101716705222793)) (lf 112713432342723) (lf 8265145767599913156766)) (node (node (lf 1812127763) (lf 3490079) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 139649252048936) (lf 16040583343) (lf 16040583343)) (lf 129207314768067) (lf 128108608430249)) (node (node (lf 10404224882845128286226) (lf 3440987) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115288719541) (lf 139651399532616) (lf 106115288719541) (lf 106115288719541)) (lf 8855446076609906933904) (lf 69826438291535)) (node (node (lf 123705863954585) (lf 12214902838) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244527) (lf 1558297154291458074) (lf 2089191))) (node (node (node (lf 1368199) (lf 141304224555201) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 9445746397716005191888)) (node (node (lf 6641530511650192507012) (lf 3244337) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 102266795671606) (lf 106114751766697) (lf 106114751766697)) (lf 14027432133) (lf 1630362445917274154)) (node (node (lf 1286173) (lf 3506535) (lf 1286173) (lf 1286173)) (node (lf 7084382990303170461848) (lf 131955757547606) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 12617996333166656798742) (lf 9372026984762366017710)) (node (node (lf 1351717) (lf 15704563818) (lf 1351717) (lf 1351717)) (lf 105015911309487) (lf 53332555767837) (lf 16711884985))) (node (node (node (lf 1417361) (lf 3482023) (lf 1417361) (lf 1417361)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 57729796874311) (lf 1612349146650951718)) (node (node (lf 100615985504407) (lf 3309885) (lf 100615985504407) (lf 100615985504407)) (node (lf 103366241058964) (lf 116560715481146) (lf 103366241058964) (lf 103366241058964)) (lf 7449862223) (lf 68726792478821)) (node (node (lf 14832607389) (lf 3506545) (lf 14832607389) (lf 14832607389)) (node (lf 103366643761306) (lf 136354475212896) (lf 103366643761306) (lf 103366643761306)) (lf 53332287332425) (lf 141303419363565)) (node (node (lf 56628003282983) (lf 12214919222) (lf 56628003282983) (lf 56628003282983)) (lf 96718788228421268288241712) (lf 139103053717709) (lf 139104060407996))) (node (node (node (lf 1695879) (lf 3260687) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 139648178307096) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769480) (lf 57731273269289)) (node (node (lf 119307280507029) (lf 3457353) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524279136309) (lf 12885721152) (lf 66524279136309) (lf 66524279136309)) (lf 62127843418185) (lf 1135039063399415980)) (node (node (lf 12819095707) (lf 3383707) (lf 12819095707) (lf 12819095707)) (node (lf 103916399665309) (lf 138554169589866) (lf 103916399665309) (lf 103916399665309)) (lf 136904298930389) (lf 9445818464106941382832)) (node (node (lf 8486322024707295297670) (lf 1106020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595480224) (lf 69825364451415) (lf 140203773386943)))) (node (node (node (node (lf 303109) (lf 70926620958785) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 12215001142) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7822338331541218279556) (lf 9371950412022486253726)) (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 109963242962996) (lf 35737416622121) (lf 35737416622121)) (lf 1053962173263995074) (lf 136904835670185)) (node (node (lf 102814874558611) (lf 3318163) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719529) (lf 14227898452) (lf 106115288719529) (lf 106115288719529)) (lf 121510599237781) (lf 132507192090855)) (node (node (lf 123708011454617) (lf 12885991488) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956087) (lf 122610379350171) (lf 1892535))) (node (node (node (lf 79790579942186610048679940) (lf 141303419248833) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 1187940) (lf 129205167038635) (lf 129205167038635)) (lf 118210990497987) (lf 9445746397715736690848)) (node (node (lf 30238247673875) (lf 3359031) (lf 30238247673875) (lf 30238247673875)) (node (lf 7084346957107568115856) (lf 117659958689846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906480325) (lf 130307900137643)) (node (node (lf 6241361947) (lf 3441003) (lf 6241361947) (lf 6241361947)) (node (lf 34638710399019) (lf 123159932829786) (lf 34638710399019) (lf 34638710399019)) (lf 999917878962077846) (lf 1974385)) (node (node (lf 95119098552483) (lf 16912523388) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 139103322218715) (lf 136904835801273))) (node (node (node (lf 1679517) (lf 3178761) (lf 1679517) (lf 1679517)) (node (lf 11611234469) (lf 105563317338136) (lf 11611234469) (lf 11611234469)) (lf 99135754527527676485861384) (lf 15503777959)) (node (node (lf 7896026205551489900678) (lf 3440961) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638307581975) (lf 12483067962) (lf 34638307581975) (lf 34638307581975)) (lf 16040730831) (lf 62129722662989)) (node (node (lf 2214846487) (lf 3408249) (lf 2214846487) (lf 2214846487)) (node (lf 35738222026797) (lf 15704342628) (lf 35738222026797) (lf 35738222026797)) (lf 66526963769417) (lf 132507192074417)) (node (node (lf 56628540137507) (lf 12886007872) (lf 56628540137507) (lf 56628540137507)) (lf 96718788228420168508112928) (lf 9298167940976811344028) (lf 69826438225983))) (node (node (node (lf 927837191354318982) (lf 3227925) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 105564391079976) (lf 7449468967) (lf 7449468967)) (lf 58829979639883) (lf 66527500738633)) (node (node (lf 119309428007061) (lf 3293515) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772715033) (lf 136352327729216) (lf 31339772715033) (lf 31339772715033)) (lf 101553901283135817486237712) (lf 1957999)) (node (node (lf 14966841503) (lf 3506559) (lf 14966841503) (lf 14966841503)) (node (lf 106115557138605) (lf 139654083887216) (lf 106115557138605) (lf 106115557138605)) (lf 136903762026649) (lf 991317)) (node (node (lf 89464347826477860678582308) (lf 15704580202) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033730115) (lf 69825364418591) (lf 70927023841377))))) (node (node (node (node (node (lf 1597573) (lf 70927023743073) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 16912449543) (lf 92919941079177) (lf 92919941079177)) (lf 13624729795) (lf 123710025162959)) (node (node (lf 663569) (lf 3473689) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 123156577386536) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 7969822190145161576584) (lf 3408215) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524816023605) (lf 123158724870216) (lf 66524816023605) (lf 66524816023605)) (lf 123709085556937) (lf 69826572574823)) (node (node (lf 53330676293663) (lf 1187973) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971885) (lf 8265118743802991411352) (lf 827477))) (node (node (node (lf 1613957) (lf 141304359002305) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 13422362641) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 106390194929471084095471648)) (node (node (lf 117108257235091) (lf 3522857) (lf 117108257235091) (lf 117108257235091)) (node (lf 91880723694654925561987088) (lf 12080414772) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6241755211) (lf 1117024664621220008)) (node (node (lf 120409073901723) (lf 3514795) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973658265) (lf 138552693194836) (lf 101716973658265) (lf 101716973658265)) (lf 118761551593620) (lf 132507192058063)) (node (node (lf 8265006124671490523280) (lf 14362386518) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823216705567) (lf 120960977551514) (lf 8120901689))) (node (node (node (lf 7379382255801213173892) (lf 3162371) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837765199746654370) (lf 16107315312) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023044291) (lf 6778560549)) (node (node (lf 47830836371475) (lf 3522871) (lf 47830836371475) (lf 47830836371475)) (node (lf 11363464596172608667668) (lf 128655075131446) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465223) (lf 129758144315562)) (node (node (lf 12684861595) (lf 3309935) (lf 12684861595) (lf 12684861595)) (node (lf 1414164371814563866) (lf 136354072559706) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 48934106603545) (lf 62129722695729)) (node (node (lf 810740302977712260) (lf 1187975) (lf 810740302977712260) (lf 810740302977712260)) (lf 9371806279240076607646) (lf 139103053766861) (lf 141304224653533))) (node (node (node (lf 647185) (lf 3244301) (lf 647185) (lf 647185)) (node (lf 15906250925) (lf 123155503644696) (lf 15906250925) (lf 15906250925)) (lf 128107132035269) (lf 57731273498697)) (node (node (lf 84628054252200188107210772) (lf 3424579) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1396149973036613654) (lf 138550948364346) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 16040714439) (lf 132507057873101)) (node (node (lf 4228112407) (lf 3539321) (lf 4228112407) (lf 4228112407)) (node (lf 95509714816837451367415836) (lf 128658296356966) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 119311441764553) (lf 141303419314353)) (node (node (lf 127004935774371) (lf 14362001415) (lf 127004935774371) (lf 127004935774371)) (lf 106115557171361) (lf 69825498701915) (lf 14093889002892771967038)))) (node (node (node (node (lf 1335443) (lf 70926889590881) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 10200743953) (lf 128104447402121) (lf 128104447402121)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 1712273) (lf 3195163) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 131952670539816) (lf 16040452267) (lf 16040452267)) (lf 120410416439491) (lf 132506789404841)) (node (node (lf 50031738724379) (lf 3539287) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023577) (lf 131954818023496) (lf 66524816023577) (lf 66524816023577)) (lf 8265082710607389065360) (lf 69826438324327)) (node (node (lf 53330676293657) (lf 12080021509) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808193998979228) (lf 51133398212635) (lf 2040039))) (node (node (node (lf 581639) (lf 141304224751809) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 14362001425) (lf 58827831861283) (lf 58827831861283)) (lf 56630151028807) (lf 123710025212065)) (node (node (lf 117108525703317) (lf 3522863) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 136351522422836) (lf 106114751783085) (lf 106114751783085)) (lf 13758980293) (lf 61030076604459)) (node (node (lf 981886983952629915) (lf 3359079) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136902151184553) (lf 14362116182) (lf 136902151184553) (lf 136902151184553)) (lf 1540282755513507910) (lf 140203773485263)) (node (node (lf 11476967587) (lf 1089636) (lf 11476967587) (lf 11476967587)) (lf 106115691405471) (lf 53332555817037) (lf 17249018041))) (node (node (node (lf 630801) (lf 3227907) (lf 630801) (lf 630801)) (node (lf 1417261) (lf 16912621692) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 1612349146718330950)) (node (node (lf 87421443301523) (lf 3506491) (lf 87421443301523) (lf 87421443301523)) (node (lf 103366442524836) (lf 139650191573046) (lf 103366442524836) (lf 103366442524836)) (lf 6375989323) (lf 68727060930667)) (node (node (lf 14832378013) (lf 3441009) (lf 14832378013) (lf 14832378013)) (node (lf 105015911211163) (lf 126458870415456) (lf 105015911211163) (lf 105015911211163)) (lf 66526426882121) (lf 111225898279995991998988336)) (node (node (lf 30239321546787) (lf 12080021511) (lf 30239321546787) (lf 30239321546787)) (lf 35738222010417) (lf 123709890928797) (lf 140754468831452))) (node (node (node (lf 1695889) (lf 3162383) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 131951596797976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7969930299079227113608) (lf 62129454243881)) (node (node (lf 88520954929301) (lf 3211591) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (lf 53331750412361) (lf 139104396091597)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (node (lf 106115557187741) (lf 139653412798566) (lf 106115557187741) (lf 106115557187741)) (lf 136904298930391) (lf 9445818464107210014896)) (node (node (lf 8486285992611741450374) (lf 15033171975) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7121298999747529801888) (lf 53332690001951) (lf 141304358887615)))) (node (node (node (node (lf 1089541) (lf 70926889394241) (lf 1089541) (lf 1089541)) (node (lf 128105521225897) (lf 12080021521) (lf 128105521225897) (lf 128105521225897)) (lf 117111478853827) (lf 9371954918371161194654)) (node (node (lf 1234000593027235859) (lf 3522847) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 8781505959783715651750) (lf 100067638165556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 981897982156300482) (lf 136905372803273)) (node (node (lf 10404368998033204142098) (lf 3490139) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107974313) (lf 117661971955796) (lf 101717107974313) (lf 101717107974313)) (lf 8855446076609772716176) (lf 69826438291503)) (node (node (lf 123708011454623) (lf 12482723845) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244511) (lf 12765570287955624935450) (lf 2089175))) (node (node (node (lf 1630343) (lf 141303956250849) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 15033171985) (lf 129204361732267) (lf 129204361732267)) (lf 98530627489893313900199942) (lf 8302034753247350751392)) (node (node (lf 7822122132367603810436) (lf 3309873) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 105565330604086) (lf 132503030833321) (lf 132503030833321)) (lf 14832771277) (lf 1630363545428901930)) (node (node (lf 2214830107) (lf 3539303) (lf 2214830107) (lf 2214830107)) (node (lf 9150449853405433594024) (lf 136353804124246) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1540282755446259734) (lf 8855513644349823500462)) (node (node (lf 55528357437477) (lf 16107217008) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 105181121517887267174711324) (lf 141303956185305))) (node (node (node (lf 1679505) (lf 3514795) (lf 1679505) (lf 1679505)) (node (lf 7315267629) (lf 98966247473176) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485877828) (lf 16040927463)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 846777897163456660) (lf 117660227125306) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 59930565189709)) (node (node (lf 8117414157133615939732) (lf 3539313) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104466155389082) (lf 138553498501216) (lf 104466155389082) (lf 104466155389082)) (lf 66526963769429) (lf 132507192107185)) (node (node (lf 56628540153895) (lf 12482723847) (lf 56628540153895) (lf 56628540153895)) (lf 96718788228421268288241696) (lf 139103053717661) (lf 1153060608667254972))) (node (node (node (lf 1433759) (lf 3293455) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 98967321215016) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443753096) (lf 66528037642341)) (node (node (lf 119309428007063) (lf 3490121) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558569) (lf 126456722931776) (lf 35737953558569) (lf 35737953558569)) (lf 62128917192781) (lf 1080994218401956012)) (node (node (lf 14966579355) (lf 3408255) (lf 14966579355) (lf 14966579355)) (node (lf 139100906021045) (lf 139653681234026) (lf 139100906021045) (lf 139100906021045)) (lf 123709622493337) (lf 9445818463007429755056)) (node (node (lf 1384489) (lf 15435874311) (lf 1384489) (lf 1384489)) (lf 9445602264933327044768) (lf 52232909938719) (lf 2105473)))) (node (node (node (node (lf 565253) (lf 70926084087873) (lf 565253) (lf 565253)) (node (lf 8560081976655523119240) (lf 12482723857) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 918844288368394372) (lf 1843297)) (node (node (lf 84672462880915) (lf 3309863) (lf 84672462880915) (lf 84672462880915)) (node (lf 62126769446959) (lf 116560312827956) (lf 62126769446959) (lf 62126769446959)) (lf 1053962173398212802) (lf 1117024664621465800)) (node (node (lf 120407060603027) (lf 3375457) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184567) (lf 126458065109076) (lf 136902151184567) (lf 136902151184567)) (lf 119311307415701) (lf 140203907735787)) (node (node (lf 7084274890716363292816) (lf 13422862408) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956079) (lf 122060556427466) (lf 1761463))) (node (node (node (lf 79791760533807327459983364) (lf 9482770506747171569856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082649251) (lf 15435874321) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 9445746396616225063072)) (node (node (lf 47830433718291) (lf 3408183) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855234388183685070992) (lf 119858981978166) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906611405) (lf 131407411765419)) (node (node (lf 6241394717) (lf 3457387) (lf 6241394717) (lf 6241394717)) (node (lf 33539064422427) (lf 14630551642) (lf 33539064422427) (lf 33539064422427)) (lf 1777753) (lf 70926084202605)) (node (node (lf 99517145063587) (lf 17046683653) (lf 99517145063587) (lf 99517145063587)) (lf 9371810785588751548590) (lf 123709890977949) (lf 1153058409375531192))) (node (node (node (lf 1679533) (lf 3211529) (lf 1679533) (lf 1679533)) (node (lf 12684992683) (lf 109961363914776) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 1071984270166769830)) (node (node (lf 7896026205551422750854) (lf 3473729) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1396149973103861798) (lf 126456320278586) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 13893198023) (lf 62129722662957)) (node (node (lf 4228128799) (lf 3424633) (lf 4228128799) (lf 4228128799)) (node (lf 35738222026781) (lf 16107044964) (lf 35738222026781) (lf 35738222026781)) (lf 53332287234073) (lf 141303419347177)) (node (node (lf 56628540203047) (lf 13422362631) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744829) (lf 9298167940976811278492) (lf 1720445434923434078))) (node (node (node (lf 1187857) (lf 3162391) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 109962437656616) (lf 7449600047) (lf 7449600047)) (lf 58829979607107) (lf 66527500738601)) (node (node (lf 101715631349897) (lf 3342667) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279136297) (lf 138551351017536) (lf 66524279136297) (lf 66524279136297)) (lf 114912858317001) (lf 62129856929895)) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138589) (lf 138555109113976) (lf 106115557138589) (lf 106115557138589)) (lf 136904298930377) (lf 991285)) (node (node (lf 89464347826477860678582280) (lf 16107044871) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5033746499) (lf 123710025195735) (lf 70927023841345))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ac345877490a724c442989790fbd33560c7862499a7198434e8cd1942a333e0eb8650999b13e43114ccb90120e746128c08999325e4460c9611181331e4bc8cc592c224c2661c3a30fd13306372873a997f243449388c4985b30b44af4cbd83720b1a65dcc5312b532e65168787147932de06285308e3f023c046871f0dca1dca65ac2a50e9932ce38087de9963202c62d4caf8b86167a656c3590fa932ae330868b19362902652c05700a63292654c5bd0fa5329e3fb87de994b14742ed4ca3905623d2602c3991809328641187ce91c725fc1eb885990b2238a64fc531018a32763c98a1c993710c464cc70f0c9d325e2f687de992b1e045274c9389f21d2a648c81f09f21d4a643c70f0ca12ede18887a880ab015447ac77b1495221e062864787260b8222ccbb705c101566438a15037228640da864700aa1164518856910ab1e1c51644598a7e1e1c51685790aea15f45148a3914221a0401d8781149e0b4c05082cf07022894185818f01da221c42a88f508b210c43c78a40917b03ac42dc8bd12ea220a02ac78700aa28b42b48a3080ab0cac5088325144a0c6c50e87bd05de14fc0628787145a15e42ba8a2914721a0401d818f01d6220c443885b10aa241447a85310a6611742f6843109f2294c5208055148d321e0da808d0112321c520877b14961a4c1128329191f1e2450c4865831a1c96432806880ab023c046805700aa1c9443186f90ee1323606282e2990f290c6438a470dfe198c0da853f011a02243bd87890f0e191c5258a19145a0ca42bc85690aea086c5148a311472073421884f90ca2312422b4c8b8e96252c5d9c9751765321e0da8c869913061c1cd83da990f0234044877b0f12292c50c8699065208925f9c35b07ad218e047808d10462fca424c86300a1211e4248846928f0fe4512471980d21c6443b891d128d3216115822f0b2a164c087811308fe11ec5dd47e590120e643f248f992d223e2641c405095e108a605c83319022fd43778c0a99031f4c3e885d7187d2fd61c28bf4883b12ec20e4c7f8976108a638cc7118fe29fc33d8b0898ff1a1c33c8a8898fb2cbc3318b3098f72c543408b6498e331c45af4c79948e201c5294c7798e61bc43778bc500c231d61c287d298e71f3c3e88383178931c65878681151d31be6378b0b0d022a2a637c6670cd229fa5e2c5c9178931b6196819d020d31ae2c0863c98d30e041684c29829e12fc6144c678a4211da632c2930445318e0f1822098c3254c47a4c5f874630d262ec39d0fc12fae42d89050a5d263e4dc8beb131d316e2f68c09873a1f8a5f5c9a5131230245f54c598bda30d462bcbfb0a5d31564b0890897d70cac5f54c098afa30225f5cbeb1811314e4ba890497d7260c00b80b117d60b44628c26905a5313e37883870fa131361c483871899132e218864e899313242654bf986422fe2626c6ef00c121e61b582ce90a301a44288878989713e43144c49925e25d44794c478bca1652622c7150fbd310e2f187e298830e043e948a790b2229a451c961114530fe3778c28987b1c1c3274c3b8862194a61cc7070cc6194261bc4310a5d30d62f687e298671f7c618cbff123d30be148807c985b214c49144cb89961f7a615c971125130a637880609113249c4444c278e1e1952612c97910a6230416f4c238b96308620d8522983f22f460ec97511b1306e429895e911b25a44464c1992be258446e44d58fc613543f04c17873a0b7a447c96b111d30561b88352982714bc26987de9823216c4b987e2981f0ddc1a948a590aa2292606c4190a45302e2ea87ce92df25c44b74c0993421e1c4d648b997fe22e2603c803180b179c3f14bf985760fe24d2cbf913492ff62dc85a297eb0e0c03049a5934a2fd45fe4c0390021c1c3d487e11803256c5ffc97512e522764ac889c97fb1e444dc4bf9818a2fe247bc8270f9d215e42b88f697f724244b0897891e325644784bf993262fd43c989b8931f263c3c489ac97ef16ac2c94bf58ef626b25f9c7250ee92fc61c083f897df209c5f6c3810fa122ae449894511552fae292852705a205545f4c4bb00c12f9e1be806097b312c45ec423184e208c25f2c8f912d223a25f1c2450d912f8636686b297bf1c74364493992ea24e25eec4b304c201825edc4b30b4d22860fe892f12ea22825ecc4b30f9d2f5e06580c917a12f564618bd392a624ca5e8c1dd03be212e4258000979f0d4c0be85a2979b04a42d14bcb884e13aa5e4c0c505c12f1e0eb82de978b171c0304bc386f62ec25e0c6c30d9209b4259806090e30a440d9486590e22136028884d10c92efe37f8650908f211c0004bbd892a1b1a5ddc00100a2211c4b4886297730b7c5dbc95b176b25d445e4bb3925e193a5d8c6ed0dd601825d7c493175b183c2cf4bab86d60d4a5d4c3a30fc12e9e2478408909701a4425896b10e12e964388068974725d44ad4ba1880a1b025cfc0ab0a4d2e760df82d2973702c42934b998ef62bd25cbc2fb172b1dec5614307860e2ada5c9cab717230c3453c4b8f971e2cb42ae8b04971f152c2a78b06971b0bbc1678b8b156e0c1c54b4b8b85ea0bec54d4b89970e2d845b5866316f12e1e5c38b5b0cd62d7a5c3c6650cee2da22abcb2f0a962d322a2cb870a8a2c5c2a58b1a8a8b155c2a28b2c970f2c9459b854116a92e163bd877d1639) (ReplayFast.packedGroup 6 0x18a4263852e99a7017402f838a99a305f41e14ccd8972143a660c2f719770e4c16f4c2f806a30ba65cc023004e149a655c265071532963c587891639327e502807c993b1e343cb8b36991f051c2d3486f92d221ba63cc4050931319e0118151187d31364d78c4d154d316e01180270a5130b6553878b163901fe417807f143101be34b806e97470a943a9492b92c224aa529cc550a5d014e0298ceb0b8632e2442c961110903de07b897a918f23944634053947a215451e805311e9290e5e9890a80df023c04489c700de11d423b84170899288660087de92e7023c04686fd0e1e1dcc3728a4280a7014c4a8c78d14a524ce38f88de921325d44b987de80db3214359405399d6173451c8a350bce1f6448480530b5624cc52389510f1e29045108a2510161f7c4bc8961126201b45d18c9c80db023c046806d00de336466087769747198434c8cd094432424675807f19b92546047808d0dfa1dcc66b86e514821c3c5214933947a24cc512807f191d24ce4038a350bce24cc1ac8793143a0e74604897912e625844ba8931123e23644a887bf0f221e3c5188a4117e21c1c6698a2892a30bbc1eb83d5031e0a945088333142924ce51a85e7147a1f443658933073a3272499c807011e02243c78a410cc61c1c49287e3084e25ec4a989510e961d3427c82a51452285434e8474921324243c88a30924b198c61e8cc70fc524265108ceb0b9a28e451a882114a6179c4178a251056291c3e587f700a6023c04580890b5624945d1897912ee25cc4b0897112ea242448988d90b2a042c4998bf1145230b421385370a5e02ec2a68a11020e040c3dc8c66985b1fdc047808b011211bc23a85210d3a285415283db0f7204246704bf18a9233325d1cc5b193924962f38924944333ac2e68a39146a208452985e7105e28944158a470f961fdc02985ab0f2228c45108ba31452152427c8623124b24844928971124e244c4be8595186a042c4994ba385de023c045808908de11d4290869d021228541858a10944328f4213878f1482198c38388531879270e6768a1892bf158c3d4493387220e6466d492999761ea2440c70110e733dc659471f92a62542264c66d0a9210c427c845680ab0e643f0405380a6015452584558aea32e2228c7070862315c3ef4167818a0be465b839d026f32fc170407f811a022c1928bf080ab0154029406b85c22f5c16f405790e601a202ac7790efa293c2e68a2c80a714fc51a808b0112014c02b8a390bb6177c652806b099204042b5857b0afa0bbc5188a291496179402a8a530e3e01fc3d4877f103a28641918a2480ff256c4ba89050a5e10c43ca8a4080ab15f4525856b146217942bd8a2901c214fc2d5813710060154523868310c6339a02ac8030b5614fc2f28451186a059c3ef827f0dfa270c03f8cd90cc21ea44ae895b12e225d448989050b26165429784cd012a01a443a8055128a20cc4408a2518120332228c97912e625844ba890912be247c29787a908aa188a02ac8030a7e023c04689330cc21ea451e895d12be256c4b8896112ea24a44918979120a188c3ef852f08a21bf43b986cb0dca01543244933811e02343ba86fd147a1f7c33e87bd92e62e8c3d444c9947214fc2d58a1119be292c2bc8569145228c42f2878d09921e3c4158a530a7e023c0468a41086214bc485890d12a6249c499897d0f7a33643b986e51956290a3dec82b14a6023c046808b00da01bc37e873b0fbe1fa4372880b07221ddc51287bd07ed13262f28a4718f213e4311892312c2242464f43cb88620c7e297890b01ef254c499864e80d702ec07b8a5300d604de2f3853f138601fc2d580e10ad615ec2be8a311452292c4018531120e2414486897112ea249c489891f12b625f42ca8ce70c4a188c61a87df148e04dc0ad84c90dfa09fc66c80690cc221d43d48945079622640c8406b81ee294c2f380bb0a7e023c046808b00d6271c2d58a111a0a28c406e8531120a24344ba8927123e25f45108a4b185a1fdc4058c79144a0c7c1fb83f907221f343f486fd0ee530b6046808b186a18941c8818f144a20bc67e4a21811a022c4018c350c4a1dfc1c8818f143228941c0831507dd260e618862487730e8c3f18cc905c103de2d583b91442341407b4947831e20743128863985a1ea238fc6610ce21a0c5208863148d03de3cc8a310bca02ec29f89c3011a022c03f806b138e260c50e80dd0af615f407b85311452292c4838905121a25c44ba89271196244c48f88c519ce291c411871f14863214680834105c20d6417d89469a030234045839107260fdc51243b980d6271c1dc878d0f321e5c52580df013a303c68043b9817614fc03589c707220ec41dc8a25143a341451880dd0bca15f42988a4b121a0bec49388c505c134162b48ce29a07249c4924d018efe2862676c08b01120cac2be8cec99ff063c65b8cfb0c4933f618f83f699f7314c48f461999d6186465c806f00d6170c2e6861499f31c1c3ef4cf78e9633d64b98cf392ea252a678c7390d8133be3bc8a4e99db02c408446198f2e1864675ca4f0f0228f230cccb900de01ac2e185cd0c3133a637f864e99cf206427c855d0c45339605582d499c7337c5254337866e02c419c4ce1831e284266fc77b1479337650c87891479336e1a98a2099b3023c04687750f8e1dc266bc08f011a)) (q (ReplayFast.packedGroup 6 0x359606285349ac7358c53c831114b1358e18082ff14a9358656386d51585357e0b881a085270a3c14981b29abb34e43604d5b80f613843648987048d354e33f89469a0b13942708408987b136c28a4c15831e189a4fcca0d13f1300e1cc83a3156d28363f189f51a0928265bb86d516c928164fa8ac919662b1a500c6ff0d6127f60bb812a93f32b446048ab48d9f1b3c5b886d516bd27d61d187e293e313e401d845a93db13a439c89e980ee186a30bc02500460b4a309c61700f2184a4f2c07500e2186a4f0c9e113ca15742b18a6693cb2c1c2b08a5e93c32d54538855f1621274620b846e938f27444e349dd82f6037a4ecc67b0d0a2d82024c08900911b6e36d8a7905f2295236dc30b05ee2962367c6cf0db62d724eacb4d0ac229a24e8c9d1165a154c53349b58c3217044da49d18a96158453149cd92a6152c4b849cb880a10644db49b3801e26ca4e3cb55166e153453849c5954a2a842a58aae937b017409549b78d82261c37d49b58b3617144c38060936702ac4d4c2d305a209a40e2499f892a12342cd841f0a4526661c982f707a9263624a8408930f1b0413086c8930b0e4c17b81d705be307c1ea466b8cd6300a4c0c7fd192d25d63318c3c802b26dc00a4971934e25d24b5c9a312e125a64ce896a92c326544b44959937a25824a9c9ab12b125164dd8952924f27044a2491d936a249a48bc99f1239244e4c889169223262c489490d9366244247ec9af121923ee4c688fc91cf266447d48e59352239a46bc3ab182923464c388e48103261446b4031804200c200bc01711a101f61418d5280930084024404580420112023c021008d00fe040803e807b020401e40418102010201fc029007d00f6014803c808300a4020400d801a01f2005c00b00f90026004807c802b280400a497593d200524b8c9e5002925ae4ee801492d3275400a4961941200524acc9f10029254e5028014928b283400a492793fa005248ec9e10029245e4e880149227272c00a491193f20052486c9f5002923f64e6801491f7276400a48e793da0052472c9c70029235e4e2801480e701cc00a407180e2005201bc037002900d601a8014806300c400a48d19302005203ac075002900ce019801480a3235c0284069923a01a2465c91d11f921a64a28868909f2514427400192b2000244dc959113521f64ac887c90c3256443048af92d623ea454c969115121fe4b4887e88032584200409792c2025a456c9711225225e4b888ca912b25d4488428191ca0a020b4c8e502d1222e47288d090f72394445486d924e21b243bc927122d21d6493890c84b3254c12c440191ce1002140c8af05010966456825882d3225c0b4486d912a05a204bc87b012d01a643b806890d321d4034405190da0142433c86700a1213e43480508003213c0004d59897e01825ebc02b17ad2f460168bd09853022c6144c77906631da037c57900dd34ae1998d2a9a3f0ccc68f42a9810a0aa2155c085055506460418190854f021415341bb803a06ea066c02b0199078601681e0886f00bc21b4439805e10e2209c01f082513ee04384fa807f006401f403d803200f2051c01b014513f604384fc808300640204d57864a21e26a9c08d1aa533360478ccc883b009c20e4c7f804e31fa28ac08f0a29113601b844c889300dc224444b806e112a210c0270841012601880488a2f023c28b450f811e143a289c08f0a2514460478510816b008c05a40b7804602da05cc02301710afe04682be857b023415e42c3811a0b0a0cfc08b033d069604581a4808b00c402241a78116069a023c031008d08c612882308343022c0d040d98066036206ec03301b9036e01980da83e700d40f940df8066037a160c08d0581072e01281ca8347022c0d141f1806a07c20fac03503e907be01a81ee8847009c211441f804e107a212c0270849072601281c8838b00940e241c7804a071a689c08b1a2531e62578c789907009c6414d55837e070c1244d5384b60b026a8c58514c10c160c7830507ad353e021810699bb1c0466e4d4d86e232a26a5ccf50fc1352627484db0ee9351e3b784dd0eed1cb6249872d0d8135161798bc8927f254c49f4d4380860422687cd0f163d350635e85a69177258445d493b92e224ea69fc14307e534f611a82969a7705dc1a94c298fa230a43e94d398dce1ba40304d37847a0d42437c86f00d134d6130824884fb09fc13e82de90d7014448e886a9a6717d42974d318ff613e467b8c969a5f2c9c3c08b1c9a5b031417982e3197e14d2695c69d1a5316143df4d278d9a2c82692c4ed084e11d2691c1b106a1348667a874c9a3f010c2c281069a3b03145304d1b97f632da68cc25d06a107760ee86509a2f1c3c3ef4d1586d60fca688c4271a21344e0b58143034134366868b249a2313b42374d0f8cc62c72679c74b125f33cc497493192f21c1c33189309a1b1dec58e46f586ae0d440a38bc08de71bcc02f86f491db25a4476493192c224c43284d0b8cf632d2684c3a30685341e5d487e11a0b0e6455b4d0180ba016c37b4c1d8b861f4c1e0c5a30b3e09b40a38bd900c104de062813719d50efe1e08077077d241617c818f196e0f5c60e890499fb17f43f14ced99ee2ea2675c0c50aa214ca670c0f70fc1337e498896119bb25e43f04cdb8bae17540304cd98ba2174c03045eb8bd6) (q (ReplayFast.packedGroup 6 0x143c68e6497e7392c4ce899505e2001c002800307ae2fcc1ac8e749d0715ac2934e81804e262c003800500061e2c740896a807b379c01e4e818ad632e273ac35311cd39c614a83c49833090c1dd8356934730641eb45fb8bf610b429746198c32268a5f9c2f107262fca72ac7010fc11866013898b000e001400185190c3239520b6c16d01bd009e0038005000639940018005000e39540038005000639d4725899d1ce226ac4ca8007000a000c2a6878b12d6009c47285e502ce1e344e04e71800600140038e711ca939fe2188d2c9cfb20e434b87be87531c4443740c1875203041704027804e008c73dc5c30a5139e62f387e31cef16541c8810b06a5234e42788d28c33000c003800512d615dc30c4e7592e21e2c4b58569197139ce2be89a29ce31e2c0038005000625ac2ba86189cdf0ff42404e6b918e0b8a72cc0cb0a61392e7358991000e00140018e4b128a001c00280031cde3962735c007000a000c7328e4b800a000c0038e4b004600947354e6f80460094736c38105a939ae19282d29cd31e044ac4e678bca2fc2732c77f128938060ce86390c7616047004e638bca38fa730c8350fa5397e3bf89129cbb1df44a24e5b8ef6251272cc77912b1395e15281fc9c07380c0744999854a266272ac78512b1394e2188ce89ca30424082816d0345393e37286c09c9b1e2448944d988e6136423b49a38f16268a725c9130f1226ba724c1810c49391e27085a69c8b05c40d14e4393461e1c4d74e41901617b44fc4d5985a20b3c3e887d3015a09ac6ac4e3f903e2fc271ec5650a4938ee1958e3981620b4271bc05d00b61be271ac5331c67290c3294c49886219d401d86531892116a1e6c1d7018a10c433a803b19d6242c48788a510f6231c0ff80eb079a0b92718c69708ed38be1c3838900c12fa63e887cf070e0e245f44e2d86f20dec66d8061097a1f3a715cc1d0b861f4c3e7837906f612f40304e298242169a713c50d08e93896201844c9c47143431f4e218f122d9270fc785170538761a9835704be0e3a70dc35304be0d5a1b0c361127138660b586369a6b0d4c1aa828d1a690e6e170827b073621ba70acdfd0b7235f42d1899f0b4d0f9e2e687cf0fa609b470a8061097218d431f83e71c2f05c40cf4e1582a237d2209c4a50825384e51c800b0012254a06cc17301b109ee170827b05c52f9e6b38be69c23002c00680329c1f158c2a88b369c1b17d45974e0b8a1618fa704c2b90ee5381e41887d29c0b19dc5444e0390f6243a700c4d70a2137fe136838a9bfb16e42924dfb998a132a6fcc7df19661c1c5b343839aee174c1c14df7810e02143a84df38e1a1f82045c08b1be51866011802713461734295408b8116023c30c863e9beb173429243839aee36841c18cd89be7022c047863c86130c241818afc9b9b0c2c6e64cad8b5632b26f8c30b031e0f6a6f7c6df0e9937b60e886509bd710146f4c4af083d371e1cc8dc69bcf21844334de59bba115a6f1c42b0a5d37862b385229bbf15ac2924c458b861492217c4af0b4d03de38a842f01ee31126b4c0871ad1377662988f29bb71e3c3c98ac49b03225448f435b86b636026ecc3990fc5136626c851290d321a42cf4dd38b66374a6ebc399060b0d6c1824dd589ea1b443a54dd3821e16526e8c595094e166244ccd7d0b4d21a60bb85a6832306444348898895318a425486249afb051404d80b4805300bc0148d7d13bd373e01e845a874f0e9c1d28ba49b9b0e646e44dcb895a143a6e4c3611b8f063c1eb4a1994320024006800b122537160a781089b87002c47d4dc180162512049c0930a6136fe15c83f69b7b1c3c5b544ef89de18a200dc01b003226940744dbb812a14c2609c5fb182536e62fd8c571889246e2e187cf0fa6246c1e04db7955a1c1c5544db58bda14c26d9cb4f1b631c3c5a84daf96a61c045a84da59b4a2ec46394dad96020e4c5674dab98362332455c70715ed08ce08b88ab046536a65af870116b9369e57c870115f536962e48c749b4708ec3614d9f801a002401a46dd8dba13dc3a5491b870a2fd45ec84bd0b4e367c29445b780a2246c2db43c18fa60f043e74da197621f42647c4e118f1316e6cd8342983b170c3e987cf04da316c60e8c8f02a201845ec85a71b3f026c4fe4c8f84da170c62d85250a5215e425e841f00c210146474d9d8e022ea26cdc88b12fd36665a7870716a5365e27c855f0c45220636684f9110128fe51f89f70e4936563448b089b2707540e8884a9b2315ac29144f38b5e13cc3114d8f854a0f526c6c1d7190d362e5b884f91619362668186229b0f361c58d8543160d361e2a08549160536165fd87de9b0721644bf4d81854a0c0c1ea4d7f86621efa4ddc3a305c10a861d383a50e4909664dd8a4b1af22dca0dbc1b706ba0a8411582589777044c5dd4d7d89f2116a6bdc087010618a26bccd770bae17545d88bf50fa128d65a68b2f0bca2cfa4c2ca35001a002400588e492730a944c2406d912a24e4036488f911e045212cc6d904b135de3e787d3070a2ec26bacbd9081212f425d87ce9ae7064442788989ae32a8c2f28aa0911f223c5d24b2b9ae22cac59e85f516592cae2f385ed165535c65ac8b3b0bca2d2a6b7c4db09ca11d26b6ca7d0cf62bea6b5c2450de935a627b84f10e49119623284690ee1359e059837f05a1) (ReplayFast.packedGroup 6 0x11d2277c5f109dd217e42f803e942b072c0d94a118bce1f7a037c06f0ef61e4c52549c38a8236d2045c1ad038901be50e806f142a022c75f897385ee19a40eb8651011f24dc4638c168117325450e806f142a0e740458a3910161bf4047897f10b21dec52589731482335c52382a51be228443c38789138628b24b9c707148e20ac4b9408f811e290450e808b147232c43cd8a30811f32543838a47194625ca046c7011a96342a037c08f011a3b5c523806f0dfa1dec52586991d821dd242ac80b0bce3022037c8f5143a0e740458a39101601bc3f040898dca1f3a037ced7148e25e434c87910f1e29040448667145201bc42a40898f1e29043c88a31198a023c04680890996193c3288a29084e073476c4ed7943a0e740458a391016023c04680891dae1dec52587910f1e28c452085ed0cc61f9c4bc8cc5099625d461c8a29084e073434e8ed988ea1ed41114ed78e0e3afe520878f11e930460c78c11123e18a26fdc5ed0a9a2f2465f8d6499df37ec4bc4ce3976a2f22045cce314963afc0454ce399c633ba76ac5f5186d3b4e007812a97d30a7c5f44beb88622fac4794ed18f260f122fec0c30bfa14c2609cc5317fe304a75fcebf14793b3e380805499c7022c4168ce29d9b0e745e44ecb892a167a045ca3d011623d21e9c3d319213b2641287d28e831b2c3a087d506b20f52763c12906a93b1648184fc9d872f4c4bd8980858f0d641634ec1905632524c1c18f13053afe4168c949d7b04a42d34ebb8cda3a6222ac7891431022e22a808a9d731e1450c4eb78212041c04c80de9d6b0e443f14eb381621492758c4751c4a11da44fc069113e0782757c3ab1d5e05145d54eaf862a0b42756c37706a13aae36686b09d5320043ef4de9974237a2753cab515d23634570441d82a6107400880b69d4b09143634e9f85a60b3c0a88e9e9d470b3c750c37306ea018274fc26d00c12526428894890e31ae413588710de937ce13a8df29d3b0d4c1ab815504be018274dc3290656011243bc87712f93a662a883ca8ad315a42914e97897e0554030488f9d2a174c66c8c3f06f21f420b2c5990b26059409e888e9d2b1f4c3e7837b187d3a4e5d883890fa53a46368847b0d6109de50e800b001200344b0402782aa014c12f8bc0803f1f8426a802704ee2e9200ec01f003a1922747c0ab016604b2723ce470b452446508800b001a00244884e8d85e20b7a2dac18d0b6a189266dc1510169014e0298cda9d172f1c5984be985461c92001c00317d138ae0018e2a9c5b000c7164be780062f9a717c0031c5d38460018e109b43000c6d04d79800635e21f3c00307cd0f0600183c09b4b000c6d24c73800631ca6cfc0031b3d246e001891a9aef000c6bb4d6b800635aa039c00300e5279600189e49abb000c6ae49b5800626d2038c00300e100ce001803280eb000c03a4037800600da614c0031851336e0018cda99b3000c66c46f580061bd269cc0031a7132060018c80987f000c61f4c0b8006302a5fac00317e931de0018c76978b000c5e24bdd80062f72030c00300c12f060018bc09763000c5d84bc380062f0a744c4bd083d3a1e2fa87de9d0315ec0814e7584ca0b02739c147025539963c488fc9cb7173465cc8310f9d2fce12e824691a32344417895291a3000c65c838100e62fcc4688321057e099c3e848d197e60e044688c409ab312fc37b48d18006234416782d104c6054c66d8d59016d2fce1c087d300060e0472d88d117e6368465c87d1097e1bdc13582ce9cbb39744b54bf380060e04468805b1cca0fe4192894517e63102732c381029e1f4a72fc14f034132e665c8e5b864a254a726c14902592fce66d8bf299730e0465c82bb057207141674cb9800620cc1c08c2907f12fce3be896a806b00d44a9c9af128900d600188d117620e2447e803510421f4c2eb8cb891bf0b4416a8329038900d600180350f2625844688bb107121b9400a86eb0dda1b2c03880730062249c5f983c512d20b04404839d11be0b441678153028a07143e98c0f044620b447386610d261a744a9890d122e1c1c725c4f919d9237e0018389002a23f401b803100ea0cac194891111f60714152867b05aa02cc0a984230fa620b43dd89530a2611bc6f8891711be1c7c6484e438bda15040b34cb98f0e25aa5f9c389135e2514192882f0fa627060a982d0935f1dec47e438380060e0a4d5c3170389269e2f68622933b20943e749958a0e13021c1c8350705185e18e82ec81cf031407341698d321efa010c5f51965001e2f2852e800b04441cb81688007000c0038005135e39340018007000a185c4d780210636396a4c8ce5f1289262e0e68220916b17d4298489d8bea1f8a30cc5e50a61185e4d780050006001c30b8e4c8a67167c0b0c4e90d81009e0af81610fc500965218532804326bc00380050006008472d4023913a22d2010c0270042264401180250f6a0b4a02cc37705a9009e65c8e428043392c4ce89950c3226ac73a89c110160e740138059131625fc42c80209317265474089a71c96267473a89c10c3232c44d540599d02269c30c89ab1cea2704725899d00b22652013c007000a000c73280271ce6262a02cc8c112f232c2010c9950c32009c4c58e4b133a0bc402c802300420b8405d8bf302053a161dd835097e706040d1816f02d62fca73ac003000e)))) (q (q (ReplayFast.packedGroup 6 0x363a7d2c8231ee139967328a189f47306c4af40f58a5203d4291462d8c6218b42914447888e00da1b2c36507ad3e660c78b589f2b3e547cc4fa18ef62d927cfcd030c513e761d58352901b20345be4f9b850e1dca7b1c7871651381e3e78f631c0d3e660be84e9052a3e5e004800d124d3e56274817d052a002a7c9cb0110362df27c8c7750eda099c15e489b9136219a774cee906a13e3e0068009001625c27c6caef103a2cb27c5c35f1ad13e2642e80408583088c110826305813e1e7448528857f098c15f4f858aee3c742924f83888214f27c0cc330c4d3dfe130835087531c4c1d447cd8f9a0b440568c3e9efb1d9c3af826e9ef70dfc1be80609ef312f40304f778b46167c090848d00c134de1bc8d369d9317347644f75862e3a7a7b9cf7314ba0bec52c4f73861e0c0455b4905966e29c45a38b7915fa2b945658b550726179440f89049c2f18fc70b86349ee332047b18f6f8fa21f3c2ea8e2e8497097c1254d5987020b3c3e88c4104d635627b4c81f1ed13c5e78b87de9edb1c3c4298c869ed720bc6bc4f69854a37c27b3c1bf059d3d963e987cf1ec71bbc7174f5f9ebe2ce27b0caa10f122cba7afc781165d0906120800a9ebb17344ce4f5b8ef62cba7acc7650c713d5e1aa817502593d562d88e789ea7067c31b436f86de0db40304f5186f63d3e1bc80609e9b11ec3924337859e0cdc16a488f9062223a7a5c2f7039e305a489c57b0a46106c292873312a2105c4898aa7015e04c409589fd078201e403b859f18f22ec411d86c30ef62abc41588211e931e3c39c4f4792ee225c6844f459e7e2aba7a1c12d00c205d41bc8f4184720d4279fc77b154d3cf63c08785154d3cee390872300112546053895080df01bc544867316b501be332867f1515009e03780269d2f01bc74b4e9b80de3a6a74ec06f1d393a7e0378e9e9d4701bc7514e9380de3a4a447c06f111d3a560378e94870701bc1c1400380de000a715c06f1c5538b60378e2c9c5f01bc7174da180de36826bcc06f1af10f9e03783e6878301bc1e04c1d80de3072639c06f18e5246e037891a9aef01bc6bb4d6b80de35aa6aec06f1ab9002e037800a801301bc004400d80de003266cc06f19b11bd603786f49a7301bc69c4c4d80de3132633c06f18cd32060378c80987f01bc61f4c0b80de302a5fac06f17e931de0378c76978b01bc5e24bdd80de2f72022c06f0089011e037804680c301bc0304bc180de2f025d8c06f17612f0e0378bc29c9b0d541a881751c993ce637286c49e6f01bc2e285c100c13cd62f28c369e670c3c2a987a897cf02c45f34f3180de38bc3e88f2f84d60b526e0c06f001a370264fc06f0c1e184464f4f2d96fa0e7457d4f2b9582075c5a74f29873a0b82670c7070cda3382793c6390c7a12dc2884ea180de3a825f3c06f1c720b4c5f3826902aa0e32792c26d04d60b5a791c06f17621b0a6e1c06f001a370a790cf21101a203c5a94f2196aa204c5bc4d3b82fa34ea78fc5250a5215cc20f4f1d80de172c2e78060964f1e1c5934f1b8a9230da78cc7e71e2f331c3284a298e0e28a461c4f158b82169a789c8091e230e743f34f0f80de002400680349e1b1b1c360828f048d3c2e03785c70b9238bc6d04f0980de3a4c3e74f0795a220145724da580de20bc6d24f05926a21d42a485ed186d3c0e0eb86750ca505a6197883902d13c0621885511ca6290e52185349dff004c24882489dbb05cc76e4efd8296067a77dc17d02ea168a77cc12106a93bde3878aaa9deb1a6c6a94ef3954e1e0455844f5986230d2207c4f5081e115a778c17d0c75287650e8eef80de08540224eed8666350a6e5c4d71b950b9e1d182e69dd7109c18f4ee9844e1aca773c1e7044121c60378495091a0484094806110e201ca44ac70f12e51c665ff88950fc61f7c2c9827f09a21c62772c06f0d2e14342bf8e7d0c6a0cc419780451c6211d42018c7e9dc715042f286229dc31e2456e4edf85e20c0c53c4edd813a04aa0c8c2f90726064276dc6670cc62c3a708c06f0012384276cc64f0cd2198c5474ed7839a0a6410e4ec189ae12b42894ebf990616a42cf814909761782208c5410cc610c420884f91bca30da746c06f0016003400489589c8311346e6c47308ea12d42114dc9808608926a9c043044528f60378a3c879b15441e64ca3879239024a3c30d1aa51d0617c8ecc8ac315844a34735900e328a399c06f028a01822eec73300f61cd22ecc5d900ba177239fc73f0e8124162a68904879b0bdc1e64d538ac2354a6c9c02d1b2531262a88c489b8f202c6e64a3f9016371a0c8c8171b91020e0418190936326c451f4947861e251a6ebc80b1bad356e2748d5a9ca719b47294e6b8e1e1f82209c5651be90ff61fe84129b6b1e347104bf3835e2fca06cc09d01b1367e037800b001200344864d4b80de002c004800d12d130be0378c2e947b002c6cf406f80de28f266bc3710fa521960c38864994717b46594c958a6a2fec61a4a4f802204aa525c0b1148f0c9c1694a41873a3a3251cce6b126d28c641c8d7e945b152c30c4a25835e0712469c3770fa90d9e469836692a315ec292494981620b5247ac3270af602c46a1427587ae0f7413a82a880df1dec525806f12a11c6e4138c4080ff252438d406f91ea01bc51287810f1201fc5274a29998e1f9a50ece311c4a) (ReplayFast.packedGroup 6 0x39cc3ea4d0d9a1a1e1c3be8b60a05f1fc43e747f98ff22e043fd8b78a02b026c8174fe59fca2e0c5bd880716ad3c0623384b50849085e02e805f071902d605a8efb001640cc78080b5042e3bec0058fb306961f540908287051a0a5480a904f200541465c18b7b10122bfa827c78f00261eac823900f0d46106c03081c104dd411e34b8773096a107a80acf01202a3eca780c0b51df6411c005480d96262dd45b68b3916f629cc29c8acc8ff31fe44064539818a3c02224c539089141361528af4a0971e243c28b629b8f360c6e350438d9e410c5b150498f022e0a823d03300ee085c009800f1f6604ac817805d2083409c20f4a158522135e11f81b2842f085c05a80130846320c210805f09ae05f40058c2f047e410434e8b2711a62852822c7fb1e89410e5ba86cd16f5410659388d31df940fe4698b2689af135c593503d95122d6c5ae8ac31cd640ee6638d8ca0732c8455d8aed163a2c8c58f8a810e0225ca81bc7e30fc20f943838ffca06b1e2c56a5033852a0a3436142178026108c641805d042d40c64168b26842f085c815c17d02ea168210bc00f0256169a05ac0b5042e40ac2348079001e391c81785249937326c05981c100c140be0a2812aa0472aa45508aa515662ab454e8f0520452e3e5c78b11166e15245aa502d97fe39aa815c079016a004c007841f00ba04ac723502997062dd47b68b6ca04f11a429250258f122d7a811caa915422aac7298a9ca02f06cc3cc81f29fb72a2c56f8af706b62aa2795cf2b150d36ce5fa87d499373dec2d2c315059d085e05a807b00f2004c0078423190601740958217078e1e4c05a807b00f2320c007801308460174095821707863f6c3ea83df0f9d085e30785a4816b085c723834b0faa02d400983910cc2405c34b86990d16107c02f84af096a3a945d6859f0bc618243008c9b039638ec3c98fff1b662c4c59c8a93159a29cc5b6843105fa04da6d9cdb32043331480fc78120353ffe7ff8b829937167c30484e90bc63a94723834b0faa326c80ecd57200536ce4bc87e30fd21ff46d94c9b8d161a6434b807b0722198415e87730fee1ee416790190fc625e46628f3d16262ce45ba8c9b16d9406e5ae8b2f16b6326c58450199e7a2e0a80bce47202b0d2c3ea8fc99f923e5e3bc8f96a0230c8c71c50039e7a402a6decdbd16e53f4e5ae870f16b5085e05a8013042e1a5c2104217816a004c2118c830842017c25a868d0d36085a106c6510419085e2d3859f06961824300860f09d2085a409cfa11701085e03d87d5042e0eac3d043e19fa6402a10bc2bd107e1dca106cb6b0efa2c7a05ac2171fd61e3c723834b0faa04841a7820d001e0e442058661016a178c30484e10c023a94808846908d61a7420d852500c20f840da81c10f26402c80186cf1fde204c6fc8979125619245ae8b5b15122b0c809c1d71ed940463518ff91e7a403e1948f669ff32c4c7fc8b7aa01b2cbc5ad8e531611401e19482ce9fff1e045b24e018f022d7a05ac2171fd61e3c723834b0faa04841a7820d00f601e4009800f0722102c330859f08f21214249841f00c21e44234846b0d3a14941f081b5038202d43c987ab078a402c7008fff200e400a805cb6320131e2455850078d9e204c7f78df912f225dc495893b0c922d74802c7010d61400e5be8b6916e22dec5478b5315921c3c0eb87fd1e313ffe7ff900197062ce42f68b569fff3fbc3c08fdf9fbe2cba7fecb4f0bda2cc21f2cb7d166a17b45a943e180f601e413782c307c20f941d58d571d6e02d27fdcb6f15ee2d3c5988a8b16ce29ac39a8d831ed13fe65c18b3916ea2d5c5b68f051ca53fde59a8b7d16d22dc47f98ff58e1e0c7a7f9cb6908622c3a7f5cc831fd53fc65ae8f6d16b53fbe5b28fed8f122aca7f5c5a706963f9e3ea8b269fcb204c5be87fd16a5204e3fd881316b13d165be87ff15f5211659b85ed16a9085e7a28e4706961f54090834f1fca106c03088451fce1a840de826f042e3a8c79e4fe79fce3cf27f4c55716c13f9e0e086589fcb1a7c35381e7036606fc7e54f45841a3d147f1c6011fb63f863ea87cf06e2210a7a2cf451fb53f7e2f68b4c9fbb0b3c16a8327016d3f6e7e988449fb32d7c3bd8b788cb319640d94fd7969a1dec5aa4fd59eb62cda106c60f1e8a1e341064b279fa62c9c5b14fd38f021e0c58e4fd19fa23f4c530854d16353f4e2a0854714cd3f465968b170ab2298a7e7cb5f1f9b1e1c5914f4589ae12147a887d489af16941a587d4841b08341a58e46841b183c26b87950d421a7c233820d08d218d475f420d9c8e106c1a7812100c206f4137820d03653c867908b7b16fe20645ab4efd994a3d12422cf9716fd135e307859f0762211430780790026121426b8c83083e15cc6fe86371dfa02c47e5cfc91e7f1dfc79f4fc996c23f1e3c08b7e9f8b0dec0304fc38ef237027e0c12102a20d527dfc00d1f7b3a347ddc78111f93ee625f86c09f6f01842468d5c9f6b1b0c3738d391df33a8477c417382e6027406f4f978ef62d8a705c00b1f2d20f641e8e0a9f67391c63c85a6895b357469c8de888e3105423884ad08113b9e0df8ee69f6312ec7bd4c6b8a1a31aa7d7c5e50a9614ba7d6c56b1d653eae2b58fa70162149425d80531c5e3ea60e182d6807b06340c7803c9f4f02c47414bbb821e2eea6c7c81b061a)) (q (ReplayFast.packedGroup 6 0x1f3c1ac8cd301361fdc622853f212226cc347853b0f4126ce4d982ef102627e44bc89771836225c3d48ae52183342456550918f3a1a9418b909104120bb285fccc70fd142f6531854f14bd05b657383a31599042608489b302da041285dcae716da2dd4566870f175142e62cf89bd190542de56e839915e942d66f5841f0976167a858c70f00a942b6570839915f142ae7e48ca12057170c63f5021801204aa558c5b918fd26f62cf908900f231e2217c767052d0a561c98af4838f071c383870116cd071e5b4870f16e102d621790ad215602d425d90b10a42170c79b8417038e1e3c351902107be400a0e3c42f215642b405a90b10f263cdc29085b9205626f400986990f1a2ac41e2836d052a071c7dfc32505a10a5605a90b11e6e10bc85590ad0f2640ac4de840508061e342dc8ab1078a0db43c885c30b8a004c0088fbf05292ac63d58ab0a16310bc85580b521622c9c859c3790f561f42858cbc5164d42be7509002a15b02d425d90ab085e108c29085c320063a843d982d0869f1a5c20f42958b520d3c1a5826f0ed20a52855c0b521533f0c686502b880a1b1c8198ba1069e16a40be902a85eb2b0c17a8aa69efb08f436342959efa09bc14a875d09d60032853c69b083d26f60be89bca14b01cc1e24ab180f6415c14a480f901e2d5c5bf881d15fd204659c8ab1159a3514539480f901e2bf440b8b54901f203c4088af2a14740cc11e86c30d8e42862498738a13f01d439c509595662ab45548a9d212a2a8273fcadb156a29ec5748a9915a62b7c56b8a5b03ae17b42a48e7ea13b166c36084e90e71426e4c08ad6a133426484d8b5310122bca84dc80710162bea84ccb5916fa207c580509796f2201c5aa5051900a200457d45bf8b7e018240ac81520a142562188ce0a127054c0aa82d4a1230c5c169508f95ae031452d508d96aa2de440f8afca1172c8c58d881f15d941e618c82d2a05713a40064f9b82f205d404f8070907f3cf47fc4295852a3e6a217c83f016a10bc2e18521097640ac8019079064a421e7bd82d0a0f31e4c1df5061a0c22d5c4058afea0c31ffc3fe8af2a05702d42178fc38b863f22704c8391c113eee00680091d1a39760058fba937b01e40ba8c790b5120fe05a842f0fe7170c348c78d1f9110be05a8c8318fe00442178b270b7a16a40be87f31a1a1e4430d807b0f260f1a217c14902ea04aa1efcea105a902d61ef80b50faa0de41bd834b085e018205ac6911df60f7c4de908720f220fc05a8e5d082e39a673488fc9cbb37ac2d3834f0d8d37a61bc9002937b3bec1ef883f016a3b2c5e685a300e623f403a834b0faa1e04746469187be20fc05a8c8320563af42cf89bd0d821fd4274800d084201d472e86970d221ce24dec295174201ca1efc83f016a26f477d90871bd21f543e7908907be1fc41e14de9a10e02d441f89bd1df642247e180091c8e13a480a90271bd13f0e84380b5107e26f477d9061078e422c20b80750f263f0a845cdeb0b4e04ac02d8f0ca0c3421c05a883f1df62ebc8304de99bd21b02844c59f0b4637ac80a9026a10f40cc41f50859e7e420e5b090818f122aba83fcac3060229a24decc83205641fc4de8d5b0b3d26f664189bd0b4d41fe14a86c0a0fb331c735507b979a4196832859ea0f300242708ebca0df2dd45668b6d1b1a2a4a753cadf1d4e29ea833d06716511fe63fc8b8316fe20045bd506b95be1c1c5714e8b957a3a2c54150459ef60b527a2c34315c920567a29045102a2c02833cb150a862cea820cb77162a2df459d8b6f08621bfc18f498997022dcc5888b3716d639ac2188cc71931006e00d89888a732c8458b8abb16062c7c530853916452eb65778aeb15ee394c57d4b8b95f239ac57b483f816a2e2c77d90411f6604a41a581210faa41942cf883f075a0ec45d68fc920ce3efe30d89e509d2136c20b841900c21e3c3d58e091ff21a8c79e8c498386401a5d6c6091f7d20fe5c59041016a3ecc09490650b3e178c1a587d502420d3c77d839120da2eb41e28e7100f60a1c039841708320184137883f1f921e3c3d58c490d4640860e190029893198434c8773038e13b471d8fff20de408459c8acd16262db45498a7303ae3122810d0210ffe25e483550778e1e1fa2837c7e312f223048108aff16722b343a08a72907f17fc3cd90570f2220fc3b9869e975b0eec5d68fbea0cf18047df506598f2101403a504197163bec82087d51f661f3c80a83df188a11a46f5859f0fe218c41e19067077d41065c58efb208241b41e3906520ee3f242ba906ea0ef3bec83683c700f6186c3c88fc8a0eb0b3c80150739bd6167a77bcef7155141c60048fc39f863a32833c07b20cd41be7d990150a4941b63c98fc8a0d71fa4834caf90e1e2bda833c79f0c35371e3c08add15ea2d945448b4d14d2371c6ec506580f631e42cf506396ea1c3c5b650418fe64102830c00d00123ef2406c80d1c021e0482fcb0915862d745ad8b2f0a7229a282ec78916c5416e56e877b15c9416619382d0a0af119c25a850ea0832e2c7d98175202a167c2578405208141560048014a05f15545964feb83ae2efa5c5cfeb205d0c1e1838acb05e22bf2183cb8b060d414e4018b52a09f2df45ac8819170126f60068009137a108a817cb27205e31cc1ef87d4a05f320c2cf8b27205e0efc3c98d0c9ce7) (q (ReplayFast.packedGroup 6 0x417c5af4f41815602cc7a050f3a07e1e3c63f903f0aea37f405580b3016a43b404e88d31e8237ac20f90b510d243cc25a85e30c021e4c73488d31d4a002c11f835106d6385c41b880c9e83106c75080611e8239a2894c36b2021449e57a86d515f140fe04e88d31f9131fe63f903ea24b0b5407e82cea07f40fc04e512396622a0c5778b33112a2af288bcb1f15022bb459088951575435e09386050b41135e26b800aa0572b2c57e839d1311085e36090d50e71027604e8217205642ee3d587ce997342dc81e446b9ec62d9210bc09d0f1e0274593846b042d27a603d89e888d71a5c6f5834f09761ec488f43f7a0c242ec64b846b13f21c3c7fe4217a22e027459380b51972400c6f5841f00ba12ec3518329042e447c28f87b70afa435c10883f71abe344c2d051218f022d3210bc4bb042e0b4428f911fa156149265cd003013a2c9c65c8521223b441c79b511b96da2d8c5bd8a9315fe2b34889c70712e5441e3d9911304d20b4265cc469164e14948868b27083602742348525016601840559117220e32e43c889e513da368a1b0c361170540968128aaca23315d48558dfca22f027459385751bfa2ac488b8deb21554176779905d0ff6409288bd003164e106c04e85751bfa02d40598061222e0c947bd883b07e2098c1675117813a2c9c2ba8dfd01662ac475984670f56385a85dc97921763314753878115860e8c81e435b959229e41ad8ab6a22b2ba45b78b7d152a2c0449c8acea2271ecc169511194ee333c54b510f8f0a2aca886d0ab1f6631e4885c0792029442653b8a9b19822a5a6fdc2fd1bf533c686a853319e10d865748b6f16fa2a545808361159d441e3c6809ca20b0c948014ee19dc22a62881cb5b22031e2455450ff8f022d6a87ec78115b943ee1f883f506620682817cadd0f0e2b526c3cd87160a40bc58b50f985aa0b3c19580b689eb2d545c78b3709ea269a87bcb5516222e045c78b3721c630d45fd8c36a1eb1c1c02a4cc183ae3302879c5ff0b3d43c66ec88ab0fbd42ee8378cc7217542c65a78adb21622bca877c76907ed42f685e8e0f0aa62c12876c5771d65439e3f190ad0e1e439a875cf7b21370c841674a05940a426c5704dad9b5a2ba2874cae513120e6457e50e795be0e6457b50e5873a2b42871c8451701438686887dea13732cc5714c97992e0154573909b15b514ce2498532a1bf08dc157826e82c3124c0b050dd87322b6c866c5ed15ad22ae4558afaa1870c5c167504d93da167a81ac4930c02167a810c5a30b4e183c63c4de589f210c46f28f1a9e8f2cc465b8a6a84af1d4412b874a9d17046c0304d3f828e34fa70ccad7157a2bbc1c98e8a93532ae461b8ac492272c7c58b8b1b1e362c0a44dd035153106ee44d81ba8e5b2bec1c98ac88c2f185c55d420da09a2a2204ecfc920560274106807910d231e42468deb0faa2fd423484670f9e1cb442186051c32168a396cfc9205608344348c831bd611a4622807918f212343ea8e2f0c22168c6be89130efe09063c48b60841b3f24815820d04821cb43ea87cf211218c46fe90ab091a26a24fed0c31f411cb61068fc92056108c641805d00be169c866812a848308347e4902b013a090434f872d0faa106c4d4ce2f2109026604c80328e5b40ac64189fd0b3d185e1c98aec848308347e4902b0e5a090484483eb8f361e5430d420d9f9240ac85c820d1a1a431c31887ce849b0ce44d4420d9f9240ac85c85e3013a02d43308f470d3e1a8423490c70846320c02e805f0b4e04ac76e800f049a43741f587cf0fee210c3d088130c2e071c3ef81cd12f2331410643eb8bba042c2f186090f3e40843e787d50fee210c1ac83eb052e204c0e681c721b61f7c4bc8977198a225c3288d0915bd43763f687ce9e8f3f2481590b90bc602743ca87d51f661f3c1ac810b0fee1e7440990db20b63d1c50250db958643663bd8acaa1af0c8416950d58d820a3c36350d395ba2ea456150d1a1a21c1c56489f515c5434656f89f51589429e11b90a700e527f663f84231906017402f85a713fa43360078f0ca14f078c0d95091837a06ca65cc59f092614948448cb91e7701dc39c4125824a01c2722cda300c109063968c7f0846320c02f86c710d209047864cd383860b3a4dec78115850d164de8fb3218a14920f7c4e318f1027605a81ef1f9240ac6508e45214e1a6c02e84af084242d42d390ab10d21f5460585e3021627f404e808906b2334c79d90910fee1b14113881320b6300c5068d9b068939160f78e4508d23f24815808918ee1f543ac90cd0836311471781510716097c79150cf95a20e7455a50cd99061b02865c23b0d8d26ce08d81251366018264bcb0115de325c57950ab8b3e43142d34e459bd61a9438e86c09973168c8448733013626ce6d1807088d72ccc5a890ad186907be7e4902b197207ba217c3a3157507be7e4902b217226cc23490c70846017c64185a700ba27f4007824d0d1a42ac34d846b016a07bc0f887a102ee182481087cf0eb210ba0f7d02b218e320c2d3842300ba27f404d800f02ee3b742f188130f3e186c03d81ef05da0bbc3e78c770faa1fdc7228359170a040c5728b5515fa29c46ec90c99b0628fa863cfb3188a43160bb9014a1871dec85b49b39f9240ac85c85e3215602d43308deb083e10842d3805d0faa302c08589fd1dba) (ReplayFast.packedGroup 6 0x2746864d19813a2c9a64bc7b10f563c9a5d0cc031b591d7671791248a372a0c5988ccf15790fde58d84f916050d3e75090f883e32a040eb8aba813b07c43c6809c816b070c169409d83e2000c0e587910b720d3c2e185c50cc202d404e8011080a105c2d4812b00f2085c89b40b5839612ec2e18f370a4202d43ae434f83e2000c0e584bb0f220d3c00886970d3237ac2dc85c31e6e14842e280b50cc216a428d875d025601e403b90570e7638247ff879307ed1d7640690028a3707c434b8deb000616a40e584bb0f221a64024834f0b72170c79b85210b8a146c2d580b50cc22e845de90d51efa1bf4390875d04be09740068edd02d634640818d3d20061e4c16b82ef192e371c3c08fdf208d325e69e8b5716722e0c2f68c96a28f1b5457a5145806e00cc29e51438f162a6a8a0c78b154944fe7f28c73213144f634b8424800731243c88002a2772dbc54a8b7716022b3c5748feb17aa330289cce0116f544863c48aa094871e1c5af459b899610c4521400380061e3462440039892072c2cd85c322321eac0015119994a2a7c3c38aa698e720bc639459b964e31243c7859a9a330fd43dc83ee8b3744840e58f372232105c68c866113da166c89bcff9226b1e043b38b5aa233072c2ce80b52231166e0e5859b17421b1411e809ca243072c2dc8b26a233386c04e4d198396312425d8697084a170c79b8521220e400a64bcc9712f225f44608cc51a0638648298d19217744845ab505395a629fc5858ab919822baa68cc5490996189468c8af69dfb20048294e7390322bea624cd0d03e33f0c0e5c1cb1ce642ec0f884050b3d2eb62be8eb2907f15d477e41f183e2072c20285331ce62c9c3d88344855b1804302800c83e339cc3c681f084132eb457c41f1855a072c20285a7024207c42998e73016a082420285a7024221a40068609164e105c20c80610f1e20fc3518ea1189142be3c08b08a0c30dac1928f58855b072c20288690c02003429980b51ce61e342d3812103e208265938417083201848308693055a17748578208a0c31e3c3514f5986a20a0c1f841f19ce63d645938e730f62072c2028533068a39cc0f88f5990561f3a0f8c1f1164d34f68308b8316b2205c58041f1839610142d381210832018473988690f1a07c405a87910c36400c75087ab06a2096c6f441f19ce620dc3e781cb1ce607c469e4f018f022bd269ec40522322c9a643c5430a8e297a0f8c1cb0c0a18040068e73080a169c09080b503e22c9c20c8061046a321c0cf90ed2005321e1b7835083e310142d381210c0a1804006883703e23c043d8863e8ed31f7c3878c8683e320dc3458699002615d420c87930c7e01840f887690eb634f277ecf590c6d39ce0e5840500223bf47e485a710d239ca646cabb191a298214ac29515b9439e87387dea0a33e4c5c08b7910122bf27c9d0511f2544be8978b8115fa202c5aa512fa25e20144018af2a25f2d6440e8b00a0cf10c42a1831e9e9f1f5420c8f4e9dfb072c7e488d320ce106477e512d8f0e2c92833c1cb080a169c0908fc90cb20182820c7e3190e32cc7a0503d95960e7457e502195ea30245614209846a08241374b9397260bec17f8a7c9bd3136c2748772990f2be46048ac68a6721a429990d5001926465528789169926268339040913f1ff45a88f2b190e2d3a0e5c1cb217640f23b3cb2f16122d9480d8f0516991d665b38b77161a2ccc5a881c708433c1426542bd8ff2180c79041cb8eb202740e582bd084212bc7a88fca8eb30af43ea8fca8843169c1a686c68397072c3fb87cf2079072e89781cb204226440d4809d057a02d43308de90bc6323c2d38869207a44b40fb869b08421f546058e2d069a1d643b391330016130c30488131e7e280c5248b7315fa2dac4c4839f07420e7444f8f6ca267078c14b512da07a02746f48c8f0b4e04840e582bd0d4a44b43ea4de9813a264415e80b51bd144be15e90030faa027405a82bd039626446f48c8f0b4e0484897869ea263071c3ef5021a0420af46509002a04302748108121024e26440e582bd016a1a7c6f4860f001608fc1a8912fa00644b61bc806108363bf26f4cde91fc5264604e82bd20f6323c75e89909fc7167c2d184af0242018232bcac7073a2be20e5c1cb013a02d481e86570faa34dc360837b095e018232cc3790fa9072e04e82bd1fc61a343478deb083e3ecc75e805f039626447e487d5069a1962895c8231f913f8e04e82bd016a3f8c7d9812702521e544a9912b0d2a42d48968fe12005348665987011a4144b60f386010016135c11f82110cae0a5a895cfb302421a9c20d80611bd308e46f483509fc7027415e84230842320c02f86951d7a21a42cf81cb0f2a254c7f184d789ae07b400550f3847206ca555c78915553fee5b78b691abe3fea823cb6f152a2c5459d8acf16020f3453a503f96d21fec5b7420984120a5a81ec2bd20053d067968ac89abf2bdc1ce8ac49a33063c5354c7f848a0d5a15ec09d016a31fc15e84bb0a423cdc406cea11a320f7a15ed03f0f6240fc3c78c7f0a4a02ac879809d207e234c05a8f41216a1e343c889e5207e027463f88d321e63acc05a85251e8242d42f18deb0f1a3a9440680b31abe107c02f88690c3601ec27482bc9a2b2b0c57a839d20790af634c87ab0f66411c68a82bc901b1e4c3c8880ca0bf))))) (q (q (q (ReplayFast.packedGroup 6 0x1f543658d01068a25e44bb897b198a306c49d871f177e1ea4359874d060209c40d58251054e008c0f0434596ba170c68b8e6b0bc642e47ef4003884a343404e869f1f92170c5b08f3f22ea29a48a68b5b16be1a842b98dfd1b8e156c41a83450156000c25e84171f662bd44a986f708c20c3c11c8b2f1d5a154c1c8866a884b3f2468685c3013a1a840fb869f0cc2162c3bd878916d62de455787071e1e2d547ba8b730d9a453442183c907021f54680916b12f225dc4bd8cc512761c7c2128eab17c21b743a6874b098a0ffc1388251054e12064658480a2d72dcc2e18d171cd6178c87190b98722167c6f08bdd1d5a42e28a6c5c30fa61f3c1bb8e2f097a12cc813d0ab0a513dd62e18f0910860e043ea8bb10dda409a787c77b1a1a027434f8fc90b861e24557917514e22dac35085731bfa371c0598003097a453471786f716e63ecc1a290cd038645ac2308afd1eea39ac59b8acb0b0325e446087408ab745341c1805b0b023c3c57a902714d242dc187855b1639232e46588b6a31f238c735518d976217245e187d2a3173b0428984dd0d81462611e8ec683630a2c0d881f4a30f089c5f051858af6148a6a0c4e30e711a960908d410d494586190838119a62f12866c83519513f1686690b09e1f16f402e916700b63f143528f77051a091430086051e1d45362de8bb1084645343ea45818b020c9c056819b1a8545362de8f091c5e1f2428391609e173c2c7844461a292371c230914d0f3e03628c1c1c300c146064c39170a2e745d40588b9b22e63cda8bfcef91e6d45f67d391751f6240428bdcc011d5143d65bd8aff21ea2b9a2adc55b0cd545e62dd85070c69027604e8812a2ef319c3e751758af63aca8b9cf25000543a63738ea4a18307140d78844a0571f4c3af87d4a0370a341a94e13918e0b923b2c23506a1027604e87f706df34347e481e38b86320404487cf187e319c0a38fb30a5106e60068e1281fb0dbc1d683f481eb0c840e1821a813b19840dc869b1f921d9404e8b6b16222dcc3878d0d0b8603d42f18d1712f233142658b3703c603f429d90c683c7170c74a875f084603f629d852281eb3f246868c0b0b861d9404e8b7316d606e434d86610b46167c1e0810b1bd61d7c3ea835901ea2b94874901b12ee225c3cf90c081eb170c2d1852901361f54291859f11a6049c1bc8f51069635f470d84850ad603d407e89451b8240ac0f182eca0372b94387805522e902763b28fc903721a6c330809d0bc61dec5ad8b0916ba345c4bc8cc51836406c5c285ff0b86302c5a68af50aba1ea479f830f225b3eb4534409d8eca3f2404e877b1fa644b456e8b851816168c57a90b70782042c02a875f12ee1f5444b8359068544b674a875f11a63cfa3b2cfc922e62d8489690810dca108c8b38f090eca4582896c5c3225945d663b8afca2e73f243728423013a1f3c3b2916122e545961b79164a2d7017c1b981c321d6430c81e45098dd2142237cc4bd0df13be61b98cd29d4b123475248b982a60182422c6a5091a1b1a352cef900c114261b982b7047a070c13741b98a122d840dc875f1f921bc43778bc50f122abc163ce2f0fa506e62848a9116d61a942118fc922d62dcc38781b915ca0b1c3ef897f10b234342e18c0b0faa148c57e8dc706b215ec5aa8a71061628fa163cd0d0b86371c6f090e2837314245b5916b16e61c3c7e4842315222d843528d0d0b86302c4698dc71bc22abc42281b906121f7c45c82c68c4f240c313516b9f92108c2848b610d4a45ac68685c322ce420238ac715086a193a8afc3b7076a3702313cba509fa061c3134509a2be14243728fc88a131a948af8d0d0a123f242e19173a2ce3cfa8b8cf371eed409e79b90570166409a8b7cea122c91426373848d0a12106c2e084c09b8700246e1516d898e193a8b5c6e5091a14242e384c0a2d314242604fc5a2ca34dc7e251679c5e1f528b2c35306a204848b241d583aa1c5c3285165847a01828b1c02f005a194a8b0c48d0981371e2b98dc6944b0974512515f9e7e1a947cb8d0d0ef631dc70385c31ee23f4c5448af5169a1d7c18684230faa234c5cd835915ba29a486480549c0f16f44188e06858f170c29487d501420b1a8aec8310fad050e0b58143033d456e294857b1af94566186830f14a9455e56f870f15c145560558528a2a72dc45a88d8b0e95363e5648a791b1e2ada8a8cae317522b228a7c93f12f545362ff856d0a792e6e2bd8b9a81a30344019514b8a7e15145cd89c69b9f21846e750578166415a8a4c5b921d93d063f187df1e821c1c6af4f7f86da3dfa89fc93b0d6140f681e8b80a27b3cdc2d15137962610c459c511786f22f12047c1d7011e36321abc357052e049c00550b3892a102436084e7042d415e79b85289c37168c2cf8121091201822f0c129179a386c1a985a91e6e16fc0aa84b10bc1348e1b68d2321e537060048dc09e4f002c00680091f1e153c48b45bf8b7616fa704c4930e421b026e3c5b90a453466291852901621622639c2691e6d31261a98355051a0922212cb6b19322dca211c0030f1e31220e5c00d024e16a204ec5c31a19000e6e3878d1a32371c6398003013a072c25d842508461a7489e8c830b5216f42e480110cc244fc704812b00f2085c3c98cb90f0e445c5944cb999722d92704c1cb1b8e34648598bc49b8f) (ReplayFast.packedGroup 6 0x35fe6c18c34990711345334c6b983e1132558c8370afe1efc5588a1c910f20ec2c18d7e889b0be44434361902a0d82203cc8308da101c26f844c956320dc2868c6b0c6a03fc718847508062ac250ec8370a1a18f431a814f0b7e067c03c8077143a470e3bb87750dd21cea8e0c66d1611300e04d8145016d22565a68b59150e2bcc5a88895158127063c38ac286ff0dfc4e040b58cea2a22035c06b016a300c60e85c30f6e14942d18523028a108c5d8910ca37f1e2457a516180121e2c4b54c0380d61e346014fc58b8e2f14717826b0fa11d660a385a28a37071c84c87590a3625e48208d071f89454665485bd17ea2f642cf4f0596062c5c58d8f051e1d3f363c48aa49807300c88c4dfb96522c6c4058aec980702d40358661232e45447e68c030d3a37ec8de8421a14246e48b084209807300c8decb1f23771e1c5ad5197905a16f465487cf1c5e12cc8cb44218ece42642105161905e458462051b9a3723c2c6d287f7105a361c2108b0916ca3f7c2288b2e88433d8c383917915ae2b4c2108adaa2f31c1c8bc8d06a37342847e751b7905a16f41e0519f8bda10428bcc979198a1e1c7874fcd80d602d48508b5f00d602d48508fcc980701ac05a90a10d46467c8a88fcf236a45e484c8791180545e6416857f195245e471751b5a14220bc8d8c3251ab10236366808ca34f2bd48d1c78715d9467e03580b5214237ec7858da50fee20b47e787931807300c5748add14f62ad48898ad09807467c3308c0323462a043c38a88a34746043c38b2922262aea8cfcb4d16b22a1c560911315e546065b28fdf1586075c17b8cca98072c045778ab714fa22ac60185ed214f075c78c50a19056313c5e28f64816b222c05a90029e772dec3838b8299732d7c3838b64907f01e479d4737897e1bea28dccc50e6e146a05ac06b0f1a01ac65c869d164e20fc33080b50de6108c88e87910ece1e047fc40b580d60ca434e883f016a37ac85a84230b3e106437d85211e4902d6035869d0f220ca441f8345230202d473481bf201e1ec429185c11e6e3dec74f90a7219642841c640b5a2aa02ac05a8f36a30326348d3844a997301ac3c68b2700d620fc351857922a219848c086f308460d1488e8b9b0a463f942e08f3719720c947bd87ab059e098c1f883f902de0682869d0d316c932e67ff8cb90f02446a8c5c1c70dfe2dda8c0c83f0d4601ac8c0842308361bec13587b31d3d460641f8dfb00d61a8c2bc911d1736148c29380450b823cdc05587b323020b3c74f825f231642cc363846f092611328c0c26b038242cc73451518f2601aa88ec5b920ab15d4291503b801641525b8cb71151e2b2481d915081bb037404f50a9998a132c58b4dfb8f2201aa4a9c00912a520fe445806b0f1a3ffc03586990d2e44745898b27107e1e445ab8b390862400c549879321522b340b68dfb14e50426058832b0afa042288ec06b0d2e2c9c3c8883f0d321e045848add15122d34597843120061e4c8548ac314d20e8c6fd50ef8f122a62854c0b10afa44747594e1399d6031417e8e13121d422641b86970d320124198819d0b06041c31e8eb702f243ba62cc43118b12ff62188549063d20fe2dc8bfd0aea20fc8c08524885f10bc56a4e73961a1c3c58a4ce99fa62d924a0cb210e1e2ca2445cb5b0f022db239bc8c1198a132c829406b80d61fdc7e48d0d08b3170c1e0436f903620745a942719ce62bca035c36f04e21cdc03542719f9201ac00182712361049676581250b4501ae001806b21123f22035c00306de1164572866116f2467c57e8fc9234646d45aa8b6116e61b345b586ff1492280c4dc90a90b46167c0858479140224f44a0893b11823314445894d0e961d3427887970f322cdc5658ce908660d0c1e7806aa36b2bf41c991b38f322b2a8d8c4592105467e7e4919f1a1911660018fc9234611628d7cae314f632d456851ad96d246ae57d8ac919822a3a8d4cb33179229b28adc5c322554226413891b1a191cde39b90a92112343222cc36f0d3e1a848ad8fc900061984686877b1e7e170c8ba8add14d246a43cb879913aa3dcc57a8b2f15861ea4062839308b146a641383211ab1469e03c8011091e04ac2d451a5828e01828adcfc922b6000a8d1c5bd104a0f028adcd0d1e7e467c138c7eb1e1508ce8ad852282b70f541eb827102b608ca8d0c1c32185467e2e185a321123b2c2cf811b091a2ec44d9473780f201dc39b49b7892626da8cec43317ad0e365e0825f0719466e0b78179020d421e19090869f7312347dc5199856a0fba844d0892255465e25f859ea0af415c5b551958862464e6608bd51e0546461de85e100e146060b59014a2d707c416f8abaa257168c80a8528a173124c8c04e099a72382282bccc11595254e005800d11f9156e57a8b4d165e2b0c2ad8a6886df254c1b74f7596b630dc5974f0f963e2c5c2658b0292a744ac00148cb95122bd46608ac28ab7063c07345339d723a32230c3bb1ad601ca212c4950a650d1602d905683c302b482c40d381a600ca001c003102502765e9871f0e161944139874c8007027400181e116be20045b041e180061fdc7e4809d0ef62de4404880715fa2d542de8c412101008e66b891a80073f2404e86a103ee1a7c3308d0d0b8610945af8b5b16c21c1c79f9175229a29a400189d51eea210c5ae83c90702)) (q (ReplayFast.packedGroup 6 0x394c3368cf2a2130a7c3a64e5d805e00ac0168e3498331f3c88b87d08c233a341de861088c311840948c188c23049c63f80770c2246440e5c49503951186398824308c212543644ca58fc61f7c1c886fd1ad5320e004800d1cb926f64de8acc98fb160c75b4a29945240ba54fc2f7182d290e41b857f0a1a1efc74d8eb0945344641e086030bc62c9c85085bd105a1f4c78483591c5e2f6423581c70f262e843f48977112e0d0c08585a693870894110828503e910862108d0c90b7063c17c844d10b6039a210c421131f44643accb271b4a46d2210d1bd205e1e4c6528a29153e1e3484c83c10bc62c9c3ac8aa116762bbc59a8abd1e8225e44608cc1150631f44e1910908411d663ac8a29153e1e348c04759994a0f045148a9f0f1a1d6459390991486263c210866d19062c524c7d109131e47623accba12132178c5598aa5153636dc5568a9718b215040b38a9d14ae44243ac51bb94d22b0c854ccb7197e113254fc3c10f1a473c3c98d3d0bc62a7c85491090f062e0c57f8acd152628346648cc0a1532e8469e878316722d5c5c18c5916252a7e7e8878316722e0c57f8acd02ce29ca514c3c1194a2a7c3c68d2f21422c743c98aed16520e6459185e31bf628a46ec897921522c0c4e1910903e124be3318d0b125e333a8dcc32f236f1a743df519f823e055a8cec69923890cd63df87930669388e2bf8e22a32f15fc2868169231701147585179997e3512666c775199a1dba8b5c7851d19454687e8ae6a21b0cc42c28e7ca17b002400690bca2131614021869d1ade186c0bd81711a3d431e004800d0016245a85ec00b12d5322e33186ff0d9a322a84fc6ff164142268ea8b3aa0c312e4289403d903e00f281bc7d9206d3d0e0078f4287cf20b41f34f478b863d1a7f5c66709953eae3378fea9dff0c9c7d54eaf8e7a3bfa1bac3751d5d313e4188c4f19b23d9201ec01900791a963528060a0831f64820401f810a007a62cc54918b13d0e7a1813087cf15d41f34db9886a36e2119c5c304650276331809c9f2b4224443408f8606023a7acc3ad1eb13d1e863836e90e31af44384ee590723b92798c05f1e613cd61d6906083ab19a40ea480d80be2032789c5212219103e33c840e9dc716b47714ca38676328a782c543186d1186398846081eb0ad407a4eff8c96462a76fc5491e692e8619d8ba086df170c291427186de09c2183c2c5060d3b6e18a8c689d2f1e8c85e444989ca1122737c07b1dfd12962528e6e883b148420e47f58fea3e526e4c26d1d2d1d764268849174a1d744234d7b865a37225dec5ef030e18923aec70b03b6194228dc1df0ca1101e2f68d1687832c9c8db8791237a474459383c10f1a1d7420391190f26369484c851b177a320c33691b899072c2476d9178977b2b5456d8ad715a6467c56e451b9b0e146c5b44407878247443c68b2700d644647858c830656101c5e287cb0f8e0b4416780a504ba07045de86c300e6427a641cb2707821d743c68da523a21e8c7e88fcf0f26270c56f8adb15ae2b4452d8ab50e0e17b468d8f1293873f4484c8ba1131e40dc7fe8ac512f231547a3498f8e0e3f44683897911823c147fd87071a0e25f4681897918aa23044c78a5d22a22ada4c7c8c11906315466288c10e0e17b44e18d7b0a5e263c21a8edf089a27023aec78d08d50f063c887930781146e5a98ae3166a2bec587839918b10f068de806b164e47443c683c1105e20b4884911908d63f3c3ae851b080f16142cf8ec1080d44ee89d8b6ea2a3113406289c315e544263c88793164e0f04416878d105e1fdc8e8846b038e4424683897911823c143c38af5158629a42268b2ea2133f4456d8ad715c6296c55a8ae10bda346c39a50399e8e2b12782cb1715da29842268aba931712cc37b475d964e0f04416882f0fee47443c6806b178a1f2c88c875d0f261e44817832b08d63f3c0e38d0712f233144c591bb065611ac7e781c71a0e25e4662898b059e070c8c0451b8a36198c8e0451b8842146a4c5cb1f163a3c1481c8c390386010c4c5475d87822c9c8e8878d0f221d727edc7871699226e3c38a688ebb16ac416882f0fee1e8c235879323a6071c7e8875d11363f6c7fdc787165d3f6e683897d1a0625e46628c5511823f6c5798c8399062b027edc5ed1386269c6bd86250a5e263c2788edf031e32dc55b4edf94d629645348663233a194244dcfd116362c5c5768a61164217b44c187348ebb2d4c57d8a6f07ca260c02a475991362e84683897912fe230442c8fdb0eb21e2c884475995da2a7c76f916a87832c9c3ac879307811d662de919719521f3c13691510eb20e2a1e0c75d07822c9a3aecb270b8e01ac7fd911906563f143ae87bea3b31e1c5b24f05963e2ca44a08b1d1db63c127fdcb270b8e47443c691191f8a38bc80391b50f223fea5b8cb7d16d2071c5b84ffba3ae3fec8c0c78715ea2a248c08b5ea2772d94331913aa3af40e45944d478eee351c28751d595de202c59651d395aa2b6c56b8ad115d2296c7218ab4a3a32c9c8e7d0a12231223644681169a3b347458b51cd96361ff459451cba39619d43368a8ea3972c3c3378a7e9c272c7c58b8b2914c22aec2178b03150207c42188e12a1531c1c33690a89ddb161477651c98b0647128e3c58306561efa8e2c3330f7d00f65d182a300792fce86a8bf30d8d) (q (ReplayFast.packedGroup 6 0xe3e57a838f16991dd638085be8c7708e41aa462f8e021b342dfc6b1229e1f822ddc82f19ad16763c7833487c336bc5ac43c1873a21121c7cb2f16ca2b0c2f68c571e210d2e3c38952866b02a40e586030c760f02157c69d0666354a147ce731615086641b86992391072e3c880b98152086405480b903960a3c8868697232e1804772428f8152072c41d80b90afe46e41478d5706d60c9479a82bf07f20b44512819d18060d52147c0a9039620ec6a683e0851b20ec2bf91b9110e462a10ac92714e5072e05480b90afe0a3441b86970a1a1efc3c982150396290c8e38601143908561a5860502de18f20e5c1cb015202e42bf828d0d2e20dc3df888f0a1a2ac430086051d620cd434b8215055e1dd43bb828f1c6e0e3c1a841cb815202e41468697106e1e4c28681cb156218141a5ce7106960f120e5c0a9017215fc1468697106e1efc447850d03962ac43008eb10b7e0cd619a80ff1c4616ec2ce8e9c8b7f1a5c10a82af0e461dd2146c0a92232263c3c9862f051a16fc40a85e18bc21e044f245bf905a16f41a7c3770fa50a3605489890b7e0a3475086fb00b646241a7428d8b76123486b8e71078a0a34364462f931e44643178377164d27763378cb48bc320545b68b8316f62bfc5498acd16ea17846638faa8b7f40cc85183c50b7e18147bb498fa23202a405c857f0d3a0ca481887be92e31224260491d956e2024564490d8a0e385a0e5c605039502e605480b9043102d663780b516111e0e5978b0916b62b0c8de8a888d0f2aac5ae40b9817202a44478b268c5f0d4c1a881210252289487c40b5816a2d6a1a7c26b069d177657a87ff1a2914e66b08657073a451a047ca191b86352c0068d9f04ee023c48e43579b6a2aca1a5c2870ee908fe5e6823f046a386c03942af9d1a1e0c85e40b9815202e410cc98f145103f63c08ae6817302a460c86010c0a02e441d82190c5e16ec2de85bf1f760abc07e4219815202e441d8cd7164d083e198819d18f902e605480b90b7a2c9a05ccb271832178c65489710bba1e4c05486010896181441687d30f9e0dec1bb8f5109663af44ee80b90a72160c6ba85a706960d34107868723ae071c4868c5d18fe150c7fb83cb10122bda107c3330f7e041410c820f06ae00c2486c5dd121a002c5ed833322661efc10c81048a7314e43c3905e995302a44c48b2698ff2cd44048aee98bb2c3c4048aea931320b45e2497196de2c545be866d131125a62598060924f1e045344917838e1f82486c91d122e0054486897112d2249c4b084310cda3ed260cc0a90c7718ec59345e1838e31721e6cb3916da2c4c5398a93079a2b320e5c1cb024e178463f8070839701dc03c81ca8c7720b42de8ca91832335c1bd8f5109722f6431d863521ae160c0cf50a796da2e0c5498acd1e7605b4853502996da2a4c56681d720511c964d689f314761c92868c1e90445430656d8af315823304543509d95ce2bfc5498cc11599406e80d83549307260c3f141c98392270a3b4c7691abe1f8a83ec6290e920f6a809c47508e612d42895007a35a2b8a7fdcad114f62b744b98ab49f8b0b844dd90e4941b434450690cf0fcd3ee651e82c08d0f472c5b48a8b0d0e2c2a7dac39d19313b660e388b912f225ec662871f1db22bdc7da8b669dd31b2c3e48ee8993341f464c4fb596d22a2c77dc6cd1a150bc617882f714ed3b463c48a969d8f2b0c56386cd15913afe1e283509aab24ec38f86b122a534163148c311a2d22e645c8d5f1172345c32b4c2595ee29f48098af881531e44054438f84da0e3a5e2d18d1831211661287e08eb3355451240a9a2321d64054473796ca32e44c044219ff62c5a054d1190e6e02a43d1842122322114593837710421f443e98d01178a3f141308ec721f12116593884522321e8c2108377201e1e4c84c80a91a0921164228b269a772d345a98b51011a2a1a422c7a3084244641bb80a9108a04a47638c491a6a09748e887d0908b446484c80a9108a1e4c682d1d717b71e1c4f2cb5b16be2d94544866f1a2922e60e387e6908b1e8c2108377200e070c5e291c11892234c25e84b3024e167c68289e48d4b09143528fb50e42002c093835521d23a82054d11901521cde8508b268d4b1c8c1218fb486932c040c78a74815344640548349164d16a6194869d05810d264108f0a82c30ddc35291891a6e01cc0388ed081531e8c210911901522c9c122800f06ee3ab4807835502422ec487c90a3218102a63d1842122321e4c8e7834902c20b3c16a832b18060d541a9823d04860f1475f807900e23bec39c80a91f7201820b0cea106e6123475f8e6902521cdc2d48161042d0d263d1842106920714512826b04d2428c1a843498f46108419481c31d7e39a40948737108a0d240b0861b042e34ec2468ea08e6f1bec39b8bda869304a47bb85e10b520d2424688b905a13afe24a8ebf0df61cdc25e8ecb10d23416682861a9d7f125467890b321aa427475f51cf86ee3c2c8e791d18f5e0b3a8e7d1cf038a09ac8518d36a39f070c352cbc511a61bac35251c599e62baa8e0cea100c2048462451bd88623c0a694c32b1a51373e6308dcf00ad46d627c91b49e2317b478851b597d21d42219c4330c9d46460e6918180ee0b024f8c43113e13e267c480ea92671d3449983dca22f031c000418b83161892679c6ff09f2) (ReplayFast.packedGroup 6 0x29e617d8af48bdf17bc72c4a2985f62e424d7cdd5236925461ae884c8ce319c4585867d16b5246e52a90a914f1216e6b68af48fdb3b445614603a37e2a6a01ac78d0069115e27c842d1922428c31443f7a0622b6a1fac3f7164508fe3e98dff0f9d00d601a8d0c84172d3c58d8b071e0a2cb2092c3f501f20fc201ac78d21aa180c10584570f1a08fc20d8fc30fda00d47e4800f0b86049442d40358f1a115c11f87ed1f86106c20b820b1f92115c3c685c3229e459c7179175176200d4059879905aa0b440df833890b702ac22b85c30c1e459c7178951034a467c5d847ed9f86082c3c68fc90fda3c2a3f9c8cb16b519fe33f8a8e8d233a2c89e460b94522a9a095c0610cb204aa230cdc91e5d08fe3f9823e857b193c5b6423f857a082c22b878d175e3b2c2cf85a3091a08fc8ba834522aa148c6f0852900c214fc05084610c1644ac0388795038208ec3cc901721d60ec43bd885a8c17082c3c681270cb241c2230c07708c204aa11fc2bd047e115a15ec6910c16082c22b878d0b860dbc73d853f0af60af4855848d12360d145d891669237028430787991e7e216e5aa8ae515fa2b2c59b885b14e10af63f68bc48417115c3c6820b0fee08cc15e8f210b7215cc2cf86350a0631e46e3420b8416180e30190b88417115c3c6820b1f86246c5c6841b16c226bc7e34b8d8f321e3448d820b17ca3f0c5728acb1f921e3422b8b9b14e22d542e1914f1bc239ec57e8b372296028442d491b8f1a115c48d820b1f86106c7e489af9e26170c6f2488396ea2dec5008b6c876331f457a42c3865a353a11fd1851365082e7e18be50f1a082c11f8fc908ae106c750878d16aa170c8a788d322ea3f8c57e826104d63a7c53887991c8a0d441778797159602841c88b37138e039c6718882847f1e341058fc317ca3f243c68457173629c45aa85c3229e0ddc4698de11cf61e642cf8afd1316098459b914b01422b2c17c80e706a2220c1c88ce284173f0c5f284571236105c20d8b8d0de6082c79b852106e60f7c09481c1135d082e22b841b1d4241ec7f1823f047207041a8826f1d460ec410582c2971b3f0c22b891b08363a845f2878d0b86453c46991751fc609ac3cc8e45171a1e5c3ca80a1138e2e24308476587761d9248dc91b1f2d082e1059090847f08fc742491b8f1a2f947e187951712115c5cd85c3229e378473d87991ee6452c48d4fc38f1a4212073c18f05f2039a6f2d1671877391437b4185830a35a25f2cbe50f1a30ec7e44be58f1a379484144a587fa2f9425242338b8645343e787d3046609b437b4e45a2ce38bc7974de58d2230ec79f4c9f887e1022514cac3052a28a261dc7ed2299246e05086118f522594444877b0ab508ce20d84b30466169a22bc78d0c22115c85e46118f1a3f0c3c6861116c2115c48d8ecb0f2e42d468c908094a7263c8b846118c22115c85c4731962630ec59c472f95a62b747f58ad68c231e5c308845712361e345298f968c231de4308878d0e623f2a308c457123645c4230872f0cb21842529c5c31d9642d468c49b38b4635f429447eb965a3fac5a6473188ae246c2e184590b463b2c2cf8731091a046c5d887eb136519662e186ed0cb11cc62e1915b1d9642d2307c8271af1115e3c690d50f1a182c3018b8f0f2a183c22585e31236294c5888c9f16aa2dac59b8b7908c21cc4218866d09f22fac22b840b1bca3f2c4da8d189bcb170c73d836f131a42ac2c4848d014e02bc0398bb11c89294e3c6860b0c062e3c2f18795228e37942d5877914a5451e2e18de58c061e343058b8f0f2a178c79f8d1908162e248a3877b16be2c245a68de5165d451e3bd8b5aa0bf070c10f491b9236417c3fb84590d21417e48d905f217342e434850e9856e070c112505f8f1a3f0c3cb891b0b3e37ac3c6914720be43a2338c6650ce22c228a3c7970f1a246c2cf87951bd6451a1a6c34d17ba1f528a7c82708b143a668c8fcaa147061c5f442d781620b5a48dd0a31235294e5b68b39162610c4529491b8f1a3f0c874878d1f92246c3f691338f9e1f4c8a68dff9a0237fa48dc827123543a63c68fc30f1a1e5430586030fda44cc68c8fc9211b335c1388f3f21d109c6138908ca28f451c874cb7316f22d8436690e8a28f346479f51339f9238b671687d2a1d32c4459b8b7316aa2de46798b6aa1cb1a0c58450d78cf22d8286ad05f1f9142f67e490b9904a11626aac95d1aaa258a851c69120bf208c0f15031958232ec5794a5396f62d5c59c8b1319ce294c4914ff781560dca7dac9530ef63702788cb7316c21b545bf4f018cfa19fc53f4ee597322bf2739c329200538de0c683d686e70f7c1b9825d06a936d65798af515d619e46494daf831e29a26bacd4d1d6d354e71290128e5f183c39790b89a9b068c0a5814f0a49351654e87891611336e053852698d73c0457f419198d60642654c34520051b266f586c8991b0ca477c4bdb95f62f6c57c4c7f8f12254a1b2c2e1183e0d9263ecb4d14d22b0c56e885b165d31be57b8a5d15de2bac53e8a39156d3176715836e9833170c8a687d31c56336c2944bdb95ee2bcc8e28aee81d3028407449f18a9a19bc4f84a398862075c17e80c514723c0a558cae70f0a2a621a5c34b21792aae5ec8ebc94872a9c514cb2f158635145344a1d991a2c5a4c7c23d0dd21b0a4c4cda916c9)))) (q (q (ReplayFast.packedGroup 6 0x6ac12883ff0b1e21344338d6911de000421b809318f90bae5a98b4f19f22d62161cb1d167e16b45a642b58c0e3e0a159ce391d6606666e48f6e82f338ec05887cb1c5e049620d852a8133262486940338eea00cc021832d020a02c404c8b2681af1e0459f40cf8c2a00d430d4099819e00cc021832d020a029405880d7013223441618193087600341598125185e0abc686412580860cb40198105014a02c406b809911a20b0c0c9843b001a0acc1c08125105e3432067c043065a00cc08280a50162035c04c88d1070231b40bc806103860ad40678d7a82f31054239846f0d3613fc83084b70fa903be25f85da81af0cb405681991a8503565bc8b6b177e2dca019c775006602c429391750976421a019c033019f1a746864099837e0e047ee4033819e1dd4021803300f2035c0c988f50132004c72040998eea0cb401981931a8602b447a80d7019e035402180791d62270c0e182cd00c212dc25c8fe680670fb40678775065a010c05880a5015a03bc019809902f211cc21d843d1c22037c15990d08067004c0df8c63001600cc2208dcc82f3026420a8f7b00c20ad417540cf8eea0cb4021869503d6033c70884430ece02943ce879b01bd033e34a832d00863b9c3ba80cf02f2064c0388d43087e02b423a8473096a3dec8cc806083d707ac15982228eeb16142bd8d0c85d71dd411183ef05d607d23bac07b00ee0acc1118c2f07dd1d9e19680431a8611d42398199096a3dec7d48060806700cc06f81bf03ca08821f6c767065a0b441f68c691a563f223b3ceed11ea343214ec29d072a37c232bc4dd09d218f2302c345016601747158e2f0f760b422e8c3251acd16de3c78791208d153e17b81d71142333a26fc381105e1f42252c82d0fa21f3c240c5d11c5d11661688ea3016609ac03042f58c3e14b45a58b2b0b6233fa09fcc810eaa1f52001c0031f91008e252888280073c841198003027e2e52001c5c30b3e11642d1854f00463b0423c80350a7e0dbc6228c791bd612bc7898fe309be36cc13586cb1efe0e441f18ea31afa204c3ba8b510a962ccc3cd853d000603c423a413f827e1dec5ae413f890208cc22c85c30b46167c2a780230ef604fc5c48b8d0f363f7c659897918aa271209fc5c30b3e1dec01185a3027e16dc7ef82f50ace37843cd8c45095e105c7898b5b028a026c6d98061228a19ac13583911a4516de38080230b86167c23c8deb06de1dec7ef8b090ad626cc53483810602257c3ea86cb1aa904fe38085190b1632cc4bc897b12fa306c38f8d030ef61ea46fb89ad169a0bd409f8b088a9f00d442186051bd60dbc2bb85651ee6153c5878a6f16fa2bec5648b5f166a19f44af895b176a1d022a7cdeb06de15dc7b9853f08f200d45c687a912ba24ec2a78acf158e3b1c802454f9bd60dbc29f85771ee61ea44ad8bb50aca11e401a854f16ee195c2db46058b8600d42b98dc7188a31e42578f13028a01e403d8f51069a3afa2dbcdeb06de15dc8d4454f8a9e256c5ff895d1276120438087e11d560e7457a454f8ef629e43d44481806a3e82119c03504661fe42408b8116f2201c4048b550c0a2bf2240c03504661fe47c9860502bf3bf4827415d82be0574170413f8aba13e4673874b0c5204fc36886d30b6d08ce119854f16fe1204302c0231a1912065b980351702178c56583c90b162d5424086051a1912065bc870116c232cc4bb893b17c23aac4bd871f12f233143668b8916d6348436e874b013a25d47d58251054e13c41ff84808c0b2d845b9803517022de42f18cb30b8625e462a8acb0ece18145c6476796aa1c04659897b0e3e25e462a86cd15961d2c27c8b110c0b1e24557917514e21e6c59b8899196d153e7e48e4b0c0a343479085c31712178c01a854f0ef62d745618cb312f2315460d87671e7e3eb44ea8a6906021ea23b3cb5b158627143b34e4b846616f441a8c411e7d008e41a85bd004518166868f210b86178c01a8605171a19dc5b28b5d158632cc4bc8c550f3627162ab8b2f1e7e32dc3de42f595860c0417a87bda2ea29a2302d0db0bc608cc2a787bd0b8618141808f3f0ef644b2302c7bd0b8600d479f877b1f5a26244ea86048f7b2e542e180350f7a0c043bd8f3f13122d345348381225245d43ea8add16121b2c72548998a7e271c75989c48f7b00d43bd89890aae18163de8ea88a9f00d440942338a9e3f2401a82330bfe1e82119cd0d006a210c2e18605229a08cc3e98e2d1ea20dbc73d8bd91e2a42342b58d7c88bb00e422e454f9a1a153c7e48605806a3d1c3028631108518162e191328a9f3f647e18fc90b72153c8a68e2d0fa60dbc73d8f510aee2f6444c454f8c0a18042ff85b90bc600d43168631191e3ecc6fe8ebd1026436c7e38b8d208225e44608c1b1faa3f2c5b08af516120bec2a787a89f971dec3c48afd155e1d048a48a709f8f105c20d8f510e661f54130826b06a2135c8524fc39f9200d4421914d21093cbe17c8a709e431dec5af4ecb801a40ea745ca7d06222972742c953001200340058e5991a21152702d09321f137fe8608b4e9bcb193c58f4dd5835a07d26b6c25d0491353e15186d30e9931f60638096852b0a545614be5831e297a33fcbc516f219fc5af4bc593b238145484baf971a2de45af867d161d2e365c690d716212e4656d8ac107262bca5c6c67721c9) (ReplayFast.packedGroup 6 0x4ae36587d4811f1bfc4ee4081904a267424087d0806f075c4b18bd30ce61942018c5f502ca14bc1ff8482802f096c10f401580123ed2006cbb10fa9002e40c8c4a80130f9c005800d0012005c01b801510121fec6a58e8512b1005e3c7800d0016002447e80170372320c4ac882d18fe28643c982770f1a382c1a58d4b006e00540188a3d1b3e04ac383897311f60ca42d490c701020acc047447583ae211222ac8b50bea36121a5c00b0012003472588fc811f367c70587911f1e002c004800d006e0054047808108a2239460c8e688103367c3c88f8f001600240068037002a023c040412b8f223e3c005800d0012005c0dc85750afe431c01b8015011e367c040c33508a2261200bc78d001600240068037002a382c3c78d9f0e0e0024005800d006e1e3c6cf8015139a1e447c78e0b0bda1f7c4bc8cc50f223e3c21985ed00160024006808f0102005c3ef8db912f23154298865117ae1e4c4b040378f22002c0068009006e00c433b90c701f206e434b86391a961e4c13b8f8f019e11d42bc878d08e6382c1e2841b069623946a684550256419222ac00d001600240188e110a423a042c08910825700242d18525028a4054095916f0a650d2e006800b001211d433b90c7006200dc47e80f9037218e46a5878d1c163e3c1a5879304ee21544bc8c550882115448844758f2609dc7c7800b001a002401b80310cee431c07c86391a9606e44b584750b0a244472183e688eb002c0068009006e00c433b90c70d2e37321a5c677218e1a5c005800d001200dc0188a3d11a2239c7c7834b1222161469582af0ed611d2473c677218e1a5c005800d001200dc01885711b992346005800d001200dc0188677218e03e40dc86970c72352c3c98277011e15e43c6879108ea382c7c784ed073a202c2f6882918222442414c6970f1e38aa33bc9530f223e3c3c98277105224441a58dc314721e3c6cf434b8cee382c1a586391a961e4c13b808f001a002c00480c511a2256441581e3130a17d445a90a918aa239c4bc888f10aa06e2468c6990cee382c1a586391a961e4c13b8581037220dc2ba87bf06523ae2414c34b0c721e4c006800b001200c42be8791105220ac41b8e8d11a20ccc6ba48d18012002c006834b0f221e4c01881091d7120a6004800b001a0d2c2be87910f2600c48ce84558212115233bc34b001a002c0048829190625647b88e648c73003400580090c7228644688fbc8c7318e4605916a8c73002c006916081f315fc6e0408f9f6a1e4c7da80f9011e0f9e3c68e0a81f3338448880f91d960024005800d1f6a1e447c78031221a083c86385490371023e004800b001a3ed4670891107ce023a082c5cd0111023e670891101f23b2c7da834b0cee14fc006800b001200c4708878f020e04140588639029625640d188310b9a0864044808e99c303e476580090016003429f8fb50f223e3c01b80310aa215348638dc1037118e61a5853f001a002c00480311c2204140588eb881f303e48638fb5001a002c00480310f261e3c3c6879104ee367c7058f8f086215242a881b91222083c6a58809073a33821f3c32b1cc903e639e8e2706963ed429f800b001a002401b80310f661e343c887af20263eec62e85cd1bea0f9c30e80f90c71389e006800b001223f47138d4b1c9739647dd4e27801a002c0048fb511fa1e3c6cf873d0792392c6e187930f1a389c13b4e4b801a002c00480310d3a3ee2713d1131c15370634b8e26833702bc0cd8102928b3b242e6826d133919de33b8d9f128a37043328952928b19dc6cf800b001a00244a28015139b198c4a949458f222514863853f001600340048037006219846e686771b3e23f433488fb0f2605a423a850d03723e3c715854d1221251633b8d9f0cce254a33bc00b001a002433b878f128919de004800b001a14fc3cd89cd002a19dc4a949cd80160034004803700623c9c4e6850d0d1a11d2720c887107635f419287be9c5715f40218d2b066635d403c80771d621dac77a8dd59baa08924e2cb391a7a27126fecbd70ca537c661f80b30825375e46c8bff0fc6204a6e3cfb10a4d36ce3c08b489b5b12ec16a90930a42176a64bc7910f26221c0ce8f95041e01e464b4d898a8e42a26b7ceb100f235bc31a863d029e067a6c1c83b0afe46e26bdc3211df13586519803514a1355641a8cd719b2070c43c4d438bda17945678035157d348e0c6813b07b933e6514855d0f5128466c4897c93e3201c3838a1087db0fb44f84cdb8e0e19b46174c7d897a2fd2228c5f508a131b60bd8106985f3b0c2654bbf8976177a5c6c5751bf92dfe3ba80350ecd25461af8950938b27145394b0f8f0214c453480c5158529e65798ac114ce113456d49c595fe2b345c190011389296656b85818b0232c2504ccb1199211324e2c581181126ce2d68cfe91e70d541a881751ce122861c88351113336b45d090ce91072b443ff8ae68ff33584566477594122e0a3b3cb3f16921b545a1462194c62cb466a8aee8c372e8416f46158c02140c31a414d829a05ac0d1460795c62b744ba8ade896f12dc56044ff9a0e433c3f044b7952e296455b8dd7156911be669806088873db48568f18860b360c1824441818a153430c44158afa336a1f6c8f318a63b7a196d0a9159d062e2d9818a812713e4263862118aa16cc2d78be11402)) (q (ReplayFast.packedGroup 6 0x446250ccfd119fd09de40f84f904ed283654e8f05154127462e2833482930d4c7bf814900c127361b8835093832dbc5808acf152a330457449b3958227d456d4017837a005c848443f887e11b620b846c933b107c5cf8070930b3a5c59b8a710aa22c422e7c0b30b9e14924b9ccd90c6a3c243e784b90ded258613581c48eb32d945a685e7167d007600e89ac8d27079c0d9446f875e0d42223c3af0029111603b875884b32e0459b8455168d08460f5878f1a1907ae1908075097a12cc25c84bf22aa11bc377871b0dd60e041678e39037e01c464f84090a46011c22284470f3a08440f5801504b21e3c68c4259906a065c77883f2842314fc213832107020b3c71c8693042216246aa90cd106a0fc41c888131faa258412c8b4710022d1212cc5f50a5e31544bc87e913121dec12c896b8e022de24b0c95911a201ce3bd8b3e80e301c4039446f8f1e3f2203ac3211ace3dec237407380ea01cc00a4959970229c45a38acb15ca2cdc2fa8d1b13e9254e25e85288e53017471781e084471a642be8793008e375411147278e521c9c00a49118bea2d222a3c0b714d2151c59748fd95be2bdc562844d14d523ee33d8a9291cf02cc03048e5816215dc6fa48df913a2fec45a48d18bea315c44e48ab9e6e45d244dc3171df2014c469485b83562f823ddcb01006a2bc23dccf37204d1ede2e687d28d8b1f7c13f87e28c0b152c31245d38bea419a2dac5f51fe916a6192883b0f7d144e8e390ed0162441c78e44818fa6174c6d0443b8f122cfa08acc4f2231037684f8b22816f2cbc57a91bb15b900263c6864b014a02dc06e8079202a002206ec64b016e02cc08a805f1c76144c06e82cf19a609ac02287d10f563ac206ec64b016e02cc08a805f0a263a6c3d98eb08013192c05b80b3022a02ac71d80a501ba0024807804503820b3c19290990b52170c2908b2b08761ebc3e8443b8c961b2c37689e509023b64688843a8b53426432587d30faa391c3dc86cb0dda2cac4f284811db2349421d4481a2762df221dc64b141a071c4bc897b1ff6230438f91ab0cc61d2a08ac05300c221143ea40dd8c9602dc0598e3b082e10ec291805301ba0b3c669826b008a1f443d5847281bb105c32580a5064a0ca474d909908e6274433087b909da1f446d086cb16e23abc89d8cf709fd02de71d80a505a20b5462285250a4e3a6c02985d7082e3cc40e087b90012354c03c812f01b902961bb85a9105a20bc410882b016e003c00881150c9616d405280ab0f220b4446f831b1d361ee43dd805f0a4e3fdc20f81231aa60a2e03d83c4814b16a424081150c9605844158821105a1fdc0528793051504563c881150f1e2cc208ac5a9105a20840b08b2b016e20ac41780a506ee12042da8391022a2d6453a8b651ec615343fb80ab05a20c6c3dd8acf0a4a16ac67f4161816e004400785a9104220bc2ce8639179a3af48aa8161191d16d605b800f06ee303c04d880d11bd045659580910fee0cec2da87931fa2045459e8a671582346c44e4115822a299458c8e43157d16d6008800f0fee02ac67282d111be0ca418d87bb00be09ac12e83730a4a23cc08581230b560f1403d84970d8a34ec2da860514de131c56446058e6a25dc4bf88ad10b218142ca8a848c0b02347b48a688b6b29b456384c78a9a33fa08ac89d12f225dc4be8c55115a340c2978531022a347458f879d157504562da85ad1dc62ef42ca85930c4a131c08a83ff031e224453788f11cc610e205bc5a91056208441680a5016e12043c9859d0fee1e3c145c79108420a2c5958fd10f6e18145678b29169626cc53a46058c0a19ca3dbca671582346c175467396322c8c55d8d1d0e0e1152302c9c11c86226a145ca6b16de2cc458f8ac51c862d3a05bc605016e234c339828b0b52234c41587b70dee211625e85228f6f2ec43b5c0b30a4919de0598bb0851716a4415882f00fa02941bb87bb0f6e15e41678459008e06bc51286eb04920a2c11146738b5202dc46983771d5a0d540ba87af05a2116474784bd0f5a0dba315c5230a4a12f43994605816e234c2d4837700be1ebc22c40b78b5202941bb86391c9a02dc029825d23a102de70281af04ba181405b88de8b530ddc3e9862b0b5218e62e1859c8c570ddc3e887d3097e003c3028da100c234d404d8f308c0b016c0a988de8b530ddc3e887d3097e3934130805300c238140a981af11bd02961bb832b1c720b3c168859d015a0294299825d00c216a43e884bf0fa516a61bb832b05a202b471c859d014a14cc16781af04ba20bc41087930b5201dc1248bb10012018403c882b09163d2436045a9825a406c1e28352801301d40398071001114ce1bb85a8890320bc1bb8af509020cac71c91a2890320bc240853315e116a67ab8eac89030ddc417882d1056469c3fb85c311a61b2c24083290f22116437584bd0f1e148c2bc8bda890320bc4168af310422c0441591a70b86234c36587f710b61e4457785ed090218142bc8bb10f1e2f6a240c5c311a620bc4108b010fee0ddc622836f016612f43c78bb108b230942404533905e20b45798821160229742f385a90a661e4457745a9905e2084580882b0fee1f7c3c788aa8a6725e462a84410f262ada240c31b156d0f9e3c38a6086972b4c5828a5f1606362455c4277831e157c31541b99a4e2c720b2ca210f51) (q (ReplayFast.packedGroup 6 0x2d944038b4d07063562114c1b90f0e04540e588090451072e0dc8787039608a63c68b64822f0d0c1a08dbb022e224444980010452213a0e5c1b90f2210842a18787022a072c59f84510f1e2d6a0e5c7d90f1e072a240cf090902372425244df94223762238c0c505fa32dc65f89ba815b02b46e2444390ee1652217c5ad0bce439c43b859287eb2f9457541f1903e33fa02ac80900a904560dc878716be06e43c3877d16c22c9c88c90a1105604545a681f10d2e1e442108a3507ea34a453443f58f0e1df45b087931586029456e90a1167e0384220854718aa1e341fa878f12f22d946748cc287eb1b9426f43c595ea42dc405898283e307c40dc8787161204545a68b2722321df45b080a515ba20ac3c687910f1e1e4c3da8f6516ca10842c38b5b15861f341d18c5909be202c57a41f183721e1c08a8b4d1612155459391190efa2d840528add21421e4c3c78ac316b61e343c88b650eb210841d18f7518b2242c4058bd315ea05a43c14115822a2c9a0dccb850009044e369822b0d65024e748864f0b2a164c64281110226133423f809281bb02b418c82d081271acc369875c800b2c943c78b25000a2c8419a8b1f0126037459181b9078a2c6c540866f0f1a1e443c98b29165607c44038f6c878b446406e8005164e078641d91b083732c9406e8b2301262a0458f800516422bb41e28abb1f5624dc46381e103710f163c98b2483ff13a406741e195022aec0f88a9e81bb2c9c06e87930126078488c83251cfa315a0f0d11915da024c5408abb05ee2c7c0f88791162e0cd458c8005014a2b5430b8cbb118225e43c68b29128217d43f440dd8f2200145908335163214fc58b809315022c7c06e8b030cea10c42da81b98f1a2ca206ec093066a2c6458f857f0b0a15c458d879314c207845404093866a2c6458f8005164e446419480a50f262aec049869910561e343df8b2912821e442178c4f162e2cac58d87e912f2315448984411aa1024e3c9911906522c745938b1f066a001459180930372198c3c68b29078a037429f81ff0f2216143398b1681bb001458f80dd0f262aec5939119014a2b54049878d16520ca41e28ba912f2331458e8b230cc61efc3c8869d1e1d0f1659188091ab22bb218dc277031e163431441ff9606001458f80dd16460cd458c8b2118222c5c2b78b1b07ea179c4394093963e2c745918663000a06e406e8b272232029456a833516322c844d08a2b13c61fdc410882f105a2cf45948aed21e22c6c2218d21073211c44bc8977053e3264456893b17c2024c6424005800a2c9a0f0c1f115760bf455d8a61162e287465f8440800b00140ff91191c5e1f443728f0b1e123684240815322320abc84581e0855f0c941bf41e195da1e4458d85ab1632446458b85e505a20c6c1958abb14322982002c82110562ca459180050e0e1e3c58f4005878a20b458d882f15da20ac591882116521fdc4d08a2b13c607843658bb1026a2c7488c80a515aa01544bc897b12fe331438f878f1a160cd458f8a81163230e43318bd7167a07343a686dd0f220a645f48b17055e061c00280c314c107860f0882b16461e3c68741e1905a2c6c4178aed10562c8c4108b290fee07fc4d08a2b13c6078427884f7223202948b38ad50b5601544bc897712f63314456871f163a1e3c19a8b1f1bca2c6459e8dd30b2a1764089811107fe2fa46f7875c8bb32cf42c941e1905e2bb44158b2310422ca441687f703fe446458d80a51c5e459c56a85ab00aa25ec4be871f1a061d441528a810f222c5c4d38fd10f1e078419a85da878b07fc3c783c488e333dc02a43c5905620b41fa8b031646208459487f7066a2c7c58c87070cda2cf43ef897b0e3e1d2c3659119078a459a0ffc78f066a2c7c58c8b2703fe2c0c3c6879116522c5c23887f7105620b45918d8708a111c63c68b290f1e0cd458c8791162e17d43c981ff164e1bac02f87cf17b21f4466c85d90d8e0d644898ad5085e089c4838897068107fe59386eb0f1e2c7c19a8b1d2232029426f84a515aa2bb458d81ff0f1a1e443c98b291bf610845958abb0c2e27e4504897914c223042c2832b19821efc540882b00862c8c492842708e237320ffc6eb094a2c6c0528ad509be113c58f84a10cc21a7434b8b2321161e4c5768a81054a26845158abb03e2185c66082f71272230c460835d06be229446e884d03fe3da442f4c5780922c0c540833516322c7c3c687910f262ca458b8abb03e210c42fa8a391e06298449a8937065621d44638ed50a6e244c29f80bb020e067454f8aec984b3b7c58d4c118996331c74342f5902e153417a4bdb8e421c8c00a4bd78cc61c248b6874a851701e41454bcd8976149a5cfc0af02aa149233dc2a50cf607f25b8cf511056175474a43c380f201ec1e1446b86ae1a741948b710f7e15e42354b718f2220b441591d916521e3c3c9857916de00243e58c211c5d0f1619a87f70b56278c51589a116322c8c5818b1d163e34bc052882d105e208459e8ad516360fd45768b290e0e03dc878897b1f021c7c0c3818d07892cf641688211636179c594402596be2c245ad8a6916ba2b0c2188e53018a0092562d0af16250f1636e91b482eb0d541a88175078929963838e86941b21544bc8c550f1628345544a3d92f22152510cd010fa10eee1de83bb002917662ce85d9014a) (ReplayFast.packedGroup 6 0xcbc21187be8b77037c37980550b7644742118b8d0b723c4c7d98127013616b48a48329059a3be47508fe308361064300804700e2318c00a45bb81be400c2dd80df006a3f943c790bb06b2410c02a83290f223d7c3c08b5f16ca2d746748b5b0e6e336c4bb8b0912de24ec2bc869d0f8a1ac43df85ab08f221041b5911e8bb317b489845bb81be00d47f2878f20862e0c5ba8b6316f62db433185bb036a400c19487911ff2400434e8f6d1dae34822ddc0df0f1e00d402a85190b161e44011cb7b16c62db43318b75170642ec8218ff91ebe113c39a897912ee24ac662893b0c921c5401145b78e4e197a2d6c0df2005167654d839d1565161e5608d43157905be1fc83f102de397a06fc0df00a90cf602e8d0122cd05861948b9c81e32c546798b6e81bf03c41b780df0f5a3072079c15104d20b341c540f181be307478987ad1889037e2e185bb01be058430140df82c21a1c01380df02c2409206fc5870f5a16742c3882d0fee170c2dd8161004e00d42918c451f66048409481271afa068c3c780df01e21e4c07987911a3e37ac2cf85e3226225e46628789201903ce3c489e481e331140b085c30a463ecc6be80f101e6161c41681270b7604840d187930f223ada06fc027154e0cf453b879101be408a2cec161006a3fba06fcd1f0f26037a2c3c6390b3a31743e9857d1ea22aac60c456f8c5233ec65b4291852207ca1e0c707078115563258a9b14ee2acc6db8475873a11d21a5d03f16d90c1687a8b6c85872d345a886cd16a5078e2f38d16815311f47a640278f26009a044c4311c6630da013c43b060a02a434c869700920b0c3c88109004e078c41580890f1a3fbc2fa834a860b10ec18283e703c602a434b869916062c645408abb15da15543c88b168aab10c47819193126a2b5443a888f184910ee6058054860b0f9c054868b163e1a5c5ad82c30d3201243c8810922010b0e161882b1ee20152161c43b01521a2c880843b1da202a421d8699058602a434b843b060a1e442aa8a5714722a822aac789087702a434b868b0d322a245848b5b158629a43c88a39165d0f9e28c805481132cbc3c48f711541009e3c880a90d2e351402a861701521a2c34c802715122b745978ac315ea46545ad4027a24202a434591031da220ac05486990d161a5c02481e3004e01542be8617011210c478182c2869710ec551408997a625ec49b88c7126a21d42188f1b0a6e37fc05d85cd0336022461f8ca111323fbc3c48ef70fd10c163c48a9c83c702a4345882b03c60cd2013c0a90d321a2c34b882b07ce1e342db834b0c2e22642b783050b0e009c4bc88c114f215248294027905632043f485550dfa009c04445878bb2182a2b7cc810b9a45dc6fa434b8ade3d841a5888f185a3b442c38b0314c22a0451c8b1e8b0f450c506914086973d841a58c871c250f9e05486970d161a6429f85ad0b0e223c1a5c3e706962baa1f3c0b71da23d841f39103147231bc48d8a7a8b5b14fc2ba8617016e3b4405b8ee10f1216b230bc82b16e23202182c89915ae2cb4531908915422bbc55e830518110cb65748a75065a2c02305ca7715422a5c54c847114ad15be551878b16310e161d18bc8839301e403b873a815307240548c3f105615bc3e98c67070a3d9474a86e50f1a1e3c3c98791113201540f185250af215d42be85b71cfe15544bc88c10ae21fb20e4c0a9105615bc3e98c671eca1bc43c980550f1e14942bc85290f6a15f40238e890026072204fc09f00e1176e2bc8054896f12dc56745d98f1202da2d6caa1154a35c454d90a914ad15c6305878915422a6c2268a568adf02a4378855980a601522aac78d0f222cac3c9878f0fd215543878af71bb62d3c42a8b408aab2b1c57c8b5110aa2d0a2a3c3a320ed02a641587cf0152175402a40a990561f3c3e8815500c238bc5fa8f5104ca02a42a0c5cd00a910be7068b3e815320ac3b786fd0f261e3444c87910f1e351c05485db165615e43df82ef06ae1fa44bc897f1182216421788290c1612dc3c48a5715361d04550442fa2061fb45e38a770f122a22210c789158502a63c7882b03c602a2046c80901190f161bb805906aa026c0a28532867b1dec3c48aaf011a0e743c98a9685871e2453b4281951a1b545444149897e37240a442298bea37620f8c5cd22b9076e1ca839706ba3e2a0e5c2a5031e1bfc0478933129a255c49d88590d660cf47b441b99a0609da0c2c5e503e1024e31281850c4501566868b27223201540498115905a1202049c1b90f0e08a457a81cb1612446459380a515ba04545a6881f0f1e2d6c19a8b3f05861e345b28759180a25e44be88c118aa340c0498a690b0a1e4c465869d0f22010c21085411a66349477140938f0e15641e24055964e024c4168054812704540dc878704522bd43c68b651012072c58491190e7a01543c9857f0f1e279419491b680ab1e3c0dc8787169a045439e878d1312446459380a515ba2d741148af516ca01544bb893b022622b44bc8cc512fe42dc4048a3b13e626b45ad8335167e1d641618e91085e374c6428595109211fc23e80930d6604445dd886f0e8e076c14040ef8fa603bc3e8454387122882114d119164e08a4157c82f070235dc1578da084534464593882f064a045439e8d58839706e43c39119164e045439e81cb0fee08a457a83250f1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff44c08979118233144418169105214e462c898291071f043fc8b5b0d9e220c140878303ae39f460b8af492df25bc5a6488391063f224b7c6d516a1255e59986d5165d220e4b889571106410c886879312dd25c679e897093072c3436a8b0892e3400c54989571106410c83687f905fe3c44886896f8f9a01524abc96f1526255c57f496f85021e0457a8957861a0bdc78887930ff1252e6178b2e9107220c3fc895710ca252c140495791061fe45498a7312970c443c98f109107220c54982fd14e5220e14082fd10cb29b436a8a688e5f070416a44ab8c4618942558864820b20c408246db8aee14aa303c5f907421f8a07ec78f01f90c0e383880906050b062be8a3081fb1e3407e41998e4e0664784420f8aea05a48868049041d03f656e80fd15d22b7c57190fd0e0e2b9c1608ad90f2640bc60e882d15b602ac5688adf156a3fec4a5879114b2296a160cadf21fa2b9c5748ae30e0e2b74331902f058214fc3978adb0bce181c40387df105e1e4c6bc897912f62b84662871f0d9a3a9c64991b915a5181e57490fd15ce0b0429f872f15b62b444418adf0db625e462a8ae30e0e1e4c3c88ab51ff62b5c303844114b51cbe81785cd105a37d429187d30f9e05441368f7885832ba456f90fd15ce2b8c38382c115b61cbc568888312ae1e4c3c88ab515ae423c22a495795be1e4c4ab8ffa8e5f2b741c181e121dd1b7e41685cd0aea148c3e98c7d0f9d0b065748adf21fa2b9c571870715ba198c81785e7100e1f7c4bc897b198a1c7c160882f1af22b843668c9315a615e43c991b91d4d0b0657485e715be2b8c38388070fbe25e44608ad10582296c3c88ad70e821e4c55a42c195ba2b8c56f90fd15ce2ba42f38707100e1f7c4bc8cc512f61c7c4be8d030e5e16cc56886630dba31544cb8a1f13ae0b0453d8ffb235e0a940ea8ded0f3e1b7c3a88ad71ad2219c30c8433222d1cbe5688adf15d21c1c33188070dba265c50f89d70c4a188c0c7818d030e13c452d8be905821d3453d86df03aa35a207ec02701f9181e8a8878d05832b7c5688ae91106252c56c895715b6009c36d8979198a2b8c3838add0c0e30e421381cd0f22255c1998adf0e5e010c2c2869d08e6354c03d82c092af2b4456f821915c61e3457488830e0e43f45738793105a13fc3c88d2b12f23314397494b866a11d44a58ab1071715f42e2833301be17a42e1836f188a447c5d880f30716108c1328225008637aa4a5c0ab22a111d62b4833486070c0c23a46db8bce1b6a4a0c78d20b524e60a88bb092671d343a7868309f524961d08cfc91070f244418f071012009c571475da2c61d7248dc81f135d244e2a48bea91d7207c8da48a9a21a38aa3bec0270ef915c619d857091271f647a0456d8a5a15b22b7c54d0add0f0640483c089bf202c26f48918bda3252414c219105121de01a90b290e700d467842f58b020bd242fc81d19f1186e16c861a8e57202c602400b8aba002a073c54d01cd02e601a80b882bf1cac36041318f46057a055cda501bd01c60558070823b04740384123824601c2053c0a700e104a609480708137026c0384091812201c2008c011026104b6008812c8267004409940db8022036a007c00f0261213e007812c90830c2c72b4811968a2d243fd8b4a88a3154422846db8fbe43c4835416182c229ba1e6c3cd15fd06162a681848adb40e44d48531186e031452f45338db6297453e82fd156d10563378ba287e3179c5a0430596da4274664830482db05b4408411f823e01c215ac56d0569054e0a980530b8602ac12e8532829f12fc1f983f1029e099c03043e58a5a187c2f2841507c920ae1c082110fa1208638d84bf0fa11cde058871b06463dbc792805282c3058402a45c5815e1714292420f8f220cc40ce820f18da325a20ac03516890586812857d0162149c39b87930f9a1054058832b0afa292c71c8161038601c420c8b9f00c110562be800f0022105475984bb13391f36024879102111e2e05890788f0f37ac4e58e890d811df61578d58857f0dac43c8f35057e0fe23b7d17306691cde70087368e8f25dc3f1473796f640942c2873702f23f3a39bc32b0b0a0acc7e743798e4e0de45e180530f9d1c9e3e985d71b4117a62be80df0b863114057800c846323a447588a910de014411885e91ba51a2e79b85230a4a3ecc20d87328d0f02c472845a18c9600d467480df0b424122339c03501be3ffa30bc617169d182e035869900aa15d441b87bf00aa0ccc194860a8c2f36c45ac460b971a44742dc8d7d1f65176634c832f02d220e415d8579044601ec66645bb831a18a22d0c0350f1e037c28a4569865215f40588eb320b231cc1694515a0c61e04674406b8f1e015406f803520861bcc30585150cc21a74211911d217644e480183291ffe071c5628c9312962ffc2ec8df91ebe178c2b4917f00d503c682180f1038e2b146178d3116d1145606f8e7301be145480140f196ee03c45be451581be1e3c02a86170b76403c2d087bf0f2615f42bc85148b4316ec01a80df00aa185c33988408a2b011c37989c303863cdc34391550a520d140388061091225c461e85151c36442c2d046878a3e0b42339d00f0f5a0b4403a80ab0b82303403846178b7601545c6911d0b723c4c7d9809b0b5a334c80791c1083201c2305c0350fee3f9440a8575223a) (ReplayFast.packedGroup 6 0x2e0c3c28ab30166323435291710fea3eda1bcc3791839212e4258fee8d0f2d645a58b2b1dbe33ec343484b80aa3ffc01381cb0f5a06621dcca031372212a179c2f3077122a63fd83658f1a294215bc8351af106f601a8a1d00a9064601a8027055e15e40b48d3d16022d6415b8b830d322b3c3c88b3b115229d42a680c505f206440c78ae9191a2acc1b283911c3a35f42938417025206f48798225039a00e445e82e2943f1a642b4804721d10d5e157832906ad28765b285c320911d760c580bf0eb921de24a8c9f10ed000e3e083810b4a00340014a1981a6027a508c869019e167a1dbc013076d28362e187d494131c8c36182371f6d1c5e0ea8717073e337a4f2cf5f085e17d46d948c38afe16a2455cb450bce2d4a240ca6f15f62b242268b3488c7118c08142af96ca0abc7f64473884e11ca157c78f0f223ffc1578054882b02c471c852708363a82196c32b066a22ac0588c511c710abe24085790f260abc5b78415004e029484c800906b2445217aca7516762b3c5808b5916560bd419680a517050abe192848100aa15e473e81cb055e3ffa240ca95162a1e444618a7518f61e3c5b787930901230e3c980550f9a3fba438c5250a4602bc3abcbb11e9d1bce69e802721311a1e5ac8b7d2132312a20ac41516fa009c7ff4657804e4062273c0271c3d105620a8b6489032cec2a88b3b159e031421881d71c69105639e81cb0f022e0c41684811fd90afe2bf83251aae3cd41b582bf144a3efc1aa846f033a300c74780150b7218521dbc6c30d8e138c24b429385261ce21dac6870ea10d8662e8334860b1b2c37986fb1ebe016c135826104da0b54182835111e605d41aa8a15130e01dc04d887102590c1610a89bd102a03f41b08305070a31ac46187810e3e44e45ad8415151103fe1a883b7076a005207dc05513ca15fc34b88370f7e143407f852701f638c207fc8370d2e1e443c789e50afe1efc286878d082e106c27380f901f603fc5c68f850c7a195c03d80770c39195e7c88657092e470c39d875704b61b1a273ce2500f6139c7c849e58a1a20dc34b857f008a1e3c3c88d6e83973ffc5b281cb1fd908fe2e6882d0dbe4154716823e8397072c1f38b29125f173441690550f6e12943bec4bd1c5d072e1f38fff16b22df44b780df0f1e2dbc0e5877d152a11ac3c88b1516762cac3368bfc8efb2dbc5bb896f125e20bc198877d1fdd24be5be8b0121322d94366892f0f262b3a0e5cb290f1e2dbc0e587911675072e4b78b7d01be29d44f28a9516962d6429683ed162a15e47108ab3014a072c3c983810011072e07e8a7516b22df43378b77160242641858b650d9a072a4f2c46b0f222c5459d8b2b1d75278e06180bf10950cb653a854d0659131e2f284c6924b02ec085809e8bfb24945fd85fc92df25bc3c781c693af05845a28b53166a2ab456491790881272e0298dc904ce05ba4b7c78d12dd23867cf88e093872d6c5ae86ff16bd25be5be878f12dd26a606289a78aa2237a4d0ca9313071e04544496f9d5e2dba4abcf3b16d9252e5608b5907c22ea2498c9312036168c2d384e1002924c60938bce90cb1c0475540f198e203c23ddc5e50bda1eea3fcc93114c91f0e21885511ac91b9e2188aea8d4b45bc352848d0dce17042d3842502511dd65ea8bc685e32a6c3ec8aad10120bc22aacb630ff62d7a178ca9b15522a5c17885548c6b018478e8635096a148a3b3c7891de51b565ae8e5316bd1b3e65a868799ea3a1a2eecb5b19d22c245b2894b1699145641b85750f7d001e3e087791e2217743e087791e221e443e087791e221b3c3c68007106e25bc28a91270eea1b544ab40078f821de478886cf000e260c3c6877501c2145489389a10d961e44343895712de1b563c985810ff11a1e34b850d0afe1ddc3df8eef1add17de2fb80c30a6114e6193868688db10f423640078f82001c7e4450b863238e2003c00713510a0602e850b0976385a107c4232239001e2278515224e1b543e084310f261fe40038767006a1dd429c87c312f2331478182810c1625bc2c085a110ca3fac10747c38a2a449c3e080350eea1ffc4d0833519621f8c4b785e3223a16e483940078f821e4c3fc86d5000e0a0451c85dd90ca1e041074007800e25bc3e087930ff21b5421886cf043221946758c5512f21f0c28a91270a721ffc44e40078f821e4c3fc86d5086214548938549102e17740038c5512f230243e1c78d0ee917762f685e516fd145679e80550f821de478886cf064a14544c185791cf9145636787c10ef23c4402a879112ae113c4d788650aa21f043bc8f110bba1f0c4d089a718aa25e43c687750a2a1f7a4d7c79305821a643e649a78f821de4788879112ae177461b86d48bbb1f043bc8f11134e17744b749a78f821de478889a70eea17b44d4c79112ad269e3e087790f1a3c422eec7810bb91b5636a89a18f821de43c78f10933b015430585d88c13183430480148dab2d6c36a8b6692e3009c80148839992317a414c6fd08a917763c780550f82083c367857502d2011414087930ff221945ad88390d961e444ab8a3913061a5c28680f9051a139c3b6420f8f461f04788820f06563cf2107c7c11e22015436787c10afa1e3c3c9878d0eea20a441b8219041e1efc33085dc90531e444ab86cf0f1e1e3467487c10eea1e4c5ad857d12de)) (q (ReplayFast.packedGroup 6 0x21cc2d386ed0c5507863c681910f221e4c3c78ddb0ab22b340138ac90e0e174c07e81e1017202ac06f816d0b860de41738d070f5a25fc1b7911f10b2101419a85d9133e42d219ac0fd01562e841738027152e12dc1c5835a83c31e340c887930ab22b340138ac9066a24744038ac107062b0c0f08ed0866b1e4c5618ed10f2615645668421066a2b02210c7930ab22b340138791157a1e340c88abf0bea1e3c2e990e112f231546ed861f1dbe2ae42108a9700aa17663c98559159a009c6ed8791001300242bc83871c5e014c61040098af200221bdc37b0c7206f22e9c7930ab22b3405287ec8b73196403045838bb205a419782bb0e4615e4111457f8a5214942bc8dea8ad3004c7444107820e2f6a2acc7c10f2626f2286c78d0f2605d450a8350832b086488680fa820f0124083897082f716e405c4107832a20dc2c1832b238e041c3ad817b0c79139e29f85451d66271a1dacf011b2a2a221b0cf1d11ce3c7a19ac92f00a90b9e5608ab7103e205c564802715990a365c48b7916d62a445c08acb0e0e075c1d18f1885070dac7ac4123875a0d4414183ee82331a0c649402f86ee3b22016c3770a1500a601483348057209c415402980521e3c4fb4029866a00a43c889e6805300ac014878d141500ae015802c805300b4014802b85ce280a014c02f005227ac01585f50a6e242c5e9812313fe009c146402d805227ac016802b005e046450183611c6614da1b0c5f50f1a0642014c029066b046450142e78cca27ca014c64b005205b4146ca070f0227ca0b6c3350aea20b41b04115906e0cd42dc8b8d0aea1434711861502960a3470b40298c960cd401a8a0b005200b401789ef0bda0454485890f18aa2f4c4638979184e27ec09189ff004e281c0b687fd139230d42a6839105ce1e4c4e942e7806a282c016802b005e34b417389cf0d4a03f20b6c57d0f26274c5188cb113b5048e016802f0e0e195208ac035141627bc2f6802b005e14da014c119140627cc01489ff004e1e045034029805e00b433089f30ca624d443a8123139e0464501802b005227bc3c68a0b0f02281c08a80df02d900a6017802d0cc2194c49a887510ae048c4e781191406192c01580291cba14dc2a685e5139227ac195876e86cb201c3ef416d93d617d429b402993be152401441238f1227ca08cc77b13e5029e1de835306a204645d8823d0ab21f52043c245047a048c08c848b00c1021603b807901fe05d2033c83300cb35e402a404f81fa013c4bc88c10f0a05b2031c9111671013e5d485870fbd013647f84828033012c00c8de70081012e32b84e70ad229241da8a1300aa012c51980ab01be170c1bc804d141e11d42f4857d07163d443e48c4510e23a94053404d8ba628bc2b48a49009628cc02a80df06f220b451b80ab144635842c0857e809715a45248027148a018c032804d00ce012c02784e71362202452880850cc628ea042c5d3145e0d940318065009a019c025804f09ce26c404280871439174e2b4879114910d962b48a490ce6018c032804d00ce012c02784e7136215a45248365149a009c52287f5144620245288807146e0ed45098d83144e19b438380ab1466174c36f8a2a901315a43c68a4886cb15a45248809146e1ff41b248098ad229241da8a131096288c4548a450d320cbc28a80548eaf172c41e414986e2335c0a487d08d0f047403044bb8162292c0e18f8487db0e042d243b5947612ec02a8757149a0ed451b86df0eae29340138a450f1a294451187f510110ed63ab8a4d004e29141da8a1b1ac10ed61da8a2700c6019402680670096013c27389b10eae29340138a4503ee1a1c5108a0f07da19ca510c7930f990ed61b283b5146e1d5c5268027148a286e403880980c6019402680670096013c27389b10eae29340138a450e0e19bc6fb894f198a333c2bfc79314350ed62bf83b50ce71e4451743b58f1a29443ab8a4d105a139c1b08a3300c6019402680670096013c4d88725004e2914383866f010a021c1da880914460e0c0f08672943b1c1c1da4a17882e148a45ec5e71a41212e3ff83648feb20241b2475780ce0194031804f009601343c087248e171c743614657809a013c031806500ce012c32b87248d0f0134027806300ca019c02587250ce71e2450b46578f0229322b4c04d009e018c032806700961dec39244e7809a013c031806500ce012c392878f09771dec52442a79be60a9a252c0d1013d11ae0c8881286af0c8443c42af8ae6308a0e5c0611e3a30820dec1211261064602a8b651fda0abc0c881cb037a12947ff42af832215d415788370d320d5c3df41bd832238845598fff105a173474941918f1e2d943c88b6f00aa06440e58b7d10960abc0fb86631ffe11ac7b58b15097606f41b78deb0b3e169c88f89ed02422f8c3ab812889772cec2188b7d16b213e42a48b01141629445a58b2b0d0e3b7c18f8187031e242c38587091b9d064602a82af1096009c5c18191221e0bd619980b11c723acc2b48527173e2efa0c8c1910cae19cc17a41918322139c0c887f5004e0abc4258b830666149429384bb0bbe2e7c3c282d115651fd60138b8309ce02c488744e7804e2e0c88782f5855e212c0b487910f260bd20c8c2af109606f429287f5223e12342738ab3016601843c783290f26064450f47f5837a212c29282af004e) (q (ReplayFast.packedGroup 6 0x3f9407c852900d6391c2d185a713d2033c0b8817d1b961cec1f9876d02a209b44b4406b8f221e3c05c80070fee037c2ba87b10af21e347f280f90a5215f43da87931a2601ac6be811502da049c1b58123002a0fe415c8061090a1404260416d8f221e3c05c80070fee037c2ba87b10af21e347f280f90a5242ac80a8dcb03921db208ac7910f1e02e42be80070fee037c2ba87b10af21e347f280f90a5235f43da81150253017c1358e9e822b1e443c780b90afa001c3fb80df0aea15e43c68fe50f261ed4689806b044602d429f81e103220184259859f0bc644d4083cb6d16722c4c8318a73018a166a07ccdeb142221a42cf84db03fe35243b682670df101ae0a38121023634fc1fc8287078d001e3c8878f01721e343c9800702f62e3488e857500d63ecc78980f90c5609b4135826106a244740b681910c160a44879812920f6105c15685e3016a0eb481487811a2903e63c8878f0172001c88e817b00d63ecc2ba8b8d02da1e340c88793041e390430580f901f637ac05a859f1a2a178c3c0902881f301ac3c7800702da1e343c9860b0bc101ae3c7800702da01ac80187910f1e02e42ba911d0b9e0ca407c84bd23063a7a07cc3290f221e3c05c85750b9e013c0bd9035171a05b43c6820f084a21cc2d48071091a06fc8078ea305260e32035c007009e1e3c3c8817b206a02e42ba911d171a05b43c6806b0b9e4524055842510e601c4246806103820a4c6d140ab8f1a1e443c9878f097a0184136826b059e0bbc3d78325060a13b470b406b800e1e3c0b69002809f1e443c780b90aea013c10c86990a2a04541948e14809f1e443c780b90aea447402785c5032a041c256404f8f221e3c05c911d02f640d47128575008a03e470a8deb0b9e21a4011cbdb1ab9001e0f0878f0f221e340c880b9009e008c055832d0af2001c0358265217631ac1318f5e84cb170c8b381098cee3112055c0230f221e3c05c804f0af201ac00381e10f1a06443c980ab2006009c08480fd11320e2c81b8979118215c2131c581042902ae01187910f1e02e4027857900d6001c3c681910f2625c40558109113240dc17880fd0f261e3c4bc88c122061e2446541098f221e3c05c837b0b7102ae77987852235008e01180ab2005008e3c8878f0172013c2bc806b00ea008a035c5c11841008e3c6819101561e3c3c880b9009e15e41928e7d1ebe42ec2f6832d042a001c3c9806b01fa008c8538b6311f62dea011c1e10f1a0644011897911820e1417e898280d71e443c780b90af20c9473e80ab06d6355c1b78fbf144a3cdc290835504d6070443b812880471e340c885ed0f221e4c3c7903721c226041c88d570dfa289437a40078f221e3c05c804f0af2008c2d6806b009e1e3c2d6832d0f2202e408480070af21a2c06f81e10f1a06443c982630b5609941948c8d19a60d643e2896d17fe1da427f85a11ff90996299826512f223043c08f5f15ea3b3453442658ed23ff47ef825f112a32c489142638f221e3c05c85790d16017c29185251f66105c789809b1d4208e40e0850c84bf2bcc3dd8aee8213013c01180df0f221e3c05c85790f1a1e4c078cb6320120cb44e2806b864a39f2011c0df0f221e3c05c85190b161e340c887931ebe42ec03585ed226225e466280f116c6008c321906e81e3037c02790bb20061e340c8878f0f22037c7af85ed226225e462a8793065a08542a68b0e815f454c5b3866d1619013e3c8878f01721e4c17380f105760b74390844b009e017c374850f015e28447be86c721962fcc0d8825f04b6098c024900302120b5420e898d00e1098e34c87770f5e08720f9ccc71fd502be15d82dd0d7e37ac24a80f10e42013c02f850f0dd21c8c17387910f1e02e4057852720061e443c780b90f2601c40e081b303e60ca450f40af8f5a1ec43da877704c6099483a404f81e20aec16e8bdb0dfa0b9c3c8878f017207843c681910f263cdc434848d1bd61afc2bf80610d220d140578fc10bc603f402789f515422a7455483af12f10b7615d80f10f221e3c05c82dd066a3cdc1ad8a110b3e1b043dc85691ab50d6e15d80f1066a3edc3c8878f01720b9c6f58ca8866b1ba44c386c31b96096c3b987ab0ee10b763c8878f0172294c4c789b51f6e04842d3893102a215fa15dc2e705ba0aec85d42dd8f220b9c7af42bb85ce07843c681910f221e3c2f682bb16da2d8c589906316ea44dc2a486670b363db416e8c9885771e340c885ed0f1e03c41738791017207843c982bb016a088c3b4897918aa0cd423a9002866b10142a4833506b51016575858114bd0ebe6628c550f863fac534435b94d6199c53443358bda16046b286e715ed0aee3c6878f0f2244d2111c69902d2267419782bb0582088c0238c6481e30b9c3c687910f1e3d7c85d833500d603c47fc433585ce1e3c3c690bb0f223d7c0c88ac50a9202e40f0835b066a15f410a8581018a31ac1b7915107462244218888a86df1e443c780b90f1a0dbc02f848d1e2a3ddc4398a1113da139425e8be30a522e9c04d436f8f1a1e443c79165075a0ebc00a89b7092641321adc78d032217b43c8878f017207843c985ab0b820d6c62f80fd1e823ad48b2435b92f225f462a8d0317e22da43e18160866b0b9c3c8878f01721e3429187871bd64132173c7910f1e02e401380df0b860de43d6836f1bd6) (ReplayFast.packedGroup 6 0x2d6c5218b5d0daa15f41988fab16121efc34e8a88817320bc0f0878d03220e441d1814901f9013e0278054816b098c0b6406b843205b2031cb5b15ea2a241818aa6809f013c41b8027000e07843c681910f221e4c3c780630a2602e405a8b6d16622d0453580c500d603ec57b8d5f16161ffc4d3406b8f1e013c03180b9016a2a2c0f088370a2629ac17e8791166203140038b410aea1e340c885a900d61a5c7df8b0b0142154401d8e03116902d602780630172009c2ba80b50b521a5c562804f00c602e405a80d70aea16a433088370a26009c3c880f11ebd01ae2ba85cf009e20dc003878d0f223dec1be87570c6a01ac0cb83e91bd21872078c1e1042a10c40eb80c50aa238d206bc04f00c602e401389a081731a641948514816b013c41b80630a26009c00381e10f1a06443c880fb016a29f45418a85152629fc52a839d0ffe26a205ac04f01f620dc031851303c21e4405a8b2f14d228e458440b58f1e013c07d8793106e018c28980270f221e041e6406392e2013e0319003009e1e3403188150f1e06443c98791000e27947a08979118207846358f5f01722eb405a40b9809e1e3403188150f1e06443c98791000e27947a08979118231ac7af81e1016a172c2ba879309760cac3e6841517cd02d63a0821480d73c74422806080c715d46fa882d125e17343e787d3127208fa027c04f0dbe4412027c57510761efc027806303ee198436f878d03221e3c35185550f1a1b7c003878f0f2206444f281e10696075c03580b50f02255a05ad0bf0ca101ae0f086df0f1a07dc41d8191074603f415f876680c7013c2ba883b0f7e01ac03140ab81ae2d22035c78d03221b7c05586df0f221e340f081d70322001c4f286611e2d018e3c786df1115013e36f89a10aea20ec3df86610f1a001c36f81910f221e3c8dc804f00c6279487f878d03221b7c03580ab8e0e44e2035c78d032215d441d91b90dbe1efc56287911ebe198467787de80c72db40318957226e214c15e404f8f1a06443c78ac50f223d7c0038811069617d489c87fb0e0e3a6453984bb2005001e3c681910f221e3c05c80070fee01ac1bc80b50aea013c40a80ab020e46e419780f10f7d041e54787fb152503c600387f70f221e3c05c806b06f21e3405a804f102a05ec81a8575223a083c3d987871bd612f437d8739223e09b47ac40ab80d602d4027878f03ee02ac351806b016a013c00387f70f221e3c05c83790f1a07dc055817b102a03c42ba85a91c2902ae3c787910172001c3fb80b500d6013c1bc878d102a064405588c320b902ae3c6878f0f2202e400387f7016a05ec035804f06f220540fb80f1055e15d488e820f0df6016c055900281e315d488e8887033a1a8c233863e816b001c3fb87910f1e02e403583790f1a06447f286f30b06037c05a857d06620b0488685c50092382469c8a09084600542918193233636fc79b40df95261ff454340b58f1e1e4405c80070fee01ac1bc878d1fca1bcc0c880b50ffa299c06f8b070af239f45a683251f99037e0f08791165a1e3c51c8b4e816b1e3400387f70f221e3c05c806b06f207845b68b39200229cc0eb80b5162619d43e1890b17a61cc205ac78f000e1fdc3c880b900d60de43c68fe50f2615e4078406b800e1e443c780b903c21e340c8879301be01ac0bd8fe50de602d40b4812716722d5c8008a93050229cc2a680f116da2c4c33a8106850305a43c9910d0f9a402a093c0df000e1e343c7879100d605ec7f286f3016a05a405c81e103221e4c3fe8b2d150e3cac1408937118e049c3ed82e514ce0b0488686610bba26bc7e642e5818a0bf4172412785022f4c4bd878f0f2201ac0bd80070f1a06443fe8b510c2e2d3c06f8fe501723cdc37982b90b8227443fb81e10fd2151c1c880fd1d3a049c1b690fa8503001c3c681910ffa1e3c3c8806b02f6037c7f286f3016a05a45438b4f0f26227c3348b4c816b037c003878d0f1e1e44035817b1fca02e479b86f3057217043fb87b10f6a15f42bc8d471b9205ba035c0df000e1fdc3c8878f01721e340c8879300d634f440a8b8d223a15d43058f131f6603ec0938deb016a167c2f18601002a400c8a482810e6608d475088a1074e1fa44bc8cc5203e41ba1d3d0630ffe41a2025c04b07710e6e025875c871b012c6b940298052012c4f1438b8052012c25542318052012c11840a9809600a4054437b809625420edc02903b5024e0148092822f00a4025811680ff012c014807e8063012c014803086df012c6fe41bb809606ea1b3c04b0052115a1adc0290096246a01ec04b00790d16014804b11d50cd6014804b17d10cb6014804b0c4d0c16014804b17750b9e014804b07510b76014804b0e310aee025836680db00a4025806c803f00a400f42ad809600a41cd42a18052012c1d34291809600a415040838052020a143c0291ad10006014800084c700a442342238052012c5d240578052012c02b4219809600a443741c98052012c42840698052012c0344195809621aa028c04b00a105f6025886682e3012c426416d80962122091c04b1b250456014804b190903e60258bd080d7001c3fb87910f1e02e403585230a4a3ecc07c84230f7e0c941988d7c81f31e443c780b900d6148c2928f131f66037c315826b203901ae06f80070fee1e443c780b90f1a15d43d887b50af2)))) (q (q (ReplayFast.packedGroup 6 0x20946508b4d0ef62d7c79f87a308f201540b0841908362c245d7855d02f229a4058817b0f520bbc18682fb05a62a2456181bf094905ee001895d12ca225c68183430b1e339a0bcc18f061e268c4af41619e7e1dec02a85230a52130429f80b109da29a40c7830f11c20f5a007c77b1e7e01543ea838115ea0e241ac87cf0fee459c4698add0f46042c007801100e21494294853f0836052c4098ca1175e1e64561829505f605561a18dab0f51000e3bd847900aa3e5c0018073006a170c506859f0f9e169c1ac85e30fee042c79f8b6511a60e040a5cadd15ea42dc1a18d9b1bb105261cc8c5a80073e5c3bd8149167e015423c85c30b4e042c2cf85e310d200d43bd8f3f135a2d948a687c900061bc43778c77187e20c4372813f0ec618ac3998af502422d345ae853f15ba42dc6ec897912ee230462a8c1b112e0d1c11386af045a08bc0a58ac3077e0bec60b8f29039a0a5c3048015165e0e3c26185ef01920ffc000414b8a7e0b4417783170f521e74037400380aa3cfc8a6877b006a2d9423c85c30b3e178c3bc87a316be000c02f86eb097a08cc5ae89890f7218b4659884312ee0eac49d8ee880071dec5af80551e7e453401a8b65135a11e42e185a70216167c2f1877f0ef21e8c0a58b4d10860f24001826b00c218ac3998135024214fc76d8add15860e8c4fa897712fa225c68183470686094c1b488d5032a13dc25386228007170c3d18003016639b20a5c055229a1f242e188690b4e167c3bc87a30c0218c400a911f0c56099411a80ff0465052602a87f700e6453479f40ab92de02aa07dc1bf06ad03c65348553165d037e330905f076902e60038fc8815725ac5b9409b96aa2cdc87185e5006a2d1a027cdd30151009e59b89b914e2271c0148258801306340c3888d02d9001e02a80092006009c2be8009009e001c3c98eb31c7602c417a81550a4e1f3420d85de804f1e4c027878d004e1e4400489c501361e4c027878d004e1e4400489271389026e04d878d03c2013c01381910f02029657a85811699026e3c8809a804f1e44013809b80123d7a031c7071866365a013c0092096009c00480070155009e004804f03c21e340c8878f004e018c04d895700aa02946cc844102c202e4383857d14d5029602780090f1a3f940038791165606443c9878f120e3154456897921c20bac1b58f548137013c004878d00c63f9419280070f222cac0f081910f1e1f7c4bc8c5501362db45ab8f1b08822c4c5398585014a015204dc78d000e00240c8804f00c63f943c88b2b0fbe25e462a81e1013614fc02a80b9088242ea05cc009064a249c052ceb3225202c45e68be681371e3400380090322013c0318fe50f222cac3ef897918aa026c02a8e3b016215f46e38bac809b0144026409b83c21e343c88007009e2cac65b892680c70c9403185db1cf9018e3c6800700121e440278b2b03221e3c031809b0ffa2db45898f1b12162f4c0528feb16c502963c68791000e013c595878f0012064404d87fd16da2c4c78d890b17a6078483180a501be19d40eb8730814b1e3c027858300a9026e004878d0f22001c0278b2b03c206443c78b57160e026c4858bd3014a185c05c85831fb6473205ccb4f08623c0c06f40018002015a052c04f0f1e2d3c3c887ea81372c1c0528b4e80c71e340038791009e2cac0f081910f1e018c5a78b0701361f7c4bc8c55014b1f0c10589af14cd026e41c83250f1a001c3c8804f165607840c887930f1e1bf430b80a518aa25e44d987e306d6263c65283911f7e0d4c1f9814b0e66026c2458d5c814b2c1c5a787c30416299c2c187cc80c7018c3c780091115018e3c680070f22013c59581e10322018c3ef897918aa3c6c2208a5f135e0152031c839064a1e3400380090f22013c59581e103221e3c37e806316260a3c2d880a5120e24844bb844118be30d452f80fd072244a41b583f31b0e3922052c5b10f1a001c3c8804f165622b42c984791aba174402a406390720c943c680070f22013c59581e103223c6c62c890707220e8c45680fd17560a0c43c836b021634fc1a88599035e097412484791ab9009e779800980aa1e4c01380b90f1a1e44003804f165606443c786f3112625e44608063014a03ec0788009020f29e459640f191fa2cc2004c97918aa03c401388c1014a03f43c9879101f612044bf885912f61c7c662878d009e1bcc0038b2b03c206440048707020e19b4649814909961b2c53187d505f20d6451f4169859a0b24112414992fa340c4bc85ab075e049e13b8a62820f101458240fb8afa0cac5d68e3b0f960aca004c027009e1e443c9800881e3001c0f087910f1e2bbc5788af71dbe11045758a5d0af205e419582b280c702e43c6819103c2018c1ce91bf0b39018e02789910172180c3c791030f1a06440f080b901e21e4c0138791000e013c595878f0de6224c4bc88c10e82275c62a8f1b01f615e403182f11546295c553833300861a743fc91911ae9018e2bc87930f22001c02789d703c21e340c8878f0f1229040318a43039a0ccc021869d230235d207dcb090f124252078c7911ec1035e1b18e36817302e441780270f1a1e44003804f165607840c887930f1e01547b5896f0fd225e44608cc501e2035c4eb40f1905e3dac01391b081af25bc02a8f6101ae1e248118aa90af246e4331911081af) (ReplayFast.packedGroup 6 0x63c0aa839d0676375c1eb83db012f095415d40418f3e0062012c0190f3e000c2c8877b15ea006400780251e7e000c2c5877b0fa601044118c4f0eb101063e987f70ef62b0c00185910b1a133c79f805500323eb4534830f001e26b42c58b5f0082028c6f085670f36105c2928b5b170e01c405080b31e862ec40308b5d138618ec23f817b0f5227547648b65013217e41e0897901f202f404b417b92b62ffc3cb90d281471dec5af8f3f00aa3eb4534830f0f462c245d7895f12b625945ff8d0304ee2d3471e8ec901662d945d8839d1b521f82020c77b16be3cfc02a8fad14d20c3c3d184bd02c2148c5848baf0aca257c5a681b912c900963bd8f3f00aa3eb45348af5061e1dfc3d18359189a0ddc7178b5f15ba0a540b0881b06862c245d78fa31199006679f80030b161dec3d18055165e00642f1842f146a204c4a28c4f104a25cc0cc853f0aee15cc3cc8795004900663bd8b2f001e3cfc001858b0f46015400c83770fa61fdc020883518161c6c8088b4d0aae2d7c5b28a6901462b0c18080c50882115443a8cb912ca2d6c089c7a9018f08445e240a386ee0dd476d8f9d075616945d88e8f088a3ab2020c0191e7e0ddc3e987f70ef62cbc00786cb00061e8c02a8af501462d7c08988131d922d342ab80c702f629a40208799158501060c782fb018a11042b7890f10ea13e443d88c712ca03ac15682e31e6621740fd804082f70ddc0f0411381461dec57a8f3f06ee1f4c3fb81e10ef62cbc3d18a6901e2059c56181130fbe25e460d817b1e65044e3ec8cb90f3a2d6a051cf3f06ee1f4c3bd8b2f00aa1bbc61f8823189e11640598b6507be028c53480a515860c5c51282e91d59028e0f08f3e80333cfc3bd87a300aa028c409871b15ea00643fb881b1ee22d7a00ccf3f0f46028c409871b001e015400c82c7097a044c058852882271dec3d1881301e21e6405b40198ef63cfc3d180a310261c6c57a8add165e003c36589ad000601543e4882510462d342ab8b5f018e082c46e8915124624f44a7817d1ba6072405080b10166128c27c8a6917620c3c0c781db16ba243c43a887b12ca03b40cd8f3302261a1400c420b8ef62bd45978f3f00aa315460d820b22ea29a405b830f0325082e3d18b09175e30dc3d48b5b05f61e74561417d8ef62cbc5af80c715ea2b744d68f3f00061e8c02a88dd122a248c4a78dd30392128c27c8b09041605f44ad8c530f7a076e2fb830f031e0cd40ed420b8ef613e45848af5135a3cfc3a2820b14d20c3c0c781db87b6076c1ee420ba2ea01520e4cb5f135a188c31485af0302063c0c38a69066a1d4c5d788f51789066e27c874316123ccc3de417d8ef62b7400189151ba6253c49188cd165e2d7c0638af5135a3cfc3d1817d0946066c3a68b89178a1e7482c80b683371d2419a87a9072e04441e7834282fb188c314874f0b5e052e0c38334818f1dec57a8f3f00aa134426684c50a5e242c62a871f124604643a78629161208340c0818f11ea29a2051c77b15ba2cbc00786cb135a3cfc10580a316ba3c243728bb10fee1f245af80dd12f225ec4518c550e3e052c0be80c709a21334262852f0f4a1d2a0bec77b165e3cfc02a83ff0a5e14dc16a82d10a7e1e9c3d2855701e202ec0da832703360e0c544820d007208020a5c77b1e7e003c56e820b01462d7478487f701ba25f46818977115a1f245d88b2f000601542538dd10216055c0c08605169a18cc2e740dd95ba1f8c4fa90b71db62b0a063c1350006120c47f88f9115e014448082a1113a25dc4bd897d112e1c7c68180c7068e094c1a140c7821604442c7815703920604386829b0c0a24ca051c7d90ef62b74597800f135a3cfc001877f0f46015423f847d08f6028c6268c3f1816313c09a912f15ea42dc0ce8b4d0aae1cac1ae815511be25e44bb816d14d2230444b80dd018e2b0c088830505f6186c0ec82188147000c23d847d08fe1aa43ec877b15ba2cbc00786cb135a3cfc3bf80550a322d7c4c48801196625e44bb8897115a24ec08986b3022a08b4117858f041e03840a5816d02fa031c131887d0146025a0a5c5b302822d340a58215906a3102107cb2f135a29a4078802908a9082e3ec877b165e1b2c4d68f3f0006015405880b314d203c45d88c3f16ba2d7c4c4847f08fa2004659845512ee24ec359822d045e00a20f0c055016245d429482d520b23a2413580130389031e0b68291068e08b41178219018e098a0cec77b15ba2bd44028dd912ee22b444b90b7135a000c0a583410b1e04520aac803000611ec23e877b15ba26b457a90b7061e063c395897912ee25f44bf8c1b112e340c42c87a90c4a18a41eb83db0b1e0d741bd8749068e22cc481822d05521a2427e400f9e7e234c001858b0ef61e8c02a87cf0faa459c3fb835907022bd4007858d0b2206747d6816114d22c242b1830f02aa2d343ac8ca116be2ebc431827682ab1dec56e8f3f0f4601547ae8c4f16ca2ebc85b8154833b01542178a351eba204a007c77b1e7e1f541c088d30f46003c14a90b70f32204a0cbc57b0a55064e3d18c1b0f5205ee3ce8b8882c3106c6f0400f80061dec79f87d507022bd41ac87cf0fee234c56e89ad08f2003c5b28dd9029625dc2c78897115a0d0411381150d8e2d72007c0030b16003c3bd8f3f0faa0e0457a83590f9e1fdc8b388d315ba)) (q (ReplayFast.packedGroup 6 0x44c3fb8833106a2e2405589c70f3a09640628aca8227001c02a882b18162e2204bcc0b175d009600080b9000e2d8402a802516f23e94409811316221a043338a9116d63dc405c80551dfe00045388b111f4a26e416287c108f21fdc418883316aa03744f08afd031e1e74565903d05f230244bc897d12fe2304681885901820b7c31284ef09520f6c1eb82730282088c1bd8096822702e40038055000200945bc8fa510262d840898a910cd21e6c5b5411380aa159c05c800116f23e9423c81f71dfe29c43cd8b6b189e2d5406e879f1ee2302c565903d0fee029457e82f9181202cc0c7897912fe30fc460885901820b7c1ed83d70c9a077c12a835905521f5445885ab043213147c040dd96aa178c2f38caf168d032e049813b07ad029602a852500a61f2c0e182d4804b001c39e802481470294561404b85be0b840e781d30192032c0254093831e305431284a3098a157c0b8832c80db21546648c1680031de43bd800116c5014613e851a809b13e4341897b12fa1c7c681874b04ae339c27986e10b6601444a1404180aa209c47b87d10baa2fd200cc4d1099a0c7a001c94f12461a0c005814b19210006001858b0ef61e8c02a8f3f135a00042d585d500a61734717824f169a01b45978a350aae024c57a881d008202c400c8b5f009a245449185951c7e18145de862302162c240c0818d050e23d42858a89178a28a41b98ac303a61ea414a8bb8809b1dec00c8b5f0082015400085cd169a024c57a881d00da155c001858b146a2cbc79f85d51c5e16ac3d18c1b009a22b44908e3f0c0a2c240c088f50a162f1451487a8809b01343bd806d165e015400085cd0aae000c2c58a3518aa14c429783ff099a230479f8041016203845a6809315ea014c12785d51c5e175c2d584790b2a042c6dd837315ba374c051847b16ba2ec40af90590a161fca051c163135a0c14392816d10fe033417d81d9197501363bd806d165e000c2c580550002173451a855718aa14bc1ff88c100322d7c0208b4d01262bd440e8053049e3cfc2ea8e2f0b5626b43d18b65108605ec0cc897712fa2d744568d0308f6165471f86051b762c240c0818d11ea05b42858a8904c63d2c56140199e7e015402080b10ef600042e68b4d01262bd440e806d0aae000c2c58a35165e014c12785d51c5e16ac4d6873d1f4a2d9400c8b5d01462b7406e84df12f225dc25184c518aa22b42978dd307fe0132020c77b00aa00042e68b4d01262bd440e806d0aae000c2c58a35165e3cfc2ea8e2f0b5629a4020830f098e248c490891f158622b45ff81931f4a2d9473c872b15b9024e02a80010b9a1dec03685570006162c51a8b2f169a014c1278f3f0baa38bc2d589ad0f4610ec5af8819022629a40ce809316c906765348b4d10321e8c4138bed04ce09ac0b783ed05de0c845618bc512521102089c05500023cfc2ea8e2f202101b63bd8055000217345a68053049e17542d58f3f0006162c3d1811316be06740cd806d16ca06e4058917d1dfe3b6c5848baf15122b0c17f817c83731dec5a68b5f103226b479f87a300aa29a44ea8093812601d45448bc5176d024e4ad896517fe340c362818b012501b602a877b0b163cfc0cd85cd169a2d7c40c85d51c5e014c2d589ad0f46209c307802517da1cdc5ae86cb04ce098413589d502de0f141778add0f52256c3cd89c300d9066e2e6819a833b1dec0898055000217340298f3f0baa38bc2d580030b1605540cdc7970eb105563bd8af516be1e8c0aa817b0f2e204a0bec81919ce1574431417b8ef62d345af88191e7e1e8c02a87d91966210c0cc8b5c82ab1dec5a6881900aa3cfc4bb897d115a340c2ca8ce70082042c58480b11d06105c16a81c11431044e3bd8055000217345a68f3f0baa38bc02985ab0006162c23c873d1f4a2d943ac880308762bd400c8b5d01462b746ec897912fa2304681804100aa02c456e879f20b20b54465825d17be2d6a020c0411699028e3bd8b4d1006028c75a8d3680331dec57a8b4d1006093c79f800300aa11f423d8019014640843628e790c0e142c456872514d22754490818a81471dec5a68f3f00aa25dc4be88ad1a06165408583730162010653489d519a90066001847b0ef62bd44d6877915ba06746ec835f12ee05b402888ad1276250c2ca81150dc6003e08882e70d650006001858b00aa003c00c800118161dec79f871b070201547d680a3008239844ea40a39cc21d62020cf3f070239843bd8f3f0e362d945af880107021b2c02a8b4d00822b0c76d85a5016609ac5d8806116ba26240b08cb3161225ec38f811880831dec79f871b16ca2d7c40080551f5a29a43d1830100821f8c335897916b6306c08940418ef63cfc02a8fad14d20c045a6871b16ca2d7c40086cb0f460e441d18add181e3dfc315856716122ebc3d489630e3e046465c879b16b5000600c8797000100963cd8b8880031dec57a80a316be206c0208ac3004a3cfc02a80191f5a29a4187800f0d9626b40018b65073a3024665897912ee25f44bf88c1183624ec681885905c2030405e81550aca173c5d88b5d131211fc23e86b304f206ac0004155903629a41878b4d13aa063c83e87a881471dec0208ac3004a3cfc02a80191f5a29a457a830f001e26b4001877f0ef21e8c61f86e51be23e9409a8b5d169a27548978b6508f6) (q (ReplayFast.packedGroup 6 0x131427c80eb055a0b8c04981f911d20ff432441fb82f614b4000800714e211e405c805515ca07645a3879d1596079c0fd8afd2152178c04d85f5189e2e044a2882512e507ee620871b03f5079e0008acb168e2b942968a7100aa173404d90a915fa079c548882b005607ee3fb895883cf16ac296800100aa173404d8b550882241c45685950222374c48788c721522bf4029824f13720bf4238827b170202a43078b7283b701c429241d980aa170c88f417b8002001c53880c502f5074e3ea826f00a506e61f28b3482c7201c6764115800229c45658b370726113445f88c5112e21d41a1835901d2026c4e38cb681d3000402a85cd189e43b47648215039229c200bc007002e3f22025c2f700022c4459b8b55013613d465884c512f2230462a804a802f005c027c001000e1e74565879b166e1e545c089b908f2015484180e90b5617542e180530b9a38bc5a3824f16aa037408a8afd0b022154538897912ee02c471c88c1115a416408482d505de305c2ca8a91144a3ca40e9810b02c61b1c1b98b73009e2b9208acb55168e2b2c59b8b8100aa302c8088b7914e2271c40380c512b2237c12c83911a6e02aa074c001000e420c3ce8acb0f362cdc3ca8b8108f2015407481b914e201f40e48b79042208544b08b5501ba139c7368cb7016631545d88979022907260008acb170211e457e903d0e8223044bc9051181222742f1859f168d06e602a80b103c21df429440e98002420c5658b37170211e402a8f6f22ce1f5446987f700be0d641c08ae51e1a2bf481e8b7301d22a440b38a7100fa11345bc88c119b903a6000908300aa1f541c0903d15fa459c5b08b37170211e40468b79189e045c06e81b8802f0004003879d15961e6c59b87951702015400b8a910172420c0748f6f0fee072453880c500fa0bf45bc813d0b9a20d43ea88d315fa0d645728fc5183e26620e4c0551ede000459b8b8108f202c447280dd033a45d40dcc4e703262c420cec05500a61f2c397419380aa3dbc3fb8acb17021f54469838113f22bf481e897905ee230462a85fb0097378c02540e98002001c841801300aa03a4058810922ea3e1a084c05508c2014a074c001000e420c0098acb166e2e0402a8a71018a01f417e8b79027a173410a8afd02121d0458889851d12231401d8529111203a209ec00114e22cdc23c805516aa03744e38807196e11c462a8ae512f2329408ac73516e5005e00380011f92079c00980070f3a2b2c3cd8b370f2a2e0402a9083037e292c5388017008e04241c0909a8213001c02a8b811596420c03e8b7915fa40f482887410b0223045aa89790b9a0abc72a916706c21bb45b9407d989e302c5aa858115f9005e02a81bf149629c40d98221043e005c190805315fa01f47b2858110622d52033c22f0609003e000800f004b001c841400f8172000402a800716c2009459b800f170200d47d28b4716f22ebc5c489d9178a19e401580670f3a2b2c8ba80931d9215cc4128e2f07122432049c001166e29c40628afd05f22d5404d8271138e063c220856f121e131443d88c7055a3e22033cafd00aa16ac2ea85cd1c5e2d54138879d02262b2c2638a70801f02e40038001004a2cdc5b089b908f201543ec806715fa04245488bc50cd21a045bc8b6b1622045c09e85ab0b86014c2e68b47049e2d54897809b001e04545728dd912ee25f44bf88ad1a0621646e98093173629c2049c29d012504560008b471c5e11e408a810b0b2a22b44bb8cb102f71e74565411580aa18ec1b98c9f00e1003e01280010172001c02a813d0b9a026c03387d9225e2d54029824f02122f145bc85d7187e170c5a385ab08f22d8454886811622045c717866916d62bf459b8641137214846d68a250e162dcc23d800f15ca3ab41b983910216110c61a400f9bb225dc456893b1ba6165408a800f02d904f605c805508f200040038109178a2de45b08a910d022c4408b8e2f0cd22dac330813d0faa01543788c3f01660b54045813f00aa197c22f8524827b001c5e28b7900aa1f5461f80b30a51045e2ea86ef083645a2084c0010172001c033802508f20154084835906ee38bc1c48ae5094217540b38117027a2ebc20d85730a0e385c3e484c0827b313c05c4117800229c457e83990fb22cdc4dc8b55225e026c4e3818f186a17f44bc897712fa315444b8d030a5e0d0c31283ff0b1e04f408b416780aa02c457e83990baa1f6459b88e509ce14a45aa912f0136106461a897912ee292c62a8897037e14c449283428213000405c800700ce2bf40128b3716c2015408480c700022cdc05c8a7102de2c444c2866716d61e74565858102ce2d542fa8e07168d05be000847900aa05bc2b98b550b022b2c18b8cd305a2014c059851f187e45a4030416f80aa05040f88b550b022b2c0a5c31719a6014c3ea414180aa1bc461f80530ed504260038afd0fb201545bc8baf171241443ce8acb207a044c53885810e822d5446085cd0ae625e43ea8e55113a2dcc0848b4682270154063c0b120b1019e05c80070002009459b847900aa0e0404b80c7168e044c033872707062de45c487f7178a1e740198211159629c44e386c1018a20a2063c381000e01545068c7716f2031c5c4411380aa001c2c58113178a302c5bc413b987e1f5c02982b902dd044e02a8007012e1f6459b803314e2) (ReplayFast.packedGroup 6 0x179c3ef8979198a25d41ff84cd187225ec38f8977127600640078055022a1f543658c93013a2c4403a86eb02c22dcc42d8026822b01542ea807481d71cf47e4800101d62e048288807009e2d52075c0551f921fdc7b78019000203ac57e8321009e3104084c737139503ae02a8fc90fee1cf47b783c904e2173416380e9897a00047e480551d920ddc57285cd0f322394291853f0aca00045388acb1f9200945a38b37022a1644854404f80aa012e2e68214803300045488fc9004a2d1c02a804b0f322e043cf8b370bea00642d585d50b9a38bc5aa850b14e2271c0278afd225e063c31280d59242247c4568bff1cf23764572404f8f3e01547e485cd0baa38bc28589c700021e645c08025168e2cdc2fa801716d6003c23c8c0b1db6326c5bc852100e21c1c7758408803300045c08025168e2cdc2fa8b611f92005c5b589b9001e01540278c0b07020854620901116f2139c3fb8a710e0e006412c831f0ff2030c05f83ff0245013e0008b3717023f240128b47002e2dac007805515fa013c5bc90510e0e30443678b110d963dbc8b382af1085013e0008afd170200945a38b370bea2d847e4801716d6003c02a8c4f1ee2139c89780190e2e013c0e8807d0f921b940f08b7308fe1c3c013407d9f92313c0008b81002e2dac23c805522ce234c08b8ae5073243da027c001004a2d1c2fa8fc9002e2dac007847900aa02247b68b1116e6045c3729166809700045488fc9004a2d1c00b8b6b00aa2b2c0eb804f00a601f45bc8fa5189e302c5c08b5500962bf4299806c80fb01547e4804f00a6000400b8b6b15222b2c0eb847900fa2e0438d8afd01aa1bf437f8b7303321b0441287c91762012c059833905a10356152800115962d847e4801716d6003c667854f126e331432288c7129e277482b87f7069e2b9203ec001002e2dac0eb8b610e0e30e449b8bd3118e25ec03e8a9f15f901f67e4800108f2015410a8c4101ba329a027c00115962a445b08fc9004a2d1c00b8b6b00aa01f45aa804f01d22bf46058b7901aa2f4c4bd80eb13e22e02075c71b02120102074c001002e2dac7e48b61159601f45aa81d7004a2d1c02a82f700da2e047d28b7901aa24dc45388c70cf6415c0da805915c90356000801716d6075c007847901a9013e000801716d63f245b08a91159601f45aa805f03ae003c23c8055016229c417e804f17023e945bc80e915fa0ce4075893701ab333c06a86fd130d03ae5b58acb03ae229c463884120ae06d47518ae481d301547e48fa5000202c45388b55004a2d1c00b800f0c1e035449a879710ea110459b404f8002005c5b581d7004a2d1c007847900aa179c027806d17a62bf44bd8c0b16f21c1c1b2407d80aa17346278215128a2de457e91131701013e6678d8d0dfa261c5b9404b801e000402a91751d662c4429f856b166e026c04440259f92000401a8b8100aa005c23c87c10b86167c2f19083229a1fdc01288d31c522ec461f8b73038e08cc898897712763ba41d5915f0c02210a012c0550002420c8a687f708f2170c2cf85e30b4e042c01a8b8115ca00943ea835907022bf40a48dd8804b01542e18479215614a42058001210645342cf81d90c622d5457287f716c21e242f185a7021600d45c0801716d626e400786cb0f920094372800d16f2210c09a87071db61f7c565828d12f225dc4bd83a302c607dc4958cc5112e1c7c1a184a30c9207743a682550375009602a8001210645343e486cb0b8611e485585290816167c3fb8b610bc600d45c0801716d6003c5b98d1712f224ac32481b505a9005e0008025000e1e6c02a80eb002e14747e48001166e012c53887950f3a013c5c08acb00fa2de40e48381042a1f5409e82111521005e3ce8fc900022cdc0258a7101d6005c02a81670d2a1a3c2c485cd042a03a429481c91c5e12f47ae41679f92012c075801702ce064c2c48c4f0d4d064e0008b37009629c456580c51f9203ac29f801700aa1a34234857316f214a473d8b550b56014c0f387cb168e061440682d107c62bf20b3cfc901d6005c02a8f711ede1a9c23481090a51012e07580550afa3f2407580550aee00042be856b013615ec29f80170096064c0b3819d870208443ea4167802e0004075853f00aa15f42b5857b0aee026c02581930d1e1e545c08843058e1f4c1ac837702ce2b920c9cb11166e015454886a71f4a3dc43af879d0325012e02a80b1000216ac2ea80531c5e05ec54886a71f4a302c5c0912f15fa012c2858aca80970e74025417b864e3ea2075c0b900aa03ac759805301623cc40ce804e81d7001c00080eb0f362cda075c001000e29c405c801700aa14b407589c7130a173462782150d2a2de457e8a9106160a943ce8acb02f62b941c9844d118223740fc83591c5e0e241ea85070fee385a0fcc00701d202e20bdc37701d103ae3ce80b903f60ddc2968001000e29c402a8acb01d616ac2e180530b9a2d1c5aa809b0882241c4568595021618ec02740eb8002001c56580b903f60ddc0bd852d14e22d8400b88d320561b2c5bc80eb0e3608541088b8116aa026c5488cb705fa243c62a88c712f22f2439a839116e63ab45d58f7f0dd62894399904481d71f4c3fb8001159629c40e4800114e22bf417c8b790a5a003c02a8519006a3b245a38b55013611040c78907121e15bc615887b118e))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c1eb83d504a2025400441a18d0a08020cdc351047a014a0c9cdcb0ee1062e1b582d505a20c840e24027804e10e2065c5d7019503be02c80ee830b285c0ed40f998a6378c2188bb30a6a1c241b740bd9376030405e80f8810f090c11e8087002a121c737868682df0eb42234073800e01cc5a34169981a076a021c0330af6010c8ba41678e0a088a0b1cac3000e43620a7c0010b250506407827100aa1fdc0a041499ee2420a0a0cf71210904f63fb8f7082634564745406980d222da093c00110c9048e44189ba822b049c58240f783722d4a07ac0010b7d025e3bd8b0880c72bec17d8ac8809b35e4077804d0f8e2ec437580b300c614a420f801300ea2582031c0b3208901360778059070235e43fb80970c1e0adc7b58c0b0d5228343ea80c300a6018c12e823707da07d408a89e1008e03d4409804d21c225e460d81091ac61ea2026cb2b01ee013208ac32305ad044e58387eb169d04261468ae481ef366407b88aa80c703bc60582b70c1e0e043ea85d700a6404408481131db6283402c8d790fee3dac35486c30f421bf4409804d9fae27842d5804d16f22c445b58a71168e179c031404d8f821dec5af819b167e26b4584804d21a5044e36186c7107e138c0d0801521be0a2416583ee8213183c60586c30d8e40cc6a040598702183c15b8d791ed6302c08480591fc2014c11e8d37078a0f8c0a98c6880b335e45d886eb1ace02cc03a83e300b2289475641098b8606f400640979ed6025a07bc70707e103be7b5908481d31dec07840d58bae30fa065c5d500a6170c7a88f430c75030e2ea80530b8608ec1db40ad9eb6152c052c77b1699010e0218327015a14e202bc86100ad01f603d8077019d00663ca88270fa2019405280350032340407787372105006641387d30fa2019403e80a507662b2c1c88b7316d600d45bc8d0101de272c177801915220c84841407d80fa0296764805480fb209c0a78b7316f22dac37f8035168e2d541208aaf06460c541908a7115962a443378ccf126a21d42208c9c80cb209c032406da09e04c484b405185fa0e146648d9c809f37c40f8403d886216d2012c0250ada152452f402791e2015a000c007000100962a6856c80331dd47d5400f8bee0e6a000c001001e420a00bc18d030e0d6a007c001004a2d1c00b8b6b137211e402a8fc90032009c5bc8fa5189e3dc46058b8116aa1fdc57e85e7001e045c717811314e205bc0c78b370ace1e7c0528141159640f405987d510aa0be403085ab12ee25fc036824f01aa22b442c81df01961652007c001004a2d1c02a8fc9004e2de47d28b81189e2d542f38c0b15fa3dc43fb8019001e0d641bb87cb0f922b9403e83991bb23bfc4bb897d14e2278444b8d03031e0d0c2c78624801f015400c80c7001e00040128b4700aa3f240138b791f4a2e046278b550bce3dc43fb801716d62c4407b8c0b15fa006453889e1009e2b2c01e8a3c809f015418b91a105a2014c0598041987e1f5201eccc51182000457e818f1702179c4dc800f159640f442a82f900a225f44bf80c11a06216411184a903160f5c1ed825502e1009e00c8fc9000200945a38055004e013c5aa803d1ede010457e80e914e2030c2d580530f96468456580eb830a3272061c0011f92009c01e8041009e03a439e802500aa1f548b388d306b2030c58881610f322412061c001004e00945a3804f16aa005c5b580eb1f9200f40208afd01d229c42af80c281d301547e4803d1ede00040278b5501d600645b0801716d6003c23c8eff166e026c049917516222e3c27c84310796322c37e86c116e5024e05880530f9605ea01ec04f004e00647e48055007a0c8438d8827021100f63658001009e2d54075801916c23f240128b47002e2dac007805515fa024c05883271dfe3c9459b809b00a645d45888b8f09f210c476f890b18aa244c38f892308b6103c648803d0c51024e0008afd01d2113c0278027003200945a3879700021cf40fb8093236503a60008a71009e2d5401380eb004a2d1c00b8b6b16222784061c09d1246315476f8c9c813b13e418d404f804e3f2400080551d923d740278e2f01d22bf2013c0eb0e7a00647e48001004a2d1c00b8b6b001e01545c08707004e17340278afd013a113c608869f166e104c2b28eff0a46173c538804701861f5416482cd02d208841428e74818712f47178061038646841338acb043e0be40e683c0813b00047e48027009e2bf402a85cd0c3e005c5b58b810e0e03ac00c8b61004a2d1c4dc800f08f22c442b9917514e2030c36581151c5e048c20b809d166e104c1b08071049e070c8d086ed04c206a4565903d16e60f143f08c9908fe11f423d8ae512ee10dc182889711de0dec684409d8e0e17d4743897912f625f4662809d12e9048e2918054822b01542e685731089030e2e691670836265204ec3ff099a1c7c383874d013a1d2c15184a309f6240448188ed043205c421b810d03060e84061886c804f000400b8b6b17021c1c075873d003207dc5b08fc9058a00945a389b9001e015428c8b550bce1f7c4bc897712f624ac66288ad12761c7c61c89750dba13340138afd108606647b78b730d9634845f08d4f1926027411381ab04620ff432481b503760f146e98ae4804f00647e4838102263f241c08001002e2dac5c08b610e0e03ac0128b4716aa) (ReplayFast.packedGroup 6 0x6441cc8279047e39ac4bf8859050a095403e810d0e76098c2bd8243031e28fc1ec8d0506160a6427682870d361dc20f7c0fd06b2042c1a1417183220a0407e8399066e1f541ac8141050a06540f081ef0696042c3cd825502e230d20f7c4e107d6064414080fd07320504142832f04aa30d44bf885903de02c417441ef86b20a041218a3f0f3a08420f0c34f218a01ca0e4cc8f18f2442c1a5419583220a0419b87d506b205042948525028e0cdc039810b01ba03f41cc87e302e325dc44b82b2828f323c2578deb03de0d2c8b38465028e32aa09cc33711a61e24124410d84f208fc00381f3080d035e2bd8c2080d70504164800502920a1436581e101ae01ac0c885e705020e7c3f38977115a053c09c80fc80d7035c164800503c203f4142814903220504365806b021a04e62d588d305d1043613c85e70fbe25dc456847d0b2501ae06b800503c203f414281490322179c0a08281059209e436c86d70d9a0a0c3658139047e345c4bc897712fa25fc66288ad1a0621640b8838b00d63e040ca81b909fa240410c810d0b2901ae0c6818700d5065633384530c9d05c614082830b5616cc3ea88d3032a05c41ac8249116e088c1d0818703920f6414b82a882730b240f080fd050a05240c8814104f21b6436b86cb045e04e414281910bce05040f387e6845f179c14082830b5616cc3ea88d302e20d6411183a1030e1f9c11788e281af0a140a481910bce09e400386ab01ae04e42cc82850bce0504456874682731e7415f40d784f21aac0a481910e26001c38882c9000a078407e82850bce050414086d90dae1b34141810b01ae0e441d08c0f05ce092411788b102da16cc0c683630272164c48a89191176216465e827481af0a140c885e702821b2c3f1897712fe22b442c80d717ee234a06bc2810506092406b822f84921e7415c40d78bce035c0b88223039232b42c941e1850a05240c8828103c20bda105c341068e0dec13f41e1800205240c8828107320a142f38141050609e436b86d9068a1f9c4bc893b115a225c164817d0d961adc2c9822d045e16ac2d9820b0b321f540b883fb02220cfc11182e903c2130c717826306b6045a1a2c8ad0bce1c4438986ab068a16cc0b88223022216621a2c7110e261aac2cb8111021e01aa17bc9770e5509fe088822283c31b5c36c817106820d0c356822d045e04441828223081a10a4200414982fa0b2441183e702920012007c17d1f5e28b42f2823113862d745ad8a6908661b4c3688435001d06ce2b3852482fb09e413286cd0469059e12581b28007157440e84f90b76000a08cc1e11241000e00187030231005e36986d1031a005c0b8816680ff157440e86830f522594681800b030e05f42d584f90b7600d4279896710b2256c62989630e3e1f647d7842d06ce0d1403f827f0e7d0aae514826f05ee0a1a153c2a7055503c610880f0813b207c04e42f9851a0be218dc5cd06350dae02f8e4486d312ec0214253904e094a008c58b00210d962c5884e825b162c09641338b1604ca1b0c58b09390d7e2c5849a86bb162c24b435b8b16127a097c58b025d0d462c5861280e7169c039434f8b3e01ca1a5c5a300e5047e08f80728677123c03943398b9201ca08dc11b00e504860908072866f170c0394333891201ca198c5c700e50cbe3068072865b1804039432b8bfe01ca194c5bd00e50c9624980728647125403942bb891a01ca057c73d015d03c615d855a813b157c04e40b781e202da17cc2f90c410c7e15d83b086371f1c4e54179903a05e2184c06d12950c1e6c7826e839715cc0e541c99016072208cc819023105f6341817c810b11bc0424029934a00a2181c05f06e50bfe2b3846c84a70e044104245904e1cda112c22504a5021e122808681e303c411a406380c609920b0c5d502c10be67c6825485eb275411a42f184621dec7f842eb81660882003c0071b79050600381408293001c0a442e9800e4212172c0070cfd026e003809a81bb001c06e4019800e0062126c00704990426003810885c7001c27342e1800e414216bc007175d0b3600389848597001c6eb4271800e09c2164c0071e210b060039056857f001c81e42bd800e346215dc0071fd10ae600383068567001c7a2406d800e01b2157c00720b50ab600383368543001c7ea429d800e2e3a14dc0071fc10a5e00383088523001c707428f800e2782146c007138d0a260038338850f001c5484285800e2d52141c00713710a060038afc84f7001c4214279800e2dca137c007159509960038b7884c7001c5884259800e162212ac007166d094e00385448493001c5574243800e29c2120c0070f4108fe0038b6a8477001c34f4235800e2d82119c0070d4108c60038b88844b001c4e38043171d088629285290ace3a2210ac4790b2d08460038f7315963cbc57e420f800e3b92044c6670111082e1828598806b00d403941fb9b5e2bd20fccc310fc507c621888d080cf08ac03341af835e35b20f3c97703c322b40a741df8c46189427c83f483bb1aec47941db89d2137431b41d9897e21120ebc4790b25074675084588393061c1d083d6837b42641ce8db51e5903f607e8ae4832306445c040b588fe11ec05a41bb8e0a44220dcc1711d8902562858054803f0e6400f83d102e209441a04009872625744ad8967112e2ed442c86470682)) (q (ReplayFast.packedGroup 6 0x27c0a68101040e0bb43cc8f9b078604bc067834e826300f4107830d0ef62a22092c41b032d038e472803d01c60c3c5cc40e381c600f208bcb99061e038e3bd8a6881af00f403182ef1c5e142c16882cf016601840e18130819b02cc61f403d80c61e6401e81410117313c170403d80c60bbc08b80bb007a1e2c058850b04d238bc0298ddf04aa033404582ed0f3a1e641c890ed01ae08fc0c8828518b2098a066c03d0162018c285878b04d2014c6ef8255071238bc01680e1022e02ec16c82c503ee45d40df83130a52232420c887f0122027c0668159025e00d40af403d8502018c177824306160a1c112803d1c5e018405982d0807b0bbc031828104860c2c143822500a600f416882bd0a5214941bb84bd01fa04947ae879f04b100f602e82ef00c60a04121830b050e089402980e3059e06fc0b4803d03961f5402e8c3f0f32027613d87d2807b018c140824306160a1c1128053001a09e43ce823f046a0bbc1318667028a30fc0a587d3013a064413d803d0421052e03182430f3a08fc11a82630cce03f4092809d806a3b2404e414580c60a04185814b050d038e031824306ee03f40a280e308361e64092414586ee03f402e806305021e7411f86cb18ce2ec413282790dfe1e640c880e5873203d2071c37701fa03cc1ac805d05de018c140824306160a1c08b879d044a014c07180e50f320644092839902c209540e58285013630d44be897f1a06216431483d909da0a6426087cf04f61a6c10d877103d20794271807109161cea092c28103220e6409282ab04a904960c8826300c6045c3ce823f01ca07c40af41178502018c0ca8117050e0c2c121878b0162142c2bd82691c5e014c0924117832a08d4140806305de089402991750f3206443ce879f057a095405981cb00c20a340a282d304f61bbc08b87d511360aec0f742d38fa62f641bb81e0857b0b44294841b1c5d0656031879900c60654158c79f04a90aae3cf806284e307cc0964225870e4682003c00701e906560c8828100c60bbc296815f028a0a7447282cc828b115446f8391073203f41bb835305a20b3c0a281530f3a0034003415f832214b411a828105de0cdc0af80b30162090c1858287032a313c132821101fa07841cc84790c5e09e400682bb1c5d0846059833706ee3be415887d30672018425984190c5a0d3a0cac0b1066e096415e8deb03c201cc77c862b11a5057e19b852d05de0b44292852906ee38bc6f584bd00e60d3c3e781770c6209ec0ff86c10329018e177821101620aac77f836911ca0db4112817b00a614a46f5813d06ea0a04137825501fa0b4c1c9806303220dcc46f817300e5018e1ba82d304220aac77f836904c609544728285050204f4058817b00a614a4205822505f63e94298806305ae242c62a871f18c2248c264815f047d04f609e827085a7084415580b102f6014c294837d1c5e106405d82ef05a606fc04f810b06b23bfc472822505f60db41b4826f050a095413180fd02820b6c1b98191006a3e9403182d706860de4467437d84220bbc71c417b870e05ea0afc26309f200d473386290b560f4c29486cb00d637ac0af437989f2215c6818e670c5216ac0c085290202102c22e4375972e083a17dc09b04be0bec2c3437385de08441b682ab11ca3bfc058820f172e09bc04d8c0912ee225c07e8e3906df0d647178d090baa042c294841905a606fc04f436d86ee38e21b3c36901621c740cc8e4f01260d12155c2ab17260a0219ac33711ca45d413d82bd1ede12f416341eb85d20e040f587d48313062419a43638a4a14a431884af069d0276142828104ca09e4035823f0486098c37f8c93129a255449d8d03013a28020a8c6f700c2014c29281510fa90d6e17483478702404208dc33706b2187c3ec85e30bda0d3c1a58347021609ec1c08bf5095e14a46be8d9106862b5a07bcefd180e0cdc1ad811b17ea1f8c3f08c350bc60d3c15d81c70f3603da08dcefd02361f8a0f6c417193d046e60383371dfa178c2f6834f0696046c0f680f71dfa1e6c48b40f781ee395459941ed866e00340a2834482370cdc3ea834b069e3bf41b1800d0dda0c9419186b90236051408f862b002a14a4110845f08d240dc0f6865e86c711e477e89170f363f7c07b862f16650d6e19b8efd0fb209ec62183478f9e1f4c136834f06962f648d243459bd614a20fcc5ab066e179c0fc8d96867f1fdc3db806c843b12c41b0421b8436087434d804686733d9c03841eb85de07ac71c828705fa090a197c80711010cb62f1834e865307645fa42f789721442153c32d069d01a62f985f10fba1d4412b8df300d20a9a173c2bb069d0b260908072857325dc000913e807b14fc2b2803d04a90ace196863685630ca4469417d84b60ac40ba406b80aa01ac36582c91cb605f2035c06b04690aa62c98d810c490a5e1d180fc84ff098c142828304aa0a746f184f3060908be19c822e84eb11e41a7422f866201820d7c355203606ba0f9c077035e0212035c3e700d505263e887cf06622fd2035c2c902fa0014605806a827305dc097406b8592001413c8149032205f43658281028201ac19b87d506b204e407e839902e208fc7358977112e07bc2948525028e01cc08582b283df064414080fd0732050413c823f1cd625dc44b835903c2072429181ef0696138429d85e30a7e) (q (ReplayFast.packedGroup 6 0x9541bb80fd07120e1c1ac819101da072c14240ed8732432461a408d8162049201fc7990332064401f81050f3e02343c580b10aee14ac6f58bf2811b0954132826304861e7411f8451057607841b1403f81fa06441cc82850f3e0954131879d18b208fa01dc027007600fc2e685730b9e003201fc0070f32001c285824305020a140c780270332064413d86e50faa16ac19b85e70f3e0a34046403b800e009c140802d007600fc2e687d5001a1bb437580b305aa0b4418b81c501cb004c78f403f83321e6413d403b84c6142c12181051f4a1b94142828f03221f540c785ab066e014c2f391a10c4a0a1c491891f007622145ff80ed0e561f8c05080fd07222032013c0070f320a04035803f0b9a0a140038053070e009c13291a105ca0a1c152833704f222f40c84027807e17341428281000e014c1c3850b0486063c13c83370b563e940c885e701ca113c0868255051a17f431282a91246247c23f847d18aa2ffc69981e30d8a009a086c79f000d0396142828f011b0464312403f8502001c01f810d011a0ddc07e879900d609e414081910156039206bc1bf218502367648191015601ac13c80d7046a3b240c880ab04f2099419e8131050e3bec046894d072224ec8c38eac82633b2418b8225218606fc1688339189207cc0968210821b313c01fc279000e0a1401f80b10a16377c717823504aa026c0928263021a099416b8799022f0cbc0c8410d846a0a140038fa503221e7408640d781ca03f201fc03f04860a140038281005a035c1bb811702371e640c8411781fa0d6413280ab073228fc46d88d9112e2ffc3f285e70235035e0038799013a00fe1218285050200b47d28191007e035c1ac83771c5e03f40b08399147e35fc12a40d7807e08d42278fa503221cf414282810486063c13c800705061f543788c3f0dde04d405982d505a20c5c14381c5144a004c110825501360a3408b80fd1d2a04fc3b080d6822f37644bc897b12fa31540db8d03095218a42f581b881af03fc1aa8ead02420e441b083511796234201fc2791f4a064414282810486063c016803f06b20ddc71780fd0dde0e6451f918f11b208fc5ff872b02e100fe01f82590faa1dac61f403f800e1f543788c3f01660bac16a82d1002626aa003c0d711ca001c06b85cd007e15cc0c280e301eb0e1c1c481ca81c7003405982d505a206fc144403f8486001c0cc80d7104a0afc0c885cd007e09bc13180e3016600345d883771c5e03cc07382550522031446f80eb85760782073c5650a4605a46f586c10f360a4c41f819f03b5038e13188250322173420982550522031446f8df50a5218c46f5834e81af00fc1328007033209bc140827b01ae038c02985d70f96024c14382e5054a25243ca81b504ba08fc2a786fd1e45038e058828504ca377c12a80e31c5e049413180350a521e54205823f1dbe377426440e3a2ea1f54006805b0162031c4a481c500263e1a06bc03f000e066413d8035050a099413782810486035c2d580ea81af00fc003819904f609bc14080c901fa1e5c1218255051a026c85440cf801a02cc292879704b103261bb88d3014e003437686eb03a20694059828902ae0f7c0df811d0c5614a43cb841704b100fe00381990d5209bc140802d020a3e94372828503220afc01f80b1019216ac19b80530bae1f2c04988550bce0a1c4bc8977118222b406780fd05821c74791825d0559033e11e830311e6042c10a8f38819302c4142826f11a6459c3ea8ddf01fa04941ac82550136328c091897912ee25f44bf80c91182315444b8d0310b20b7c684834107ae0f540d5818d04a209fc0ad403f9f4a0afc0c88007020a0a14372826f050200b412180cf007d019e37280c303321f2c0298509055a054c126403f84de234c8b387d501fa0d6451f88db11b2225c5ff834310aa042c15d8072800f09bc016827900d6001c0c880351f4a00fc2e68f5d1d9200bc4128941067a0d6471784a1097a12e402b80b10db5015e14083930506090c70b85650ae60954131844d117e000409b889712761ad42158067068500fe00381911f4a09940358279046a09bc140802d050a035c2d58053070e038c07080b102f60a1c17282a501ce113c2bd89490a4e06d42058649125a30ac4538859129a08046448ba3037600fc278805681cf099414382a505ca00d41318c9112aa340c7338c9c81c7035c2d58285000e06447d28265006a09bc14080eb0485035e00381911f4a01ac13c833d01ae02c4071812506d60182071cfad04aa0a147d2826504c633cc3ca823e81af001c0c88fa5067a0a14132803504de0a04121818f01ae095404d84410ade243c27c887b04c6039c050836b00c2106c29440d7800e1e5c0c8400780d609e41378281073a001c05580f4800f313c1378281050a001c067c5ab066e21542f381e6800f0a041378285000e09542c082431eca033c3788c3f0f9245d4068c0b11d6614a474480130e52071489240cf84f20a041378285000e09546588977112e25e462a88c10b02090c058809b073a1f6411a8283005a234c8b387d501fa12840928359182e098c14e8d09068204346f181ab04560c140b84007850209bc1ce806b04f21e6c003406397b63ce201ecc3f04f500b601e811701ae1754071805d00c60bbc3c580b1005a142c7d68131037e14a4257841901a2) (ReplayFast.packedGroup 6 0x1e5c0234011804e014c01286ed033217542eb83370b9a001c016827b002202c4285817b076a00540318fa71bd62fcc4a4406391320a740a040159a6e08f41818085051604b41ae8062802300940138011002a1e7c013801100f300ec029401580a61bb42e682590a4e37ac7be8bf305a90046012802700221e7c01380250022014c37680c300e20fec2e6828f033209ec19b85ab000e00b4033879b113200f44ad896517fe2ed44448d03003600540898c070692189200ac89916b2299c5608adb07ee2d3c26a80bc8023014c2eb81990b9a09ec37680c300e2005403c841d051e1cf435483370b56001c016809701ca00443ce803d0896257420488ad03ad00462e6833706a2014c2eb819904f600540d3806701b60efc008817e802b2f6c6ae8f23092208dc00a4097851e2d645838af3165a299c5a6867d1e6617d42fe895b18a63b5416e4025804a1e5c01380251f4a025c058805302f6142c2ea85cd0a2e0b5c2eb83370b56001c016829d0f52258c4ad896517a62ed46298d03014a033c3ca8209200e38647319052819f0c0c4068f3107760ef43f787f1025a087427584271f5e3d6a04bc027004a3e9416b85cd0b56001c016828f0f522594681877b14d22bd45848b4d04ee2d7a023c007005a009c7d282d70b9a0a3c3d489651a06256c5da8047066e16ac04b8159020e077c2f2811504bd025e7d285d700a60cdc065876502a601c43ca82ad047607d410f825b06aa3ab41de812c804b009c2ea85d700a60cdc2e685ab000e00b401280b10a1605ec1da80cf1f4e107c06880a501aa083c42f809681ab22644ad8bff180e11aa068c3df04e20c0a067c3b5053a1ea44ae895b115a2ffc06788990269033e181880d02160e440928b5901ca165202ec7e316b1009601385cd00a600948d0833700ba1e7c012405d805a0a3c00383b50f52256c629896317a61e7406780e280b71dec0fd4025804e014c0128521007500960138053004a00ee16a81c100b500960168007004e173419b802500ba1e6c01d405d804e00b400385cd066e0a3c06880d5008e014c2d5817d02a601740e9803d0362256c06f8bff014a044c3b48b010ac229d2089c5e71f41034616b846b0f52258c4ad871f17fe41042f383e105862b040de87e0804b009c2ea8053004a148420f801300b70b540e1824c804b00b400380270b56173419b8025051e016c12c80470a4e028402e80d0804b0a3c01e896312b625945e98c531a06038c072802505f103962f285e71675038e30b811281a31dec18f405d81aa014c2e680cb02fa054c03882ad0d1e087c32e865b0326102202dc46b01a2083a013c02700b6017401387d50dca0b5c003802d00b63b247d6829d0f52256c62980350f2a0294067c77b01832c245978edf16b5017676480ce80b7009c3ea86e5001a02cc02e819904f6016c16a82d1062e03944b0405b804e1f540cc86e504f6239400680b30826016c02e8007005a038c29285291e3e18cc3188deb0806055c1a7813101820902098c2d7059a1ea44ad8bff026601dc12386c90dfa1dec86940c183a20f7c12682050426077432f4027804e1e640138797004e3e9416b8ec9000e00b414e87a912c62f4c06080c70f2a03c63bd878281830b5c14e87a912ca222406080a10ef603c2086c5e721cd033615780cd12f2306c08640cd9bb2369c3ef408f85ae00863d4895b17fe11ac0988020804f009c3cf87d50fa6009c285808f0182033413d408f88d6001c01680270a160b3462782d70f52256c5ff8145011e008657c8aef00422bea047c027028a001c016850b059a313c16b87a912b62ffc4b1871f011e04c60988b33166a3b3c56b41318bea22746ec90ad00422b8a047c7d5189e0cf436581310f3a071c7438b33166a2cc40478a82828b001c016850b059a1f5462782d70f52256c5ff895d12760cf436587d3028a052c74485290c5a0784038834b09663b4c03c84988297052c1a7807302ee293a0a5c4790f3a071c48b86b1215905163ea8c4f067a1f4c0a28e890c5a0d3c5ee8ead0f3a0e4448b41458faa313c19e87d3002634d40a280ff069a09841a786310c55051619d82a681a30b5c3d4895b17fe052c0a2402781a2009c1078007005a1f54627833d11ca11ac16b82cd0f52256c5ff8bb5028a41042f1814b069e2f740a8415989022b8a0a8c1451142054472a91a9158d054653787411591052e2fa9040828b2ccc55e8b35073a39520a0c7a9026f256c5ff81359f420496603889d165904663bd8d1481a3009c3ea87d304f630fc05980c10de20342060c2590a49009e003802701823e82086c7a90ef629a42b18b088183001c7d685650a46104c059804f008e1f540ec8e8902a2004c13582670f360ab411d821f039a07d4178807b00ee178c17b8f52807f0a3c0528899180e179c4bc897712fa0b2c44288c1115a340c00d877b029e29a45848ac303f62b742d784ef197603041eb83db06f609cc111403b851e00f44ad8bff08d62264603861709fd009e0038fad051e00b43e987d504f6009c61f86ef0de237ac20f80130f3602947d0803b113200f44ad8bff21ce301c196403d8ce21ea201dcc490592042c2f3876912ee22b40008598804f14a429180b30aca00f2003c02d0502001c013819900760ddc71787cb0f9200fc3cc8e2f03321f2c046824302c2)))) (q (q (ReplayFast.packedGroup 6 0x30ac44b893b17a62ed400e8159002a0e4c3ca8208802b0d041a191a9045608b4088810f015205b410c87030d61004e0088e2f000e005401c801500220ddc003802d002600ec2354013802a004c0cc827b002238bc2ea838905760d3c0398177004500560088389070e072c0088013003e041471786eb0baa12841c48377000e00b416b8015082603cc073401591320b343d4895d12b6259444b8bff176a22240ac801b00422c0453a8015159d00863f084d5113a1bf43868aef15ae2f04113820a803f38bc2ea8377057607840104013802238bc00380130072007a01dc03f041d007e016800700220ddc7178013008e12841ac879b0ce20a3c01e89651112006c4b3885912b62ffc4ae88971132029400f8b15160205e453a401f8fc22e2c8ab83d507ae063400f4027804e149201cc161008d004e00880f5189e004a00acae9089a2cea009c01106ee226471785d506b2001c01682d7002600542b28523096a11ac06689170bc625fc31b885903020f5c107401585ae0b3402f87a880271e6c0088e2f0baa0b5c1bb889906b2001c01682cd0f52256c4b38bb510b2004c010802703c20b4c07980150c620ccc183834b00e20b7c80a81cd00ee059a010c5d50a520d8c25e8f6e802b38bc2ea837701e6009c0f082d30c620ccc1a58071202a1a4c03b824a80270b340474011800e00b40088013004202c4285857b05aa031c0da8a25002a3e94764803b0b56014c2eb81c10a4e1e5420b879705ca00d405687a912ba256c4568bb518a600e46ff8e19145a02ec04f810b188d00e617280ad0f52258c45280a706aa068c0b981030ef600e45af8a89041a068200ac0210022031c00980b105aa28942bd850b0332001c01680630076173419b80530bae17543e3827b0382149c00a84170e1601bc02080d3013e04e4097853d02d6118a020c0ad0f52256c5ff8bb5024a270201dc01122ea008601d8799005a001c01085cd002600ec3ce80532342013c4b28d0312b62ffc4ae88ad03320cdc2d5827b0f3e030c06885f500f6164c37e84791c9d00ee0108053007600842e68007005a02840218fa50f2a1e5c0204043802600840cc83370b9a16ac003827b00ce22643bd8b4d16ca02f4603402180421e640108ec900261f543728007005a03243cb82e302c61e54118877b0f5229a4597829519c6256a010c013001a02cc3ea86e503320044010827a80270044003802d002600d47d28ec900f202c4285857b008625240da80850b56014c12781c10a4e105c0488797014a0b9405687a90ef625744b18967135a2bd45ae8b2f15862d7c544820d115a229442c8c470bca07f46918593039e02d2042c0b1011a30ec3ea407980261e6404280131f4a004403c87d50a52106c01d86f6810b004c3cb80130f32004c76480071f4a00b43ca80a100830a3411886108027004400380130162142c01080c71292289402085ab066e018c042879b08d601bc08c40859f4202f4092406387223ab444c4041802645d400840138026010402980630f3e00ea031c04100a60cdc2d580110026008400380632342034414680010ef62d347ef81fb0551010600980110366010203dce870fbe179c59640418022004c010804100f6001c016813f2056021416883170f3a013c0528fa10ef6256c0728fd312110216292852908be0b541688289040a197c120407b80420272020c01100260084003802d0fa61f5402085250a5209ec3af8755082e117c16a80250242047c0df81ad0cbe013c7d0877b12b62d7485b902d16b500960398c8f069500862e685730a49004e009879f00220084009807b0b560cdc0428007014611ac3cd8025017b25dc456877b029e179c5a640a38a420cdc0b080cb02a60ab4038869b087a0bfc282835f0811021600880b302c20184003846b014a179c0aa407b804202cc020404f80de1ea4022c77b05e9009608690b116a1008605980110026058403085670b9a061401080250f3e013c00385cd1f421e6c44c81c700021dec5ae812b0b7d009611c863b010a0d92010c5cd1bc2058403085670656009c012863b069e036415a8c7880270044003802d00260a3403d80a30b560cdc02985d50a4214748d08045017a034401080cf0f5219843bd820f08ee2d347ef8add09da137a067c28d12b625945ff8c531a06025c061868d08e634ca010c0070026004405185ab066e01ec02991a101a20a342ea85210a3a011405e802d019601c406787a90cc2008403740cf92ba256c4b288ad17fe340c06780c281a32d645808b6514ea2a540728946819f04942fa8e7681872cb407282f8817b13643ce8232814702cc00980418082027204bd0e7024a437412f407b8026018e00380478ef611ac53480a3165d008621f81ed0a0a0d7a009c011000e00b42e68573030a004c01380e9008e313c06b82e50041017e4ad8bff0ef60262023c0110b9a15cc0038013004e3e8415085f50ef602da013c1e10392148a009c0110b9a15cc0c280b30026072c012c2390c76021407f814306ca140c1594013805a001c2e6888f002215cc0c280b30396004c02f81c1047218ec042817506ca01ec24c84d7069e08c42f180e91f421ea460088b88023009c029802500221e54003802d1f4a0b5c2e68797053a1ea44b18bd3016205ec28580f0804b00443cc802500f2009a012c0110f32) (ReplayFast.packedGroup 6 0x14c358800f005a0ccc0f04031800e0ba4009806d00621dec17a8a69006a0b94544879d0f3e0c445ad8fdf0f521c1c8bd403585d2001c0018edb0702468402a80b300a60032018c0030702001c2858b84805f000c1c080b3066e0032016c003063a0dc41d588d71a2604841f7919900c20a64198812b0e99001e00382e900aa00961a38002803b000c6bc804d01260672003cf21003a001c6b182e5002601b43bd8ac305ea2b743d483a312b619ac5ff8b5b004a27d200ecf21172a00740038d6305ca004c036877b16ba0bd454487a912c6256c5e98bff1f5632cc5ad80258f363f7a00ec05501de000a00bc337002d001e0038b84802f000c1b887d5001a0b2419286bd02de2732003c013008a001c19b801700460ba2003c007002e0ba4009801d004616ac05e4023800600840ce8240803b000c010801300da01ec09287dd003a4382010c00302c201d2003c01300da000c1b882e9064201646bd835701f631a40298007035e07cc0388d67033a04b411881c7069e1dec2f18ac314d20c040b2401f80060dc46b5819b001a27341a9808703da047200bc2e90006005c026801d87020c840ce8cd300a5005e17482d7002601b479080170ef641fc3d4401785ae07dc009806d00060f244ae896312b624ec38f8bff003a281404c801f01ee179c0348d8b066e005a00fc30915b500764ad8bff12c61c7c0018321070201b46bd835701f6014c0d781f3031601c46b3829b033a04b436581c7002a02ba00dc5cd000620d43db83290f9d004e0098054802f32cc43285e304e900566598e550bc60e441a78f7f1315004e174804b0005004600188350b9a335c15b81490f6e09b44c58bf503c2254a001c00300a9002e2f1800986620b9a003c98b0535000e17480030f32001a001c003027a17343fb8199005a001c01a8fa51d9200bc4728081058e150c1ac89410d9612e425081630012015c13c4009841e206c79040078006022c09e400380121e64003802d002238bc2ea8013011a00247d282d71f5a239414e87a912ca340c4ad8c53176a258c38f895d115a00d407084a106ee000c4cd8ad115de2bac57d8af304be2adc7d784f91ba6002c0ae842d01060e3413e82568007001c01680111c5e1754009808d00123e9416b8fad11ca0a743d4896317a6256c1bb835900061aa400b8b910046005455e839315ad005662980350bca00541c9899315723b7c03f4017800e004471785d500263eb47ad802d00220d640038e2f0baa004c04680091f4a0b5c7d688e5053a1ea44b3885907ae0f544ad8c53006a1284052818d030e3ebc00b829f05461dec392842d1611005e3ca8ff2802b00d42f2899715c62ad456980f900fd000e0108fad1eb6023416b8fad053a1ea44b3885907ae2594681895b18a6258c38f8c1b006a128405285e51f5e061c3bd89ad16122d7c5ae842d002e000a004c20f002238bc2ea8013011a02c41bb80090f160054375834517e500560168007002238bc2ea8013011a3eb400a829d001200e44ad8c5317fe0c641bb801b026e0e4400e80e5003e2cec6ec8ad6803f039430c80bb05da1e740e6810d01822dbc0448b14803b2d641cc8ada8037004c00483190f1600540088e2f0baa3eb404680b107120ddc19a801b0a521bbc0a38025069e053476e807d19a204041768207009100260088e2f0baa004c04680071f5a005414e8377005a2264004819904f6007409b803d0f520d9c1da401d8dd6175415d834f00e605dc5ed86c0801300441bb88991c5e1754009808d000e3eb400a829d016200b4004846b024a25e44bb8c551836225c3d483b50ef60c9c5a68b2f15862b7430c80bb06dd00260088e2f0baa004c04680071f5a005414e80b109420ddc1ac802d066a006c29486ef028e009420c84b5069e05dc2f1844903fe002401e87a90cc20ed43b885b70406291a004c89912b62ffc02e89f9137e2b3c0048ae8802b2394009c0130f3200540088e2f003a05841bb8359000e00b4107877b08d629a45a68b2f01da2b7200ec0130f3e00541478013002238bc2ea84a106ee0d64003802d04b205a40d4801b0072256c5ff8c5300761aa400e8aeb160229745798ad115de097c09283a5145a304c6f18028803b256c6298bff12ba22b41478031003e00fc03d8399003a134c6998ad68077256c5ff804100762c02020c95b18a62ffc0d4828f0062007c01d803f95d22c5459d8b59072a17947d78a2d1bc610b4014403b8f3a025a01cc79d007900c64ad896717fe216400f81251f320f5a00dc5d5004e03ac292401580220e241c381cb189e00441bb8007003627f400a401f94c6296c1148a74803b0e841cf839904462b5c45788b5017e00c200dc79f002500560088e2f05ae004c2508359000e00b416687a912b625944b38bff1112216400d8015003a00e401d801f16022274577401f87aa007c1eb403b8f52256c5ff84d508d500e6531889d14e9007e0c18188803b2df444e8b34802b007c3ce891708d5004e00a80131f4a00447178377000e00b400e8161006a02943bd8b2f0bca02da00ec35900420072011c72d15c50076107828f05ae1ea44b38859003a0292010c77b0529007602d83d6802b004c7d28035002238bc2ea84a107120ddc1ac8007005a209404081990d9612e407a89411c2e058c16b853f0aca1ea44ae896312b6)) (q (ReplayFast.packedGroup 5 0xe041428001050e14b42f687df12f2315466281d51bda10cc38a8055202200bc1468243005222d2004c00310660082000c0550002001660580028003001c007811b001e001c00e823f046a006c12a826500061c1c02a800504f20004174886507020fb48d08075127a24fc0df8053198a25ec0b48feb0e6a098c2b98284800b0154003801d0fb208d400d8003000a003400486eb00ea0ba2004c33700061f545fa82bb0012106c26084db042d003600d80070006015415b809b1af21fdc00e8265047e003c18e825514ca25dc45682e9029e0e046b3800c801f001c0078191002f0ba4008c00700060e0400c400f800e099400e823f001e09e411a801b04aa0154008803105090046003826504de000c41a80110b9a17d466b80fd003e151a007c0070006003c0328190801f006c0038235003a001411f826500061c1c02a800f00660ba2007c01b00060adc04d8d790fee1f641378255051a090c0628455066e005c01180fd05e60922002c007047e0954132800304c60134002800f050a026c208401d8f3a001c001801d0056064200ec007046a00b400e8279050a006c12a826500631cd400fc9771276049a00ec01d000e09bc01680030f2a0644036805506b60a1400d825500060a3412180c5003e0cdc00b81eb024603f200fc01b04aa115446f86fd07220e8c00f80fc803b001c00d802d01360a1411a826500060b5c131801d04f2045c015c02b05d100760188055003a0ba2018c02d0f2a01b4003819104c609bc142824300aa0ba400382650006067402c829703f100b601682e88037006c174800310660e046148bf8804305243788c3f045e31d200dc00305d2001c1c08019003601b40c8803100d609e40558055006a08c40108037800e08d4142826504c600dc64980dd129a11e449d8864806b0154003803104f2006c142800305d20e0400c8191006a008401bc23504ca098c16b832e806b0a1400185e7066e0672018c2e9000601543cd80210099006e02a8565003500b600188351055001e001800705d21c6c2a080550062000c00382e90c1e091401682ef062a1e54790877b169a2d6c56189c31512206401b804e8063000c00382e904a62fbc190803102520182018c003000e0ba438d832106fd00b60018bef0e36091418d400f8706000a003c00708d500362d5800c800f3c8400182e90702001c04a8031000e004c036800f05ca1dec17a8a6916ba2a2418887a912b62ffc659879f1fbd003e018800700060ba418a8edb0702004c03691a10ef626b45a682f513122d743ce82310f3e3f7c5978cb312f225dc4bd897d00aa000462a8cc512761c7c68180750672) (q (ReplayFast.packedGroup 3 0xc8c110400185d201540078003000a302c003819100da016407e800d04de27d44bc88c1000204241d1828705fa2f243cd8254800b0ba402a800f00060e040068001000a002419b833f000e099417287d504de01ac13c81910e02404401b824300220ae400a401184f20004143833701fa009c028856704a9003e0018c0b002100160078279046a0a140c885e7000a0994036801f196500160028054801f01540018c0b000d0036001800d05d20c5402a8003070220cc8088d670275003600b8007046a0a141328191001a09e400f873505610036003819105d200040018edb00da08d417282650f3a08fc38382b10006) (ReplayFast.packedGroup 1 0x172004c00182e900aa003c0028c0b000e0a140c880250486000404d85e700160374017833722ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  intro h58 h114 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3269,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z977,Z3972,Z977,Z977⟩,(R (R Z1661 u41 41) u49 49),Z2410⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3427,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1132,Z4037,Z1132,Z1132⟩,(R Z1874 u5 5),Z2663⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,⟨Z1385,Z4101,Z1385,Z1385⟩,Z2040,Z2808⟩,⟨⟨Z739,Z3896,Z739,Z739⟩,⟨Z1520,Z4166,Z1520,Z1520⟩,Z2267,(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3291,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1001,Z3988,Z1001,Z1001⟩,(R Z1743 u114 114),Z2446⟩,⟨⟨Z421,Z3508,Z421,Z421⟩,⟨Z1174,Z4053,Z1174,Z1174⟩,Z1905,(R Z2695 u114 114)⟩,⟨⟨Z616,Z3759,Z616,Z616⟩,⟨Z1412,Z4118,Z1412,Z1412⟩,Z2161,Z2835⟩,⟨⟨Z787,Z3917,Z787,Z787⟩,Z1544,(R Z2324 u105 105),(R u123 Z3050 123)⟩⟩,⟨⟨⟨Z164,Z3314,Z164,Z164⟩,⟨Z1043,Z4004,Z1043,Z1043⟩,Z1777,(R u58 Z2552 58)⟩,⟨⟨Z480,Z3575,Z480,Z480⟩,⟨Z1213,Z4069,Z1213,Z1213⟩,Z1952,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z653 6),Z3809,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4134,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2224,Z2863⟩,⟨⟨Z876,Z3938,Z876,Z876⟩,Z1583,Z2360,Z3158⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3353,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1093 70),Z4021,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1828,Z2647⟩,⟨⟨Z527,Z3618,Z527,Z527⟩,⟨(R (R Z1345 u25 25) u59 59),Z4085,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1999 71),Z2778⟩,⟨⟨(R u7 Z695 7),Z3861,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1485,(R Z4150 u114 114),Z1485,Z1485⟩,Z2242,Z2899⟩,⟨⟨Z919,Z3956,Z919,Z919⟩,Z1618,Z2381,(R (R Z3233 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3273,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,Z3976,Z981,Z981⟩,(R (R Z1687 u105 105) u113 113),Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3437,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),(R Z4041 u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,Z2667⟩,⟨⟨Z579,Z3719,Z579,Z579⟩,⟨Z1390,(R Z4106 u114 114),Z1390,Z1390⟩,Z2049,Z2812⟩,⟨⟨Z751,Z3903,Z751,Z751⟩,Z1526,Z2274,(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3295,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1009,Z3992,Z1009,Z1009⟩,Z1747,Z2460⟩,⟨⟨Z453,Z3517,Z453,Z453⟩,⟨Z1186,Z4057,Z1186,Z1186⟩,(R u6 Z1920 6),Z2700⟩,⟨⟨Z625,Z3776,Z625,Z625⟩,⟨Z1416,Z4122,Z1416,Z1416⟩,(R (R Z2168 u105 105) u122 122),Z2839⟩,⟨⟨Z792,Z3922,Z792,Z792⟩,Z1553,(R (R Z2328 u105 105) u125 125),(R Z3077 u59 59)⟩⟩,⟨⟨⟨Z190,Z3318,Z190,Z190⟩,⟨(R Z1053 u69 69),Z4009,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1794,(R Z2564 u49 49)⟩,⟨⟨Z490,Z3581,Z490,Z490⟩,⟨Z1307,Z4073,Z1307,Z1307⟩,(R u7 Z1967 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3825,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1456,Z4138,Z1456,Z1456⟩,Z2228,Z2878⟩,⟨⟨(R Z896 u114 114),Z3943,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1587,Z2365,Z3199⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3376,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1100 70),(R Z4025 u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1839,Z2651⟩,⟨⟨Z551,Z3632,Z551,Z551⟩,⟨(R u123 Z1355 123),Z4089,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u71 Z2004 71),Z2783⟩,⟨⟨Z709,Z3866,Z709,Z709⟩,⟨Z1507,Z4154,Z1507,Z1507⟩,Z2252,Z2904⟩,⟨⟨Z929,Z3960,Z929,Z929⟩,Z1627,Z2386,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3277,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z3980,Z990,Z990⟩,Z1707,Z2424⟩,⟨⟨Z368,Z3445,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1890,Z2681⟩,⟨⟨Z596,Z3733,Z596,Z596⟩,⟨Z1395,Z4110,Z1395,Z1395⟩,Z2060,Z2820⟩,⟨⟨Z760,Z3908,Z760,Z760⟩,Z1534,Z2291,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3304,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),Z3996,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1754,Z2467⟩,⟨⟨Z463,Z3545,Z463,Z463⟩,⟨Z1193,Z4061,Z1193,Z1193⟩,(R u70 Z1940 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z631 u69 69),Z3787,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1420,Z4126,Z1420,Z1420⟩,(R (R Z2193 u41 41) u59 59),Z2847⟩,⟨⟨(R u65 Z830 65),Z3927,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1564,Z2332,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3328,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1060 6),Z4013,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1800,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z503,Z3596,Z503,Z503⟩,⟨(R (R Z1318 u89 89) u122 122),Z4077,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1974 7),Z2756⟩,⟨⟨(R u70 Z676 70),Z3829,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4142,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2232,Z2884⟩,⟨⟨Z902,Z3948,Z902,Z902⟩,Z1601,Z2369,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3384,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1113 7),Z4029,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1848,Z2655⟩,⟨⟨Z555,Z3645,Z555,Z555⟩,⟨Z1376,Z4093,Z1376,Z1376⟩,Z2019,Z2794⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1511,Z4158,Z1511,Z1511⟩,Z2257,Z2908⟩,⟨⟨Z948,Z3964,Z948,Z948⟩,Z1635,Z2390,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3281,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z996,Z3984,Z996,Z996⟩,Z1724,Z2432⟩,⟨⟨(R u65 Z396 65),Z3472,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1163,Z4049,Z1163,Z1163⟩,(R Z1901 u69 69),Z2691⟩,⟨⟨Z609,Z3741,Z609,Z609⟩,⟨Z1404,Z4114,Z1404,Z1404⟩,Z2117,Z2829⟩,⟨⟨Z777,Z3912,Z777,Z777⟩,Z1538,(R (R Z2302 u41 41) u61 61),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨Z141,Z3308,Z141,Z141⟩,⟨Z1035,Z4000,Z1035,Z1035⟩,Z1769,Z2484⟩,⟨⟨Z472,Z3563,Z472,Z472⟩,⟨Z1204,Z4065,Z1204,Z1204⟩,(R u70 Z1947 70),Z2729⟩,⟨⟨(R u6 Z638 6),Z3801,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1426,Z4130,Z1426,Z1426⟩,Z2201,Z2857⟩,⟨⟨Z860,Z3933,Z860,Z860⟩,Z1573,Z2356,Z3096⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3339,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1079,Z4017,Z1079,Z1079⟩,Z1823,(R u123 Z2629 123)⟩,⟨⟨Z521,Z3614,Z521,Z521⟩,⟨Z1322,Z4081,Z1322,Z1322⟩,(R u71 Z1991 71),Z2760⟩,⟨⟨Z686,Z3854,Z686,Z686⟩,⟨Z1481,Z4146,Z1481,Z1481⟩,Z2236,Z2890⟩,⟨⟨Z909,Z3952,Z909,Z909⟩,Z1611,Z2376,Z3211⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3390,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1122 7),Z4033,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,Z2659⟩,⟨⟨Z565,Z3661,Z565,Z565⟩,⟨Z1381,Z4097,Z1381,Z1381⟩,Z2028,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z729 71),Z3883,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1516,Z4162,Z1516,Z1516⟩,Z2263,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z954,Z3968,Z954,Z954⟩,Z1639,Z2398,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3270,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z3973,Z978,Z978⟩,(R u65 Z1670 65),Z2411⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3432,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),Z4038,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1875 u5 5),Z2664⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,⟨Z1386,Z4102,Z1386,Z1386⟩,Z2042,Z2809⟩,⟨⟨Z745,Z3900,Z745,Z745⟩,⟨Z1522,Z4167,Z1522,Z1522⟩,Z2268,(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3292,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1002,Z3989,Z1002,Z1002⟩,(R Z1744 u114 114),Z2456⟩,⟨⟨Z447,Z3510,Z447,Z447⟩,⟨Z1178,Z4054,Z1178,Z1178⟩,(R u6 Z1909 6),(R Z2696 u114 114)⟩,⟨⟨Z618,Z3760,Z618,Z618⟩,⟨Z1413,Z4119,Z1413,Z1413⟩,(R (R Z2164 u105 105) u122 122),Z2836⟩,⟨⟨Z789,Z3918,Z789,Z789⟩,Z1547,(R (R Z2325 u105 105) u125 125),Z3052⟩⟩,⟨⟨⟨Z187,Z3315,Z187,Z187⟩,⟨Z1045,Z4006,Z1045,Z1045⟩,Z1778,(R u58 Z2556 58)⟩,⟨⟨Z481,Z3577,Z481,Z481⟩,⟨Z1214,(R Z4070 u114 114),Z1214,Z1214⟩,Z1958,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3817,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4135,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2225,Z2865⟩,⟨⟨Z882,Z3940,Z882,Z882⟩,Z1584,Z2361,(R u58 Z3169 58)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3372,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1095 70),Z4022,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1829,Z2648⟩,⟨⟨Z533,Z3619,Z533,Z533⟩,⟨(R (R Z1346 u25 25) u59 59),Z4086,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z2000 71),Z2779⟩,⟨⟨(R u7 Z697 7),Z3862,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1493,(R Z4151 u114 114),Z1493,Z1493⟩,Z2243,Z2900⟩,⟨⟨Z925,Z3957,Z925,Z925⟩,Z1620,Z2382,(R (R Z3234 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3274,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z3977,Z982,Z982⟩,Z1693,Z2420⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3439,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),Z4042,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,Z2678⟩,⟨⟨Z580,Z3721,Z580,Z580⟩,⟨Z1392,Z4107,Z1392,Z1392⟩,Z2051,Z2813⟩,⟨⟨Z752,Z3904,Z752,Z752⟩,Z1528,Z2276,(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3301,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,Z3993,Z1013,Z1013⟩,Z1748,Z2461⟩,⟨⟨Z457,Z3522,Z457,Z457⟩,⟨Z1189,Z4058,Z1189,Z1189⟩,(R u6 Z1921 6),Z2703⟩,⟨⟨(R Z627 u69 69),Z3778,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1417,Z4123,Z1417,Z1417⟩,(R Z2169 u122 122),Z2843⟩,⟨⟨(R u1 Z804 1),Z3924,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1561,Z2329,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3319,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1054 u69 69),Z4010,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1797,Z2594⟩,⟨⟨Z493,Z3591,Z493,Z493⟩,⟨Z1309,Z4074,Z1309,Z1309⟩,(R u7 Z1968 7),Z2753⟩,⟨⟨(R u70 Z670 70),Z3826,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1457,Z4139,Z1457,Z1457⟩,Z2229,Z2880⟩,⟨⟨(R Z897 u114 114),Z3944,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1593,Z2366,Z3200⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3378,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1102 70),Z4026,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1841,Z2652⟩,⟨⟨Z552,Z3641,Z552,Z552⟩,⟨Z1365,Z4090,Z1365,Z1365⟩,Z2005,Z2787⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1508,Z4155,Z1508,Z1508⟩,Z2253,Z2905⟩,⟨⟨Z931,Z3961,Z931,Z931⟩,Z1628,Z2387,(R u123 Z3242 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3278,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z992,Z3981,Z992,Z992⟩,Z1715,Z2429⟩,⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1892,Z2682⟩,⟨⟨Z599,Z3735,Z599,Z599⟩,⟨Z1399,Z4111,Z1399,Z1399⟩,Z2061,Z2821⟩,⟨⟨Z771,Z3909,Z771,Z771⟩,Z1535,(R (R Z2297 u41 41) u61 61),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3305,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),Z3997,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1760,Z2480⟩,⟨⟨Z466,Z3546,Z466,Z466⟩,⟨Z1194,Z4062,Z1194,Z1194⟩,(R u70 Z1941 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R Z632 u69 69),Z3789,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1421,Z4127,Z1421,Z1421⟩,(R (R Z2194 u41 41) u59 59),Z2853⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3928,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1567,Z2333,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3333,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1065 6),Z4014,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1804,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z504,Z3602,Z504,Z504⟩,⟨(R (R Z1319 u89 89) u122 122),Z4078,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1977 7),Z2757⟩,⟨⟨(R u70 Z677 70),Z3830,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4143,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2233,Z2885⟩,⟨⟨Z903,Z3949,Z903,Z903⟩,Z1604,Z2371,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3385,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1116 7),Z4030,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1849,Z2656⟩,⟨⟨Z556,Z3652,Z556,Z556⟩,⟨Z1378,Z4094,Z1378,Z1378⟩,Z2022,(R Z2800 u114 114)⟩,⟨⟨(R u71 Z723 71),Z3880,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1512,Z4159,Z1512,Z1512⟩,Z2260,Z2909⟩,⟨⟨Z949,(R Z3965 u114 114),Z949,Z949⟩,Z1636,Z2392,(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3282,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z998,Z3985,Z998,Z998⟩,Z1730,Z2433⟩,⟨⟨(R u65 Z399 65),Z3491,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1167,Z4050,Z1167,Z1167⟩,(R Z1902 u69 69),Z2692⟩,⟨⟨Z610,Z3749,Z610,Z610⟩,⟨Z1405,Z4115,Z1405,Z1405⟩,Z2154,Z2832⟩,⟨⟨Z778,Z3913,Z778,Z778⟩,Z1540,Z2304,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨Z161,Z3309,Z161,Z161⟩,⟨Z1037,(R Z4001 u114 114),Z1037,Z1037⟩,Z1773,Z2485⟩,⟨⟨Z474,Z3566,Z474,Z474⟩,⟨Z1207,Z4066,Z1207,Z1207⟩,(R u70 Z1949 70),Z2730⟩,⟨⟨(R u6 Z641 6),Z3803,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1428,Z4131,Z1428,Z1428⟩,(R u123 Z2202 123),Z2858⟩,⟨⟨Z866,Z3934,Z866,Z866⟩,Z1575,Z2357,Z3097⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3341,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1086 70),Z4018,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1824,(R u123 Z2638 123)⟩,⟨⟨Z524,Z3615,Z524,Z524⟩,⟨Z1328,Z4082,Z1328,Z1328⟩,(R u71 Z1993 71),Z2764⟩,⟨⟨(R u7 Z688 7),Z3858,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1482,(R Z4147 u114 114),Z1482,Z1482⟩,Z2239,Z2891⟩,⟨⟨Z911,Z3953,Z911,Z911⟩,Z1612,Z2377,Z3221⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3405,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4034,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1860,Z2660⟩,⟨⟨Z567,Z3663,Z567,Z567⟩,⟨Z1382,Z4098,Z1382,Z1382⟩,Z2033,(R Z2805 u114 114)⟩,⟨⟨(R u71 Z730 71),Z3884,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1517,Z4163,Z1517,Z1517⟩,Z2264,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z961,Z3969,Z961,Z961⟩,Z1640,Z2399,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3271,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z3974,Z979,Z979⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3434,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z4039,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2665⟩,⟨⟨Z577,Z3716,Z577,Z577⟩,⟨Z1387,Z4103,Z1387,Z1387⟩,Z2043,Z2810⟩,⟨⟨Z746,Z3901,Z746,Z746⟩,Z1523,Z2269,(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3293,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1003,Z3990,Z1003,Z1003⟩,(R Z1745 u114 114),Z2458⟩,⟨⟨Z450,Z3512,Z450,Z450⟩,⟨Z1181,Z4055,Z1181,Z1181⟩,(R u6 Z1912 6),(R Z2697 u114 114)⟩,⟨⟨Z619,Z3762,Z619,Z619⟩,⟨Z1414,Z4120,Z1414,Z1414⟩,(R (R Z2166 u105 105) u122 122),Z2837⟩,⟨⟨Z790,Z3919,Z790,Z790⟩,Z1549,(R Z2326 u125 125),(R u58 Z3066 58)⟩⟩,⟨⟨⟨Z188,Z3316,Z188,Z188⟩,⟨Z1048,Z4007,Z1048,Z1048⟩,Z1784,(R u58 Z2559 58)⟩,⟨⟨Z484,Z3578,Z484,Z484⟩,⟨Z1269,Z4071,Z1269,Z1269⟩,(R u7 Z1962 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1452 u61 61),Z4136,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2226,Z2869⟩,⟨⟨(R Z894 u114 114),Z3941,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1585,Z2362,(R Z3182 u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3373,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1097 70),Z4023,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1836,Z2649⟩,⟨⟨Z537,Z3620,Z537,Z537⟩,⟨(R Z1347 u59 59),Z4087,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2002 71),Z2781⟩,⟨⟨(R u7 Z700 7),Z3863,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1494,(R Z4152 u114 114),Z1494,Z1494⟩,Z2250,Z2902⟩,⟨⟨Z926,Z3958,Z926,Z926⟩,Z1621,Z2383,(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3275,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,Z3978,Z984,Z984⟩,Z1696,Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3441,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),Z4043,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,Z2679⟩,⟨⟨Z584,Z3722,Z584,Z584⟩,⟨Z1393,Z4108,Z1393,Z1393⟩,Z2054,Z2815⟩,⟨⟨Z755,Z3906,Z755,Z755⟩,Z1531,Z2278,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3302,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,Z3994,Z1019,Z1019⟩,Z1751,Z2464⟩,⟨⟨Z459,Z3531,Z459,Z459⟩,⟨Z1190,Z4059,Z1190,Z1190⟩,(R u70 Z1935 70),Z2710⟩,⟨⟨(R Z628 u69 69),Z3783,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1418,Z4124,Z1418,Z1418⟩,Z2170,Z2844⟩,⟨⟨(R u65 Z821 65),(R Z3925 u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1562,Z2330,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3320,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1055 u69 69),Z4011,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1798,Z2601⟩,⟨⟨Z495,Z3593,Z495,Z495⟩,⟨Z1312,Z4075,Z1312,Z1312⟩,(R u7 Z1971 7),Z2754⟩,⟨⟨(R u70 Z673 70),Z3827,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1462,(R Z4140 u114 114),Z1462,Z1462⟩,Z2230,Z2881⟩,⟨⟨Z898,Z3946,Z898,Z898⟩,Z1595,Z2367,Z3204⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3380,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1103 70),Z4027,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1846,Z2653⟩,⟨⟨Z553,Z3642,Z553,Z553⟩,⟨(R Z1369 u89 89),Z4091,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2011,Z2788⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1509,Z4156,Z1509,Z1509⟩,Z2254,Z2906⟩,⟨⟨Z937,Z3962,Z937,Z937⟩,Z1629,Z2388,(R u123 Z3243 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3279,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z994,Z3982,Z994,Z994⟩,Z1720,Z2430⟩,⟨⟨(R u1 Z379 1),Z3465,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),Z4047,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1895,Z2683⟩,⟨⟨(R Z601 u5 5),Z3737,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1402,Z4112,Z1402,Z1402⟩,Z2062,Z2823⟩,⟨⟨Z772,Z3910,Z772,Z772⟩,Z1536,(R (R Z2299 u41 41) u61 61),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3306,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,Z1763,Z2482⟩,⟨⟨Z468,Z3547,Z468,Z468⟩,⟨Z1200,Z4063,Z1200,Z1200⟩,(R u70 Z1944 70),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z633,Z3791,Z633,Z633⟩,⟨Z1422,Z4128,Z1422,Z1422⟩,(R Z2195 u59 59),Z2854⟩,⟨⟨Z845,Z3930,Z845,Z845⟩,Z1571,Z2342,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3335,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1805,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z506,Z3603,Z506,Z506⟩,⟨(R (R Z1320 u89 89) u122 122),Z4079,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2758⟩,⟨⟨(R u70 Z679 70),Z3831,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4144,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2234,Z2887⟩,⟨⟨Z905,Z3950,Z905,Z905⟩,Z1609,Z2372,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3386,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1118 7),Z4031,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1850,Z2657⟩,⟨⟨Z557,Z3656,Z557,Z557⟩,⟨Z1379,(R Z4095 u114 114),Z1379,Z1379⟩,Z2023,(R Z2801 u114 114)⟩,⟨⟨(R u71 Z726 71),Z3881,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1513,Z4160,Z1513,Z1513⟩,Z2261,Z2910⟩,⟨⟨Z950,(R Z3966 u114 114),Z950,Z950⟩,Z1637,Z2394,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3283,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z999,Z3986,Z999,Z999⟩,Z1741,Z2434⟩,⟨⟨(R u65 Z405 65),Z3501,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1168,Z4051,Z1168,Z1168⟩,(R Z1903 u69 69),Z2693⟩,⟨⟨Z612,Z3756,Z612,Z612⟩,⟨Z1406,(R Z4116 u114 114),Z1406,Z1406⟩,Z2156,Z2833⟩,⟨⟨Z784,Z3914,Z784,Z784⟩,Z1541,Z2306,(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨Z162,Z3310,Z162,Z162⟩,⟨Z1039,(R Z4002 u114 114),Z1039,Z1039⟩,Z1774,Z2486⟩,⟨⟨Z477,Z3572,Z477,Z477⟩,⟨Z1210,Z4067,Z1210,Z1210⟩,(R u70 Z1950 70),Z2736⟩,⟨⟨(R u6 Z642 6),Z3805,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1430,Z4132,Z1430,Z1430⟩,(R Z2218 u105 105),Z2859⟩,⟨⟨Z872,Z3936,Z872,Z872⟩,Z1576,Z2358,Z3098⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3351,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1089 70),Z4019,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1825,(R u123 Z2640 123)⟩,⟨⟨Z525,Z3616,Z525,Z525⟩,⟨Z1339,(R Z4083 u114 114),Z1339,Z1339⟩,(R u71 Z1994 71),Z2765⟩,⟨⟨(R u7 Z691 7),Z3859,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1483,(R Z4148 u114 114),Z1483,Z1483⟩,Z2240,Z2892⟩,⟨⟨Z913,Z3954,Z913,Z913⟩,Z1613,Z2378,Z3231⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3415,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),Z4035,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1866,Z2661⟩,⟨⟨Z569,Z3668,Z569,Z569⟩,⟨Z1383,Z4099,Z1383,Z1383⟩,Z2034,Z2806⟩,⟨⟨(R u71 Z732 71),Z3885,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1518,Z4164,Z1518,Z1518⟩,Z2265,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z973,Z3970,Z973,Z973⟩,(R u1 Z1647 1),Z2401,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3272,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z3975,Z980,Z980⟩,(R u65 Z1679 65),Z2413⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3436,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z4040,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,Z2666⟩,⟨⟨Z578,Z3718,Z578,Z578⟩,⟨Z1388,Z4105,Z1388,Z1388⟩,Z2048,Z2811⟩,⟨⟨Z749,Z3902,Z749,Z749⟩,Z1525,Z2271,(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3294,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1004,Z3991,Z1004,Z1004⟩,Z1746,Z2459⟩,⟨⟨Z451,Z3515,Z451,Z451⟩,⟨Z1184,(R Z4056 u114 114),Z1184,Z1184⟩,(R u6 Z1914 6),(R Z2699 u114 114)⟩,⟨⟨Z622,Z3763,Z622,Z622⟩,⟨Z1415,Z4121,Z1415,Z1415⟩,(R (R Z2167 u105 105) u122 122),Z2838⟩,⟨⟨Z791,Z3920,Z791,Z791⟩,Z1550,(R (R Z2327 u105 105) u125 125),(R u58 Z3068 58)⟩⟩,⟨⟨⟨Z189,Z3317,Z189,Z189⟩,⟨(R Z1051 u69 69),Z4008,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1786,(R u58 Z2561 58)⟩,⟨⟨Z487,Z3579,Z487,Z487⟩,⟨(R Z1290 u25 25),Z4072,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u7 Z1965 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3824,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4137,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2227,Z2872⟩,⟨⟨(R Z895 u114 114),Z3942,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1586,Z2363,Z3198⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3375,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1099 70),Z4024,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1837,Z2650⟩,⟨⟨Z550,Z3625,Z550,Z550⟩,⟨(R (R Z1348 u25 25) u59 59),Z4088,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u71 Z2003 71),Z2782⟩,⟨⟨(R u7 Z703 7),Z3864,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1506,Z4153,Z1506,Z1506⟩,Z2251,Z2903⟩,⟨⟨Z928,Z3959,Z928,Z928⟩,Z1625,Z2385,(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3276,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z987,Z3979,Z987,Z987⟩,Z1705,Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3443,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4044,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1889,Z2680⟩,⟨⟨Z590,Z3724,Z590,Z590⟩,⟨Z1394,Z4109,Z1394,Z1394⟩,Z2059,Z2817⟩,⟨⟨Z758,Z3907,Z758,Z758⟩,Z1533,Z2285,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3303,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,Z3995,Z1022,Z1022⟩,Z1752,Z2465⟩,⟨⟨Z460,Z3543,Z460,Z460⟩,⟨Z1191,Z4060,Z1191,Z1191⟩,(R u70 Z1938 70),Z2716⟩,⟨⟨(R Z630 u69 69),Z3784,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1419,(R Z4125 u114 114),Z1419,Z1419⟩,(R (R Z2191 u41 41) u59 59),Z2846⟩,⟨⟨(R u65 Z824 65),(R Z3926 u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1563,Z2331,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3321,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1057,Z4012,Z1057,Z1057⟩,Z1799,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z501,Z3595,Z501,Z501⟩,⟨(R (R Z1317 u89 89) u122 122),Z4076,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1973 7),Z2755⟩,⟨⟨(R u70 Z674 70),Z3828,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1468,Z4141,Z1468,Z1468⟩,Z2231,Z2883⟩,⟨⟨Z900,Z3947,Z900,Z900⟩,Z1598,Z2368,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3382,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1105,Z4028,Z1105,Z1105⟩,Z1847,Z2654⟩,⟨⟨Z554,Z3644,Z554,Z554⟩,⟨Z1375,Z4092,Z1375,Z1375⟩,Z2016,Z2793⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1510,Z4157,Z1510,Z1510⟩,Z2255,Z2907⟩,⟨⟨Z947,Z3963,Z947,Z947⟩,Z1634,Z2389,Z3246⟩⟩⟩,⟨⟨⟨⟨Z35,Z3280,Z35,Z35⟩,⟨Z995,Z3983,Z995,Z995⟩,Z1721,Z2431⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3467,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1158,Z4048,Z1158,Z1158⟩,(R Z1900 u69 69),Z2690⟩,⟨⟨(R Z602 u5 5),Z3739,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1403,Z4113,Z1403,Z1403⟩,Z2063,Z2824⟩,⟨⟨Z775,Z3911,Z775,Z775⟩,Z1537,(R Z2300 u61 61),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3307,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z3999,Z1034,Z1034⟩,Z1768,Z2483⟩,⟨⟨Z469,Z3550,Z469,Z469⟩,⟨Z1202,Z4064,Z1202,Z1202⟩,(R u70 Z1946 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u6 Z635 6),Z3792,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1423,Z4129,Z1423,Z1423⟩,(R (R Z2196 u41 41) u59 59),Z2855⟩,⟨⟨Z858,Z3932,Z858,Z858⟩,Z1572,Z2354,Z3095⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3337,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1073 6),Z4016,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1820,(R u123 Z2625 123)⟩,⟨⟨Z507,Z3613,Z507,Z507⟩,⟨(R Z1321 u122 122),Z4080,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2759⟩,⟨⟨Z682,Z3832,Z682,Z682⟩,⟨(R (R Z1480 u89 89) u125 125),Z4145,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2235,Z2889⟩,⟨⟨Z907,Z3951,Z907,Z907⟩,Z1610,Z2374,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3388,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1120 7),Z4032,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1851,Z2658⟩,⟨⟨Z563,Z3658,Z563,Z563⟩,⟨Z1380,Z4096,Z1380,Z1380⟩,Z2025,(R Z2802 u114 114)⟩,⟨⟨(R u71 Z727 71),Z3882,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1514,Z4161,Z1514,Z1514⟩,Z2262,Z2911⟩,⟨⟨Z951,Z3967,Z951,Z951⟩,Z1638,Z2395,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3284,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1000,Z3987,Z1000,Z1000⟩,(R Z1742 u114 114),Z2435⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3505,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1172,Z4052,Z1172,Z1172⟩,(R Z1904 u69 69),(R Z2694 u114 114)⟩,⟨⟨Z613,Z3758,Z613,Z613⟩,⟨Z1408,Z4117,Z1408,Z1408⟩,Z2158,Z2834⟩,⟨⟨Z786,Z3916,Z786,Z786⟩,Z1543,(R (R Z2323 u105 105) u125 125),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨Z163,Z3313,Z163,Z163⟩,⟨Z1041,Z4003,Z1041,Z1041⟩,Z1775,Z2487⟩,⟨⟨Z478,Z3574,Z478,Z478⟩,⟨Z1212,Z4068,Z1212,Z1212⟩,(R u70 Z1951 70),Z2742⟩,⟨⟨(R u6 Z648 6),Z3806,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1436,(R Z4133 u114 114),Z1436,Z1436⟩,Z2223,Z2861⟩,⟨⟨Z873,Z3937,Z873,Z873⟩,Z1582,Z2359,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3352,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1091 70),Z4020,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,(R Z2643 u113 113)⟩,⟨⟨Z526,Z3617,Z526,Z526⟩,⟨(R (R Z1344 u25 25) u59 59),Z4084,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1997 71),Z2766⟩,⟨⟨(R u7 Z694 7),Z3860,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1484,(R Z4149 u114 114),Z1484,Z1484⟩,Z2241,Z2896⟩,⟨⟨Z916,Z3955,Z916,Z916⟩,Z1617,Z2379,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨Z315,Z3422,Z315,Z315⟩,⟨(R u7 Z1130 7),Z4036,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1869,Z2662⟩,⟨⟨Z570,Z3670,Z570,Z570⟩,⟨Z1384,Z4100,Z1384,Z1384⟩,Z2038,Z2807⟩,⟨⟨Z735,Z3886,Z735,Z735⟩,⟨Z1519,Z4165,Z1519,Z1519⟩,Z2266,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z976,Z3971,Z976,Z976⟩,(R u1 Z1653 1),Z2409,Z3268⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
