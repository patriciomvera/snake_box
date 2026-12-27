import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2368195 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 16912523388) (lf 548899) (lf 548899)) (lf 12819243183) (lf 14698602707) (lf 17114718383)) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (lf 12416639129) (lf 136904298930389) (lf 8523833451)) (node (node (lf 50031738724379) (lf 138554169589866) (lf 50031738724379) (lf 50031738724379)) (lf 9371806279240076607646) (lf 9298167940976408625308) (lf 3350935)) (node (lf 1351717) (lf 120410416455883) (lf 61030211084387) (lf 3539285))) (node (node (node (lf 565253) (lf 14362402902) (lf 565253) (lf 565253)) (lf 1974449) (lf 121510330671253) (lf 811059)) (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (lf 94905178124558541550665754) (lf 104576584825608357357961290) (lf 9372081034554964132026)) (node (lf 1946378261) (lf 6644342851) (lf 123710025195727) (lf 3326223)) (node (lf 1433767) (lf 13758980293) (lf 1126030764565946538) (lf 3441003))) (node (node (node (lf 630829) (lf 12080021521) (lf 630829) (lf 630829)) (lf 846777897163456660) (lf 9076798002144061571222) (lf 2007253)) (node (node (lf 47832447000599) (lf 117661166649416) (lf 47832447000599) (lf 47832447000599)) (lf 16980091067) (lf 1810525) (lf 8523735135)) (node (lf 6375858207) (lf 14295867589) (lf 9371954918371161129118) (lf 3309863)) (node (lf 58827831894059) (lf 16040730831) (lf 15906726061) (lf 3506553))) (node (node (node (lf 1433745) (lf 16107044881) (lf 1433745) (lf 1433745)) (lf 1107989974287310998) (lf 53332287332377) (lf 17114783927)) (node (node (lf 7896026202252887867526) (lf 136353804124246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11732696719070832476190) (lf 123709890977949) (lf 8523849825)) (node (lf 15100813471) (lf 57729259970569) (lf 7181459523) (lf 3473723)) (node (lf 11879686315) (lf 8265082710607389065360) (lf 69826438324271) (lf 1187973)))) (node (node (node (node (lf 1597573) (lf 1187975) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 14698569875) (lf 111225344864161882050265136)) (node (node (lf 5570256915) (lf 109963242962996) (lf 5570256915) (lf 5570256915)) (lf 12416622745) (lf 136903762026649) (lf 8255266875)) (node (node (lf 87421711769747) (lf 139654083887216) (lf 87421711769747) (lf 87421711769747)) (lf 12819308721) (lf 69825498701915) (lf 3383707)) (node (lf 1351843) (lf 129207314800843) (lf 59930565173291) (lf 3490135))) (node (node (node (lf 1613957) (lf 15033491552) (lf 1613957) (lf 1613957)) (lf 3557187603) (lf 9002984002601856041108) (lf 2007251)) (node (node (lf 117108525670547) (lf 131953610063926) (lf 117108525670547) (lf 117108525670547)) (lf 1126004373065261226) (lf 104576584825607806998102042) (lf 8389369917)) (node (lf 10805813397) (lf 13624729795) (lf 140202833862871) (lf 3375385)) (node (lf 12282355879) (lf 14832771277) (lf 1941613) (lf 3457393))) (node (node (node (lf 1679505) (lf 12482723857) (lf 1679505) (lf 1679505)) (lf 1098981675319459988) (lf 1777753) (lf 8523817079)) (node (node (lf 87421443301523) (lf 138551887888456) (lf 87421443301523) (lf 87421443301523)) (lf 16980091053) (lf 68725718605909) (lf 140204578824383)) (node (lf 10671579287) (lf 47834058006599) (lf 123710025212121) (lf 3391797)) (node (lf 129204361715875) (lf 14966972615) (lf 16175177933) (lf 3391869))) (node (node (node (lf 1695879) (lf 16912449553) (lf 1695879) (lf 1695879)) (lf 1515577) (lf 66526963769417) (lf 2039929)) (node (node (lf 84628054252196339615170568) (lf 128657491050586) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819325087) (lf 139103053766861) (lf 8389599345)) (node (lf 15100813465) (lf 119311039013061) (lf 16376496324) (lf 3277119)) (node (lf 11879686309) (lf 5839167571) (lf 132507192090799) (lf 12483338298)))) (node (node (node (node (lf 1335443) (lf 12080701492) (lf 1335443) (lf 1335443)) (lf 1369121227842879504) (lf 12544200349672429731908) (lf 132507124990128)) (node (node (lf 10403111059) (lf 123157382692916) (lf 10403111059) (lf 10403111059)) (lf 136901614280857) (lf 9150593986187843240088) (lf 16980599003)) (node (lf 102815008776339) (lf 104466222612656) (lf 69825364451415) (lf 3244301)) (node (lf 1482917) (lf 1053962173398221003) (lf 109412288176133265261609002) (lf 3490139))) (node (node (node (lf 581639) (lf 16643981319) (lf 581639) (lf 581639)) (lf 33538930286613) (lf 103367511432038939215151174) (lf 137455464251602)) (node (node (lf 6641530511650192507012) (lf 119859250413626) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1548349) (lf 122610245066955) (lf 139104664527037)) (node (lf 14832345237) (lf 46734143692867) (lf 122610245099727) (lf 3162395)) (node (lf 101166882275492) (lf 15906611405) (lf 68726792478797) (lf 3424627))) (node (node (node (lf 1417373) (lf 14227767313) (lf 1417373) (lf 1417373)) (lf 93696104703966975552176150) (lf 48934106603545) (lf 8523800631)) (node (node (lf 118208171548823) (lf 123159530176596) (lf 118208171548823) (lf 118208171548823)) (lf 9298010295745849426076) (lf 68725987057749) (lf 1148555360443678942)) (node (lf 14966841503) (lf 13893181639) (lf 123709890896033) (lf 3359031)) (node (lf 1053937981860438178) (lf 123709085573325) (lf 16980484301) (lf 3383707))) (node (node (node (lf 927837191354318982) (lf 98966247473176) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524279119897) (lf 136903762043093) (lf 136905708437688)) (node (node (lf 6789122479188201341064) (lf 139652607492186) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 17114325175) (lf 123709890928797) (lf 1729450434685173856)) (node (lf 2885984291) (lf 972888033719779464) (lf 134156257886372) (lf 3227975)) (node (lf 15906218149) (lf 5839151171) (lf 140203907735759) (lf 15033171973)))) (node (node (node (node (lf 1089541) (lf 13422362631) (lf 1089541) (lf 1089541)) (lf 16174686383) (lf 121510599237843) (lf 132506990543024)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 16711622809) (lf 52233044189211) (lf 17114816699)) (node (lf 837756402579759250) (lf 103366442483872) (lf 69825364418639) (lf 3162383)) (node (lf 1324083581831888902) (lf 6241755205) (lf 109412288176132714901618730) (lf 3342687))) (node (node (node (lf 1630343) (lf 17046683655) (lf 1630343) (lf 1630343)) (lf 11363464594523139899412) (lf 122610110881991) (lf 16712114357)) (node (node (lf 30238247673875) (lf 136351925076026) (lf 30238247673875) (lf 30238247673875)) (lf 68723570810909) (lf 9224371956933029675162) (lf 1139548161054572732)) (node (lf 6375612447) (lf 13758931139) (lf 140202699612319) (lf 3227941)) (node (lf 101166882259080) (lf 7449862223) (lf 139104396091627) (lf 3375481))) (node (node (node (lf 385055) (lf 14630920282) (lf 385055) (lf 385055)) (lf 105015777091735) (lf 66526426882121) (lf 16712130775)) (node (node (lf 118209782145171) (lf 139652204838996) (lf 118209782145171) (lf 118209782145171)) (lf 69823216705591) (lf 105181121531399715726917660) (lf 1148553160883421374)) (node (lf 10805829789) (lf 7896134315035445444742) (lf 1013431976714764448) (lf 3522871)) (node (lf 7315234859) (lf 123709085556937) (lf 69826572574827) (lf 1089543))) (node (node (node (lf 1187977) (lf 117657945423896) (lf 1187977) (lf 1187977)) (lf 136901614297269) (lf 123709622509721) (lf 8523849851)) (node (node (lf 7969822190145161576584) (lf 138553498501216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200551866543) (lf 139103053717661) (lf 3219847)) (node (lf 11208532131) (lf 58829979639883) (lf 15973531814) (lf 3391829)) (node (lf 4228243495) (lf 14430150867) (lf 16040943791) (lf 16107217008))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683653) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 14430134467) (lf 9372026984762365821102)) (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (lf 16711622839) (lf 123709622493337) (lf 8523833435)) (node (node (lf 50031738740763) (lf 139653681234026) (lf 50031738740763) (lf 50031738740763)) (lf 12819341497) (lf 1826911) (lf 3449251)) (node (lf 29140078338083) (lf 129206509478091) (lf 61030211084363) (lf 3359063))) (node (node (node (lf 1122437) (lf 14630469639) (lf 1122437) (lf 1122437)) (lf 3691421747) (lf 9003002018649834406084) (lf 13651140118577370775602)) (node (node (lf 46732801155093) (lf 119858981978166) (lf 46732801155093) (lf 46732801155093)) (lf 94905178115550791936065562) (lf 104576584825608357357961242) (lf 2072701)) (node (lf 10805813403) (lf 13356277955) (lf 140202833862875) (lf 3391763)) (node (lf 1499303) (lf 14832738507) (lf 1071986469458493610) (lf 3457387))) (node (node (node (lf 9887797121271134814212) (lf 12080783412) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1098981675520925860) (lf 9076770979996205891734) (lf 2007221)) (node (node (lf 47832446984211) (lf 123158724870216) (lf 47832446984211) (lf 47832446984211)) (lf 12685058221) (lf 53332555817045) (lf 8523604031)) (node (lf 10805829783) (lf 7822338331541218279556) (lf 9371954918370892693662) (lf 3440943)) (node (lf 58827831861283) (lf 13893198023) (lf 139104127639757) (lf 3187075))) (node (node (node (lf 1695889) (lf 16107315312) (lf 1695889) (lf 1695889)) (lf 1107986675685179542) (lf 66526426865737) (lf 2023639)) (node (node (lf 7896026205551489900678) (lf 138552827412566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11732696719070564040734) (lf 121510733455565) (lf 8523817073)) (node (lf 10805813401) (lf 99135754527523827993837576) (lf 7181459491) (lf 3506491)) (node (lf 11611234469) (lf 8855378520966094717072) (lf 16175194347) (lf 10201636888)))) (node (node (node (node (lf 1204359) (lf 10200743943) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 8043744303020015894674) (lf 132507192107217)) (node (node (lf 82814444134824463330082835) (lf 116560312827956) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711622837) (lf 136904298930377) (lf 8255135803)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (lf 12819308705) (lf 53332690034719) (lf 3326217)) (node (lf 11611185315) (lf 129207314768067) (lf 59930564976683) (lf 3539287))) (node (node (node (lf 73735) (lf 15704580202) (lf 73735) (lf 73735)) (lf 3959873587) (lf 9003002017000365523092) (lf 2056439)) (node (node (lf 99516339658901) (lf 136351656640566) (lf 99516339658901) (lf 99516339658901)) (lf 1126004373065261210) (lf 122610379350227) (lf 14020088513050138345532)) (node (lf 12684894365) (lf 14161600707) (lf 123710025162911) (lf 3408153)) (node (lf 11879637157) (lf 15906513101) (lf 68727060930667) (lf 3482023))) (node (node (node (lf 1286277) (lf 12483436602) (lf 1286277) (lf 1286277)) (lf 1499191) (lf 53332287348821) (lf 8121147479)) (node (node (lf 100615582834835) (lf 139651399532616) (lf 100615582834835) (lf 100615582834835)) (lf 16980091037) (lf 51133398294557) (lf 140204578693311)) (node (lf 12819095707) (lf 12027628456416746422278) (lf 123710025179345) (lf 3424565)) (node (lf 129205167055019) (lf 16040714439) (lf 16175177901) (lf 3416479))) (node (node (node (lf 1433759) (lf 16912621692) (lf 1433759) (lf 1433759)) (lf 31339772813337) (lf 66526426767385) (lf 8120901689)) (node (node (lf 84628054252200188107194376) (lf 131956025983066) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 17114325179) (lf 139103053766813) (lf 8389599329)) (node (lf 8264866511433774596240) (lf 972891882211819716) (lf 16376496292) (lf 3350935)) (node (lf 12685025453) (lf 6107603027) (lf 17114734831) (lf 14228168788)))) (node (node (node (node (lf 1597587) (lf 12214255623) (lf 1597587) (lf 1597587)) (lf 11879702701) (lf 12544200349672429731860) (lf 1085498367919390896)) (node (node (lf 14161207443) (lf 128654940913716) (lf 14161207443) (lf 14161207443)) (lf 1515673) (lf 9150562459341049888920) (lf 16980598971)) (node (lf 120407194820755) (lf 104466222612640) (lf 52232909938719) (lf 3260685)) (node (lf 12148121765) (lf 1679437) (lf 109411845445267746617638954) (lf 3277149))) (node (node (node (lf 1122439) (lf 16644104312) (lf 1122439) (lf 1122439)) (lf 11363464596172608782372) (lf 103367511432038939215151126) (lf 16980582645)) (node (node (lf 7822230220957683957892) (lf 123157785346106) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33539064504365) (lf 120410684874907) (lf 139104127525053)) (node (lf 14832607389) (lf 46734412161093) (lf 140202699612375) (lf 3244315)) (node (lf 96768164659336) (lf 1695823) (lf 68726792478765) (lf 3506547))) (node (node (node (lf 1679517) (lf 14228267092) (lf 1679517) (lf 1679517)) (lf 93696104730989123407757334) (lf 53332287348809) (lf 7986667575)) (node (node (lf 118209782161559) (lf 131955623329876) (lf 118209782161559) (lf 118209782161559)) (lf 1564735) (lf 68725718556749) (lf 1148555360443678910)) (node (lf 8191210140627843104918) (lf 14430052551) (lf 123709622460577) (lf 3408183)) (node (lf 1053944579064422562) (lf 123709085573321) (lf 16980484269) (lf 3408255))) (node (node (node (lf 139273) (lf 100065759117336) (lf 139273) (lf 139273)) (lf 12416639157) (lf 119311441764505) (lf 1121531563521802424)) (node (node (lf 7969714099905612644488) (lf 128657893703776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 17114325167) (lf 139103322218701) (lf 3162371)) (node (lf 6644080675) (lf 972891882211819656) (lf 16040648871) (lf 3457353)) (node (lf 15906349229) (lf 5839151123) (lf 140203907735727) (lf 15033475168)))) (node (node (node (node (lf 73733) (lf 14227767303) (lf 73733) (lf 73733)) (lf 1450157) (lf 121510599237829) (lf 1007715)) (node (node (lf 29138736029715) (lf 139650057355316) (lf 29138736029715) (lf 29138736029715)) (lf 1531963) (lf 51133398278171) (lf 16846250203)) (node (lf 981871590655615122) (lf 1597507) (lf 69825364418591) (lf 3211535)) (node (lf 12282290339) (lf 7315497029) (lf 131407546245323) (lf 3514795))) (node (node (node (lf 9740205138888510980100) (lf 17046757502) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11363464596172608667668) (lf 122609976533143) (lf 2072821)) (node (node (lf 47830433718291) (lf 138550948364346) (lf 47830433718291) (lf 47830433718291)) (lf 12685107381) (lf 9224371956933029609626) (lf 1139548160517701820)) (node (lf 2080595991) (lf 14295802051) (lf 140202699579599) (lf 3309861)) (node (lf 1400875) (lf 14027448523) (lf 132507057873069) (lf 3408249))) (node (node (node (lf 647215) (lf 15033171985) (lf 647215) (lf 647215)) (lf 105015642742935) (lf 48934106505241) (lf 16712130743)) (node (node (lf 118209782210711) (lf 119861129461846) (lf 118209782210711) (lf 118209782210711)) (lf 69823216705583) (lf 123709890978005) (lf 9408965512754617893054)) (node (lf 123705863954589) (lf 1646665) (lf 1013431976714698912) (lf 3359035)) (node (lf 4094009381) (lf 132505178579145) (lf 62129856929871) (lf 1106053))) (node (node (node (lf 1319057) (lf 123155503644696) (lf 1319057) (lf 1319057)) (lf 1515703) (lf 119311441666201) (lf 8389615723)) (node (node (lf 7969822190145161560200) (lf 139653010145376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 140200551866527) (lf 8265136760400524181660) (lf 3227907)) (node (lf 11476967587) (lf 58829979607107) (lf 16510402726) (lf 3424597)) (node (lf 7449468967) (lf 14698586323) (lf 140203773485263) (lf 16643981317))))) (node (node (node (node (node (lf 1204357) (lf 17046741118) (lf 1204357) (lf 1204357)) (lf 11745452199) (lf 14430134419) (lf 1974385)) (node (node (lf 1812111379) (lf 100067638165556) (lf 1812111379) (lf 1812111379)) (lf 136901614297241) (lf 136903762026697) (lf 8523833403)) (node (node (lf 50031738707987) (lf 136355548954736) (lf 50031738707987) (lf 50031738707987)) (lf 12819341489) (lf 53332690034775) (lf 3514795)) (node (lf 1315075282931302404) (lf 129207314784459) (lf 61030211084331) (lf 3408215))) (node (node (node (lf 1220741) (lf 14630838362) (lf 1220741) (lf 1220741)) (lf 3959857203) (lf 8117540287063797563540) (lf 2023669)) (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 94905178124557991190806554) (lf 104576584825608357357895706) (lf 8389501021)) (node (lf 12684861595) (lf 13624713411) (lf 123710025195679) (lf 3490067)) (node (lf 11745419427) (lf 15906480331) (lf 1126029664986939562) (lf 3342701))) (node (node (node (lf 1286289) (lf 12214255633) (lf 1286289) (lf 1286289)) (lf 1098981675520925844) (lf 9076798002144061472918) (lf 16443416757)) (node (node (lf 47832447049751) (lf 131954818023496) (lf 47832447049751) (lf 47832447049751)) (lf 12685058205) (lf 68725987057755) (lf 115457101795695841518534718)) (node (lf 12819112095) (lf 1630279) (lf 9371950412022486253726) (lf 3309873)) (node (lf 129205167038635) (lf 14966972619) (lf 139104127639725) (lf 3219847))) (node (node (node (lf 1302663) (lf 16643981329) (lf 1302663) (lf 1302663)) (lf 9076653869361651826838) (lf 48933972287513) (lf 2023607)) (node (node (lf 7896026205551422750854) (lf 139652339056726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819325111) (lf 139103053766869) (lf 8523817057)) (node (lf 123705863938201) (lf 114912455614661) (lf 16443613349) (lf 3522875)) (node (lf 12684992683) (lf 8855446076609906966672) (lf 140203907735787) (lf 12080685108)))) (node (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 1744981) (lf 132507191877809)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 12416622745) (lf 123709622395033) (lf 17114833147)) (node (node (lf 102814874558611) (lf 139654620758136) (lf 102814874558611) (lf 102814874558611)) (lf 12685090977) (lf 69825498701911) (lf 3178765)) (node (lf 12148121765) (lf 981897982156300482) (lf 61030076801067) (lf 3391835))) (node (node (node (lf 188423) (lf 16107044871) (lf 188423) (lf 188423)) (lf 3691405347) (lf 9003002018649834291348) (lf 2023635)) (node (node (lf 117108525703317) (lf 138550679928886) (lf 117108525703317) (lf 117108525703317)) (lf 1126003273486385306) (lf 138003676373211) (lf 139105067180253)) (node (lf 14832378013) (lf 945866985711370435) (lf 140202833862863) (lf 3490073)) (node (lf 11208532105) (lf 14832738501) (lf 62129722712141) (lf 3359091))) (node (node (node (lf 1417349) (lf 13422362641) (lf 1417349) (lf 1417349)) (lf 93696104730989123407855654) (lf 48934106603593) (lf 8121147447)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (lf 139100905971885) (lf 68725718605901) (lf 140204310257855)) (node (lf 12819095703) (lf 13490512067) (lf 123710025113761) (lf 3506485)) (node (lf 129205167022243) (lf 16040845519) (lf 139104396091597) (lf 3441021))) (node (node (node (lf 1695903) (lf 17046683665) (lf 1695903) (lf 1695903)) (lf 66524279136309) (lf 123709622509781) (lf 13872496543862660726840)) (node (node (lf 119309428007063) (lf 136354072559706) (lf 119309428007063) (lf 119309428007063)) (lf 12819292335) (lf 123709890928845) (lf 8389533793)) (node (lf 1335331) (lf 7969930299079227113608) (lf 15839297700) (lf 3547567)) (node (lf 15906250925) (lf 5704933443) (lf 16175194319) (lf 14362386518)))) (node (node (node (node (lf 1597603) (lf 12214919222) (lf 1597603) (lf 1597603)) (lf 1450159) (lf 12544182333624451366932) (lf 1085498367919390896)) (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (lf 2039993) (lf 9150593986187708924056) (lf 17114816747)) (node (lf 120409073901723) (lf 104466222547104) (lf 69825364451407) (lf 3293453)) (node (lf 1368103) (lf 6241755211) (lf 109412288176133265261412394) (lf 3342685))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (lf 11363464596172608782356) (lf 103367511405016791359471638) (lf 2040053)) (node (node (lf 7822230220957885309060) (lf 128655343566906) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 33539064504349) (lf 9224371956933029675210) (lf 1139548161054703836)) (node (lf 8117414157133615939732) (lf 11953832472922519257092) (lf 122610245099679) (lf 3244321)) (node (lf 101166211170440) (lf 6375989319) (lf 13429788193594314162220) (lf 3539315))) (node (node (node (lf 1679533) (lf 14362484822) (lf 1679533) (lf 1679533)) (lf 93696104730988573316399126) (lf 66526963769431) (lf 17114800375)) (node (node (lf 100615985488019) (lf 136353669906516) (lf 100615985488019) (lf 100615985488019)) (lf 34638576148527) (lf 68725718556701) (lf 1148555360443547838)) (node (lf 1318945) (lf 14430036163) (lf 1013431976714764496) (lf 3424567)) (node (lf 1417261) (lf 132505178595529) (lf 9298240007368015970476) (lf 3441023))) (node (node (node (lf 270353) (lf 109961363914776) (lf 270353) (lf 270353)) (lf 12416639157) (lf 123709622509769) (lf 1121531563521802424)) (node (node (lf 7969822190145161576596) (lf 131956428636256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 17114325151) (lf 139103322218653) (lf 3187075)) (node (lf 3422871587) (lf 972891882211803272) (lf 16510730438) (lf 3244363)) (node (lf 8707709976289488486564) (lf 6107586627) (lf 17114718443) (lf 15704563818)))) (node (node (node (node (lf 172037) (lf 14228185172) (lf 172037) (lf 172037)) (lf 16174686381) (lf 134705007239381) (lf 1007667)) (node (node (lf 46730922074131) (lf 102266795671606) (lf 46730922074131) (lf 46730922074131)) (lf 34638710399003) (lf 51133398212635) (lf 16846250171)) (node (lf 981886983818403986) (lf 4765294659) (lf 105785658228184424664121374) (lf 3244303)) (node (lf 1368227) (lf 7315628109) (lf 131407411765419) (lf 3359083))) (node (node (node (lf 13490135177) (lf 10200743953) (lf 13490135177) (lf 13490135177)) (lf 103916265447589) (lf 9076798002144061571270) (lf 16980549845)) (node (node (lf 30238650343447) (lf 139650460008506) (lf 30238650343447) (lf 30238650343447)) (lf 12685107373) (lf 9224362949183415074970) (lf 1139544861982818492)) (node (lf 6375596059) (lf 13758963909) (lf 140202699579551) (lf 3162407)) (node (lf 32438747504683) (lf 14027448519) (lf 16980484331) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 15033573472) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 855785096552431766) (lf 66526426882073) (lf 2089207)) (node (node (lf 6715326495144419672198) (lf 123159664394326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823216705567) (lf 123709890977997) (lf 8523849849)) (node (lf 10805829785) (lf 40136939708425) (lf 1013431976446263456) (lf 3391803)) (node (lf 7315234853) (lf 132506252353741) (lf 62129856929839) (lf 1187845))) (node (node (node (lf 1450129) (lf 131951596797976) (lf 1450129) (lf 1450129)) (lf 12416639129) (lf 136903762043033) (lf 8389615707)) (node (node (lf 1269787) (lf 131957099724906) (lf 1269787) (lf 1269787)) (lf 140200551833775) (lf 9298167940976811278492) (lf 3293443)) (node (lf 11476983971) (lf 12175256455500821782594) (lf 135255903748262) (lf 3473749)) (node (lf 91277957943850287122169894) (lf 14295916739) (lf 140203773485231) (lf 16644087928))))) (node (node (node (node (node (lf 1335429) (lf 1187847) (lf 1335429) (lf 1335429)) (lf 12819226795) (lf 14698569923) (lf 7584194609)) (node (node (lf 1812127763) (lf 102266661453876) (lf 1812127763) (lf 1812127763)) (lf 1515701) (lf 119311307448473) (lf 8255266907)) (node (node (lf 10404368998033204142098) (lf 138554572243056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819341473) (lf 53332690034767) (lf 3547567)) (node (lf 11611185315) (lf 129206509461699) (lf 59930565173323) (lf 3424599))) (node (node (node (lf 1351813) (lf 15033171975) (lf 1351813) (lf 1351813)) (lf 3557187619) (lf 9003002018649834406036) (lf 2056437)) (node (node (lf 117108257235091) (lf 128655075131446) (lf 117108257235091) (lf 117108257235091)) (lf 855787295844155546) (lf 104576584816600607743361050) (lf 8389500989)) (node (lf 14832345243) (lf 14161584323) (lf 123710025162959) (lf 3162391)) (node (lf 12282290339) (lf 14027432133) (lf 1126030764498567338) (lf 3285391))) (node (node (node (lf 1417361) (lf 12215001142) (lf 1417361) (lf 1417361)) (lf 1098979476296204436) (lf 9076798001593970114710) (lf 2023543)) (node (node (lf 84023517438318590189256710) (lf 136352864600136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16980091061) (lf 51133398294605) (lf 140204578824415)) (node (lf 14966595743) (lf 47833655337027) (lf 1843297) (lf 3375413)) (node (lf 102816082649251) (lf 16040714443) (lf 16980517101) (lf 3375485))) (node (node (node (lf 1433735) (lf 16644186232) (lf 1433735) (lf 1433735)) (lf 1107989974220062870) (lf 66526426865689) (lf 16577650871)) (node (node (lf 84628054252200188107210772) (lf 123159932829786) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12819325103) (lf 121510733455517) (lf 8523751521)) (node (lf 15100813469) (lf 119310502125765) (lf 15906414757) (lf 3211583)) (node (lf 15906218155) (lf 1728595) (lf 132507192090831) (lf 12214902838)))) (node (node (node (node (lf 1597575) (lf 12080021511) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 51132995624981) (lf 132507124990160)) (node (node (lf 14161191059) (lf 119858847760436) (lf 14161191059) (lf 14161191059)) (lf 16711622837) (lf 136904298930329) (lf 16980599019)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 855787295642878112) (lf 52232909938767) (lf 3195149)) (node (lf 1417381) (lf 1053955576194228418) (lf 109412288176133265261609034) (lf 3440987))) (node (node (node (lf 319495) (lf 16107233392) (lf 319495) (lf 319495)) (lf 1482805) (lf 1761367) (lf 2056403)) (node (node (lf 117110136348821) (lf 139650191573046) (lf 117110136348821) (lf 117110136348821)) (lf 1126004372998013082) (lf 121510733373595) (lf 139104664527069)) (node (lf 12684861589) (lf 1613893) (lf 140202833862815) (lf 3522841)) (node (lf 12416589989) (lf 15906480325) (lf 62129722712109) (lf 3391859))) (node (node (node (lf 1679493) (lf 13422960712) (lf 1679493) (lf 1679493)) (lf 93696104730989123407855638) (lf 66526426882133) (lf 8523800663)) (node (node (lf 100615985504407) (lf 119860995244116) (lf 100615985504407) (lf 100615985504407)) (lf 139100905971869) (lf 68725718605853) (lf 140203773386943)) (node (lf 14966579351) (lf 118211393167559) (lf 123709890961617) (lf 3522869)) (node (lf 837765199746654370) (lf 62127843434569) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 1695919) (lf 17046839422) (lf 1695919) (lf 1695919)) (lf 66524279136281) (lf 119311441764553) (lf 136905708437720)) (node (node (lf 119307280490633) (lf 138553095848026) (lf 119307280490633) (lf 119307280490633)) (lf 12819292319) (lf 139103322218709) (lf 8121098337)) (node (lf 2617548835) (lf 936859236700815496) (lf 16376168612) (lf 3342661)) (node (lf 12684992677) (lf 6107619411) (lf 16175194287) (lf 14630821978)))) (node (node (node (node (lf 873787397950718084) (lf 12482723847) (lf 873787397950718084) (lf 873787397950718084)) (lf 16174686383) (lf 12544200348022960848916) (lf 132507124760752)) (node (node (lf 945840594210685075) (lf 136351522422836) (lf 945840594210685075) (lf 945840594210685075)) (lf 16711622809) (lf 1794139) (lf 17114816731)) (node (lf 120409073868947) (lf 104465954111648) (lf 69825364451359) (lf 3326221)) (node (lf 30239724199971) (lf 7315497035) (lf 109412288167125515646877738) (lf 3318163))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (lf 11363446580124630417428) (lf 103367511432038939215052822) (lf 16712114389)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 68723570860085) (lf 8191345281055680184474) (lf 1139548161054703804)) (node (lf 1302559) (lf 13490495683) (lf 140202699612367) (lf 3178789)) (node (lf 101166882275464) (lf 7449731143) (lf 16175177963) (lf 3252619))) (node (node (node (lf 918828892453732484) (lf 14630469649) (lf 918828892453732484) (lf 918828892453732484)) (lf 105015777091751) (lf 53332287348761) (lf 2040055)) (node (node (lf 118208171532435) (lf 138552693194836) (lf 118208171532435) (lf 118208171532435)) (lf 34638576148511) (lf 105180088500219139439820828) (lf 1148555359906676926)) (node (lf 10625756950164884652048) (lf 14430101703) (lf 8302034753247350751392) (lf 3506487)) (node (lf 3020251173) (lf 132506252353743) (lf 1957999) (lf 3178881))) (node (node (node (lf 401425) (lf 116558433779736) (lf 401425) (lf 401425)) (lf 101717107974297) (lf 136904298930391) (lf 2056315)) (node (node (lf 7969822186296669536392) (lf 136354475212896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200551866551) (lf 139103053717709) (lf 3195139)) (node (lf 6644129827) (lf 58829979623499) (lf 16510730406) (lf 3375445)) (node (lf 1433647) (lf 6107586579) (lf 16040943823) (lf 16107044869)))) (node (node (node (node (lf 303109) (lf 14362001415) (lf 303109) (lf 303109)) (lf 16174686381) (lf 119311307415701) (lf 811091)) (node (node (lf 46732801122323) (lf 116560447045686) (lf 46732801122323) (lf 46732801122323)) (lf 94905178124558541550665770) (lf 52232909840411) (lf 16846119099)) (node (lf 1286173) (lf 5570601027) (lf 123710025195735) (lf 3260687)) (node (lf 12282355879) (lf 14027432139) (lf 1126030764565946570) (lf 3391851))) (node (node (node (lf 7379382255801213173892) (lf 10201735192) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103916265447573) (lf 8191327264458147414166) (lf 16980549813)) (node (node (lf 47830836387863) (lf 116561655005256) (lf 47830836387863) (lf 47830836387863)) (lf 12685107357) (lf 9224371956382669815962) (lf 2089087)) (node (lf 6375596055) (lf 14295834821) (lf 8265145767599913156766) (lf 3227943)) (node (lf 58827831877675) (lf 14966989007) (lf 15906726093) (lf 3473785))) (node (node (node (lf 1302673) (lf 15704662122) (lf 1302673) (lf 1302673)) (lf 1107989974287311014) (lf 66526963769429) (lf 17114783959)) (node (node (lf 7895918115861830975622) (lf 131955757547606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823216672799) (lf 139103322218715) (lf 8523849841)) (node (lf 123705863954585) (lf 57729259986953) (lf 1013430876934635680) (lf 3440955)) (node (lf 7315365933) (lf 132506252353737) (lf 69826438324303) (lf 1089553))) (node (node (node (lf 1712273) (lf 136349643374616) (lf 1712273) (lf 1712273)) (lf 16711622839) (lf 123709622493385) (lf 8389615675)) (node (node (lf 32437539397651) (lf 136355146301546) (lf 32437539397651) (lf 32437539397651)) (lf 140200551833759) (lf 9298154428528259072156) (lf 3326211)) (node (lf 93469629776035) (lf 113813212455107) (lf 66528037642313) (lf 3490133)) (node (lf 11879702695) (lf 14295916691) (lf 17114718415) (lf 16912449541))))))
set_option maxRecDepth 524288 in
private def p2368195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1405980fa847f01ec03c805f10120394046829901f5025604a80df80f601e402f880901be038c14680fa81bf09d432189a2812b02dc42a805f1012026404680e5012a219c2278092812b196c4bb409387d2192c494408f90a621541f48503098201fc03d807900c6017c4048049008a1f8431684ab09fe151427d8a110a92025411f8257016e024c07280df002e0cac193836d109e1134047829104ee219c07d864b013224a2047c07b00f2023c14080fa84af18b4429807b00f2095c227845110ce20fc0798291011d095e506807b00f2095c41f80f3051a023a12bc853141a01f403d8a1b1406028c421831504f209a4314862f0d6e140c030804705a61b3c12b87890e0a1d5c13a88470182093c2de822b03a20ab44254a1b941a286c03e807b0629286e3bb87090f06140c36782570c96194c502886684af18b442983e9086610c40608345108e095c2be4a0d80fa01ec18c42598132028c1228842847f12ac04a8049008a13ec2a484ff00be018c2a28a110c5e18b442988550a06130403e807b04b208fc41f83170da60ac45068a15858e210a13cc64b0ca6219c13c8846941b11440518a0312aa283204ac05f008a025408d4a0f818210ca506c061008e09a411a822510960abc2fa81d081bf017c404809301bd08fe429807b00f2017c404823f011e03cc07d80930502039211fc62d10aa01ec03c805f10120a44433864b089e08fc07980fb012609dc072423f87d201ec03c8099047d0966316862910a621541f4850300f601e4506883f141e219c325844f04b20264047823f940608fc3bb80f90e1202dc50a425980f601e402f880901e603ec12c8a1a941f18b45074a1b81260392047c0450fc2023c0594a0d942628344334a198eee285e32980c10e1228563c1843294271144158864b05e20b1c423884304de030411180a30866281e50382349423005400884ab0092011427d85290815283e3198a0d860619ca505c5230ab528261f48410850701f403c82831395281e33a8746940b09fc4234a0387d2104a500c1a70af927fe1c784be93fb1a3435a49fb8d321b4a4fcc0c1107d27de060822b049d27d634885448f8b1d443e8872886bb10d41ae80e88def1f1437b470f8e1e01724f9c223049d27c603e807b04da276a4f7c0a1046925b6051896c93db089442549eb80fe01f44a3470d8e1a010a4f4c5030ab5279e0d189c293cb0fa44f1c0a3082527860c0856c93bf0d144eec32f06dd1bd64a388628de71bd437949db93aa211a4ecc7c112b2104a4ebc6dd10dd2756178831693a7186443149d1837e070c25184a1020204141bd83771241273e1fd84b892cf18f44e7895b0b9a259a4e7c63d0d721adc27c898093070f744c149cd84f6272e0d181b692b70b2c4ad49c987560e9c2b449c788020fe427f49c58bde06942bb49c384f6097a4dfc9bf138313cc2e886b4937f171435a86b709ea256a4cdc357133526f61d68342937717bc30b49b580f601fc42a885d08ee15724d9c9b30ba2174c4da49b990c626de373886e8b9f26cc2e785cd136b248c02b82cb0d7126ce35a86b70592248a4d8c143029a0c52491c4eb124526be17985f30db126b62f883d50c2d26ae178868d0da92676149899c935312342ae49a786a215d24d2c2210c31268e0c88246934318ec35c4975825a0ec44ba494b858e252a4cfc64311851dce3d58772933b05a407c499b8bda15d24ccc5a90ad1265e0ca857c932b069c1314993832615aa4c8c5eb0aed0a4631c82910ce51e1e3de87868ceb1f443c1447d88fa196433a498f8c4a25860c8856a8e430a1c4b0470180ba1c04390498d856e0a824c5c27f0cb619c24c4c5c900ad261e16386b8930b173430c49838b9218624c0c5cd12e91c0e381877a92ff0b94130497d834615da4bdc53b12f317fc368420b841601c24bbc2790c7219ca3a4c7cb0e9125c632c897092eb173c02b472d8f361cb24b9c353088525c631b866e8e631f0c398496f84420c5a4b6c3e9082925ae14a867084cb068c13249698bd61b4a4b3c4f70d691f263e587c892cb247c3a349638d2212e24b0c22106311d3e13d825c84cb09ec13247078e0e1d3a4afc221036d25762e3861892b70b2402b49598e0a1dfa4abc6350ce125563bf89538f361d324a8c7cb0ef1253e34686b6929b0a1c0c881b08f9f1f443e7494b8322190c121473f8f6e1cfa3adc7090eb525262de868f0d6d1dc63db877084e709cc4a249478bd6185a4a2c2c70631250e31f868d058e1ada4a0c663127f0d4c2bd493d844a0adc11943a587460e9249dc56f0ad60ebc2e58056927315bc2b583af068524c61e58930926f18041e58070926b07342d349338cae18c23cec7d10f3924c61078070874b0e9435a492f90f6028c44849199232000a496c2ab02a212e2495c0c1049d24a62198413124b24943c149278cba18c2492c7090eed248e27480568e3716842d381f3074a015a387c71b0df3010c37c870e8de71bcc00149218006010c37987c30e19247e3e887508b8b174c02b45c38b8a170c02b491d86a610f248dc6270c4a1b4248cc05d0dee1f1438d49178e360172381c7030f99245614080f8922706742bd4911834615ea461c1910add11a646188dd08d22302461c45508b2230a22fc91108be233422a88d088bf117c22788dc92232354470844b11ed) (ReplayFast.packedGroup 6 0x157437686e10a02218c43786370d2e196c13f86730bca0a5c4a280dc88e31abc4338855008a012423884770a011abe42a86af10d624544eb47598c8218c2357c8550cc61aba384c76d0eb11abe42a870910c6024c348840100fe01f431886af0c31245638488630bd624524a2c013012227fa48ac08f01261a5c32d48c3880218c23d4c0a313c208da384c7090dd221aa3c1c6430c611dfe33184408e13024c26f87088ef306742bb466f80fe01ec2ae4093811e01fc049807b008a0124337855d09f91d5634686d08ea31eac3d4471d864a15a2337c63b01261c7443386570cdd1c762a488630126023c03f807b0aba1c26377885c853306042b542758cbe10f2049c859011e011402482750a8e024c42a89b508da219c27f84c1089211b44298475109e11e441f808f07d6037c14c87050c761c7442187090f761f2c3bc8411065e230a384c7090cd91c7638482788daf1dfc4a982348cb7197c368436d8b8e0db211fc277049d024e04988670092011413a848109fe123c41f885310b20fbc22484c1047e21bc288865b0dae210a32dc0a314061ddc3e887830196196a11fc2750126219c247883f0092011424084ff10a6112404784c10caa1a3436a82d304fe211c36b884304d608fa36bc07d00f60a2c4a2423f8182194c05182231406093c48f87768127216413a808f008a012426080930a2221bc11f86d709fd1bd61a281950af51b5e42984490dae123412c884f0e0a1a34325807b00f219b43dd87b90f961f443bc87511406026432e86d513560b4c1758847109608ac12780b708391b6638e805c8daf214c33483ef085e20fc24980df0d1a192c224807f00fa01e432e89cd0daa211c36b80c10ea61d643e5876d0ef21e2c20889df086908fe42c80930a2221bc13a807f00fa13bc11f46d785a60bc4175884713ee212a148c6d70c561b62049c09304e721bc36e829110d5037e1378271108e037c421425984d227c41398842812721641f7827500fe01f412c8755012608fe43586e90de9024e224808f00fa01ec03c84c109de1a343828853109e123441f865d139a1b544238a1301820c640498287047d096613489f1108609cc13a8045009213fc2418259107d1d5613a864b10b20fbc224808f008a012433687b90fa21e0c3aa886b09fe1ba42418863107e032c423865d0bd60bc436c475587de1124325866d0f721f443c1843308620d143dd87cb0ef201fc03c84c109de214c501841101320cbc3aa836f109d1d5605b8669085e01ec03c835b0926107614980f084eb216404780450092217427d84fd04ea1224433875510de1a343778863065717ac32e86d084eb217420e808f107e2454433847110aa0fbc28282750a9226e213ac68d0caa1b5433882d308e22154224827f05d6211c42580cb04561e2413a832a922b217448a886f12e31bbc2a047098c8e193438449298cbe17ac36849158dca21723aac4890dca219a384c9ab108d1c162bf85408a6719844d5432b8ca609a414b89f9049d09fe03e807b05e209fc18b408f865621ac299808f0d67219c374854193d6218a047c533011e18dc32a896a86570cac047806300be1394277853e8a670cac047806300be150c26d85448657023c195886f0a6621ac37086dd10ba219c24089708a67023c031805f09ca13bc2a0432b811e0fe402480450a5214cc32f84fd0c7a1a34318409580fa01ec4ea408f8092011404780950a5214cc27d4095812a0cac2a488628cb70a0c423454980fe01f44ae432b865626dc42e44ad814608da195c095011e152419588670c66196433744ab8f7a1d521b6c6e310c50cae04a829990de0a4603f807d0dc62574431428581a6245213cc46701462764336427380fa01ec134894481bf01f403d8272812b023c02480450a02147c27f408f80c6017c04780950a85023e0248045011e140429184fe811f18ec32e80df011e18c213bc78904eb1e6c3ab42578f0a1f2c3d7423f8146210a04ac5490129037e031805f0092011425684ff0d1a151204ac25710a6215406f8867089e025428184c100fa01ec0248045047e20fc13a852304b213fc13b88430146024c50180c10efe211c38282f10e9a0c5415882c113da08d213bc07d00f60b1c143831884eb018c02f886f0a8a137c36e886a84af037c433806300be0124022885d0a86095c280425980fa01ec134826f13b5095e03f807d00f61bbc43186170c321b3c3598314847f01ec03c829301f1037e42a885300f2025403d80df01f220fc22883e90a06130403e8047008a08fc33986390c66210c0518a030eee1c243c180cb108e0c644bf82d0847f215422883e90a06130403e807b00c2017c312865b0caa211c06587830e121ddc50180a304b2210c18b82bb0601037e42a88530a06130406f8299107d037e147884307d211440518a030eee1c243c18a050197194c507409590a6140c260806300be20240248045047e21742a1850101be219c32a8633012a19cc065827f01c5037e42a844b016e01ec03c80930132037c12b8842847f02dc42988550a06130403d8079012a210c11f8867089e024c04c8257814620fc14980fa847f214c2608503012a210c05b885507d2017c4048049008a032c41f80e308a2028c32d8a030eee1c243c184330c9e21bc29184ff0c6619ba065c07b00f201143f0823f0196)) (q (ReplayFast.packedGroup 6 0xac411a4a6d87860e3a4f7c5b70ad126d62e3856a85bb089415a89ee85b70b7416d8916919f08ac4da48439086002c007800d0f2d1e4e26888ce8dff04ec043810689af135c37f879294d700343d6498b8c6a262a534c21f0c31299e320833f08450cee19d8422876f0edc2184a6589820ac435c417d82fa073a531c3e911c9298636b8a0292e711ec4b941a7834e0d5c2c8432186421e22529c66714a511f63f687e3052e11f252fc3ed0ac21c7a52ec3e90865296e11282b5014a08d2461c14706291646007800b006d0e5e2c883970b3113962db856a874b18cc34884e50d721ad40f983fb11860e942de85d100ae049409784bd085629661e2891494af178c2ba49498c76252252ac323088d278e23089e287ef0fdc37d45c38c7a170a529c0d3088129462b083f50f1111ce2398422949f27241f04a4d87ee0fd40818918948f1d7c3c789d1053d08de20a8237065e27c60c0856e936b0b6412748f387960d6241dc6570ae920de1fe833b065920ae16e82db0e1d19ce0828920891318dc24486728b871a3c41584f909ee170c419c95b0d6d20be42c800f001600343c640038076000c3b74673852e19ca415c68f0d6a1ae416585c28a1320ac28488e70a222372284c5090a1a236a415c8fb11ca1414478482984560932412c53b0a7a003a410c3bf07920dca40ec645015e0b141224437818210da0bfc209041a05fa40ac1a50af9204603783c50b4e079c0e744fd809e012c27e88c281c7053c071480d8cfa19ec474480991e613144744801804e26d23fac027004a091a3f7c67f0cf222f23edc14f01c910a63fe886700ad098621481310845036606c82608fa319f433f88b083c307842d047cb8f5e11543db47c38f1a13143d747bd807200dc2be41e78b3e079c2d345cf8d22173a00bc7f9002d1ede3f687b68f6b1fac3da47b38fce1eca3d8c8010f611ebe3f987ae8f5b1ff43d647a7900a1e9a3cdc7f50f351e5e3f287968f231f8c3c8478d8fde1e32133c66504cd01c63f080708ed71f843b54033804600ca01fc023007d006e039802b003501c63ed8070801f003c038400d801a01c2005c00b00e1005e41780168f6f208400b47b5903a005a3d9c815002d1ec641b80168f5f20a400b47ad9066005a3d3c83b002d1e6e41580168f2f204400b4791901a005a3c6c825002d1dae404801680cf019c00b406580ca005a01cc039002d00de01b8016806700cc00b406980d2005a01ac035002d010e3b5804280071dac001470b8ed61c2a37ec7970df901763d3805c8dff1e9c37f46fb8f6e1bea39cc7b70e711cf63e1873c8e4f1f0c393471f8f7a1c7a3c4c7cb0f5d022e3e5808a8edb1f2c3c6475d8f961d7238bc7d10e2d1d963b687648e5f1db439747138f361c4a3a1c79b0f211c963cd87888c471ed431147238f66188a38fc7b10c451c5e3d6862283fb1d0c0fe408b8e46022a389c7250115017638f805c80871c5c02147118e22010a37fc7130085000e37f80028dfb1bf400146fb8df6000a49ac69d1269274634489d093d71a4c523471b8d3a1c6a4bac07b12e909e6138827893bf194c4ef49878c7e261a3d5c65d0f5526e633289ea92d709f44dc493784d227c21a5c65712d5084601c8936818f00b4063415780ea055a03bc0770421061600f8184833300bc0cc433580620d2a01dc0210669006e00d803a935701fc4d549bd805226f21acc03906b10f8603f83e087cb01fc1f243e380fe0f8a058c025016102ce01280b2807f00cc01f416b80f605aa498c0391261037601a80dc81c700d407140e1806a0382072c03501c90d0e0148342816b009405a491587422452525c45d0195292601e80f8948f0b044ba8318948b0ef42ba4a4386ae15f2520c1690abd15562ad855502d2124a51fc163063128f61e683bf0c2d28ee30883c10c3128e601e8372946f0a5446a47ab8bd627ea3d1c7ab0f450dae1a9847506d528d60d6836e946700f407d499b8cc6266a3a5c7bd0e951e7e3e5879e8247048c1894a318cae255a517c3ef119928b61ee855a92eb1adc4ba86b8945718fc35b47198e320172514c65f0a521b52050c0a1057208d238ac0430f2e1c52513c511144b0fbc2184a238262155a467c4c5119d288630883ab0c2d0a5632b829512ad287e0b38314943b18ec4d94a1b86a6198c2ba46f78dee000a509c65d13f528460e582a8937f18ec4df4a0f82fa0aa2506c5a90ad528161ec8556887f18b421f49e78cca279a4ffc3ef119d27e61ef861693ef0cf42b4471b855e0aa4092871a9313172c4c449ed8d3616824f5c1a304bd278611582d905412286325864d1141099e0d38266874b0fec27286b9139e12d40f98125074a015a4bec66512f9277e060845b0869276e27c84f700ad276627984f500ad27562258a0893730bbc0678260936f1a5c34f88bc927324e44dac0290add26ae1d583e08f5f1ebc31149a3831215aa105c03704150be62f982f90da525fe10b85f30c2d25de01280290851227611282231139254e4198070928b053422347198f861c6248ac325071d095e31182570861230e012802908551dee11282328d5f088c495465b880e18c232cc7bd0ef511c62fa86d084ff1abc433827f0c66024c34888550cb2230a13fc8550d5e219c32c80930802023c03f807b00be01144048063009221ac2388441136a) (ReplayFast.packedGroup 6 0x144d9437d800a26fa1a4c00512b50c7600285ce845300144914095800a24ea02bc00500ad011e4a88a0307d210541cc831d065e13043cf87490692197402388590d2e089c42e84d110d618ec04a86b9045229ba113c07f00f6282a04ac8590d2e201c3ee863b0d721ad415885a90b7a08d442f861d0c42088c1128227108e212c37d82f70eea1b4c1be85d70b1d011e260811d10d61a3431d86b9056227c411d4045881a012402380450852023c031805f00c220bc1f78503089210bc249883f01461b34065884704f60252366c07f00f21e144a889dd0829023e031805f00c220bc1f7842f0a7e023c28189370d1a1124325807d00f20d1421887850e4a1d243e0866d0e0a213c23f848d06ce273431d8853107e15bc42386b9014606041118639856208e231bc3a1071913f63328262891300143de41e383c6073a23ec2871295102e3c487bb0cd90ed6346840a861718fc163830b0769115e1438310883304a418a440b8d260c020b5c12d02d50ed60948244827310d41da843281cf02fc219813901cd0556219815501cd0e962fa86d286bb182c2ad430387de144421942df87ae183a145c2f713f5090617889b8804f0fa421a4023896a0f342cf4005804e0014011827b034606d20bac6270c4a2a020b7c17502de08ca0aac15513d108fe22880ca823b0fac264841281ef1ce40c240f38a320d2421840e187d211440518a9d046a1d1c3a686750e5a0d7205ec0a308a21b5c4f240718d261ae200cc3eb08a227942888a18800b00143fe8635100100262ef8718800f194416f80bd049d001600280190dba2012002c005000e00243d8863b10010136127804b92ca08d2012c287048100663f380250012001c0028027009a0a2c02587b101c20b4c36582eb05e60bd436680710a5a03cc00c87e5048e0c0c1244019800a002400385370f1a14ec3f683ef0ca614b43e183c90fd219fc281847d056e0064408879a803308ac3ef87d90032291c2558997049903ce07986350ff903ce3f98005000e002408e40e1809a2004027c6250c4e1b4a025c7e70096013c558834b0ff9013e0048007000a18fc319879704da1eb2025c63b0fce013414586370fda194c00287db0d1a140c004800715661e5c111804b0f5a13f41f3862d0da60b4c17982f500e214dc296840b0f96013c3c880c1047e032a027c0250046013c35c841901ee0c2c079404f804a008c183830301e1012e003800500122acc3cb82230c6e1fb434685030096013c32a86d305a60bcc17a80710a6e14b43f983a50fc6122407084fb060e1ae21d2c457074918de346865f140d13f634689268517013414540ed87d603b2248c62d0c5e1b4223ec26904da1ff432a86708517246c400411d8dd61ec2026c7e71556013408e8800828f14bc36a411d8c4a00240038005023a1eb417a86d50a5e1fcc37785eb0ff1047617a8009000e001432a86d50a0614bc29c853d029e051c3f987ed01c21e441a586330c7218dc3d887970fd61f0c22540e1804a008c14b80f0809b1ed455582f50fce012c0048007000a189c317868d0d321a5c36387b10fd204743c6822b12ee1fcc27e87c30fd6013421786eb0ffa11f423080e10f2e09ac076c0a315310386012802705150136002800700121ec43f587f30fce009401187ed0a0a0134076815301c203ec14b86eb0f5903b60128009000e0014013815d0f22112c3f28247061a0922026c7ed000a001c00487eb0fe61f9c0128027009a05743c8849108962aba026c04d009600140a980e101da1fd4168831292ef1a5c02580050d320474363868d0c5e189c55582f500da013c0b08153155a038455b84ff090625da55bc55b0ab2123407683e30c1a0c5a556c6970d1a1b1c025804f155a13fc2ad855908ea17ac1f14aad8c5e189c55b47b58012001c00283e7155a189c34686970f1a0fbc1f587b50f6d2ade2368976955b2aac32e8aad156b0bd436a4aad8012001c00285390a7a2ab2555c60115691ed63da8aab12ed2ad62ff80709567009401382c704912ac6134826d0fea1f92557c7e505170a2c1234aad8f1a0fbc3f64aab88da13f2554c5e314352a061788968940f1b4c29e853b05e601c24f1ca8101d124ae1f484510146281c06547e18ca624aa225c44b07d2032c49289e2874b1f840048007000a194c060824f0eae1c940658a5d07de1ed41d2878c954f07c41214a7988da29e2552c5c10b7e015a551c2cd059e015a550c7090c452a7e2db860e953b0fa422880a30dae105254dc2ab03ca0aba4b0c64312c11ebe42e800d00161eba54cc2b70992255611a895508252a5e0a480dc83f3093c0fc8250868f0fc41a38434952b026c114823486e300f41b84a93801a003c01a4a918bc615da547c46b08b62382546c3410ad12a2e1ee855e95130fac2514a87843e1852542c44f14b92a0e05180e895031cbc3c5472392b21c8a53fc1690ab129f619483c306b129ee27a86b8929315642af83bf07c509fe03d807f04fe156a2e2c5d10b8900a631d89490b7a009c01485708cdf19bc03d807f011e157a53cc3f9084d29de1f58225013e04143894a1d8c4a18a421e49218d222872254c4a90942041408084c7124125263478949059626fa48ec475123929d619f86410ad129ce2b086fa818f0d1c53940838106031a539c3f1086129c61f4843094df))) (q (q (ReplayFast.packedGroup 6 0x23ce2bb88f30af5051e17a81468393072400649278d72248e16585c48fb31804369418b831615aa15ec2bf057a015a3dbc3f90c5a1f642bd83fd0aee0f2c1ac83ff0f6e2486314891b867e06242b747d987f20ffc1fe819d0f6d011602287d8800b011400245c5808a17123c6c0450f19170e02285c2805301140144775808a1dd20d3c045034d0036022800c80170114005400f808a003a38dc0450e351b5e02286d68d9b01143664621808a188230ec0450c39173e02285ce8b1f01142c744d1808a1342214c04508510df6022837c869301141a4431d808a0c72114c045045108460228210812b011404a403f808a00fa443c0451261015e022805690df18ec31a890a90d718d4321889690cf17b41a8c3510af1218e02283b90016003c00680390af1217e2f5865d00be15d41a8820a89c7011427384e300ad2176346869111e12166022800f14d5215634d859e904b011429b853912a51eb602287ad0a7a14ec00547ad808a14f429d800d104a1eb2429c0450dae1752123c0450322091a382c5590aba0ea41f14263808a1994131857b0e0a15da427c84f0dd21bac47a484f91ee1bb4482484b808a13b427880568d071a0c487867d11e11a0e33c868311dd073e10381ce84c3011419f8a670ad215bc13083b103e2015a423c3c306520e32421c045070a015c270810b097104660a48118907f09bc442483782d21572419c5f10da120be17a82f31085204610f8318900f05442ad4805808a1844307821f07ba18841a486ba81af035c032480185b208ac12a40c9819201923fec19f13851fe60ce81b48feb06a42bb47f38f121fb63e986c48fd7054431285770aea1fa61e4820a8fcf221c11588848233024408c4791808a002c3c847938f26234426488e68fcb033405980fa8f330344220425f833e097a17ec2fd0f311f8e29d85fb0da11e662fe86d28e5b088c1f480c10146114413587e10ea61d5c4a8872d0e4a104c26081548097012c3f0476b808a0034007800b0f611c160a689308e0300f40dc46b3841a0ee2358c0db08810ee602283b889531a2c25446af87d61aba338c2230ce119be135866e8cb7190432d44a987d612a2357c22515310dfe1bf87e28acf19142b340ed844a03b2338c26b125519be32986ae81e7193c079465b8b922a32325c68714a110de32984368c67197c4bd45918bde1f0a2a4c44f1405150632783028a3b192c542448f8cc625ca06cc66701b10be634289e083c71a6417c417d840a05f20bdc17b03c512060488a9688ef269c20ec0450016003c00684888417011410543b9801a16421dbc72f0f0101c6160807086db0cbc2b643278c820cfc215428384560942139c2d91051011614a8867008a09ca13fc65d0ae90116022897110b902c600880b084cf18ec35a4259865e267a11ec0a304d608d211dc65d0d3218c2113c72d01d5066e0cd825e81bf004405940938d1a261a047c22304a101f617889c280bf19744c8404580be214c022886b0cde120443386dd0dd21504437405f808a21ac02f807d10de1b74337848f10cd01fe2698333082101f602f804510d619bc24786b280bf1034022886b00fa017c217866f052a219c24986e90dba218c43785eb13f101ee33082f10da901e638087990a39018e1dc83b680bf215402f87e510cd0186197899880bf0114435827f13ad01263318782808f0e2c25a40458476219c022886f06da1f9a022c0930d1a268432e87e70d6209fc02f806100c6024c113882f07de08ec433864b0d1a01fc03d855b0a0619bc22480490b7a0e44022848308fe20fc42780df0e0a0b1c421808f0cda20dc3dc8675019610cc42380b705e2099c3b540458476219c13f864b00be01840318093044e20bc03f807b0ab6140c337844910a60114246884f0e0a011c39287c104b219b2023c3ef0c962a142188259016e1c14325807b00f2018402f80630cda1eec1638843008e026420e404590a6011450a423b80fe01ec049855b0a0619bc224863308ee1204245848f107e152434686b905621a3432a8633047608f4338423b8c6619c4134832710a6018c030805f1086028c42a83e9030208ec1418747142e211a11ec23d064f15bc49c83270c611526337847709161f9c03f807b0126156c02f80630a8a1a44319806100c615242de86031076195c32d83588fcf01fc03d80930ab619bc02f80630fce219c31984770d6a27f44fa47e780fe01f43f3886f0dc6274a3f3c0930d7b18ec4fe46bb8d7a189c35d409389be024a3f2c4770cdd09fe42a852904fd1dae31883ff0ed5039607d80f9011a03923f1c5bf0672167c1e5832c8fbf088430843a58cba1a541d247dd8d3a07342d242478c86091c121856b0ade04bc1d781f300ad1f6e22889e48fb30ec4099805687ef0fd41fb47cb87d6118c20545678d721af4317842b0ace09223e1c1a10aed1ef6346897b0f6a1e6c29e8ab48f6b1a3430087b385e61b4a3cdc847001a002c00787b28f2f0f7c2af4005800a2a8a3c8c0051525171600285c48f1b001455245c3800a170a3bac0051065069e00281a68b2300142c84067800a019a032c00500c900d6002803480d300140344037800a00da01cc00500711ce600289748e3700144f546d7800a276a366c0051311188600289d88c3b001438d45cf800a24822c7c0051301134600289668853) (ReplayFast.packedGroup 6 0x32c4574a658be61b4a338c67114ca112a1f2c3ab07c92bce10d818f0e012bc6246815f0ab12bbe24683df147126161ed898494030294209404b8446012a4e0c66514010bf634a82fc8fc7197c3f1437d8c760df44e08348948f1a1c523404d8ca60132396c6530e591f2e32387ca834f199c0d349998cc626623bac63b0ee9278634e89e0951f00544d048438d36210a13cc64704f127ce32389f284bf199412f48338d2e20ca43cc22510f1263633f898c88ab191c22a492b8a5e24aa1bec63b06f92476331891c927f198449f464d84f619322e7c6e30b9d214e1d888528fc71a543f148cf8ca2233a336c6470cd9244634e8a8e885318ec21448758cd221d221cc3c90871228633289108f6b14a445046378cba1ed2192c3250c6d01160f980448e030a4c38045e78b6e179a571cae311352bb630c8a3b07c12bae11a8aaf0e8d2ba61d685688097028c135804a95cf08ac15b826b153927964f282f895cb0ec41d486188e471c8c2084acf959e2202571c8d911ca02f4441403782f200da570c01301b92b7e0f481ef06292b7622788d295b7238c37588dc95b322b437588a4916722ec37588b295af22dc37488ba95ab23f43748900809b030c04f804c95a70bcc17a885895a30f1c1c74acf91ae238c3ed8898959b17cc565c2f30521284633f8a10955f1a245574ac991ae113c4714ac782ce156a562c293062d0bf633082fc8edf033401a470b8e161dba3cac26d11511366021879509b127ce13689f2918705444614207840e0aaa557c2250e2d1ebe00787ae83370af4173831481b3199c13d819b01b22aba561c293130305a418c48bf870a1f72002c0050d71227e1c282bc8f3705a43cd4877930221dc23588be9117222c136889e94230adc112829e8a37146c36248338a6e20ca30ac5f10c292166005885893c327845084a8589ba2a1242ac479106d179e1c485e710a92ae61738ab895832a1c02b496b8b661c3a3c8c96b0f212afe2a8831491eb1b8c47a4abd879a180a55dc5210a4a003a55cc21906292ade46a83e911c11f6632e87d88afb19742be4ab58182023a32ac6550da92ace53986d8951f0734157487590ea2a3c22e88c08f230ee43c8825c8123024401a450d8a1a2432531ca6311b115362a6831480471a6c0114ab1815a24ea011c38900452abe01a80370e9d07ae0f582d0955b1a6c1c48521096929be53788e111aa114443f4a6f94de233422e887690f319fc43c4aab8bca0a42091c12502452056375876a883304bc20c4489845622aa20ec41d102a1222046c08d006927662cf82090b4921ce136827110e525b647188d7113225b4440411382260192324c65d0c9115f630081a10af906360c689d890f30adc15147e7913a1f9a43ac87908b221d2552c8bb05b222b2551c663087929460a88a509533238c44c88ad0cde220254bc14d0f212a4e48286e711ed2a1627080569503235c1f488e294f704c4099824894d701b45354a6f88ce113c43c44298d2e10a2100c20f040129ae037830094a301b40a58915097d28a6323867b1219286622c844f117d281e50388d8942f25c4487890b0dc6241a50ac3a1064a0d0a505c8b9112e08941504a079196113447249fd915e09b444d49cf80da273a4fdc32306b127d61d383e091eb1b9447a49f1921223ec377890c93d727ac3428681116927ae45e8689120527a632389e9121925c64b8890d0dbe24124f4c64f11c127963b2862293a7274c48789070dce23e24b8c6dd12e110e621c8358939f05440a589cf096e1a6c48a467b8c8e194445544bb8cf612ea4f0c20f040e168225dc9db121d12de25b862f0975114e23488c711c2114c47b49dd93ae24344ee890e931b08944c649dd8dd623ea4edc6790d0224024ecc6450485275e4ec89d71215276636e86e511f1275e37088f693a7274c48486e111e9274e36f86ed11f519ee33c867b12051436470850d11ed270e427890712161bbc47c49bf8c8e22ac32988e092f319744bc49b9874e0d0a26bc66308850e561ca84d6936705340a482ae9003194440049a980a6015416840478d36101c02342d785aa0b5c48b4025832200921beca7b06f9228629585270f4f00343d347bd874e0eb42af464d842a0bb418b45cf8dd2173c487464784c61934323479b87be26a222ac3ef0a0a115421846db88fe098203bc1bf00ed19262fa86da8c8f1e6c45488a10c8e192445787bd135f1ba445649a1831224e24ccc27508820d5c0688790932f18043e146db8d2a1b6a339c1010ce51e6e32682631142191c32488af132e06a44d782f513361e6a4cbc64d04c6228432488af0c8e14f429d85910f35262629e853b0771249e49389fc86a317fc1a8493f834624fa4c3c0cf04b92606233846310e925ee359857a92ef18ec48749758abe149c1f1443f81a609f421f497386921aea131c27b0346098c4f349718dd224224b3c1050115080610086148f4f002c00787a692cb0f340a8820f001906a62f58290834f06a40d3844692b7015c1a0842292a715dc0d4847692970ef41ac493b8906212c213434f869e0b12421c52510850986320826089fb0a4c0b480f480131784004444585ea1b4a21fc1a309f90b1621f844485870b14161805683cf18bc2d381e702f924de3468a2892631a2434388b080fb068c332807c9257057c17f80cf02a5)) (q (ReplayFast.packedGroup 6 0xbd40054b5184320bcc18b481196861b4a164c621059220425a4c66100f6051c5a44b4f82d212342af4b4d854a2c142534b4b858e1aea5a4c52d00152d1e57483489327174c4c949b986ca26e25a0c52d16812d16346837c96870f3429f4b418a5e002a582c7430ec52a861e4814f0015261e140898691e700544794037802a004401b856a94bb08ac5508828948717dc5214405880a100c032492582a2002a46ec0ad0266109a11fc89111ba21ec3ed8925047d14f629e800a815302a403249e384462c12228c45113c6297234ec69d039a0ab2490c3ff07fa24840324aa386aa256e551852710eb135c21d8aa288b721d4470887f08b6231a43bc84b12b5050e0a18556888729bc43b84431227101420180650cc6244a221ca6f0cc621dc22484431546053c59fc203162921de537835308cb21dc43f88d508ca231a520ca411385267e0a780e4928b0ba400546038aee0f2c301481d8812101c0324495888e11041a98494900f05444a2406980d20ebc4cf45d982c2201c189418d8bb22412033c22103610196032806680d30a1c40e82c30319019e0348067001516e62dc8a170bc616dc3ef468f857a0ba418a45b98d1e178c2dc87de8d1f1a3c1be89f095cf05a4246859492af1a8c4ee88e5052e220c573898b115d0a5e32b829712ad2cf646d88e515ee249457a496f91b21324478451b91aa132447644938bde17b4005442d8ab615641ef849285b70b6c28d8916884b0d2418941eb884a18a4216412386260c5c09181ea8b7f17ac50d454181821f8413b8540839f1a5400b85bf0b42167c0e78055108d16fe34a80170b7e170442381cf0b4d1ec6016802f011e204a3d3c29312dd1dd62de868f09a3099c2b483b9875a1dd201cc5b713d9003e34684d080171ec43d3800d001e002c01c83b9167719742bd4859844227e23d8c41d10b20034007800b00720ee43d8857a8e2708941f781050176026c54a87130e991076006800b001e107212ec2f104b92ce631e84ef084d2c8619f864103e21b5a3d8c62b0016003c00686e50dba1ebc1be87b087e30fc42b08788858b11d41a982c4963f22643748894940b0e9c1d6855a938b120c19d48a189da2812066c0d1019a271401a443b8cc610ec0a78b1481b322841aa80d8961301142b5433b8c820cea42bc857002e21b2562c6950b3d298e0e0829e93ff2c841e18b1e937723741f488d091b7298c00b89bb11b623324ddc8db13fd0ede0ff89ba81d70edc075418d831a015a4fbc1a31281257e2e38a748f271e4c47788f90986235a1a7c527069d107e2b1878886cf0d9c1a18359083e29e2443c3290ae70f0c1c7454392fa2284177888686df0d3419b836e87b718ec02b85c513ed03c601e8293104a08844af87010772063c01e82210526257c1ed815d00ae14e418c814d025e03c21edc05307b60cf4366857306dd14fe29f80170a8523d60b18a3291b70fac1f488da904b068410a81b68ddb01bc0358215036e082c187469787820f342ae43698ad228ec30c8369149d19561f588f08c3711040688b088b77195c2bb453785a605a4562424791ea27c2055c287048d0096055802483c316ec0f0861088e3197423840178a6e005a291c4e1150a063c04a40178d2e005c32e85230daa051c58c44298cc20bdc36a432b8cba180436840178d2e10a4195853710c61954005800f001a1ebc3768016865710a4195453982ba2b12195c9c30d2e197443185370656209429c861a9613002c5844b37915209b444a4b358e2a2cce39d818496631bcc37d870d0e6606fc15981070545009e018802d004e207a597c095031e015a54fc5e5153d2cb61888317057a0b0c0f98b2382560b42329c3451645095e115865304ad2cae10f861096031b345804b29850200f40cf4187830e086c0d94ab591c6220444c88ad04e22ad241fc873107e21c2524c18f036116561498a488b27164c2ca432d869a0cb22fec2f30bfa0a42593c6410ad529fe2418a7e902b00fc0d9461b902a1eba146c28d048d164e30d8592964b12042234b23834215e2590c3290ae92c7e1ac85748067002c00780328a6f1a5c29b897890c70bcc3ec46558d2e14e417a86548bf317e42d3476b916e20a445446ed8bd6218a00bc0170dda1daa58ec06b007527164e2800c84070f241e68574807700ec15741ff840607fc2bb4205840a08242bb466f91ca226c457866f11052bde46c8af711c92c5e58b862906952c6e1b285568ae715cc3094b19962a082c4438576883b195c20e4b178d3e18d44994b09801e0034584441d807210724bdc57b0aea0834301441d92f6107258ac57b0d6615d21e1c3c7078615d21e5c577079615ea589c3bd0ab92c461f4823e943f287c3664b0f8426066a586c1c50f1a169211ec223047907c62b781f10ad12c2e1d885d4961300e401a8446960f22644568223113222b44408b0584d612b20cfc217033e06da103c20705592c0e39b8184816b04c405a4b01831e15b2275c4eb04522bfe2e28afd831e15aa4cac0d3132927860f789e095f7175c3ef4af980a601442ea470b80a2064c04a428f851e091a01dca9b03a1006e00d870b00750bee17d86d494cb088c38f48338cfe1a1448748258d2e2be4419882515a6299257cc6970daa20cc56945e9843216dc2f486109357185c4d5861095ef1f6c4414af59106) (q (ReplayFast.packedGroup 6 0x15d42b7832306b2252c101855a853316a418f831d10a219043a4829912790c861368271108a20f411082f10fdd0c763e4867f056e0c8435585a9052a219436e86eb0dd221b442d8861063a1894313814705bd0c7614a88650cfe1f2419082b70d5616a43a4856b0ad20604197877b0cd60c72190c32106970a54432432189921b7442b431f84da098c422431d92a2104436e83eb10ad0a5e320833f08fe07ac26088630ae10a3e18f8320850b0e6c1cc86aa8487034c4c58017152e285c1218a8501a6172c10e8a3b0c3209ec5098551062d090e54b83b083272b7c2b640d381a62a5c147801713ba190c00b8a8509be13840c9856b0d9a043614a8a1681a7034c0868523002e034c086834b063a2772086c01701a6242400b810d06962432069c017048622bc31d8635142e005c320863b121e226c11180d309820a14542821f0b9618643088ab505be153c0c7860d0ada22f44de82b707fe2b8a142c0170c6a18ec4ee4243802e0a5c14286270c5218ec4878971052e0a4c00b85b904420ec45428169031e172c18b856d14a2090a1d8c01713b90b9654289dc850b0a5c00b84eb050a148c4ee4285802e25c4487424384422a1452487df14761aca069c0170486034c31a85671219034e00b80d304530a5448640d38452005c12189fd0762011413484eb01a62a14271828481a7005c121889b09d6034c0f842858cd227c42808221025a150c1874229802e090c44d82690ad6063c1148a31121a034c2b442438322190c13482430c862c22069c66904d2005c117827113fa220c06988d909c6139c26d818f012a27c2069c66901a62a140c7821b14e1034e20683ad065e005c48789f10a020884099812d061e284c17288bd12ae100433380d3050a14c452a89bc952f18ec27544958cc61252548c2d7053d159e13189fc815f1aec2b380af0b8929c60d181b084bf199412f8790925b07bc0978056867b0f6419e8374847f08fc46848638b521aaa1c6c5a10b4a0f1c1c647eb94e21e144a88a088f07189c36987eb0da1195e13b87e08c8b1a643c14513856e08f2103c513040e12e425e83c50015144e08a892c884319744318656859b143c28986d884931b5c16686450dae064c12486d7032613e42e28645084215c2247c663091e11ec54842fb96820bec0054a538a5209d458987048d63083c54b443393920f8a05fc3ef0a2602fc219453d8cce14ac358428584f6199c23d803d132a2ca4142840502ba294c410800a8a7714ec29e4abb84422ad61ef86189567212c53f440b8c8e0fbc22c840a944f1a640f18b410da122d633188b48c1b058430683dd0d1d107e2978aa28293052420f464f8c9e289a556c493041615e229ac5350a62002a075c0a301d50b7e24982df083d2a8e17a81a8883f124c00582190c2108b6116841e89af198c48984d7152310f40688b3e94c70ea41f040cd86aa0d5c33180cc948b12343cb4a1385da0bbc00549eb843e015a4e9cb41052105262f5865d148a183a08dc5eb05d6284a048c09102920042048c0910292046a45ac46d06ae10f23d4c1611169078619787a882fb178c3138625152207840be498982d21e9a4bac49308ed257649082608fdf05a413e83168cab1fbc32a49499176011c00b87d092670bc413d831091d308841ef895c9087260c41dc63b0b8e0d242b586bb031e1882419c91d131210123f7c01713d5195e5a086d48bf31d040cc413d827a050450545f78b26165c2ee85db1565173e31783370659170611586fb0dee1b6416b8a62867718bc1a9847512b5029e59c84ef015a0cec2e288770316029a01ac0350212025a2ddc483084e0cec053446f88de098228ec47914a503ae075841289631a2459842db8c9e0b6a245c64715690136111804c880708ac474411182222c721ffc40315450cee1fe833a848f19a4123410d802e173a059c3fd01650196086806482130424032411182220192053c0a700c9045e08b806481670ffc032408181020192009c0130165046e009811a8023004408d40dd80220372094c4f114f204a44ba42fd85fa1a545a4441d8a26031428e4409960e235a0f3c4c9003107260b3894882b704ac0948248801b005c2de85b7001a274a023c8330fde22ea006c5bd0b6e005c50b869b0c6a00342048932801b1704542869b001a0194023838b1576195c10285f8801b003431a89650d361e3408586570c6212cc0e485f703ce0f2a006c6350b822a143c688430c5a100420e84b70712166c4ff8577107616ec2458179001a15bc0ad8b1a883b1a6c29285210962072620e81c90bf1210e2e08a850d3612f455688430b36002c2ddc1a50b75259658b85bd0b6e005c50b49119222259449a4b5d82d212342ab434f88ea0d3a57fc0510c762bfa0f6c3b106260c4409681ed00ad28ae3468093076228aa5adc26311512d6605588948e1f15642af852d07c5096e081870e834f2c641e5820304b6069a5abc15116312af624985788873080c21c897a82d70c64188814502d520364068abd1201248e35c89230d69268620184050c5226825aac06d02c214ac3824abd8d0e23ba4bac9750ab126260ce894092d3262455e49318cba25a2279c4f3069123a616c87e0812f025c03248b585ea0c5206ac8bd044a226a01ac0d50069195649888b50d1623a21dcc65511b1099e1dc826696a7) (ReplayFast.packedGroup 6 0x87c1a0884b158e015a190c22104f629c2109c033052a1d2415b86a3044a08bc14d877b047209a410989dd07c20c8443f826b014622ac46a8221033e28ec51e83d707ef172c366884b158d0c863518033052a27740b482250cfe0adc3a4877b0472026410983e1121a20c400e826905321d743e482210f4e07fc1698a131422263433d8121010a00e4005820b041e17a452481b10c2223fc2b281890b5206fc0e186ab06422354059893a86430074269840f06421c4201cc1bb02d21e9c41887c912a204dc0a8814d0f3613f44638449090611e446a88e107d21e2403f817707ee1bec19883f1141223fc28d85e300710fde3998711020e076426486aa83ff05a41d28980833f0884509831703fe058455d800b007e067a1f0c6a313ba09a411782710dba27f44418221063f0c7c0b4898114260e961eb8a3b0c2e28f4022835c870f09b4452898910e50c7e11087ee8427077415b87490ef60a54482826d16b5077601982950d46181450b416d8b520604593403380660a54091816d0c4e0f120b6c29502da048c48280330cfe0adc14d81dd070e09a400b87c90d4608bc2d586ab078a130428d862f063e21fc0b48a7f09062d043658427062e0c4c056821305a10c7e134826b048222aa0eec29502da048c4828033002e1d243e4867f056e089411a809903ba14a41d286ab0b5623fc2fe831e874b130453c851a83bb1d2415b8225046a026449e829502da048c482801711da00cc3ae87c90cfe0e942d586ab0982133428d83c50c5e109c215847f07c20fdc03783b313a60b4c50881d703b90fde56989fb0afa274a1f0c6010d8e17fc00581610ab628141f143c58cba108409585ff15a50e960918033052a0e1e47f81eb8d2a19742fa812a824700cc0f58b4102461a54238431f8d2a197c3f18147828e002a091c16d02461a8c56a41eb82da048c3518ad505e60e92091c03302da1a8c117829b0dd207ac134826d04e222a443e82f102d21fbc09183130c9a086c49582d11682002c4e981330782156a0f5c01702da0adc3e486e911d61fdc323803305321e7c3ae87490cfe089449e8235063e1aac26684cf03d61c440eb829f05460b4c24e85930bae0e0e32e83258f86274a0f5c16d002e23ac26488d309821fdc4168099030208943258033052a1d743e4867f056e1a8c1c387890ac61bec04d829710fa05a42418a410e1e0e9c0f5431f8c8e05b415b86e90fee20b400b88eb0e9224f41128181053219fc2d485b1063e1e241f58b2711a50c865398788863f19fc2b185b3063d07fe18889a9165905b633f816d00661f2415b85a90d5617ac260865d083e1b340ff8591168107fe32e829103fe2b1a171c6250c4e04aa12dc591001507fe1eb8b1882db17ac0b6417590621fec48c416d82da18ac019860f0c220f5c0ff841f001505b6019865d02571b4c36882f31681013e20f82de80670a5401988f70c8e1fc44138017071a1a8c42782990eba1d243e4867f056e0894110804f05a60bd417882f31422263456c87af0206041413683b3147624f42d485b702e21aac404864b0b81013e3518295109e0884019874911ee013c00b87c90cfe0adc112822f025608d404c816d0b52172435584c10f2619042f582910c2e28f41f0833f124210aa0b6c2210fbe28ec0b685f30f5e234429c892e82570884134826d04e20c5c56c887b02c605d404a404f856e1a8c117829b03021dec136827115b221ec110818f05e224cc59187a680670a5400b838d109e1f2433f82b70dd6131435585a9006623fc2f287de8067013c01982690f920adc33f8295002e0e3426286ab0dd61a8c427822f053616c42d9825b15a6088418b8311025607bc168425b852a005c1c6884f076617c40ee82d312620a44315824b879215d20eec2950ff620c414c875d142226340e0810104b5013e3e482b70cfe0a5400b838d098a1aac2d486eb0ff620c442782990eba077447f85b104960ecc02782d3142226340e08101020625aa027c5f1009e15aa125cad31262189c2b541dd8f920adc33f8295002e0e3426286ab0b521bac0ee884e80671f2415b867f052a005c1c684c50d5616a4375884f0e9224f40c0803311fe077634a83210bca2aac2cf804f078a0c942b840338f920adc33f8295002e0e3426286ab0e9224f40c085a90dd6213c01983eb11aa05b6110856d147618641a0833f07c100ce3e482b70cfe0a5400b838d098a1aac2d88749127a077437587fb10620a643b6875d044a0e0c46a8a5b0df200cc455816d0a16141c48b82d7038228420b6c4a113a20de454840338f920adc33f8295002e0e3426286ab0b621d2449e81dd0dd61fec14c838311aa296c37c8767044a08d4051887f0e1a027c0c085a91062213c35f876d0eba092c17883f70a0612844e884a306f60a7c08186f305c605b40fb8221076228ec29c803287ef09f433082f1159a0a442f8879087071d2449e8181056e1f2433f8295002e0e3426283830d550ec6110827b03710e3647686eb11cd0c7e3ae864b0b120c7a1c3c49b07ee05c443c43838c822832190c75d0bca2b1434a8017052a0b4c5698a11070e0e0c0dd838c863f19cc151431d84062d5a14cc34b063a214432087490f9219fc15b822505321aac36e86eb0dd21304436885b10c20c8449e82350302026414b8a790ad61b340b3865d0bd6))))) (q (q (q (ReplayFast.packedGroup 6 0xa544188647085e113c013878512a201f4409825304da203c12c8a0909821324049883484a710bc14a88310c8e113c013878b0e1200bc016825104a60c3411582d3102e1a643d587d9105a2d043778826861b10bc14a88310c8e113c013878b0e121974017802d04a2094c11582d3102e1a6436a42818cce0a044ca42fb8c761dd214cc7d10d1623ba0eeca191182118c46640c982ba03242ca417393560ef430b416d8ade0c8c49c40958a762662007c00f069501d62f5878280e719740ee400f801e0254430400f80e608844c1800f0dba20ec434400f844201cc007886d034217ac20f828d0c2d01ce039885a806f18a401b840480e71b94375886d10d205b411085c70c762b941a4894e801f01cc04a8861001e216c375886902da08842e38ae515d9003e00788510532215c4368073109a0254430846302e601d40ee884904422d144a68869108203b441e8169052626245618b51074a2d4a14cc09510c21b9436e885b10d203fe1108842801f0254430800f10b60a6443680ff053708844c14299812a21840b98990801f1b94375886d001e21a214bca4915650a361eb800a850b13b4545421385a62622053c4830c82029a0c2c4930aed01ce0b9818500e621b442d83510426017c43042138dd221a43468637028d078e1ef897f1682216455d82210be2002c0b087a9008a156a039c18510ae21b403a86ef0dd6218443480eb001e060c039884083bb1a6451381e30be20bea0dcc4ef08fe248453341858dca1b74371885b10d223a443041738c5619740b9886c8307219c07841738dca1b7442d837d10d105c63168625090624ec056887680e701cc41e416d8dde1bac372886110d221b42e386bc819f05a413d848d15ce00f45198af3019e0cf402b812f02621bb400583d310422d7209ec527116903ae31f82c70d1a1ce43904025827a0b0c01280ea827b014c075c6cd12c101d6131884504da09bc420828d107901ce039807510a20fac261846101d503fe04a88610dca1b7442d8869014313bc2e38972812b1ba437186ef10d221b45a2885a811f16dc2f1808f13de189c2d0408f8bc616844f685a30c560e844238a5681130a542dc4041913e081a01cc21b00ad00ce32086cd0b962ac2003c0070066007e14a86a313b9001e01981dd000e24241108295121a08bc01c803303ba001c4848221042606043a487c90cfe0adc1128235013204f40b68883007e028c0d988d90c82007c0838427033a02ca00fc033000e1d2415b8225046a05b444180a311b2190410981810cfe1f2414a890d0142151c0448647003e0a643cf85b90ad6240c2d486ab0082060c0b981710f12165c24d83948083084c0c0803303ba001c4848221056e19fc3e48295121a1d241128235027a05b401f81b31106232c0ca8647076222bc05188d908da2394060808f0342190404a8167014203f42b7841b013204d41d2800b026e15ac2d486ab0b72240c23587570e4a0d1c04280891072007c14c875d01fe17040208139093612c20b6c03303ba001c48482b70cfe1f2410981810e92089411a813d119602641108089003e0a643ae895102d20a4c4c481ff03620b4c1058a11029a05c40eb80f5030a112424184790e76236446d807f0e2904f604c82210e02220c051829711b102863a482b7044a08d404c803303ba001c4848295121a084c0c0875d0f9219fc150887905a606ec0b881d71312220c54a80a311b204f414b816705a626241108181007e06e413d830d115e028447287b708da190443b86cd03e904f63a482351312220c05188d9152a02641108317062a09ec45780ff81de0884486818101fe028447240ef9576011407740ff81fe041e2788641012903fe3208a7881df11fc3cb40a19106030422e86471072007c0c088cb007e06cc0ca808f0eae1c941a386f31605022601981dd000e242414a875d0e9219fc15b86a3044a27741108089046a0b7409088830a6e0a82044c03303ba001c484829504421a8c4ee890d045e00e6134827113fa0c7c44140078426007c0c081dd00660a5414c875d0f92254433f82b70d460894117829b000e1b7448289dd02d2088409e82930f4e260416989a9142226340b881d702da061439b873b03fe06c4380820b02a203fc38a82850072022408288ed0142235426984168143136c53f403982d21e9c1108293036207fc1058151026e1cc40dc898110621a8c3798039020e04bc07784970142156432084fe81ff20c408f80ff02021b3437988ed0ada0c6c1a184db139d067e2418479156d05b6109875d052a077448281690f4e0b4c508898d0066060409e801f053219fc15b8225010a048404c81690f4e0a4c110803903fe082c0d8400780660a543518a17052a1a8c00389d6827b0c8451440a18c96139447f4007852a1b7443f83e10d4608bc14d80a1115609ac00340a184f6067a003c6dd052a21fc3a482250142084c00f82990eba22ac16c8a1102e2075c59a87c9056e19fc112829504260f8436e874910fe028454a82350146235433d875d11560be416c8a1102e2075c0b686ab04420604117829b099a03dc3998107026e04f4003800b09561f5436285d713f2068440a43e18dba084c0c082950e920adc112887f07c223540518513046a22ac134822114e10f86109818107c20fde1108a3c87c30f5c1fb8a3b0ada) (ReplayFast.packedGroup 6 0x25a4162824680bb00d446c889b07720a54486888308ce20fc4578223014623c4054890f021a25bc08e86af12aa1ddc3c088bd0562277433a872f07be0174331835306d6266c19d8b150af60cdc1748a0f1552044202ec89b11b2220c0518295121a119c41f8a29115e23943378b3d0182039c28784df05c201743b440a98ea6247c4a88237023a25da032c19d03120c3418481b2806b190453a89210db6098424284eb006a16f403289dd0cba17d411d81cf0ae901960328a75006a1e341f2833f0c8202a42b7406594ea00d42db8921067e0cb42cd8064815313ac0548327025a038a032c641067e15bc1a6836f035a15e201ac06514ea190419f81f1006a214c19384eb124218ac084805315f202a434883c3065904264908261067e19040f88035090a1b6c1ed89c281c70c4c0d7831480cb24841308641006a121436d86310cba091a01ac92104c2121436d8a750b8e00d432e89dc806b00d44908758806b29d436683e51242098419f85c70cb613ac243846f0c8207c431582050b2225d403282a7069a02a40848035064e025c27380e3029a06a435042a78c820cfc2b78a750aea15ec3058a3480cb18ac34f83c3065a02a40328097029a0a9a1e1c3c307210f960978045064d081610281d086df248436d833f14ea0dbc19683bb07c913ae320891a861b06243fc412980a611b40944143829e050a0a3c0630bba0c32095c65d025619742ff8601028d05ce32e85eb02e5139632e857680f71984408807a86571a1c38f832a859f1b34543425984b21a344e186c90c562b4c4d3817284b30b3c32e831c81ef03dc12c402d88f205a4016430585e60bd40058305008a1852271c21f0d1d137e11181f889b30ddc26384a089af0a4c51f428185021012267c221158513361108a1f0fbd004e009876e81d3093c3e280e8846f1ddc3a38236898b049404844b1813e029416644298d3210a2254c3430bf111a614a86a30a06213c4ee85eb03522a8c32e885f02e708840b9857483d30bd429c40ad815a07a2222c94f048d07a614988f4836f1124234866912ba117a0dac1b503d206da1e2c31b0841092e34686b70d7218dc1e288f70952103c47082cf0b8a13e446a84b11156092c36781ed01560a4c44b867110fd092e32e8445049614fa258c2f104f607b2167c65d12f20b3a254c65d0c661eb4167cad30da9091e4f882471525091631f8131059e09120d3c95f034d128e32e86010aed12762e28972834f171c32d83490142069a24dc1510fd102ce1fc80b2891f070c1b14489816e0952059c62d01660674479447f86c60a92238c0b7119d11864cd84930fea002a0c6c29503190c9e4908326888723fc449826d114d06360c688fe885f1a7c40e8117097910862d985b101dd103e47b88e10a1a141400b88ec83231dbc220415b8c4a263c0c886cd14f6056c2ad440d89ee1b5c1a485d30d6d0f86315862512450b3618d80ee82eb0a64077400f801e05d2002c005001e0b321d8c005001e17021d2c00f000a17da16dc00f000a0b6a1d0c00f000a12c203cc005001e01e2001c00500050e5600784d885af003c00282d686c70014007867280130014007800886a3001400784a88697003c002882a8687001437e433d800a1bda195c00f000a291a190c005001e293218fc0050df50c6e00286f2861b0014007891685ff001400786d88533003c002871880bb0014007805c8087003c0214259801e1c42129c00f0df103be007870c812b122445c406985322522018cadd11bd00b629485588057149c295800a804b05a45224005852a20c40158835005a209c00286e910590016012800508fe08841ef88590926058407788c30ab900b614a8831005600b2012c005012a0094034880e804b0094129882d04420a54418802b106a191c12c803f139a00c212cc253105a0a544188025005620d4323802f00631ec43a98007102e046c018402584a620b414a80251061094e14a883100561ba441a4095852a20c401588350dd20254416413d87f204f204ac02b106a0a5441886dd0dd620e40278826804b09c4012880a80631b7441c402b800a00c404a8a75005620b432d8349034f2bb435d821f0dad00ae018802b104d025614a88310062209c2e386ef105900c60028295106213bc5a28839012a1aec2e38030812b00145a28839052a20c41a4865b00631b8c4164005852a20c400288390dc61b74372882d106a03fc4134025852a20c4017881304da0094407402f834625f42a189870925009e31d89b4800b00144138027103e197414a8831005620b42f587c30a761d54016c6eb106900ae14a86ef1061001640d8027103e14a44198005101e2684294883310320a54418802d101609c4015402d8cba11e44cb809480570a5441884630cba191c015802d014603a4394891f0f62036417f81a6800b0964013881f00620d4c129881b000a005c41183eb005e1042137c35308f6135a129c2950892135c221402f804e207c018893f10260d4c4898777123e0d4c32e82951062191c017802d091e1914405881704de0a0a018c81b004e207c002801710460fac32e8295106200ac018881908c60964208877d0ee60d8c2bf882d0322190c2f5816d0ae9001600b88230982130c2648827106a14a449b868d0c7e1ad41958633000a002c1d581450ab5009e00b88231036)) (q (ReplayFast.packedGroup 6 0x13fa22dc49709f50e4624b839080bb12f402e4457896a0172229c4b900b9044e089805c8217042c02e4115822a0172222c4e900b9110e292805c885f148402e442d8a3e0172214c4e100b9109626e805c881f136c02e438187020172206c81d00b91006200805c87f70fec02e44078d2201721fec69f00b90fde34d805c874308941d043b18d120ec211fc9bb047d072602981c885b71a1416d436783e62a9a191c32306cd0f962458090879b0fac26c401d803a12c2010c66508c1000e010800285db0bb43fe40758cba01d217bc2f7039509ce328827287870b1c51541ed808a07b21dcc6650fe90e7e2f689a6871b18fc4c9438b87fa27121c4c055161d0e16321870a811300540444383963e01021bfcac901210dee56c810e86ef22cc12e437195ae09721b7cadb00a10dae56a8116867f222c51b433b93fa08a219bc32313710cd619b8370865b124c4be4327896e017214ac4bf00b9096614a825886130a5422142f7852a1112178c295081d092e14a824a812b0a5404a42e7852a1252007c295001d067e14a819e85cb0a5421642e1852a116a157c29508c90ab614a8ad285530a542aa428b852a19ea132c2951451094614a89e884930a544ee4247852a282a121c295048d081e14a8a6e83a30a544df41cd852a275a0e5c2951385071e14a8452838b0a54427417f852a23da0a7c2950ff5045e14a88fe821f0a5445540d3852a2412048c295121501a614a88c680a30a544704047852a117a020c295112d00ee14a887e802f06cc149803e802b2a7c34a85e50b6e167c00b839f108e09fa008c0110cc20bdc132401185ee1a6400b801101a60aa2008c011002e1a6417b803b0412005201dc03b03a20144048401185ee1a6400b8011038e0102008c9b30021010634c8b490852053c29d8aa116862702008c2a900220aba006c00d101a005c25d400d801a1a0c2fa8041001a1a0c12880688083003403486830cee01042d081cb16820a543ef89c280830a5400686830b6e19dc09589c280470a544e989c2802b1984145400d8cee005c02380150082045c0e6800d0b4e18741c48122801b005400b80470082045c08a810f001a25943ee84b3117e008c02b800b13c205fa020c017008e0b8400ac041002a19e433b84070716090c25e4041852a005c023867700820ab434e81c5103a0b9410340418082005c0238295002e0af41c289dd126a13742174041802e011c33b80410712167409182ae8083005c0238677008212fc25b881d039a1694022869c80830a5433b8017008e010448882e5085d01060e282ad03e61692006c017008e19dc0068249022d00362578017008e19dc0e6800d0b49005600a8041002e011c170c6770493045408784070716259458689d900ae0dfc005404180820a5400b80470cee277450b8a850492048c54d4041903a005c0238677008212f2124c683121e179c4ed40af858e0924057416b82d61aea106c20d02590b360038784858b005c02e42a7800e1d4a140c3e30ab509861e683c10aad097614a88b883eb0dec1bb82cc83e308740fa405d80ba0a540f8838d11dd0946175864883e30174473829511da1b9437781f111e22174475823b825a24c417a83f70a7d083631b853a825b1a3431b865d0259081633181a31486284c4f341f180ba239c14a88ed0dca1bbc47588f110ba06b20e7c63b0d1a10340d7c63b0d1a249a0d6c65f125214ec2f987b2825b1b5417a897900150046092801080f7068c34682f104ba053c03d411d85021472069c4c5055d017608e88f100ba23ac14a88ed02562174069411d80ba047447540ad945a25ca02ec05d052a23b42f580ff035e23c202ec0ad11de017414a88ed0dba0e0c47840ad815a04b20a0c69306f9044605b877e815b0a5447680d3168a06b201cc349084a0c440b3803880bb02b402e829511da04444788141035f1b7447741ad823a23c20a0c11111e20474096c8eb0b8e2012091c2e71289047614a86e311d9044616980ad111e0bc4175889d11622d14451829511da02b4447864711de048c3a9824d032a1392069c6e911dd02b606988eb04420a5447680ad0dba23c406988eb083e251c1eb83dd00160b0c56682f304321532084c22108ad038e331857681a702b414a86e911d902b623e88ee80bb01744474079890605a401e80ad114206d402b405d852a23b413682631145009e1108980800300d41ad8295121a236444d883f004e017446d800080bb034c4578223052a28a43318a1b06a610042bd8195041a14d422380b70902094425c89630ea626dc003890e8003125c441889b115e2394000890f0152017403c875280bb22bc44188e501820a54486883f1452226c33784df00b902a63c2807992a21d243ed86a9047901764578883052a2434060846714522bd409c81410dd601e2000c8af11062394060889b01460a544868467044620fc514863b046e247c33a866f04a2137c57a8139086a050417f873f0ee20cd40008198804f226c01a88d91106028c14a890d08ce22bc111883f145223c41dc80a900ba18ec11b8675004e23940608af504a210d42848195068a15ec315837c804f00d446c8295121a119c11180a30152198c50d83530af606541068251016e009c26188fb0f6a0b12013ca1b0cc60d4c2bd820d0146119c209878105f61c1c4f18181004e) (q (ReplayFast.packedGroup 6 0x60411c408585b2188c3b281010b0a02143f9410185b21a9c14f40858e3e1f5431187650e2e1ddc22185b10b6628dc0a785850386070435386a505f20404200891d0cc601a408c872308260cc40908085078904662248799055d04062818a37029e014428c82db04a60484209844d040e1e6c034404980be04440338a370b520fa4028842d0092189c080856905be05845028b2e82030124313805f00ce28dc1f48051085a04442d48429158e0f7c2b482df142a042c193404980be019c51b83e900a2043c11482650086024408880950b52040433183e900a210b41f38049052a114c212842900ae062c10f8447087a26c423c854f15c22b44543404987d2014421683e7021e012402981670852156422b847903162c92024c25d05b20122080ca3707d2014421683e704ba0b640488101035a04940ad804982320124020415b946e0fa4028842d165e0f740ad89a8835b10b4229842502662cba0cbc447032e10f20d1c26b007504061f48051085a0f9c048825d0c4a190c43589a9000e1d4c080813302320a540c58a1d088e065e23c80b7007609ac127418b865229b208cc25d01fa04644c684410ebe11e43a5851300750406312842d08ae114c0928119088e0ca41ab838e80eb09940e8868d0359010e351805f0222181404a825d0caa019c51b810f0a8e045c0a785a910de2d140f8822904ca0fac16c81a3031600ec0b481d500860e4c1ce839b12e60b24144804100ea16243f985170a2a040203ac2d907d607641528105029e065c37887a100ea1f5a0ecc75f0ec219643d18417013e065a0eac5a903aa077c0ec8621053e02b43ae85030fd9062e12e810f00be2d1411482d904ca16a408886a310de07c430280950caa019c51b8117029e062c02181d503be0764310829f16961d7c020874b0479062e2d4805f02221a8c437839312e60d240c586208347175c4024197829e0e5c37885610ac60c6c3eb410183820a643eb86f080870fac02184cb020205d43af878f054a162c253411180be16a40d4809102222d2c1c6862082230974087805f035202445a2822905b206340338a3706fa101c1f58265022e034c2d685af10de025432a814f0b5201040cb87470222068c11880a10e3e297c0e9c5630039068e57e86210ad61aec0c08638832f1d6c55785610ac6162423f411185b216b42d785a914b608ec08882b10d7613040ba875f0f421f5436286070a2e145414c81c1054a07f424f81970b3215841b1417587d6297c38f85630b12161c1b18b4c82230fac11a809f014201d652f80750e3d02863af87d505420a7c08181010b0a070407786c50a2a0a6203ac5630635019e320805f0b52019c0d4809109de2a344b940678b5219042b4810f00be16a41a080a10122019c236848300a200ec08882bd05860974020800704d61d4c20180748223120c01d846d03a2014420d810f044203042248a3b0c22186448a854b0aa60c5418c82ad0246083c134822904ba002c201814b0eae0c9c392830280cf017c2d480670682190408884f1165d044616f81610ab208844614067822e017c1a080a1012216c42d9800d029e16a415882bd04ba025408880670c3e15842b185890b0e0d8c15187630e861a942534111868219041fd840f084e24b42b540678b52019c03ac04f0451019e1a080a101220b0c02082bd04ba001c3a980950562043c0a7828b00ce140c288805107f20444020810f1002233c0ca826904d6088414b803a80cf0b642d885b303a61a940ba405f80ce08a402f886f00ea06a202fc067045219742d483370ad6017c2f585690aea0d2c1de81a2869706ac309433780ce08a40d480910d1a16a426841a386ca293a0acc29508a60e8c2b9406780ce0c9206dc6650346180a033c34b0d7e05fc2d482210042092437087df0c3228ec31d82670926293c4e48afd05a60f6c1a481590629005e110801700cd035e331857b06aa250406680d7007e06240d9402184a209942a181a30042036c3a742678442024443787df134a15a41b485ed03e2099c19783370c5e21d423342178bde16440d082170af2184c31283370ad10e0e124863b03e10d2e0e681a7064b1afc121430587f211ca155c22304ba0044087423b8b5e16b4077404380861e942da421d822a0aaa104c2c10fbe269435d85ed14c507c620386b70d6a11141a441758d02177c2c28175160a0a8c14f81010695074e34086c50fe61f4c1fa875d0542123c14f41758d02177c2f08583094a040c08081748353045c2d580d2831708740c586110352063c0f841a98412074a03ec04100fa224411d81a88007158c2b089510eda280c50483cd15120214001423b80fa224402086eb11321a340d6823a83531bbc44a407d80fa06a41c1865d0bd60c9217ac989107d06a602082f305ea20bc182883f0352120444a857f0cba17fc23b8888860b0bcc5a0882f02d20e0c1eb855b060a133a0f1c3d3091a20da0d4c3830442078c44681ad035220bc364846e835314a40d441e383c622244428041058a0fbc22c866d0f7219d4240898910e2292c28181a88903088441785f108df0f5c30b4383968a0e0a07ac293063204bc07a4467946e0144288862b0cee011c0bf84c313aa1fac3bb83450f9e15d42eb86c4830b082c0c24465844a2baa08ec02b02390f3634383cc88c3125c2a2445f892e) (ReplayFast.packedGroup 6 0x1d4c0228025024a047c0a786c50bae177c2f080f503360cfc264806f01de28443af871f14be158c00785770af218ac3318a7d00b9003e26787a7032a082c12a8137029a0544007811901860142077c5e1037e070c2c680ef13c9066e059803281df132426980ef0e621cf437f819904a903d601c833b0206171c00e804100be09ac36682210076058c0e684cf008a0f9c0cf80330ab203d419f843b033505de08185c70122010400e805f04d600ec366816304d2088c01c833b04ca17242db800d044204fc18487a70246097400387d3039a133c02282b1023e172c0a787cd0f8e19643ad8247142206fc0e181c102ee1b142ef858d0e3e0f9c190819f0066156419f842d03370fa402841778082001c3e9878500be09ac01d84cf008a0094034814f0a061b045598559067e112423c819f00fe0144079825305b5040e01c810d00be0104135803b003a09a42e285d10596040c0bb84f51586085400585d9029a2b9c1f141778072090a081c05f008209ac01d85c502c60b2c134831281a3034403cc47b0b2900e60ba801d055a09a401c82210b922cb201cc01d055a017c020826b007609a40e58169062e07b410a800b16822bc42ad83ab07c500762d4805f076601e401c82c500fa09b4111826b007605d40068091039614b40b481e300d2060c559833f07d613240cd829105a60bac12e82b70d561f343e386590eb60a8414f8105020606ec0d6883710aa112402881d11406104403f871f066205dc00e81bd001d06b61e883bb0baa1a542d3419b8a5a17ec1e08b0b0ab5060e10d81f3158505d631d85c50596092a0aec66306ae0f2c1018913032a1224223403980f200e42a3824280730cec03c803902b71b8c59b4143807a0f4c2468a331042288a01cc03900f21714086406f8c522a3c206403982fe01e41348053021a01bc036837d076a00e203cc05f04d208842e385c900f2050c0ad804102fe09ac0ff803a82b7088402f8269107e09b40ff889082870cec2a381cc827f0b4c16c830f057a097203cc26900fa17c41368b2d0c2e0f5c12c405f84d2043c41f805f1152088403c88af03d205242e385c9165a0bcc005813f03fe229209fc54706f501e608780790dba22b203cc6bf00be22a41108079021e221441f82690c76171c0418a3b027e22941c38169015a260209fc547149d017e087813f00be2d14371833a80bf043c302805e827f26bc087413588f20ffa056c34905960b042c784f307ba29ac10089250159048631e83048233088442a866308f20f74220855901ea0d244e340f9821e1ba437188ad168a22ba06fc0f9133e1562064c2cb07b5004e06f801280f3043c41f8079114a0324372833a820303c411081010c2503c62f680f08223057424940c9821e20fc13480c90442060c0f489ad0d66288410587df0b8e2cb2064c10f107e043c03c805f80be229203cc10f02222cdc134812100f20f6401c89ae80f320fc1348079023212340b4803d04de06741a680c901c901e6246803d02d203ec4ce826f104a06d41b9837501ca04d4550814300f204c41d6845f009104d6310855e82431234134803d02d226740a6826f01c904662468a38822320fc17a879b15de126c0c1410187aa03c2041c221134a019e2e6858f0692135a02fc547048601f4377879480931094214805680870f5c1e38ac715810026131805f0b52019c021804907fa0df404881a900120aec04181110201020e21284290105044615d81690512021409183128013017c021804907fa0df404881a90b5200242128429057a020e02b821f147618640918abe8013012402f804307fa0df404881a900ce16a400482d30106040616f80a187fa0454221816108a61004172408382d20214050800b0886020c2ad83dd057902860b482191306066a042c3d7085e156a041c3fd043900262d4805f008601241fe837d012206a4042810f00820b141148009022e09940338a370d4e020a042c041021e09ac110803b1476048c4c4408384460ff41be80910b6216cc16282290d02053c2d48085047a08d401d80a502d2009421080690e4e025404183e9033e014421685588107088c11a823d0e2e188c3f987770e12140c126824f0ab205bc09f86a5089200740418331141102562b081d2810b0b1411486810e8e1f3c48f86c5049e140c05b82df022a058417481528093010c02480910d260df402f40739572002a004c1a900be045c0a785a90bae0b7c308860f026e087c1ee800900ae047c2104049809201440d480670086017c2d482171336002c027c22102c2260c3474049835201241148067022e017c288804f045214441328a3709920fac343810f0b5225840208223003200ec03984a10b0e084c3f94073946e13242d885b307d61a1c2d4878f0cb21d2c52f871f0ac600743538118809f01241328067146e13241f581170d0e043c2d485810b062584250804114ca1e3a024c1a9008601cc02f404380be16a4088804f022e010c04885b10b66025412e865500ce28dc087814f0452099416c8049099205d435380a08093099411480430122044404a825d0caa019c087805f022e16a402482df010a15842b185890b520b7c22181610b6216cc51b81010ebe1a9c35286590e96046404c801d008221ac1c28569140a0b0c02b8429021604d208cca37082e0cbc2b4856d10d6)))) (q (q (ReplayFast.packedGroup 6 0x4c002844900b20df431582ed00b6033c08e81dc80b7081c4fb82ae807b234c23188c480270014224805906fa11f402d8169052600f402f855f0ab201541df801280bf13cc35680f480ab05a431d855f0ab20efc219403d852605a422481dd15fe00f402a405b800a112402c8029040e00dc157405986fa18bc31d84ef0372108c0e48341093900161318141019602ac06a889b01a60df4203800511b222f40148903121219dc31d8647115e00dc00788cb0afe1f2c33685610ac61eec3df87b912a21d4448f805f0f3e1d7446588d910062a3c04e834306360cf43a087450476016c16b8027049a01640cc405b80b60de42ed83cf0b2601dc304409d813a020409a8882813b08ac1f581050172027404540d384c6032c4728141117a00a44818909000a2364401837d080e19dc45780ab001e226c061866d0afe232c0008039852600e2061c22b07d6191c3dd87b90f8225443ae876d0f3e0fc4116891f0cea017c20e80c306360cf411d8147004e143c1bc8593037e0d42013c31b04760cf418f822b07620bfc16b82b309be070415281f5004d030e0618a768197098c065837d080e18ac0a080290c76001401b80d30dc608bc007889d0c8e1fdc46988a911fa22dc1f58a8f01b208dc04c80a310fa11e409a876f09f9036616c891f155e09cc0ae85610ac606544bd860306aa02040fb84a881a71b8c5ac40cb84c60df4203862b0cee050432386e31152237c45b8b5905b2144413680af0faa1b142eb85750aee0d140ca864f04ee1daa057c4ab0f0e09cc37a864e810f0fac517407194fa115a002c26309de18f400283f908da108c0dc834102521272002c1510b8618f427780710caa06e4057800f0fce029c0658087000a1b8c4814005800a0fbc37188e4800b003c32380f90dc6200c472889b1196220c2bf80c10cda102c3dd87b90ac2158c48f867503f22bd4002831f0136259a065c909115222dc46f887d05b21502053c37d0c5e029a056c6570195021e37188bc81070654071405f87d6132c500405d822a110c22940558c42037a01bc47514360d4c331857b12b625ec202803700da0d3c06e85d30b8a18840b28260808b100448e402d92fa036410780da804f021c09d83a480470fec09781250856017452c8452803f1b74336889904e2220200ec16909060a12007c00f003a007c1628382803b007c162802d003a0144011800f008a09a40b48abb004e262403482b1015a003404880550982012420781ef03ca0cfc226836d141219643e686ab00120fdc2d28a150ad90156011800f0fbe00740118269008a009c0b4801f058a262405680910082015415e825d000e1f4c535800d05a6003c55d833b005a07442eb820f0d8a002c281814b14fe0c9c50a806f0ad2189c2294055884a26a40428122803f0074022800f0046007c048822110de1f7c2b48083147603c407f89f4803f007402f825d008a003c0118055044209a400f898903fe048a02fc01d005a0144022800f00be010401181d10cfa015419d8511000e1f4c16c8afb0d8901561108054805b008c110800f008a00b402ac1e9029100b61348045001e008c01680d300aa082412440d3808a003c01187df0222017c19d801d04ba0b641348045001e008c02a8265005a088430c8aed06320e9c4d483a902421a8c1334055844205a401389890fbe07fc24986b10a560462029c30714d60c0435d8a63040100b6011800f02020112011c05304d20114011801d00aa08a409981cb058a00f40b4848d146600b406f80e50262117c29783d9106d00b624681691466034c0164133806a008a069c13100f1015600e805301221b7c069405380a60d2400e8045001e008c09986a310de0bda029c05500a60f6c011407988f600f43f28078826703d42798b4f07b20d22011c01d001e01140118133028605fc0b480f509e60d24014863b07c215a419c8a0508721ef20a8c40706f9050e099833b003a1b9c06941338046003c34686a3003a21bc2684023803a024408681c50286011400e8091038a05a4086826902a20c4c18b89a90436085402b8023168204cc2ff828082a3007408682ad0bfe007404881c5021a0ab4296804502d2003c13482e302b6156c574815082b7043400e82ad077a09fa0a8c2ad0a5a05a4162855d0ab6120c22f8133063219741e581ab0ad5050e34c812a81df11e40774103831206740d8402b88f200ac081413f8a06144402884790207101409a8663032103ee2818456807305a401c40f595861aec10d862081df00ac30d401d80be09b403e889b003a056a01cc48d007103460a18012803b017c136807d113601141348221003a26043728890803b017c136801d112201f4372889a803b017c136807d1136011417a8169015a0072033c22100cd011602f883f0346010201cc03d14661654186808d069a0cd2007c05f001e09b403e889b0072056a009c47b007a01e406880fb0016004c09786ec807301f444d85c7003b1b7444c400f8b52017c020826b007600e419d81030b8e172c36685c90b6e00340488163039a133c1588045024a00940bb86ab001e140c559835d067e1324037832708a6062c3158574801f16a408185c7012200e419d8269003a010402f822304d6099436685c90b6e0034110803b02c604fc18481cd099e0ac40bb86ab0f4e048c12e80070fa6) (ReplayFast.packedGroup 6 0x5543ad80bb074101960258111011e240c01f88e50192226c45e80070ea60adc06a88030282009446c88db0052262445782d3105201340ca8017030224f43a3875b155e02842b08563038212a201fc04b0192226c45e80070ea60adc06a88030222198c022842d0802266c05888cb007e220c235829b044200a40448591011a22bc481800b11b20584051823d0e8e1d6c05b844706aa221c05682d300ca052c050882901020c9c0e081c3095213041f68954815b0c540a98125022602b40ce8186816f266c3318591001602dc06b8195050503ce26985b10135012e02580cd8dba036a025c04b022102c6200866308f202c2025c547011e033436e80e5015e025c0a880d30252056c05a80f301b200a406e81090126012c0968105056a0acc199839481e71b7406680af011e025c0a880d302b604a409d8052818b152450483330129027613e8169010a0272029c0b5012e089404780e3015e039401484cf01ba0424158804d026a1d4c3c28053119e03cc0ca80c5002e06043bd87470eb62abc2b08563076104d611287490eba04d40a3877b01420d0c0eb8b3282b70f7c01280d902b619941cf83b700160584221855b085201243668a6882b70374084872c804b0f7c3cd8025088610a40248493059d054605786410cb600d420780b508b2054406c8029165e03740b38403010a1d5c39280230a06110c21b84930ca6002a011c40f0cb619045978167010a08841fd803502b218ac011845308ae0c54085818b1559056659785910016042c193857313fe0d7438e4151881e0fec01a864102d229fc019838b01860214221856b06b205e455e4141881e0fec53f803308860b7a066c08f0cc6011421684010dba025c01b80dd019a1d1c48f88cf04e602dc0ca84470aee0a6c00b8355110e124c0c781890226012419340cd806e0374022808d01a6266c200842d0cc608842c8800b01de058406c8141047a06041588315100e052c1aa816d0c4e0562058c95b019a0162046c42d0cc619042078a7f08da29e41ff80590ab202340b380b0811f023c2db85e902f605f42b541498f3605a4012842f088601241c4800a81eb00fc06c81b3030212b2061c6410b75010e20783fb07ae10bc56384570d9a0e0402140558e0e03d200ec2230442024400382d90ea6093412787e1032a02dc01d801709060074561892d09f900360068054804f0034061401f801a009a002c005003d000e0068002828f00341164145801a0a3a0a1c00d081505060028408827700145404135801a0fc2099c00d04ad04c60028a98825f00141f2412d800a2b3a094c00506fd049e0028376824300141b8411d800a0dba08cc00506d50436002810c822300141244109800a2a92082c00512d9040600281ca81ff00343e540f9801a297a07bc00d0e3d03d6006862281e3003438b40eb800a1752072c0050ffd038e002890081bf003436240dd800a22b2048c0050121036e002889881b3001444040d3800a235a067c005120d032e00288f88193001448740b5800a2322057c00511c502b600282d0814f003415240a1801a0a7a04dc00d0d55025e00288ba802300141128223117622b417e801080f717ac32e841f0442185c2c8828c80bb0ff402e4053800a22b41f28213049900be0b38052801f09a4120800e805300a4017803e80eb0894155406785721354052895480b310b42008440808b10b40224053857e026a01bc22104f6033c196402d87fa04540508a9b009100a611089cc801b0034002c02d000a0744128868d025601ea002c00501fe014c00285c7134a18ec4d182fb044228ec3ef81f1019600a44c2803706920e4435b86bb0c5e2c8422d80b50926173c09389b1012d014e00285c7134a088451d863b04f6284c18889c9069100a60758028806f019c0804029844218fc16382870e420424185871b028a163c0298221130a04041a4816a800b001431d8029045206bc0ba8b47049500a6016800500a200dc51b8029022e06343408263021e02ac007832506fa0504315840704ba144416c86c50faa02bc103844d007201a2014c6bf0052090a01bc02d000a014401a82630156043c020800f044600dc1f78511064a0504053825d00760b8416c80ac806f1afc0a88242805b016401b820d04ca08140164059806e088403a89f700b100de01b82210b8e269407f80cb02020322065c5c7147618ec52740c9806e03fc31d85c7134610144d2822114761f7c0d3849315fa293c06480ca819f05841778316819726c446182e680ab188c52e870700a9026e091831481271ddc3c0891f0e0e09cc02ac9e3032a015202fc3eb0cda09e43dd84cb098e1d244f1823d03b603da02cc27b087e00fc4e540558302005a01bc47d01260164002814104ba0df4203862b005218ec1068041005a003c01b805500bd0166236805880bf00ec016810f044a045c114814f146e2a3c15783eb0146036411b405586fa11e402f8054812708341214005800a026c1e189430c7e0a1c049836700ad024e002809b01260a1c122409b800a2d1403d8005025a140c0e7820d168a19740d784c100fa0c7404d81ed0526032c37788a911be21f422588d2819708fc452409b8c761a34268407b84f614cc106807a81171d241f9809b152a0a74045409d9426097a03bc5630741016e131800e802709c454140058486)) (q (ReplayFast.packedGroup 6 0x294a001c0350005001638286970921000e149816901a201e2000c05b0002000c2f5800512fa0742001c00100fa0014001807b00a2024416282f10bd6197408d857504ba0d140038785144a011c01a81c68007000c03d8000800700141318001002a0b140db8009010e003405780d301ba038c06584c30a0a17ac32e811b0aea025c1a2813308aa1e14001835b02e5003600281b7000201f416285eb0cba046c2ba8345023a11a409382cd14490026000803502e500160028001083e00fa002c0010b7e05ca000c021005a0024006801d010e001406482291136239446c88af089e132400b800111062bdc46580c1015209e43c084350e5e0d7c0094005805a00740068009002e00140488041007628dc02881e7021d0016103802b0dba1b0c06d80af01a6036406e82230182028c00c8b1108a2131c3c2872512a21f040828005028a0d8400d4017802e01940884017805a00740068009002e081c01280290045009601280908053081c3f386dd0051005e088808f005a1f9c004800d003a021c01c84cf13120ac4169802f019208a444d88e511b2281c45788bd1206232c26480070ea620a40ca8017030208cc3a3874d0eb62abc4ac8a11037e0312017c2210526040c4c482d3099e0ac401c808f0fce021c0178091029e0104034825d146e0144087813f022e001c264844d009a1d4c3c287d3065609cc06380df0ac607ec254402f8072077436e80d300a6036a016c0370221008e06480231135009612e8041007603b451b401d822200940278111001a00dc0178035005a010400e8228805b1f9c047800d05c2002401486dd1006226c47288cb115e240c44188bd005a0fbc06082d5000e0adc3a987850e260a0c1a384a90ac601540b7402f806a196c32084830166133c46e8b2e805700ac36e80db04460372014c0c9021200aa012c035001a0444004802505c2124c32d8641005202cc1108b2f0c2e13c40b383d70016118401781a10ab21f9c55e832308561064169802d0056010400ec25d00a20074087402d8192226c33782a7117900ae36e80af01b2150406e402589260094316817100662caa012c4930aea00941e48460804b120c0b48837156600941eb818515bd00960838558801b0024088802d007e0094021800d146e00ec1578091008203b4027825c801b0444004802d007e010c012800d0192226c46c88cb08c6220c076804f11790036066803f009e00fc295802502c204dc0168663011e1b740728097016a034c07180450d9a047c01580d9006e042406e80a308c60fac1128547001a024c2b085630826105402f84c106c20d7407485770172065418f82730e6a1d5c0ab8226805714ac035866308f220dc015860b0ef1011601f8025005a1b7405a80d308c60fac04b8225011e038c072804301b2028c02287530fa600a43ef8221021203742eb89f3049a003404980df017206542b085630826126407a84a90e8e07043ad80a6808b028c4a8874903c21052021c02500d6266c33180ef005618a4547403f9336198c12d402d9336198c12d846d07f2198c0b0852b0ab211044258107029a2b7a012c16107be14ac23a855c804722f444180ed11b10026088802d007e08a402080910222097411282b7009604dc0128069004613042078429146e1b340218051089a29841f4809f014a024412e82b7044a053c0478009022e026c3e687c70cb203e407b875b00fe01da021c0490122001c3a98663008a153c53440238222012c221803f0452010c01d805700ce00fc11480430076044402580570886023c011405788860244020825d000e1d4c15b82250cc61004022846d146e028c11a8747011e00dc0b0875b0ab6043c17c83dd05b203f40cb8887064d0116200853d00b211c40874043807e0444020804b004a08a4058804302be0504221806d0122010412e80070ea6023c04e82a9021e0f741398195008a182c02b86270c56056202bc45308ae042c0a58a150326015a022c5770af218ac03840258122097415b8225008a00d40288a37004a130405e805c804b00d40228443004a019e0b082e4809700fc020825d0222012c03384290d9a0b7a033c493007e024402080070ea608a4033803b00e6043c1dc806f001501ce201827301060142037c0910082001c3a9899b00a2100c4be810e80cf00fc03484930122010400387850ea608a408880b1028201440218a3707d21134033800b0772043c1398195157a15dc1a28a7d0c5603ec218406787ae10bc154404b8926024412e80070ea608a450d80510096043c201805d804a00ea025c66512a500fe088802d007d010e1fd806e805b010c025805d05d200b202ec49300ce059c039404b809605a40a4806700ba1094271804880bb0454221805d05520c9c316860d13fd019e249806700e71b34307861107ba27aa033c429057e0214039406585360af4267404387fa196c1fd840f00860af402e812309261332025c04b1336100421680450cc60ff42c8800b022a017414a842900922854580404b8802198c1fe8758807f012c01f88e50192226c45e80070f0a1d4c15b80d50222023c48180651106117403388cb005222bc06080e1050623640ca80230a06110c21b83451579019e47280c9000e1e1439582b710060f7c01a88d911b6028c54e80bd00ce08d40738465073213043a385610ac6) (q (ReplayFast.packedGroup 4 0x4ac34c8121044a07ac08c86270c8e098c06e80270cda15fc05a803901b2028c0608237123e19d409780170869004600180108027000400180cf006a02d42bf80050012002c05784590cda1ee433a891f0f761e7c3ae874903d6046403e812b0d32048411282c50286158c2b083ef01ca189c32e8647132e098c5a080dd0026036409880bf01820b7409c808b003d000e002800903d604ac31386990002048403e82b70dd2000c46f801911a600c416284c9000e0074076887d0d5e0fbc3c287f70232191c13180391152231420e801b00fe1c0c079401d8eee1f1c50480610135006e04f83ef000e1e1415b82250f3a1d6c07885610ac602541d885b3037e018c1bc85928033002416286e90002000c46f83ef000a04ac34c812100fa001c3c287530c4e19743238035118a265c1318b411152004c43e80c113be0a0c00bc345032a2cea001c009000a04ac34c8001024201f4374862f058a14a448e800b11a600f4076800310f90046002800903d6038c03e8011000204ac3178529123a002c06980b5058a033c2bf80ff0ac6118c072800304c6036402f80dc802b04ac3178a7f01862d040d284a280272acc006c18315f9002e095862f0a5211b409e827516aa002c1088aca80130004086400580020402001c529000205a423c8003000a) (ReplayFast.packedGroup 3 0x156016c00180410122000400482c5000a07ac09581a900ea189c34c825d056e001c51b84c901361f343a5893d046a0604051803b001a15ac2b783af01d5001e0048005000200d4005800704c60742003c009058a000c0008005006a002c02883ef00d20244020812b0d32097400387850ea60adc0f5807503521974008809b0f9a1d2c11a8099001e04ac3178627001a24ea008c009058a000c0008005006a002c02883ef00d20244020812b0d32097400387850ea619742608015001f00ec131810f0182277c37a82828007002400780130006004409480af00120b1406983eb0002033c072807d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368195 : (runProg 6 (evenMask 217) (s2368195,get4 s2368195 0) p2368195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h64 h84 h89 h96 h114 h115
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u32 := (R u96 Z1587 96)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2368195 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3936,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1144 71),(R u121 Z2102 121),(R u115 Z2850 115)⟩,⟨⟨Z368,Z4030,Z368,Z368⟩,(R u84 Z1409 84),Z2261,(R u57 Z3116 57)⟩,⟨⟨Z590,Z4160,Z590,Z590⟩,Z1586,Z2381,Z3328⟩,⟨Z845,Z1880,Z2701,Z3715⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3960,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u96 (R u84 Z1207 84) 96),Z2161,(R u57 Z2927 57)⟩,⟨⟨Z433,Z4067,Z433,Z433⟩,Z1451,Z2297,Z3155⟩,⟨(R u6 Z638 6),(R u1 Z1650 1),Z2410,Z3390⟩,⟨(R u115 (R u84 Z931 84) 115),(R u70 Z1938 70),(R Z2748 u113 113),Z3805⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3983,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1316 u89 89),Z2219,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z484,Z4103,Z484,Z484⟩,(R u96 Z1511 96),Z2329,(R u64 Z3219 64)⟩,⟨(R u7 Z706 7),(R u114 Z1736 114),Z2432,Z3505⟩,⟨Z1019,(R u71 Z1994 71),(R u114 Z2786 114),Z3863⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4007,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1371 u89 89),Z2236,(R u121 Z3038 121)⟩,⟨⟨Z524,Z4129,Z524,Z524⟩,(R Z1558 u32 32),Z2359,(R u64 Z3267 64)⟩,⟨(R u96 Z775 96),Z1815,(R u57 Z2505 57),Z3594⟩,⟨(R u70 Z1086 70),Z2059,Z2821,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3942,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1152 71),(R u121 Z2109 121),Z2882⟩,⟨⟨(R u1 Z386 1),Z4051,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u96 Z1413 96),Z2265,(R u57 Z3123 57)⟩,⟨⟨Z607,Z4164,Z607,Z607⟩,(R u96 Z1618 96),Z2385,Z3341⟩,⟨(R u114 (R u84 Z875 84) 114),Z1892,Z2707,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3964,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1226 57),Z2167,(R u121 Z2933 121)⟩,⟨⟨Z454,Z4073,Z454,Z454⟩,(R Z1476 u89 89),Z2302,(R u64 Z3174 64)⟩,⟨(R u70 Z670 70),(R u65 Z1679 65),Z2414,Z3432⟩,⟨(R u115 Z942 115),(R u70 Z1946 70),Z2753,Z3829⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3987,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1320 u89 89),Z2223,(R u57 Z3000 57)⟩,⟨⟨Z501,Z4111,Z501,Z501⟩,(R u96 Z1522 96),Z2335,Z3252⟩,⟨(R u71 Z723 71),Z1751,Z2462,Z3564⟩,⟨Z1043,(R u71 Z2002 71),(R u114 Z2791 114),Z3874⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4011,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1375,Z2240,Z3052⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,(R u96 Z1563 96),Z2363,(R u64 Z3275 64)⟩,⟨(R u96 Z784 96),Z1836,(R (R u114 (R Z2588 u113 113) 114) u116 116),Z3610⟩,⟨(R u70 Z1095 70),(R u57 Z2067 57),Z2836,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1184 u20 20) u32 32),(R Z2138 u58 58),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R u65 Z405 65),Z4055,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1417,Z2272,(R u121 Z3137 121)⟩,⟨Z618,(R (R u96 Z1635 96) u128 128),Z2394,Z3375⟩,⟨(R u114 (R u84 Z886 84) 114),(R Z1902 u69 69),Z2722,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1281,Z2191,(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨⟨Z468,Z4081,Z468,Z468⟩,Z1481,Z2313,Z3202⟩,⟨(R u70 Z677 70),Z1695,Z2419,Z3441⟩,⟨(R (R u84 Z999 84) u116 116),(R u70 Z1951 70),Z2761,Z3837⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3993,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1346,Z2227,(R u57 Z3012 57)⟩,⟨⟨Z507,Z4115,Z507,Z507⟩,Z1532,Z2341,(R Z3258 u128 128)⟩,⟨(R u71 Z732 71),(R u115 Z1778 115),Z2476,Z3572⟩,⟨(R Z1053 u69 69),Z2039,(R u114 Z2796 114),Z3881⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4016,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1391,Z2252,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨Z574,Z4139,Z574,Z574⟩,(R u96 Z1567 96),Z2368,(R u64 (R Z3290 u32 32) 64)⟩,⟨(R u1 Z798 1),(R Z1849 u116 116),(R u114 (R Z2592 u113 113) 114),Z3645⟩,⟨(R u70 Z1102 70),(R u57 Z2078 57),Z2840,Z3923⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R u96 Z1198 96),Z2144,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z421,Z4061,Z421,Z421⟩,(R u84 Z1421 84),Z2280,(R u121 Z3144 121)⟩,⟨(R Z627 u69 69),(R (R u96 Z1639 96) u128 128),Z2399,Z3382⟩,⟨(R (R Z921 u20 20) u51 51),(R u6 Z1923 6),Z2726,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3977,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1294 u58 58),Z2201,(R u121 Z2976 121)⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,Z1500,Z2325,(R Z3207 u128 128)⟩,⟨(R u7 Z695 7),(R u114 Z1725 114),Z2424,Z3491⟩,⟨(R (R u84 Z1003 84) u116 116),(R u7 Z1978 7),Z2781,Z3858⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3998,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1354,Z2231,(R u121 Z3028 121)⟩,⟨⟨Z516,Z4122,Z516,Z516⟩,Z1547,Z2353,(R Z3262 u128 128)⟩,⟨(R u96 Z768 96),Z1794,(R Z2484 u128 128),Z3579⟩,⟨(R u6 Z1067 6),Z2048,Z2808,Z3897⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4022,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1405,Z2256,(R u57 Z3106 57)⟩,⟨⟨Z578,Z4145,Z578,Z578⟩,Z1575,Z2374,Z3320⟩,⟨(R u65 Z821 65),Z1866,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3708⟩,⟨(R u7 Z1127 7),(R u121 Z2093 121),(R u115 Z2845 115),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3937,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1146 71),(R u121 Z2104 121),Z2856⟩,⟨⟨(R u1 Z370 1),Z4031,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u84 Z1410 84),Z2262,(R u57 Z3117 57)⟩,⟨⟨Z596,Z4161,Z596,Z596⟩,(R u96 Z1614 96),Z2382,Z3333⟩,⟨Z850,Z1881,Z2703,Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3961,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 Z1220 57),Z2164,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z437,Z4068,Z437,Z437⟩,Z1453,Z2299,Z3158⟩,⟨(R u70 Z661 70),(R u65 Z1670 65),Z2411,Z3403⟩,⟨(R u115 (R u84 Z933 84) 115),(R u70 Z1940 70),(R Z2749 u113 113),Z3806⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3984,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1317 u89 89),Z2220,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z490,Z4105,Z490,Z490⟩,(R u96 Z1518 96),Z2330,(R u64 Z3221 64)⟩,⟨(R u71 Z717 71),Z1741,Z2433,Z3539⟩,⟨Z1022,(R u71 Z1997 71),Z2787,Z3866⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4008,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1372 u89 89),Z2237,(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨Z525,Z4130,Z525,Z525⟩,(R Z1559 u32 32),Z2360,(R u64 Z3269 64)⟩,⟨(R u96 Z777 96),Z1823,(R u57 Z2506 57),Z3595⟩,⟨(R u70 Z1089 70),Z2060,(R u115 Z2833 115),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1153 71),Z2112,Z2888⟩,⟨⟨Z391,Z4052,Z391,Z391⟩,(R u96 Z1414 96),Z2266,(R u57 Z3124 57)⟩,⟨⟨Z610,Z4165,Z610,Z610⟩,(R u96 Z1619 96),Z2386,Z3359⟩,⟨(R u114 Z878 114),Z1895,Z2710,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1229 57),Z2168,(R u121 Z2935 121)⟩,⟨⟨Z459,Z4074,Z459,Z459⟩,(R Z1477 u89 89),Z2303,(R Z3183 u58 58)⟩,⟨(R u70 Z673 70),(R u65 Z1681 65),Z2415,Z3433⟩,⟨(R u84 Z978 84),(R u70 Z1947 70),Z2755,Z3830⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3988,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1322,Z2224,(R u57 Z3002 57)⟩,⟨⟨Z503,Z4112,Z503,Z503⟩,(R u96 Z1523 96),Z2336,Z3253⟩,⟨(R u71 Z726 71),(R Z1769 u51 51),Z2466,Z3566⟩,⟨Z1045,(R u71 Z2003 71),(R u114 Z2792 114),Z3875⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4012,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1378,Z2243,(R u64 Z3071 64)⟩,⟨⟨Z553,Z4136,Z553,Z553⟩,(R u96 Z1564 96),Z2365,(R u64 Z3276 64)⟩,⟨Z787,(R Z1846 u116 116),(R (R u114 (R Z2589 u113 113) 114) u116 116),Z3613⟩,⟨(R u70 Z1097 70),(R u57 Z2070 57),(R u115 Z2837 115),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1191 96),(R Z2140 u58 58),(R Z2908 u116 116)⟩,⟨⟨(R u65 Z409 65),Z4058,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u96 (R u84 Z1418 84) 96),Z2273,(R u121 Z3138 121)⟩,⟨Z619,(R (R u96 Z1636 96) u128 128),Z2395,Z3376⟩,⟨(R u114 Z889 114),Z1905,Z2723,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3974,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1291 u58 58),Z2193,(R u121 Z2973 121)⟩,⟨⟨Z472,Z4082,Z472,Z472⟩,Z1486,Z2320,Z3204⟩,⟨(R u70 Z679 70),Z1704,Z2420,Z3445⟩,⟨(R (R u84 Z1000 84) u116 116),Z1958,Z2762,Z3840⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3994,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1347,Z2228,(R u57 Z3015 57)⟩,⟨⟨Z510,Z4119,Z510,Z510⟩,Z1534,Z2346,(R Z3259 u128 128)⟩,⟨Z735,(R u115 Z1780 115),Z2479,Z3574⟩,⟨(R Z1056 u69 69),Z2042,(R u114 Z2797 114),Z3882⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4017,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1402 96),Z2253,(R Z3101 u128 128)⟩,⟨⟨Z575,Z4142,Z575,Z575⟩,(R u96 Z1569 96),Z2369,Z3317⟩,⟨(R u1 Z802 1),(R Z1850 u116 116),(R u115 Z2639 115),Z3656⟩,⟨(R u70 Z1103 70),(R u57 Z2080 57),Z2841,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3957,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u96 (R u84 Z1200 84) 96),Z2154,(R u57 Z2923 57)⟩,⟨⟨Z424,Z4062,Z424,Z424⟩,Z1428,Z2283,(R u121 Z3148 121)⟩,⟨(R Z628 u69 69),Z1640,Z2401,Z3384⟩,⟨(R u84 Z926 84),(R u6 Z1924 6),Z2729,Z3763⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3978,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1295 u58 58),Z2214,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,(R u96 Z1508 96),Z2326,(R Z3208 u128 128)⟩,⟨(R u7 Z697 7),(R u114 Z1727 114),Z2425,Z3495⟩,⟨Z1004,(R u71 Z1988 71),Z2783,Z3859⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3999,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1365,Z2232,(R u121 Z3029 121)⟩,⟨⟨Z519,Z4123,Z519,Z519⟩,Z1549,Z2356,Z3263⟩,⟨Z769,Z1799,(R Z2485 u128 128),Z3589⟩,⟨(R u6 Z1074 6),Z2049,Z2809,Z3898⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4024,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 (R u84 Z1406 84) 96),Z2258,(R u57 Z3110 57)⟩,⟨⟨Z579,Z4146,Z579,Z579⟩,Z1576,Z2377,Z3321⟩,⟨(R u65 Z824 65),Z1869,(R (R u115 (R Z2644 u113 113) 115) u116 116),Z3710⟩,⟨(R u7 Z1129 7),(R u121 Z2096 121),Z2846,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3938,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1148 71),(R u121 Z2106 121),Z2859⟩,⟨⟨(R u1 Z373 1),Z4048,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1411,Z2263,(R u57 Z3118 57)⟩,⟨⟨Z599,Z4162,Z599,Z599⟩,(R u96 Z1615 96),Z2383,Z3337⟩,⟨(R (R Z868 u20 20) u50 50),Z1886,Z2704,Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3962,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1223 57),Z2165,(R u121 Z2930 121)⟩,⟨⟨Z440,Z4069,Z440,Z440⟩,Z1454,Z2300,(R u64 Z3172 64)⟩,⟨(R u70 Z667 70),(R u65 Z1673 65),Z2412,Z3408⟩,⟨(R u115 Z937 115),(R u70 Z1941 70),(R Z2751 u113 113),Z3817⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3985,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1318 u89 89),Z2221,(R u121 Z2982 121)⟩,⟨⟨Z493,Z4109,Z493,Z493⟩,(R u96 Z1519 96),Z2332,Z3237⟩,⟨(R u71 Z720 71),Z1746,Z2434,Z3550⟩,⟨Z1039,(R u71 Z1999 71),Z2788,Z3868⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4009,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1373,Z2238,(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨Z526,Z4131,Z526,Z526⟩,(R u96 Z1561 96),Z2361,(R u64 Z3270 64)⟩,⟨Z778,Z1826,(R u114 Z2585 114),Z3596⟩,⟨(R u70 Z1091 70),Z2061,Z2834,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1155 71),Z2117,Z2895⟩,⟨⟨(R u65 Z396 65),Z4053,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u84 Z1415 84),Z2267,(R u121 Z3132 121)⟩,⟨⟨Z612,Z4166,Z612,Z612⟩,(R u96 Z1625 96),Z2388,Z3372⟩,⟨(R u84 Z882 84),(R Z1900 u69 69),Z2713,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3971,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1231 57),Z2169,(R u121 Z2937 121)⟩,⟨⟨Z460,Z4075,Z460,Z460⟩,(R Z1479 u89 89),Z2305,Z3192⟩,⟨(R u70 Z674 70),(R Z1687 u113 113),Z2416,Z3437⟩,⟨(R u84 Z980 84),(R u70 Z1949 70),Z2756,Z3833⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3991,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1344,Z2225,(R u57 Z3003 57)⟩,⟨⟨Z504,Z4113,Z504,Z504⟩,Z1525,Z2337,Z3256⟩,⟨(R u71 Z729 71),(R u115 Z1775 115),Z2470,Z3569⟩,⟨Z1048,(R u71 Z2004 71),Z2793,Z3876⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4013,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1379,Z2250,(R Z3076 u58 58)⟩,⟨⟨Z563,Z4137,Z563,Z563⟩,(R u96 Z1565 96),Z2366,(R u64 Z3278 64)⟩,⟨Z792,Z1847,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3620⟩,⟨(R u70 Z1099 70),(R u57 Z2072 57),(R u115 Z2838 115),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3950,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 (R u84 Z1194 84) 96),(R Z2141 u58 58),(R Z2909 u128 128)⟩,⟨⟨(R u65 Z412 65),Z4059,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u96 (R u84 Z1419 84) 96),Z2275,(R u121 Z3142 121)⟩,⟨Z622,(R (R u96 Z1637 96) u128 128),Z2396,Z3378⟩,⟨Z898,(R u6 Z1914 6),Z2724,Z3749⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1292 u58 58),Z2194,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z473,Z4085,Z473,Z473⟩,Z1487,Z2323,(R Z3205 u128 128)⟩,⟨Z682,(R Z1716 u50 50),Z2421,Z3471⟩,⟨(R (R u84 Z1001 84) u116 116),(R u7 Z1976 7),(R Z2779 u50 50),Z3841⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3996,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1348,Z2229,(R u121 Z3026 121)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,Z1545,Z2348,(R Z3260 u128 128)⟩,⟨Z739,(R u115 Z1786 115),(R Z2482 u128 128),Z3575⟩,⟨Z1057,Z2043,Z2803,Z3883⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4020,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u84 Z1403 84),Z2254,(R Z3102 u116 116)⟩,⟨⟨Z576,Z4143,Z576,Z576⟩,(R u96 Z1570 96),Z2371,Z3318⟩,⟨(R u1 Z806 1),(R Z1851 u116 116),(R (R u115 (R Z2641 u113 113) 115) u116 116),Z3665⟩,⟨Z1105,(R u57 Z2081 57),(R u115 Z2843 115),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3958,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u84 Z1202 84),Z2155,(R u57 Z2925 57)⟩,⟨⟨Z425,Z4063,Z425,Z425⟩,Z1431,Z2285,(R u121 Z3149 121)⟩,⟨(R Z631 u69 69),(R u1 Z1644 1),Z2406,Z3385⟩,⟨(R u115 (R u84 Z928 84) 115),(R u6 Z1925 6),Z2742,Z3801⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3979,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1306,Z2217,(R u121 Z2978 121)⟩,⟨⟨Z480,Z4089,Z480,Z480⟩,(R u96 Z1509 96),Z2327,(R Z3210 u128 128)⟩,⟨(R u7 Z701 7),(R u114 Z1731 114),Z2427,Z3498⟩,⟨Z1006,(R u71 Z1991 71),(R u114 Z2784 114),Z3861⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4000,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1369 u89 89),Z2233,(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨Z521,Z4124,Z521,Z521⟩,Z1550,Z2357,(R u64 Z3265 64)⟩,⟨(R u96 Z771 96),Z1803,(R Z2486 u128 128),Z3591⟩,⟨(R u6 Z1076 6),Z2051,Z2810,Z3900⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4028,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1407 96),Z2259,(R u57 Z3111 57)⟩,⟨⟨Z580,Z4158,Z580,Z580⟩,Z1578,Z2379,Z3325⟩,⟨(R u65 Z830 65),(R Z1874 u5 5),(R u115 (R Z2646 u113 113) 115),Z3712⟩,⟨Z1132,(R u121 Z2098 121),Z2847,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3940,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1150 71),(R u121 Z2107 121),(R u64 Z2874 64)⟩,⟨⟨(R u1 Z379 1),Z4049,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 (R u84 Z1412 84) 96),Z2264,(R u57 Z3122 57)⟩,⟨⟨(R Z602 u5 5),Z4163,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1616 96),Z2384,Z3339⟩,⟨(R u84 Z872 84),Z1890,Z2706,Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3963,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1225 57),Z2166,(R u121 Z2931 121)⟩,⟨⟨Z451,Z4072,Z451,Z451⟩,(R Z1475 u89 89),Z2301,(R u64 Z3173 64)⟩,⟨(R u70 Z668 70),(R u65 Z1675 65),Z2413,Z3422⟩,⟨(R u115 Z939 115),(R u70 Z1944 70),(R Z2752 u113 113),Z3823⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3986,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1319 u89 89),Z2222,Z2999⟩,⟨⟨Z496,Z4110,Z496,Z496⟩,(R u96 Z1520 96),Z2334,Z3251⟩,⟨(R u71 Z721 71),Z1748,Z2435,Z3563⟩,⟨Z1041,(R u71 Z2000 71),(R u114 Z2790 114),Z3873⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4010,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1374 u89 89),Z2239,(R u121 Z3041 121)⟩,⟨⟨Z550,Z4132,Z550,Z550⟩,(R u96 Z1562 96),Z2362,(R u64 Z3272 64)⟩,⟨(R u96 Z781 96),Z1827,(R u114 Z2586 114),Z3608⟩,⟨(R u70 Z1093 70),Z2064,Z2835,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1156 71),Z2124,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R u65 Z403 65),Z4054,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u84 Z1416 84),Z2268,(R u121 Z3136 121)⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,(R u96 Z1634 96),Z2393,Z3373⟩,⟨(R u114 (R u84 Z884 84) 114),(R Z1901 u69 69),Z2721,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1269,Z2170,(R u121 Z2940 121)⟩,⟨⟨Z466,Z4076,Z466,Z466⟩,(R Z1480 u89 89),Z2311,Z3201⟩,⟨(R u70 Z676 70),Z1693,Z2418,Z3439⟩,⟨(R u84 Z988 84),(R u70 Z1950 70),Z2757,Z3835⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3992,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1345,Z2226,(R u57 Z3011 57)⟩,⟨⟨Z506,Z4114,Z506,Z506⟩,Z1526,Z2339,Z3257⟩,⟨(R u71 Z730 71),Z1777,Z2472,Z3570⟩,⟨(R Z1051 u69 69),Z2017,Z2794,Z3880⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4014,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1385,Z2251,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z568,Z4138,Z568,Z568⟩,(R u96 Z1566 96),Z2367,(R u64 Z3281 64)⟩,⟨(R u1 Z795 1),(R Z1848 u116 116),(R (R u114 (R Z2591 u113 113) 114) u116 116),Z3641⟩,⟨(R u70 Z1100 70),(R u57 Z2076 57),(R u115 Z2839 115),Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1196 84),(R Z2142 u58 58),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R Z417 u89 89),Z4060,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u96 Z1420 96),Z2276,(R u121 Z3143 121)⟩,⟨Z625,(R (R u96 Z1638 96) u128 128),Z2398,Z3380⟩,⟨Z909,(R u6 Z1915 6),Z2725,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3976,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1293 u58 58),Z2195,(R u121 Z2975 121)⟩,⟨⟨Z474,Z4086,Z474,Z474⟩,Z1488,Z2324,(R Z3206 u128 128)⟩,⟨Z686,(R u114 Z1722 114),Z2422,Z3488⟩,⟨(R (R u84 Z1002 84) u116 116),(R u7 Z1977 7),(R u114 Z2780 114),Z3854⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3997,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1353,Z2230,(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨Z513,Z4121,Z513,Z513⟩,Z1546,Z2351,(R Z3261 u128 128)⟩,⟨(R Z763 u32 32),(R u115 Z1789 115),Z2483,Z3578⟩,⟨(R u6 Z1063 6),Z2045,Z2806,Z3887⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4021,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1404,Z2255,Z3105⟩,⟨⟨Z577,Z4144,Z577,Z577⟩,Z1573,Z2372,Z3319⟩,⟨(R u1 Z811 1),Z1860,(R (R u115 (R Z2642 u113 113) 115) u116 116),Z3707⟩,⟨Z1110,(R u57 Z2083 57),(R u115 Z2844 115),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3959,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u96 Z1204 96),Z2158,(R u57 Z2926 57)⟩,⟨⟨Z431,Z4066,Z431,Z431⟩,Z1450,Z2291,(R u121 Z3150 121)⟩,⟨Z633,(R u1 Z1649 1),Z2409,Z3386⟩,⟨(R u84 Z929 84),(R u70 Z1935 70),(R Z2747 u113 113),Z3803⟩⟩,⟨⟨⟨Z189,Z3980,Z189,Z189⟩,Z1307,Z2218,(R u121 Z2979 121)⟩,⟨⟨Z481,Z4102,Z481,Z481⟩,(R u96 Z1510 96),Z2328,Z3211⟩,⟨(R u7 Z704 7),(R u114 Z1733 114),Z2430,Z3501⟩,⟨Z1013,(R u71 Z1993 71),(R u114 Z2785 114),Z3862⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4006,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1370 u89 89),Z2235,(R u121 Z3037 121)⟩,⟨⟨Z522,Z4128,Z522,Z522⟩,Z1553,Z2358,(R u64 Z3266 64)⟩,⟨Z772,Z1809,(R Z2487 u128 128),Z3593⟩,⟨(R u6 Z1077 6),Z2054,Z2820,Z3901⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4029,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1408 96),Z2260,(R u57 Z3112 57)⟩,⟨⟨Z586,Z4159,Z586,Z586⟩,Z1579,Z2380,Z3327⟩,⟨(R (R Z840 u89 89) u113 113),Z1879,Z2664,Z3713⟩,⟨(R u71 Z1142 71),(R u121 Z2100 121),(R u115 Z2849 115),Z3935⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368195 ok2368195)
