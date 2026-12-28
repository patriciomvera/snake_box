import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 131956831289446) (lf 11745468587) (lf 11745468587)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 1433759) (lf 1106053) (lf 1433759) (lf 1433759)) (lf 29140480991253) (lf 12544200349672429731860) (lf 16040911055)) (node (node (lf 7969822190145161576596) (lf 16912449543) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685058221) (lf 120960977551514) (lf 1153058409375531192)) (node (node (lf 11476983971) (lf 15033860148) (lf 11476983971) (lf 11476983971)) (lf 56630687883331) (lf 6778806339) (lf 3227913))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (lf 15906250925) (lf 6375989323) (lf 9150666052579048063144)) (node (node (lf 82814444134824463330082835) (lf 14362001413) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737953542185) (lf 122060287959238) (lf 132507191877809)) (node (node (lf 4093878293) (lf 14630469649) (lf 4093878293) (lf 4093878293)) (lf 96718788228421268019740704) (lf 121510733455565) (lf 17249050813)) (node (node (lf 99517413531813) (lf 136352327729216) (lf 99517413531813) (lf 99517413531813)) (lf 1646665) (lf 15906709733) (lf 3162395))) (node (node (node (lf 79791760533807327459983364) (lf 3342701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452267) (lf 1712209) (lf 62129722712109)) (node (node (lf 117108525703317) (lf 16912449541) (lf 117108525703317) (lf 117108525703317)) (lf 12416524441) (lf 123709622509781) (lf 1007667)) (node (node (lf 6375596059) (lf 92369177608216) (lf 6375596059) (lf 6375596059)) (lf 13624713411) (lf 1826911) (lf 17249050873)) (node (node (lf 11745435815) (lf 126458065109076) (lf 11745435815) (lf 11745435815)) (lf 119310502125705) (lf 128108608413863) (lf 3211569))) (node (node (node (lf 1417373) (lf 3473785) (lf 1417373) (lf 1417373)) (lf 132503030849705) (lf 6107603027) (lf 132507057823917)) (node (node (lf 1253401) (lf 14362001415) (lf 1253401) (lf 1253401)) (lf 12617859226) (lf 136903761928345) (lf 8121147495)) (node (node (lf 123705863954585) (lf 109962437656616) (lf 123705863954585) (lf 123705863954585)) (lf 125907571876035) (lf 14967038111) (lf 141303419248833)) (node (node (lf 89464347826477860678582280) (lf 14630600794) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12175328519692063703115) (lf 66527500754985) (lf 3490115)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 16643981418) (lf 1417261) (lf 1417261)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 1187857) (lf 10200743941) (lf 1187857) (lf 1187857)) (lf 11363464596172608782356) (lf 14832836821) (lf 62129856946257)) (node (node (lf 1269787) (lf 11274616849) (lf 1269787) (lf 1269787)) (lf 16980091037) (lf 68725718605909) (lf 2072701)) (node (node (lf 55528088969251) (lf 131953475846196) (lf 55528088969251) (lf 55528088969251)) (lf 127007083520195) (lf 6913024035) (lf 3260685))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (lf 8707709976289488486564) (lf 7449862223) (lf 61030211084363)) (node (node (lf 1220629) (lf 1835013) (lf 1220629) (lf 1220629)) (lf 66524279119913) (lf 122060220711062) (lf 9445818464107210014928)) (node (node (lf 10537361557) (lf 15301640209) (lf 10537361557) (lf 10537361557)) (lf 1153027620096901296) (lf 139103053766813) (lf 17248936159)) (node (node (lf 8412490009117514285188) (lf 119860189937736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 48933703852041) (lf 15906676933) (lf 3227941))) (node (node (node (lf 7379382255801213173892) (lf 3441009) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416622121) (lf 114912858317001) (lf 68726792478797)) (node (node (lf 7822230220957683957892) (lf 10200743943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288703129) (lf 136904298930391) (lf 13651140118577370775602)) (node (node (lf 10805829787) (lf 116558433779736) (lf 10805829787) (lf 10805829787)) (lf 46734143692867) (lf 123710025195735) (lf 17249018097)) (node (node (lf 127005338427555) (lf 138552693194836) (lf 127005338427555) (lf 127005338427555)) (lf 128107668906181) (lf 127558852591782) (lf 3473717))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 132504104607917) (lf 5839151171) (lf 1135037413527748780)) (node (node (lf 84628054252200188107210772) (lf 1835015) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738221977629) (lf 9150593986187708924056) (lf 13872528070710259417176)) (node (node (lf 7084274890716363292816) (lf 15033761832) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 117111747322053) (lf 141302345490649) (lf 3195139)) (node (node (lf 128104447402149) (lf 15302656100) (lf 128104447402149) (lf 128104447402149)) (lf 113263389532354) (lf 62129454227497) (lf 3408201)))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 138555109113976) (lf 7315234853) (lf 7315234853)) (lf 15906480325) (lf 132506789388457)) (node (node (lf 663569) (lf 12080021509) (lf 663569) (lf 663569)) (lf 12685090997) (lf 1761367) (lf 111225898279995991999184944)) (node (node (lf 14698127515) (lf 12885426193) (lf 14698127515) (lf 14698127515)) (lf 139101174472877) (lf 68725718556749) (lf 68726792364093)) (node (node (lf 55528894308389) (lf 116561118134336) (lf 55528894308389) (lf 55528894308389)) (lf 118211393151171) (lf 57731139264549) (lf 3211535))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (lf 7449485359) (lf 16040730831) (lf 109411845445267746617638954)) (node (node (lf 29139004497941) (lf 15435874309) (lf 29139004497941) (lf 29139004497941)) (lf 66524279021593) (lf 48934106603545) (lf 9445818464106941382832)) (node (node (lf 14832378013) (lf 868369) (lf 14832378013) (lf 14832378013)) (lf 9445602263833815416992) (lf 139103322218701) (lf 17181819102)) (node (node (lf 1368103) (lf 13422641224) (lf 1368103) (lf 1368103)) (lf 99135754527527676485877768) (lf 61029808136231) (lf 3309863))) (node (node (node (lf 630801) (lf 3391859) (lf 630801) (lf 630801)) (lf 62126769446957) (lf 123709085556937) (lf 62129722662957)) (node (node (lf 10268893331) (lf 12080021511) (lf 10268893331) (lf 10268893331)) (lf 136902151184553) (lf 136903762043033) (lf 2039989)) (node (node (lf 14966579355) (lf 125354526933016) (lf 14966579355) (lf 14966579355)) (lf 46734412161093) (lf 15101321431) (lf 17248952513)) (node (node (lf 1384489) (lf 126458199326806) (lf 1384489) (lf 1384489)) (lf 8560226109437932765320) (lf 62129454243941) (lf 3309885))) (node (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (lf 3557187619) (lf 1744981) (lf 62129856897103)) (node (node (lf 88520954929301) (lf 15435874311) (lf 88520954929301) (lf 88520954929301)) (lf 68723570810925) (lf 104576584825608357357961242) (lf 13872528070709319761976)) (node (node (lf 1335331) (lf 131952670539816) (lf 1335331) (lf 1335331)) (lf 8412634141899923931268) (lf 9445746397716005191888) (lf 3416479)) (node (node (lf 128105521160359) (lf 16644833400) (lf 128105521160359) (lf 128105521160359)) (lf 5167996997) (lf 66528037642313) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (lf 12684992683) (lf 5436465227) (lf 136905372803241)) (node (node (lf 1712273) (lf 13422362629) (lf 1712273) (lf 1712273)) (lf 12349390998) (lf 103367511432038939215052822) (lf 141303419363565)) (node (node (lf 981871590655615122) (lf 14227767313) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221944865) (lf 123709890978005) (lf 14020088513050138345532)) (node (node (lf 88255274414894044026257412) (lf 125357211287616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 7896134315035445444742) (lf 13134568226422340206660) (lf 3522835))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 14966972615) (lf 1941613)) (node (node (lf 83417800140907063963435012) (lf 16107044869) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16711622837) (lf 66526426865737) (lf 974931)) (node (node (lf 2214846487) (lf 16643981329) (lf 2214846487) (lf 2214846487)) (lf 6644342851) (lf 8265136760400524181660) (lf 70926889590897)) (node (node (lf 10847144907794593103878) (lf 117661971955796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 128106595147973) (lf 108203214782563847118569510) (lf 3522857))) (node (node (node (lf 1679505) (lf 3375481) (lf 1679505) (lf 1679505)) (lf 97318524526761) (lf 8855378520966094717072) (lf 68726792429613)) (node (node (lf 10671546515) (lf 13422362631) (lf 10671546515) (lf 10671546515)) (lf 12684976283) (lf 119311307448473) (lf 1876181)) (node (node (lf 35736342732825) (lf 136349643374616) (lf 35736342732825) (lf 35736342732825)) (lf 97926090784102505085681668) (lf 14967070935) (lf 141304224555201)) (node (node (lf 89462576903014139050622984) (lf 138552827412566) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1663051) (lf 66528037642343) (lf 3408193))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 33538930286643) (lf 51133264076821) (lf 132507192058063)) (node (node (lf 119307817394327) (lf 16107044871) (lf 119307817394327) (lf 119307817394327)) (lf 12953559221) (lf 122610245001371) (lf 16712016089)) (node (node (lf 3422871587) (lf 109963242962996) (lf 3422871587) (lf 3422871587)) (lf 1630279) (lf 9445746397715736690848) (lf 3547567)) (node (node (lf 8560118009301034123400) (lf 131956697071716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7315529805) (lf 132506789404901) (lf 3375445))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539285) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611234467) (lf 136354877866086) (lf 11611234467) (lf 11611234467)) (lf 13758980293) (lf 132506789404873)) (node (node (lf 1695903) (lf 1187845) (lf 1695903) (lf 1695903)) (lf 33538930286629) (lf 12544182333624451366932) (lf 16040911023)) (node (node (lf 7969822186296669536392) (lf 16912539772) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685058205) (lf 122060489179290) (lf 8389615723)) (node (node (lf 93469629776035) (lf 125356405981236) (lf 93469629776035) (lf 93469629776035)) (lf 56630687948871) (lf 6778806307) (lf 3178765))) (node (node (node (lf 1122437) (lf 3375461) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 7449731147) (lf 8855486620552901755048)) (node (node (lf 10134659219) (lf 14362386518) (lf 10134659219) (lf 10134659219)) (lf 35737953542169) (lf 122060287959190) (lf 141303419347177)) (node (node (lf 6241361941) (lf 14630920282) (lf 6241361941) (lf 6241361941)) (lf 96718788228420168508112928) (lf 139103053766869) (lf 16980484317)) (node (node (lf 125905692598437) (lf 138551351017536) (lf 125905692598437) (lf 125905692598437)) (lf 40136939708425) (lf 15638241477) (lf 3211553))) (node (node (node (lf 79791760605864921497911300) (lf 3162479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 62127843418185) (lf 68726792478821)) (node (node (lf 117110136316053) (lf 16912523388) (lf 117110136316053) (lf 117110136316053)) (lf 16711622825) (lf 119311441764553) (lf 811091)) (node (node (lf 4228112407) (lf 98966247473176) (lf 4228112407) (lf 4228112407)) (lf 13624729795) (lf 52232909938767) (lf 17249050865)) (node (node (lf 127005338443943) (lf 14227947604) (lf 127005338443943) (lf 127005338443943)) (lf 119311039013061) (lf 131407143297191) (lf 3309875))) (node (node (node (lf 1679517) (lf 3506553) (lf 1679517) (lf 1679517)) (lf 132504104607919) (lf 5704933443) (lf 1135039063399366860)) (node (node (lf 13745439023113) (lf 14362402902) (lf 13745439023113) (lf 13745439023113)) (lf 1392794) (lf 9150593986187843240136) (lf 8121147479)) (node (node (lf 123708011454623) (lf 116559507521576) (lf 123708011454623) (lf 123708011454623)) (lf 117111747289283) (lf 8265145767599913156766) (lf 9482761497348356702400)) (node (node (lf 89464347826477860678565896) (lf 131956025983066) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 120410416455883) (lf 57731273269289) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 4094009387) (lf 16912449642) (lf 4094009387) (lf 4094009387)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 139273) (lf 10201636888) (lf 139273) (lf 139273)) (lf 11363446580124630417428) (lf 14832804037) (lf 62129856946225)) (node (node (lf 50029859676187) (lf 11275477032) (lf 50029859676187) (lf 50029859676187)) (lf 106115557138605) (lf 51133398294557) (lf 70926889607277)) (node (node (lf 55528894275619) (lf 136351522422836) (lf 55528894275619) (lf 55528894275619)) (lf 118211393167559) (lf 7181459523) (lf 3293453))) (node (node (node (lf 73735) (lf 3506533) (lf 73735) (lf 73735)) (lf 1433647) (lf 14027448523) (lf 59930565173323)) (node (node (lf 29138736029715) (lf 1835141) (lf 29138736029715) (lf 29138736029715)) (lf 66524279119897) (lf 1777753) (lf 9445818464107210014896)) (node (node (lf 12684861595) (lf 15302008932) (lf 12684861595) (lf 12684861595)) (lf 1153027620096901280) (lf 123709890928845) (lf 17181819102)) (node (node (lf 8412526037914533249156) (lf 15034024008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 99135754527527676485877828) (lf 15369543845) (lf 3162407))) (node (node (node (lf 7379454313395251101828) (lf 3457393) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446959) (lf 123709085573321) (lf 68726792478765)) (node (node (lf 1237015) (lf 10201653272) (lf 1237015) (lf 1237015)) (lf 136902151184565) (lf 123709622509721) (lf 2072825)) (node (node (lf 10805829783) (lf 117657945423896) (lf 10805829783) (lf 10805829783)) (lf 55530236715075) (lf 15101321435) (lf 17249018081)) (node (node (lf 15503515811) (lf 119861129461846) (lf 15503515811) (lf 15503515811)) (lf 128106595131529) (lf 1071984270166769830) (lf 3506485))) (node (node (node (lf 385041) (lf 3375485) (lf 385041) (lf 385041)) (lf 132504104607913) (lf 5839151123) (lf 1957999)) (node (node (lf 84628054252196339615170568) (lf 1835143) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723839311925) (lf 1794139) (lf 13872528070710259417144)) (node (node (lf 8264866511433774596240) (lf 125355600674856) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125907840344261) (lf 141302345490641) (lf 3219847)) (node (node (lf 101716705222823) (lf 15436873830) (lf 101716705222823) (lf 101716705222823)) (lf 119860593524939) (lf 66527500738633) (lf 3457353)))) (node (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 15906611405) (lf 136904835899561)) (node (node (lf 1187977) (lf 12080685108) (lf 1187977) (lf 1187977)) (lf 846777897163456660) (lf 103367511432038939215151174) (lf 111225898279995991998988336)) (node (node (lf 10671579283) (lf 12886089792) (lf 10671579283) (lf 10671579283)) (lf 9298023808193998979228) (lf 68725718556701) (lf 14020102025499227553884)) (node (node (lf 55528894341157) (lf 117660629778496) (lf 55528894341157) (lf 55528894341157)) (lf 127007486173379) (lf 59930162520133) (lf 3244303))) (node (node (node (lf 1122439) (lf 3424615) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 13893198023) (lf 109412288176133265261412394)) (node (node (lf 46731190542357) (lf 15436128358) (lf 46731190542357) (lf 46731190542357)) (lf 12953526453) (lf 66526426882121) (lf 9445818463007429755056)) (node (node (lf 12684861589) (lf 1187946) (lf 12684861589) (lf 12684861589)) (lf 1597507) (lf 139103322218653) (lf 17181819102)) (node (node (lf 56627600613411) (lf 131954818023496) (lf 56627600613411) (lf 56627600613411)) (lf 99135754527527676485861384) (lf 108203214782563847118798918) (lf 3408169))) (node (node (node (lf 9887797121271134814212) (lf 3424627) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446953) (lf 132505178579145) (lf 68727060930637)) (node (node (lf 10671562903) (lf 12080701492) (lf 10671562903) (lf 10671562903)) (lf 136902151184537) (lf 123709622493385) (lf 2072805)) (node (node (lf 14966579351) (lf 126454038577176) (lf 14966579351) (lf 14966579351)) (lf 55530505183301) (lf 123710025162911) (lf 17248821441)) (node (node (lf 22542605918217) (lf 14362165334) (lf 22542605918217) (lf 22542605918217)) (lf 8560262138234951729288) (lf 66527500755045) (lf 3162431))) (node (node (node (lf 9961593105864873607174) (lf 3473789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 51132995625029) (lf 62129856897071)) (node (node (lf 101715094462613) (lf 15436144742) (lf 101715094462613) (lf 101715094462613)) (lf 68723570810909) (lf 104576584816600607743361050) (lf 17249018089)) (node (node (lf 2617548835) (lf 136350717116456) (lf 2617548835) (lf 2617548835)) (lf 8412670170696942895236) (lf 8302034753247350751392) (lf 3449251)) (node (node (lf 6789194545579406164104) (lf 16913268860) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7315497035) (lf 66528037642281) (lf 3178833)))) (node (node (node (node (lf 73733) (lf 3162463) (lf 73733) (lf 73733)) (lf 15906218155) (lf 5436465223) (lf 132506789159081)) (node (node (lf 1543675923) (lf 13422862408) (lf 1543675923) (lf 1543675923)) (lf 12349390998) (lf 103367511432038389123694614) (lf 132507192107217)) (node (node (lf 1286173) (lf 14228267092) (lf 1286173) (lf 1286173)) (lf 70922862567457) (lf 123709890977997) (lf 14020102025498287898684)) (node (node (lf 95119098552483) (lf 126456722931776) (lf 95119098552483) (lf 95119098552483)) (lf 8486430125394151096454) (lf 13134568226422340206628) (lf 3277077))) (node (node (node (lf 1122313) (lf 3391851) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 16040714439) (lf 62129722712165)) (node (node (lf 99516071190675) (lf 16107217008) (lf 99516071190675) (lf 99516071190675)) (lf 12953526441) (lf 48933972287513) (lf 974899)) (node (node (lf 4228128799) (lf 16644186232) (lf 4228128799) (lf 4228128799)) (lf 6644392003) (lf 9298167940976811278492) (lf 70926889590849)) (node (node (lf 96218610196643) (lf 119860995244116) (lf 96218610196643) (lf 96218610196643)) (lf 110514274869385) (lf 108203214782563297027211302) (lf 3162411))) (node (node (node (lf 1286277) (lf 3408249) (lf 1286277) (lf 1286277)) (lf 106114751783085) (lf 8855446076609906966672) (lf 110016382146554406048989228)) (node (node (lf 14429642899) (lf 13422878792) (lf 14429642899) (lf 14429642899)) (lf 1540266) (lf 136904298930377) (lf 1876149)) (node (node (lf 10625473221738958618640) (lf 138548666662936) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 97926681079912863791333380) (lf 14967070927) (lf 141303956250849)) (node (node (lf 89464347826477860678582308) (lf 15034171482) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 58829979623499) (lf 62129454243913) (lf 3440961))) (node (node (node (lf 1302663) (lf 57349) (lf 1302663) (lf 1302663)) (lf 31339638579237) (lf 48933972254741) (lf 132507192058031)) (node (node (lf 119309428007063) (lf 16107233392) (lf 119309428007063) (lf 119309428007063)) (lf 12953559213) (lf 122060556427466) (lf 16712016057)) (node (node (lf 3422904355) (lf 116560312827956) (lf 3422904355) (lf 3422904355)) (lf 47833655337027) (lf 9445746396616225063072) (lf 3383707)) (node (node (lf 8560118009301034107016) (lf 136354743648356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6241755205) (lf 136904835916005) (lf 3391829))))) (node (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 11745452195) (lf 138553901154406) (lf 11745452195) (lf 11745452195)) (lf 14832738507) (lf 132506789404841)) (node (node (lf 1695919) (lf 1089553) (lf 1695919) (lf 1695919)) (lf 33538661720085) (lf 12544200348022960848916) (lf 1080995317645164718)) (node (node (lf 7969822190145161576584) (lf 10200743953) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980091061) (lf 1810525) (lf 8389615707)) (node (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (lf 113812943986883) (lf 7181492323) (lf 3195149))) (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 6375989319) (lf 9150634525732254580904)) (node (node (lf 10403094675) (lf 14630469637) (lf 10403094675) (lf 10403094675)) (lf 66524816023605) (lf 118761685827734) (lf 141303419314385)) (node (node (lf 6241624093) (lf 1835025) (lf 6241624093) (lf 6241624093)) (lf 141300197728441) (lf 121510733455517) (lf 16980484285)) (node (node (lf 125906229469349) (lf 116561655005256) (lf 125906229469349) (lf 125906229469349)) (lf 44535120453641) (lf 15638241445) (lf 3277089))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (lf 1071953480082866342) (lf 12396576851988690042896) (lf 59930565189709)) (node (node (lf 6641530511650192507012) (lf 1187847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711622809) (lf 119311441764505) (lf 811059)) (node (node (lf 6375596055) (lf 105563317338136) (lf 6375596055) (lf 6375596055)) (lf 111063963566275) (lf 52232909938719) (lf 17249050849)) (node (node (lf 15503532199) (lf 131955623329876) (lf 15503532199) (lf 15503532199)) (lf 128107132035269) (lf 130857454854342) (lf 3391797))) (node (node (node (lf 1679533) (lf 3539321) (lf 1679533) (lf 1679533)) (lf 106114751766697) (lf 5704933395) (lf 1135039063399366828)) (node (node (lf 18143619751945) (lf 14630469639) (lf 18143619751945) (lf 18143619751945)) (lf 1548349) (lf 9150593986187843240088) (lf 7986798679)) (node (node (lf 106113677893785) (lf 117659019165736) (lf 106113677893785) (lf 106113677893785)) (lf 125907840311491) (lf 123710025212121) (lf 3162371)) (node (node (lf 97318121824421) (lf 136354072559706) (lf 97318121824421) (lf 97318121824421)) (lf 120410282221763) (lf 66528037642341) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 136355548954736) (lf 7315267629) (lf 7315267629)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 270353) (lf 11274616837) (lf 270353) (lf 270353)) (lf 11363464596172608667668) (lf 121510330671253) (lf 70926084202577)) (node (node (lf 1270031589472165906) (lf 12080021521) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 106115557138589) (lf 68725718605901) (lf 68727732019293)) (node (node (lf 29140078370853) (lf 138550545711156) (lf 29140078370853) (lf 29140078370853)) (lf 127007486189767) (lf 7181459491) (lf 3326221))) (node (node (node (lf 188423) (lf 3539301) (lf 188423) (lf 188423)) (lf 3288719399) (lf 14027448519) (lf 109412288176133265261609034)) (node (node (lf 46730922074131) (lf 15301640197) (lf 46730922074131) (lf 46730922074131)) (lf 66524816023593) (lf 48934106603593) (lf 8892402629997261095088)) (node (node (lf 14832345243) (lf 15435874321) (lf 14832345243) (lf 14832345243)) (lf 1153027620096835744) (lf 139103322218709) (lf 2097390)) (node (node (lf 8412526040113556504708) (lf 125357748158536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 99135164195684672269221896) (lf 1062977070777794724) (lf 3211559))) (node (node (node (lf 237585) (lf 3482023) (lf 237585) (lf 237585)) (lf 35737416605737) (lf 132505178595529) (lf 68727060930661)) (node (node (lf 47830433718291) (lf 11274616839) (lf 47830433718291) (lf 47830433718291)) (lf 101716973658265) (lf 136903762043081) (lf 2040037)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 46734412128323) (lf 123710025195679) (lf 17249018049)) (node (node (lf 15503581351) (lf 15034138710) (lf 15503581351) (lf 15503581351)) (lf 8560262142083443769540) (lf 130857387475110) (lf 3522869))) (node (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (lf 8855234388183685070992) (lf 6107586627) (lf 62129856929895)) (node (node (lf 84628054252200188107210760) (lf 15301640199) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723839311917) (lf 52233044189259) (lf 13872528070710259286072)) (node (node (lf 8265006124671624773776) (lf 126455112319016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125908377215173) (lf 123710025113761) (lf 3227907)) (node (node (lf 128104984289447) (lf 1835114) (lf 128104984289447) (lf 128104984289447)) (lf 119860593516738) (lf 66527500738601) (lf 3162443)))) (node (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 8707854109071898132676) (lf 128108474212521)) (node (node (lf 1319057) (lf 12885426181) (lf 1319057) (lf 1319057)) (lf 1507494) (lf 103367511432038939215151126) (lf 111225898279995991730552880)) (node (node (lf 14698143899) (lf 13422362641) (lf 14698143899) (lf 14698143899)) (lf 174826577051678) (lf 12839352759550854397980) (lf 14020102025499227553852)) (node (node (lf 88253503491431971867082756) (lf 119859653066816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 127008023044291) (lf 55531981545509) (lf 3260687))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 14966972619) (lf 109412288167125515646877738)) (node (node (lf 46732801155093) (lf 868357) (lf 46732801155093) (lf 46732801155093)) (lf 12416622761) (lf 48934106505241) (lf 1007735)) (node (node (lf 14832345237) (lf 16107044881) (lf 14832345237) (lf 14832345237)) (lf 5033730115) (lf 139103053717709) (lf 1949918)) (node (node (lf 56628003282983) (lf 136352864600136) (lf 56628003282983) (lf 56628003282983)) (lf 114912455614661) (lf 108203214782563847118798886) (lf 3424553))) (node (node (node (lf 1286289) (lf 3473779) (lf 1286289) (lf 1286289)) (lf 91880723694654925561987088) (lf 132506252353737) (lf 68727060930605)) (node (node (lf 118208171548823) (lf 12885426183) (lf 118208171548823) (lf 118208171548823)) (lf 136901614182553) (lf 136904298930389) (lf 2072789)) (node (node (lf 1318945) (lf 10201415704) (lf 1318945) (lf 1318945)) (lf 55531042054213) (lf 15101321423) (lf 141304224686305)) (node (node (lf 26940786663433) (lf 131955757547606) (lf 26940786663433) (lf 26940786663433)) (lf 8560262142083443769480) (lf 57731273498697) (lf 3309887))) (node (node (node (lf 1302673) (lf 3506557) (lf 1302673) (lf 1302673)) (lf 1378130076700524562) (lf 46734814781461) (lf 13503521126143666798638)) (node (node (lf 119307280507029) (lf 868359) (lf 119307280507029) (lf 119307280507029)) (lf 11658630518499183001628) (lf 122610379350171) (lf 17249018073)) (node (node (lf 3422855203) (lf 138549740404776) (lf 3422855203) (lf 3422855203)) (lf 8412670172895966150788) (lf 9445746397716005191840) (lf 3482023)) (node (node (lf 8560081976655523119240) (lf 126459138850916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5436448837) (lf 62129453998121) (lf 3211601)))) (node (node (node (node (lf 172037) (lf 3211615) (lf 172037) (lf 172037)) (lf 11879686309) (lf 6376005711) (lf 136904835670185)) (node (node (lf 1812111379) (lf 14227767301) (lf 1812111379) (lf 1812111379)) (lf 1360022) (lf 122610110881943) (lf 132507192107185)) (node (node (lf 2214830101) (lf 14362001425) (lf 2214830101) (lf 2214830101)) (lf 96718788228421268288241712) (lf 139103322218715) (lf 17249050861)) (node (node (lf 99517145063587) (lf 12885770304) (lf 99517145063587) (lf 99517145063587)) (lf 8486466157489772093574) (lf 13134550210374361710628) (lf 3408153))) (node (node (node (lf 40134926082057) (lf 3441003) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 16040845519) (lf 68727060930667)) (node (node (lf 117108257235091) (lf 16643981317) (lf 117108257235091) (lf 117108257235091)) (lf 12953526425) (lf 66526426865689) (lf 1007715)) (node (node (lf 6375612447) (lf 16912449553) (lf 6375612447) (lf 6375612447)) (lf 97322144410151951708749891) (lf 9298154428528259072156) (lf 70926889525313)) (node (node (lf 11342766243) (lf 15034122324) (lf 11342766243) (lf 11342766243)) (lf 128107132035271) (lf 131407277777095) (lf 3309867))) (node (node (node (lf 1417349) (lf 3424633) (lf 1417349) (lf 1417349)) (lf 132503030849709) (lf 8855446076609906933904) (lf 139104396091621)) (node (node (lf 14429708439) (lf 14227767303) (lf 14429708439) (lf 14429708439)) (lf 1540250) (lf 123709622395033) (lf 1745077)) (node (node (lf 10625612834976808796176) (lf 98967321215016) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 112713432342723) (lf 14967070879) (lf 141303956250817)) (node (node (lf 89464347790445215167578120) (lf 125358956118106) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 58829979607107) (lf 62129454243881) (lf 3522881))) (node (node (node (lf 1433735) (lf 1105925) (lf 1433735) (lf 1433735)) (lf 33538661834789) (lf 51132995510293) (lf 16175194319)) (node (node (lf 6789122479188201341064) (lf 16643981319) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953559197) (lf 122060556427418) (lf 16711884985)) (node (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (lf 56629748359235) (lf 6913040483) (lf 3178761)) (node (node (lf 1400875) (lf 138553766936676) (lf 1400875) (lf 1400875)) (lf 7315497029) (lf 128108608659657) (lf 3424597))))) (node (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 95669055742114) (lf 16107044970) (lf 95669055742114) (lf 95669055742114)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 927837191354318982) (lf 1187973) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363464596172608782372) (lf 12544200349672429617172) (lf 1974385)) (node (node (lf 7969822190145161560200) (lf 10201735192) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980091053) (lf 51133398294605) (lf 8255266907)) (node (node (lf 29139809902627) (lf 12080463924) (lf 29139809902627) (lf 29139809902627)) (lf 118210990497987) (lf 6913024067) (lf 3244301))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 7449731143) (lf 9150666052578913616040)) (node (node (lf 10403111059) (lf 14630821978) (lf 10403111059) (lf 10403111059)) (lf 31339638497305) (lf 999917878962077846) (lf 141303419314353)) (node (node (lf 10805813403) (lf 1835153) (lf 10805813403) (lf 10805813403)) (lf 869298094524989600) (lf 139103053766861) (lf 1153060608667254972)) (node (node (lf 6641602578041397330052) (lf 117661166649416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 57729259970569) (lf 128108474179749) (lf 3178789))) (node (node (node (lf 6198790635083801870468) (lf 3408241) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 12396716465226405969936) (lf 59930565189677)) (node (node (lf 7822122132367603810436) (lf 1187975) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288703145) (lf 123709622509769) (lf 679987)) (node (node (lf 6375858207) (lf 109961363914776) (lf 6375858207) (lf 6375858207)) (lf 1613893) (lf 1576312102422429726) (lf 17249050817)) (node (node (lf 11745419427) (lf 136353669906516) (lf 11745419427) (lf 11745419427)) (lf 114912455598217) (lf 130857454854310) (lf 3424565))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030833321) (lf 6107619411) (lf 1135039063399170220)) (node (node (lf 48930482233365) (lf 14630838362) (lf 48930482233365) (lf 48930482233365)) (lf 35738221977645) (lf 9150562459341049888920) (lf 2039929)) (node (node (lf 123708011454617) (lf 119858042454056) (lf 123708011454617) (lf 123708011454617)) (lf 125908377182403) (lf 141302345490653) (lf 3187075)) (node (node (lf 101716168335525) (lf 138553095848026) (lf 101716168335525) (lf 101716168335525)) (lf 120410416439491) (lf 62129454227529) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 4094009381) (lf 138554572243056) (lf 4094009381) (lf 4094009381)) (lf 14832738501) (lf 132506789388489)) (node (node (lf 401425) (lf 11275378728) (lf 401425) (lf 401425)) (lf 103916265447589) (lf 990910679573102740) (lf 111225898279995991999184976)) (node (node (lf 10671595675) (lf 12080783412) (lf 10671595675) (lf 10671595675)) (lf 139101174472885) (lf 68725718605853) (lf 68727731888189)) (node (node (lf 55528357437477) (lf 109964048269376) (lf 55528357437477) (lf 55528357437477)) (lf 127008023060679) (lf 1876069) (lf 3162383))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (lf 4228259887) (lf 14966989007) (lf 109412288176133265261609002)) (node (node (lf 46732801122323) (lf 15301910628) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023577) (lf 66526426882133) (lf 9445818464107209818288)) (node (node (lf 10805813397) (lf 15436226662) (lf 10805813397) (lf 10805813397)) (lf 1153027619828400288) (lf 123709890928797) (lf 2097374)) (node (node (lf 8412526040113757855876) (lf 126457259802696) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 99135754527523827993837576) (lf 1892455) (lf 3227943))) (node (node (node (lf 368657) (lf 3359091) (lf 368657) (lf 368657)) (lf 62125695672361) (lf 132506252353743) (lf 62129722662989)) (node (node (lf 47830836387863) (lf 11275395112) (lf 47830836387863) (lf 47830836387863)) (lf 106115288604825) (lf 119311441666201) (lf 2040021)) (node (node (lf 10671579287) (lf 15033630744) (lf 10671579287) (lf 10671579287)) (lf 55531042021443) (lf 123710025162959) (lf 17248952545)) (node (node (lf 8486285992611741450374) (lf 125358687682646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7969930299079227113608) (lf 1908841) (lf 3277117))) (node (node (node (lf 253959) (lf 3416479) (lf 253959) (lf 253959)) (lf 8855301943827497320592) (lf 6107586579) (lf 62129856929871)) (node (node (lf 84628054252200188107194376) (lf 15301927012) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723839311901) (lf 104576584825608357357961290) (lf 13872496543862660726840)) (node (node (lf 8265006124671624741008) (lf 11275157544) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7822338331541218279556) (lf 141302345474265) (lf 3326211)) (node (node (lf 101716168335497) (lf 16107962480) (lf 101716168335497) (lf 101716168335497)) (lf 1679437) (lf 57731139051561) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3195229) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234469) (lf 1695823) (lf 136905372803273)) (node (node (lf 1450129) (lf 12885991488) (lf 1450129) (lf 1450129)) (lf 1507478) (lf 103367511405016791359471638) (lf 111225898279994892218925104)) (node (node (lf 14698111123) (lf 13422960712) (lf 14698111123) (lf 14698111123)) (lf 1581121) (lf 12839492372788972978204) (lf 14020102025499227422780)) (node (node (lf 88255274378863047984037892) (lf 15033958464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 127008023109831) (lf 59930430971973) (lf 3293455))) (node (node (node (lf 1368199) (lf 3506535) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 16040714443) (lf 109412288176132714901618730)) (node (node (lf 46732801187861) (lf 1089642) (lf 46732801187861) (lf 46732801187861)) (lf 12416622745) (lf 66526426882073) (lf 974947)) (node (node (lf 14832607389) (lf 16107315312) (lf 14832607389) (lf 14832607389)) (lf 5570601027) (lf 139103053717661) (lf 2105473)) (node (node (lf 10846892702916925472774) (lf 138551887888456) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 119310502125765) (lf 108203214755541699262988326) (lf 3457321))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 68726792429645)) (node (node (lf 14429659287) (lf 12886007872) (lf 14429659287) (lf 14429659287)) (lf 9150449853405299277976) (lf 123709622493337) (lf 2072757)) (node (node (lf 35736342749209) (lf 131951596797976) (lf 35736342749209) (lf 35736342749209)) (lf 55531042086981) (lf 15101321375) (lf 141304224686273)) (node (node (lf 26940786647049) (lf 136353804124246) (lf 26940786647049) (lf 26940786647049)) (lf 8560262142083443753096) (lf 57731273498665) (lf 3350935))) (node (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (lf 1482805) (lf 51133264076869) (lf 16175194343)) (node (node (lf 101715631349911) (lf 1106026) (lf 101715631349911) (lf 101715631349911)) (lf 11658900736126696652828) (lf 121510733373595) (lf 17249018041)) (node (node (lf 6644080675) (lf 105565196386356) (lf 6644080675) (lf 6644080675)) (lf 8412670172896167501956) (lf 9445746397716005126304) (lf 3514795)) (node (node (lf 8560118005452542083208) (lf 15301689444) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6241787981) (lf 66527500509225) (lf 3342673)))) (node (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (lf 12685025453) (lf 7449747535) (lf 9150666052579048063176)) (node (node (lf 3422724115) (lf 14228168788) (lf 3422724115) (lf 3422724115)) (lf 1515577) (lf 122609976533143) (lf 141303419363561)) (node (node (lf 6241394717) (lf 14362484822) (lf 6241394717) (lf 6241394717)) (lf 96718788228421268288241696) (lf 123709890977949) (lf 17249050845)) (node (node (lf 125905424130211) (lf 131954281152576) (lf 125905424130211) (lf 125905424130211)) (lf 8486466157489704943750) (lf 13134568226422339960868) (lf 3490073))) (node (node (node (lf 79790579942186610048679940) (lf 3457387) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745452199) (lf 8781650092566125297862) (lf 62129722712141)) (node (node (lf 99516339658901) (lf 16644087928) (lf 99516339658901) (lf 99516339658901)) (lf 16711688377) (lf 66526426767385) (lf 1007699)) (node (node (lf 4228112411) (lf 16912621692) (lf 4228112411) (lf 4228112411)) (lf 13356277955) (lf 9298167940976408625308) (lf 70926621089857)) (node (node (lf 127004935774371) (lf 125358553464916) (lf 127004935774371) (lf 127004935774371)) (lf 114912455614601) (lf 131407277777063) (lf 3178801))) (node (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (lf 106114751783081) (lf 5839167571) (lf 132507057823949)) (node (node (lf 7895918115861830975622) (lf 14228185172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12617859226) (lf 136904298930329) (lf 1135043460841767092)) (node (node (lf 106113677910169) (lf 105564391079976) (lf 106113677910169) (lf 106113677910169)) (lf 117111478853827) (lf 14967038159) (lf 141303956119745)) (node (node (lf 89464347826474012186542088) (lf 126458467762266) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12175256455500821782594) (lf 66527500755017) (lf 3547567))) (node (node (node (lf 1695879) (lf 1089543) (lf 1695879) (lf 1695879)) (lf 33538661834773) (lf 12544200349672429731908) (lf 16175194287)) (node (node (lf 7969714099905612644488) (lf 16644104312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980123837) (lf 999920078253801626) (lf 141303956185273)) (node (node (lf 11476967587) (lf 119858847760436) (lf 11476967587) (lf 11476967587)) (lf 56630687899719) (lf 7181475939) (lf 3211529)) (node (node (lf 1342097980676988962) (lf 15435907174) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 7315628109) (lf 128108608659625) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb4377873f0bbe22e45678898951b2cd454686e1116222a42a88ac496132b4c45e82af1142224455580cb0e6e22a42a8874f11722c244588b0d16321bc2586c8610eea1fac59684a896131544010801b0bb2289442d88610ee21dd43fd87eb161a131c44c8b0909512a36010801d0f3a1e7c59a87710eee1ae437087fb10c6120c45886f1113a2a3444c85f7162d0eb6556889d0aa2008400e801b10b621843b887750ff61fac1d68b0c95930b1c5644b358f3a1e7c3b887770ff6218c37788a9161a2b1c26388b10bbe226240dc86710350eb6263848711321414254857706f211041d64a95952a22c2596c02100360de41c788990be20eba586caad161a2272569c0cb165a2cd455580cb15a61b44448801f003a1b3c365889d11822ce45784b3b8d8e120a59acb351626228259cc80105d61ddc3e5828c96430cfc1cd4aab96422aaa59bc11705c5197e32f80668f731de43dc4aab9142032c45484ab15551ed642f87b4966b1d2c4544b3385560abc4488b3195a22252550c021003e2a82597ca290f8d2cb614f8296965728a43fe4b298afa16ca593c57d0b6d2c960e285c69647042457e4b21896e12c445e86cf11392c7e58387b2963b1a043954b1b871e171258cc5f3162f223458ac1c515792c4e4548b118aa21cba587c86f0f892c3654788a5161715242514b0986f20eba583c86f10492c164318b0390421e7a580c38f094d2bfe3b9885c8f43219c3d047db90ba217c3ed4ae995d2227257ec2e505b92bee19282dc95f30bfc16e4af784d60cba57ac30505b92bce37186ec95e3008400e8aef88be120a576c2b9052d2bae3ba87b695d32ab44544ae7911a0714572c2bb05352b8e33b872c95c3071414e4adf85760a5a56ec71715b7216c56cc86f10d92b5e3b8886d0e2d2b5615a829695a7225415f8296951f008400e8a8e95a30acc14b4acf898e11542bc4acd898e2262565c01f0036077c3778a9d953a1eda564c26b06612b1e2a886ed158b1cdc39f8abf957e22e2561c77110b61bb2560c51909f91f363bc87cc957f19dc3954abd856a0a6255dc77710012ae62418ab7905221343ff4ab590022ace41087ca956321bc3fd4aaf94de1f22556c4c1155715442514aa98b662a9e5448858954b217442f8848954715642544aa18afa167254fc7eb153b213443047af90ae1eba54dc1b101960a7254cc1b105392a5e33b85ca952b2264546c38f15192a4e1b683d695230e0c24984290b65150e37284670a860e0c2494a8f88c2120a546c4c309492a2e33b86b094ef29dc3e24a8990f220ba543c3550b392a162be859a95071a0c21d8086950315fc31d862e94ff15fc321862c94d321ac530c8791071292e3a4872a85b3292c16c8734949727b438389db14c213e408b88eb124e29a42ac854105b21c0c4f986bf0d7a1ad445586d30daa1b2c39689e913e21d0c3908a1f13de0b6c42d863b0bca081411c8771002e20942cc8347149529864f682d90e0627cc3968a5f8e420b72293c66d13d50b664f6870313e6149c47589270e0e276c534824105b60bfc4cb8307060a0c2433f89ef0d0627ac2ae866b11561b4c39286cb05c627a44f8811714be0b640d645278a4e27b438389db14fe10dc27d42d993da1c0c4f982e5060a0b64530898094ff27b438189f30e5e1c844f6870713b6249c47582db05ba090408a80869463080416f452793da1c0c4f9870713b6149c49388ab0a52019c18388eb05b60b7410081151462021a53ec67d14f71d0c3954a79904a29de437885a94eb213441a4a2f945e000a539c5610e6929c608b84fc94df1dd44144a6d892a1204533ca67100929ae25584a1142929a62ae855b010d299e3bd87f894a7000c0c98a5294cb149c0334a638e821cba530c6c10d7a1ad439f82a50bb21bac42c885b0ef61dc441787c50b6a0a1c0d88791830a060a3c2c7910ed7014c3b5878494bf0b942f286c10d7a1ad449388eb1156297c00b89ed0e0618ec4f982ff060e0c144cb806713021cfc29383e5054a13ec510855b10b6217404387710ee61f144128849050e16640c8834712d21054220868f0d2e19ac336824713d6070c1224a5f830627b40d882e50bca1b0435e86b50e0627cc17f8305132e260439f82a51442216442d877b0ee220bc3e28287032225a40df89eb14bb19b42da4a5b8ece02bc52cc7650005295e05b8a558006294e029876510ce1e0a528c5e50b35293e10182da949b1d043964a4b939a26f425785e51496124c402877b10b21ba437787370e7e0a7c194899694970de41a247f38fda219c3f94a4984360b6a523c55b09f5291617c82dc948717643744a418c9a28fe1758714947b0e3c2504a1f8dae260436a89bd0d9627c43a38a1f14770a944cb4a3986aa26aa51bc6e50b6528d61c28a3387ce0d12518c70713b6156c38fc735086e13ec38f872e945f01cc3b488690f2128b63c8807294571c4c514c77310e1287e3a287370e8627bc51289eb0e821d1c4cb8a1f139a1b4c4f485e50de212ac25c84bd1356253c1c78a2781ae1292512c5d90dc21baa511c1c50b9128862f286ea943f287c15286d71301287e39b86e309221b5450a86ec943b26142ec8988943727042ec89c49433273425989aa942f285c4fd8a030ba2283250bca1713ea17644fc4a178ba617945004a1593e226f4509c4af1399) (ReplayFast.packedGroup 6 0x1bd449d8233123e131c26584c1122e241c48d8767125615fc32185eb06aa1664412877110b61bc45a8c2af168d1d9e39b86db121e0aac05a876716b61bc23b3c6db121e24cc381885b16a21dc431e864b0f8a1fec43689370ec2244c1758b490512144c3638b53090508ce3b382330db2246a119c2330df21bd449d8b59122e2d6e2f88b5496b3117c23887670db6243c37c86f512761b8c39b84ab09ba241c5ac87bb85561bb23b3c2330df21bd449d892b0ecb17945aa42338df21bd449d86e30ad21cdc5b08933127e1c0c255888301121ba442c885b0ef61dc441c884f104a21b43b2891709a6137448d890708be2d6448786db125615fc32185990b361b24389871506ae083c0ba85090a26248c02984fb0f060f643b38a7f0c6a1eec11981fe96b3246c42d87710ff61f1449d893f126609dc15580b50dbe12042418b510e220d1c31c863d051a24dc0c2860f0b591d9637c86f512761b8c25587370dd2216c3b8886d104a21643bd884f126624fc3b2892b16a218f45aac74f126d2d4e462888301120d441a4847d00a60a34144878302ea09cc52c4b518db6243c42d877110da1cdc49987030e2a0bac5a3c75312251d9638188c5110602242bf86430b32166c389871506aa0d4c1a5820f024a246c02986dd0f06243c3b3818b04fa1d94364846b00051be649f84ab1266025c5a3893b0d9e1b4437c86cd0992136c26f891b121e2c64495891f122e241c49b857f0c860d5422f85e7016a2ae42cc4b4796c2026404a857716a22d1c5ad86d91236117c5a38b5b0db2246c2e78b61013202542bb893f0956025c2a589230a122d6448384dd169b2d5448b4b4796c2026404a85770a8224cc49f8703095623144418089169a246c36c84c10dba135c269892b123e243c48389170afe190c37182ab0dde216442d877b0ee22014412886d0b32166c5a5834b0316064c2a5892308ce2d1c24a8783019a29663b38a58969b2d8404c80950aee24cc49f8b4d0a12152c4914b4d8a822d345a8c551123d2d3638184ab0132025c22f86e3169a241c26e89170eea24ac36d8b53121e18e431e8b51126e2164359877b0bf220144978b5f86fe124a5a6c6e308be1c0c5af8b4d121e216c36d877112561fec412886d0afe190c240859b0e261c6405481850e760b9448982b305252d8602c8055091214fc2b2856f0e5d2d3604b80950dd21bbc39d829f16992d7e5a880b516af2d5c4314b59926624fc3818099012e173c5ad86db121e2d6431c863d16bb1acc49b4b5b8b9e025c4958b190bca24da5accb4b016a21d45abcabb09012d562f885df126e2a2c4974b5389561b3436d893b121e2d2c43688710ee21dcc42d87fd16a21ae43718481123e02d4265890696a3025c04a86ef053e2d3e1528b4d865e244a5a5c097012a2d24489871905ca0cb25a4c2eb0e761c5a414c0b505111dd63818097012a15fc32183550b32209441388290ee21dcc3ba885b10e21ffc389871908fe1cec17286b912261bbc14f8330956f0d542cc8ab708fd2d1e286850f00a52d1635b819116862abc2cd4b438d7602d40c882a705151fb643387ec96830d042018374967f19ec0e485c6967b0aec14a4a8d872e2a3259cc4cd09b6273259ac40f06e92cce33d86b09663025404c891f124e13242bc4b2d8cee24ba58cc05700b2026433486b2962f0a9c01e80ee94cb29944d785ef12d929962ea85d712c114a62948a64962710dc21586b08e6719fc3994b0d8cfa11343584b09871a1712574c2bd052d2b9e26284a495a7180c2e34acf84d60ca2566cafd05192b2e53c86e8958f12bc5784ac58a821cba555c1bd05311fae42687ea951b19e42e24899916a190c45648919562216a446cab1090d21f63bd8805092520260d882988f6f032c14b479f90be20223cec87910091dde5448822875b0eb4458431b81962b4c45e8b3306350eb655088ac86370eb456988bd0dc62aac065888310fa0c6c44a877715e61bbc39b88a90e5e1cb42ab8555010e19fc34188b90bb222c23bbcad11122007c00e801b10b6218443187710eea1ddc3e287b70f3e0a3407782e502aa0a5c14e82bb036222340ec81df048e17cc546832c86370eb456988bd1556032c00f801d0036226439d88c10dae224436a889d15e21fec40087710eee1e743e580ef06360a3244cc6e301c2007c00e86ed10b61dc43e287fb15e22274454889911220a3417586d511812b0e37185850bb22afe1bf85b29133220c43e8019052e0a7415a81b1111a011c56585f30bee17b42e788b9113222b42698a9588aa2a4a546c75111710eb64508ad3117a2aac0658a8d05560eb444a8a950e6e2c4a54ac021003e007455f86b90d761b8414588b10f8a1f2c3b8877710b620043788483113a2a545734abf9586008400f801d0f8a1fec14586c7052e120c15d829d113a22340d88a9515950eb6155801d00362b1c59a8abf01de1cdc0aa88a90aa20eb45678ac511612b1e010801f003a1ae435d828b0f961ddc400848315d12afe155801f003a006c59a86ed01de216c0aa877111521f141d6828d0e8a0bac4604a8d819622445468b30952b17842fb8a94951b2b4c45e82af1142224455580cb0042007400d8b09151a03bc0aa88a90aa22ab41d6889d159e22c45628ac70de21ae424187fb0ee21fa455f8b2d0be22b342534acf8dc2)) (q (ReplayFast.packedGroup 6 0x1ba437584b3055a2ed23bdc85910b61dec3b8882f10da16cc389837f174d2ed648b861b12152b5e381893294cf24fc04b8095065e0cb414f82bf057a0b9449d8907096e2bcc499885b0e062b5a163cbad127e212448f865d0a82141439b8baf12761b8c39d87391226249c49b85190aca248c233870514ce0b1c3bd8805101e13c408482bd120e12dc24a80cb169701dc02b82e3053a060410342c7853e1b8c04c809710b221ac163890f169618e435985cf0dde24cc2598ba78c86245c307892a858f0a7c37182c9058e241c48584b70dde17dc5d38916976719dc497858512652ec6301860f125e15f44954baf8d9e19725d6c8490cba01e403a85230a5a158a5d5ca210c9a28aa549ca93122d2ea6544886a974f026404985cf0bda0f5c1b6892a974b030c0834ba38cda2e862c285b2973f1c943484305860a0b6a5cec09501260a7c157890701ae13140824ae781ae2b9a5cdcae3125d2e660c88a848cbb016402a865d0aa2156429c4b97832216725cac6010d612e4e1c7892e972302d4145483390be20ca5c7c191050e2abc5434b8d81ae0af40824b89897a02d45ab86ee96a70254049829f0556241c5a6c0d7020929b625e82af0dd9197602c80550cba2d32533c097012a0cba32ec65d124d1fee372845f06fe0d542498a6708fd197648d891f0a0a025404985650ace29b45a98b891276244c2578b8b0cba216c3b887fb16e602a407f8907016a1b5c487465d95e61cec32e893e97170254049829f055e0414483465d8dc6026404b86ef15e6173c39f89370d621acc33b865d125e174c4954b89924e2e0c04b809500b201542a5853d05fe0cb25c3c097012a0a7c1974b838ace249a5a9c05900aa1b2c5a6c53f0a9614f2536c9270196246c48f845f0a82141404c8097012a024c2b38b53121e2e0c49d86e3095e12545368805015202d43bd89070ff22164083847f053e0d1c37785cf07ae2d325c1c05900aa152c365853c96a72e0c5a986d112752d4e065891f08be1b8c2578495100a1dec3fc885908fe0d1c48f84af16fa004c068890716a6245c1aa8b858db624aa5a9c91f0dc602640498079118e0f5c1e785cf073e2d4c3774b7d812a024c03a88c716fa037a5c1c0cb123e02a4368893b095e29b622f86e314d92e063ce885896ff081c1714b7d856e041a5bdc2530d212de622f847e96ef1d243974b6b857e2daa5bac66b0e552dce22f848095972b2c2cd4b7194f2166a5b7c1cb0b992db60e585c88fbb0fa428147798ef21f72514ca29104d2dae04b80950e9a0cba5b4c6e10ba61ba25b2c097012607140f94b618e062d821a9c3530b312d8e2a5857696c31cec5aec6430e292d3e231846514a919162bf864506ae1662577c8c51106022405680b314a92b862bf863b0bca1662545c3a301d520e60ac80b101d11da643487688f0b1e1403948258ab21cd23e2c097012a2d3a3b9c0b515dd1c96335872c8e471b843774233895624cc11986cb0dae1b4c49d890f12562d8c48982a50e4a1c8c49786e10ba61bbc42c885b0ef61dc441788250f8a1dcc48547c58ba61b842bf8099012e01d402a8191150a18e431d89370e861abc393866b0b6a06c416e872f053a029c27a81188ee712ac11986d7121e1b2c49d8b6312260a94369892b0e4624bc2e986e10dde216c3b8882510b21dec41789330afe026404b80930ee616d42d981b110721d0c3e281f50d66061431c8a84907312ac1198b6312261c94391892f0dae243c365893b054a1b4c49585d30dc21bbc42c877b105e24cc2bf87730b6a06c442d8771104a20e436a8097012601e403b89370d0a18ec39687350b361d140c281f315162a040fe82da95171c1c4918559058213923e2c61b0e86245c5b5872e8ee719ac336872d0e8624da391c6cb12761b4c49587230b9e179449b8099012e1d0c545472392661b4c495857f0daa246c36b890f0d9624ec04c80970f8a1b8c48f8ae10e46216c3b888250ee51c8e36b890f0d9624ec1528099012a1bc439b8b69124e1c8c2a8857695c315fc04b8093030a064448581c503ea18143058937122e18ec39f876714f22d823e2c2a5126615fc04b80930dde216c3b888250f8a06140c8890b038a07d4302860b126e245c31d87668f8b15fc04c80970ee7166c31c863b126e2d943a186b28e4b1dcc49782330d9624ec36b890f0da624ac36a891b16c6244c15282e509561c843928b5d16d2216c3b887c515c221643bd882f126615fc04c809700f201dc397872d0cd61a142da85b30d6606c45b589170c36242c0c8828d016a0a5414e80fb120d2dae1bf891f109315444934773895608cc365893b0dae243c5b189130e421c94369892b16ba2da442e87731092216c3b88825126615fc36a891b012e024c396866b0cee24dc31d873f0d221d9c2cd8253122e0614485860b038a07d2570c6bb0dc21b8c1448287125e247c05a8191120e242c06b8ae096d30a9404c80970de21bbc39f86e1126e24bc33b86ae96c708cc17f8b628f071e0c0294b5d8132025c2e785e516b92d8e5b1823296cf15042bb4b658b9e180c3028917121606445434b63812e02543a3832c846708cc4934a2b945621725b0c6f10dd20a9415486e11226242c4978b5b838a2cf25acc45f016a12025a9c60b0562242a3b3c5eb0df30d542cc4233927e12ac49986f90e6e) (ReplayFast.packedGroup 6 0x7b419382f905fa032241ac4ab11be246c44f80dd01b6021c00b8391137a153c250480585760a540e0829711be246c40289b901ba021c41a87370abe1cba41ac8051372237c48d82bb052a070414b80dd010e07144e086e103622c4c4d285df10692c4e40289b911be246c15d829503820a5c06e8087113e06f406d8017072207144e08bef0b9e286c2e9826b137e0d841a2875116252fbe15d8295038a270446f88051372246c0e0829701ba021c37081b1106b1ba4430884d106a157c600480585760a540e0829711be246c4028737161b1cb4397843d02a6021a402c2bb052a07144e086e103620a5c0658805134a177c1bf8bef0dd215044308735109a19ac41a85b8900b0aec14a81c503820a5c46f891b100a173c50d875104d60cbc586814b010d201615d8295038a270437081bd038206c414b80cb0dd2218442c884d10f220d44028bff029e0b7417182fb040d2ffe46f891b010e2ffc600c7350cd616d42c289c297ff15042ad849517fb119c4dd4bfb8ec211543584bf98d222fde38a866595b2211a32fc6610cbd198e33180650cc92fd60e2829497e717a45bd4bf183960a725f7c5df06fe1ba45c0849897db090410345378d6a1b043768a77050d14d629b853500cd2fae298853300cd2fa6192829497cf1b842e986eb154e16da5f2c0d3052d2f8e2068456956f15f455b485190a21b225f0c67f0e592f7e130867f0d612f660c88bd917312f7647f808697b715f42bf89fe8f1f219c3c74bd9955e0a1a5ebc34107d11dde2d987770b31210e433884297ab0b3c197485d8dca21725e9c7370e5d2f4638186430e252f3e12986968ef70264049837906fe1dea598c5d10b310156163805500b21b2c367853f013202543a582330af12cae3898b2b08fd1ff642f87fc904f217c41347758eea24ec59882c714c52f36129832096631dd449d82c7179a1d2c5984bcd8eea24ec02a80590d9e14fa5cbc57d0bae2e5a3bac775123d2e4e2618a3c96cb1d0c3974775924e1dd449b82c715671d3c39747758eb62d943ba48498db6243a3bac75b1566246c42484ab00aa0164282893f0a7e15bc26384cb122e241c2f88b93121e1b6c495877512652e4e2f8873905562f32463c57d0c9a1be2424c2c70a0a21245c9893f0e72128c06b8907118e24bc3708bcf123612f45a94bcf8eb62d9628c892696a72d9437448c7858e128c06b890701b612845c9893f0e72212444388c70a0a0e3c1ca8917002e12fc5a98bcd8de22d9642d886f10da1f744994b53853e2d4c158890f121606745b24bc586aa24aa5d7c0a705b92e4e3ad8ab38a3a249a424c5f11726245a3adc2c70132025402a805910921d6c29c8ab30a791d6e3ad852d124d2e762d98b7d8cd61cd242ec4930b661d9653a880a8eb721241638099012a015402c853b0af22efc16380991092025402a80590a7615e43b2875b123e2e745a3475b975e24ac424805500b214ec1638099012a15e43b2875b126e179449f87370a0a248c382864d0e2621c442f885d053e024c5e086e9096e241c08380c3121e0a945a3475b8ec21d6c489893b054a2e745be4765858e0264424809500aa016429d8579175e24ac5e2874b0eca24ea5e4c64312652f1616380991092025402a80590a7615e439b8923127e1c145d7892b0a0a2f2448f8bc10e962f1449d4bc9858e0264424809500aa016429d85790e6e248c49f8705175e24ac28286cf0dba1284251893b121e2f24370892f0e9e1d4c06b838f126e244c4838917178f290425f8bc697972bfc3784bc98e6e1bac5d5885b126e21bc3b0886d177a244a5e3cadb0de12f165d58b54978712fc3784bc18dc62efe3a5893a975f015402c8baf0db214f25dec2eb0e2d2eee2338b5e9727026404985cf0bb22e4c1ea4bb98e821caa425c84d10952ede2f884b9176b1ba4448847e975f212404a8099058e2acc4934b7d96fa243a559c7450af120064008ab305112eb631d8b8b8afe166a3c9c79300e52a4e2e78a92945728ac3744b8386fe125a596c5f10fba2b6c3744b19819603f2549c6b10bbe2cb2534cb8712252126424856f058e1cba424c05500b2122429c482f8e8e1cba3eec7030c7a1c4a3bdc3cf122d1dc6534862e8cbb004c08b87dc858f0b1c5d7893a8acb081c16d42c7909201d4463882f12260b1c2b28ad101be029c5224565858e20bc489865d012a024c06182c9020e159449342c7921e249c41789130a0a2eb449f82c70ef6216c3b8886d0cba025c04a85190ace248c196870505ca1c5a3bdc849123e1dec49b82c70cba2a4c14f8b830f892a4e371809901262bcc51086eb095612cc49585cf152520be424891f0dc61dec49b82c70cba2c64436877110b62e2c48782a515e628844174b8b9716152c4934b8b963221b43b8885b175a24fc424891f0dc61dec49b82c70cba141402c8055124614ec382856516fa2bcc5d5882f8dd612cc49585cf105e245a5bec2af1716241c06880c316f92c665d6893f0ef624dc163850516321c4c5d3c63d12652c665d68a6795ae24fa3bdcb83058e2eb4424891f0cba141453389130ef61b3c49d477b927e026404b86e30e5a19ac33b8bb3125e24cc381877b0d662c6431c871310da1dc442d882f122e12cc2ef86e8905f0264049836d07ae12ac26c8af3055e241a3bdc7030dc6173c3bd85cf0dc6))) (q (q (ReplayFast.packedGroup 6 0x124a640c42d08b531ee63d84fa98ff28242bf89fa98fb00f41d74c7b82a214023c4c7890f4931e60e685cc814b04a405280c498ef17f458d4c758b0616041ff8a5498e7243c005800f001a207a638c2bd186d20662be85d70b39145628a876f103131be514871488d7026c23584948637007400d831b01d531b61b685ac98d7035c0814187830e2952634c465015e1202633c427092531961ab878498c7180c58d4c61816602b43c1834d0ed1317e23184650ed11e0605b80af0f061e1c52c8781036601040ef4c5d81ae316e267838f09490e5e0e5839718993166045808f03c5315e1aa85ef08fe1b0c5434231846208d40ed433986721f8262ac465015e2d5a1a6c463069a11fa629c45f0929314605b8288989f05341964c4d801e002c01b4c4b807a0782624c03d0765311e0c8859e988b10d45eb4b5796ae1bb223ac28b0d8611d42ce4c4388c6119452c410181ae0402237c46f0ed9310649688f10f0930fe2628c3d81ae128a61dc1b5036628ba61cc253063930de06b82968373078c0f08173037130d63f6878290fb21f442c4c33937a12b44d54c3186fe2172617c3670689248e491800f001600343eb400386b6000c3f34c2d86ae11fa615c467092930a661482ad054a2572614c95f055225da611c55f0ac2003a602c42f08720f52601c95f0bd2267a1e1c3c307921ab25ecc15102312d76120824303052cb60e485cc9483180c2e2445d885e1172481c439073d23fe382870313c123ee336862c91ef2f6c321859891e7211440888ef8afe166246fc8df140e190c4fc48eb82a6037a473c369079d236e46d89f08a4f149c4f648e38bd217cc4fd404b8126012a46fc63d0c9a27da46dc9cd096e253a46bc0db052d234e01c80370b99230e0bf88c2919f17cc37186ea91970a840c882869187085c0d348a7831e2a12443c739165922062eb8bd88ff712b43fd48798e7a2902437c70316b9005e45d801690bf228c42f4857913e215a42ac89710a9214e461885290a322ac428484f917e213a422c8b71089208644d8820903f224c40f48179116205a40ac8b3102920464578810901f223c40747d7914e1f5a043c887010d00ce011803290d3009c60148678472308a025c0230095011e01180468093008c02440418116010201fc08b007d010e0458042808300ac020403f805600fa021c02b0085021e4408086801f003c043400d801a021a005c00b010d005e47d801690bf238c00b485791be005a42ac8d7002d214e481801690a323ac00b484f91fe005a422c8f7002d208646d8016903f234c00b48179196005a40ac8f3002d20464778016901f233c00b47d791ce005a03ec07d002d01ee03d8016807300e400b4037806e005a019c033002d01fe03f8016806b00d400b40538fae014a001c7d7000501ce40f80728fe3207c3f84789908a1e223b7c8450edd1db642b876c8f53215c3d4478190ae1e02406c869102d1fbe43487ee8fa7219c3e947ab90ce1eaa364c85f0d911f8643788508fbf21bc408479590f21e523e1c879101d02863ef80a0867b208419e4799904220523cbc82110191b2642986c88f2b213c364478d90aa1b2219ec7e1067909d63e1827481431e6405040738f2e01ca3c4c79500e5014e3c680528f0f1e1c029476f8f12014a001c76f00051db63b68002971f17bc5c747778afa1dda55bc5d5156d2a463728a90918f176c4634bab8e722eaa5c4c2ab17112f9e2be8be690730a8c41c4ac38cda2b0a16ac2d518092f9615e8be49733175c5cc4c278ea21cca3e2c29f0f892a0e01c8a8284af023c12b415d811a05720adc08d02b5287e3a28a1e84ab023c12a4199803e06620cac01f0329065e00f8196836f00bc0db41b9805e06e21adc02106b50d660108358888b024422240418036010201fc01b007d111e04884468087006c02140b9803a02e253fc70314fd300e10b8c029847025c6114be381322f8a590c03916412cd60148b3488bb026422e439f80720e7a1ccc03907310e7601c839c873700e41cd437380520dca025c0330095115e04c845688b7026422d445981321162062c0250189031e01280c684db025c1364169812a05a20b7c09502dd011e0198046809300cc024416b812a05aa06fc03501bd0dbe014836e84df025c13741af804e06ba0b6c09502d9073e01b81ce86eb00a41ba437180520dc21bbc02906ed06b601381ac8353009c0d441ab804e06aa0d3c027034d2c4e04a8b1297af100c5eb4b4180522d02612c4c90941308e10a826e984304dc29f8c1f80ca0c4a60ec0450209306e1cb85cc98331aac21886b2909b01141ea483f909a20fa436c86d0dd9305e02281068f8f217c3e3483b90de20ea60ac201048921b6436885a9827054416e478f8f1e01ca608c21b040d303e2aa873097430dfc5d04c0d81620bcc144478b80a6207c3c54c0b8e06302631e871497ef2fdc34747698ed2000a3f2c8570fc9301e17282da980b18742708700980705fc0d64c0183020b6a436c86f10da1c525ffc4510ae52fbe30e84cd0e012c4e0a4812702d52c3655386e8900b0d1c22083ce8193246c46f82bb052e0a540e080c9100a271a41ac61d0e0120163a68b0c81930aec14a81bd03820a5c46f891b113e1b9c40284ab106a26e450a84b3096e26944a480d1008a2f940b38017020e021c1c2844b07aa) (ReplayFast.packedGroup 6 0x36742d68d470c1e203c44d8a3f16920ffc289850911561f5c5858817016a321c665828d0d8e35841a484829617035c2658b0a9ae7001400380090da635cc4294d9d800a001c00486d310a61b6c40f8639147e1c0c45b4d818db2227c0048007000a1b346c0884e9b37002400380050d9a213c37086d9113e1bac3768a6d0bc212ac445888f0582342a6cac6d9113e002400380050d9a213c36988530db6207c01480270bf216b431c88b70e06364c6ca8897054a28fc4388aff1b2e3666546885e9b2f12bc5794a8d8cee171c0e68a8d14e6021a6cac75115c5364e39b8ae29b231cdc0048007000a1cfc42a88ab105e317c2ab85510e5a090c6c7c295053a0af406f416982d215e26c6c4db1155362e07c80df099205aa6c4c74d052a1cb46c3c243039d361612982eb17f1360e3a68d0c9b0312e441088ab0c1e35226bfc1cf053935f638187169af70a5414e80d705ad2c663a8872c89c7227c44d80250046228c27384e308be0dfc0b38b19092d35e615d86111a2935de0048007000a35d6336884482f312ac0048007000a228c42884b71a9e222a0b9c17902e60a1a6b9c703108935c63268d6f86aa1d9c36184829adb1f744224b6782aa2d9a6b5c2e50012001c0028d6990de211268cc7031931317e2aa8d1882c300240038005097a12bc445885f02c21544688872a884f221443f80190b6e16d42138a2d0ed60d5c40c859903120ffc62f847f01ce12126b3c5090e0a1c5a6b2c4610a1212020c6c2e7031a0a1a050c0af014133ce07f8cf30945358e30285c69a4f1a04693416189960094011816101aa03fa3ecc7d915b22ef26b0c88510fe00640c3c18d030d31461748c509abf1d3c3954c75910a21fc00c8b790b3e31d42ce4d1f8052008c30d8d1e9abb00a4012848e9ab700a401284c1091d356639d82eb1971355e3a2872e9aab09041714d538e7a193438d4d4389be350a597c75d0c2e1c0255ac1910bde2ad23f1cb2f0e291f4630c8d148f1722bc0048007000a22dc32188f286b3141438b40418fc61df402080b506b10bde0908005000e00244298317110a21fc00c821305ee1f443c583fd0b3a160c2c08a590daa02bc44f4d518cae311c1fd8712821b02740864c8b85e2322a6a7c2cf198135363768d4b9702125a6a4c0290046115426383d69a8f00a401386110b591f3e05a84bd110a00645c48483024a0fec17b876f0f9d35160028009000e1b5442b4d4385a6330601280231981350626f8cc09a7f108c69ec33507bd0bd63b787cf05e934ee02180ea9a731e5442c4d378012001c00288509a6b08f41364d138196035c68943f587ea0fdc5bc4d339a620c7c08f811d16e534c6092812116e534be0048007000a34b62bf88449a57097c1224d298a961cba693c683010d34960e0829a9a47064c17382868b272b642c98712969f1b0c442887f0032144428984730b32167432c8189169d348623e828a8b272ac43f0859308fd345601180271a29347e22a83d696e317b40c88b710dd53476396872f1a3719fc33e8d198aae021a68bcd0b10bd345613581fa9a2732dc4514d118cfe19f40434d0989fa1f5a327c191110a21fc00c864f1a122a1a687c5810b062962686c05d0046009c0fb81fb047609ba55ac355150e0a2c3618ab4972f002400380050c02186440a8b97101d342e012802318d534262c0858314a9341e2888a549a0b0dfc51bc585146d340e0838103029605b2640c3d319020f5a680c74d10a933fe3a6872e99fb193400b4cfb86ae0d3c52a4cf98f2a21aa67bc4350a0133d6012802302be034c07e4cf3829a05b25afc6e516bd28de3368a369717064c5c54cf180c6018433447658dca125c3b285b699df185c1eb4a2f87020e0c517480188be12c405a8801090533b61718219062533ae16e821905c533a63478aa50dd5339e12985f30d29339617582a10322338a3fbc7150e260bbc17683f70fed338e41387c70b36338636282868f1b1e342cc4cdf924e0034005885099bb13f42818137080a019a529c18b14a5336e0d8829499b30bc432c871499af160c13887e099ab0ae414a4cd38abe33463408734999f1d4c588437b88d20dec24b4ccd838a0b0c0fb4ccb815609cc1444cc985d60a8c3e38827051a0a1c05880ab0d8a09c42cd859d0cae19641a58a54998f01141e94a5d8b0a2972662c5ed0dd5330e006800f006933060b38106997f12fc25a89d6997b024404583b3122932ee23084f0997312f405a87bb14ef29dc1444cb7895e314a65ac5e512d532ce36786cd137d04060b38100996321ac3e184ee82030af40804caf82ce15d2414c2a3105132b61dc833f06e132ae2f48bad83222eb255acab5090532a62a9854f18991e36537878c994f212c3474ca5805600bc476819103bd328e048808f0d29328604a80990eea15da64fcc59032224a264ec167057a0caa0aec13902b90b1e64e809501320b1c2bd4b8d82ce132c5c64c9d812a02642bc4c9b806200b424b4c998b0a1f823fbc44500a61fda52dca5b0f05193e1ab864f188d325e2bf863b0b313256283847e8f4b1e940ae4c9385520a844d04c91898e28f2647c5f30dd532362d986c30925322e32a87148b1316240d985b499130d04201837087570dfc1d547898f12056a643c2a710512cbe5978288849f093c32a8690990b19643b54c8388be)) (q (ReplayFast.packedGroup 6 0x367c42785cf0de2218453a8bf5102a0a54370805f115e15f40048007000a06c46bacd750b69367e4558d878e96317e39682950e5e090c62f4a8d91d61cba30cc6cf00be22bc003800500121b7440f889702d6213c45586191ab61414296851910a61f5c3828b4910e22bfc3788b690b9e17944598a8d117518660048005000e213c02f88af0dba207c44b816b11462bcc42d8ad91b0e00240038005109e22ac30c829711d6355a6a3c16b00be22bc3788b690bda351c45946198c32135c4554d8790a60bac6b44d4f81f20a5a30cc007000a002436e881f08e2225c0b5805b004a008c0838d0b020635740a588a30a0a05b45798d450a32216c42987d715b2186269bc8530fae18663828b4882d70024003800502d6215c367884f0dba207c30c82a5112d18660028009000e05ac42b86cf109e1b7440f82a9111e0aac44588ab09ae353a0b5c61910e21e7c57f8d9f117e05ac14f8009000e00146d28d87111d05ae0038005001218644388aff1b3e22fc368881f0f3e205c151816b10a930962688d0a8c3318644038007000a002414f8d37117e1b4440f8c25112e0a84151888f1116361e66688151b4e33d430e882099eb017c45785d50afa0a5c14a80cb01ae06c4451845f06fe1d92612c619100e0a7c69b88bf0e9a0a5c065816b19ea035c6d188a282d70a7c14a82970e9a001c00280090da2207c02d8817054e223c0e08da703da0cbc0a580df02d6021c2af8c2508761cc230cc007000a002414f8d37117e1b4440f861910aa1d3414b8d87102e0a9c4478da902a61cba6c3c29f000e0024002861910aa0a543a68cf51b521cb4693c0071a4e361a6d4c29f000e0024002861910aa0a543a681c10e5e1cb421e80868c33001c0028009053e1b4440f82a10546223c44586191b061c0426f88aa9b4f00240028007053e2fd440a82970196369c4518d830dca2b146294d838e92360a6d3c29f052a070414b8007000a0024368881f01ae037440b80870546157c67f88549b4b0a7c14b80cb000e001400486d1103e0a841538855111633d406b88a30e9a368e5628c530dca22cc693872c8c33017c4578009000a001c66688150afa2c1c2e786190c3a005c44d83550b32368631d8844999b008c0138609199934de69b8d9f80be22bc5b488b3053e0024003800517ea0a5c40785ed05621ba444586e301ae217a69bcd37115535b63708bf5116534de42c879d053e00940048007000a009c69b88b31ada2fd440782a918b9365622f84969adb0a7c44b82ad1a8f2fd44474d3780be22bc14f80250012001c00280271a6e225c15288930dae0a4c42982e51ad134de37086e708e20a7c0128009000e00140138359102e0aac62ec89309c70be4149435980462e3466084dd09c5017e0048007000a1b6c36986cd103e214c4278d47002e1ce46ca835900be0a7c15282a905560a5c42a888f1116035c0e28179102a176469b86e880bf002400380050d9a213c36988531a8e005c39c86d9113e017c25c84bd095e2084445885f18ba20545128d3795b634da02fc00700120014366884f0da6214c6a380170e723654376885b15b2017a69bc009000e0014366884f0da6214c6a380170e72017e6b686d9113e001400380090da6214c282850911561f5c2a5805e9a130a3413881d1032d0d6614a829f053a36540048007000a1b3442786d310a6351c00b87390db2227c36d881f1a6e2054512885b15622b6468480d7102e02d425e8d650fae156439788ab0ea6225c1758d590d820d6402fc7350012017c27d843707d134260048007000a1b3442786d310a6351c00b8739052a0a7c69b8815144a21643ce88611096216c558829d0196365436c889f0052008c451845f095e3534629837906fe150441087350cd6342406f82bd01f60b0444b83cf101e11046734d098012001c00286cd109e1b6444f84af0da6214c36d881f01a6053c40b80b516b235942828d089a6f0a5414f829d019636540048007000a1b3442786d310a6351c00b87390db2227c36d8d9f1146117c2578d971a9a21641bc879d0b92173462985ff1a4e1504069872f1a6e1d4c16b4d958012001c00286cd109e1b8437188b310be36546cfc29d01ba349c6cec5cd093e1cd26cac0050012001c366884f0dc6217c37088b319a607340438d818ac235e606e87351ac3170c2544d479a8e228c0048007000a1b3442786d9113e12bc6b08d95102a1b846bc86ed10b21e7422f80270052216c56c8d81112e36742d6860f11362d7c2a08d9b8e6a1a7c3974d8191561d8468e4d798e6e34744554d479ac2351c39b8d73962222aa6b0c009000e0014366884f0db6207c15282a910aa35e44474d479b02002400380050d9a213c6ca88150dc21b6444f86d310a61b6c40f80231a8e1bb442a885b156222ac5c68d61102e1f5c05a8d649ac3002400380051a8e21546bc880f0d9a213c6ca88150dc2360437688631606216c56c8d730db2227c36988530db6207c014802300be009c3b08b8d0a92205c05a8d610b5a352431c889b0e262c5c282815509f615dc22783e89ac31b6444f8007000a002436d881f00462e3440b80b51af2203c6c08d950c1e226c01e80eb019612a41cd80851afd351e6b98d81001200140038d95102a1b6444f86cd109e1b4c42986db103e00a401382eb1b36216c5588ad9161e) (ReplayFast.packedGroup 6 0xfe01f8297052a017416a872d0e5e054c69342d58ea622aa02ec29700ba00141fc88bf0c3a360c16a8bef15190fe602f88af00120014003803f17ea205402e83f9002e17442be8295036235b46a3886114ea35dc2da43f98c3634521acc153052d0176455842d113e0024003800507f2213c0b5805d0b9e1bc427288a30dc621643ce803f004a008c3db835902ce22cc07e8d130a821f4441788528fa3001c0028009007e226c42785cf0fa2202402f8bf5193a1d84313480980be22bc0b586f110b62ac41aa845f0906001c0028009103e02bc5bc812315b22c1c172820d17ea1964407819118e91f46012802709c51ede216889f00be22bc44d83550012001c00283f9109e05ac02e85cf0de2216c55884e51146117c241803f004a009c40b80b518b9139601f8ccf115510b60b5805d0b9e0024003800507f2213c378885b15b200fc27287b7052e127414a805f08591ede00380050012017c36a8853052a1edc38287d70ab210b23dbc005000e002436a88531aba141402f88af0e261d5e321884489cb00fc27288ab0c9f135c66044e5800a0fe402e805f007e0a5414b88eb085b1cbc39a87510b7e187a1fcc05d007e05ac455805f115e001c00280090da2207c44d8d430ebe205c367889f06aa02d41fc882b105a2aec3e6848709061414363846108be0a2c3eb885f03221524264888f094215c4666842d07350fe60048005000e350c40b86d1103e1b3c44f80b500be22bc1aa85cf172e005c043888f199a205446383a38d96214a043c191156a1b14543405d913600fc02f88af0012001c0028087117e1b4440f83a3101e17bc02e875d0e021b3c44f83551156350c2648817114602d422f84830ffe29bc272405d807e0e8c02e83f911660a5c14a81cd04da1d3402d80050e020cbc0a58d8a87f3001c2d78d888747017c45780230012001c0028027199a1f440fd8815002e091c2ea874d0d961b3c429889f0c9a231c5838847173d021e44d803f02d6017c45780230012001c00280270bd61bc44308a75010e223c6b681f7038a34540d88815002e15f46ba4087807e00940138c5d11360fe40b5805f115e17ac378886115d6216c583803f03221394043864f0b35021e02f88af0322226c2f58009000e001431c88b70c86214c3ab83a311660a5c14a81b1039a076c1238c19065e052c04343a380be22bc66d85eb17ce0e8c0ef464f80be34bc4574619898a342a272c05f115e06440048007000a34b42ce444d90fe0064139827114b10fe60048007000a017c45785eb002e05ac378885b160e0fe442b86dd1b4a207a1fcc16b00be22bc2f586f110b62b645588b07004a00240038005004e0d541fc8c4711261b5c149885305ca08321fcc05f115e0d540048007000a193432888530dae207c0c88a870d86120c05780b70c9d00fe0b5805f115e00940048007000a009c30c889f1b3e213c1fc80170bca1bc442d8b0715b200fc44d87b711260a4c36b82e510a61934106403f912e002400380051b3e213c01f83f9002e3434407816b00be22bc2f286f110c2212c42c879d0c32227c22688a30dc6117c2728009000e001400b825300be22bc2f2802900462022226c009000e001400b825300be22bc2f2802900461134404c3d10882368434b444d80be22bc0048007000a0de41c78815052a06c45f343f9807e00940048007000a009c1fc8293103e113442f87b71042352445547b7807e002400380051b3e213c30c889f112e05ac02f88af0046009c2f583550de2216c5838ab1161e296c44781f7038a20542be8767150e062c0c98781016a33d4445444d87f2001c0028009004e0094149881f007e367c427805f115e186444f889702d6008c22f8d9710b621645838ab1161e1e74226889b0bd6296c44781f7038a20541bf8808889b186444f8009000e00146cf884f02d6365c42c879d08be1b8c01f844d09cb0de43db8496889b00240038005109e1b8c248889f0052009401183d107a6115422684e51a9e03f40698d13010e15045b0c67f0e692026371816b00be22bc24b8be7019620221d5c05f115e110422a889b06aa0eaa1fcc3f90e860a5c396872f02a63442354c44f0d511c3632188b687f30014003800910a6367c427805f115e351c42d8ad91ad500fe0048007000a367c427805f115e225c0b58025004e173c378885b15b200fc44982930dae0b94429837d96c221121a6c6b50d7e1c345da420d8ece1af438a403f82d6002400380051b3e213c2e786f110c21fac575885b161e2ac4583805f115e186444f889710fe00646d188bb041a223c30d8605113620541aa857d0b322a1c108818b0f0202bc05a80b706fa0fe41ff834d076629643be803e86fb221443f80190ed61e0c3bf8a59007e0df41d74781961e2ac4442887f0032120c24386c718860ffc6288782841b173c02f88af110a21fc0048007003200140c88a5b1042180c40a8b9910320d5c1a7818d04e609c452c876d00820a3417382e90f0d010602f88af069e0d5c0c8888510fe006405a80410f0208340f1418d80be22bc0c8888510fe0064145818d016a1e0252dc05f115e0644442887f00320d545438c57188e1b0c36285830b020ffc2418c51031a296a6d1c16b0012001c0028d9f109e173c378885b160e017c4578da3101e36965d688449b4705ac0048007000a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c02d88570d9e213c5b4885b15b21b7440f82d71a8a135c4298d5d0e0a14145de405b80be22bc0048007000a203c2eb82d5112e00fc0b5805d00b629bc43086f1117e0ae4162881f102e02d4404405d80be22bc2eb82d5112e00fc0b58009000e00143d98aeb10c21bc445f82b9058a207c40b80b509c9016e02f88af05ee228c23386e50012001c002880f0bae0b5444b857d007e05ac02e881700b606440c488930572213c5b4885b10c221644318865156229d43ce8b030ef22a440c680e317ce16d40ea805f115e175c442887f003202b45178249046e0784072832081c7017c4578189031e221443f8019036a074c516878f084e02cc63085070ed5016e0048005000e017440b805f115e0bdc45184670dca203c2eb82d5112e15f42d7803f02d6221443f801910322a1c1a7882101c622fc15c84db103e016c05a844108aa139400b88071062211c1298a91031a076c34a8c3b0b62075e066849681c7017c4578009000e00144078819069e0d5c2eb857d00ba205c17b88a308ce1b9416a8897007e05ac442887f00321b9c5b482d710b6218442c8ab114ea1e74548818d03ae16d412680e304622dcc516850b0ed5075e17b88a30dca017c4578b6910b21e740c684670012001c002880f0bae15f44308a751522216c558888510fe006461d80ad03ab359436b8852831b033c0c640e3815a02cc0ef81db01c6075c0c6c54518a5017602f88af05ee228c3728009000e001440785d705aa225c2be803f02d60b1415b884f103e2da45b8819110b620645438b0f0319010617b88a30dca017c4578009000e001440785d705aa225c2be803f02d61a2c44f805d058a0adc427881f16d22dc40c8885b10c22c1c58784e515d62064543804080bb0bdc451845f00be22bc27586e50012001c002880f0bae0b5444b857d007e05ac40b87e90572213c5b4885b10c221645838ab115d61fac53a879d15220cf40ea85b50cd60f8406780cd07e601740c48a8503be076c31c80e3048e094c0eb8b731176144c1d586af0eaa214a1f9c66b0ce622ec2a58d5e87c3017c4578009000e001440785d7007e1fa415c884f16d22184275881703aa0bdc45186e50afa29d42da866b10b21e741f08c52849b09340c781da83af017c457888510fe0064126824903ae319463a43e18a821cd20eac33d05ee228c22f805f115e00240038005101e175c2be8b6910c229d442c879d152221943bc886316062bac42d8ab1160e1b9416a889702d606d40d9805d18a60f840ab814701da075419043e1836a06cc02e845f00be22bc2eb888510fe00645168a2f101a02b45b98483084e03a41ab81d302b2145c6428a8480bb221443f801900b90cf617b88a308be017c4578009000e001440785d70afa2da44308a7510b21e74548885b160e218c372816b110a21fc00c849717ce16cc06780cd036a30ec516834f067a1fbc2cc83f30c520f82213c05f115e117c241834f0dca175c2be888510fe006407580ef019e03340ac8c3b03be07840c78249084d1fa60048005000e205c17b88a3101e0b5444b803f02d6017c457881f05ae02d427287e914b6208426d88c694b7175c1bf835518f9231e0b582d5112e00240038005101e207c40b80b509ca211c3f4803f05ae0bdc451805f115e175c2d788c7002e094c02d84410d2a1a5c335864d10a6152c5dc405b80b600a4011800907ae0f3c37f839f1206020c0b448c78052008c1d58cee9013017c45781910bae15f401480230012001c00286cb0dfa214c175828d0f9229bc5cc8a870c9a208445d87d188aa33ba345c5191aba135426b86dd05ad0636272804187fa0d3c020844d0319139602f88af03222c1c5878b9910320a34145821307f30ba434542f785ee00240038005101e16bc2ac84e50e5e1cd43358d11002e0fe445547b797da0b6a1fcc2d5112e017c4578009000e00143a58745109e214c5b4864d10c2212c5f942f7800a002400387d70b5e00fc0b5805b09ca04641fc82f711260ae436b884f10a61b843828afd10d90bde0048007000a203c02f88af05ee2abc5cc43f9800a016c2d784e50232002400387d700be22bc40785d7007e05ac1fc881f05ee1f2c5878abb10b61bc445f82c50d9e205c44f80b51aca0e8a1fcc0050012001c02f88af0dae0fe217bc009000e0014407803f02d6017c457827703220bdc16286cf102e227c05a8acc8d17017c457888500320ff41a7844d0f050bde16a85af000e35ec0e7823f05c50b5602f88af0afa00fc0b58009000e001415f82b30576213c40f880f0dc22dc416a82f710bd1396003808101ba35fa216c0dd05390bde02f88af0012001c00282f70ab210b217bc05f115e0024003800505ee0fe63ab885285ef016c002882f17b22be216ac05f115e00240038005007e0afc42786e10afa0acc40f816b0576203c5b8819116d2216c583881907fa21643ce886114ea2bac58785d3057a205c442801909220fe43eb82d50d8214dc382828b0426048417b878287f3017c4578009000e00141fc855d085b20bc39788530ea233f21fcc009000e0014407805f115e15f406f829d0362349c2da81db0e5a1a2c3a888ba85ab017c457857d08ce335c3f0827305aa125406783f885ab150416a872e87f316bc442887f000e006424a8493019628bc14e822b039d017606780cd145d) (ReplayFast.packedGroup 6 0xb14427816b0bda1bc442d8ad9160e0104459802711762b8c3a1885305d61c340584027800a0024003805f115e00fc00c888b056e207c160880f058a213c0b585ed0de2216c5838da48033009c44986d70031016e3a1872c8033016c0b58009000e001401f802711260ae4427805f115e0ad440785ed0de221643ce88611096216c56c8b070566225c02088b3110a21fc01480230032214c12482ef0dba227c0b982d510420cf43878b4f0a2222ac3b58783116e1e2c3fa857f069e0bdc2cd8bcf031222ec52c860308aa35241e888a306f21b8c0eb433d82e6009c44982490dba227c00280070012214c01f82b3112e0bbc02d816b0572213c02f88af056a203c2f686f110b62b645588b07110a21fc00c87130d7a1afc2cd8599090206241ab834f015a295217bc05f115e221400c84470fee107c5f942d582e6009c44982490dba227c00280070012214c01f82b3112e0bbc02d816b0572213c02f88af056a203c2f686f110c21fac42d8ad915622c1c442887f00321d9c1aa8d6f0d7a160c2c08c49015a1c4c1fb8a5482e70014003800902e6214a124c005000e0024429816b007e009c44982b9109e017c45782b5101e17b4378885b15b20acc1be889680b705ac0048007000a00fc01388930572213c02f88af056a203c2f686f110b62b6458382b3112e063c02d88530cb20bb4058c7150d7a166a02dc0270dae224a013c009000e0014013885700b602c443882d50492225a16ac05f115e064c01f816b0012001c00282bf109e1b5442981d399b20bc429b40b1807e05ac02f88af0012001c0028aff0162215415f82bb109e203c2f686f081632bfc3e3805f115e016c0c980050012001c013885701c205ac0e982e710a60a1c35d86ed0d9622fa02dc0050012001c013885701c2016c058424d829e037a124c0050012001c013885701c2016e0e9805a83ab1a6c2bb41d380be22bc0048007000a0bac0e988711ad1074e01f8041116609dc18b81d302d60024003800515fe075445d86cf109e0b5c57986051b31075657f8041116605ac02f88af0012001c00281d5117e333440781df8bd233920eac5e50de1038e3028b24816305ac0048007000a00fc42a82bf109e017c45782bb101e17b4378885b161e0644013885701c60a2c05880ab0012001c002885500b605ac0048007000a00fc15f884f00be22bc15d880f0bda1bc442d8ad9160e0644442887f0032074c2cd86bd0b0616046a88a5483a70014004800702e7017c3ab88ae81c705ac0048007000a00fc42a82bf109e017c45782bb101e17b4378885b160e064401388570d8a166c3ab80070012001402dc6d510a5009e02f88af007e05ac0048007000a02d40138855057e0aec427880f0bda0644378885b160e2ac45878b4305160a3436286c70b36120410987110f9d009e05a805f115e09dc0708041116600fc0b58029004600240038005062e009c02e87c9161e29bc42d805b101e0b5c0e980871156208426d860707ae11540b98016804f0c5c05a805f115e09dc070803f02d600240038005004e07440c882d701c6200c3e6828d05d60e8a071c16b008222cc05a8027062e00fc13b80e103a20b5c0e980e30905021e2f783551572021a0e9c05f115e06440048007000a1b1c22f828b10be1f240728a6f156a226a071c05f115e009c18b803f04ee03840e882d70012001c00283551042363405a805f115e05ac0138191008222cc18b803f04ee03840e882d706ae0d3c0048005000e0d54410860701c60a2c3e48a6f0052008c1eb817311761154455417380be22bc0048007000a17a46d240e58c0e00a4011838f099a0f4a071c8850012001c00c80050d8e113424087830a260e8a013c041116600fc0b58009000e001444782c3109e016c42d88631606009a02dc009000e001401f82c3109e010445981c502d6017c45786f11b2e173c2f285eb10be22ec410838f152d009e44780b500be22bc01480230012001c0028ab1161e05cc1458c510316009c1ab8355069e2084072860b10be0e3c1e984c71155009e5588b07038a017c4578029004600240038005004e120c3c086c308be16643b3885f0b9e1794410838f03ea0f4445d86a10b9501060028009000e00fc02082b5103e0b5444b82c3109e1b84160881700b6227c02f88af02d607445b4885b1562218c5818b0f016a01740b98d5901c6217c00280070012214c455818d8aa2355a0b9c0b500be22bc44280190d8e120c1ab8355069e11343be87830086056407740e380be22bc0b582d5112e001c0028009007e010415a881f0586213c5b4885b161e0b0440b805b113e02d402e88650ef2218c58188590f3a218453a8ab1160e174c0e8857d110a21fc00c845f1522120c1ab8355069e038c0c580e505d234cc41c815919960c8c0678769045e28b2072c88510fe00643c1876b14b21dfc0668d3a81c7017c457805d150a0a341fc828a80bb0b9c0c9828c80b722ac02f88af0012001c002803f00820b0c4278b6910b21e744308a7510b62c3c56c86e10ba60ad440f82c1102e074416a88970afa05ac442887f0032016c6ad8d5d1146134c44d837f17ce16cc11a86d510a60bac6658173036e1eb43d8876908d20dec5488b5f028a01ca02dc009000e001428285190a5a34da020c8ab05aa225c01f805f115e002400380050082)) (q (ReplayFast.packedGroup 6 0x242a214c42918cd1eb63b48a668f031da449f8ad716aa08445e089070f021d4c3a5891314da24ea3c0c211120e12c43b4893f10b62ac456c8b590e26243c3268b84899319342f28a2a8423247c108893b0e961322108c907042224ac3c082af12261d4c2944781923e154425e85290f021cdc3ba891f013202542b984c7122e17ac378885b160e2ac456c8737097a1da449f874f0ea624dc489864d1ae21d9c38a87130b02160c176851115dd1e0639b8775123e1da449f8099012a01dc03a80790d6a1af438286ed1246216c2a4874f160e15cc49b84c70c9a1d9c48b42118ed224fc56b8775123e026404a87ad122e241c3c085290f621cdc3b4893f0ea6244c42484bd0dda216c5878ad915622314044888305d61c045a48a3f06a2144c10847b18e6e12f43b4893f00ee01d403c86bb0e9e1d4c49b89130db617c463986f1016a0bac53b47ad898e1e2e2a885728f03241c15588488efb1074214868e8ed31d14386475f8be21ba23abc5ff14451c6e12983228e1b08cc1634701855632e405a8b3a8df30a740f882968d431ba434dca790b391a2e37084b3161a2b0a32fc11705c1193e321859a8c5301dc03a80790a12249c2a589228a6b193429a85988c3318f459545e7906616ca2d8c5e7082514de08b85008a6b29bc4398712899313241634529923e15446504517812e024c272c1c5058207e225dc2eb0fc506a631c86ac824f049c0948a44824f1b6c03082b305260a5416d82dd0302049c0d481e5064d129e13586aa88df18ec316446d86020c0c033446995121e746464211869211f41468289042205d41398a54889b12c45ac444784a61cfc4678aa50d21109e39e8bf8884b12d461844138c761be2208c413026e019a1fcc46d08dd0fce22a84d30ae10d4e32b835287c31d1c1d5c6830e590e8e25c8d6e872f11543b0857a86fb288453c8ae086f733dc27e40c58266031219ec72f11d60a7217bc2510f09074e0c981d2800b001466e42d5800a32a2137c00519850926002839684630014626407d800a01f203dc00500f500d6002803480ff001403f4037800a00da01cc0050071075e00288d2836b001429a418f800a197a0bcc00517d505ae002852880cf00140334161813202545b140e988220dc2072cca710c102c610f826e80bf1934542404185d61c6a01fc357069e294a014c497084a1252012c1b5046216d2011c49516ce03a200cc18f03122952004c005006e00d414e40078e6e1cb2002c019004600240038005004a213c6c888bb0e6e22ac5b28d1b0e59009e4488482804b1b2c011c0190012001c0028853007e225c39d88bf1156008c26a84db113e009444d4023800e0014004801910a600fc44b873b117e008c44d81d7004b002400380050032214c01f88970e7622fc02082c3101e0ae440f82c5102e0a7c013802500be22bc22f80b5010d008e00c8005000e0024429803f112e22ac39d88bf0e7a22ec01480230fa100fe0048007000a02c400b803f117e0afc02040b19156006439b8d1c808322ac00c873718bd009e0048007000a217c01388aa807f00640048007000a1ce46c88852804b006439b8009000e00142558025111600fc427804110be342c15e88970e761cfc42988bb115605846a240418012001c002803f109e006425788571a8a214c39d804110a900fe012888b0956006439b8009000e001416286cf0e021b2c44f885302d622ac4108cc10c2e225c39e8016804b006439b8009000e0014012889f096235cc42f402780321cdc5884025816200140038009004e214c4558019096e1cec42f8ccf10a900660048007000a006401f8893004a0ae415b884f102e12f436e8856804b00fc4498019095600940118009000e001436886dd109e227c25e84af111631ac42f403f803212ac0048007000a00fc14f80e5117e05e444586cf113e05ac41088ab1982225c150888f1a3e1874686417982f2228c07288bf0012001c00284b103af1b3c42b417981ca22fc14f84ab0012001c00286cf184a227c40b816b054e0a8c41088ab111e21543af883481cb0a7c2558025004600240038005054a0aa41558855111e222c6358178807f00642558029004a008c0048007000a00fc072884f097212f42578821111622ac42f80d701fe075c459838f094e15b41e741d780be22bc0048007000a03944278019007e12f444584ab095e217c68582c1101e17b40c8802311562e3444b86e10dd6216c58384e508f62062072c03f003212ac0048007000a22ac072888f058605ac4108d1f0c3a34340b9c74d0e0103960728d8682d712ac0048007000a12ec2568d171115039601f80190012001c00282c5057e205c44b84bb096202d4410885f01ca202440a403f8012001c0028857007e02c636788be807f001400380090032215c01388530956357445585190fae1c14282805f115e00fc389887115fe209c0b5888f0162005c5d58a250dc622cc42f8551187e2e4c40b84bf113505ae0c885ed0b361adc37540b1915612ac0048007000a347c44d84b3097e217c44582c10c3100fe00280070012006442b803f108901064558009000e0014367884f096e222c15e864e804f12ac0138d5c807f12ac6ae805f115e002400380050c86214c013c52d115500660028009000e017c457803f0032222c15b881f0582203c0c882bd112e) (ReplayFast.packedGroup 6 0x1adc1aa8b8f1002095c4ac42f78052002c007800d03ad021e014829f0dca1ae436686cf0d960ae437b82c30dfa1bec16289fd139228144c6897512b6011c2588b43016a1f2c0438abb136e120c1a383d3058f00a4397872d1506170c0a9829c84eb25cc0e28a0284af0b1416089650dc625ca117c00d046100a6014892682c30acc14a40b381ae0adc14c409b81520a4a04cc1bd0529025e18f8323045e095a04acafd0511024e15780b303121afc5ab40898cee2b4a03cc57d0b6901de1568cc480eb0d0c1cd40298e1a2efc13a8769127e025417b80990052246c044891709a615cc2a0870d012e024c03b807500f21d3c3a981610a9624dc489892301361c14233831906f20b1c1eb85cf0dd6216c42c8ad90f3a124c24d84b70196241c07f80c318e621e436c892a858f1c343a9891301361d3c49b80291236022448b8275012e0b1a18cc70d0ea6244c04d874f126e0264014891b0112245c2698275012e024c1e782c7868e0db4495837d126509d63718160846713b4316409b8052246c04a8093053e0abc1528907121e135c5d240898e1a2efc119809b0e1a1d3c044893682c300a448d891f0982026a044c0970ed224fc3868bc10be212cc374885b161e2b6458381610052246c044807700ea220c03c86dd0db231cc49582a505d621e46a981d30d7a1b0438283530512048c28a4161968e1c3204bc2f70052246c3b4893f0132025403b807500f21cdc16384ab09aa1304269893b123e245c39d86e30e72244c49b8b87012e1bbc42c879d02c215dc491854108ce09d217bc029123614643ad427596be2e6a04bc099012e2a4a108c45f1769062617780fd8a261c5a02cc51106a211fa02bc24b05ed00a63b4893f012a00a428280990c5208cc2b940558caa0944348402980aa00a41088bc108be03f43a5893b0e9e24dc39b8769127e06241a3805704ea24bc2ec805884eb09d448585170c1617fc5e2891684eb17cc5a940578052084402a8bc101fa1d2c49d874f126e1da449f84dd00ae245a108c91f0996026a0c4c0fd00aa1d2c49d874f126e1cdc014845f17822ed42e785d90be624bc28b890a81fb01543a5893b095612bc04d405980b21ba204dc099012a247c3ba878a80b321643ce885b15621b8404a8093095e1dec5b984970152032c07f405580521da449f82c70a5212ac26f84dd1276245c371818900aa24dc02bc887126501563b48099012e015c02c8055013624bc33b85f90cd21aba04dc055031200a416384dd122e14a4255809b01f906263b4893f0132025428286290aed03f604b80990d5e18e422f8ab70b4224aa04dc029058e137448b852906fe01542e784df12761b8c22f84ab01320254049866b176621742d98541106220dc53a857715621e5c4308505092e1c8c24080cb053e02a407e40558a5200a416384df12761b8c26e891708be12ac3b4893f0132025c04a86b30d6218e43358677176624bc499837f0bbe1c0c42e85b30a8220c441b8a750aee2ac441d8d190f2e2184282875b08fe18bc31684970e4612042758351069205ec21083df01361f143f88274805311c43b4893f012e084424880290e6e0b1c02a893b09ce1ce439d89371226062449786030cee2fea0c4c90700521da449f805512761cdc39d8913170e1ce449b82110dc611c4163849109ce12c403b807500f20c642e7860f1762186c377892b1216216c5e48b0715622a142cc88a703120d3c1ab8aef1aca2dcc491850502c10c6601487370e5e1da449f802900aa24ec39c8937012e1cdc108873b122624cc38180990d6618e4371845f120e12c404a807700ea01e42a0854b0c52248c19682e50e3221c4435879f0f86125465d80cb02122d2a02ac0290e6e0b1c1088769127e026404a805509b615dc48b85410c521cdc5b589130e7a24dc18c892f0ff61b3449543198132025c33b8b94805308444838769127e026404a807700ea01e4014841d0d6a1b8c49d80550aee05842a08629124610a43fc87fd0f8621c418c4429896210a220ec029120e0844258841d0d2624ec5368a6915e51a4e014821108be241c2588769127e026404a807700ea01e402a857702c2150431489230e0a1a4c403849501961a5443887fd08511a565b58913177a2bb4487469389622ac4214cb590da2243a20ec029158a216c014872f0fbe2b643b4893f00ee01d403c854b0c52248c382831999762c8c6b3404383020b8a014cbbf120e2d441088769127e241c2588af310b21e7437387ad00ea01dc03c87810a12248c28885130a0a2f0422f849108e2026404a808911061d4c48986950052032c3a7854b126e15cc3e884e70ed61dfc02187d710b21e7401480cb0852218442582eb0e22243c34987b1083a124a021c3a10962094c485804306321f5e5d3886c86330c642588af310c62c0c07780b515aa243a34ac2110ed224fc48384b115e61d4c48988650ef2218c58188590f3a218442586e70f5a01d403b80790f02142449185110a2614145e0845f092211c404c80950112220c3a7854b126e15cc27383a10fa21dac3bf8695019e055c24a80ed028e2f3402147d185da1954436469580ea01dc03c89230a96231404487f5103a28b422285470496124c1bc8b7d19ce1a5448585cf0bb2288c49747cf816a0a323e4c35b0eda027c24147b18706106c4978ce7162a))) (q (q (ReplayFast.packedGroup 6 0x15d62ba857908161162236c02908d9075634c81d4893b12ac455899b093a274457986e3055e1ba44a985f1135e13744f5449d895622ac4cd86870dce1c24459849d115d22ce25584c7099626bc4a985f1055e1bc224ec8b30d0e1b9c38485610aa212743b188bb8e5a1e0414e48b3895622ac45984cb13d522de332868e9167157c25588ab13361a1c373870912a60abc37885f1135e131c457c7630e5d22ae3708a42914f27c439c89ee91471ce439d899e913f0b6c1208734913700a4295852f00cd225e06d829c9127067c5ae488f810202141cc888b8026037a443c6830e6922160ef898b0dc625f40e2829d19a6037463986831b39220e2fc85c68f17186c3c544ef85da094418e414182ce15e2086c4f309de0504086472b8cfa1caa440c61b0d6521fe134833090af2244377485590961a42424c1fd0c5d20360e685c683bf077c406874b0e5d20363688980899b133440641df8da22604368827503be25f241ac17d1a5606ba40ec22305b5077e0ef874b0e59077e21e8541103a1b3c368897b08be1b2c4c685570a9620d4639897f131209043828509130e1f7443587c303be13c241ac43d0aae19fc639481d8da21b2c4c68bd30aae001c21e878118e619fc4c4873d12ee205e15f8294901b28f4020480999f21c4a020c0410e691f46030853e80831b2c25084a30e5e01043e8834308661d3436880dd100609041f4806300ca0c4c16d4041884a1284366880911be0102404c4a108660d0c1f648038052002c13740418ff61b4421287370e9a1f4436787ef008221c41bc880280831c4c382897f00822652401c833010e27bc4f5857d0ba22e72400c57d16611fee36689e88fdf26f428489da8fd30eec1df84148fa300a425186f30e9a1b3c36686cb0da21f34200850309f6053c053850518421fa41eb838b070e1f4413747e98e9a1cdc1bc8425010e1b3c36686d113d227bc4f5864d0ba21fa44de85d10afa0d5416c85348fd325e44c7804110e220cc5d189b0884b1b2c21289f28faf10141f447d1806610ae10282da8803100428184fb025a102c29f44018856100422d47cd9682140c27d812d081e14fa0b7c1c1052904be0b6816f025e011408147c582660c4a3bfc2c305c606040e7476982a61e0237ec38b0941109613a874b0e5a1cbc33585550aae1e0421246fb80520034007800b10a5109601485410d9e1b2c4e489d908be281436689fd0afa0a5414e82c30dfa1bec1628975008e256c47585d7084a004c4db839f07a60f54204837484eb1d2c5884087810e09d43b4877f0f6315544e6477f810e09d43b4872f0e9627323b4c55f0e5e1cd437a843b094109d604386cb04ea1da43a589f30da21b3413a80870ed21d2c3a687490dee0a543bf87350e6e0a5c0a9822f0382237c4c086bb0d9e1b343d88c370f8a257c4a2899f133226442e88b448f8b25a435a8a3f10e2209c3668b9919660bac35d86b5147e21c441387c71732321c4a847b1939e264c4ea896505d6193415088808f5b01140fd477f8ed21bd437b874b0e521dfc3c082948f1701140fc4781848608ba3bfc9cd0ef7037425147698d9e1b3436586d10e5a1cbc3b489cf137227644be877f04861e041178153052e0b0c16289650ef6252a117c029045d1e0632189d28eff00a4368876912fa1b2c4ec86cf13721b344e7872f0e5a0a5414e82c3058a054c4b2833d1296175c0058b450cfe237a3b4c72f0ed21dd23bdc5d716891dd601485611846003400580088ed31cbc2ac872d0482090c17182db02562f64053829c84eb021c4e8827506332c444f541df82120b8a043c6b50d9a1b443728087063226144fa87690e5a1cd43a687490dee266c5008295052e21e4326815310e208c40e081df12d91da6372831904ea1cbc3b48a010cfe08c42ab89ea8ed31b94043831904ea1cbc33586cd13ea1b444c286b50c9a27ac2ab823104860a5416182bf12da266c2f486928eb70aac65c405f8ba2017a323c647171504a6014812900cd1c3639c87d08e0312f438046958c9a109a30cc7030c31132639c84c88033007c00c46938e7a3612345c6e31a9900fe00f803e8c5300c451745b1805e30ea234c6e508d114a62ef868a8a2f0aa45b844df9162310202ac73d00a911be2bf846e89b7176c68244d58afe16c2214c4af16e510763718cb686db0aec6924075886601d218cc6e5063210f413a872e86331b9439682758e9627aa118c029001a002c0078814810f1b9404382750d96281401486cb0da2263436789c90d9a27f414b829517ea07340e5897506321a0433b82311416283c069863b0bd22d144ad431980521cb439a86f302a6171421c8230858f2c2417b42758dc6021c3728a0314220b1c36b898b052a09d4649841c849b029c12642c780520f843a3882f052e0a54396815303961a0411840878dc61b9424880871406284436986d50dae27ec4e3898b058e26d418c82e506da09d412b842185ba0a740a78baf01bd0db636989fb0daa271c4da86d713160a7c35b81910bde2a1c5378861143e0db2163c29f058e107637186d30dae262c3728a0306da1d144f8436d93f6064435d86b50e5a19ac33b8a09141a238c5d68823105a29843e68a81050e0c7e0fe8c06858f00a437186e5140625cc13a860b0b92171c54182c7053a1c840a782dc86330a7c37184910d76) (ReplayFast.packedGroup 6 0x23140098b05123e12742b08ad4923f0e6c2af8a8c918b1b8404a838b135e12e437189d108e21b9c35d86b5123e158450f881509520cfc251842d052e23140f382bb03e2254c274899b016a0634502873b05d61f8c1448639161e16b442d89f50bd61bc250fc1bd0859247e3708095123e1b8c370809513a2287c584c1c10539287e007839114c10e2e3708095143e0e2c48fc815037a0a721c5c6e30dc202544e88b050716158448f84a28717002c1c58ad4960b070444b4a1f8dc61b844e88387094a247e26389ea812b071414e86e3012a2b940e2860b123e2c1434188550cee27544e9860502a6034c4a580b5167a264c25d89d90e5e1b8c50f44bb8d761ad425d4b05838a025430585c6897718f425d40d981b20a7248fc681123d2b9630581c5071e2db43d840958dc6025439b86050e5a0714576829c8c0b1cdc3028ae313a9181639b81c50e721cfc4ec8993139a20bc572872d0aae299a04ac1c50dc61aec57789a70972181414e814f01a6252c05a8af30129181657786e3134e12e40e281d10d760a7414a8a6704ae252c06f80b50026029c302809593aa17c4378885b161e0252302c6050b960e6457ec4390e692bd6069829a95e719dc6b14aef95ae071421689330d06173414e849f110d0e561ca803895db03745334ad7838a1ec256ac49d0abe002a3d8c42d053a225c53387b100692b3625e84b9128d21262ff85c88f630e542e6449d81b612a2180c6790cf6200a063c6e1093a031c06e8ad1053a0c046c0899a8603127406380dd052e0ad414f829d03622b442b08081060209dc37086e70d6a21245e987b1159a1cbc39a87630cd6288c5568953116224b44b681cf140227042f9825302e212f4378885b10c22b644258aeb0312093c34881db0ca619340cc8ad38f521e1a566c5611af228123d8c0dd052e0ad414e85610e6a1ec4511c56101ba3582424c49d018e158406e8297056a0a7404087350cee073c1488c00818f127437180c713b2288c0a88af4818f127437186e113a22ad4180884913262b4415980d902960a5417c80c6958719dc3a88730818f0cac193875104da018410e82930dba031a424c6e3093a1b844e88ab512ca212439a8ab98aae2732424c73b0dc61b844e886b70d6a19ac33b89d313aa17cc31e825317f21a4417288471076212416d4ab5856a2fd2499c1cb001a1a0460d4855801e002c006885e893b127456886e10dc60a7442a893313d607341178681000d24ce39b893313a2266c540c18d0e762812499c1cd045e1a046074855893a0a5c15a829f053a2b441808a8110aa0734499822e90ab1b84371895313a2266c4b68551155a06344e08a05097a22cc39a8a010cd617cc12986f113fe218431e88549503127414e86e10dc62a044f581cd045e157c4e64a81893a0a5c15a829d15a22a040e68cd1045d2a0637387b10e5e1cd43b1867d0f011ec639a8243039e0604182449d8dc22a044f587b101b6154424e8735152f19fc33e826e8ccb30244ff449d8dc22a0450087b10cca27fc0c68a050e7213044e084c7135e1b6c66789f5093a29e426a46658f622a5c3328aaf8aa21bf2332c6e1150228043d88551100606345418a0512da1ce42f98ab51336094c39a866b13fe18f455786650d212ade3c08734956b0acc3a982950f021cc2557c6b50e2a0b9444f4a978dc22a04500830112a61ec435b89af0be21b6c4fa8a97100606345418a0512da1ce432682b11786216c58387670dba270254bc55115271284546c43b0e692a0e15a816e95031ec45338d9d0f62036c0e68cd304dd29de158803d0de22c1407547b18dc21b8c4e88a670f62173c54189a70b8e073416347b186021b8c4a587b113260abc53b80df01461b844e88a670d6e1ad454689d90e762734549872d0db615a43a78567139e275429a864d068e1c4c2478a809527152c4e585090dba26e2546ca1f0e591ec653b86e30dc227441598a690f62200a541c5eb0db6273a540c9b910e212f45e54a778dc61b844e88a670e6929a60e6829494cf1a04341880294c324ac25443018dc21b8c15b8295052e30dc06980d113a207340e5822f0d021cd42ad8a6106020c0c08c8b7e94c30b6c16e811900c2081a136c23b04d904b609682dc94b717dc3774a53895e117c6a5890694872f84396867d100528be25e87ba861b1424279430b861a0c2c03348cf8dc216144674a2d8b9a171c2fe839885fb0bf417d806694570c24183806694471cbc50fc745139925166038714927f1d3c396493b852a1cd414e82c111d524de2bf886f0c861dc2499c55519a124be396872f048210f40054411882225ac2f089f48823174c2f6896c805300a420840058052001216ac02905a909be014826e849300a4124400d80520032005c0290015003e014800e925700a461141b5805206d20c7c029031d05e6014817882d700a40b5492780522a0a023c029008d0126014804880cf00a4033492388be34e46cb491f871a172a48dc029045e002c007800d0072172a48bc57d0ba61662489c2c11699243e01485250a42019a485c73f054a2892483c4af0dd1234e2598b82919f34e4512464f8afe193a465c6bb1195231e55685510982036c06e8735094210ec401889f04820b8c0958118918b0b0461b48bf8546332a459c74f16211d7e014855b0aba2f7234cc4b90ebd)) (q (ReplayFast.packedGroup 6 0x1c4f84a8d97ae0d0403f4a8187720cfc1cc4a61814e037a371c6e313dd287e1e2840908ad25e653c88f692ef1cec4834953920e12e44d3493791be1c52499c9c9120e2762495c9b10972270a48fc3b9067e0dca465c99905d6260a462c9b7141628144ec8529141d229e46f88a713f922c61028182914f282c31d8a0e910b28644f847e393fa283c5708a0a804f009c37447d58b0a16d23c8c0070f22275a3e5c9c508be27523dac9c30b0a27023c8c0070dca280a3c4cbdb13ee16144fa46fd8afe1a82378c9d7139e275457089d28dc71cf44cb46e1939a26f4258894e8d73229c4f946b7947e265a14cc29f053119960a782e28c0b281428489de8b2f1d840a04479800e174c03c8aa70dd50e9e31e8703000e19b42c285d90b6618bc41d88308717001c15585df0ddd0dee00387390c9a2b2a0dfc25f065d04761bd8bd70a01039e0df884881b3068414940c78faa0c5203dc5ff0b8d00ee39f82ad1871001e371803b0716001c33b80d90e59001e371838b139a0e9c371807b071625944ea85f30076001c063897d0552238448e86bb0d6a11e439a855510aa08ac39687450ea627644c982eb04a6165c51f86930fc621c4439887715fe212c3bc86f1179e0c74191841f023a039c09d87888b2f18f44e944798aae1cd21d3c6e300f60e2c4b289d50be6031c4be86b50cd6274c23c872f074e1d143a989d91326127631e869288f31b8c1c5803b0d061a0442a815317e2104e0a882e31826086610c8206874f1b8c1c589cc800f1cdc00386810d06215455c872e871700ec143c287067b157c19e87290eea073414e87b1093e2cb219ec72d050e157c3418774850f0a1c24e87350b86225a143c735110e2bb45f8839514c200dc14e403b8dc200ec50086e313a222cc4f540ff85ae0a5a01dc6e10dc6274401d899b199e27aa01dc6e1018e261448f8a050e721ad4175803b10e2199201dc0c70dc2261448f8a0505d61ce403d896d0be600ec15486bb0f8e2bfc14488cb0de227d423c80fe80771b844f586e10076277c063898500f625b437189d10d761ad45858ccf12a6266c540818d140a0bac5de88710f8e232c64389f501ff1b644e0403b8dc21b8c4e889eb00760634502873b01fd00ee37089eb0dc6274401d818d140900ee37089eb0dc6274406389850d6a00ec42d8ad9177a03fe667899a80771b844f584eb018e261403d896d05521b8c4e886bb0d6a0a1c50085f30de212ac19e895301ae2c443a9899b05d62ef4129887110ee1ed43e3877905120c8c0548155053a03fc0d8803b03c10cf64c2896d05521bc425e88c713810a1e37086e3116627420e9c7510e5d0256171823f0539016e33f805a80f71b84371807b13a2287c0e986e30dc2025403d89c113a2031c4c28c3f12a60aac19e89af09860c6425180dd01b608c455b8815167a266c36a8a050e6a1cec17586e10d761ad433f89ff1402302443887c7050e06145ae433d83a61b8c370807b13a20e8419e808301ba0e6c254433d8dc201ec04a89c10742074c1c5839b0462070459e86d500f61b8437189d1012a270424e86e706790e2e370807b0dc6274404a89c107161304549438b8dc201ec4f5431989861bf20e9c6e100f602544e081d30daa28120e9c6e100f61b8c4e8838b1336074c495825783822cf20e9c6e100f61b8c4e88319018e261404a89c10716266c1d3825712a60aac0e980130d6a12a439a84a101ba2a5c2618a01135e17c45e1885b15b219921d3cccf0576095c00a82e5052a0b6c16e81c116260c9c132820687171b8403d86e313a2231418b807b0dc21b8c4e880951382074c00986e7143e0cf625487350e5e128406e84c1152e1d8a0e9c3330dc2025403d89c1125a23c445886e313a2031c4c286bb0d6e0e441c389af04ae254c15584bf0db21b544fa8a050bd60c645e1885b160e2b64587835303a630343c1838b0e6a0e9c4cd82eb19960cf414343a785762cf414b80dd0f010e2e24f8b0912550c6639b8318867b062c52c425781ae30fc1608d25125503ae1608af480f71b8c57781c5167a01ec4c940d98e9e273203dc09501d62bbc37189b90daa27640e28af313aa0cf430281d10d6a0a941758bf504ae252c1c585c9164a274c4938c0901b201ec438838915fe269c2f88bc287170a942e785ff0c16273c5e389a6867b071414e809501d62bbc37189b90daa27640e28af313aa181435a8b5b17ea264c14f833d16da1d5c2e685cf139e274c335838a867b004404a80eb15de07445fa825701be020c475829f0dc62d6c4c989b90daa071457989d5002a181437383990c162c9433589d3115e004437186b50db2273c2f2838b13b21d1419e438b8c760bac43c893710e207f43c88ce281d7031c44240958dc6031c04a897d0dc226145fa829f038a10b45ad897715ca25e425c86b715e6262439f85f115ae1bc4499885b0d062c1c59285ff1306104c4c34095812a0a7c5fa809505560a9437086e313a2266c6388952812b1b8404a89eb0dc2025437189d10716035c4a984bd0196287c48f8a05016a036c35d86b90d6a333c4cd873b05d60a243f187cb161e18e455d8b0310b612042418d6501d61bc428283470b2e277c2e783a713ea13ec4d785ad098e067c25083430069287e2a889ea923f1b8437189d1118b06344f5438b8dc61b8404a89d10716) (ReplayFast.packedGroup 6 0x32212ccad5142108a6064840f0376168c1ba41bb89ea33ac48740c983760d0411486cb019213ea0d5cd350e59032630b81bb068208a42808c7b0222096406487370dc61cb42ad8781001e0b2c1d581ab05a20a52064c25903760d04280811118f6185c11480c90ab615640078b630b460d1c2e785a706ba181c033891f0402301a2d3c62305ef1bcc1d5425b931e2672064c25903760d04280811118f6185c2a08229068e173c2ad85590e9a1cb400782cb075619ac11e85a70f121b3c0d5861d01920bdc5c382e513e6273422f89eb10ba0dfc4d68b6b136106ae2d380150356188c1ae825a85970be4165861e8d431a8447789868d4323bc623896e8c3f0b6c11c83288b4f169c1b2825b85fa096c0334617845206ec1a08c7b0ab6184c0074259970a08a60dd8341045213ea0f6c2bb03da2cf2114c1bb0682140408882290b4631ec19f855b001e0964201c68318f1096602d861f0c420d74033830704b21c9c3948372845306ec1a08c7b045209842ad854b001e2c8c50f8b44845306ec1a08c7b067e173c2ad8559001e168c1148b5306be187c5ac8626845306ec1a08501022215642a58c7b0ab6003c50f833f0cfe31e45a285a30a820d1c2e787910f12185c350818504520d744f98a150f2227a44f886e912f2100a114c06704020974114846d0dbd185e2d1867f06be0d8c312806704b208040e082448c0308ec114425b8402096a2dec4b91355100e50589b1138626744e98403170225da201c9c313fe274c49583b988be2d7a1b9c201173a08a20ddc3b90e6e1cbc0dd85bd188a14dc63d8b850ab6214400682050c260dcc16d43b983760ee427d85a30d9e2d021dcc1bb0d96100c6228c7b05ca06ec2de83b90ab6003430983738b4618043798b9f0d9e088c1b9861d035d184e3a48be08c031b3c54643b9988a14dc1a385cf108a207c03f88530e06156442f83b9002e180449b863d145223ca201c1bb0c26222452784028c27311429b8c7b170a156c428860d88560032300c845002e18f4381807d0b9e17ec30988150d0a203c336872d0d2634021dcc5cf0c1a185c30087491022208440a872d0c860dfc372866b0eed09862a586b883af30a437541bb974e168c08e81150772075c30d8c89148e003433f82050376098412241d78772047408a8ba70b46075c2de862507920f145aa855b1676016c0064b3b967604740888b430cfe081416d8b45062609740e38244968b19fc3a88b448773168c0eb86210c3e0f241dc8b05023a04545aa855b16c52ec62a58b42974f22246228537174d100e27d84fd080604440334bad822a0b8a0ebc11d022a045c0eb4ba9887210f42e641d796aa15642ad8a81174e003434181d6974f152c4284ba59162072400647718e0618f43b88c08973f1cbc396855b16ba1a12546c5fb0c0e0dca427c84f103e20444078a8d10892e760f48244968f2d1c4ba4b9b8ea61cba5cac703133628045c9c2eb18111c6e503899d0e3625ba2dec6dd0b792cd64cc8643133916f62de85a3166916f62de83c90b460dca5c5c54b1b3516f636885bc923f1e2445386e313d216645378b0710e6211c48f8975140a283c50589a30cda2fca48fc2d9126d16f62d18373123e180c36b85cf0b7a2d4a5b5c8f7145221ba48fc5a31716173c1a386d70a6e2e4c5ca88510f12247c5238b6b160a00343c8820505b60be459186a1030a2e5a350c9e9142a1a844f84b97801a071c4584b958b461b5c48f85cf160a2d4a5c9cb8b0a9613ea5a5c79113f626fc4e784af16952e3e438883314b922c6458800c96fb27b44f9870316f92e2e2d18b4089ff13fc06f46e38dc627ca5c3cc3313992e163a58d288b7b2c142de88249707034c4014ad593922b544ec4b7f92ca241c4b145498a9213ea4d3c29501e60a724a3c947197e12dc4d3411f823e0c8a14dc22f10060a6a5becc0913dd2dc631e869096db029c01a44ff82a6053c27f425b84b608a255cc9eb157e26aa3b9c9bd139a26043b9894e89632ae44eb89c70962256255ccab9137212dc4a44b6b8aba366a0f6c1ed064d2d9e0e3829c962727b452e89ea95a72e0462942f786520cb41678b12832b2b4c0ca4123804e048c5da41d785ee2cb40eb40a3814600d20cdc19b03e52d8e5a68a6183820a5414e82c114c12d6634181c30b992d5639a894b09f52d4e4538347168213ec2a586b9142a27c454986e910b62c1c4f488ef13d92d462a484a0929710dc5eb426f801609bc14e4947929612cc4a34b4f839a0a725a6c00b04de08bc14e4b4b8dd2009c42d845f160e273c4ec88f713a52d1e0c8898c968b098c3574b438ab615745534b3b8a961d3c2b88b318a322cd2546c1910df908465468211137e271c4e28ae11385084654686f104222b545048c9714192cae4538a8d0de216641084b259752136a591c9f313e22c3639d8996960b15642504af58e0618f4336869295ab117c56a4af38a3e019a577c9c908be2762572c9890fba261a56bca0b136e276450284db141d2ae625e84af129505063a9814091472ae44518a0d0e7a268256ac4af17692ae64d18a110e7e283a55bc973141a262c24e89a0954f003c66f4a978b9a1e22108c9bf042227ea546c82b14de2aec43086e9138e2de44eb488994e22a3427d4435801610d429b431b863622224c7c993131e266c26d899e9527))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28d214cc6e10ee508be1178298906b21a441a44478bd2111a50fc00719d1092e2e8824a92f3174450f46b58d6a25e2214c0070851180637286009267001c49941d7800e075a53bc703172529860408a608dfb001c37e4123800e048a25dc73d0975104e2fb8a76804f001c01342758102104a020c27500811dd62af87749247001c491470d800e1c32385c00715951c060038700869b1c2c1a6486d800e21b259dc00716ad2cc60038c549657001c5db4af3800e2ed2495c70312552afe3728ba0887f1b9421f4a5b8972296a529c00714a51a663728abe86f717941bd430d8e0a0c32277c73d09dd133613a84cc8993001c34c437d800e0df2232c0070991028623280a08a2f001c28b4ad5800e323a3adc0070eb52b360038baa9593001c5c44a93856e30da1dcc4ad07712a362ab8b9a951313045a84435886a29c2517c007145d06fe15d81be8e47174c391410189960402483c007120d29fe0038cc480ef001c03b4249839a0922536c00714d91eee00387ba8ddf001c37746ed800e1bb2375c0070dd51ba600386e89443001c51046958d2a265a4a3c6e7128d0fc61f88d3c8053089c01447ad859e1eb2531c08d011e0c8a2f1c735052e19fc33e8b828bb7298c2f185db12e1298e4d985dd12c128a62f1896a916f209c542449d932612744e94857916e1c4a214c4af10ae10a234ac73f13dd19ce0cf8a288497092c3398694949f274433689d487ff0e0c5d143fb87f60ffa523c2b701bd067e04180810d09060e0cf818291f7161447d45bd8b7a1c4a51ac29b01a61be21e5c265064d096612c8d9b0ab6157434f86d30d460f2a3f6c4050a05096612c8d9b0a9627c2137cb0715b220ec13745e78bce21c212cc2590ea21fb43974a318ea22f824a1c9c9095e276247bc92d1286245212cc2591b361fb62ad855d0d3f290c45d42598f12001c2e784eb0e861d3c523855904b21b7450a86e910b62c1c56c883b124a27b44f989e904df1c0c5e888f710de190c327802107f60b94092820f05b61e0c0fe87ed0c5e34fc31a4259948e15643a1874f0b9e096450a89ed13e6001c374885b15b21c0c51a89e884b3291c2ac855d0ab61d0c35180c90d3e1a943a785cf1462216c5838ad9149e186c4f689e913e615742ad886f0c9e2f4417281850a0a0b7416d84f9022210540338259040209ba527c62516c61be467582dd05c6200c4878313047e1404031893b00260fa2523c69f0e6928d632186b78d6e2602518c0070b9e1ba4442861b0dba075a514c55d0e61287e53a884b0ce601e41168690807f15f4542803f0b31269625e89bc83e7088c10f81f2931f0f8c1f2839e8127144c04949798d821afc3ad870f171111f623e859892ef2b040b380a492a7044416e488d84020b6a23acb07161e11d43f0438b871602d4446885a92870244045891d06fe0ec2495c6471452336204dc1850135247e3b08ac891e70b3c0b383308fe3045467587f08837106c2d943ff87fe1662469c031005e16da07ec2f301f922c61ab86570b31222617f872690bf14641f9485d8322193a429c83b15b22f4428f8a7e90472b344a484bf1349207e42d883b13da18b42c289ea903b034401a45878b0e16ca40ac2a90562250a2d8c1470b61204617e82dc89ff0a7414a82bd09fd0cee319862f067616141ef892d18691fc648784fc8eef0fa429b43cb8c1e18443bb86d90b4a1b6c06485cf1b36156c2ae87f1079600344588be1040a30043a882e30fa3044418943cb8ab615641ce855d101e0f2c3a88be1086a003c00443cb8a9615642a0831302220b8c103823f053a032c4f88791139a2c8c44283cb10b21e7462984990fa22702407c2db05ba081c08b84f9068a01f23f8c5590ab60e742ae8ceb022e13e41a28b9700111f464e6837f1355091633f826304890f261e48a468eef1b6436d87d107ce1fc43a88c210eed1fc65f0872b1b3613d42ae82e3001a081a395c55b0e551dde3bb82dc8fa32e2c1bb47bd8cfa1aba3bbc4f51b351cce1718245022a0032311c7f10f7916f628f862c8b4f13f427d811107ca019a28fc50507b213ea28ec11714e233ac16e8503121e0f9c09b84050a7d0016675800505b9146e51a807e887f117c46943e78a362bca0d3c81d034d0f2e3748b7f0dd6254c154897a87930f9c03f439187ce003a1bbc0650fa10dd62de89bc84b330041a0422984460c4a108c503022e080c1008039072208420d0c22305bd03260d082290e6a252c34088870192168c1088b310a0604545534211801e045428141a18452068453185a70b4603242078229034214741bb83c9195a14141a38b050f2228542e78d9b17a608420d0c5a70b4608a40d08b850f990686064840f0b4e168c1ba82290f9a32b430b851f1682140c1bb83cb0a0a0d1c2e78115087e18845cd88a70f121e4403388a304b22cac25886df08da068416682db05260854054873503e62d2c33581b10b32208c5378a8910e601e45e889fe887f10fc3a78733001d187e4d082eb13150d061a081ce85a31ae41684617962215bc58246018faa16e41bf89b08b4f122c064443f8cfa1cc4352843e85970bf416f422981920b2c0b5822909ea156c2ae8307001d0d0611f8600860f0c1c51842d1942a27c45498ad513de1ba442d8ad90fba27b2165c0c9081e0b2c2a5853f026e13d416e42cb8376) (ReplayFast.packedGroup 6 0x2a9c1348363168a00a40c7821b065218940f8824485bf005c07486cf04b208c45d8854b0ab619fc16f425d96d229e448b42318a9615742ad8aa7002e08c439b8be084631b542a585590a8203a436784eb04621b645088a0904ba27ea1b1c67f0ea2098c358425d936a280c2ea89d706fe161449c88850f2209bc403883109322a6c2db4231802e1b3c2ac854b110a15742ad854101d209743a88be10e5a08c442a88210cd60dfc2ef846910b21ba212ec39d188a047429b86d90dba044400b80e90d9e096436a85590a9622143c8855d0ab61a7c5b18b4d0e5228a41b1845704ba019a1b1c34706c6197c306884e873b1b642a585590d9e1b7400b80e904b21b542ad839d0aba1a7c5a687290e82115c334806104bb0974215474180ca197c35346698ab6019c33481110d5a14041f482e304721d02353c55b0aba1834407442b8d5a1bcc52443b390e22bfc3764201953e0eca00bc6d90d9e03a450b85590a96005c282852304c20b6410043e58d2a27c200bc6cf01d2005c2ad86850482285c2ac854b110a1b54453826113e21ba442d886115b229d44f68ad70e06251200bc6cf01d2285c3c485590a9622143968737002e0d1c36a88a713e21ba442d8861160e29d4378859913ea27e44d684db13ed005e39b86cf01d2285c2ac854b110a15742ad854107ca1d7c3a0823110aa002c410800d0dd20dfc422801710b219b423443e58d9e1b542a587630cc61564074845d0ab60e741f2842b05ba1a8e1718631864a08fc14a442b89f2045c20a807d05fa10aa1f2c34509f20f94408462793fa263428b897481d303a42ac87f08b831af43184373941e25d45bd89a28597070c2e34201910a229c4f886e910b62b6452d40e58c76039437440e98fe206ec2ae855b1466152c0748201154e1b545f0807d0ea2045c29b82dd07d21b7432f420181d22cb433b874115c61a9c35186a5040213e41a182e3047e1732100c0c9068a140420a85c10222305403340e98fe21b642ad8b2d0d9e189c1008a81019203a45ac8740840315742ad8b4d165a1b3c313855b0d06070c10083990b990806367854b0756080459686270d0611745ac83430a02044436a86630ec6105417e825f06e6019a100c90f0a42148c27a820105961d8a596cb2d0fe3221c39a86810fe22d325c4c85310b52e1622b86ac970728244fd864314212dfe2f585ed12c10b7e487852109ea080412e845716fe0b7a5a0c1c300f52cb62ae8b40963b28344fc8a07131225c42bf8516949719dc525492f849a0a723f6c55b0aba0a6e0b7829a8e83156c2ae800e8067002c00780328dff1c0c3368bf6872717a429a43778ab62c7217bc74d05c100de01b855d022a0b8467f8b850e820ae416e82e30fda060466a42b9822a2dda01bc041165a2e1417b80370026045c1bb8b3705ba156c4978b4d0e8229a415c877685ef2fc40e58a67052a171c37f872c806f010401b83930ab60bdc5a64037808200dc5a0c55b169a1a0c4064b2d80821d3467f83ab0ab62d32519c015001a0e643418b2c8f9b00343418b4087c71a0c03e83890b890e4e02085fb170a0ddc0208887154e0104340807f14662ee43e643778082221c008811714e2002c281868107c62ee41bb4037808200dc1c98887001d0e4e34083930b892dfe01486ac8eef197c610877696ef02042c34b5f967e00325abc4f907ca0b2a5a9c9d50f96124a2c3c58705c52d2e11e823b0b8d2d0e11f82410b8d197608b865d14e11fb661084fc8cbf018c60f437786ee14fc10381370cbd19763f6865c806f00dc01c85c894670e4c5194a57801e003452b4b418b8e07240c08bad12350b0e1618bf4965f17243c085c480832e1402047d1858605ba399c73305b60b8c10f87d095971bcc16d4ab99402281c555c5850c5d29de2ee8b7a8d2717743494985930a2e544ff46678cce1bca532c51b06c201fa514ca65135a28a44fa46f5849a0b8a2d3c88d00cd109e53882050402169c03e4087914e109c4fc4041810e15645bb855900821bd43974a5b8e2627ca3c2c8b511ea24c43c248ad915a23b4494878494af00e401a84a8902f07040fc47d78c86261a2fac9e913de26ac26a89ec8bb7176c500896d0bea26ba3bfc5030fae13f23aec223035d1bce11383128ce7035c5554087810e19cc3ae86130e560b845a64673810e1d34339872f0e5a156c3c08816884f27d44cc896b13fa27dc2ee82530e0619b4213466780c6018433340878da2021a2c3cceb040d100637283810b0d0f3631e89ec810f1b3404342e18aba1cba043c6cb1302109452b82e105b227a42ad87cd0802265c4e6808713d627bc2be85d110f21cd4438872f0cd610ec41986f50de60f3455c42e185b227a44f58a57132e27bc32685d110f221c4672896905860a5414b81c1100615741704405852e1dfc14e42e18102045427e8503080a30841bb82e107d200541034a578c261d243958b770aba2d32237c46f0c8a0f7a358c6b117c61aaa51ac2d309c22cba410c00b001e003441048698a0a0f9c2408c690412295a426c26503461eb241ac4dd08aa21323fbc0b70901024e39d8092871712e41c542cd95060b32117c803045d06b641a81ac888f0ab422347738e7a29da209c4bf08250c360038a5a8607118418640a184e60282093c303024d1b8604887f6812712f404942cd859a)) (q (ReplayFast.packedGroup 6 0xb7411c846d08a61ab401484070a6d0c1e2ac8017039a0a541658b4f056e19fc4478c78860b004c006811700b61ddc16e42cb801a005c02d86de802f003401b80168423300c4cc401793e215644e682cb002e08441828a010bc22a0c4b843058bb217cc541896c842315641658791002e003450a855d0ab6150410889c50f96241c42c879d092a032c18242118ab20b2c3c8800d142a0842182c8bb053a1d8c11f83048597005c341872d0dae1d8a00bc9f113de005c16582df8bb227aa165c559139a00342ac8a15002e1e44108c54101ca1ba40e4c8590f3a218453a841d01962a6458940e5801a26f2064c45f15c20d3c32289eb05b2149c548846f01ca1fcc22240178d061cb43b186d313e2005c2ae855b0192173c3e683e316862cda064c9ef001a15042ac8a150dd2001c3418017019221643ce885b160e273403e845f0c16070c24983790b950326374885b160e1a0c4e1897b137e32ac165896280fb27b44f48981195625a200bc55d0ab615642a0800d002e1a0c3c08791142a26044de89f1132e0a9414e89cd0dda032c5694017801a156450a85410e5a1d8c03e801713e2072410d89af0be2280203ec16b09ea0c1a00bc80d04221cb422e8017019201f420a84f914bd072637480e990b21e744f589bd13560ee44e6407d945603a200bc71d0e59003600b800d00fa152c3a7885e80fb01f45e9800d00fa1cdc2ad855d038f2f8455340ff88221baa03ec0ff121e01f41b1800c81ff01f427e800d05be03fa0ddc3430a0503fe03e8734818b136466340958c060962044cc290dd901f636e81bb0ab6157403e800b0026003436a8017022e14dc16e83e908a6101c5a2865e80fb1b742ae855b154e003433f8b190112005c1af807d001a19fc2ad86d5040a071c39940898aba156c55386d90376003433f8b19002e0224247855909b223ac04a8559002e022424784d911d615742ad86cf16c603fa044c089014a031416e40898daa03040448ced05b90226060855d0ab6003436a801709f202240e4807d0c1a08a45cb41c98d9e1b542ac83a709f207241a243a79412262c4fd8a111706187c501886f10e2209c5cc8a6112e507261bc87890d9e15643c886d50aba156c2758b63134e104461481b10dd6216c4308a750b6e24b42154089874e02240e4807c886717b44b8426190c21baa079c64d0afa179c389400d802e1b3c00687370daa098435c88a30a32134c56082fb09f615c42258bd7091e1b74052400d801a14642a58b55002e003428c854b09a613ec2478ac10dba02943678115173630fc079434388660d0c3bf4427833e1cd203fc2cf1839003636e800c8067109c16d400d80fe005c3678033121e1484291848909161cd4261800d0a3a1cbc3b182fd01d20b6c34282030a350036340845b0019130e08a8cea806701fc00b84fb09fa045439a843712961e0401980a5091e130c497403380fe13f408a873509f610dc3c0894b002e136427b400d910e249c0068033079d01fe36c807e88d30904396411d8b8218ca03fc6cf13e215742ad8aa70dba06ec03f8241166e1b3c03f8683142e1e2400b86d50aba156c2ac8469068e0d7c1b4811d00fa183417282fd09fe216c5b181d689ff229c5838ad90b321f8c0d689f713f21dcc4cc44698d9e01fc3418a170daa15742ad87810ab211a425588db09ef269c247446984820b6c171811109f21a0c3c4855d0ab61e0433580070ab213ac374885b10c229d4492842b0b660de41a2807d16ba13fc114442b93ea27fc1378a0480ff06ec03f42cb8c160b2a1deca0b0afe27f21d3c38906890e763108391808e0f4203fc55d0ab62d3436e839100fe0bf4074c9530b4d01fe396839100fe156400b806506d203a4280898f0d461a9a0d6c9871312302c4c640e9872201940d6801706d21cb4367807f0daa03a42ae855b09f2045c1ce8345172e01f21cec369082a110450b8789114e0de41de87e913d226044f58517073a0b6c172832502de2c7431386ff12dd0e7645381fd047e08e40fa8b1d0c4e0e9c4b743918d9e1b54108c7630e5901fe36a855d0ab6005c367872d0ec608441c883e905fa01fa1c8c76300ca06b45d2807d022e2cdc31882dc84230d7c1c485cd068a08fc5ab40e98daa198a03fc5370c1a01f203ac2b7052d005e00b8bd3002e03a403f851909f601d4544801700fe2e6c10842fb89ae32ba10dc5d90bbe26ca108c6dd0d9e005c03f8519158213ec08a80f38e6a10dc4a58781052a2d8c14e82d701e6135c247407f8d9e01fc4f841f18cfa1cd203fc1f10d9e086c291807f121e141400b80e905f6074c4f983910956128403a821105b50e4636c839080ff1b3c07480170436243c29081f103a6148c28e82fb110a1414462873505b6204444f8685040613dc21d807f185e0e4650b88a70dd2216c56c87130e0627b20f8c21b121e07c400b83638e6a33ac16fc67f0cfa04545a641f18d9e086c29181f08463174c2ef89ac8437086c00b84fb09fa29c408a839110a2003421b87348437005c0428081043608c4412872f0f020904122cbe905b508c636c86cf110a005c10d86d5184e13ec1ec80e9142e229c374886114ea2b5c39a866b13da1c0c40f421b8436005c5b0421b8d9e1b540f8c7630e5e005e07486cf0ab615742a580170daa08c4292890f0a42115c16f87371646) (ReplayFast.packedGroup 6 0xe6001854b09fa06ec2b784a0806700ec001854b0e6a090c120866b110e2c2c003800d0e8a1d4c3a7873705b60a5414e82e5053e032c0508039138a24d4503899f1172255c3818a6d097a00cc42d82450c8619243258ad9161e024c36d878713120b5c3d480f280731cdc001874f0e8a003401d854b110e1cd4335824105b60b941218295053e0a7406580a1112e2c2c3a98039138626744ff89550bb2289442d886115b22c3c425805501fa1ad44c38a830db625bc4538a7681fb25544ce8007012624c445a829f0e2a24dc32686530f0e1b6c3d4898705ae03ce3ad80b51a1100e600687030c7a071c01988710956208c57f8b05070e28943758ad50072285c449896c8143000c585854b001a27245058a0f12b6281451284bd0b0a176442d886303922c1c5588b0306f2128426389b709aa27f436d898d0e0202d4545403b8006152c39a8243048219ac07987910e8a1d4c3a787370102147416d8295053a0b8c16582e5053e032c084811114c20c4c104803b1412280c5088a0d1342262c4b987030c7a1a4a01dc00d007602844ea89d313a225f44b285d90e061272050c00d043608ac257845f1b2e1a2c42d886110b221940188ab115b229d43ce8779158e06b44c28c5301420e0407e8931140e1c6c4b785d9027a162431440fd95b21c0c0e38d191afa03f449a82711a0d086e4e189c11322286c4e2897b15ea258a01dc9c9127a27644608a0b140a268c5078943131a25d46cb85850bb2218442c8865039229d43ce877901420e0c1c0843318a616c401d40338dda216c56c80030a9621b40198712838f000c2a587dd181600ce28282e5006503ce001854b110d000e0018737001a03cc0e3804106ee086c553855d05ee292c371421b8e6e0eaa0e3c0f300061cdc35c82e1038d057e0af8bd481e7000c39b800d05c203cc020837707562a9a079c0030e6e0b8410d882f0ab603cc02d8803117503ce001821b105e156c39b872d01e60964342421b80061cdc17083e5038f1cac0e340f38aba156c1f08aa68007003401b80028193283450189fb142e03ca001c00313e10226511842c802f04543bf4003801a086c04480c9002e1cd428e872f19a619f421b843b08621d8c27d850315461284282811101ae12ac29f84e907de103c1d0839d0b1e1b6c28d8171060a0c1c47c88b912ae262405a8a2f05562cec42d8b3108c62ac40014307860e1bb4455829f102a02644b6430790b62b6418340038006121a182c9c91386286c4e283050fb90e7639a866b073a10ac0d88b3c860f0b644f983cd0e250ae62fc85c48437005c38f8088839726944a741c9800e2aa4374400b8016295a044c0c90112005c32e8a57022a0ae400a877e819327c418381cb002e1cbc3a88735033e032428e8d8f03620224342866b001a285421589eb03921ba4455821b0bc229940de89708393072442d4433800e282c50785d90fa910ae0038789142e1ba4201c86114ea16d44f543f5914e285c182871283970c1c04480170e5e1cd43408b4d022a0fd42c381cb17d10c1e0648089002e1cd439787630cfa0c1a1fac11505b90d0e370868e819327c4064801706860fd453e89ee87eb005c044873516ca1a12064c9cd001a0d0c50a800d13d6176434384eb137a1b4c06443e9842e081a128c2510c821a4202bcca315e21a4434783f500ad01d6069807487c700c40168d9511c10ece3f0885b0dd10e9e018802d14a623821a1c01701121cd43408307969a001608a800485ff17c42f9896085bf0b7c506843313f10b7e4718cb512e505ae4da835513f503964de8a3913d102260068037002e2d8407280890102021400b89cd104a05ac3974245942e27e45c486e882d71e0412082450ec5039600b872f0e4205aa044c9f1002e2d8404480e513d617644f740e5801a03940448491142a1ba442d89eb039320ec56c82d913e627bc1e689ed0a4e2df418f8aaa819303244f740e5802e072407240c98dd221643ce886114ea216c41d8b070f1227a44f684d501910b2e14a8a47053903964f886d301ca1244044800d142a13ac50b87890dd2218453a82cb0cd627ac34c89ed0dd221643ce886114ea216c41d8b070f1227bc06489e88597005c39a416b806622340b541c98cfe29ea044c887002f2ec40068017011201043a683aa811327c42ac89cd002e28c42ac80890f22150407289ef05be072448342598e8e0bfc23482da811315644e689f101ca02246cb829f14d10226072800d0ab2150450a800710b21e7464183790805005e00b861313e2156404489cc81d30a941d98bbc8113003400b805b01d215641658259142a19fc275808906861b6c1d383e3120e0c1c20843e38f12216c4f989eb13da249413789e8874f24644e187b5138227244df8b6910b609be2e9826e811300342ac8a15137a0e9c0448d97053e1fb21d3c00d0a82005c2ac8a1505961e4402d89bd08be216c42c8ab10f3a2bc46418c9b124a2b6422f89eb13da260416c899713e60e0451f8d1901fa192c324827304e22952182c87115fe1ba2074c9f1060a00342ac82cb142a150436d80e90dd208c44d783638bd627d2182c9f1002e156c182800d002e156450a867f06c60c1c0444363801a15042ac82cb01d10c1e0e0893a8597005c33f82cb0bf22032165c01705960c1c04a8b3f07c60d0e33f8117166e))) (q (q (ReplayFast.packedGroup 6 0x6765a58b32831315442b8418399d61f1416e417b94560b720b5c73f144105960c885e90c9a338a0a2c7ef13e5050658787e119ae0a341398a5905d21e0a08acd0f0b16196a07eccd704e2196c2c687e081eb054c07840d980f22a1433581a8801f0d74007838501b100d601a8ad081e3000c2b1403581ae00d2064c55f094102fe0b28c16814328345018a5d141100d616780fd017e03c436b80a1006a114407a4035819200d436b80a10282155416640a18dba00d430e80030c3618540504111870a0f3a07ec6dd006a1874001861b0c2a03241678c170dae059c05040f997021072050ca1501410346230845f139502864f889ef13e60b644f487ef08c900d606980c9059e011407c80a101fa200c1c280d1006903f61678045022103e606482cf008a02ec05f80f101fa028c07c83d3070a200c088c25f102d03f600a803481f3028c1ae80f586160f2c03340d988920f42064c0f9099e03d416782f905260b741938baf029e079416540ab84be0c9a050c2cf008a305c1ea83d302ca102418580d900cd00d601a8099833a06f40fb4093855609cc055828a80ab2c1c327818b0c8e2b642bf8bd110de0fec13e82f30fc21e1c1fc85148073027c0908a54806f1c2c35e871280670bac129873d0fb20c72006c75507e5002e0b589c68007003401b8002800b0884113832c8007028400280c900162824001874514221c0c3a78a0d0c7a1d4c4d08737035a280c336803312e617741298a7717f2211c172883b05b607f45554033801600344e38a09000a1cdc001874f141a1d4c4d087451422275c0d68a030f2200e4381863d0cda00cc439883f155605ec0fe88711066136c4da88fb104e105c2a584eb0a3a01544fd8a65037a060a02ac84b0ba220044bc805507e2188c0ff40338016000c3a28a1114121d3c506875313421cdc002808300661dcc3ee898b0a0a0ad421a8099079100e6336858508be1c0c31e86c9107a21c401c400b8016028201dc6490c961e1a01cc7030006152c2de400b807600e400180330a960454064800a80af12cc374403b80061d4c3a78737001a024c003854b000a06b401d89c3140e274c4ff899d095e1764455886114ea015c14f82a5052a1cd44c381b10cd601e436d89f680af00344e189d3095e000c3a78a070e6e22ac42c879d10c229d442d8b0f0bb21d4c4ce8931116a105c384854b09d6015c36080fd114e193432a8653069a05143c387830fca206c39a81110cd610041ad4145933a314436d898681fb1af400689c313a612bc455886114ea212c2ec80830e12001c001854b0e6a147433585b514ee06c44b78295053a0b0406f4057801a270c4e984af00061d3c50387371156216c56c8753133a23d445a84170e12152c39a866b086e015c45380fd0a0a13ea088c3b905c210fa07ec0e90db62b9202bc4af1156216c56c818910b21e74430884b1562176407e80570772051421f403b835a001420b80030ea61d3c39b800d0126001c381803b038e22844dc89d1149e264c4ea84b90bb204420e3c703082e000c3a9874f0e6e001c00684af096622744e089c51322286c33681118c7a03f414f829503622e3c11440fd943e289456d86e08077024c38181ad00061d3c39b80fd13a22754455803b10b503f60498703035a001420b80030ea61d3c39b800d09d6071c07e899f1336244444a863d0b0a176433688ab0392216c1c08ad910761f7460588fb1556144c28883df041630d207ec1ad00061d3c39b80930a96086c07e82a513121cd433586db048903f60d680030e9e086c5008585117223e449a800d01261cdc3a98005082e071c22f8703010600cc2a584eb0dda248c42d885915622b6441d879d031203f421a83c902e20444288873504de19ac12c864b0f0e1e0c3f2881b05ee0dfc1c087c885ef001c5a9868b05c305142a3425990da0c7c55c40fd8a0a03f2088c7030e1204441fa421b801a000c04987370e9e1d4c0028417035a071c10d829f054a0a54114887115fe241c50b86db143908a638480030a9614743ee8c0b0a0a0b9460083c88437024c31e800d00061cdc3a78753000a105c0d681c70e0613ac376870d10da216c17282ef15622b6441d8ac70fba144410d866b05b607f419d421b8006152c39a41c78e0622744e089c51322286c31e866d0a5222ac42d886115b2212c1a141ad800a000c2a58cd081fb1c0c38486ed10b62b643ee87131afa267c45382eb01f9044638180e901fb1b6c4c440f38dc22f3a002c033169a000c2a580048127024c050cd290005024e01980030a961cdc3a787530e8a024c05084270df60326001854b0e6a10dc21d86170a9102865078a0b140a19b42c280070bb20034499886114ea16d40d8884b10b62ac44ec89c9128607241c0845f118a2404460893d0006152c39a82950a3a1a140cf829d08620b2c06f898d0582137407b897506e615cc2c4863f10d1024e01980030e8a152c39a8681000a1bea019c0030a9600cc397403b8c7a000c2a58ad910761f7428f88fa806700ec01c80030e8a00cc508874f141a282431e87030ea6268400689c70e6e152c44381c702222094501887110e62c2c33582430b0a1ff43e38833109620fc4ac889f052a29dc31682e5053e25cc1ec8a830a92199c114898b0a0a185c41480b509760de43638485174603241a385cf0b59) (ReplayFast.packedGroup 6 0x1bb4255848b08aa1d3c5ef849d06ba091c1fb85788177237c11882a10e120a9c25d8b350e76000c18482ef0392143c38b887115fe130c30d82af090a02ec24544c3809603fa05dc231054212ec59a88df053e0a9423a8099808a026422a84dd106a0f5c19f80bb103a040a18cc54f06310e862a9877a84630e84153870909962e0c11884bb166a1cec003822f0f12237c245874f099e109402b84b310c2216453a879d0d32130c5ba44cf891622cc46f44cb91be133c265848a899f1d2446f44cb8c260dfa202c151080912ee25d848a898715041178709000615440e48bbb084912ee46f84b58ec20c9a256c76104d612721f9c89b07e5127622a8880845f0a9c117449388aa137422e444f91360bea131c44f04c512262ab8ac286c7195c32489f6854f237c571874f091508c6118836284c71d443de422f93ea190c4ff41df8ec20ba435482e9169a098c3554113822627dc32c87848227192c32188ac8097012c0898a930226077c14f8be5114e1d44244839d054e08ba245c9e90c8627b2244c75102ce2c641bb872e884b274c32189ce8097012c08981df04da11d415482d317050e564e18643137d0a864d886431359012e0ef8113114e0ef44fe8975054226345a382a9170628d402589b70d9e17bc4e481c7150e20ac55d8489072a1092244c9c9053e276457784ad16f2120c0548d4100060512150c1df114e1d44453829f0226077c31c8ad117ca0a5454982a1054f19f458c42a18f021bec398839d168a15b407a41df83be25d44d182ad05422e0c368898c83bf09b40ef8999055a0a845c186d108e9077e1368643133a0ab415081de8227044c242826d054e0ac40efc1df170511d63eb8982822725d44ad82a7131a11d41368113090b2554321895088eb25d44ad81138562044c5c1447386ba1cc2093c12705660a5c522846f88de053c008446f96da053c00944698ea60cba231c163065911762cb8b4506b90cc615e8330889315f45838ad90fc2017c13e87148597059c3b082ca81fb2c6c1c780fd147910fe2ca8d20886f0e3c5a84435831610ac66b42d582ce0af419740b38166109c0e082d4885b17b4374421b85760ca206ac55301aa086a173c65105ce064c6708a5080032ac40008d64825f0b04267812e88571afc36186c708e9109e2658c3c814f000c05343498afa0d2201cc01d007100ce150803288370544213435189720d421f8c00707e10cee151833a882f00245bb400d8a5a003208cc003118d044e13b81de8013044c00440db81b6002205ec0bd001102ee05d8008822f045c004401380260462008c0110231037e00880de881f259c2848962835306a44ca43fd8aa21d8a1a8c4610a0e0d4457943f782aa0c8a1fac60513810fc622f84af10fa365a1f7c16709ba15ca1c1c29504760e0a1f3c6c30d7e1c4c239859887bf19ac1c342d385a61d3414a872f0e5a2f9421e878087a70a543a5872f0e5a155c2aa878087a32bf42e24395858a134461e8a2711ae0e5424f8bf0879b31bc2cf43b980061b2c184c8ff0772282a053c72f0e5a10f40cf86851176090416d82e30612029c08c4165854221e4175816510e10b3616684f08793020c0b185530ae90ee638389e68767270455589c28757054c521405b80b60d745b240fd887a03f21c3c74d0e590cc60b3876106610c9e5f08382843f087c4b4426d92de190c4b5421f92ba0aac614829f070e1d4c10f4215864e09b410a82da84db09b414a421f9282059c1d5832f03570cac10f81aa875725040b383b307560f3444d43ab9282059c1d9839d12c60ee45a683c90196035c4b283ab079b09a419743ab875625d41f3896706560b946b388710f3e10742a081f087570eac0bc43c995d225021dccbe512810ece0b3839d07662f945a643b382ce113c2aa8576870f2574155894118520a7c1c343ab862221fa1cec263065d0e1e0b38737065e08f44ba873912e2098c1c1c72f151a0e0a11ec82f151a1cb42aa823d16990e160b384dd0af50e0e2aa8b4c87030eac1bfc72f06bb15541ae4377887a03c21aec5571699050621c81531699017615081910bae15f45838b0f1732167402e828b07fa0d3c36086c70d7605021a6ccb10e250d262e8867108361a3a1a1c87115fe1baa19dc2eb0f9d0c7e00383b28617255c25b89d481fb129407e84a0860f251c4eb8959096a26d20a5c14b0ae5072e0e589f085ef0bdc4ee43038a12272a180c0670a72099447942f78bca278a03fc16709ba01fa179c9c70a122792174c67b0cf22d32170c38d148106261fb8bce82d3062455685510a5e03740b442cd8f8621aa097c045187a035c489814d025d0b2e1678af684df17b442e41598e0e326204bc159012d096642d86ee848b09ac30d8bfa8453215c40285348443114447340f981f2365a10dc4c71601048609b853c822b14ac5ff40fd893e054c59740b998b6318c06a8300813f1b1c1558288813b2b74375400195b22ac438284611ace1c4c23f821302420ff43c1876f00a61e6c3f38841013a000405c827f01fa04543f040018002027c2c9835a813b2ac4230847f07fa1c143ef83550692196c07e80b9013e02743f0862b060503f6558847f07fa31a407e8a588417018429d41ff800606b60d680d1137107264ee89e70c8627820e3c9b706aa27f20d6c0d117f906a64d185091321)) (q (ReplayFast.packedGroup 6 0x2e436a891881730c342578915017224720cec4bd124a14b448c4159872e0356027805100d201ac036804d002e22b415089390bda02540c28785011e022c327882d0f72035208bc7390da624f206acc5903ba0a7c66d4017812a0614027806d00a201ac02680690f0a023c04586cd0da61b6c2d286d9127224f448689190552084c06a893510b6218442c8aeb0f3a31640ec85f70362245400b85c8812b013c036805100d601340348785012a2434150893905520d6449e8213126a09bc49485f90db2246406a885b10c22164575879d058e17dc48a80170cee290200bc04f00da0144035804d00d21e14381800706f20e341c4838f123a12bc6418541002e24840ce8158802f005c0dd8b5f022d056622f8ad91562359c2848d6505d61c4c13f8925122218e40ac42c7809e01b4028806b009a01a43c28213126a023c04581e1036219dc44140d5809e01b4028806b009a01a43c2826f12520aa4109893501aa0c3448a426f855206442f6826f163e31620cec19d124903562fc8925033a28bc6cb8905123a03541748c76833b115439b873b122219dc244819d058d084e04780910be618f439c821286b3025448682a112720aa41ac85cf009e01b4028806b009a01a43c286d30daa22b40808c9f123206442bf89350f66180c5838a8712290d66154804f00da0144035804d00d21e1436986d5115a24640c885ed0afe31643d98aeb160e21845438381122a12ac25780fd12390406036806b00d20144026804f115a327c58f8caa812b0254061c2a11271025636b893d07a6013c028806900d601b402686db115a17b436b893d004a040405480c3000e1b9c3c2808f011609b4216893510b6218442c8b0715622b64575879d17a2141436e89191aca0e8c4908925122a02541ac8455123a0f7c2e38a4103620de40f08c83055a0ac42a0891107de24121efc66b05d2153442943818bda1bba080c39707be040448282b10186013c036805100d60134034878501160234376885b10c62c1c58180ef0db61b744568025070224642f6857f08f90406061810112220e5415686ed10ca1de453182e5056e0a4a1cac73b072d040616484e281870e5415682b11222241449280c302020d8e36e83628187030c549891c8703013c036805100d6013403487850e060e044564395872a0f7e1cb83d38e6e1ce45718934872b0e542f683b98db624a21cac395072f1b5c49e43958dd6216c5838ad9009e01b4028806b009a01a43c286db0dba22b4012891911de11dc5e84381804a17b4123426d811e0244136436d86da1baa109c21315a90db654e8c5886d70b94047809106d62444187893d0c9a1ce4117436b8e7e05ac3ed8a6286c724742578918818712dc2578919018624121acc4c7086d0d0e1a3848e865f12b401482fb89a60e5a12fc9e31ace271210fc75304ee0a7c15482ab043e281c39c871705f60d7412f832f02ce255217dc2ab0ea6000c28281f305f62552162c2c511f90756613867d03aa058c5a64339937e14244ee433793ca1cec4ca42c58e762352150c0cf124909b6326822e83bf21843f58cbc82b301b4035806900a201340278a8d03be137c0ac878484b32d6c4964249866e0ce2123c3430e2508c6160824c845f1ba4109caa50d2d07ce4f0850913850726228836b07ad039606781c901ca19ac0f9872d101a0b1c37b83590e6903963358a4d045e0f7c3678b8703fe000c10986e3028a27cc4f689bd0c321b34072422f83e6072433585c50b8e1cd42b0824883e719ac52680030cd60e1c06789ed039217ec30483b913de07cc4f9896913d2265c0b2898083e71b8c0e485fb03e618241dc89f312d227a42bf86dd028a03941c941c98392084a0f9c1f30427033c4f741f38c0e0726067852683572d341e581c103e5060e06b83a1187e0db42a78b4c82d31ce46054155800e17840ac825882270af40b381ab05a904363a98380814b02940c140e1961a2b7437440b38ce602ca067c74b07a61cbc3968b11058a155c1ae85550482014a05dc9b113661cf460540538dea22ea025c94d016a26ea01cc43d01e90096384800109962e0a000c23109762cd411782a70f1222641b188df0d0e1c24003873b00060c240e480bb07ee09b402584110986216c4308ad90fbe2bac53a88d308ea000406783950a12118425e8d6715e62cec3f082130f06014c3d088430fce043419a803906b605d42c48643004a108c33a40cf8002038411882a10976237c06784ab096e122c21284550e9e05a2067c2310542000424584d30e12237c3a7845501c20a9c25d8b350e760fdc26188590f3a02ec00181c9000e08bc1b18169084a150c067811304560dfa067c4670a8a033c24a4001817611d41538789045e001c1fb84110e1212ec59a873b0986218453a88d310b6000c0e482310542226446f8687090a091c000839509b20552000c509000111d61b1806900d601b4089424791be12ac0aa8395095e122c459842482ab1c2415384bb166a1cec1fb84c310ca1de442d8ad90096000c18482310542237c31c848b08aa1d3c36e847505d62ef428285710af60d740aa867f048e0c8a24ecbe106b9091e12386ae87ef122c46f82310542186c22a874f17be0dfa05dc7090006072418484bb166a1cec11882a1054e237c31c82ef0a1e1c5c438887715fe1de4261861b0176) (ReplayFast.packedGroup 6 0xb40188c9b0eca024440587970afa0aa43f58a7510c623b446685b90dd2184430a88f911b21a341d840b9817212bc36e88dc8173000c47284670b9e02ae017802d00621d9404ac58511e902463778b811935023e474808d819e23f2035c4ab00d62384045c4af00db1b6446e406b8bfa03f2034c5111859003e00780c280a317643368a1e809f186c22a8bdf06ba0914256826b0cfa2d340b18463005215da026c74f17c20dfa00bc26b059e1e2a007c00f002e2424045890d011a24444928091011e1bb4432877914c60254172893d05ba01340c680aa809b013c0268934809f0234488808b121a003c048808f0dda21943bc809501710136034806b009e01b40268051002e24240e284df0362003c048808f0dda218453a80070bb2297449840ab852a08c414e408f811e0246492808d12221cec39f80d51279023e047891d095e2464046891101162434007809110ca1de404a86d51279024600b8909011e247425b89050582003c375809117ea24b2048c5cf002e2424047891d096e24142598915008a12bc48c84ab124a0234488808b121a174c4858929152a24d2047c925011e241425e81191231023e4928551084d01fe0b382bb09ba185403f8045182e213406981c900ce04cc09a80ab169a112c60283ee811b249400b89090ea6095c1bf408b802e242415a81010116023c492408b924a0404036806b00d20144026804f0dba246404686db115a022c48a84c701b2037455781068117003c045809106aa17ac10086ee811b0ee4088891d0dba24644828101001e022c04680d9019603b458188631b2e1bbc1ca85e5122212d449a40d9920a040400b8909056a003c003808b00da01ac0348051011a01340278b1509be1c8c2e9857d10b621844318b0714ea2c0c07780a9022e0a4c36b8185157a24f41bd81b103ca07a449a845501b1045e00781010e4621943bc85d305ca0dac49a84b512220e545314111802e242455a89150202003c036806b00d20144026804f09be177c47b87eb10c21c8c1dc4107802e24245418b4c8203005c48482b50956040448284bd097e12dc4928919122a24741d08319053504061b1801712120ad40598924801f003c49240a38eea0dda007c29f001e241415582af121a244425a801712122ad449a8107002e2424036806b00d20144026804f09be1d4c3c280a30706086a051c09105ca0c3c49e87390c7a1bfa007c00f053e005c484808f121a0a9448881670146040449a81070dd221844258ca30cd61d4c0df8472820f005c48485d904b1040614f800f011e24341528911002e0b2c48440a3853e003c047890d054a24440b380171212028c165893481471cdc080408f811e1cdc1ca891102ce028c49a81018e7224f411e846881470e544888737064d023e00b89090166247436e808f01460ee2047c0171212023c036806b00d201440268091009e040436d88ad020e186c49a822f0c7624c2083c04f00a201a4035806d009a005c48486db115a026449a826d072d040600b89090b9e026449a85e50771028e48c89150bd6015c1aa81de801f0a7c00b8909001e244415782a5120a24340598362801f12ac00b8909001e24740518915097e12e448281831231028e007891d002e24240518905008a2e32051c2ab097a045c486400f89560a7c00b8909092212dc25784b3120a246448a804502ce01fc08380c101a60564051800f113606ac2258110801f005c484804500fe059c08380d302020b740b781ed0796003c09440a382b2028c0de816100ce0454228822107ae182c481416184ca066a0acc36906be019c0518265037a066a080c01712120bf403f8167008a04542288221070a05040e08be8817324f402d8924802f249400b893d0172035602d8934802f0a8449c8017124a1cec488873701720c9c49a4017854224e405c893500d201ac027806d009a014400b84df0bc20354375829f055a0ac448889050ea21cbc492835d02ce0e7206ac0b9126a0a8449c88590f3a03544868101055a0ac4488890515a21d4406b872f019624742a0841d022f1b7448c410181aa2434432877910c22bac05c893500d201ac027806d009a014400b84df054224e42f0808f011607840d881611222298c1728295053a0b7415b824d1166249206ac8650ef2218457580b9126a01a4035804f00da0134028801709be0a8449c85e1011e022c15481e103620a7404a89110ea20eac39740b9854224e405c893d01aa2434154810081ab02e449e827701aa24444928687054224e40e88753022e0ac40898904822f0a8449c8101842624c206ac2a1127202e449e873900d201ac027806d009a014400b84df0bc2023c045808d01220ab4512836d10c221944258aeb0ef22f3c0f083210c9a06cc0cc83150fa61e9a05cc6d700d201ac027806d009a014400b84df054224e42f0890d055202e408b8101126102e61508939055201a4035804f00da0134028801709be17841b681910da624a204ac2eb14c5005e027806d00a201ac02680690f0a07440478091012a061400b88ad0afe0a8449c85ed017224d431d8a51105a2c1c3dc884718b21a5c15682b10e6e24444828113124902e606a893d009e0144034806b00da013400b88ad054224e42f68095030a07440ac890d035e1d741548c9f044a0db4575873710c21c9c1c0819d120a)))) (q (q (q (ReplayFast.packedGroup 6 0x99c27241318db200044f6806513d201140988267029a1cdc58682cf0f5a088c194414d8db227a44f585d313da0b6402288a9000e015442d86eb053e05342f1413193d6174c2bf82d9000e1b9c4f786b919020d1c3c6837d04f22daa088c9ed0afe0b644b488a9000e1b9c2e7861b0c1627bc35c89eb0a4e0154418884710b628dc3ea8b7112160de4116825504521f04286850f00d5041637386d51429027637388db0582141437388db143201140cd8981139a285425580070262027448781b500ce276c4f983690816119c16c83d70b9e185430d860b13d227bc35c89eb0afa2b343268713101221c413d88b6813b02740018111062209943a3821a813b12ac50c86e7142a236c0988045033626044cb82a51a06123404e817b020a05b40cc81a5033a085c0d041a58106019400389ef0d2a320422d85cf0c2a182c1e786eb13d227ac1bc886114ea149c594417b8dce236c50c8045095628540988d03091a0274032800308de05ec088419d8c36099c0fd409d8dce066c4c08997054a141450a8a19095606d403389f31646102c16c82eb013a173c1eb4131818204c460b419b8dce1b7450a41998292053c082419583ee08740fc414d980a03d4078814d0209016e19b805b13cd026630d8098831b2ad44bf41879186069a0b0c72d087a184c34f81530809057e06789da82b3021404080f0826b022c3d781b682671f5430089d2825302143418a2c822f033c4f9411180ca082a083c0cf0dc504064a884b7139d03f61078095824a0252077c0250e25003e046804e800b003c002818680bb0014007805c81db00140078cfa80ab003c002805481d7003c0ca403b801e00ea01fc00f000a00fa071c00f05e9036600283f8803300140078018818700140078cc88173003c31440ab800a310a04ac00f0a29023e002876c811b001452c408b800a003c3c94073801e00143c7406f800a003c039406d801e1e1a035c00f0ed5013e007878280630a9c389887115fe1bb41238b7f137e12e44d6402f89ba0e42016c9e30a122712015c02b12ca2b544ea402b9b2e1bac4b185f313890016071802b009e235405c88fd000a23c446882a916b62332015c06d0db20254466802b10c22bac036808b01f900ae01580b911fa02ac480800511e200b401788cd11d200c447c87390bca1bb403588ec806300ac03684d3009e235400288f104d61d8422a824505d2058c1978c4f0af100be01680b911fa01b42f6808c805b02e447e80ab12021bac39c80c311f100ae46c80b911fa02ac480806d000e00ac0168031005e1ce42f888e901b22384259805710b6218442c886315b22c3c3f5879d16060ebc1d8849709320d1c22084430d7e1b1c233854111ca03ac26b88c901fa003c0558901017223f439c804f005601bc016887b19160aac606808f01d903ae474806d0a32013c46a80e3091e25dc2b940d981b200ba071c6dd00d90366474806d09821a1c02788d5000a23c43a98aad0aa20f245338730805f00bc47c40c3800a364c47840ab8daa01b204ac04f11aa00145ad88f0811723b405c88fd0bda3292027c06d017223f402782a501f9013e02788c9062e0014478806d01721b5448082c50db2025446681c505820a52027c00311ca022c4708467062e02e447e8007055e12dc64d88e90f2e218c02786ec812b01b405c88fd11da29fc2f6886115d6329407e4091838a038c07582e8811f1dbc3d2406d80da2384045c005050e23c2036c49111ba02e447e8007095e0f8c3cb886300da365c474808b11aa013e162873f009e2402045c005021a23c2036c8e9000a23c4036810d11a901b605c88fd000a23c415682a5119a2ad4468402f809a23a200bc7750e5d001600b800511c22c444744017805e235404788d1017223f400288e1002e02e447e80070e6e022c05c806d11f9005e1578016811f02e447e808f00db176403688f8811f02e447e80070e6e00bc46a82a501171bac4308a75012a234a017c75311d1005e54988c8800b02e4002800311ca119c372802d006223f42ec85df0ba623e446c88ed00da005c330802f1936126c257854111d20fcc46e402f800a23f42ec88f900da23d42c2802e80db1d3c47440178122240400285d311da178446685df11b2176447c800311ca022c372801700d900be372802f0062023a00bc705092212bc1f18509100e2ac456c8b79068e16b40d288d11692113446a88c9094e09ac00b867d02be1e02048c0050ba61b4c476408f901629d439285ba800b023c00188e508ce001446e84af0155001600288e8809f016c47c400581b2030c39b86e70006239423386e50e720b1447c80ef11b2013c00288cd119212dc158809081df000c4728467096602aa002c16709ae115417d845d000a226a061c00311ca119c3728491074e2374061883114ea218436c88ed0afa03bc36a89010e0a2b6437587150fc209e407ec6dd11a103be00080d98daa2402061c6e5005e00c4593808d8db223b2045c8e90116023205cc0cf11d1022e2e786e5005e00b401886e70006239423380b911a2030c25584b3095e12dc46c88dd11d2232404588ed164e20dc53a879710c2126c2a080d908aa003430d859712020b140eb40d98dce16bc47c8621121623540b38753059e113c06ac26508d1022e04580c38172234400188e508ce173c372802f0056) (ReplayFast.packedGroup 6 0x2782054c57d01371b644ee40698e8a1cb4053872f0d060d7202ccc9113510066326815f13ca1794583873915b20f9c558818508e2229425c8059041a0d541d1876705ca083c23f812301520a142c1858112fe03ac00c8293003602b44ca82c9129900de0af89e50e7e19342f289cb120e216c56c8ab1095e031c068806910b21e74430884b08e2001c04d82ad00362fcc59d8b79006e19ac1a780190e6a1504235409b82be279439f864d0bca272c483885b15b22ac4257896701e60b94175897f056a041c5b9809b006d041e175897f02be279439f890710c229d423880790fdd03ce0af89e5120e216c56c88ff0e29031e2898d311aa501e6001815f13ca001c15a816f052a2fd41ae81b101e61cd433580790db6031a082c15f13ca1ba4375829f054a0abc4bf894d0dba02cc4dd84af1395040e3438ccf0ea61cbc546872d0aaa0d74120805304ae044a07ac6d313cd03ce00189de818f000c4ee40c393e211fc44886ec816b228c30f80c48127054c0a5408d8bbe2afa038c3e50e6e005c591872d16ca01ae33e837701ea054413a8043053900f60af89e5137612f405a8ab109060aac5878481007a144c288883b114a01ac19d828d00e6265438883350e120514038810d07e901c647d81f280d7057c4f289bb097a02d45588481114a2b641558b0f007a120c003806b049209f4036c16903e501ae05a84bd15621204289851115b20aac587803d0e72322c03687e50f5201ac3d1804f00e20a246658175011901c625e87bb10c62c0c05a82ab161e2ac4240803d0a261444241800705d609f43f0843f02ee0d6c038819680e70aac05a8b9101260a34138808d05e2013a038cb1702ba104a01ec6c10e1e0a2200fc3031371006e156873b0e1205142f98ad504a62184432884b15d61de400d801f00e200f418e84ef06420b94388870f05d601ac5bd8bcf0f461fd4335841f088a01cc0ab8139027a030c063897b056e1cd416d8295047e0d72063c50901f2272c2a88734807b0ab439d825315aa21943bc8861109617cc038803d16e207ca038c2ef023d00f611b873b0be60ab456a88611096007c1298aeb003621943bc88590f3a216c56c8007018e01c40a1813b028e0c8c388870f05da0bac5e780f3009e1eac081803d074a0ea40618499020a14244bf8a93139504164bd8a931371040e39d82ad15aa218457582530be606e433681f2803f194c0c4401b8036007c0f140c7846e040c037c06f018d040e33781f280e71cec1568ad510c22bac42d8ad904a617cc0ad8073046a040a039c689083e1c5403982ed009d040e1588c4a8203059c15b82f906561d8410a40c3929214244a640b988aa134c5a2835d07e615e4134816304c62d3204bc1a318d9023e17588710f8e22fc1518827173215f443b87790baa166406183530696064c0c5808d0f7e025c027403f819e00fa045c4190846215a020c7c31975005e5f08016807f1b3436884710202022c303804102be27a44f587ef007d022e4f48471022201044f5815f08e21fbc368803f820627bc326810105b2260401f81051302209c5cc8969099a1f443ba403f88c2040c4f785d10afa193416c88a90e12273405c86e5026211344a782d3132e041c43c82eb101214d4224887110d6092c1388273069e20c442388270f86023c01f834909e2042c04541318afa19343fc87ff0ffa1e54537887100be09f438c4111820627bc4f4810105b211c400187ef02222ce4270894f0da2260422687fd020b21c443c8105132d04464f4810313de0b6436882c3130225a40b28997057e05ca080c101020b0e1c3a682bf0e5e0a5414b843d0ed10406368810113de040e3a4872f15c60582080c99705b2260436689e910f221c441386870be9017640c847b00b9039600482dc80eb000c184402f805e01d427340c5942228245068a030b0a19b43b840bf82b21cd205cc0b90a8233fa05ccac500061d244f780b912d2057c3828997017e03944f6863d0d9a27a45f9857f108e2b6441d82330e2502e605c87fa818304ac23740b9858627ac0e8800302be1c145628749132e02fc2be86d113de260432685d110f20bac43888730496209c425805f15421df40c589cd1066119c2a286e50d9204d413980b90b6d02de05780b7001d02fe39b8ac4813b030405f403982020c2c1be89d3096e2552000c6e7142a1b5404e86e70336260450a88db0db227cc4f486e713da00042bf85170e6e2c8c15e872f052e00e4396409d8dce066c4c088db142a286425589690db227a409889ed0afe02741a3836906be019c06080bf132e0a9406286d51646186c36c89e9008a0b040818bf5103a27ac0de85d303ee1bac0c2869a818b1b9c4f783e506f902762558a190dce28544b4809d0db227a44f6813111b601140cd8981091e0304033814d13de03144cb82a502d6216c56c87730daa27ca062c9cd095628643738a1512d2027436c89e911b60114098848f0182019c0a689ef0bca27b40cd89811152284c003810513e60b6400086b900aa24ac4188111018a0de45d18b5b13d5053630d845307ad02fe16780be8223000c08889da826327344b4810513e60b640328209095628643738a150db227a446d80450336260450980070006276c23389ed000215fc0888131029a27bc35c8c810bca0d1c3c6837d04f609e41e6414d808a)) (q (ReplayFast.packedGroup 6 0x1dc0af802300be279c00689e5132a1cfc4e580791b2e216c56c89e10ee61b6c4bf4079806a1d144f34077809a278a028c02705021672006c045001a2acc4f1400d80f225fc011899502be017c4f3833713ca26ec028800d135217c4375885b15b21dcc4f0405f808a355a02ac0450e5d0146011899502be2794152807e801b01444ef89bb004626540af89e5001a278c39f85d9018e27742be86d513ce0c2402a405b8c2a025a006c9bb013601144dd800d13ce23fc0af89e50046016c02889df0ba615f402ac15f13ca00d4375885b15b22c1c2c788a513c203bc327886f07f603f2028c05113761b644ee815f13ca278c17b815f13ca008c4ca873f008a001c4528d5713ce00d4326807702d6212c42d87350cd62dec4f0830912ce01540c640518e9e2b8a022c0450e9e1272022c5511396057c4f28051095e26ec03f89e106ba008c4ca89e3008a01a44f3877315b6017a028c15f13ca008c4ca89e30e7e15444e5804500f6277c396874513ce00d4376885b15b220ec4f3803502be279401189950e7e22944f083090c7a014429488fb08321b8203dc35d02be2794011899513c61cfc2a889cb008a150403d809118f20de41f880c68123008c4ca807b06ba07340af89e513c61cfc2a889cb0a82001c4ee816b10b6216456c879d01221d144f3829d0196125435f86c713c224dc386809481230114396407f8dba25fa03dc15f13ca0ab4152818d12cd01ce16d804781820b8a022c66b004626540af89e5000e22942a8835d139619fc34189e313be278439f85d900d2279c18480350c7a14a43758a1f10b6218456c8a7507fe1b82011c0230206278a011c07f00461a743b0867f0cfa0d745a681d50052118a011c07f02be279403d89a9095a259c04c80230a0a01ec4d484ad0ec201144bf807310b62ac458780910172011a048c07b092626a2023c9bb02be27944b382a908aa2534023804b159212f424386c7035a0d1c5c884c707ae064430789dc80e7057c4f2804512fe01ec4d484ad12ce0aa422a87610dde12ac05c845d137612f44a6402382be2794022897f00f626a42568967055211543b08385129a027401186ef097a02e44dd40238166277c04e807b135211543b083850122279c2568967116602e44a6804512fe012c0af89e5137612f44318b0310b21e744308a7510b62c3c022897f055201fc3358007114a272c0d684010852008c2888513019a0014039409d80f626a4256896700fe057c4f280998bc20272048c7611112057c4f2804512fe01ec4d484ad12ce0aa422a87610a0a14b40bc89bb062209a435985cf0c1e277404c86ef097a024204cc04512fe06440af89e50552001c42d842b15920cc44a6407b808a25fc0af89e5015227742f5809913ce02cc4ef857d01a201ec4b3819101aa14b44dd8a8714f20c3206ac0a90132279c3b0888880f702a404c89e713ba02cc4ef8761111201144bf815f13ca1414296807b137625341aa838a81a301144bf815f13ca0aa4155896705962532059c67700fd02660af89e513ba17ac04c40a980fe057c4f280a90bbe0272054c0f50133278403f8099013b19dc4ef4099806a1d840af89e501321bbc2598b111395026603f866b10c229d455f88b3139502461968167129901fe3a9872c80bf057c4f28739006a1a1c512805f15aa277c0e1896680f71d64296853302f214c4188830080bf057c4f289e30e722b5451286eb12ce277c03d82f6808b011425a89e2808b01144f0863d00be277447f875302be279439c803505660e0c19482e505aa21b4068894c80bf011413b831713c2057c4f28739006a288442d8ad9160e179445281690afe193c5e88125041e0fec07140458dae279a01ac04500be00d403cc6dd1375017e4ed815f13ca1cdc39c8337064e278a00cc3550c9a00642cf4035808a00d402bc6db13b900d602289db00fe09dc14f815f13ca229401a894d055e12f44ca82f916b623fc4ef805713c61d8456740578afa174c5b4885b160e22c456c864d08ca017c38a8513041e038a01ac04513b601fc14f815f13ca02cc4e58035132a00dc4f18099135217ac02b886114ea01e201ac15f13ca0a7c02289db00fe02cc4e584af006a059c17c8b5b1352247c4ef835513c6193412e407f82be27944b382b1055a25340808994808b25fc4ed810502be2794155894d0552259c1528995053e03cc08389cb17ea0b2c4ef89e3008a26a429489e0808b057c4f282a5132a0a7c154896705562534082804517ea277c16589e30bb22b6458380f311fe01fc05489dd0c9a166c1418714808b059c42d804506ba1d4c0df4045820e272c07984d702ce057c4f2804513be02444d4809d022a035403340918bbe015a022c1071396057c4f281c5008a26a4085809113c5011626b8167008a182c04e8115032a019a085c5f100ad041e26b8182820b057c4f282ab129a0a7c61b89bb13b6057c4f289cb095e0aac4a682a912ce0a944ca80f30596278c082885b11562d6c4ef4105853e057c4f282a5132a0aa44b382ab129a0b2c4f188ff15b204140b4821e820b059c1728753065503ce0b38737037e0dfa03bc15f13ca1ce42f2886100ee259c08289da81d70d743b1409595b22c1c326815f13ca1ce42f28007114a1f74381857f07f61f841f3809481a3057c4f284bd018f1b644dd40ad8fba) (ReplayFast.packedGroup 6 0x8fc11c87350e5a0a5402482dd17d2007c49f815901b61b6c24f80d70cbe0b5c1f58611068a0d842d48b84803f00fc001800f00be0904396823f00920b745f482e5052a0a7c39b87350a8207f4065800500ea1d8c2a8803316820b043c880c50db207fc25886ed10b6216456c879d0e2e125400f4033807e0a7c1158003001a01d403182b70db207fc00d8a09018a28344b9898b13420bcc04e85c70c7a00cc2e7834d011604fc037401b80ea00ac42d8ad90e2e006c12f4063807e0a7c04080cb0006003403a888b05ae04a436e8791018a12c4015885b10b22b643ce87171856007a024c03f0006003c02f82410e5a1cdc39a8239047e0214002800d16da11bc03183eb0152056419e849f01ae1b641a287ef039616ac1a383610b52168c22b80490d5a07d44f885db060a118457940a9801e000c084805f047e0a5414f82410e5a1cdc39a8541000a003403a804d0aa21d4c36c8a61049a07fc15b809d0056216c3ef84f1013f00b400dc40f003606a204ec03f000600345048a0d0c3e0bcc1668c0a813700fc55b8a0880bf161c103806108dd003e0018011040a003a008c6650045003e36d81fd001e0d745cd87350406000c023829500be034c07b80fb00222d3202fc1fd001e01341ae8b9b10ce1cbc39b873502fe080c0018047052a0a7c002809b033e017c08c80de813700fc0018047052a0b5c00a8a670d02022442485ff08420e640fa8055077e0f04049405f807e19ac03a819f0d0a02d406f843b008612ac250404380061bb442d804303e626740748986808720ec56c8003001a00ec284802d0c7a0eca01dcae50e2e1f74175899e801f00fc0018047052a0a7c0b8800500ea010c39a872f0e6e026c02f80dd01ae2d3433e8763167a049c19282dd021211bc08d80670db200fc0e580030fde0034376885b10c62b64581831b13da2b94376885b15b21c5c17887130fbe1f7401d8a0112e203640aa800f09e5017e01f8003008e0a5400280430e6a1cbc04d873700be02663c88098813700fc33b8a670ec6053c57d40998006011c14a829f00ea019c376885b10b22b6441d879d139a19ac0658003001a30ac4f6809909da18dc08e85850c7a27ac33b89ee81331c5c3ee82e513de0b7433e814f1699019e01f89f080bf00fc36c8a14808700fc0018047052a0a7c065854102a61dd40a0837716de1cb43c8873713e200a6001800d00021bb442c879d18562732002c003000a00a439a80430046081402f4043807e010c14e81b100521cb439b87351422001c5058067161207344ba8a050bc227cc0268551141e297453a88610db224ca04bc003001a01d44e481451975019e014873500bf0d744f9404380060164014872d000601cc11f8295053e1cd406589f3007e1cdc2a08a110aa21b644ec80f9139100a60028029005e010c6aa85868087000c237806102561eda017c03f0cd6284414e829703621e0414f867d087a1a04507872f140a1cdc2198a7510c22892014c0050006008c0c080290539008e16d802305c500a601f8003008e0a540028a67140a19ac50581fd040609045a6867d087a1cbc017802901be0af415b80fb01ee1d8c008c05f00aa04b400882dc8053000c023829501ae00a43a989f2805f00fc39b8a11141e17640018047052a0a7c2c280cb02e223040068075056a0b0415d898d12b6037c4d18763144a046442d886110c6272441d884b1606118425e863704a220e4467800f84e6003a002c003010602040028153029e01cc06980dd0e6a1cbc2c382dd00f20054023829517d201fc0cf80b10052039c2ff8ab503ea0e6433383bb0b5900a601f86db05ad001614e80050e6a09d40a88042800b00fc14b829f053a06c45088007141619ac0028417037a2fc40c08975140a0b8c2f081510faa1cbc53a873704c1001601f8297053a020400a827516ee1cbc08781490e6e025c33b85c30b7e1d5c0448a0f12ea00140138c1105b600a4113832500ce1bcc3b1840d080e15cc617802e800b00fc001800d13b2119c50885f3052e0a7c14e81b1068e0d841b38005136e27241298b2b134604340a240278b5a1b6c0c34005807e27642338333142223041a3836106ce26dc4e4894312661b6c1a88123004e21844c680af15d600140ed40978106020403f868480af00fc3358a110e5e0a5c14e8737053e015a04ac03f0e6e11cc35c4091807e1cb4075873480ff01344f9407b8006003203cc17f07d101de4af8895133e084412780e280bf10f4218857280b3161c23780610256159202ac1370625011e0c08047180100fe36786cb022e00fc06789bc801f0f741ed800e80970a94691400d801a276a022c6c30b2a009a01ec74316ca005c035872c806f1d440e9803597c21dd2011c12b002100663a18ae2801b01540af89e50046265403b873f001a00644bf82a50dd6216c58780370d0e11c4022806913ce0bac213894d0096027c01e401982be27940068023132a00644b382ad00ee1cfc56a885b15b211c402f89e7003602b200cc6d70032277c0af89e50046265403b873f008a279c01a86db13ba0ad439a82950cd6015e0d88478803300dc0228c9113521b5c4f3805700ee057c4f28023132a1cfc00684c910b62c1c00c8055806e01dc022815f13ca17642f8805913bd00de03b800d0046265402f89e700aa00dc4ee405580aa))) (q (q (ReplayFast.packedGroup 6 0x9d43ba8b4d00020b84376885b15b21f7c00686dd13e6008e01286b6801b000c03a81450062025a004c03f001e0a740e6801500262fc42c381c5052e0a7c0028003001a01d445382df0dd6216c4308b0715b2212c01787350e5e19ac2e1868109522d3400480230ea60dcc12389370a1e143417282db040e01941f58345068e1bc402082770dba01dc0168339088e103a020c6a11195008e01f802f0e5e0014007829d039a00540098297053e071416f86eb10b62c1c453800300461d8a017c03f000a003c14e81cd002a004c14b829f038a0b7c375885b160e229c5f8800304ea0d743ba83770122008e093807d1639005601f87370e5e2b8c1ae86b8802700fc14e800f038a25cc0028b8313f62844001807500260b7c50680150e6a1cbc33580670ea6268404d8bf30dba211c1798ad901dd0056007829d039a0d740334013807e01344f8400f807e0a5c14f829d03620014001800f030206f4171802302a2106c39a872f009a19ac39b801513e1003e01f8013000a1e2414b829f053a06c403a8587039e2b7c00782b51146229c20d8091142e2d34335802f087610f42548791008220f4438893705ca187c46582db08f207f431789fe808300fc4198aff0dd60282009c03f000a1e2414b829f053a000c0428081006e2d9c5848243047e1cdc39a82db05c60b94192829102560b5c32f86df002602f40208159009a159c2b488a7142e021c24783470b3200ac537886101fd01060018ae7098a15441cd8cf30a760eec247403b853e01d415a80ff10b62b6407789f2806f020404280030e5a22ec12080728067054c1ae80a2805700fc5088a0913f6187c5b540278f1203fc42d883b0c5e25bc4fb8517130d006e0418093091e11641e283c703e9003e0028297056a2b7c14e81bd004e07ac37c804d003609d43ba806b001e03c2013ccf118222b2a00dc03f15be01345918297056a0a740e2829f000a01d439a801b004a1adc4388aff00ce007e37589e90ba627aa00dc9fd00ae281200bc85b160e01f200ac789000e03fc2088402801f10bc3564005807e005416d800f053a08fc03c8c0118220a5c14f800500ea1b6436d8017009a017c0e286f905822b7c2d681cb16460d1c00f80330c3e1bb442d8ab10531005e01f86db0db2005416d800f053a300411f820700c2019403c8c1103fa0b7414b829f000a000c03a801708360d040098b4d0df22b7c0f785ad1146024405a836f0cd610ec21883d50956010a00bc03f0db2005416e8109001e0a7416d823f052e0a7c0028003001a01d400b8b4d19a61a040ff8735012a15041ae87ef142a13c4409879915fe21d44f686ed0fba283200bc00f053a071400a82db180208fc10380650006018436c853d0db60b7414b829f000a01d404180e504ea052401b83eb0e6a1cbc0ff85c30e6e0d141a3836108b2005c3a9857309560124015885b15622b6404f847f0076270a00bc03f0fde28544f880c305a20bfc4e24015801e0a7400a8181047e086200ac00f052e0a7400a801b002e2fc40e281cd00b601045a686db04ea199c192872e802f006c00a82e3001e0a5c14e841b0b421b6c3338adf064a2ba400b804100a5006e00a800f004e006c02dc297053a16fc0e6872d064a024200dc03f001e005401386f9002e0b8c095810905ca0a5c14f829d000a000c03a841b0046004c0e780850486168c45d83ed0e6a1cdc19287630a82159c2b584150db211b400d4027807e0054171812b05ca003c14b829f053a06c40028075004e2c240e282b505822b7c0f3841b0626024445185ad169a19ac21e843b068e12a4031805b060e00fc0368a0913ae283450189b5164a302a036c6ed10b6218456c8a7504b602ec0368a07140202344ea406d807e1e440b485f1026627fa031c03f000607fc25880490dda216c56c871700da097a024c03f141228341798619138d009e00a82e302120b940078297053a005c020802708361e0445d87350e6e0c942a0800f052e0a7c002800300ea1b6c36c801b83fe006c04e4027807e003c14e8041002a005c17182e5052e0a7c002800317e207340138b4d068e1b6413a8149001207fc397836106ca1cdc192845902421d8c00d85731412283417989c709561862020c0030106021401181cf0d020f4200bc2e3053a000c01b8023002e021466981ce806f106c0448a72802f00fc14b829d0f0222ec39a832507f90056171812b05ca003c14e8005000601d40c7804900c6005c02f8775002a2fc40be80231b3616b404184a909460edc1cd4017807e005c39b8037000a003c024812b031e013408482e5052e0a740018075010a02045b3824304760734009873507da1504045806f0b9e183c35285a307361294255804108da105428280e113e1010601f8003001a01d416b8ae70fde1c5c070886b0082271a037c6ad0b5a10240378457076a1292045c28f030d01be20483c308ad018e026829d00c6017c12180be80c700fc02682e3053a000c00a8bf102fa008c0418151073e1cbc6cd87370b5a0d1c36c8a6b0065017e0e78677057217e439a843904ea246a024c03f0256063c02682e5052e0a7403a8b09038a1be41608adf03ce16b45918347003e236c36c803380061fbc0ff871710e21ff423f89bc803f1dd4251873509520edc33e8b20801f000c039803f001e000c02f80850482) (ReplayFast.packedGroup 5 0xfc50b4003807e072c09783748003000400187370e5a1cbc01b8032800700fc0008005000601d400488a7001a01640238011052a07f414f800b001e284450589fd077a283c3138a21167a216c048883b0cd618ba007c03f0016000c000800d00b2011c14a829f000a0024453800f00262cf400a8b1c802700fc007800500161b7c0018001001a016400881fd008e0a540bf82030012229c03a88670122005c1608013033e1a1406f843d023222ba009c03f052a0b04009829f00ea299c576815308421cbc172865f00aa1d8c43684ab0035005e01f866b053e0b5c01380d314cd005601f8b3d002a0b7c00b86ea801f00fc00580030002003402c801103fa00240028a0918fe003c033801586ba2e6a007c03f141a024430f866b0ee1002e01f80030002003402c8047052a0a7c0028009114e01d409386dd056e0ad4148809105be0b74210814f15da1dd45a687890e5e10ec0648763098e003c00a89fb12e62834179800b0725005603a809f048d003e01f8a11141627f450789c9038e0df2006c001000601cc11f8295001a003c15b82910841003e01f80370006000403982410e6a00340ac87530ad2159c11f8295040a001400488a70dbe004c2478347002a2074160833f05be31e454b802b001e189a00ac03f000a1b7c01b8003000201cc1208735001a05642b48567047e1d4c009848f068e0a5414f81fd01020024453888b08420b5c172865f06e2005400780c513fa281401c825c802b182c5a14013934e0292007c03f000a1b7c01b8003000201cc1208735001a05643a985690ace08fc14a829f03fa002445380750f12285c05a86eb10b62c1c56c871505ca232c2108599134e0d0a006c03f00060004039823f052a0a7c1208735040a07f401b80050012229c03a87b10aa21d8c59e812700ce2c742938026801300fc000800500060134004800d0dba05140078073047e0a5401d89f0801f000c02c8047052a0adc14882dd0842053c3ba81f11699003601f800100120134002800300ea1b7c03f800d00b200440fe800f0cfa2d3406980dd11b60262007c03f0006000403a80050dbe01fc0068059008e0a5414f8025001201340658735163215040a9877500461e4406f802910e20b044fd8a0312e6262c4138b98801b00fc01280090f1201343438003006e19fc03987510e6a07f411f82050046056414a887110e6036c06b849f053e2bfc41f801f117a28244fd8a03131626844ac8635011e0f644da835f0689002602680030cee1cd40a9833d02b203c402c8047175100060028075053a0a5c14f800f17e207140e68587021200540098009009a19dc58c87350a82)) (q (ReplayFast.packedGroup 3 0x3c013801c800f1bb442d8ab1004a2c1c003801519ae0c7c139801300a1009e005807b13de1794376885b1562009454782d9004e27b2010c0110daa26f200ac6c50dda216c5878ab1000e00840258cd70b02005414585910089003600686ec80472c1c4de898113d225a401189ea804f2c1c0138647156215fc003843501561f84139801309060a0437e40278c8a191c027402588c2142c3fb402383220172010c46106ae325200fc743006a2d9200ec0010022260200dcaf90001005e15282e68007000c0044015803a02da009c02101d900460268068801f28ec4c0400d807e01c2005c03f07c9002601f8a14800b) (q (ReplayFast.packedGroup 2 0x1d1c396843d07c22d340a8801a80071b4c0014005802200f2001c01100ce004436b86d5001e001400489970006007c143841100161bac42d8b07075a008a002c011132e00444f4802100221b5c0078013003a01ec01e800b001a216c5878b07000a118416c89ef002e001a009c01113d2008436b80110032) (ReplayFast.packedGroup 0 0x800500061d1c0538003105e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h91 h93 h117 h122 h127
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1032 93),Z4154,(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R u71 Z311 71),Z3898,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1277,(R Z2140 u58 58),(R u127 Z2849 127)⟩,⟨⟨Z576,Z3975,Z576,Z576⟩,(R u93 Z1512 93),(R (R Z2327 u105 105) u125 125),(R Z3103 u123 123)⟩,⟨⟨(R u65 Z830 65),(R Z4055 u48 48),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1760,(R u57 Z2496 57),Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3763,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),(R u7 Z1973 7),Z2695⟩,⟨⟨Z391,Z3919,Z391,Z391⟩,Z1386,(R (R Z2217 u105 105) u123 123),Z2895⟩,⟨⟨(R u6 Z650 6),Z3997,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1612,Z2360,(R u122 Z3197 122)⟩,⟨⟨Z882,Z4099,Z882,Z882⟩,Z1799,(R u122 Z2578 122),Z3441⟩⟩,⟨⟨⟨Z163,Z3817,Z163,Z163⟩,(R u71 Z1152 71),Z2011,Z2757⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,(R u91 Z1409 91),Z2250,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z701 7),Z4015,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u65 Z1673 65),Z2382,(R u127 Z3291 127)⟩,⟨⟨(R u91 Z929 91),Z4117,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1834,Z2630,Z3546⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3862,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1196,(R u57 Z2070 57),Z2792⟩,⟨⟨Z527,Z3959,Z527,Z527⟩,(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2269,(R u57 Z3001 57)⟩,⟨⟨Z772,Z4036,Z772,Z772⟩,Z1722,(R u127 Z2427 127),Z3310⟩,⟨⟨Z976,(R Z4135 u117 117),Z976,Z976⟩,(R Z1876 u5 5),Z2656,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1057,(R Z4159 u117 117),Z1057,Z1057⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨Z315,Z3903,Z315,Z315⟩,(R Z1292 u58 58),(R u122 Z2155 122),Z2862⟩,⟨⟨Z580,Z3981,Z580,Z580⟩,(R u93 Z1517 93),Z2335,Z3158⟩,⟨⟨Z849,Z4059,Z849,Z849⟩,Z1775,(R u57 Z2503 57),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3780,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1105,(R u7 Z1978 7),Z2703⟩,⟨⟨Z421,(R Z3923 u48 48),Z421,Z421⟩,Z1390,(R (R Z2222 u105 105) u123 123),Z2906⟩,⟨⟨(R u70 Z664 70),Z4001,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1635 u95 95),Z2365,(R u127 Z3245 127)⟩,⟨⟨Z894,Z4104,Z894,Z894⟩,Z1817,(R u122 Z2584 122),Z3491⟩⟩,⟨⟨⟨Z189,Z3828,Z189,Z189⟩,Z1168,Z2038,Z2761⟩,⟨⟨Z472,Z3943,Z472,Z472⟩,Z1413,Z2255,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z714 71),Z4021,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1695,Z2409,(R u127 Z3295 127)⟩,⟨⟨Z937,Z4121,Z937,Z937⟩,Z1839,(R (R Z2644 u113 113) u123 123),Z3568⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3868,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1204,(R u57 Z2078 57),(R Z2804 u117 117)⟩,⟨⟨Z550,(R Z3963 u48 48),Z550,Z550⟩,Z1493,Z2275,(R Z3073 u58 58)⟩,⟨⟨Z786,(R Z4040 u48 48),Z786,Z786⟩,Z1730,Z2467,Z3319⟩,⟨⟨Z981,(R Z4140 u48 48),Z981,Z981⟩,(R (R Z1901 u69 69) u117 117),Z2660,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1076 6),Z4165,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1950 70),Z2686⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3907,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u122 Z1308 122),Z2170,Z2881⟩,⟨⟨(R u93 Z616 93),Z3989,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1522,Z2346,Z3178⟩,⟨⟨Z860,Z4091,Z860,Z860⟩,Z1783,Z2545,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1120 7),(R u71 Z1994 71),Z2723⟩,⟨⟨Z433,Z3927,Z433,Z433⟩,Z1395,Z2227,Z2910⟩,⟨⟨(R u70 Z674 70),(R Z4005 u117 117),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1639,Z2369,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z898,(R Z4108 u117 117),Z898,Z898⟩,Z1824,Z2613,Z3505⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3835,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1178,Z2048,Z2766⟩,⟨⟨(R u91 Z503 91),Z3947,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1419,Z2259,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z727 71),Z4025,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1704,(R u127 Z2414 127),(R u127 Z3299 127)⟩,⟨⟨Z951,Z4126,Z951,Z951⟩,Z1848,Z2648,Z3603⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3876,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1225 57),Z2117,Z2812⟩,⟨⟨Z554,Z3967,Z554,Z554⟩,Z1499,Z2299,(R Z3078 u58 58)⟩,⟨⟨Z792,Z4044,Z792,Z792⟩,Z1742,Z2482,Z3331⟩,⟨⟨Z986,(R Z4144 u48 48),Z986,Z986⟩,(R u6 Z1912 6),Z2664,Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3746,Z35,Z35⟩,(R u70 Z1091 70),(R u7 Z1962 7),Z2691⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3915,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2195,Z2887⟩,⟨⟨(R Z628 u69 69),Z3993,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1601,Z2356,(R Z3183 u58 58)⟩,⟨⟨Z870,Z4095,Z870,Z870⟩,Z1794,(R Z2562 u58 58),Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1139 71),(R u71 Z2002 71),Z2753⟩,⟨⟨Z442,Z3931,Z442,Z442⟩,(R u91 Z1405 91),Z2237,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z691 7),Z4009,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u1 Z1650 1),Z2377,Z3275⟩,⟨⟨(R Z924 u27 27),Z4113,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1828,Z2619,Z3515⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3858,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1190,Z2060,Z2771⟩,⟨⟨(R u91 Z512 91),Z3955,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u93 Z1462 93),Z2264,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z751,Z4029,Z751,Z751⟩,Z1715,(R u127 Z2420 127),Z3306⟩,⟨⟨Z972,Z4130,Z972,Z972⟩,Z1852,Z2652,Z3615⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3881,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1270,Z2130,Z2838⟩,⟨⟨Z560,Z3971,Z560,Z560⟩,(R u93 Z1508 93),Z2317,(R u122 Z3092 122)⟩,⟨⟨(R u1 Z806 1),Z4051,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1746,Z2486,Z3339⟩,⟨⟨Z1002,Z4149,Z1002,Z1002⟩,(R u6 Z1921 6),Z2674,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3715,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u93 Z1035 93),Z4155,(R u93 Z1035 93),(R u93 Z1035 93)⟩,(R u70 Z1938 70),Z2679⟩,⟨⟨(R u71 Z312 71),Z3900,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1280,(R Z2141 u58 58),(R u127 Z2850 127)⟩,⟨⟨Z577,Z3976,Z577,Z577⟩,(R u93 Z1513 93),(R (R Z2328 u105 105) u125 125),(R u57 Z3110 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4056,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1763,(R u57 Z2497 57),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3775,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),(R u7 Z1974 7),Z2696⟩,⟨⟨(R u65 Z396 65),Z3920,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1387,(R (R Z2219 u105 105) u123 123),Z2896⟩,⟨⟨(R u6 Z651 6),Z3998,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1613,Z2361,(R u122 Z3201 122)⟩,⟨⟨Z884,Z4100,Z884,Z884⟩,Z1803,(R u122 Z2581 122),Z3470⟩⟩,⟨⟨⟨Z164,Z3818,Z164,Z164⟩,(R u71 Z1155 71),Z2023,Z2758⟩,⟨⟨Z463,Z3936,Z463,Z463⟩,(R u91 Z1410 91),Z2251,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z703 7),Z4016,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u65 Z1679 65),Z2393,(R u127 Z3292 127)⟩,⟨⟨Z931,(R Z4118 u117 117),Z931,Z931⟩,Z1836,Z2639,Z3560⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3863,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1198,(R u57 Z2072 57),(R Z2800 u117 117)⟩,⟨⟨Z529,Z3960,Z529,Z529⟩,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),Z2270,(R u57 Z3002 57)⟩,⟨⟨Z775,Z4037,Z775,Z775⟩,Z1724,Z2430,Z3316⟩,⟨⟨Z977,Z4136,Z977,Z977⟩,Z1880,Z2657,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1065 6),(R Z4160 u117 117),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3904,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1293 u58 58),(R u122 Z2160 122),Z2863⟩,⟨⟨Z584,Z3982,Z584,Z584⟩,Z1518,Z2336,Z3160⟩,⟨⟨Z854,Z4060,Z854,Z854⟩,Z1777,(R u57 Z2505 57),Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1110,(R u71 Z1988 71),Z2706⟩,⟨⟨Z424,(R Z3924 u48 48),Z424,Z424⟩,Z1391,Z2223,Z2907⟩,⟨⟨(R u70 Z667 70),Z4002,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1636 u95 95),Z2366,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z895,(R Z4105 u48 48),Z895,Z895⟩,Z1820,(R u122 Z2587 122),Z3498⟩⟩,⟨⟨⟨Z190,Z3829,Z190,Z190⟩,Z1172,Z2042,Z2762⟩,⟨⟨Z474,Z3944,Z474,Z474⟩,Z1414,Z2256,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z717 71),Z4022,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1696,(R u127 Z2411 127),(R u127 Z3296 127)⟩,⟨⟨(R u91 Z939 91),Z4123,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1841,(R Z2645 u123 123),Z3569⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3873,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1207,(R u57 Z2080 57),Z2806⟩,⟨⟨Z551,(R Z3964 u48 48),Z551,Z551⟩,Z1494,Z2276,(R Z3074 u58 58)⟩,⟨⟨Z787,Z4041,Z787,Z787⟩,Z1731,Z2469,Z3320⟩,⟨⟨Z982,(R Z4141 u48 48),Z982,Z982⟩,(R (R Z1902 u69 69) u117 117),Z2661,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),(R u70 Z1951 70),Z2688⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3908,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1316 u89 89),Z2191,Z2883⟩,⟨⟨(R u93 Z618 93),Z3990,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1533,Z2348,(R Z3179 u58 58)⟩,⟨⟨Z863,Z4092,Z863,Z863⟩,Z1784,Z2547,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1126 7),(R u71 Z1997 71),Z2724⟩,⟨⟨Z434,Z3928,Z434,Z434⟩,(R u91 Z1402 91),Z2231,Z2911⟩,⟨⟨(R u70 Z676 70),(R Z4006 u117 117),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1640,Z2371,(R u127 (R (R Z3262 u95 95) u123 123) 127)⟩,⟨⟨Z902,Z4109,Z902,Z902⟩,Z1825,Z2615,Z3509⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3837,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1181,Z2049,Z2767⟩,⟨⟨(R u91 Z506 91),Z3948,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1420,Z2260,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z730 71),Z4026,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1705,Z2415,(R u127 Z3300 127)⟩,⟨⟨Z954,(R Z4127 u117 117),Z954,Z954⟩,Z1849,Z2649,Z3606⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3877,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1226 57),Z2122,Z2813⟩,⟨⟨Z556,Z3968,Z556,Z556⟩,Z1500,Z2301,(R u122 Z3089 122)⟩,⟨⟨(R u1 Z795 1),Z4045,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1743,Z2483,Z3333⟩,⟨⟨Z998,(R Z4145 u48 48),Z998,Z998⟩,(R u6 Z1915 6),Z2665,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3750,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),(R u7 Z1965 7),Z2692⟩,⟨⟨(R u1 Z370 1),Z3916,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R (R u91 Z1373 91) u95 95) u123 123),Z2196,Z2888⟩,⟨⟨Z633,Z3994,Z633,Z633⟩,Z1603,Z2357,(R Z3184 u58 58)⟩,⟨⟨Z872,Z4096,Z872,Z872⟩,Z1795,(R Z2563 u58 58),Z3417⟩⟩,⟨⟨⟨Z141,Z3803,Z141,Z141⟩,(R u71 Z1142 71),(R u71 Z2003 71),Z2754⟩,⟨⟨Z450,Z3932,Z450,Z450⟩,(R u91 Z1406 91),Z2238,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z694 7),Z4010,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1659 1),Z2379,Z3277⟩,⟨⟨Z925,Z4114,Z925,Z925⟩,Z1829,Z2620,Z3517⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3859,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1191,Z2061,Z2776⟩,⟨⟨(R u91 Z516 91),Z3956,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),Z2266,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R Z761 u48 48),Z4030,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1716,(R u127 Z2422 127),Z3307⟩,⟨⟨Z973,(R Z4132 u48 48),Z973,Z973⟩,Z1860,Z2653,Z3616⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3895,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1271,Z2132,Z2839⟩,⟨⟨Z563,Z3972,Z563,Z563⟩,(R u93 Z1509 93),(R (R Z2323 u105 105) u125 125),(R u122 Z3093 122)⟩,⟨⟨(R u1 Z809 1),Z4052,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1748,Z2487,Z3341⟩,⟨⟨Z1003,Z4150,Z1003,Z1003⟩,(R u6 Z1923 6),Z2675,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1041 93),Z4156,(R u93 Z1041 93),(R u93 Z1041 93)⟩,(R u70 Z1940 70),Z2680⟩,⟨⟨(R u71 Z313 71),Z3901,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1286,(R Z2142 u58 58),(R Z2855 u117 117)⟩,⟨⟨Z578,Z3979,Z578,Z578⟩,(R u93 Z1514 93),Z2329,(R u57 Z3111 57)⟩,⟨⟨Z845,Z4057,Z845,Z845⟩,Z1773,(R u57 Z2499 57),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3776,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),(R u7 Z1976 7),Z2697⟩,⟨⟨(R u65 Z399 65),Z3921,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1388,(R (R Z2220 u105 105) u123 123),Z2902⟩,⟨⟨(R u6 Z653 6),(R Z3999 u48 48),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1626,Z2362,(R u122 Z3202 122)⟩,⟨⟨Z886,Z4102,Z886,Z886⟩,Z1806,(R u122 Z2582 122),Z3472⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,(R Z1158 u95 95),(R Z2033 u48 48),Z2759⟩,⟨⟨Z468,Z3940,Z468,Z468⟩,(R u91 Z1411 91),Z2253,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z704 7),Z4019,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1687 u105 105) u113 113),Z2395,(R u127 Z3293 127)⟩,⟨⟨(R u91 Z933 91),Z4119,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1837,(R (R Z2641 u113 113) u123 123),Z3564⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3864,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1200,(R u57 Z2074 57),(R Z2801 u117 117)⟩,⟨⟨Z538,Z3961,Z538,Z538⟩,Z1481,Z2272,(R u57 Z3013 57)⟩,⟨⟨Z777,Z4038,Z777,Z777⟩,Z1725,Z2462,Z3317⟩,⟨⟨Z978,Z4137,Z978,Z978⟩,Z1883,Z2658,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1073 6),Z4162,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3905,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1295 u58 58),Z2161,Z2867⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3983,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1519,Z2337,Z3166⟩,⟨⟨Z856,Z4061,Z856,Z856⟩,Z1778,(R u57 Z2506 57),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1116 7),(R u71 Z1991 71),Z2721⟩,⟨⟨Z425,Z3925,Z425,Z425⟩,Z1393,Z2225,Z2908⟩,⟨⟨(R u70 Z668 70),Z4003,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1637 u95 95),Z2367,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z896,Z4106,Z896,Z896⟩,Z1821,(R Z2590 u113 113),Z3500⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3830,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1174,Z2043,Z2764⟩,⟨⟨Z478,Z3945,Z478,Z478⟩,Z1415,Z2257,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1698,Z2412,(R u127 Z3297 127)⟩,⟨⟨(R u91 Z942 91),(R Z4124 u48 48),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1846,(R (R Z2646 u113 113) u123 123),Z3570⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3874,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1212,(R u57 Z2081 57),Z2807⟩,⟨⟨Z552,Z3965,Z552,Z552⟩,Z1496,Z2278,(R Z3075 u58 58)⟩,⟨⟨Z789,Z4042,Z789,Z789⟩,Z1733,Z2470,Z3321⟩,⟨⟨Z984,(R (R Z4142 u48 48) u117 117),Z984,Z984⟩,(R (R Z1904 u69 69) u117 117),Z2662,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),Z1952,Z2689⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3913,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z2193,Z2884⟩,⟨⟨(R u93 Z622 93),Z3991,(R u93 Z622 93),(R u93 Z622 93)⟩,(R (R (R Z1560 u27 27) u29 29) u63 63),(R Z2351 u48 48),(R Z3180 u58 58)⟩,⟨⟨Z866,Z4093,Z866,Z866⟩,Z1786,Z2551,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1129 7),(R u71 Z1999 71),Z2725⟩,⟨⟨Z437,(R Z3929 u117 117),Z437,Z437⟩,(R u91 Z1403 91),Z2232,(R u57 Z2919 57)⟩,⟨⟨(R u70 Z677 70),Z4007,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1647 1),Z2372,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z905,Z4110,Z905,Z905⟩,Z1826,Z2616,Z3510⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3839,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1184,Z2054,Z2768⟩,⟨⟨Z507,Z3953,Z507,Z507⟩,Z1421,Z2261,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z739,(R Z4027 u117 117),Z739,Z739⟩,Z1707,(R u127 Z2416 127),Z3304⟩,⟨⟨Z957,Z4128,Z957,Z957⟩,Z1850,Z2650,Z3611⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3878,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1237 u27 27) u29 29),Z2126,(R Z2830 u63 63)⟩,⟨⟨Z557,(R Z3969 u117 117),Z557,Z557⟩,(R Z1502 u29 29),Z2306,(R u122 Z3090 122)⟩,⟨⟨(R u1 Z800 1),Z4046,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1744,Z2484,Z3335⟩,⟨⟨Z1000,Z4147,Z1000,Z1000⟩,(R u6 Z1918 6),Z2666,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3752,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),(R u7 Z1967 7),Z2693⟩,⟨⟨(R u1 Z373 1),Z3917,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),Z2203,Z2889⟩,⟨⟨(R u6 Z644 6),Z3995,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1609,Z2358,(R u122 Z3195 122)⟩,⟨⟨Z873,(R Z4097 u117 117),Z873,Z873⟩,Z1797,(R Z2565 u58 58),Z3433⟩⟩,⟨⟨⟨Z161,Z3805,Z161,Z161⟩,(R u71 Z1146 71),(R u71 Z2004 71),Z2755⟩,⟨⟨Z451,Z3933,Z451,Z451⟩,(R u91 Z1407 91),Z2239,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z695 7),Z4011,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1661,Z2380,Z3279⟩,⟨⟨(R u91 Z926 91),(R Z4115 u48 48),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1831,Z2626,Z3524⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3860,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1193,Z2062,Z2790⟩,⟨⟨(R u91 Z519 91),Z3957,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z2267,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z763 u48 48),Z4032,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1720,(R u127 Z2424 127),Z3308⟩,⟨⟨Z974,Z4133,Z974,Z974⟩,Z1869,Z2654,Z3619⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3896,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1274,Z2135,(R u127 Z2840 127)⟩,⟨⟨Z574,Z3973,Z574,Z574⟩,(R u93 Z1510 93),(R (R Z2325 u105 105) u125 125),(R u122 Z3094 122)⟩,⟨⟨(R u65 Z821 65),Z4053,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1749,(R u57 Z2490 57),Z3351⟩,⟨⟨Z1004,Z4151,Z1004,Z1004⟩,(R u6 Z1924 6),Z2676,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1053 u69 69) u117 117),(R Z4158 u117 117),(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3902,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1291 u58 58),(R Z2143 u58 58),Z2859⟩,⟨⟨Z579,Z3980,Z579,Z579⟩,(R u93 Z1516 93),Z2334,(R u57 Z3122 57)⟩,⟨⟨Z847,(R Z4058 u117 117),Z847,Z847⟩,Z1774,(R u57 Z2502 57),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3778,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),(R u7 Z1977 7),Z2699⟩,⟨⟨(R u65 Z405 65),Z3922,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1389,(R Z2221 u123 123),Z2903⟩,⟨⟨(R u70 Z661 70),(R Z4000 u48 48),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1634 u95 95),Z2363,(R Z3208 u125 125)⟩,⟨⟨Z892,Z4103,Z892,Z892⟩,Z1815,Z2583,Z3488⟩⟩,⟨⟨⟨Z188,Z3827,Z188,Z188⟩,Z1163,(R Z2037 u48 48),Z2760⟩,⟨⟨Z469,Z3942,Z469,Z469⟩,Z1412,Z2254,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z706 7),Z4020,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1693,(R (R Z2406 u48 48) u63 63),(R u127 Z3294 127)⟩,⟨⟨(R u91 Z935 91),Z4120,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1838,(R (R Z2642 u113 113) u123 123),Z3566⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3866,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1202,(R u57 Z2076 57),(R Z2803 u117 117)⟩,⟨⟨Z540,Z3962,Z540,Z540⟩,Z1492,Z2273,Z3052⟩,⟨⟨Z784,Z4039,Z784,Z784⟩,Z1727,Z2464,Z3318⟩,⟨⟨Z979,Z4138,Z979,Z979⟩,Z1889,Z2659,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1074 6),Z4163,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1949 70),Z2685⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3906,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1306,(R Z2165 u105 105),Z2880⟩,⟨⟨(R u93 Z609 93),Z3984,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1520,Z2339,Z3168⟩,⟨⟨Z858,Z4090,Z858,Z858⟩,Z1780,Z2541,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1118 7),(R u71 Z1993 71),Z2722⟩,⟨⟨Z431,Z3926,Z431,Z431⟩,Z1394,Z2226,Z2909⟩,⟨⟨(R u70 Z670 70),Z4004,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1638 u95 95),Z2368,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z897,Z4107,Z897,Z897⟩,Z1823,Z2594,Z3501⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3833,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1176,Z2045,Z2765⟩,⟨⟨Z481,Z3946,Z481,Z481⟩,Z1418,Z2258,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z723 71),(R Z4024 u48 48),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1701,Z2413,(R u127 Z3298 127)⟩,⟨⟨Z947,Z4125,Z947,Z947⟩,Z1847,Z2647,Z3602⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3875,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1213,(R u57 Z2083 57),Z2809⟩,⟨⟨Z553,Z3966,Z553,Z553⟩,Z1497,Z2297,(R Z3076 u58 58)⟩,⟨⟨Z790,(R Z4043 u117 117),Z790,Z790⟩,Z1741,Z2473,Z3327⟩,⟨⟨Z985,(R Z4143 u48 48),Z985,Z985⟩,Z1905,Z2663,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3743,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1089 70),Z1958,Z2690⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3914,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2194,Z2885⟩,⟨⟨(R u93 Z625 93),Z3992,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1587,(R Z2353 u48 48),(R Z3181 u58 58)⟩,⟨⟨Z868,(R Z4094 u48 48),Z868,Z868⟩,Z1789,Z2553,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3791,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1130 7),(R u71 Z2000 71),Z2726⟩,⟨⟨Z440,(R Z3930 u117 117),Z440,Z440⟩,(R u91 Z1404 91),Z2233,(R u57 Z2920 57)⟩,⟨⟨(R u70 Z679 70),Z4008,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1649 1),Z2374,Z3264⟩,⟨⟨(R Z919 u27 27),Z4111,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1827,Z2618,Z3512⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1186,Z2059,Z2770⟩,⟨⟨(R u91 Z510 91),Z3954,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1427,Z2262,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z745,Z4028,Z745,Z745⟩,Z1710,(R u127 Z2418 127),Z3305⟩,⟨⟨Z963,Z4129,Z963,Z963⟩,Z1851,Z2651,Z3613⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3879,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1269,Z2128,(R u127 Z2837 127)⟩,⟨⟨Z559,(R Z3970 u117 117),Z559,Z559⟩,(R Z1505 u29 29),Z2311,(R u122 Z3091 122)⟩,⟨⟨(R u1 Z802 1),Z4050,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1745,Z2485,Z3337⟩,⟨⟨Z1001,(R Z4148 u117 117),Z1001,Z1001⟩,(R u6 Z1920 6),Z2667,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3756,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),(R u7 Z1968 7),Z2694⟩,⟨⟨(R u1 Z376 1),Z3918,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1375,Z2214,Z2890⟩,⟨⟨(R u6 Z648 6),Z3996,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1610,Z2359,(R u122 Z3196 122)⟩,⟨⟨Z875,Z4098,Z875,Z875⟩,Z1798,(R Z2567 u58 58),Z3437⟩⟩,⟨⟨⟨Z162,Z3806,Z162,Z162⟩,(R u71 Z1148 71),Z2005,Z2756⟩,⟨⟨Z459,Z3934,Z459,Z459⟩,(R u91 Z1408 91),Z2243,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z700 7),Z4012,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u65 Z1670 65),Z2381,Z3282⟩,⟨⟨Z928,Z4116,Z928,Z928⟩,Z1832,Z2627,Z3545⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3861,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1194,(R u57 Z2067 57),Z2791⟩,⟨⟨Z522,Z3958,Z522,Z522⟩,(R (R (R u93 Z1478 93) u95 95) u125 125),Z2268,(R u122 Z2998 122)⟩,⟨⟨Z771,Z4035,Z771,Z771⟩,Z1721,(R u127 Z2425 127),Z3309⟩,⟨⟨Z975,Z4134,Z975,Z975⟩,(R Z1874 u5 5),Z2655,Z3620⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3897,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1275,(R Z2138 u58 58),(R u127 Z2841 127)⟩,⟨⟨Z575,Z3974,Z575,Z575⟩,(R u93 Z1511 93),(R Z2326 u125 125),Z3096⟩,⟨⟨(R u65 Z824 65),Z4054,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1754,(R u57 Z2493 57),Z3352⟩,⟨⟨(R (R Z1025 u5 5) u29 29),(R Z4153 u117 117),(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R u6 Z1925 6),Z2677,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
