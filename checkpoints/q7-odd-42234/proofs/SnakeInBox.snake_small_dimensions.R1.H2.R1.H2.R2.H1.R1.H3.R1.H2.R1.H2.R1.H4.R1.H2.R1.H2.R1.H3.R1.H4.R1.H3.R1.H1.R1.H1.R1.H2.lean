import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s1095578 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7315267629) (lf 139651399532616) (lf 7315267629) (lf 7315267629)) (lf 120410416455883) (lf 1630363545428901930)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (lf 105015642742935) (lf 1540282755513507910) (lf 9372026984762097385646)) (node (node (lf 2214830107) (lf 15704580202) (lf 2214830107) (lf 2214830107)) (lf 106115557187741) (lf 105181121517887267174711324) (lf 140754468831452)) (node (node (lf 25841275035683) (lf 136350717116456) (lf 25841275035683) (lf 25841275035683)) (lf 9445602264933595545776) (lf 128108474179749) (lf 3187075))) (node (node (node (lf 1122437) (lf 3408215) (lf 1122437) (lf 1122437)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 14027432139) (lf 110016824881924623227781164)) (node (node (lf 1237015) (lf 12214255621) (lf 1237015) (lf 1237015)) (lf 66524279119913) (lf 48934106505241) (lf 141303419314353)) (node (node (lf 4228128799) (lf 688145) (lf 4228128799) (lf 4228128799)) (lf 9298023808194401697948) (lf 69825498701915) (lf 141304358756543)) (node (node (lf 127005875298467) (lf 138550545711156) (lf 127005875298467) (lf 127005875298467)) (lf 125907840311491) (lf 16040911015) (lf 3244301))) (node (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446953) (lf 138553498501216) (lf 62126769446953) (lf 62126769446953)) (lf 14027448523) (lf 139104127590573)) (node (node (lf 84628054252200188107210772) (lf 15301910628) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614280857) (lf 136904298930329) (lf 827445)) (node (node (lf 53330676293657) (lf 16912621692) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405495) (lf 140202699612367) (lf 70926889590881)) (node (node (lf 101716705222821) (lf 105565599039546) (lf 101716705222821) (lf 101716705222821)) (lf 98530627489893313900199942) (lf 66528037642313) (lf 3244315))) (node (node (node (lf 1302663) (lf 3441009) (lf 1302663) (lf 1302663)) (node (lf 8855301943827363070096) (lf 139653681234026) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 62128917192777) (lf 132507192090855)) (node (node (lf 32437673615379) (lf 11275395112) (lf 32437673615379) (lf 32437673615379)) (lf 105015911211163) (lf 122060556427466) (lf 17249018089)) (node (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (lf 9371806279240076607646) (lf 123710025179345) (lf 141304224751857)) (node (node (lf 102815948431523) (lf 125357211287616) (lf 102815948431523) (lf 102815948431523)) (lf 119311039013061) (lf 136904835899561) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 15906218155) (lf 15301640276) (lf 15906218155) (lf 15906218155)) (lf 120410416439491) (lf 1071986469458493610)) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (lf 35737953558581) (lf 1540282755446259734) (lf 62129722695761)) (node (node (lf 10805813403) (lf 16912449543) (lf 10805813403) (lf 10805813403)) (lf 139100906021045) (lf 139103053766861) (lf 1153060608667254972)) (node (node (lf 56628003282983) (lf 102266661453876) (lf 56628003282983) (lf 56628003282983)) (lf 9445602263833815416992) (lf 127558718357668) (lf 3350935))) (node (node (node (lf 73735) (lf 3539287) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 123159932829786) (lf 12819226795) (lf 12819226795)) (lf 14027432133) (lf 132507057873069)) (node (node (lf 47830836387863) (lf 12885426181) (lf 47830836387863) (lf 47830836387863)) (lf 66524279021593) (lf 53332287332377) (lf 8892402629997261095088)) (node (node (lf 12819112095) (lf 14630920282) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 53332690001951) (lf 2105473)) (node (node (lf 8486322024707362447494) (lf 109963377180726) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1026930679425286276) (lf 66527500755045) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 3457383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 132503030849709) (lf 131956697071716) (lf 132503030849709) (lf 132503030849709)) (lf 14966972619) (lf 9298240007367613317292)) (node (node (lf 119307817394325) (lf 16107044869) (lf 119307817394325) (lf 119307817394325)) (lf 136901614182553) (lf 1117015867454570648) (lf 2040023)) (node (node (lf 123708011454621) (lf 100065759117336) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372719) (lf 9371950412022486253726) (lf 70926889394241)) (node (node (lf 8560118009301034123428) (lf 123157785346106) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 132506789404901) (lf 3391779))) (node (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (node (lf 103366442524836) (lf 138555109113976) (lf 103366442524836) (lf 103366442524836)) (lf 123709085556937) (lf 132507192058063)) (node (node (lf 87421711769747) (lf 12886007872) (lf 87421711769747) (lf 87421711769747)) (lf 103366643761306) (lf 120960977551514) (lf 16712016057)) (node (node (lf 99517413499043) (lf 100066832859176) (lf 99517413499043) (lf 99517413499043)) (lf 96718788228421268288241696) (lf 141302345474265) (lf 141304224686273)) (node (node (lf 129204361715875) (lf 136352327729216) (lf 129204361715875) (lf 129204361715875)) (lf 8560262142083443769540) (lf 132506789159081) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 12684992677) (lf 16643981396) (lf 12684992677) (lf 12684992677)) (lf 1053955576194228418) (lf 62129722712165)) (node (node (lf 1220629) (lf 1089553) (lf 1220629) (lf 1220629)) (lf 35737953558569) (lf 53332287348821) (lf 111225898279995991998988336)) (node (node (lf 10805813397) (lf 10201735192) (lf 10805813397) (lf 10805813397)) (lf 106115557138589) (lf 1135030266232520908) (lf 1720445434923302974)) (node (node (lf 56628540203047) (lf 117659824472116) (lf 56628540203047) (lf 56628540203047)) (lf 13356277955) (lf 57731273252903) (lf 3514795))) (node (node (node (lf 1122439) (lf 3342685) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 139104127639757)) (node (node (lf 47832446984211) (lf 688133) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297269) (lf 53332287234073) (lf 1024121)) (node (node (lf 14966579355) (lf 15302008932) (lf 14966579355) (lf 14966579355)) (lf 69823350956091) (lf 69825364418639) (lf 70927023841345)) (node (node (lf 89464347826477860678582308) (lf 123157516910646) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56629748359235) (lf 62129454243913) (lf 3293455))) (node (node (node (lf 1679517) (lf 3457387) (lf 1679517) (lf 1679517)) (node (lf 106114751766697) (lf 128658296356966) (lf 106114751766697) (lf 106114751766697)) (lf 16040845519) (lf 69826572574823)) (node (node (lf 7969714099905612644488) (lf 16912449541) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9150449853405299277976) (lf 1558297154291458122) (lf 2089143)) (node (node (lf 8265006124671624773776) (lf 10201235480) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866551) (lf 106390194929471084095537232) (lf 70926084087873)) (node (node (lf 8560118009301034107016) (lf 131953878499386) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466157489704943750) (lf 136905372803303) (lf 3408169))) (node (node (node (lf 139273) (lf 3449251) (lf 139273) (lf 139273)) (lf 846777897163456660) (lf 8265082710607389065360) (lf 140203773485287)) (node (node (lf 120409073885339) (lf 14362001415) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026797) (lf 53332555817037) (lf 136904835801273)) (node (node (lf 125905692598437) (lf 11274977320) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421881) (lf 8302034753247350751392) (lf 141303956119745)) (node (node (lf 1053937981860438178) (lf 117661166649416) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769480) (lf 8855486620552901755048) (lf 3277117)))) (node (node (node (node (lf 73733) (lf 3375445) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 123159664394326) (lf 1433647) (lf 1433647)) (lf 7315497035) (lf 68727060930661)) (node (node (lf 99516339626131) (lf 11274616837) (lf 99516339626131) (lf 99516339626131)) (lf 66524279136297) (lf 53332287348809) (lf 132507192074417)) (node (node (lf 14832345237) (lf 12482723857) (lf 14832345237) (lf 14832345237)) (lf 139100905971885) (lf 1135030266232406172) (lf 17249067247)) (node (node (lf 127004935774371) (lf 126455917625396) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 13208364209916567142438) (lf 3211529))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 62125695688745) (lf 126458870415456) (lf 62125695688745) (lf 62125695688745)) (lf 5436465227) (lf 132507057823917)) (node (node (lf 7896026205551489900678) (lf 14630821978) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288703129) (lf 136903762043081) (lf 1024101)) (node (node (lf 1318945) (lf 16107315312) (lf 1318945) (lf 1318945)) (lf 69823216705591) (lf 123710025195679) (lf 70927023743073)) (node (node (lf 97318121824421) (lf 131953610063926) (lf 97318121824421) (lf 97318121824421)) (lf 47834057990211) (lf 57731273269289) (lf 3375385))) (node (node (node (lf 9961593105864873607174) (lf 3342701) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7084346957107568115856) (lf 139653412798566) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 62128917192783) (lf 69826438324327)) (node (node (lf 7969822190145161560200) (lf 1187847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414164371814563866) (lf 122610379350219) (lf 1144050660230742198)) (node (node (lf 11208532131) (lf 125354526933016) (lf 11208532131) (lf 11208532131)) (lf 9371810785588751548590) (lf 106390194929469984315408416) (lf 141304359002305)) (node (node (lf 58827831861283) (lf 109964048269376) (lf 58827831861283) (lf 58827831861283)) (lf 99135754527523827993837576) (lf 136905372803301) (lf 3522863))) (node (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (lf 1396146674501730326) (lf 8855446076609772716176) (lf 9372026984762366017742)) (node (node (lf 120409073868947) (lf 15301640199) (lf 120409073868947) (lf 120409073868947)) (lf 95509714816837451367415836) (lf 51133398294557) (lf 141304224653533)) (node (node (lf 8412490009117514285188) (lf 125355600674856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744825) (lf 9445746396616225063072) (lf 9482770506747171569856)) (node (node (lf 1417261) (lf 128656283091016) (lf 1417261) (lf 1417261)) (lf 58829979639883) (lf 59930564976683) (lf 3408193))))) (node (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 11879686315) (lf 14362001492) (lf 11879686315) (lf 11879686315)) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (lf 12819292311) (lf 1540282755513507862) (lf 9372022478413690945710)) (node (node (lf 4093878299) (lf 16107233392) (lf 4093878299) (lf 4093878299)) (lf 139101174472891) (lf 123709890977997) (lf 140754468831420)) (node (node (lf 30239321546787) (lf 138549740404776) (lf 30239321546787) (lf 30239321546787)) (lf 9445602264933595545760) (lf 130307497435301) (lf 3195139))) (node (node (node (lf 1220741) (lf 3424599) (lf 1220741) (lf 1220741)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 132507057873125)) (node (node (lf 17044108140563) (lf 12214902838) (lf 17044108140563) (lf 17044108140563)) (lf 35737953443865) (lf 66526426882073) (lf 132506789224625)) (node (node (lf 2080595991) (lf 1187924) (lf 2080595991) (lf 2080595991)) (lf 9298023808194401632412) (lf 53332690034719) (lf 17114587327)) (node (node (lf 6715398561535624495238) (lf 139650057355316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125907840344261) (lf 1071984270166769830) (lf 3260685))) (node (node (node (lf 6198790635083801870468) (lf 3359079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 91880723694654925561987088) (lf 139653010145376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 84628054252200188107210760) (lf 15435874309) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288604825) (lf 136903761928345) (lf 696373)) (node (node (lf 87045020344130017658339344) (lf 17046839422) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405487) (lf 140202699612319) (lf 70926889590849)) (node (node (lf 101716705222793) (lf 109963645616186) (lf 101716705222793) (lf 101716705222793)) (lf 98531217785703672605851654) (lf 66528037642281) (lf 3522847))) (node (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 101553310987325458780586000) (lf 140203907735787)) (node (node (lf 50031738740763) (lf 12080701492) (lf 50031738740763) (lf 50031738740763)) (lf 104466222637226) (lf 999920078253801626) (lf 17249018073)) (node (node (lf 95119098552483) (lf 138548666662936) (lf 95119098552483) (lf 95119098552483)) (lf 1581121) (lf 123710025179297) (lf 141304224751841)) (node (node (lf 129204227498147) (lf 126456722931776) (lf 129204227498147) (lf 129204227498147)) (lf 128107132035269) (lf 128108474212521) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 1335431) (lf 1335431)) (node (lf 11879686309) (lf 15435874388) (lf 11879686309) (lf 11879686309)) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (lf 31339772813353) (lf 14967054551) (lf 62129722695729)) (node (node (lf 10537361557) (lf 16912539772) (lf 10537361557) (lf 10537361557)) (lf 139100906021037) (lf 139103053766813) (lf 2089087)) (node (node (lf 56628540153895) (lf 105565196386356) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 129757741613220) (lf 3416479))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (lf 14832771277) (lf 139104127639781)) (node (node (lf 47832447000599) (lf 12885991488) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719541) (lf 66526426865737) (lf 9445818464107209818288)) (node (node (lf 14966595743) (lf 15033171985) (lf 14966595743) (lf 14966595743)) (lf 35738356244535) (lf 69825364451415) (lf 70927023841401)) (node (node (lf 8486322024707295297670) (lf 12214501430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1026932878448541828) (lf 57731273498697) (lf 3211535))) (node (node (node (lf 1286289) (lf 3506535) (lf 1286289) (lf 1286289)) (node (lf 106114751783081) (lf 136354743648356) (lf 106114751783081) (lf 106114751783081)) (lf 16040714443) (lf 1957999)) (node (node (lf 119309428007061) (lf 16107217008) (lf 119309428007061) (lf 119309428007061)) (lf 7084382990303170461848) (lf 1117015867454455960) (lf 2039991)) (node (node (lf 123708011454617) (lf 102264782405656) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117023) (lf 1843297) (lf 70926621089889)) (node (node (lf 8560081976655523119240) (lf 125356808634426) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 136904835916005) (lf 3162407))) (node (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (node (lf 103366442524820) (lf 139654620758136) (lf 103366442524820) (lf 103366442524820)) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 102815008792731) (lf 13422878792) (lf 102815008792731) (lf 102815008792731)) (lf 104466155389082) (lf 122060489179290) (lf 16711884985)) (node (node (lf 125905692565667) (lf 102265856147496) (lf 125905692565667) (lf 125905692565667)) (lf 96718788228421268288176160) (lf 123709890896033) (lf 141304224555201)) (node (node (lf 129205167055019) (lf 138551351017536) (lf 129205167055019) (lf 129205167055019)) (lf 7969930299079227113608) (lf 136904835670185) (lf 3391803)))) (node (node (node (node (lf 1597603) (lf 3490121) (lf 1597603) (lf 1597603)) (node (lf 15906218149) (lf 16912449620) (lf 15906218149) (lf 15906218149)) (lf 1053962173263995074) (lf 68727060930667)) (node (node (lf 46731190542357) (lf 1187973) (lf 46731190542357) (lf 46731190542357)) (lf 35737953558553) (lf 48934106603593) (lf 111225898279995991730552880)) (node (node (lf 12684894365) (lf 11275477032) (lf 12684894365) (lf 12684894365)) (lf 139101174472885) (lf 1008927827197264028) (lf 14093889002892771967038)) (node (node (lf 88858040197222780681601030) (lf 119858847760436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13624713411) (lf 1612349146718330950) (lf 3547567))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 138553095848026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906611405) (lf 139104127639725)) (node (node (lf 47832447049751) (lf 1089620) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719529) (lf 66526963769369) (lf 991333)) (node (node (lf 12819095703) (lf 15435874321) (lf 12819095703) (lf 12819095703)) (lf 35738356211759) (lf 123710025195735) (lf 70927023808625)) (node (node (lf 89464347826474012186542088) (lf 125356540198966) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 47834058006599) (lf 62129454243881) (lf 3326223))) (node (node (node (lf 1679533) (lf 3506539) (lf 1679533) (lf 1679533)) (node (lf 132503030833321) (lf 131956831289446) (lf 132503030833321) (lf 132503030833321)) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 7969822190145161576596) (lf 16912523388) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 1558297154291458074) (lf 1892567)) (node (node (lf 8265006124671624741008) (lf 117657945423896) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866543) (lf 106390194929471084095537184) (lf 141304359002361)) (node (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (lf 1646665) (lf 132506789404873) (lf 3424553))) (node (node (node (lf 270353) (lf 3473785) (lf 270353) (lf 270353)) (lf 1499191) (lf 8855378520966094717072) (lf 131407411994831)) (node (node (lf 102815008776339) (lf 14362402902) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026781) (lf 68725987057755) (lf 1153058409375531192)) (node (node (lf 125906229469349) (lf 117659019165736) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421857) (lf 9445746397716005191840) (lf 141303419248833)) (node (node (lf 1053944579064430763) (lf 123158724870216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262142083443753096) (lf 9150634525732254580904) (lf 3309885)))) (node (node (node (node (lf 172037) (lf 3391829) (lf 172037) (lf 172037)) (node (lf 3154468903) (lf 125358687682646) (lf 3154468903) (lf 3154468903)) (lf 6241787981) (lf 62129722662989)) (node (node (lf 99516339658901) (lf 11275378728) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542185) (lf 66526963769431) (lf 141303419347177)) (node (node (lf 14832607389) (lf 12483436602) (lf 14832607389) (lf 14832607389)) (lf 139100905971869) (lf 1826911) (lf 17249067231)) (node (node (lf 127005338443943) (lf 128654940913716) (lf 127005338443943) (lf 127005338443943)) (lf 55531042054213) (lf 1612349146650951718) (lf 3227913))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446959) (lf 128657893703776) (lf 62126769446959) (lf 62126769446959)) (lf 5436465223) (lf 139104396091597)) (node (node (lf 7896026205551422750854) (lf 15033171973) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184565) (lf 119311441666201) (lf 1024085)) (node (node (lf 53328528793625) (lf 16643981329) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705583) (lf 122610245099727) (lf 70927023743041)) (node (node (lf 101716705222823) (lf 136351656640566) (lf 101716705222823) (lf 101716705222823)) (lf 56630151012419) (lf 66528037642341) (lf 3408153))) (node (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (node (lf 8855234388183685070992) (lf 131957099724906) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 53331750395977) (lf 61030076833871)) (node (node (lf 1269787) (lf 1105937) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 122610379350171) (lf 2039929)) (node (node (lf 11476967587) (lf 126454038577176) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751548574) (lf 123710025212113) (lf 141304358969585)) (node (node (lf 10994520702001000833058) (lf 12885590080) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 99135754527527676485877768) (lf 132506789388489) (lf 3178801))) (node (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (lf 11437260579666835849238) (lf 6241820693) (lf 9372026984762366017710)) (node (node (lf 837756402579759250) (lf 15301927012) (lf 837756402579759250) (lf 837756402579759250)) (lf 95509714830349899516968988) (lf 53332555767885) (lf 141304224653501)) (node (node (lf 8412526040113556504708) (lf 126455112319016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744817) (lf 1876069) (lf 9482770506746634698944)) (node (node (lf 3288703019) (lf 131954818023496) (lf 3288703019) (lf 3288703019)) (lf 58829979607107) (lf 1630363545496281162) (lf 3440961))))) (node (node (node (node (node (lf 1335429) (lf 3391811) (lf 1335429) (lf 1335429)) (node (lf 11611234469) (lf 14630469716) (lf 11611234469) (lf 11611234469)) (lf 129206375243971) (lf 130857723322570)) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (lf 855785096552431766) (lf 1540279456911376406) (lf 1974385)) (node (node (lf 4093911069) (lf 16643981319) (lf 4093911069) (lf 4093911069)) (lf 103916399665325) (lf 139103322218715) (lf 140754468700348)) (node (node (lf 56627600613411) (lf 139649252048936) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595480224) (lf 129757943210180) (lf 3219847))) (node (node (node (lf 1351813) (lf 3473751) (lf 1351813) (lf 1351813)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 14832738507) (lf 139104396091627)) (node (node (lf 30238247673875) (lf 12482723845) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023593) (lf 53332287332425) (lf 9445818464107210014928)) (node (node (lf 86441664369572614550798358) (lf 14362001425) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9298010295745849426076) (lf 53332690001999) (lf 140203773386943)) (node (node (lf 8486285992611741450374) (lf 102266795671606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 918844288368394372) (lf 1908841) (lf 3293453))) (node (node (node (lf 7379382255801213173892) (lf 3408231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318524526761) (lf 126459138850916) (lf 97318524526761) (lf 97318524526761)) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 88520954912905) (lf 15436128358) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184553) (lf 1117015867454570696) (lf 2089209)) (node (node (lf 87046200935750735069642768) (lf 92369177608216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691405471) (lf 9371954918371161129118) (lf 70926889525345)) (node (node (lf 128104984289417) (lf 12482936890) (lf 128104984289417) (lf 128104984289417)) (lf 113812943986883) (lf 62129453998121) (lf 3211553))) (node (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (node (lf 103916265447589) (lf 138554572243056) (lf 103916265447589) (lf 103916265447589)) (lf 132505178595529) (lf 132507192090831)) (node (node (lf 50031738707987) (lf 12214919222) (lf 50031738707987) (lf 50031738707987)) (lf 104466222637210) (lf 122060556427418) (lf 17249018041)) (node (node (lf 99517145063587) (lf 139648178307096) (lf 99517145063587) (lf 99517145063587)) (lf 35738356162593) (lf 141302345490641) (lf 141304224751809)) (node (node (lf 129205167038635) (lf 128655746220096) (lf 129205167038635) (lf 129205167038635)) (lf 128107668906181) (lf 136905372803273) (lf 3473719)))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 12685025453) (lf 15704342612) (lf 12685025453) (lf 12685025453)) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 10403111059) (lf 1105925) (lf 10403111059) (lf 10403111059)) (lf 31339772813337) (lf 999917878962077846) (lf 111225898279995991999184976)) (node (node (lf 12684861595) (lf 17046683655) (lf 12684861595) (lf 12684861595)) (lf 139100906021021) (lf 139103322218701) (lf 1720445434923434078)) (node (node (lf 56628003266595) (lf 109963242962996) (lf 56628003266595) (lf 56628003266595)) (lf 5033746499) (lf 1062977070777794724) (lf 3449251))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (lf 15906513101) (lf 130307900350669)) (node (node (lf 30238650327059) (lf 13422362629) (lf 30238650327059) (lf 30238650327059)) (lf 101717107974313) (lf 66526426865689) (lf 9445818464106941382832)) (node (node (lf 10671579287) (lf 15033573472) (lf 10671579287) (lf 10671579287)) (lf 35738356244527) (lf 69825364451407) (lf 70927023841393)) (node (node (lf 1384489) (lf 117659958689846) (lf 1384489) (lf 1384489)) (lf 1026932878649892996) (lf 57731273498665) (lf 3244303))) (node (node (node (lf 1679505) (lf 3539303) (lf 1679505) (lf 1679505)) (node (lf 132503030849705) (lf 138553766936676) (lf 132503030849705) (lf 132503030849705)) (lf 14966972615) (lf 62129856929895)) (node (node (lf 101715631349897) (lf 16643981317) (lf 101715631349897) (lf 101715631349897)) (lf 9150449853405433594024) (lf 1794139) (lf 2089191)) (node (node (lf 7084274890716363292816) (lf 105563317338136) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309487) (lf 53332555800657) (lf 70926621089857)) (node (node (lf 8560118005452542083208) (lf 126456320278586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8486466154191170060422) (lf 128108608659657) (lf 3227943))) (node (node (node (lf 927837191354318982) (lf 3408249) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101167217803412) (lf 139654889193596) (lf 101167217803412) (lf 101167217803412)) (lf 132506252353741) (lf 140203907735759)) (node (node (lf 120407194837147) (lf 688135) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 1810525) (lf 141303956185305)) (node (node (lf 125906229436579) (lf 105564391079976) (lf 125906229436579) (lf 125906229436579)) (lf 96718788228421268019740704) (lf 123709622460577) (lf 141303956250849)) (node (node (lf 129205167022243) (lf 139650862661696) (lf 129205167022243) (lf 129205167022243)) (lf 8560226109437932765320) (lf 9150666052579048063176) (lf 3440955)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15906349229) (lf 17046683732) (lf 15906349229) (lf 15906349229)) (lf 1679437) (lf 62129722712141)) (node (node (lf 46732801155093) (lf 10200743941) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023607) (lf 66526426882133) (lf 111225898279994892218925104)) (node (node (lf 14832378013) (lf 12080783412) (lf 14832378013) (lf 14832378013)) (lf 139101174472877) (lf 1135030266232520860) (lf 14093889002892771967038)) (node (node (lf 96218610196643) (lf 123157382692916) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 1612349146718330918) (lf 3383707))) (node (node (node (lf 1368199) (lf 3375457) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (lf 8707854109071898132676) (lf 139104396091621)) (node (node (lf 87421443301523) (lf 14362001413) (lf 87421443301523) (lf 87421443301523)) (lf 136902151184567) (lf 66526426767385) (lf 991317)) (node (node (lf 14966579351) (lf 15436226662) (lf 14966579351) (lf 14966579351)) (lf 35738356211743) (lf 123710025195727) (lf 70927023808609)) (node (node (lf 89464347826477860678582280) (lf 126456051843126) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630151028807) (lf 66527500755017) (lf 3391763))) (node (node (node (lf 918828892453732484) (lf 3178861) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 132504104607917) (lf 136354877866086) (lf 132504104607917) (lf 132504104607917)) (lf 1712209) (lf 62129856897071)) (node (node (lf 7969822186296669536392) (lf 17046683653) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414164371881812010) (lf 1558296054712582170) (lf 1892535)) (node (node (lf 2886000675) (lf 119856968712216) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 106390194929471084095471648) (lf 141304359002353)) (node (node (lf 58827831877675) (lf 138550948364346) (lf 58827831877675) (lf 58827831877675)) (lf 48933703852103) (lf 136904835915977) (lf 3457321))) (node (node (node (lf 401425) (lf 3506553) (lf 401425) (lf 401425)) (lf 1396149973103861798) (lf 8855446076609906966672) (lf 140203773485263)) (node (node (lf 120407194820755) (lf 14630838362) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311931) (lf 53332555816989) (lf 2072701)) (node (node (lf 125906229502117) (lf 119858042454056) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744829) (lf 9445746397716005126304) (lf 9482770506747171700960)) (node (node (lf 1053944578930204834) (lf 125357748158536) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1663051) (lf 9150666052579047833768) (lf 3350935)))) (node (node (node (node (lf 303109) (lf 3424597) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169894) (lf 126458199326806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7315529805) (lf 62129722662957)) (node (node (lf 702645114753925252) (lf 12080021509) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737953542169) (lf 53332287348761) (lf 141303419347121)) (node (node (lf 2214846491) (lf 12886089792) (lf 2214846491) (lf 2214846491)) (lf 7084401006900703232156) (lf 53332690034775) (lf 17249067199)) (node (node (lf 100617059360931) (lf 131953475846196) (lf 100617059360931) (lf 100617059360931)) (lf 112713432342723) (lf 15638257831) (lf 3178765))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (lf 5302214727) (lf 139104396091565)) (node (node (lf 1253401) (lf 15033475168) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 136904298930377) (lf 1024053)) (node (node (lf 53330676293663) (lf 16644186232) (lf 53330676293663) (lf 53330676293663)) (lf 69823216705567) (lf 140202699612375) (lf 70927023611969)) (node (node (lf 128105521160359) (lf 138550679928886) (lf 128105521160359) (lf 128105521160359)) (lf 56630687883331) (lf 62129454227497) (lf 3490073))) (node (node (node (lf 1433745) (lf 3375473) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497320592) (lf 136355146301546) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62127843418185) (lf 61030076833839)) (node (node (lf 32437673631771) (lf 1187975) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559963) (lf 121510733373595) (lf 8121032793)) (node (node (lf 11476983971) (lf 128653061865496) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751483038) (lf 141302345490653) (lf 141304358969569)) (node (node (lf 102816082665643) (lf 117660629778496) (lf 102816082665643) (lf 102816082665643)) (lf 99135754527527676485861384) (lf 132506789388457) (lf 3211569))) (node (node (node (lf 1450129) (lf 3416479) (lf 1450129) (lf 1450129)) (lf 105015777091751) (lf 12544200349672429617172) (lf 8855513644349823500462)) (node (node (lf 981871590655615122) (lf 15435874311) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187765) (lf 68725987057749) (lf 141304224522429)) (node (node (lf 8412526040113757855876) (lf 128654135607336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197695665) (lf 130307766132933) (lf 9482770504547611443392)) (node (node (lf 4094009387) (lf 136352864600136) (lf 4094009387) (lf 4094009387)) (lf 12175256455500821782594) (lf 1630363545496281130) (lf 3473729))))) (node (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 12684992683) (lf 15033172052) (lf 12684992683) (lf 12684992683)) (lf 129207314784459) (lf 130857723322538)) (node (node (lf 1234000593027235859) (lf 3473791) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1515577) (lf 12617996333166656798742) (lf 62129856716849)) (node (node (lf 6241394717) (lf 16644104312) (lf 6241394717) (lf 6241394717)) (lf 103916399665309) (lf 123709890977949) (lf 139104060407996)) (node (node (lf 30239724216359) (lf 100067638165556) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933327044768) (lf 129757943210148) (lf 3227907))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (lf 15906480331) (lf 132507057873101)) (node (node (lf 30238650343447) (lf 12483338298) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023577) (lf 66526963769429) (lf 9445818464107210014896)) (node (node (lf 10805829787) (lf 14362484822) (lf 10805829787) (lf 10805829787)) (lf 9298023808193998979228) (lf 69825498701911) (lf 1153061708313116862)) (node (node (lf 8486322021408760414342) (lf 105565330604086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8412634141899923931268) (lf 62129454243941) (lf 3326221))) (node (node (node (lf 7379454313395251101828) (lf 3424615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751783085) (lf 128658162139236) (lf 106114751783085) (lf 106114751783085)) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 101715631349909) (lf 15704563818) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184537) (lf 1008925627905540248) (lf 2040039)) (node (node (lf 123705863938201) (lf 98966247473176) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117051) (lf 9371954918370892693662) (lf 70926889525313)) (node (node (lf 6789194545579406164104) (lf 117660227125306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007083520195) (lf 66527500509225) (lf 3277089))) (node (node (node (lf 1433759) (lf 3506545) (lf 1433759) (lf 1433759)) (node (lf 103915996881045) (lf 139654083887216) (lf 103915996881045) (lf 103915996881045)) (lf 132506252353743) (lf 132507192090799)) (node (node (lf 10404224882845128286226) (lf 12483354682) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844155546) (lf 999920078253801626) (lf 16712016089)) (node (node (lf 125905424130211) (lf 98967321215016) (lf 125905424130211) (lf 125905424130211)) (lf 96718788228421268288241712) (lf 123709890961617) (lf 141304224686305)) (node (node (lf 102816082649251) (lf 131954281152576) (lf 102816082649251) (lf 102816082649251)) (lf 128106595131529) (lf 136905372803241) (lf 3506487)))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (node (lf 15906250925) (lf 16107044948) (lf 15906250925) (lf 15906250925)) (lf 981897982156300482) (lf 1941613)) (node (node (lf 84672462880915) (lf 1187845) (lf 84672462880915) (lf 84672462880915)) (lf 66524279136309) (lf 1777753) (lf 111225898279995991999184944)) (node (node (lf 14832345243) (lf 17046757502) (lf 14832345243) (lf 14832345243)) (lf 106115557138605) (lf 139103322218653) (lf 1720445434923434046)) (node (node (lf 56628540137507) (lf 12080283700) (lf 56628540137507) (lf 56628540137507)) (lf 1450199766641705027) (lf 1892455) (lf 3482023))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 130307900350637)) (node (node (lf 47830836371475) (lf 13422862408) (lf 47830836371475) (lf 47830836371475)) (lf 101717107974297) (lf 66526963769417) (lf 9445818463007429755056)) (node (node (lf 12819095707) (lf 15301640209) (lf 12819095707) (lf 12819095707)) (lf 35738356244511) (lf 69825364451359) (lf 70927023841377)) (node (node (lf 26940786663433) (lf 119858981978166) (lf 26940786663433) (lf 26940786663433)) (lf 1630279) (lf 66528037642343) (lf 3260687))) (node (node (node (lf 1417373) (lf 3391851) (lf 1417373) (lf 1417373)) (node (lf 132504104607919) (lf 139653278580836) (lf 132504104607919) (lf 132504104607919)) (lf 16040714439) (lf 69826572574827)) (node (node (lf 6789122479188201341064) (lf 16644087928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433495704) (lf 51133398212635) (lf 2089175)) (node (node (lf 8264866511433774596240) (lf 109961363914776) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309471) (lf 53332287299617) (lf 70926620958785)) (node (node (lf 8560118009301034123400) (lf 128655343566906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466157489772093574) (lf 128108608659625) (lf 3375401))) (node (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (lf 103366241058964) (lf 132506252353737) (lf 140203907735727)) (node (node (lf 120407060603027) (lf 1106004) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 53332555817045) (lf 141303956185273)) (node (node (lf 99517413531813) (lf 109962437656616) (lf 99517413531813) (lf 99517413531813)) (lf 96718788228420168508112928) (lf 9445746397716005191888) (lf 141303956250817)) (node (node (lf 837765199746654370) (lf 13422461000) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560262138234951729288) (lf 9150666052579048063144) (lf 3522875)))) (node (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 119861129461846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436448843) (lf 62129722712109)) (node (node (lf 99516071190675) (lf 10201636888) (lf 99516071190675) (lf 99516071190675)) (lf 31339772715033) (lf 48934106603545) (lf 141303419363561)) (node (node (lf 12684861589) (lf 12215001142) (lf 12684861589) (lf 12684861589)) (lf 139101174472861) (lf 1135028616763637916) (lf 1720444884026638398)) (node (node (lf 100616656707747) (lf 125356405981236) (lf 100616656707747) (lf 100616656707747)) (lf 111063963566275) (lf 1612345848116068390) (lf 3178761))) (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (node (lf 35737416622121) (lf 125359358771296) (lf 35737416622121) (lf 35737416622121)) (lf 1695823) (lf 132507057823949)) (node (node (lf 100615582834835) (lf 14362386518) (lf 100615582834835) (lf 100615582834835)) (lf 106115288703145) (lf 136904298930391) (lf 991285)) (node (node (lf 14966841503) (lf 15704662122) (lf 14966841503) (lf 14966841503)) (lf 69823350956087) (lf 140202833862875) (lf 70927023808577)) (node (node (lf 89464347826477860678565896) (lf 128655075131446) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630687899719) (lf 66527500754985) (lf 3424531))) (node (node (node (lf 647215) (lf 3309933) (lf 647215) (lf 647215)) (node (lf 132504104607913) (lf 138553901154406) (lf 132504104607913) (lf 132504104607913)) (lf 53331750412361) (lf 69826572574799)) (node (node (lf 7969822190145161576584) (lf 17046741118) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414164371881811994) (lf 1558297154224209946) (lf 1761463)) (node (node (lf 1306066984232058915) (lf 123155503644696) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 7084410014100092207262) (lf 106390194929471083827036192) (lf 141304359002337)) (node (node (lf 58827831894059) (lf 139650460008506) (lf 58827831894059) (lf 58827831894059)) (lf 99135754527527676485877828) (lf 128108608430249) (lf 3309867))) (node (node (node (lf 663569) (lf 3539321) (lf 663569) (lf 663569)) (lf 1396149973103861782) (lf 8855446076609906933904) (lf 140203773485231)) (node (node (lf 120409073901723) (lf 15033491552) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 68725718605909) (lf 8389501021)) (node (node (lf 6641602578041397330052) (lf 123156577386536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691389089) (lf 9445746397715736690848) (lf 9482770506747171700928)) (node (node (lf 1053944579064422562) (lf 126457259802696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 58829979623499) (lf 1925227) (lf 3375425)))) (node (node (node (node (lf 565253) (lf 3359063) (lf 565253) (lf 565253)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (lf 7315497029) (lf 110016824868412175078228012)) (node (node (lf 810733704834072708) (lf 12080685108) (lf 810733704834072708) (lf 810733704834072708)) (lf 66524816023605) (lf 66526426882121) (lf 141303419314385)) (node (node (lf 2214846487) (lf 13422960712) (lf 2214846487) (lf 2214846487)) (lf 9298023808194401697964) (lf 53332690034767) (lf 141304358887615)) (node (node (lf 127005338427555) (lf 136351522422836) (lf 127005338427555) (lf 127005338427555)) (lf 125907571876035) (lf 128108608413863) (lf 3195149))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (lf 7449862223) (lf 139104127590605)) (node (node (lf 18143619768341) (lf 15301640197) (lf 18143619768341) (lf 18143619768341)) (lf 136901614280873) (lf 123709622395033) (lf 827477)) (node (node (lf 53330676293661) (lf 16912449553) (lf 53330676293661) (lf 53330676293661)) (lf 69823216672799) (lf 122610245099679) (lf 70926889590897)) (node (node (lf 128104447402121) (lf 139650191573046) (lf 128104447402121) (lf 128104447402121)) (lf 56630687948871) (lf 66527500738633) (lf 3522841))) (node (node (node (lf 1695889) (lf 3408241) (lf 1695889) (lf 1695889)) (node (lf 8855301943827497287824) (lf 138554169589866) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 62128917192781) (lf 69826438291535)) (node (node (lf 50031738724379) (lf 10201653272) (lf 50031738724379) (lf 50031738724379)) (lf 103916399583387) (lf 122610245001371) (lf 13872528070709319761976)) (node (node (lf 93469629776035) (lf 131951596797976) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588483047582) (lf 123710025212065) (lf 141304358969537)) (node (node (lf 129204361732267) (lf 123158187999296) (lf 129204361732267) (lf 129204361732267)) (lf 128106595147973) (lf 136904835899593) (lf 3359031))) (node (node (node (lf 1712273) (lf 3359103) (lf 1712273) (lf 1712273)) (lf 12819308727) (lf 1761367) (lf 9372026984762365821102)) (node (node (lf 1286173) (lf 15436144742) (lf 1286173) (lf 1286173)) (lf 106115557187757) (lf 53332555767837) (lf 139104127525053)) (node (node (lf 1368103) (lf 131952670539816) (lf 1368103) (lf 1368103)) (lf 7121298999747529801888) (lf 130307766132901) (lf 3162371)) (node (node (lf 7315234859) (lf 138551887888456) (lf 7315234859) (lf 7315234859)) (lf 113813212455107) (lf 13355938164705535279146) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p1095578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eac02c4b3d815609e2586c6bf1245106658683d687fb18042fe841907f92ce632c801e965304f419a836c96470afc0e8479d85de0da23c0c79d00911dfe3c0877e96430fb448f4b0983aa076426984d101be03941fd83f7153d0c861c9842307550c7e190804f063d2c1e2368b2095d70c5c5754af9885a10a42c24ad395a62b6e286863f0e012b4e57987010e06143c5754abf885e0e92553c42f07552a2e03d807f124e24b425b85769193286c2d38a1c9153227431f8641115122ee49c8739128522b644e863d0c7622a644c805511430c5c382489d8e021c0c18a88998a162a9a44ac4bf0aed207e189826a903704542198b0690231abc3e8c2250d491ece432881087bb0ce458a43d98422015200fc3370e1d0076382870304d6046454c401b919a1ecc44a801d050e0f7436588a100361bcc00f889d0d820a2c45f85e11131007e37985a50d8a235436388c30d9222d400f80190fa222c435f88bf0bb2177c46488ad0ca20edc1ec859280371b1446a86c711861b2445a801f0036123c26184c1116222b445d86c310360edc293889d11521204584882115ce11f21eec01d119a1b2c45083dd113a1af414488d10eca22a21eec3dd0d96228414388b10d761afc46888bf0eca22a4148889915b605cc37d858687bb1ca445886bb0d7e234445f87610ea61d8c3b285df0b96232446a88bb115222b44618b3d094a0f7200ec8cd003a2b4a3cac5270ba30cdc388401d8f66225459187950fa2007426184c10ba222b445d88a910371b2c36386c51142230c46a8337076e1cf440cc527162a1f5656a8480836721c4411401d8582007400c86f30d961b1c2d288a1118622c435f88bf0bc2177c44c88ad03160edc2cb8abf03651f46160848f0de622c42498b388f2b1f5459187d10e521ecc44a879511621aec35f88d1117e1d843a987650bbe172c46488d5167e22a23cac72905821b2c36386c51142230c46a88b10a4e1aec35f88d1117e1d843b288c91152194419b870d07ba21fc44288ad0f2a1e343e787e3168209d444c817f15151f464588491165117463d988950582206426184c1116222b445d85d10fa1206637986c70d8a130c26088c311aa22c445688bb076e1f44293881909011e2e440881e8ba3206c3c585d115f12d0600e80190b662cea59fc8ad11860f7459ec33715f12cee12081b696731afc45685df117d2cde0b985dd0b0d2cd631e83190e052cbe18d8319165d2cce2d78b31876e164a597c63b00a92b4617e82688f672cbc568478980b21e243d946878e2a0db43438556965f2c8c0558af8965b11842ab4b0d9086220440547d58faa22ea584c4ed09fa2c944684af98d962282572cb0d08f90f7600f801908c216c43288ae507b91f4600f801b08fa13b427e88d10e0a0c4c58445d1901a1f4400f801d003216942e881b307ba22642308af89657197c3864b2991761d8c35d88d0964f18dc02a4b2586261c12591c6c911691f4e43887d2964318dc3574b1f8c762c1a1ecc3d910952c76328859295cb2b943874b1b8ca2169c2ca4b19876e120258bc35105c92c56293871096271c34588cadd10692c3e116806c961b20742ac8b0b8f1a20e22e8c01f003216942e883dd08c22322584c6c311392c1e31e80548f7b20fc3de4b05910a1e343f1827496071f7c44087f696031e344374aff90de21c43fd45d18ba2179c461818b11312bf619b827495f70c0c1724af98bce232256fcadf0e212bde3ca887f0e212bd618982ab07052bc618482e48fab1d8c578478f8f1e1f52579c64100a92bc646886bb11612bbe39a8aed8a421c42575c31500a92ba639c871095cf21f440d4ae595ba202a571c2b702e60722570c7330ca21b7c3878adf90d62b76440887e95b705cc13447cd90d21f32409c7590e010f661ec87918f22204a56cc62b0e0510fe1df8481087e164a56bc71715ab208c4388884901321a44044ad3913a1b0c4584ad1919a1ad44584acf86260e22566c88110852b2e2178054957b109455e4ac98b12161c218863900a92b1e2c4858708620e92562c6110bf92b0e21384e8958306c455fc84311021f3a55ec4270e012aee0ee82e6957302cc0588ab2956f09d42ca8ab58fca212643288489567063c0c887838f060002558c0f909c92abe0558276955b062c13a48199032207a555c7190e0520663ca88189553162c2c285e102ed2a9e2848054954b0c3454c487b8c0e183410a842700a91e7e02481450f3e21ec3e247ab8f561e1602487850f3d2a8e32685948eff1dfc0004aa1881a182a54fc00100921dfc43c879c953b21ac54dc8810fbd2a66319863100a92a5e2a084e0952b0bf41724a9386721c3a1e2c3c508120e5a3c1c0590f0621ec3d54a918f560162547c3930c092a3635a8a06951705cc02081cc950b2a14544c6b513b52a1654289b9052a1b7c543c6b514fd2a1654282950d6a26aa542c6df150716bc53cc6b5141529de53c8a7694fb0a7c4d34a7994f229f40b989a715030a944b44a7f941616bc5074a7d94f20a6414a817312d929ee53d8a19095e27c253dc49b093e27ca53cc28704d229de53a89a7053e261a53ac28f052a262a2d4c5a9149629542d38a628b5316a452285af149116a62d485bb14a529c65388a7394e6280c24d8a0694e7129c24a8a1894e328445118491147d29be35986b51411) (ReplayFast.packedGroup 6 0x7b4128824b01e60b940dc85a30c5a06ec02a8c2d82120e0a159c2b3070130ae259895083730b8c0f680f30b4606e42c340f387920f1c0794c2985fa0c0c606898e984f0e8c2c64c258c5a18142118584983304c4172481b8e06206c38246278c4e18a402a4c1783ca0b8a3d4c7a900b1304e10481f097fb1da4431c6b1142505760ae8a1110c62fd615b8bf690c705745c540f380da03cc17247a5809220cc3d240f381e60052279c4f31409057649188b3058a05745fe875f94261bde35c86bd17e905763648a0302ba27bc394875f0ede1d943b88a15141e284c503849908c2149c6098b49110e21fc432888110c620d434686f70aa1304e3af8a150ede283c605c6510d8e282a602c0ab051a09e4585848697fb0c0c381870507020e0c1078433022a015230cc765142630641628bf3181505760ae82b3858a0adc5fb8a1082bb30240ae85e317e6263c6128b8b12461bcc25e8c1317f105765c58c25141230241598bfd11de248c45986c70d8a17ac3798a0b142a12f4503815d046a095c50786190e72194460b4bf9980a0e0a0aec381070e0bf418082ff17f2053c175806702f605740e44c25981230845c546198c1e18645098c2386061c0a610c5eb183f130c37946118c22283260dc08b0216027a0bdc15b02f530266048a0918362e2a60ec455075e0fc260dcbf3131e1d946064c198d7a263a60bcb49171b2e343474c158082130c06b4c1386063032608c0ab12a1303e56a8b60981b1af45094c0b9412302635986b914221d945094c07831e1652602cbf905c9300e32c870c980307b41714bff873e16125fecbfb171505760ae81aa97f71b245014bf9824e04240a74bf78d6e263a159c2b30d962e2e5fb8a10904721c4411848290872e2c4214bf78d661adc5faca09131e2fce0b98ad097e30e8c2c24bef85d60b8c086887a97db01643d48796964f18e459345bd8b7a2d6a5f5c33905ad2fa6549870f17cf0cc44d34be580a2013c3214ba189c208540868abd00a90d6e0558ba117c10d661ad806706b12f8e5c78a9297c302ac250848497bf2efc3874bdd8a1a143c02a4bdb80a2014c18e4bd988c219342d886130d192f5e1368269022e0272563cac717ab009c2c44bd385222f461958274979f1afc4c74b0f806a2c3a5e5c5d90b192f263618bb18d8228225aec90700d92cbe36286cf14451ea643c87a896430e4c208491b91822cbc4cb481d949a1afc50946ed92462d943768bc9178e012c5e089230a0a24b424886c7126a11fc03f807911ba017c2768bcf123e0edc36289431796149c5d846ed8d8a13b45e386c71782012c282892d12462f245ae893909220174449805f009a250c45d86810a4e246c37c86ed17a2221443f8b2110e222041cc8a8f074a2074411883508fa130c2418553017e24425e8c6c7126a2f2449c865100962f04282892d16922f1a48dc6c7126a2f2449c89430ca2012c5e08505125a2f1c293805f00ba1a0445d84ed12462d7435f86c30e1a24c448a88830c562b3c43e87030c0e24743f582ed0612074c48d833105a92d7649c8491126a24dc32686c5128622ec293870d10fe220441a8bcb0aa6247c261891102822d7448e4bc997822f244914bcf8bbe0fcc1f8839f07a12c8603f8079110a21fc4388881104620d42408b69075e2c825e6c87110392f2e49c89431176149c5be4bc997522d925e3cb6d127a2f163648926977f2efc4434b5d8eca2b3c5ae4bc38d76248a5e0cb671245203e438880e8fd3200c3f44bbf9092164a5dec173038d2eee240859316f7212441247fd95161ff258ec5a7163a2dc43884b6989322dea2b4c64b16d1145e58086de8097012c02685170ad22e5a5dccb8f16b12ede4438bb38d262a2e43288628ad315a42a4807f00f6012c0268a8b009601345d94bb5876e11841eb4bb38ec6144a5d8cb9309012ea631a807f00fa1d845aac5d90d5d2a2e2bb85128ad315245aa854b0ad22ea45458b96975f05cc2e78588975b0cc43874ba996da24f4026804b16aa145c2608911124615a424789290d862454567891d17522eae3628942975314ac5d186cb122d2e9e32883b7174b1f543864ba381560a4c5b0833717432c2c13b4acf80fa01ec15d8ace973f09dc55c82748f5b1eb402c4b9d8b9216125cdc5c70dbd2e66588855290df05043a7855310de1b7a41ec83f10792d4600880f916a12e5e5b6893c972b05045b0855317271e2c41a4b918ca21c325c7c68d171b21fc5c5c88110b92e263408604970f19342c94b858e9611842578550908f0bb430787028f1b211c3c688850e192e0e2e58680970305042a94b7f831616525bec4a516f711842a845498a922de65b686c912792dde39d8337160a17425bac88516e721c43f14b71910a2dbe438884696db1ad44914b6b86721c5a5b4c64f0c0a24da2a4c92300be016c2a48b5f92461b145af4b0b904e20fc3f3486f961621ba2a4c5470a9214145b3c6bb12812d9635f893096c71b0c4914b618156120a5afc6b512792d76361891496b709043474b598c9e1c323cac73d0f292d5e176870696ab0134025851296a714143824b51882213aa576c33115d92d3e3aa870290031d5438047938f2620025a6c3b7169719642c94b498a4e1c325a3c6590b292d1615486de968702ac5a0c32b04ed1f7e3ef88810f712cfe3a987008f57)) (q (ReplayFast.packedGroup 6 0x147451a444d888611341f84b3383da2fba57dc45f08b21eaa0a7c12b029d2b86115822f02bd189e313860495a701ac224860d115e07ba487c44d08920e5a485c135017111de22184768aab05042aa4907889a0f42479c90111e5240e1988339134d240638888eb17cd23fe47589b916b226da47dc64d0bf523de09880fa91eb017c02d854691e727042e889a491df00945ea48eb86721c42474c4510d02239e033854691cb0094011826c91c70194030854691c31a5c34d860491bf2c2c13c48dd826a02ea022c0790089236e46d89690526251246dc2a305222522469c955015626ba463c25b041e080c30348bd80a203ea44dc15b113522e6195829106cd22be30282090c19229e0a082a306dd226e1028176912f0cac148818b04ea2c0c1b348918522062c0da8019093a2d82446c76b15a516be2d78ae090fb1cbc5a440159196005243cc8b711b921c645988da90d322ac446485b914621f241fc8d310f120ce45e8870905f233c434482b91ae216a413c8c7107d201645788329007227c41747f5912e20aa3f7c8c5104d1fae46088048fb3226c40147cb914e1fd21e4c8b90fdd05ee1a08afa80e3224c3f5403191221f62010c0210061005e00b87ca80db00940bd4047843e0f22022c021008d010e0108042807b0084022401980e20062014c071007900660148018807b00a401e400d801a01b2005c00b00d90026004806c802b240c00a48dd91e6005246dc8ef00292236474801490fb239400a487992160052438c8f7002921a6483801490b7243c00a483f92020052419c8eb002920be47180149057237c00a482791fe0052402c8fb0029200e47080148feb239c00a47ef91ea00523f5c8dd00291f6646d801480c7018c00a406180c2005201bc037002900d601a8014806300c400a47cb911a0052032c065002900ce019801480931fd40244059906601623d1c85b0f451e1e42d8786800321a4000479b90d21e6a3e4c8790f951e9e43887a6871f21f41c7415790fa055a043c87d010d1f0e43e882a8f7f21f43f5421d90060872092c80302491ede40187ee8f6b200c3df47b1907e20ba3d7c83f104d0e3e402838e843b1f6410e41578f92055a092c7c30249021e3da80868f4f1edc04340598f6201623d1c7af00b101263d380488f431e8402447878f460122000c78700012c862198054957300ac55c4ab3805a2aca546ca8d147d206e03d881a915b1da44564acf8e8a2f6248dc63512352afe39b8b38954f1934599488185923082231c2c91829050e0398142828b01cc0a2424380ea090a0c9c02d03250f0601783c0878700bc1e1403f80ee118a00cc019007d00f600c803c82f708140bd487f8eca308a432c2bb15a10f2603e83c890a30adc5f9484f8eca2b3a3f1c027157d1d7e0138aa688ef01fc23b43d1806e0f421e6c03707990f3e01b83ce8753009c1d440478062011a23cc07f08f111c603f847088eb01fc23a447380fe11ca04ec0230139027e011809e84b701f412d425980fa096212fc07d04bd098603e8260829b01ec0a6415380f6054a021c031008501160188044829f01ec0a740b9806602e20d4c0350351068e01a81a2817700cc05d43a5804e0e9212ec07d04b905f6012817c82a301ec0a841a7806a069a0d5c0350355069601a81a48757009c1d543a7804e0e9a1d6c027075905e6012817882ef00940bb46f78046306a339c42316410c8601383208b7f05940b781f08793080c12e429d89862542079c141053a0da2075c11b0a32014c193401d924622cc075834106860d1c50a80f30e52007412b85bf14260c0c382870307922c7c162850f14221cd450345bf84ae1ca4477892311661cac3978a11140e0b1436385e70b7e1bca00ec0f30e5203ac1a38a15124622cc50787330e5a1ce45088a13140e0b1400e40f381e628445fa80f31715186620584e081e7248c45982c501e6095c3b783c90ebd16fe26084bd008a073c0e88159035503ce1628923116603cc50387710dee284c00ec30318460074382898f17ba19045e445bb86062d4a079c2c50ebe283c30c80eb068226ac1a38a1506521b1c50586510d92280c293871510fe220441a888510e21f8c162892311660c0c00e8705131e13b45b489ef184203ca2d0ca090d66284200ec30317e60074381870515a22f94219816f00a90f26181881b07110ace35384450d5d057620586730c0903ce4a8828d155d03ae0ae80f313de0acc50580eb04ae283c2e086c7142103ae07989ef0566282c075815d0b4a1b1c2d08a110b7e28245718bf6856705742d28923116616c42da85ab141e28445048257058a1dbc1c0830105fe01545938af90d5d06ee432885081e703cc3638a1117ea03cc3638b8a8333010406c40f3985206ec0ae80f3142229fc12b8bf5070103ce162838104ae2fe2075c15d0b4a213c07589ef01e6282c3638a110b8216fc5078a0904ae1a9c31a886281e705742d28923116616c42da85ab141e284450482570d4e0b145938301070103ae614884f02ba1694477892311660acc12b824b04a2283c5fc82e505c61b1c50885bb141203cc0f8819902ce168c2c483c9074601b4075805497f305742d2892314fe28441628c210de612f45fc42b3909e0aca5fec60309d1213e30c8a1117ea30220ddc619142205745fe8a7e837321f442740f397de) (ReplayFast.packedGroup 6 0x32e6001831300e2330c15d882f19721c0a661c31319ae330c1c44cd7862604543824ccf8d7e1faa40dc81b19870aec6644cc1821e03f240dc7690626206c12b82550e0618d40bc82689037000c3b4831310360e225dec2b7177932e645b8bca996f09ac13782bf02f132c6293849117452f2e35987ea92370de4578431580060c52472c5270aa1235e3ab8700919f05342ba43158ed60c52465c0ab018123162f386f2916714ac5ac44f9952213e43c2412581c60cbc09248ab83de181a451c17f0399227e2958482804f04f43d540258a561c42011c51d0905001e270800588a21812001c0070006001466788cf1972009c0118025056209b2449c88501562dcc13d47cb861209ba013ccb7113e335c45588a30046001c0028003004a009c19587cb04de0c2466140279166224c0038003000a333c4678cd71156009c00a873b0d8a235a013cccf119e33040138cb09183125c5b048b3996e227c14388e4912732dc44f8cd71156008c0038005000600944628b730ff6333c467826d04de0afc17687d906ce090444988ca804f009c01285d90b11224e0038003000a227c011802504de224c01388b30d761afc41f88c112362f2a462c8a304ea333c4678cb7113e228c0118007000a000c012826d057e1f640c586c7118933b612084610d251e6e1a982e280531e6c0144ceb84620d7a674c1eb06a60baa3cec28906561e72673c64f0e1d30160c583b7180933963b785e50de50cfe19f80a7814e09da671c5210e22134c19480db05c933863c387f099a333444174cc1800e0014001887086e309b41b8826e84f31fa413c48039982200a66fc0b3090533662a184e099af001c001800519ae20fc66c8cdd9006336e361887099b3008c012831304dd335e01180250d62233c35e889f057609b2082c36d020a0d9a66ac60f16ad053e161814e999b1d643814531999a20ba1d9c5310765334e28e8b6899a31adc4014ccf8d6a22ca666c6b1107d332e0f58606999320bc663c6b510e1331612088b8998720fc35d88b299831af441f4cbf876e2e1a65ec497174532ee58c8b9316f932e64018cb78d8622ca65ac6bb107d32ce095815099631afc4604caf8e7a149c4794b2184d609a438187050136084c5904b698ea22da2323c62f0c5a01521b2c051009e191a061c18b01560edc2dc803b17c22094414878f0f6a1fa40da80c306ca09ea656c5e507e532ae1de83bf0f0532a618c831b00a92b2e381870106320c6c56543d98e061c042c3811b07b1329e23783f0994b0e441e84ca388de15e2650c6c31429327e17282eb040e0c9a64ec2e5040e0baa64dc2f517b1076e10d815503b5304e17282e90452304a64cc1730b0d325e12085c30d253256496800b001220ca649c8430d1d2b4615c8ad09923178c02083ee974b15fc2c084348caf002c00680328767195c1d98ba495e7143c38248ef96de2cc2450c771097a15242ef88ef111a143c4504315862e143c18a407780ee01d434948b78c7e2bca2a4c8b700f601fc2a48578862b0c5c627831517b922de03d807f0aed205e45b89271152285a01fc03f0092205a150c2a1053627a2637c2a318dd323e151814106d9323619c85ae8c3b18743474c8b8726108c1d34c6b866231aa644c3b707ad1e6e3cd87a08f4732241eb41458f4605125dfc5870b16177c1d24b2b8cbe0ed45df8b2a95f701dc57d4c898f16202a643c6c70d9626d2642c6050df21382641c33118370bbc60d4c8186621c423e3c7c709c131fe311858498f3162c5c5c89b0c15050e27a8c78823f154c2a8811f0286117c5c54c7d866203ce17780f298f711845b481070aad117622e86150d1931e606f84d28f8f04c427447a38f461f1a20dc5570836154a63bc7bf0ff131d6315870698e7311c548433d8c56162a19dc33d06762a42638c12b0a8d31be1988c6d85ea31ae0a08368922b2454004800d0016200a279c4fd09e531a600587d88f8b002c41740838106120a22bc7c51522050c22b85568fab14c43ea8b2a98cf2674328899898cb266c327899c98c71c14381864111313186293848298bf28f43278a3a960b2c143874c5798ae2a6444e4c5d93da0cac4df4c5b8ca2278a62cca490c9e291a62bc50b114131560f1860698a704f41b44035801a002401a4c518c5e162a418c5c90b0d186e30d845f0d19140602488310a012e86382870117421392627ca990e05313622486729897062c5bb4c498b9a16223dbc7b71115311e27f84fb0f09116e27d845a988b1184258855098871184327868c988324cc47e87aa830306043d44185831206143c1445b88b6154261fc5890b0a084c0bb4c3d95f211c261dc24106cd30e60c58b46986f296c23089f88fdb1fb44168c3596120b52619c11b0a2530c66188a07092627ca618c491093227ba617cad50e1930a63c9888a98470edc5dd4c218bb2161a60dc24105360d9a60ac5cb0bbe27da604c2c70de52fe619c827697eb2d844dc4bf3867a0cec3d54a9f81ca2a7a5f7c07700e6155a5f3ca3714361474515492992520034004800b07912f661208896862f1c04382831715312f5655e8397086210bc3804b8b8f0e1f1a5a4c9930a3a264214fcb49054a0a7c4b34b4992da0a844c5428f851e0a641508986851f259c147896896732ce45a48a290a5628625a4c5210a4e285a59cca43144e))) (q (q (ReplayFast.packedGroup 6 0x6160178caa805b00b40c24419893e10622dac5b51a690ffe1ff8d26911f1cf4637486f8e7a31aa427c74918d9206e4618c4090170a9c43746ed8e9a325a343c73d18f9116e252845a8ad3114456944578b6232fa0d7c6590e1d04863628ca080ff056c40d40798076002c004800d0fdd017e01d800b00120034434405d80762c3a01ac00b0069016e5098a6d18c2289201dc05f00ba016c01d8b6280970c0c382403b972e213c591891300761b2c148891680772e5c4278b6d127a1b245b6893d0d8e04843658917161a24c401d891f12461bb422b8885160215a40d9804b125a01fc03c89271a662f0c1f8894109862ea44888939035e2eaa2b4c03b123e2c34498804b125a16942ef893d0e9e1b7a22bcd4f172d06be05581410a4e1a1c6304121809624b46a0893d124612445e2407d801e05b45eb403b97822c34498803b17522e5a026c3b707ae344c405403b807601341e983a50726012c4968923094a115c4a181af00fa247449c875108c2017402d805f0ad2223c49488bb126e048449a88d90dda1b2447a84e091b324e4025892d08c200ec1cc893d08322f1a45dc05d00be00ec22b81af009a0f4c1d28a8f02421a02447c52109de2c4c2a84457835e2f0c4a08457172d10662e0841888af1bb459f4419954e0edc20c41af972e1b143768d55126e183c025892d035e24e203ec03b07a6013403e83a4883f1d9438042399622239203ec07d16be2e5c376804b125a183c6a88d55127224dc0d7c4610d8e24d42d881ae80fb2e5c03e8765178101f65af8b970076017402f807d04722a3c11ec6c70d0108e6025892d172e01f449c84610076248c25283990d8e24d411c85b107ae0edc5e2423996be250c025892d117624e44058add047101f6586893100fe01f45aa4239809624b449b8b791aae249a01dcb9700762f120d7c9390c9a012c496805d00b6017c4a188bb0d1a217c42e81b915ba17ec5ac83f50a361484695403b807624d4090c6c7172d01be44d82e2807700ec5868931009624b42c2860f1aa2355449c893708c216c43268cbf16de2184346874b11761b1449e403b961a24c42d28b79124e2db449e85d90bc2172c49c8913126a2eac1db804b125a118424c88d900de223c39c85270ca2344c41a885d101631ec2ab86930d1a0f6c1eb8239048208f420f803b035e1e142cc84571092048444387149aaf149c5ac4d55961a24c43158bc09aa7126458c4d51961a24c431a8bc096c72d8c48a484f923a213c5e04c438b8a310a6a7c04b125a1b1436586c91286245c3ca892696472c3449885e100fa01e40b98b2284f309e44264d4d8ede30226a5c15b02f13386184870685f3338417c4d41809635044964d49854a1b7a6a3c759164934ce1d7804b125a017402d805f124e0f4424083951a6535165b887149a8732b465283f09a83129c49147998f32006269fc17d02bd31862488c608b5b0a442d6818b0b2a34f642687e915f9208e41188849a771cf429085d09a1718943804687866e1cf441481b30f2620e44428686838f06ac0e3404b8096248a5b3c52b16311eae11d87aa967700ec1518b3a80972d9c0258763172d2d9619b8aae8a931034270404b972e1b14025407b8d862452025c549124612dc2608911097a34ec03f807b009615d428d8b651286247c4938ba90c5624e449b864f1a161b1c49a4d3b8e02012e282804a9a731d5c3824d3781f20ba269ac49f184534ce28d851d1a5534c60a08b989a5f03e42744d0b8b62342a696c6c11229036606c80d7011202ea695c4e1125134a61f88ca507e5349e31683a10c0a113c1cb4d2586120b8a691c7330e1934864d289d71872273a63bc1190fc6004404e48b9865622e463b82d49a3f07b43054d1784da09a408b8d169a3b09a468dc305060e015268cc26d04d2161c2c481170862345e10a80549a2b0b94175811b040e0152689cacd0b25344615f82c10085343e36189869a1b1ec44444d0b8942308a684c43302360152683cd030a1e2f7458f8d0586161c0a681c7050e020c3458f4d0195320c6c3824cff8c2a0fdc2fd4cfd922e002c004800d10b533ee3a189eb0e6e29b23a1c72b0e8627b23fac9110016003400487f499f3117c27d88e489ff04fc27f855299ef26344ce89910b620edc5dd864d133533d64b38999130e26744c58989132a09043a8889695970f943f147ab847e1eaa001c003159532a60018ca88caf000c32b48b7800622da323c0030c8d313e0018c4e87b3000c1ec4ba180062e82631c00318c5315e0018c56913b000c44e4035800600d218bc003062d2cce0018b3280c7000c03148e38006238a313c0030c4d018600180608067000c01940658006019201bc003006d2c9e0018b2697bb000c5ee4bd780062f5a58fc003163d22a600188a8911b000c4464aeb80062baa456c0031159226600188989593000c5644aa980062aa202ac00300a921ee001887a9533000c54c4aa580062a92679c64d184533c6295870c99df108c2074cd7841a0972661c10d01f530d63df87c3186932e60fb8216903708140f7407180e21d9466440718006206c1898063197201c415b825b041e1c0a590c09d04dd01c61898b25000601c4135811916412f2e5e5882e99730c4c65c870496432c8404e4cb980060c4c65c80711986313c40d8703116e10cc321821304d1) (ReplayFast.packedGroup 6 0x299c5298a5b1b5a36ce32c8bba9b63290c5008a1514b213f465d4daf94ce294c3c68a5a9b5b294c1db89fa9b5713a41708da98d9606a40af4da7864213a416e8707103936966d28a670e5e28f26d2c72d0e8a290a6d0ca670e62279a0dec1bd1b4214d46c98d9e9b471af43618a129b4334cc6cfcd7b1b3b1ac46cdc6bb1421366650786b514c5365e2c0806b00261b5c27084e50da6100417083a502be178c0d44d959446149c51f4d8d8a6a36346c9c7070e020c0c3be4d918a4e28da6c7c26904de0af404e4d8d9b1229a43598a4c837b01ac00983510a8234cc0de8d8d0bbe16042e585e10352057c1d282e10846139a6c6c5411a6620766c4881c9b171d1c3a289de9b131ae435d8a089b0f361c6c48951093a281a6c4c491092e255a6c3ca19140612a44a94d859492360e35f8a0e9b031aec5014d339aee10046994d7789ce0b7438341bd9aee16042a0835100d61b340de85e30352057c17084e4837b160400983a50bea108c27382e105ba057c0de82690b3d35fe35a898e9afb26a44dc89b7136a2b3c4d8459f8b3e1af46bdca691af31ad4509459f93421ac44cf43cd8b02004c1d284230852139c22982e1079a167c0af4d778a8235dc36685ed07c60f942b7839a932f2f244cb899e9aef1504009871f06420eac1d4842907be114a4cbc6b3132d35d655982749ae71ac448b4cdb99b624526b8c6b90fd52c3621986048c4f01542038626825b325c586408d825a023405d432580a2014c1924d6f894e12545218533144d2bce0b982b704e122363b58af3111906260c4865d0b2935a60058d688e871d0c4f4873114d50e761ce83ed08420e5a44ac0551ab2357224dc46f112904fe28e849b090100a609f814100512a7e06f8a9e98771d341528c3a9adb12b4255894e8e7f1cfc5334d6b84461aaa6b4c009001a20aa6b3c9ed0e9a299a107c6ad0d4a083c12c494192820b8a6b2c00d0012002c43c4d5f8966170c6af8d4484bb073c0e6820b04b9358e105825a9ac305d468b858a9abf2bfc36f4d5b858a0e041c18251022a01522dac6590b691bfe37f8d5a9abb026c1354d5b84d6026c58f46a18d421a6c10b4d5986220c3c02a4d5789ca1384078840700a93556290849d1745305e1858c169aa30ab468b4d4f840e07ca321c31304d21c0c59282130866190a6a2c7511a891e3632c878d168d35161208c8e9a8705941344d418e0a1c0431dc63b195107a60f4800a832f06840cb85f49a6b0ba409780fc86030c0417f80549a671c1c695c30d1a4f0c2c02a4d1d8e0a1c0418688b69a371d546804d038ece340a0c1c29103062bf25f5c8830f7e2faa68cc1e105c5342651f84ef146100ee01d8d089a2300ec6884d158076345268bc03b1a2d341e01d8d1c9a0700ec6834d018076340a67dc03b1a310c5601d8314800700ec0014ca9807632a245bc03b116d191e01d8646989f00ec62743d980760f625d0c03b1741318e01d8c62913b00ec44e431780760c5a599c03b1665189e01d8626801700ec005400980760022006c03b00192c9e01d8b2697bb00ec5ee4b1f80762c7a454c03b1151223601d888c95d700ec57548ad807622b244cc03b11312b2601d8ac8808700ec021403d807600f202ac03b00a921ee01d887a953300ec54c4aa580762a92660c2e905c604bc66047ad8a3a2c6206ec7a101ba1eb265fc03b19521c0c109826e8f8b00ec00687c496bb00ec2a0854316b932be01d8173193216242188d16995b299c19b89e6995726c40c58a3899430cdc13b4bdf8ca216c45ef45738ae615dc2158472992f00ec68d4c7d80762a643034c7b8076015444c840309c131be01d830d06160b7402a8899080e139a634c03b001a31a2636c03b195218d45f84c6b8d6a26ea60cc1371831315e19b833913d621944ea4c418e2a2f1e5b88594978b19446a28b1a97871cec5e0c3370e292eae3058605045607ba5d4c32b052a2e7a5cbc03b0a12142c6548c4e96f700ec680870096f333ec5344b6d80761d9462b4b65807618d45f883d890fb0b1436389990d92264443e898d0bd61bcc3b289a116c71aec4c7487d8d8a268c462899d076e19442d88593058a1b144d188c5133a1944424888710fa1bcc2f08b5f979e265a5aac84b0f5e12642938b1890fb1dc43b2899510fa268259fc527174d165e0c585b90b2d2316162876f1189121e1db84a108ae2dec243491f825a247a591c11102992c4e09b8b0f825e1392586c0f105d12b4e32c899a849309243554aa78266023a4a1cd430076070c0214199859206624a0c1d30bf924f632c85ac927300ec2f2846f097a33942b782c7058a010c49bccad07e20e443af4935892214742a8493185122d02496c289053625a2493c13306ad248e0278518923f023407d45ab8b56169c4fd46578076002432b491d941613de361899889e713cc50384f714511f7e0f382e28f471104210847487370c8427584e1021e10bc28c41538272118a0a8c15102a6044402080d4818312442d383b7073611843d18b18812b0a2424880ab012a050455787df0181245e01d800b001a002441f491387de0fc421483aa922301040e748f5845e00d601d80348187128406148d986c632ba45dc29316c9202e259880a8cf71ce46ab46798076042c02a45158cf201ac33d45118a22014428a411f97de047a061c2910185)) (q (ReplayFast.packedGroup 6 0x299c5138cf314b1218e35a88629af337fc7018d789c0b02640474e038d6237fa700cdf11bd60d74035867309c137fe5358a5d13fa288c52a81af076e2dc45a54dfd94c2184c5334deb8e4637aa6fdc9c1138e26944e189cd12d6030c4a54df9941a280c4d589ef141625442438a0e9bef20fc6fac6bb10e137ce4ee89d913c6115c4f34df180d219cc4094def85de0b5a5b1cb6314261b0c4d04b638d7a2d8a6f6c6bb142937ae36884e509c204bc339806b06ad0b4606882d09bd319cc1c9806495a72b4c4cc40f381e632026c5cd8b13ce1d2451e4de793ea26cc5238a451436121c4ac4de5857a09aa238c3e3085211c26f1c4a514311cae395882e9b4f062c55143759b4e0dd253eca7d13760a244f44a7d94ea29f26f0c9db052a26aa6efc735147922f65338a430e9629aa390c00d001222f41d54375903a1c8444e83750e0d1c8619084e1103a1c841ac86cb1bb5377666187069bb716846ecc6bf0d6a292a390c7210e011cfe39f8a6b0e5a298a3a1c08b0e85375e53289eb0ea229026d2cda514da299439c8a40864701440298322980b29b4532873b13d5223e4ff8a5f14ae28945328963090e26f23baca5312fe27ec4dc895f180a288239fc72b0e7d121e055848681e730a4447405d81e6004c3ba805d0b0234fc6e9800b01ee04dc2718673080e07b41d286070b9a176c3404dd3845a35de0f3815e9a7f0d4c1aa800a80bb1dd4079801307560c841d480531aee04dc005805d03ce374c2f5881d19c234fa6eac72d1b41374e40e8dd199c2265a6bbcd771039373e4bc8a45148e26cc0d78b71187132ae50689ab13b628245078a0b12e2193c2d6477581e632ac2c087750ce6353c00581371a9e2c3c005428f851e1b7a0f9c1f314213736388870f1b5619446de4dc9995233d61768cf50d6e36c63618a109adf1b0c4e24d4f846208a430347758eea35bc09b8d4e9adf138c0768d4f80160174114815e9957004c1d5832100a21dd25bcc76310391dce3b986aa959f35bc50a4a7b92d235144a447758eea204e09b812f09c51dd600780fb09d11d0e08580fa8e8326644c88995134626744c68b550351189e53d89fd1446126451f441f8e8629ac3a08a6c883329b452f878d14ad0a062308418837b115c4218ace835326644c8899b08ae26320cbc15f0da206a2079c1bd00d601a400985a516f216040cb840108162efc1d283e507ce17342f185db01e637241ae40f38d9e03cc46b8d9e84fb25ec4e689e3183626620f9c6bb14d103ce007832914e2367c38387011952204c39483571a9e057c0bf828104fa0c940f98a0f142203cc14f432581aa035c088809e83e707cc079829f056b1b0c4cf40f390e621dc424879301e62a8c4f2899b12fa306c4e740f3947227344f1899901e6256a0f9c6c3133906866558976832f2de42c081bd00d601a4009800f152e0d841ae81a1032e2efc15a805100a603ec273851b0a7614d4228860503e6057c0bf8281083e01442ef85e1008a176400785a51b6e36946d7832504d2027c3ba80d5091e189a3bacd870c4d0c966db8da5064a123c6d786278c4e1aec506878d1415189e6d88a26832f06f45bc806900d62a5c1b0835d0b020ca4313877508a218140cb83a31b93367c6e3caeb0e0d366e6ac8d97855609a20cbc013074a065c6cb4775834201ac0348013001e1b5c27380fb00a2013c0868109074a0f941f185e30ae2096c3838a710eea34cc1c48dc7050e366c53485af14c9366e5388d990b5e366a0d0c58100d6004c0ae85cd03420e946cbc15f00a607ca313c069037a01ac54b835d16f21604009800f065216942ed85c9115a0e94028805301f6139c28d853b0a6a114453886271a6607cc3a1871102be22140bf81b31b8e1e344fc8b19143d1d063a08a4286e71ad45064325864a0dcc06b807c96f306f403580690026003c1d5832100a203ec5bc83610d9606f403580690642003c00983ab00a203ec5bc835d1b3e362638383750e012de62a084e6969b291c50d8a45169a27d23a1c7431b9229a23a1c72b0e6a2902336c74316f10f365238659148906f60de8013079a17a62f285d907510f360de8013065216942f485db0b0217742e483a50846347c33683cd0a3614ec29a8a711b12338445687070e020b6c394815f02fe34cc56f8dc7053e1e3452e429f853e1b7a6c4cd331b8e367453489ff144a16d452f4d3394d6166635a8a14879b06f42f4866d0026176c1d284231a3e01442e485dd0b0201ac00783290b4a34cc6cb84e7079a0b8416e864b02be370c0d4834102fe1de46c488490b32371a3bcca6b0d6229b2336c5db0a8219b46cb83cc8bd306f400983ab06420ea402984290ba617a43bc4dcb94ba1e3452a4d89910e362453486b7134136263a1870e8ef313a427082dd0a7614d42a0845100d61c1c3bc83410db129366c48a4c9b931cbc51f477984b21de43554dc794f229526e2c6b71345370e035806904d209bc04e8ad1055e0d7a6a1c2bf1a8536de4ff8db714c9370615f8268949b293436089a09b7f29b45128527148136466c88a1a9b7b28e42938a1c9b57299c5108527147906f60de806b0026369c2ef85810b9617841d284231b5516665a3859913f236ee1db8a1e9b7329644f18a39143a25ec528895b0cf630a46a24db794da289452f8a4114ae2d5422b4db59442) (ReplayFast.packedGroup 6 0xddc134434b82521c742bb434980660a3c02e828f06e21604019842f0fc62b2c1f385e30bb60d241a5435980160d621a5cd4f085e1b44391834b1be2146408784eb08163852391c329059a0d5c493812901ae370c6af8d7e86b3331c3e243498e3a384c14fcb970a310176008840d00b90a3e1b88581006610bc14f81371c421c8c1a486c9051e14d42838505001a01541148223042e2d8c3658d5906b10a3e09b828e9af31d94454466d8cda1dcc51e873b13bd1dce39c873d13cd19b65218a670ea227b230cca1506bb1b0c4d143498e460dc4710839f00260a7c09b80330b0210bc71283490c322264282854700d60d740fb88a915d60dec10b46198652169430c873f1af1186619485a50c3219b42cf4619826e0d6430c83610a8e08c4111855b0ee50d2639183711c420e7c14f81370066146c2c0842f09da0ca429d8533001a11c411482231c5222646d0821706921bf46548b0f1c5622f47168a630e7228fa716c7370e66279a715cb23142229ac4fe8a63147e1c445888b7c9c53167c0198371085e0a7c29985190b02384a712c72306e200cc14f8581085e1b4c7128e089c4f22a46e14e25826e1b541ac861906c235642a382290446085c711c50700a91c8e391829e9c430a7c09b803306e2160421787e3177e176c3918d9f113214147108e089b430d641b088a915d60dec6d04e219952000c3be8d9b06f60d846d0c229042d0a7e019829f00220e4c02e4c059b42301270eca0d1c3a285270fc26f04d20abc04e466d9b3619b46bc4e1d835e282a709c119023609ba30cc0690c3135ae156826c835306a44ce4aff94be27fc5128a5708ae299214fc3710b0200cc21783290b4a1f8c5658bbf07be17342f185db1ad6367c282850b15fe0a7c4548aeb06f238361348e09964635fe15a8a1096471adc6bf47778d6a271214fca710efa370c0018d331b9a22144458b010f260a7c4e9898114c627a460d899e86ef0ddc1bc8576863f1ddc2bb812916460d7411682290446085c18f80971b93057c0314495895a12544a94d6b885e2efc6b588990a0a1b446f88dc89bef1ad44398a0d141e282c4b889ab1092369a6f8c7591151372622483570452088c6e482169b87362435a8a3f14c61d444f44d89941e281c3a889da9abf1ad45078a0712e225444ed82a7854e357a6b5c42f177e367a649c2af04d92e0e228800c961f08c46b5472f8e5e290439e89ea8e5f1cc439789de95ff14c436b848d0ce604cc30cc06b06c114c6246891f09d5017602e84ea889301a4097867309d50dc601983210ebe004402e881d0a0a13ac09b87231bb61b24147c54700d61b2c1b0405d821e04bc07d4033851e00cc30c805d18ea0c2c18682db00aa108c305405d851e18646a7803300ba2c3c09b844906e2177c1cf8cc886e32c3c09b828f0c32353c57f805d1c1e1814228800d06e214c2587c28f0c32353c2c0803300ba152455884e1161e21c40328407177e1ad43e24aff8e4600cc147805d0a922ac46fb48eb992e09ba30cc033051e017419088131a5e138430c86050e4a114400683a900ca3324395c5e50baa1a0230cc231151e018a298c0090a610dc62ec8b8280670a3c1b88d4f00ba00cc09b8569001a0dd42ef81371c2500ce14783711a9e017419485a50a920dd41f283df0bc60e8c2ef85db161e186443880330fb220bc00a848d10f237dc24a8c750e02371c1768ca90e5221a414f8aff1875186630c800886eb383c1ba83a486e30a3c02e83708e432b7447543718642204c1b887210ad21382390c3210e4213a21bac05317550dc61188604851f0dc4147870705ba0c2c1868055084613a2147c05d06ea16041b88e091be2169414785d90b9617842ef8e0f0e561b2c1af8adf90ca2d8a3bccda70e8f2dc40d7472b9a5e0d441a38a9700be33f4006891700f231a441380151b4e09043a3864d0c26324a147c05d06ea16041b88e091be20ca42d28d891c1a0d0470e8dd50a361cac2248de9199200341d084e90a6a0b8416e80f114e2370c02a821704a207cc3bc8adf051d38766ea853b1c2700340048cc89c1b36246f88e0d06bd38260358229044619cc69784e900c60b7407883a11c113836706859e889300242248d2e9c1b16046c48dd50a36386c70683a31c25383636b8e0f1a5e20bc36a8e0c9c370e84709c27f1a0d38364158879104e20142da87ee9bab2ac46f484e09b1337c41a98d890a822d740068009198d36261a98df1156237a454b8e1286e337546c48e0d1baa37c41ba85811c2e0d84035867306e213a26becda51bda1c44442888716de2a2c70c8d7d0d7628345058c3912e1386652f89bd14ae30e44c14ded9bda29b21b8c74306e22d8a690c9cd1a4225aa70bc6cb1b3d1cae20f85351ad20034004872b122d38560048e13922e1ac43e24e11893e12544f74e079c0e285239fc73f14da29a43998a6498cb31944d14e0f88460e4c1d24e0d8d8a367a700ca3d147228ec4d88da712ed37d66ac826e9bd737d448b4dd59be20ca46f5835d00d619cc700851b1baa1c0438384e90e520bb406d86e11a661c4444187bf1c161ad416b89c49c170b5c4e94e09842e01526eacdf11bd60d74035867306b20dd42c086cb04fe13a43a1826d0b3d36866d08dd50e8e27b2703ca010926289a701ca1513de283c5018a0b076e2f7a679ca611402)))) (q (q (q (ReplayFast.packedGroup 6 0x136406815d1bb6367c380870718aa1ca42d2857110ee28fc5358a5d14aa19644fe89d3073216947078a11094a01342ee88ad130227a47178bad110a2dbc61c8d6b8dae26ea026ca550cb227f44e982ed0b4a298c230804d144613a427080db0a361b5c5ac8beb137521de53587290ed638bc70784e68ae320340ae8ddb1b3e1c04383887718aa1ca42d285710bba22b42cc86b5138a27bc4b88a0713b60cc415284af0a2e38722dac9dd13c616d44ec4877901a376c6cf87010e0e315439487670ed617d42c08e0f074a2f6c27388770d6a27146d08e0290ef04c46b544e78a6613820aecddb1b3e1c1c62a84e70b92173c0ae898114c621dc1898d7e90ef1c1c17687010e5227a412089d31c1e1b5430589bb03a622e20aec4e71bb6173c2e4880d1b3e1c043838c550b4a05742b8c77d06262c8a0aec70705da1c04394876b02b90dd61988c3a82bb057470783a506ea1b5470d860500a210a400785390c9615c4247859910ee1ad46f086de90ef21ac43b8add0f262fa44b589d11382269419b8c3a89cf376c4068d9f0e0e315470c85dd09cd38ce6408c370e193866380870718aa17d470788e08ba738645b885d286e328e44e4837113bd33d67178a6a8b6b149c2da49278e2203ac32c8dc891ff23fc67a89ce8a2f145c44243e793a6249c1f34c5d98ba275a717c9d31bfe0cc44f44dc9939a0cc44f14dbb9b2a29aa67acb5913a1001e2058006991b091c10b4a85853232320f4c1e915090016205800498b7149c4e34c3798b6279a156c2ad04d1139e70783a506ea18143058d7100a2003c27380690d012a1630388f51b921a02406cddb1b3e37c438087071002235c3948e2f0da238c4367871b09c2108c65486cd01b60bb41cc85a519ea189c4068a85035321cc42486b703510f5e52889f9186e36ec1eb4cf58bc633d2718c4e509d215043394e2f9b3e1c0438d8d9f0e0e1c0427284e1021a108c02a82070e3231f2406c62713a627f451f8a551446298c4f489bb08c20edc19583d7101a1efc7054e2b94722cc44f94bb5931a26545da899899b328745b0895a92bb287c5b0895c99131adc4ca4c55874632a470442018d26080434644a3892a288c508849712c1125624a8a0309462542331c54300d2336427284230ce6198c62a4c2d935226c44d6846119110b360868c2c819f0b340674e2993522c644da4c89935232244da4e259416280c5038d5313dd388604c8df492572fbc4954e1b9c1e0dd46b8800a9c2b35bc4c44da193560cac4ed4d7389fa28e2273c0fb03d211442734d718c0a08ac30540f58012245c0058d70818f031c07a80608ae3139c2b8812701f5357e4e0833713491ede3db82d498ab03b407a8c5500a904c6270813109d1315662a806099931d0c1374cc7944a295c58c89fe98df1d9c3804b83867226aa098c1310e852b7e51f89610952284253aca7514fa261a493c33913751c964ea833913791a8e1f283e30add174e4ea8a5714be26f432c8a928ad3272c19889e086f7275419889ea86e319645d640eb939e0cc44f240c7801203ea02ec5d3075100ce019842f00ba031c1b8877901d60dec2c086cb0d8a15a4351835f10fe2b7a38fc71f0ca2193c528471f94a6196452d46a38d46325c1858b628ad32264493805486f70174063803306f620741d3c30b0dc21c0a1bdc89910390dc6019842f018e0dc42c08bbe86e31d7c01942e18bb217941d340c780ba00cc21784ed0652031c1c983910ef203ac6ed8581073e367c44c85050616318c3518729001a15a423c871f06e21df41bd821705c213ac28d8e2a8e3f1c9438f84528ad3031c02e877901d6376c2c080331b3e226418586a3001a318c394839f07220e4c19485a50b9222b45a7856906be14ec70d8b231bfd1a8e1148223042d15a627582e105ba085c3518568924f04644758b628ef30e4c3058d4f151e0b84275813717051c961a9854100191a660f2860a8ad31a8410b8b0f0d321126229800c851f0d7c075c1370891031e0198acb00ba16943af87e30b020f7c2e685e30bb6031c14780ea86af353c0f286070c16102c340428f8a0a367a075c75f085e0dc4075428380ca1a02075c3571a9e1c8c07582830816182c17084ea8507353c36c848d0266195a075c34f0682097c141828f0a3203ac078811909d60ba4047840b03da35cc417435786960ca41ab8b2307cf29ac52e898114aa298c3bc89ba86e310bc7098d070a32000c1bc877c86af0d043be8d9f069322641858c62818f00cc3af87e30bc60f8c2c08acb018e0172147c89918de079410b40c7885e0a3c29b8505018d0c7e0f08cc8818f2d8c1a38351192e341c13782cf0e3a031c2bb428f851e1d7a14fc1e1105d0a3e1478b6311320c2c38e8c62851f10bc70985190e3a000a02ec033085e0dc42c0828f1a9e01745df829e80bb004c02e8569026e003214fc03315960d2414783711a9e160421787e307be0f8c2e685db0e460a7c283850500aa0d5c5b18d9b063e0f9a391c4d90c0a114434043e784fe09b214fc581085e1f8c56583df0b9a176c14f835786c204cc24686d8853f0a7c704434b8e52107c454866c853f366c709877d053d0d2614783710b0200cc217834b00ba2efc1a4434b89b21c943024349851e0dc42c08033085e01741a485050fc62b2c1f18d4f16c61b441a583571ab2) (ReplayFast.packedGroup 6 0x37543398c8b178e078403585810cc50c7e00c81e508460b840198c050b3e0bfc600419780ba1b140cb419f933a1b0c5074197803201740af87290e02167462684e901e234bc28d831f178e065c6d28533149a16942f085df0d96011437386e9013e023406a8775111e1cb40cece0719e5057e02e8019063e06740cf815f09c213946ea8b210ce60b7c5e3830b042201ac52686638bc236a20afc05d101e057a2f4cbb70e19106650d89f5149e2d345aa8a3684b7294453089f9143e28ec38f81e996aa2cc20afc05d0d8a006402e819f033a3134274831f03d20b7c526851b0b4a16042e5815f02fe096c35e841884b7268c4cc878d1335067e0ce805d00320c7c0198707033e375468c8b20833f313469787c7033e150440187df0015067e62684e901e21f1c697851b033e07a417181e103ce002c29d85350d8e293437083990b4a17842ef86cb04b601146f6809f150a02ec37386e90e3e03541c0870d1c6a36e20f4cc4d1a5e200a0cfc5d91499067602e8019033a17a455884e109ca355c07b82df04221b1421182e1081600642cf819f03d1167e21182e10816018c2cf86068bd30174407859d833a00cc00c86630b3a17a4190859d803201742ef859c833b006418f803318021c1c0ce8ab11005167e340872b0b96322a0cec05d0d8a00cc00c8c01033a167c2f4cd2f18a9167e26f82e4833b065c02e85cb0bbe383c19141978bd201762cf801900ba065c0ce46639a3e137c573419d864206722cfc31f0e0e167a0cbc05d063e0064331819d0846065a331cc750b3d1676707819d89d20b7c30541979a56167a0cac195046505f638f870c80bb017418f899680bb017400c831f0b4a16040be819d0bba176c0cb8c570e021c1c394830b1642383c27482df02be05fc28d86191646372a0cbc0190cc6065c2a085370e3611c4570419789c22c8433981e100d6065a0cec01902fa160402e831f0b3a167c6c9870706162c8429a85330a72067436c4b2189c2139421180f100a9175e4db833713c9167600c817d00ba0c7c2ce84e10e361c042cf459d9c6203c42c084230ce6015403581e1032e178c707417d80320c7c6ea8c4d1a5e334202ec59d00ba05f21d4cb590c9e2e320bec59d00320c7c1d583a90642014c2eb8d2f0f8e13840be86cd179636340cfcb21033e002a2cec5cd0032160418f8e0f1a5e13a42ce859f0e0e0b7c0af8cdc9b7336e452c4e3587ae22126dcca531bce36e259fc9f914b62cfc51d4cad995a26e26f3c9e3066e26d26e7cd81144935de71489ac98af0c7c2cf4ae783da0baa3afc9b313c20cdc6e743e59bce292218fc01900660f94217875f0fc6325c2c085df05c60b9413780f9063e19e21f2c01900662b9c62b83e5091635dc37384c48917122c2704d7798ae0f941d48581003200cc5738d2f1aee1bc42608bd6819709bc065826898af00646708c5710392b860058b2115c20884355419d80160674590493d941625c44ed8a0d127a26aa70dc0f70a72138a62bc01900662b9c69785811aee17642e585e10bbe2efc432804500a2315c36584e10f8e1b243748cb301b22f5a70cc6bb1415315e4328d2f19c21b142738de3180a1b2c6f68df71bd20cdc62b86bb13b537de6f6871f1c061c3c35d888516de2bfa6f4c9ab0d7626f26bbc01919c2367a590cd7700152b4617e8ad11641378e68f80651bc318146b8868095cf108c1908c970b020b8c17288eb01f219e40f281e11bd10066573826d0ebe203c00c4dd78ad2373a6c5ca4f1ae71afc50a48e780d6239a62ac06300ca018407a4c2d8ca216b2573c81d04db09b400c85df0fc6203e370870087af203c5b78e0107ae2d2c5a38ae71b5a2882573cb6f101e30b4573818b076e25ca618c9d714b2299c4c289ed17b226fa3bac9fb144226744af84a10ee930ae4b38b7f130d2e264b3898b0ae2261a191cd71000e2e22136c0190b022efc2ef8e0f0fc616041918b630bbe383c2c082bb026209b2191c32316c604c41374bc78b9617541d44ae793f2369c4b74acf93961afc4e24acb9b16375a542cc3113e2378c50140899ae6295a026c26f04d20b0404e40198b4a376c2c0804d1596367c28287e307be17342f185db00320d2c0448a11056a298c5358a550ca226044e98505085e000c3be8d9b1376062c5e38a9281133824282850b113210bc00183190efa366c5428df504d20a1c15c809d0112123429d853f09b200246b88ae70a362b3c47f888516de1ad46158e0095cf37dc36f4a859b3629c43bb86b5142a282c5078971150a26aa00ccddb009a367c3f185db0bc617341e985050b020e642d28df10d9e29c46e18ae7120a24ec4e98a5514c6260451f89e9144600643cbc6d113750066120818b05220cac2b887e50fce2dcc3c788490f5e1fec0da8b29191e006421f85950f2e19543d44ae79be222642768a890eee2f4c59183190da209bc0488ae697a735240ae4ae790da21ac5738a9b08fa282c56ac9710ae226aa43bc7931835203651f89fd14d6189c5118dbb162a2b5458c457183162f4a0aec6b512e101366ed880d1b3e1c04383804d0b9205743be83131c1105766ed804d101a05746cf87010e0e1ca43b585cf0b920bb42b889d314ba29ac531898113d2193c5d6888b0f26331436a89ba8ae31ddc2cc86b5141a276c50789710662193c61d8c291759)) (q (ReplayFast.packedGroup 6 0x19ca399c6990d47137464e444993f212bc51d41e183ba1122013c007085e009c0f085d58b9617541d645798d86262a0f0c1e10d8a009a166c6c313290786003842f004e053c0f0803309b215e41d683ab0bd60b322bcc02703c2001c217814f09b200cc2c085e1059a2efa26ccda5069619b2166c0130e52136428285070a6a157c5658c0500aa378428a82cc83c3009c36481e08a8329644c28a6113da26fc4eb8da7156a15c2238c97f14a626e40c58dae88b70c0417341e1804e1b140f0437f8d7e2922113c5a50bc2177c542837f044e389436183d799ee2662113ca85044e20940d987b3109220e45da8c4d1c561b0c5b489ee86ff28845018a1913e225cc4ee8b7d08c209045d9883a844f294c6d68bba83c3009c11381e106fa1b84001437d97922d7a1a5c7651139078600382270a0a22641a5801311ce0784013851b085e16942c085cb0bc2177c391819d0e3e0df40fb870d110a06cc6bc825f042e32a43a086c31c490df600382271132136c0198c9c8697001c26d80330695089e40e81e1004e001c26c851b085e172c2ef822711d218141eb83a48697327400c4227804e177c2f085cb03c2001c26c851b085e00cc2d285070a6a14e42ae855f074a01546f0800d0026067428a817d110a2dbc57f8227059a1b2c6fb86bb1b423482166c2470d960e140d382070465089e2f08bca83c3009c003842f029f17642f283ac818b270c4b789f7135215c44ec4027800e367c282814f0a7a009c394834a804f0b340a7853d0066001c6cf889903c22e3401385050a16146c21784ed1bb600441cf86d30b0217d40628b23147e284453189fd14d62df4588817c818b03143be8002818b09145758217044e2bcc15b8bbd013a03141bf42558d6a283a0a7c027000e367c282850b11320784217803304aa1ca41be8003029e1b341a5c89d0fbd053e39485ef069628fc531875113d209440a7434b8e52116c45e85410a860034122834b029f2bac1c2814f0701116e3998dde86fb1ca400385051c4d0d2e644874f0e96279a12acddb004e001c6cf8505059a078428d84ed07320e7c12a86cd050329c41408a3f1422288c52a8a63197627f2140c6b5141e28344f78a0714060a045054255800e367c282802704aa1df4170c0031c11095616680071b3e14144738033085e0784009824903ee160444c8aeb1152085c1be8e0c8493136c68a4027800e367c2828249004e22b43ef40279bb60b341248033000e136c6cf889903c209545c682e1043207e4282851b09da16941cf85c9115a0d2c4668905127628fc5088a6b14aa27f44f48927094a2cac444883d08b613fc0138552869717246cf88ad0bba07841cf82cd0066001c26d889904aa2e3417085050a3616941a58927110a1ad4580897113de281c4ed84af1a910d2e124859885c30c2c55d42558492001c6cf850511320b340f084db085e00cc1a587290fbe2bac12a838505c231c2124c0071b3e141444c81e10a82150c3aa8471001a19bc124434b9bb629c428d85a5073e17742e488ad193a2b844358cf517a62a22166c1e10026001c26c851b085e13b40198a8f154200146b8864b15962e34006854302560b345d5804f040e080c28c85791bb629c42d2839f15b20d2c3be837f050e34cc386888511122c0441e86df151a1544531846113f915e64708702859b079444c8d9e83c3001c26d842f0066345400c405d83c20baa003c05d07261a8c40784e10d461b1452687490a3601741c980070d4600cc600806b00ce0b342a3881d0b4a16041cf85cb0bc20e845b185790dae37b46d288ff110a2dbc69089031af915e615d8d5904d10b3640e8c010726004c008839f074201ac23985e10b960b3428a84e911ee013c0fa826104661b2c0d342cd89d21dc447b82cd02121bc42bc4c018a362b2c5c683d787ae20725c6c53b0a7e00321ebc5e11b4a0f5a33fc4510cfd2b2e29a8539001929363a4805d07261a8c01984e90f8e03c46008c150e5236945658541001a2e345db8a4c982b1a8c3628c14989b37cc4f24c15980201741c987c70e92001c3518c1500d61b242a34c1587261f1c28d800d0a7620742f083d78d961b1c6f6817d110a222441e881d0b4a2dbc7008399073e2a141eb8a53182a282c0448b7c976f0bf415d8bb6980301741c9800700661a8c3a48c010bc22072600c3930f8e14d400686c509d203c440e8bcb8026172c1d086cb0a2a069c02a81dd04662f1e10682e2976f0b8c10f8380971b16041d0859f8602167c02a47498d461d245c642cd859a23da3a4c7610e011cbe3978a6d14861d244f64b8d8d462d362ec881c832f1c3432c819681db35645a6826f04d203b415c809c969b330c66446a380ba0e4c00886a31b3e13a43e38ddc964327bc2578a0695c32b743c589271402289c52c8e071631265e4d58b3d12a1249e493870c91df298c39d89e8900738b46b347df8fbe29ac4f4873d147d1f7e3ef87370e6a277a3efca430e9e27b23baca1114461cae1db849317751a8e02e839309d203c46cf8dd10742349c3834673992e0b8a331c711032e2d64656459f83ba32322cec9bb066e27a2255c4ab13e50c7e14a829912d90b8622184510d55065e4f285d1136d057e4778884800f1f1c0038d710019017600c805d02be1ca4380819715621384590842305c21b146d2831f0d46) (ReplayFast.packedGroup 6 0xc7c44181b90bfe0dca18fc31f02f911266cf815f116e0c3407881ff0c561c7c3078b2314aa297417482e503a60ca42fe81af075b06ec443431f8a3613920ffcd9f006618d40af8e0903fe162c0ba816d11322eac63a8407195107fe7048d9f095618d40af88ad0bb617742d285310d6a282c18f84d903fe196450641ff8b4a17742ed88ad075a09cc25586350d0a1bd4019857b09961b7c36b858b02ea226438087070d3e32a420a8ba507ea07fc4be82a513c907fe224888511062dbc0dc85950bf618040ff81d703b2188442a87c903260a942da89de8893249c5d683710a4e27721d6c96b13820eb46a4431f898a167432c897d136e2794224831f0ae22a7436f459d97d222145b787490b2914c66cf863502be22b42ed85dd0b4a29544e9898113d229747178331035e22145b985711ad5136636b8626899721ac56e8bad124e277c29386d713b913166908b7106b112ae31a850518dd11e620682e10a9213ac087864688a715fc3168d1684e3026c13843e394460f162498a10875b21cc42489c3139a273c32c8b310dae271a019c57d00650eae388870d195a19446f343978e3e1c3a17fc2ff0693082417142818b3a29aa0d2c1a5152d057e0038d9f02be162c1c8828106920b841a5889918ea0c3402a84071a5e378a1a5c21106ae1ccc63a43498bba1a5c150c89b0c0d0a061a4870082d70c2c44c415f9a66057c38f8d9f000e16942c5839714aa05ac2f1816702e227f444c87011b261c1c1868055069620bc558851b0a661dd20b5c39714ba29546cf80070b160e440af85150b4a17d444d82a11b262264108816b18c634dc3be8281105d0a864c083911136267c28287010e0e1dac186830b04c227a4150805502ee0eac2348159137610d420083a7069e0d34005434b85a2100c2b28ba48503226c0bb82111a6e0a041a58345068600320afc15f1b3e29ac003858b072237120afcd9f000e162c1c88d03115a1f7c2ed85dd0b4a0e5c52a8a5d130227f44f4899f0cb20a841d589bb0dae3654511815f0e190eae0c58d3d18710e9e175823301ee002a1cbcd9f000e162c591839199c205d444c434b82ee084403742e1881a0e5c302844f1bc10b4627284e101e2100c02a428581f22ac464e82e509d6083408d84250a310a061e2806484db0ae444a425f80121f12113c667199508362818e2283ef102c3328604834b1024032414f80a6248a07dcb21094e12aa076ce131c3d025617282e9045207c202ec211064d006652a8b4b14b9001e003842f0066175400c86cd0065009e00680f709d500666ed80071b3e1414019805d0032009c1c984eb002210bc2c085c91c12000c076877c80bb376c0038d9f11320c2c282850b006610bc2c085c90b9a318c1d2877d00222b447044033812a1b1402e80950696009c003842f00660eb41d585eb029e0c8427585050a1600442d284d9034a03ec0348de10d9607dc35f893d142907de6eb8a4e834b001c04a805d074e226204ac0331bb5017640e8033812a1b1400380330a0a0174136839f004e0254285839309d61b24217814f0696178400880fb00ce097c009806911321604276839909b237840fb821719521d0430c871f044e1b0c5038527140500ce04a86c5000e10bc013858100ba09b41c9839f012a053c36485e10026004401985a509d6043c07d80550a3201a403381271bc207dc0d287710ae61bc41c1820d070d0696602825f042e0bb43658c310ba637dc35d89031389033e37386e10ae5025606780071b3e226402e826d012a2a3c55082071555025606786d100ba09b41cf8033000e009c6cf850b0a0a0e4c275891f002203ec09386cf1be206942fa84c500ce01a444c80130b0207dc33e87270dfa363c10b809f038a03445918a11165e274c4f489bb12c2267c51f832b012906963aa82e0819f01741368011000e367c2858393004e13ac07d806700d2141444c839f0026160421784ed07320f8c3ef80cf034a37843be828100062c8c6dd41a5800e367c282805d04da0e7c06784c5085e1604009839311320044285802709d603ec034806707c6049c48f80330bba01140d286d9050a0e4404f82d0872332a470f40cf800e10bc2c0805d04da004c1c9839f1b3e2264008850b004e13ac07d806900ce0f8c093891f01b614141c885310dae132c065809f019d0f8e4568aeb0bea37841288cb8819f1f7c06785dd0efa1c0c1768b2314aa29ac53189d313d226ec3288beb17590f7e4818c5c86b3273c4eb89cd13822afc4d240cf808a033a065cca9019507864b98a1d16fe26b202ec3590d8a001c0198d9f1132305c01980071b3e226464e84dd06b207846cf83e307be001c44c830b004e10bc0198aab05c6114c0ee805c83c3367c003889906b214143508027085e00cc70783a508f20e4427580f706162aac0f082e28d47281c23089ee86b316040138007085e0d642ef8bbf1c1e0044275810f00aa167c5b1830b0dc2318a2cfcc9700990d663508581004e001c21780331b3e226428585050616318c3be859f0d460f7c1f187330a2a0d6402ec39f16a20172351ce0f074a11e434c83910a2a13ac22980f700190d66351845280bb0d6407b805d00c11a862ec8581004e001c21785db1c1e0e941c884eb021e03dc02a8d9f0616318c34f869703c21a823a4c971031626aa339c8eb040a))) (q (q (ReplayFast.packedGroup 6 0x276c4f789ab123e25c20b3c62b0e01031e06387290032367c0b381f5151a389c2f741f583ea176c6ed41f58032031c3948d9f02ce17cc0198c630c6a22f4400416782ce178c6ed41679b3e031c394801902ce2a3471385ec83e718fc284870082cf17746ed40c7818e059c0f94029894a118452a864d127624144668a2316620edc4258b6f17761e4441e88610a5214941ed869308ba0804014823b18e615620b3c0c7003223a40b38a8d147e298c6ed83d50bc627f423081ad1be227a452a8a5d0c9a274c49d88cd0b4a07d45528a230c4e2cc41db884510962dbc3df8791107a21841ed868d08ba0804014860f0ab213b4272870701b60bb470543d5818e26044748ddb003237c44f4816713a6297453185a50da20bbe52a89bb10ee2ad46d341679bb600cc06389d311d2298c52a80191b3e18ac6f8858b13d203744cf82ef02ce26045ec879682cf18ac2c58a3b02ce22645d58407153907d64f4832b0f2d06a644c86f9154d031e6cf8019018e2aac38c8ba0818f367c00c88e907aa376c6f8803315562e8427284e1035229cc591871d14ea1bec08683191952162c1308c7b080205b40d381f50466031a53ac707116e15fc53a4ae194a62b464f389b90ae225fa55dca5113ca26dc2b8897c94e71b4400c41a980322aac6cf84e511d20f545468ddb154a29cc5d08df1006616942f186d1035205cc2c588b70df629d6085826e835329d40d486de9557367c6ed8033113219045918aa782ea162a552c6cf00310f566cf88e907aa17bc31580330b1603745914a9d98ea1394108810d00a90f566cf8ddb006618ac1ea858a951b14143ab8ba09513343c4d54a4d841a139251dc17118a127c61fa88fa93530ef455c493d880e2c32491c43309c121de43b8a54923f0edc47bc571156a165a477c355050a0182474cddb006600646cf863510022d3c45ec8990422162a44ec74904ea26aa44ac60700fe162a31ec7551a36226431e8d0490ef15c44dd48558a0a2e82417ca451632286a407c9cd138e2c644e147dd9416280c59889ee8fb70d4c59980628f9b2a6c13d47c9813637923e2cd1704de026c16747b386aa34fc006800910e112ce54c850b154a1c12256c4b3095a281a222c7a308ea1114302463383ca34da122c633008e091463e860b08961a023bac0f117fa04b2399c2b7062622640b7826886e3316c1b846f18652349236ccb9716f51a86088811304d51a7e28184690add1a6e35c8a248d2f05e40ad85308cfb1c1434d87068cbf08a417245ff87ea138a2eac7e904f5174e0ee82e2870b003464a421786020d0c1c241e39a5e21c20b1c16303c6085a2dac11900a916761428aa7001114c609684070c15136620681f7044e009a096c12d00a90d3e32f83bf0b250d361a7834d04bd01d664b840280e701cc03a836c8997002463444b58876164a224cca90e0d100e17282e301e2079402a43e79132355a1e2c40708690bde3c282f918a62a420ffc2051a95006600c8dda824f049c0c9c1090299057e6b68951096a27ba070c0531ac1006600c8d3281bb03740c940199b3e006439488a90fbe12ac40188ee8033367c01981ff02be0064315858b01c2295453189d30ca20bdc2f1816702e227f45d58899080e31d43808dc700aa1df44f4810d175a1394442851b0a6606cc51183c516310bde4c083e705ee35fa1f3c9d314c618ac4f484cb175a0cc406e888b10ee267a1eac173164503860198d9f003218ac2c581ff02be038459182f78626064e0ba889918e9038631584cb16460376108862b02da32a42038baa80330bdc6cf80e100320f546bf401985ee29740af89d303fe298c52a80e104e61c7c2d289e906622eb44428883110e222c5b787bf15161e4c00c8b4701ba267c0c985e30dae37fa0c9c9e914c6367c01985a50bea2604120868f0d26183c22a84cb05da32a41b3836b0a1210d414382a302721c04201858b12c21df40b68267097e034c05b882e81bb24ec48288cd0b4a37bc1778c1b05aa260410d815503aa178c0c989fd0f9a11741da80dc85ef03846cf803316460f5417b8173055a0c6c45b858a87ab0aac18982690afe0dd60ba831f91321c1a17bc0e11646367c2d282f7110a222c5808793063e18fc2bf86d71a2e0a1c15784a30dbd0c7e0ff815f1b3e132c17686b512e2283c4e2837513b50bde0af81ff0e3e1ad44e28bad13b503860ff871f02be367c01985a5063e295453189d307ce29744dd8339035a178c54989fd1bfe2214441888716e62dbc3df81b9151600642ca8c0708ba0ec41da80e109b2183c45b8be30bf6142c23083f50487139c51f40e18322274c49d8905119a267c1ea89e911521dac51f84610d26080412187db0fba1ea43bf878501c20bdc70543d59bde24c4091808515650c7e0ff815f1b3e00cc2d28b230892178c0b984d90c1e18fc18f82b71a2d0c7e38f831f110a2dbc35a8a0b141e27144f789ab13b636842c98be3052a0f542d744d982e6162a265c70718c614143be444983fe1c7c0af85a50d6a27144d5897114161124262cb7116fd112638f8a9318d626aa1acc9d1152626e218fcbe906b1057e0ff8d9f02be183c31588b70c7e15fc38f80f10a160c3463184491a0e2bc460982e906520de46e981d30efa1314005853509c60fd418f8a5514ba06bc1d685fe898b14e4272431f8e3e) (ReplayFast.packedGroup 6 0x293645e817303a2073412581aa81e726f42b889828193207405c80f316c60aec0648771088e1bcc25e8a4d1ab2140c2708e0f084e1612526c26904d605d40978a4c8bab282c5018a1512a226ac2f989ef12e21d241db85d4819302e440e8b6301e60aec36280c91b4a2ecc52b8a6d1b7e071c386888516de2e5c5328caf1706260a5d9c0b9103a03cc5b180c90d762e7e15d86c51b4a282c5038a03142a283c29386510e1a22145b78b9f174b1b2c6f44b9f995e25c45c1c5b316fd22f60b68cfa8a3319442d888bc819302e440e80f316c60aec36280c9164a2c9c28c8b5f885e16120ccc4c3033103ce40e80b901e62d7c4ea8a57144a27ac5b186c514da2e0c0e38c05175a22145b98b8d172f1b2c4de4b8d884215c44b1898317170b046574b8393d6289452b876d028e1b2c5a689ff137a258c5aa80c313051a76260869c96bf1b2c40e80f316c61b145af80b9180a1aec5058b5508a52d7e36280b90eda051c3658b4d16aa37ec0fac6cb16aa1aec50581f514052d560b982bf19f52d3626082c10de5064e2ba819309c5242631185850b0e383c5c5469d85921bca1bdc4e509d6083470786390b09051e3b684bd08de1bcc2bb856f045a051c1068ac9164e082c35740f3903a02e407989d514ae284c5208a2513d612445b186c50e5e29b46df837b1902189c44289ff16e606cc24083bd077e1b2c4de8cbd0ae21a744b189830ef6220234ec93f1212234465e8571173e258c4c1828702e6220402081d10d3a2cda5a3c18b16871f943c781b081e703cc70c4b338e5e2a145038a0313b628544f78ad58662189a4a1c6230b0a161c707817502da2eaa49bce0f109f35c403f860a81e702e440e86c516c61aec39789c5140e280c4ed8a1506622c544428b7301e60b043658743995e2b52079c72f140e271423580f3056232ba314ca071406276c50a898f12a20cc43438c29162915b657d8558893710844ab446b9b4226ac4ed89510526281c50189db135625444278b03084108be3b684bd0de608bc11644478ee21304604442185262d0a1cac32107d20e5422383d0845f1db4237849b0ade033449b422d8eda11bc2bb856f022a08340a6806900ce250c35786ad0c521a0a0acc257039e07440ac81ab045e08b4356856d070d10062d889f481931dbc05c82bb0d921bcc27284e108d603246ac8407084e1084200446b898e04bc1358d59080e109c235840188021a9435782250d0504be045810b0139032613580c90e8604bc1c140f3942628544b88a0312a203cc4ed4b2b8d7e26ca592c311023209aa590cdbf198d2c463618a0a95ff28e43a889e2818f262c3a889948173031c36280b88be3142444c8ca904261c0a05cc0c7017217c457f87630a0a2d4c38088b7161b04342724aff8172031c2f886c906e335e42ec866d0bc2177c2d28371033e247430c865115fe271c4b589c3139227041db84610482344c42e869295ff2a141ea889515e726443618a02912b2e9c1db852717be0cc44ef43d5912a27ba1b8c6e115a5096e38f866d04b60f54442866317d20dc20d4c1a915a7318c0f98ca894772d4c2828aeb157a138244ac6c3131920664f78a03140e2d543ee45f18be20df2399ca15140e1cf44ed46c18d822f3a2f8c0b9018e16944918a3b112a17c42f58819156a10663cb8aa70e6610622f8c5f1156b282c555c6bf1489248e3b1850516a61c0465484271245106620c866d15551cce3b2873316492a9e55386d916da1ca43b18a85155627d45278d91174e286a555cd730ca2247c4e389c303d2272248fc651123e2fa2553c7971b0921563b188548183149c060491f910a2dbc35f87dc878b0f142244895818e02e43cb8a49018e02e43cb8d828be3031c05c87970be2247c51d8d85154a2a9c33686c911292a9e3b184bd16a61a7c6544aa58f2e1d9415d864294e7278435f89da94771b2c063491f818e02e43cb88190db22db439487631b0a1b2c44ac89513ae272c4b589a5185a270244ac91f0b4a225451d89710d7e25e251dc9030d7e285461689aa923f28dc5218977136230b44ef4903949e36444d9818b11d30a445bb489593da27744d3896d186e240c293818b18811e5e3b08b351132350231dc63b0e091e4670c8a568ae7195c0048324817302e45b141df8ee213040a582c70ae601a406c41c794ca1944536406d94921944527404780da077c02381c68d4310cc32443d596de0f540f044798e3e193453040b9818e1b1405c41bd941a06f44f744538f2227120deca07037a280a05cc0c70d9202e21edcd590d420e0a05cc0b9018e20742ef803307b6114c0708db688a7031c40e85df07b61b2c6f687970e5a114a070c5df0dd21b8437380e1041a1384220c56f0882108423940b9818e20741ed86c90171114e35d85f31c0502e606386cb0bc2177c02280330dd21b9c23c80e108a6162c0b68bab0816101c44a805500ce018c350809901de036405c808e912b1a0444a48bd96de2cc450148198d92031a3cbc6bb141d1d165038745141d1e4650789711356326c4ed40f38a4e03ca2eacbe101560a5c2ea88288943124c25089508267052c26080d701b204cc1c14627876e20622f9cb83138917be56989a2879b0f3452745ed941a196450a43d596e62dbc1ea445d93aa27fc4c189eb123e26f21edcb4d018d0f5659880c483eb)) (q (ReplayFast.packedGroup 6 0xee10a803a81971e143c08a9101961dfa0b1c62b0b0d0426294813d0aa5032e32a818d0b29032632e81910b29030631181f6808f032442a86c90192032c05c804702d22ad45e580c901961b140b18047017205a41be86cb16da19b408480c1050616c4553428393ea16ac48f40c1938a27244e389c30182272a084ca850212294a0b4c62b0b0a24dc2c3404781962f2c36280c90172011c36c824506420b041ca88990dfa1be41358269012e08140b48aa10c0e018c1414321817203240658047048a058c3628b6d17961b6c6c38d850d96096c4e689c9138e27044a589a50ca2149c6078bc284b7361c33683df033e37346de89b5110a06cc66c419f8ca2361c5f4888516e6228c5fe865117d2222441e888503662dcc0cf894d1812269a0cfcb73093606cc5b78b730ca2149c6308bef0902006c1df89a908422caa023c1630d8a03240658b6d179619b405c837d0c56161c12d8047033e226c303864b0d9609f212dcb6d0cda385412d86290d86319a12dcb6d0d9618a45f4888517d62bca0b1c6c50196032405c8a1502c62f84122c62b01ba161a0b1c6c50c31011e023862b0b0a161c1d1817111322a72023c2c909861b2c020888116da0e54284850b11321bf437c824502c6111402383f30642182a065c6c90d96032a084ca3d13a228844f38ad513f5032e36283691032032406587630eca1ca45e580b902121e7438f825b139a230c47e8933141628e44f18a1d14a637246de8a51136a2fa42488885110622240d987bf107a31842408cf909fe02cc05884e501b60b5c16c82f103ae07641acc7a110360ee4000425b979602e406486c501961ca43b2876306d204243ce871f058220641ac840104b632bc44a89c9138e26944e7896b0a4e062c51d489597d222144418b730372225212dc401017203243628bcb01961d943b1836902121e7440c891d02e625fc12d491d89c2383c2c448958582138465783f5157623ec3d1c60f17e211223a1cb7305821d0c4ed4401817203245e586c501961ca43b2876306d204243ce871f06b220642008395898613843d1839486b30b044e88a0f06b222141bf8b73195e2b423ceca671b162e2c2a0ca590a8216cc4c241099c2a2f2c36280cb0e5203243b287630c321c7c1b483df17d222144458b730f2624740cf8109125a2a1459f89dd135a26442b889310f3a22544b94b3f89220b32084c0cb0e522f2c36280c90eca186438f8be911161e4c44283df06d2067c4968109161b1b0c4c8410981961ca406487650ec60da43628bcb0c320f7c0cf837d10321c7c5f4888303721efc4428b7309ca138406d808d07ea0b5c17687070c1e22dc47d81091576118c59f492d96e6276c4c789ab125a1464498879d13de2256050815286d31b241b4486f8d86251a1b4c6cb0192032c3b18bcb0d8a0da458689d686d31b145c480c901961d8c3b2872917960f7c1b48dcd110a222c0d9879311aa22544ee8a1912a62bcc4378d4505da25cc4a7c1731b8122563628bcb0192032c3b187290eca0f7c1b48dcd110a06cc46a8b731146222c3c98d87171202e45fa88950ec61d944d389b1129235142938969180238a244ac1b316e61d8c3b287291812256c44a894e981310840558c6113bd253e3b2894d129e15c44a28c0182e60afc13486fb184e32a25fac3df06d237344428b7311462fae0d986c3121b26544a389870156318246acd871442257c6d58bf486d3361c5138a1511aa24344b289ed1486299c4df80938282108414987e716e61ef43d7883d0ff6232c5b0836906da11ec049852905e208ec2b64b898d921b2c06480cb0ec61b143b287291796362c38f8b0d17d222145b988a30d7e27844d989590842286a586cd871392271c4e8894b134a273c2938c0f0cf521be4ee8a19135a254c149886e9147280c4ed8951084226aa40cc0c901961d8c3b2872917961b1405c88990dfa1be45868b890d961b245e98acf0582362c6c2871f17d222145b7881915560b046c58d850e3e2fa44428b6f103209a40b789028803228c2d384009147106412d48199416282440c8cab163605bc02088a297132c3406580c90df2226405c8b8917a705d42c34b89819603245e586c50d922e225dec6bf12b12e2627687630eca1ca436d8d8b0d962ef438f8d8717122f4c5f58bfd8d7e286a5f5cbe9111220f44428b6f03662dcc5f589df0937126c4d84beb8a4e31844728bef0aa6120400d8459135205045b089a69353256c4a489590b4e26a42ca4bd39b0e281c50189db12a228342938d310cf52e2651e89e712be36ac6988bac961b1b2c064889901961be43b2872917961b1405c837d161a18640cf871f04fb38541ef8be9110a222c5b9879304fa24b43618b88925b276c4c7892d11392c360b885868197032449186cb019528ee2d9878c924714144918b530e02085451d8b0d0639032e0648ba1019202e4284850b019622dc1ec40cb8192142405c8bd306fa0b042f880cb0de52f8635f8a4e9033282c50a85ed141216ac40c4bd3819214245e586c506fa17c46548dc1154a1b245e78db912071afc4f08979120629225e7ccab14292f2e064876101722ecc3cb837c977b27144e489c71382275c4a58cb113492ed636180c7818e26725d9c1f30c6a0f625c1cc111405032636480c892ff2e0c2dc85b112fd2e0e4fd85b312dd) (ReplayFast.packedGroup 6 0x27c2177ca5509020ef449d88cd13760ce45b08891157209d44b08981050e0104526427d94d628fc20f8739115a298a0e4c02900b60722110c5e3195d07266ed81ab9be2367a014c05b04c6274c014899f13d229ac00c8a5514221f7c198880d0d7629a46ed8ad30efa067e31a858711b20dd2095c3311422295449d88cd137621dc65e82f71302258414380411bb6024e0b988bd035500ce31580dd048a00cc2c5402980b627a45388263133e28440958a69026a067c3688a3f14c61d4451189d314aa241449d89bb0126169405c80330a362d7410c843f1302178c4fe8477035200a452e862b0789024e4e989bb06561d445118905119a091452e8221130207240498960844329542d982ee83931d4452a81ad02e60af445e81ab008227f42d88028835707440e682210355067e02d8dda826b1d5459a88990c762002095cd9d00b7098c0cf805b1416266418e827c80b7072418e83590d960c74362812b1b4a011c28d8371144a284c52088d1127e29b453281c7137a1c94248870d09321f5444289ff03662dbc02d8b61090202cc0588963077a2acc09a85950b66260a1b8cd810d8a04ac18e881d0d760c746d28a07142a283c4d58b9f07ba177c442851913dd0d6655089c482571b2c18e80470d8a04ac2a3844308a2239c1b0881d062317643b782bb0d4a18dc1ed8b2682571dbc18e82bb008e04dc09583830622356440e85d9164e16141d18e0f085e1f1a18ecd7916da2a92141c6bb144907265b18d7906f9067e023851b04c6067c47e8a391416230c4998a1d139a278c4cc84910506294c57f831d14b21aec1988c8114ae2214444888b16e606cc41e879318c212043ce84ff0d9626d405980b10d7e29140e4897b0522060c662827505e2061c1ac431d9416266435d8a570ea62b4c55542839332282c3cb827d8d76295a0cfc263033e262436589c7138a272424889c112322294023851b134a09f44e887510d8a275c32883370e2a22140d98b6f18c22d84407848112960efc1de8135157225ac2d9859484fb27143cb8aa0833f1b2c0cf425b910a06cc630419f84c60c7431486c50cda011c28d8743033e264451389dd144226b41d5888516e615c44b981c91192096c09a8418833f0c743628629008e146c0cf827d1486277c4d88a3d12ee0684474427d833e098c023831d0c521b1413e8743072a19b428d849105060dc4122837f0a820eac24c87d5110a22244458b7303662dbc41e8793018a2aec63084811256028400d83bd112a204416084c3117a240c04b809b1202238a481c26b01a60c6c6594901916e2ffa44ac96d1122269a408c8db05ee29ea1bfca6715a22dd41d54283833e0c7431486c51205067e1318047063a18a4362827d0e86067c0e4c2bf008e239c1b88173117a06ac0e48cd704d1067e1318047063a18a4362827d0e8619b41bf819f083216c41418a00833f04d40cf8be084fb0e54336851b134626544c58c67133a261c24c8491174626344a3813504f91d0e31486c5008e146c3bd8b630e86204416084c30de6177c40e47e792b226cc3bacb611616108221fc5b3048215c414887e50fce2dcc3c788490f5e1fec21f877516522fb2314c0470d8a18a4365872f0a361d0c40881350d7629b44f589bd130624045ba857090230e5439786bb144a2904536849913fd1d0e6c386bb144a29b44f589bd1746258a314c79712720df222ec45d14490c76023851b04c6276c4c786c50e6628546408885063a1e5c3148a0906e21b2c5b98743114518a636589db142a0cc4507851b0e662f142bd8c81110a14644f7825b026a1d2218ec0470d96284c4ed8a150a361ccc640888516e611ac4d5857112e204d45994263822e36c20b3c5050ec6059a105c2c5038317ac3794199949e18ac5304177897a1db42f286f308de204435785870016082c0e08176822f2c446b789310c5214dc28d8da3151a1d8c28287010e0a0854131831d0226045c4d486c303310b2e37986cb059506664ed8a03142a283c19886510e2e22144458b7316de1e4c44a8971033227bc2d88b308333066436588a2956b12f46514aa7897a11bc46280431a5120463b685e508de204249ac24d12692a76315816300ff01fc303462996222a743144aa18d76275254ecda3151b35e45e44a7d858e130c6724a3b92ca2d844df49cf801200344e746298c5235ba35ec8490b2d18a635e89310d8618a209ac4c3008217ac2268547026a04ac231492d8012003400588048c53146c13189db141e36243628a15066238cc314888511161e4c365892c939f002c43849c38c9a283235ec6c30d7926a649c8bc88d7b1af45098bb112731d842ec8bb2926f10b423a49358bce1a9a498c0471b61247e3858dcc854f1d2c153491d8bb62d9246cc5db18d91e7639c879c912b1cec64148918b66369a200c685080122363b38b3517ba350242ac76b111a2b6c57542f784ee02cc0588d7480e701cc17b47759aa62242331c77500a9189e38586628b3b03e42ce44998932189a40dc4a519751f561df87d481eb003407a48198e72310a3edc76f12711eb60298cbe8f3b124467c467386862eda32ec0530ce519560288e208b5713bc49a449b85a6236223cc4931631111633b87da8803163c23c43df89321eb21cac2d307bd0da629b8a8c8643098c53e41f78556207a0c8c39319dd))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc246928d4305d203c454c804d06ae1a5a002c6db00520c7c365845102f20014134826f058204bc17482e503ca07ac1af82e100d20184589868101320c1649e8054800b325c182840705c2315407c840d09d600146f041798db600a427e817903fe084c108835705c513f636d8029057e05bc1708c5501f2103429882db000a151c6f08c19080e325a206c6490d422b0a16dc0f91aae0a1427582db080e16d413542e1881a0b8432486a1086215243e3839b921e151a170c40d06460b846b887230735114618486d908a2114e372826888a311440bc821306ae305a228c16f11323384318866281131b1404442278c6e2fc20dec051009e1912044c6db00520c7c147822701121764365843f037a004c0b68ac900a2384c18380f1025a0b940f3835f00d2104440941bd887e06f40f1443f809e05d456441e3992e01540788094837b18dc2c281bd03c5100664b8d0704d605d40978094837b18dc0de41e388460e8421781e284f70edc2cb424f8cb216e461141bd8b0a108c1d0842f1a5e32d2044c2270a6e1b6c014831f051e1b2c0de84451b7206840448a0713b6283c50689711426149c30985b304820ea20d0c9ed14da299c53089bf130a37f420085b31122210c5ad4089837a111404489df13620cdc46d81a08113149c3138885036606f42938d871bd202245b0843f129906f63bd82c107b636dc35d8a0b037a283a113c5370db600a418f828f0d96093c2ec80c108ee188c113858702da05d413d8075192e01543bc835f1832018404c859c84f70e8c20383a1085e34bc434883310b620ac40287ef066e1262127c31f0db600a4222828f0d9614dc6f483ff00ea0ca420c824f050e068413d89db141e28544b889510a4e351457b87f68343290c0d089571126247a13dc491011209ec4f18a5912b6149c5ca427b84f61aec4f5427b887e299c4b289850156062c6a28b0304f5093e64b80751a0e09ac0ba812f025a01540f5811901320d7c12784e888330b0420c43ff8c5a101c6b88de106461c8c1ff84eb01f2378a222c5e116a910fe2488527172a1aec4b14419992e341c1358175013601521edc5df183d0226248877b011213f44f581c71b7e114c44281b311822c844b185df07230b0460f428f95a60c2421f834b0d9604dc37c85090a1622641c8804d1a0e03e469b86ef15e20774147858c826f0c2467088b70c7e1904078812d15e2304c0f3835f026e13921a5c62b0722162c0038586863f0c7c57942e789ba0b9a18fc3db09ee0df436d802906962d8c3258939087e1064533871f0c560c7a20cc43f1272192c2bd864d0ca210040cc831f863e18143038e0f03ca07b4554434b87b610642bc431f8c5610fc2ef81630b0a0e8c1a58d2b063d10661ed82cd0db600a41be8445083222141be853708a2268c28c85438d96261a29bc72f127219b228cc5271781114e5368dbf178110660d983db06fa114c342841908a226544d184910a4e31846a98481014226341d785df0a6e16cc28c89668a6f1a145b785370d9630aa29bc1b3132a149c6a9898d0bbe124424083af18c2028428cc5190d96243228cc2c90082130c2318c9107e205441d1806908e912ae1de859288ef176463f445387b60df4228899d12721aec4d044518d860f6a20cc37d0db6111401443db86fa1b6c0148a0b131e1064228888507b6194450a843f18190f6e4ed8419140e0f6c22944518db600a41be8a0b083211443288453888a2852228cb730db600a41be8a0b08321a144c789db140e111450a851913de177c22885b312e2114c2478d8705921b2c02089ab05122bf4650817f01420974231845d80ce0542229c52703662dcc3a88921116212043ea83bd0d960f744d543db8a4e0f6a14dc971053626ac3a48afc88a30df436d8029088a276c50a8b6f16e6282c4c7892111621b2c4d5834f0b260ef41ee4445887e2d8a221c68f0ffa0dba21fc753083f318c0f9c1f31a551066507893916c50f7619b828905ed0f6e5e183c58d9626aa0b5c70102d61c0a1c3c355070d0dfe1bf80f919d10e1e07b8ae700ce150c4778027881a009a1bfc67703d61114206860c86230d4c3d9424f881a07b40304231897a177c3794131808e14e429a86cb05761dc429b85d902621bcc4a185630ac20c44127838704621ab2188c68306c20c421bac31d10390dc624989fa86b3130406c427d86fa016c0facd7916c5016e02d8989138a2b3c0e48aa082cf0a4457e41318bca05f202dc05b026207240b3879083931d8c56941678d960724023851b02ce14dc6028e33110a2dcc0fa827d05050bbe2f08c9884fb3014719888503662dcc23c86bb1bd227ac4ff85df171907d650988a308a60b042f08cae8393011c29a85d90d9605f40fa8b5508b905f63b684bd08de1bcc6888d2882cf011c29b8dec8263016c02385370a3620743cb85050ec61c145bd82ed19522af46c5871f0d960e5438b88830f7e043616b80db09d1016e4c580470a6e268c19889990a360df45b185050ec612ac0b3870116a6016c4ce899b0c1e22dc38b810d110606e447d83f509d1016e4d185ef1a16319a014c05b039229ac5118a551422274c5388263133e00a413e87d51b76006451f8ddb1b3e22b4189824514c629740be8ba7110a220c4fe8b7303662dbc0dc8c6105de0aac0fb826902ea226438381310c1e) (ReplayFast.packedGroup 6 0x2c9c56480d10b0a017444d8e0f05c61384675835f044615ac3564133800a17643b6869d007a0e6c1268b070266141c07884e4826709342ec8b2700aa24d40b888f5039503563b684770c46383c26c87e3074a11b42b784c1032502d62ec800501ee0dea047cd69001a00240058d65125a01e4265824f104d011e00286db011e045c02d827d0d960dd400286db022e016c13e82bb0ee2011c29c85350a3635e406c803d00fa024c05a888f0d76175205ac0b501aa04cc1118d4f07120524323413387060e040a48225043e191c30340d586c21a044638380816b356418784070c5a2eaa047c005016a14d429c808f0ee203542af85030a0a08341cd8247042d0356002808f0ee2012c40e8005011e1dc402580b50a721b2c06a80d9026619cc5b141338a7214d428d8acb0012002c6b2892d00f233f43fa8015090e209a06cc447058e052c26080d90bc20112088c2c702960d6206ac005011e1dc41ff830101aa219415d88510ce605d46b1826b00aa04441c440d5800a023c3b8804b16c5027e3b882c70265023e002808f0a0a2074002808f0a0a02d428184db0a7214d45b185ef192e14c4004408f811e207405a851b03e605ac28a86cb011e001429a83cf0a721d8c3828701061a0c2469584271a5e237404f825109822f5427482dd05be03541918bcf0e3e06540e881df092636d4611873b13c5035616486f301aa07140df83a70041065628a85b500160b8416481950de6071406a42519bf21afc1f241f3811e00140ce881c83bf288439d89dc83a327ec39d89d8833b1d8c0fa408f816a146c00280bb180a1b2c047831f02d61c7c1d58b63110a221c22281b316de2a2c1918471189a07840ce861316b625ec4b8847912dd06765068a5108f227e20b5ca591402033e53385b10339023e3658005017602d429c83ff011e383c26f859d06be14c464b8b6281771d8c0f98704816b00140b5881d016a001405d877102d61b2c0ef8503041a074402280ce83a30b142f0825102e2111c01e81d083bf139427080f11c1e0384373844081c3158c2c2842700a9033e0ef8b63057601f420040b5800a05ac40e800501761dc41ff80cf0a920e9405a840b08e615d42b781490dce158c02a40b58a922ac46f180b509c5033e1ff8507041a191c0f283570d32137422d40bb800a05ac40e86cb0af600140b585d70176004407c8285156213ac1af850300d6104205dc00502d617bc2708e0f01762d8c009816d01c22b1a05dc00502d61b2c2bd85d70bde02ec60280cf0b6917be00285030a0e08345b1840982ea167a067c4e509c2375416880f10812158c2f080cf01c21ba43738045029a1bdc06a431f980a289452b8a6d14ca27fc4f58a5f063e26f22ebc0050bae0d7c6a7862f041a355a2ebc3ff00ea2d8a2dac827100a00543f7887910d220ac42d831f876e16c418f459d95ce01d464e82eb0c062aa22bdc00502d601a407b84e509d6140c1068d151c1e04a4067881d0ac716241098584803f1c7c00f442d804e03dc1428ae700c1009e0338069004d05ae3b1850516a605ac025830d1a5610b455e85750ade386c260814c8a8f01041d78450880700f420140f393aa03cc4f54537809a03c4298c65f05d1146621584fd8d5e1a941128258896734c4388447582d63404229c50b163d11461f883ef085211d2218cae113a110364f089b30ae225e2201c09316c50e864ed8951052626aa049c5e1057e024a1a1c9db051e263a193c03504b900163648004864725fc529897b0b8a27da18fc33705cd0c7630786fb12810b9e3a38b4a851f0a2413b417982f2379c0bc8c030bad085610a832683eb12cc0b5408f864602d4274408985ce1a62002c089011e286c50180050d360c74586408f811200146bc8dce8113023c002808906e9023e1be8089800a1b6c0148d7903ea219417e82bb02da05d414785d90d961dbc3628673011202540f180f90c6e2be42c286a507420194341408982ea05b406084770c46022418f86bb10e2023c4e7431f907e023c48b428f8d8a00140fa82bb0db600a417e826b10ca05d44288d791b4a0c7c1478a0b140e283c5068971142a16cc36585270e921e32147c0051af21b6c01481f510a221940b6817505760bf4135831f012a03e435d8da514ae284c52088d114da36fc49f8a6514be260c41f84910faa0a3c2d9838b172e2ae43c6431f85fa0ffc20180550cf20d141a18119063e0e6e48b86bb139d0c7e20584e8851f208c60142838d86273a0fac1f5000902d60788646800b00145018283000a280c36d8029063e0a3c5fe408987421de403a400581120c7c00287971039001600280890db600a418f80b5103a0c243a987030e0a2f9444c85f1041234dc02640b58112207404480b5063e1b6c01483091a861b2c3368005073502d604480b5103906860d08a58816b1b6c014831f0612001405a80f91a6e0254609820508a61c0a05ac31f0cda001404480b50d960e6e5e782e18d7e0b6e5228a49149e25e42d9875e82f31c7c38a40b58db600a41848dc102de22640f1809519c210c421380f709c20e6c4714005863e00143cb80891039023e07c8069016a023c1338d3718320b6a047c0f9011e242c2ce40b5812e02d4047400581120c7c0028179103907b615f85eb04b905e63a986d8800b1b6c014831f0112001440e81ed001e)) (q (ReplayFast.packedGroup 6 0x276c6f88a6e828f1b340ce81470172065433787550396088c3538453174106560a386cd033a02e450381950a4a28442d081bf048a2fda0dfca0f142229fc4e28a0b11da2484458847f14e22834326819303570a5436f887310d6212454d84ab1751051e508819d164604ee184813b028e22620caca11035606543668a0b142211fc538821906c606f436881be832b28440ca81ab8356276a0cac6cd141611fc5388a11033a0d4c0e58a7f141e0dfc506864d17760ef41df83631bb62c8c0ca83090dbe1b4453b41cb8cde1d5439341c58d6a273a0dfca0314fe02c44e2418f8c56058c089858a8163276c49088b11356368414a86df10d62a6c3c5827504ee063c05880b3030a12020d5c1ab14dd06f609a8b22834f25143ba8968833b1b14366853d033a00a46ed871b083e367a0d0c6b5140506765378e091b3e1c6c5694195924222c4538887310d621243c58aa309062ae40c9c6d1135505de591802882e31a8c507416b9472281c4f98479143105660cd80410395051e1a985d28277064c3cd413382820a4c465412982762bea093c38704bd045e15e8cae822715f400340e1994a114206cc3b703160a5c05582790b2d03563b18922819b271c4e289a51182252a061c0c313b503065b9828e80eb01d450740bb932e280a05acc59149d027e2fd83ad0e1d023e363801e811b280c50389db0f2a26aa044c6bb122d01d63278a0c80df317c521405b8a1234ac44c850b15320794044401f8d8a0012009c5eb05922442002c6c9000a1b6c009801f022e016c13e8771057608c41ba401f800a004c25e801f00ea339453e85e508de0aec55385350fb60ddc0374075800a007c3b88013097a082c03a886505fa0aec3398d6304620e2413581ff029604bc1744075800a007c3b885bb16c501be25e87710bbe082c34f830100ba01bc17180f1073e226c02a82ff177d007e0028013097a007c3b685e508de1bcc365808d00ea05f45a68535045902360478539025215da03ac075000a004c25e801f0bca1db43798d0308de023411785350a7234a404f85e503860e6c35686af04560d9410a82e2811b17943b681470a6a14e40bb8639164e08340788ab502260b9203ac0050026007c2f2876d0d9611bc0468075045e14e4047cceb011e0d7a03ac5e5028e14e403a408d800a004c25e801f0bca1db43798d0308de02ec03a822f0a6a34a4046809f8596033455a8503049102362f281c30736199c35640758182188c0bb401f800a035406c86cb00ea023404f80b5180a007c35c82da816b1d8c28283090e09027e06a86cb00ea02340098005013e049c0de80b5192e191420482091a6d02d6002801301aa03643658075011a027c070801f180a177c19484bd08d20e8c1f483af0169049e2ef813281c330140d040b58e3e0e5c4428b6f0d76282c3a4859a811b00140ce80b5024e038464b8649009e18cc04640e18a06101c70d8ceb06be08a430640b587fe049c317820d025a07ac3018e1b06bd01d606c80d500ea02d4184881c80eb1b2c06c80d5000a004c25e85df013e301403a8515003e04cc0ac846907460fcc02180e10341056664b83490c8904ce2c3858502da05d41d181e281c31c7c2ef8005097a1064160805100a6140c23483a3117a0984070858507d2069c270860f120e146c565870d0466220c44381d303722a2c0ac81331c3105662fe8a5a826717f44f2897d026316cc5ad401f980a295c5368a6513d6260c4de8a5f003e2dc4448407587fe01d2093cd4f06ae0d7c10685391aad036606a8005002612f422285eb057e2de437940d586fa001404f8b62818727744d388c1129902ee29c842c813f141405d406f80de1622023c18b0ca22c12009c0050db6011c009811700b609f4098837480270014023876d0026035443282fd057609ac093834101b2027c01e812f05d207fc2f380c2813f111c04f85e7008903663b682bb024e0d041a282fd10ca03640b68175025e083404a84e91c1e11da093c2fd152a0e0c0a5812e81ab011c0028d0316c5034650d89f5148a26cc13d897881871db416281591189004e02380051a06004c40e40b585ca0b8c07880f903fe0132046c2130b3d017668a84e480270014023876d0bb21b2c04685350a7202d400980c300ba0344675822304522c1c35386390259034606880f1025e2c9c32e805508da1f4458340d185ca0bac64b821f160d017629c85d90eda0b2c2b0805d19d6023e11186ac802702d4002808d0a7214d428d86cb008e17643b68b4d1212023c02e8ceb04461ab458386a70ab62c9c07884e91c1e10440098c3e80bb340c06880f11592017403740d1993e0bac28381e709d2383c61f408f9aca24b44e78493011d02d602380051a061b2c3b685d90d3a100a046c6cb008e1764002876d016a0344035846706be049c04680d50a0e083459382b304062f1a093c4670bb21db434e80d50a0e08345938253056503562ba812709c903460028047016a03543658d030266023406880c302d6140c283820d16a210220b5c76d156205ac29b816d02ea05c20c9cab103ce07740b8c2d100c505ae64b830708da233a061c05f1aca24b403c8cfd0fea030c26540d1811a1764681876d07360b2c1bd80f1164e2b242c2805d1136383c17184e10ace2c3a046c0450bb2340c3b684c1169a0dec078808d0dee) (ReplayFast.packedGroup 6 0x29ac531851b14ba2d644428b6f036621544dd8107026d04ee25d8041058611440e783af02fe166a09bc5a51422298c4fe85c513021b0c059899e81f328440138a6b14c6146c52e8b59110a2dbc42a8a3f137603e42478a710952129429d896113fa1b4c00c8a5511222d2c2a3898081f3009c5358a630a3629745ac8889107a221c545888516de06cc42a864f137603e44fe81078d86267c189810714aa22444c0817302570adc13441079376146c01385cd0da6239c511867f090223041d789610b460ae40b788bd034503e651f8a6308c22df434684ed0c1e1c1c18982b480ef09546ed807300ee21546cf40779bb601cc35a8b2300ee16942e1897101670adc6574077804e01cc6ed86b5142a146c5068b59111220f44438a8b110a2c0403a89211162281c59184cd00ee27bc05986df14e214fc29d86d3139e0064505878d02fe1d241258ae2816726ac1438299044225c203bc4af08c22e143468557020e185430b850080e7146c01380b30032376c03b8a5d14d626ec5348a6314aa05e444281b316de22444c0812b0b6227f407c85330a6a288c50888c112c212fc0208d290aca107c56980728257009c28d8a6b02f222145b78b7314ba29544f48281137624ec466801905ce03e429985051bfe288c1a783bd07ba267c09b812b13a503e6013877d15a635fa03bc2551bb602cc6cf8a830a36059429986b501f21c7c0bc8885110e2dcc5b78a8b00ee22c44ed89ab1416280c19b829509560d3c17b40f9804e2852059cd991af6376c28d8027027605140bb89051276284452e8a6b13760a044f4864f11fe2214441888711162dcc0d981b915161e4c0a7877d0a9614cc51188c112c20564582827701661b0c4cf815d1302090408281cb01f21a2421c85fa82ef05142d280270a36170c2e081650a6614d429c86b50dba28544ed89ab14062e8c4a889cf12e227bc0cd80410d6e263c0b982bd03990596013877d15a62c8a0a2c0270a3605145088a5d14d626ec14089e913a6193c47f8885110e222c5b981b315161e4c0a7877d0aba152c2998a23117625840ac8afd04ee02cc361899f02ca12041f189fd02de26045ad8cd5198905be15e822082cb258449d890502ba260412081050d2610ec07c415d8b9e045a0acc9e913760a1c1908291133e26042e78cae829f2b4c15a41458a36009c5918ad30efa157429985350a72051447f8885110e2dcc5808a8b06e61ad44ed89ab1406273c4e2829511461b7c24f89ef0b9a1e8c2e6864f07522d6c11a815d02e605620a2c0270b3104ee6ed8027083e1df42ae81371c11009e3628026826b173c64c4133823a04040a24127801a0024005882681f309040c3814506d9009e6cf8369004d01ce131899e804f1b3c36280271b3d01660388d2c804f1b1403980271b8604d402c86cd02ed016602c808f004e1ca423a8dc2804f1b14013404d9c26013207bc9e313ee33b44bd40b9868626aa057c39908f9016e2568951094e255a02bc5931415009e367802700ae1b3401440579b3e015c013805b0ce2376c0198b2280bb12ac55c405b804e015c0ce86cd017204ec54e8a6e804f015c09d819d004e016c093867508162a5c275814f01e20c12013cd9f00ae1ad4013405b83ea0f9c38e8c16804f04ec0ce805d0cea0c444e7802701ee2b9c030805b1561017609d819d00ba273c2058c8503e9015e6cf805700e737c46ed40598eb20d1c181870305fe226402540578da21b3402b802900b218f453140598d9a015c01489bb13d204ec0ce80af00b20a1c19082930522267c4b089810612379404b826902de059444c81a480b3067409d86cd00ae00a434280af086e288c52a89bb13d2297451f893b120a233453880590f761f84410884510be065444889811b62267c1848073061219345c380c9180e12ac058818501fe02046c782f70b7e1bc2058c64d038a032457d8a910d1a18543c24059886e1a140148a5513d2288c51f8a71037236c44cf83090162209441481b310921ed43c988391122260402c80738b5205cc3e5826901220af4099896080b30b4c4f48a11147e241446686f500b20324294813d066a13fc03940b1933e0c243428a5513d228fc0ca80590b6616a44c081730f9609a404882bd12c204bc055813315e212143dc83290b221f3202cc64d05a627a449d8905099a02c43f28a8b1092071455180c909561e2402c88150fae076c1fe40b1933e0c2432689e91422376420f80b1155e09d44b0818b130205cc15e8268816324ec48284cd06520ccc6928af1063a1e240e980f919c220541fe889907160a7a057c05d04bd015e02b86b5037a283a02bc3730d9a29c405781a10d6a1a14458892111da281c50589c513b626ac53f864d0356015c29280b0815f02bc0d041c5847e185c34740af8d0a1b345438b2306121b345388ddb14ee1b7c439887510921ef435a80ae80e7106c1b6823f00e502be1848a071416276c4d58aa30e9205cc0e2405d81ee0d5402e850909c900be05787a6805700bc015848511e1072e34986910b4a1714307858513fa161c1d18175039507163e5826901220af40998950837f071412f413b8d8a04ec0df8b2e8397226422441bf8d9e068409dc13b1b3d06562948cde828f0a54540413b828e11fc366813b0d6a00a209dc147033a065409d82b4832b1ad40a3ca11028e))) (q (q (ReplayFast.packedGroup 6 0x281450789ab1706194407a407b965632c45de406792b6019c52c40798dca0162033ca1d141626d46588a38809b019c0268ce10c8218ac1848059001204bc04a86e500f9019e184807100b1013602c800906121be40478cc1009a056c1028067023201c6372826a80cf027402a826b196e10bc377858480b3019c047805880cf0c2438187050866011c0078067189e0154609808b0f59019e0278119196d016618487030e0a10cc0238cc104120154026811902b632da004c309058209a4135808f0136025c02c820500aa002438184330e09002618482c104d6026c047809700b209a40ad82050eca1d4c365807100ce07c454c800900aa01a43b08405047a1812038c0fd0a620d7c172400980ca018c030800880b30c2402c405f8eca29ca02ccd351a49011e18487030e0a2b6445b8641021e384c0b68094806f05042588558806b184450440218c9a04c200bc62b18f1005600481be801b1d2c596400b97ba1c22004c07b001a002c0048089002a1b246b280170d8e01e43628d690e721cec328838500be00840f9892d0b622cc442587af16ce007c1e440218016003400484cb041a002c004800d0112005436380790b66005c3628d690e5a20fc39c83850e76017c18a812700e224543648d65004209cc61c818b0516044442687f50fd22cf200bc6c7001a002c00480170fd60a0c48a86cb19fa1b146b4805900be022400a8021006a01e432885ad0fb207b401b4017802e0e14005800d0012011c41f87630d8a35a402c805f050624543658cfd066e1b246b281c9125200944428b7311761fd416083db0d8e00de01b892c808f1b146b4805900be1b2c67e8337001600240068089002a1bd410784cb05221b1c023420f8506245402c8089001a002c0048021057e0c9c2f08c54808f011c03c41e983162c1202cc6c503d2005c1c287710016002400680590de60aec66d40f5913e14ac61740598016002400686c7041e24b42ef87eb00b203d2107cd69006f01e43648d65001600240068089002a01ec01b41e98d8a35a436386c91aca002c0068009002e0e1425e892d0112005403d8079006f007c49480318a562e9a00bc6c5001600240068089002a35a436380790ca21b242a58d690012002c006808903d224b436380791aca149c03d80370042005c38685a5110a11440d984c30d961fd45b08cfc802f1b246b28d690a4e1c344428b6f0d923594255852700160024006807b0062005c38687d5110a06cc241859515720836365885a83d31b246b2800b0012003404480150d8e01e42d886c51ad219440f44089842e1b2c67e8d6500160034004803700420224496820d041e017c1c288710432130c10a87f48433002c006800910e200dc0108089125a08341c285e5041e017c3658cfd00f60fc43638455003e1b144948d6909de1cf411c8d3a842f0224496800b001a002401b8021041a195c36984b9003e12343628544842b32c43628d6881130034005800910e2333c005800d001221c41e9820f050624542ec8b55011217643b086350b0a0e94214805309f9083e006800b00120a0c48a80711bd5083625e820e80f706fc247800b001a002401b80210cae00d4438820d1aca12442498497070a24b43fa820f002a01ec06b85730272052c36581ed0d8e017c67e801f0d8a132c12089291ad20a44295873b066e1744614836c80f7002c004800d037e21c41068d65092e01ea109c52b16ed083e2f28ca6841b1b240df407b8fea0b0403d41e5809e079463e41db8e5e29040cd81da84171ad453f863510c5081e0b9858300860fca101c3130c6a1da438141ff885e384c28941a78406069c0ff849712e2282c6258a0e83ff256c0ff8944840725cc50e8c4b1441069e5d181a712b607fe625895e83f726fc5138a1512ca27b44eb84970ee905366948069089a15bc2bb8115029905f636486c7097a177c237876d02fa08c403582bb1a22083c22783f083eb0fe432d85fa83e71dc425e820a83d700ec08d858b085e0e4c02a82070c15079e0a384af0dbd077e4ef89b112ae10844e441dd8f2a2dd421041db92c627ac4de8a1314da28cc0a084a90a422e6469d41d194361afc50141cf89de2e520e6c775135605043ba89bf135e1cf424d81c589de2e620dec52b090106ae62e83951abd06964a98a1917022772074c0e91c0903062e8833701822212075c78d01d63102011c0ab093a008a041c17500a900be1d883b50f050006230843b0a9a06cc27a84f1158a23ec0aa81fb071a133c3c287a115f6201c00083c1010600ba0d1cd091421068651e8a391722290a0ceca09145613bc51b419b89e628cc52084ef14250656381870106162f720c2c055116e2fc20bcc027003105de11b832d191d05962e6858482bb161415986af07c230f20acc7610005053e148818b15822dfa0a2c54b144e2ce440d413b86261d9438141378ec61c0c380850d1951041e2f58b5481f3191c2c5817502da2eac212805480ef01dc44285990e3e2a4c3bb407794f22dbc35a889112e101ce01380730e7e01dc5358a630e721cec51f89e910aa376a03bc02700e61cfc39488031152376a039c51b004e01cc6ed807714ba29ac4dd8a6914c6193c5ac8855110a28fc5b78a1101f216940838a710952129429f853b12c227f412f86d314aa22444c0824b0275041e07c8a11004e) (ReplayFast.packedGroup 6 0x17cc0e988210f7e0b520eec6c5142a01440a586c7003e28145058971008a07741be80178c621c0455e842f002d07764f785b90e521d843b28763032e283c0b889db048219442f44051829618c43638a0b003e014c02881f114120df4004813b026e27144ed8a0703e61b1436486cb142a1ccc0e88b391356368447981dd110a25445b984c3058215c437989710ec201045078b1d075e0e7448941f38c6204dc5038009138a04ec1e98a0b082a16942f585e5141e362436581b593b625c412088b1124226ac3a48da10ae20a445ec87e516e60bc4179878f0ff61e140da8d450f3107c62ef818482972074316814b0746177c2c2414b903a2d8c31682ef01af1b1c022c04513de25c400f8a0514161b1436486cb142a280c4d58749076e14ac06c859712a2212c42682c10f5e1fa45b384891c4a123c05080d70296059c4ed41ed8a421344686870c839f2cc45b88cf0819f033c42a8a42819f033c189835c819f35e451a851d08fe1d9456c8a61039e280456c86c70e06296431a80ce839f35e451a851d09221d9408386cb130a1b1c4df891d14b2299c448884b0f5e28ec16383da8343169c32984b50d190546004854b02a207ea0a2c14509de28d2083c619142a041c5f04151811e2ce2034c4c3008217ac19284630022054403483d108a1065e3b18753140e148450a415b8ea634720a9c6c9003b023c28880c70dfa1d4c394801d001213b459c81531b0e18640ca86c313b6281c502815b12a106566c38947132a264c4c5815b8282154c41b88350f862b746714153811e1444063875316721d84394801d001213b40ad898f133a26544c9898b1322268c24881531a7633c44c386d518cd054e4428889036620f42418b690aa602840a9898c82b71b1c365808f0a22031c3a987610e52007427686c305922ce44ed8a05141e26ac5018a1514160a240e78213018217ac02084c302fe028406b845d04b9031e04785110012068416681a1011e1444004801d0d921b2c0638d0f011e14440048579161a023c28880090d86251c65881158d8a268a063c1a1011e1444004801d022a031c36485e70d9622043638a850d8a15e40ad8c87137e2cac4d68e290e7a019c0d98885032d056e1ae81951a7622140d986c302b626620d0c08f0a22002400e81150d921b2c4c789db140e28144d581a111021b1c3628e25142a06cc4428d3a8343280c6c3895117460482063c0c70342023c28880090d96343a063c1a1022a00740478511001213b436381ed11021b2416686c313322674063898d103626420f6c6c90342045400e808f0a2200242768d87059a07b40478511001221ba0f6cb0d176a1b0c5ca898a83431b1c0d041cf93de28145038a03150a334c5c98b1883430f1404785110012045400e89db1b12282c0d08337037f1b1450a41a1940e263c36286c90d96285450189ab018212645c1888113dd06666c38b94822b023c36d8115140e2814290851d165e285208ac6c5022900de3a88036822b023c2888009022a0d7201bc461006d045604785110012065429082cc803b023c2888009003a04540cac6c313250456047851100120074166808f0a22002400e876510fe10cc1818d5b068e0454290835c822b00740ca808f09da144400487650d8e21fc21983031ab60ca41a38341058a144c08a838904ae13dc0cc888506ba1b040364199895206cc3618a8916c2268c4ce8c6710fa264439c8713097222244c6883d1889065600e808f0a220024437801d011e144400487650d8e21fc21983031ab60ca41a382c50a2604541c4825709ee22043648a851672065444281a1037e209442481cf0d7e01b40cc845714cd01b638b806d15b21c7a0e7ca0115d227ea0dfc48107be36b45748a008343289c5748a20832b00240d986c302b7263423c8990824f043c02a40b38da6128a02dc05b15bd01965278a370a4228aa031c9fd092612941218a2280c31b1c03085cf1bb5018636380b31bb50056030806500c6005208fc66b0cd20052026c04d12b2125c50d41119166222441e852b11061f0c0a181b90f7e193c19c82d90222133c3004111823e185c2fe4109935628144e28a03168203f65ba802481cf18d459b40e18a561caa04ec195116e143c186870480f314ac6d9407185761dc437940678c561c042c2842f07b1017e382850f189d01664e18a0e809b286c4f087e71395003e2a08a668013003c02c805f00f2163c04787610ea61d8c39480090d96019a007c0790b1e023c0268011001e01643b087530eca1d8c0048309129e010c36480710a620b940408c750c561b2c37086e306be161403480e10fc501c602c8309009a022c038408186120ba404a804f010101e636480788103014c104851319c101e603c86c7143901e602c876500f201ee36389e280f30c2400480590ec61d4c026808f1672027404087610e520b4c03c826b025e0b94194807a813b1b1c52c407b8d96361c03d8a2912ae26c4607802480f701ec4aa8a05196226ba03dc025110a220c44481b30f8620f4240848300f62e0c50580898daa26aa03dc4ff09de16ac08484d309a2154c21d80e7071a05043e0895f1012334c1e1404d80b21d843a987630012013402f86cb011e1ca436380678d9207440338b391b0e022403d89bf142a28d40e7896480f701ec03e408992ae26c460781a080fb)) (q (ReplayFast.packedGroup 6 0x4c1be898f0bb218d414581210d8a353443f80bb0be600d202bc9db0d92280c000801f140a282c00989ab00ae263c09086c505360cdc01acb750069015e4ed800112e226ac1488a0b0e921b24501801f140a004c00489c51b422f445b988850d8a00d650a85ed0a561c5a00ec6c90026283400f8a05091e280c0008971141600744f785b9076e01e40df401d8002007c5028a0b097a130c25c8a070d96254405489708003007c5028a0b0026007440e837d057e002436589ab0002179c3b086c50de628542f686c90be622345018b39140e1c5c44281b31c4a008c14e40018d9600741be82bf14122074505801f0026283c00080350b4e1b1450a80710106123c02b86c9098601f450140838026282c02c86cb1356007440e837d0012271400086c5142a0afc0388a93110a2dbc5048a0f0b4e1bcc36485eb0fb901c6507873b0c86276a02bc9ef0026282c02c8a0f003e281450681cf140612dc50381710a422ee2000ca0b1412283c2d38013006a016440e837d0012271400f8a05141a22c449088ed0e521d4c3b28763032e28544ed8e33140e03ac1d4833102962214441823b05ce1f0c0dc8ac500022c2200ec6cb0bc211145b1801d00ae18d43b0807104ae0b1467288a102b901c600e844516c6015c3b088810d9218d44d585e1003e28144ed8071097a11bc11886af03860532038c95114061d845038d870a3a35543ba8a15138a031c4004057803a11144c78b631356007c5028a0f00ae276c05c8d8900e20b243648083110101c62228b63131e0074507805713b602e403886c91b0d02e64d582890bc21d8c090809d0d3a0cdc39d80d680e311145b1801d00ae276c4c789ab003e28146c4807105920f6c364808380d21d4c0cb80a101822852038c44516c6007402b8d89140e26ac4ed801f140a25445fd851d1aaa2e543ba8a1509da056c4e24057941e282c00f82c50eca228436286c907b6281c6c38a1514061ce403e401d888a263c5b189ab13de00744a8828d12a227bc4d5801f140a282c00986c50d922854501852b076e12846fc835b174618d42f9887f13b500762228b630bc2007c5028a0b00260b243648a030d8a28542f6801d0de61ca43b081cf0b62283a00ec5e10d92280c00f8a05141611145b183b70d8a28542958013141a123c37184c1090201e40d985b1110a283c046863504ae0572009c01316c6007402b8d5913b6325c4e2881d142611144b886c50d921b1c3658a150356280c00f8a0b13561cc450280fd0ae1015e009881d16c6253c02b8013103a020c05c85df097a1b1450a8b630d9626ac03883a113b6023c50286c90d8e05f45018a0b141e1d2410940d793561b243638b83003e0422041c013103a2d8c00e82c100fe020c13440b9802620745b1894f01ad02a63a489ab052e02a202bc013103a2d8c02b8173003a05d402a807f12a225c4503808f140a1b1c50586cb0e9226ac14b86c9015326ac4a88a0301762c2c011407f8582357202bc013103a015c3118c2080af283c02b807f1389015e5038013103a2d8c00e88650832341c47589db12a204bc14382b1057e0b944d58971065235143fd8b7304ee2ab402b8b8280ff004c5b1826905620aec50989db05ea26ac3a28a0f057e0b044b8846b17b2015e3698a0a8027004c00e805106fa32a438186250db22dec627805f02320df402e8d8900ad017615d8b2480af276c3648a0709da28141be8a030a3a09ac15882c1135606644a840518c562b64380811b00aa08440f58bbe80271d4c3b08a15141e302c0288763140e1d944ed8761141e1d4c50a87291162248447680570c1e2a6431580ff14120df400489c5175a2214443888b16de2a2c36385bd003e282c4b88a051636169c0d0819702fe1a3c30d86c9046a1eac5018013027a0494054895080af1d4c02b80058d8e001202bc0570b4a01443a98a150ec61ca400e8a05032e1c3402e837d02c616140fd839f032207cc035844b00fd017644187c30ec2283c10286c71412169c50540578ec6281c3b289db0ec2283c3a98a150e520074458892111da077422c845f00ba002422489c509da2eb44428883110e2dbc3e18a8b040a2824363801f1416015c50281970286134c05c80e501c60e343d5861d0195081600e844909da002402885df02c609144278a0507ea02e60cb84d080bb1d8c5038761141e077422c80510eca276c3a98a150e520074458892106fa177c0b18585073e07cc4e28331175a221436486c70d962dcc5b78a03141626ac05c805d0b2907ce0fd808f1a56103c63a844b02a60a820eec76513b61d845078753142a1d8c394801d03ba0df44c786c703e507ee305884f113634ac0a98c7483e701443b18a070eca276c3b08a0f0ea62854394801d003e282c50281970e1a2214443888911162dbc545883d0f261654349817f046a09044b8801312a21a1c2aa89c509da34ac63a41dd940e00246548449138a13b45d6888711122a2c41e8693048225c43648a0311ca361c36387c9003e144a028c6c700a1052e5c78bac80a31d844f78a0f0ea62854394801f1416281432885b1039e2fea00ec6c7003e282c502814b00a227bc36286c9142a280c00e87290ec21d8c5078a85006100760ee86c5142a1b1c00f8a050d92280c29586cb00a2052c31880530e022af43818bdd003a182c1768e25138a) (ReplayFast.packedGroup 6 0x285439b80130db6376c4318b2300ae3874224888507462c0407d86de81531d9c5ee84fd0e1211b4654401d80022c8c36d8ddb193225c42c2886300f201140548a1513b600044318b230db6000c3be8bdd19c20072054c04513b6000459186db1bb632644b88a0f04820a940098a0b0b6e161c0b080a90da226ac3a48b43155902a6000886316461b6c6ed8079193225c42c38161008a1b4419489db141e09040008013141616dc36d8ddb10c62c8c4d58da1029e27143258059061233841728c25024d02665a788010eaa32a4217842b0b1a05cc27e409797ba235a046c09701130abc135407783fe1c1a030c17312e1012606f8a9f00920fec42c8621013d015e50380131416283432c89db00021cdc385886316461ac435986db1162248447684ed11322814290870d11061efc3e181b909a2134c1fb80db01022714198814316120b542fe82ed05e21c0c024877d10b21a14310404b8bfa185c065404580021b6c6ed8b2310c6004c50580450406283c18987030eb22854328872914fe1c1c42a8a0700f232642c2889912e210bc502826d0a42254402d8d230552145a022c00110c61b6c6ed885500022c8c43186db1bb6190431f826d12a218ac0098a0b0c6a01645078a0d041622dc3078a0700b61d2c01281730b0625c415486df10e621ac5668043170e0ebc545868d08aa0fb40b84025941e1d2c50683131b3637d41348e131356042c15b8d4700ee246c025401380021b6c6ed886316461ac40098a0f004a281c3a5805713b60c4c044860f0c56018431f88b70c8228344b885c3015221cc4358a8b15ba09b402180b3011a02ec022801502da22f46cd8df51c26042c3828d4706f2285457885f319cd01165078a070e96183c3158a0d00c225c42e1863f116e1904054887315161b6c046804310d61e2c32a80990b0607dc05c8045140a06a4077807309c902ee1cf83c701730fbc36984c8811b281c4f78819011902ce03089710c56283445b860f0b9a15fc4f78e131032351c50a40a992e209b405940898112000436d8ddb015205944f788631646015c4ed83130026283c0128a0710ea20f438187070eb213b40d48a15170a1484502408980022c8c0098a0f004a281c3a586db1bb604d44b885c30152059407d86df05320222054c013141e000436d8ddb1646218c02b89db004a02a2059c6db01662d144a840a9826a25c42e18313140e1d2c36d87030e0e1d642178a150152173403c8055113204640878a0503ee14844d5826d103e0a6405983790dbe2bc44358721138902a627685c3140e1d2c35180fb0daa26ac14c86df10ea20f447286d31405015e02b808d8d9a285203ec09904dd015e1b18013141e00040128a070e961b6c6ed886316461c2c3be804715a62714502833115da2214443888b16022a2c3c98057011a25c42e7807c811b1d2c2e182a504821bb436f854f06d901d6023862b16f62b64001811b01f1015e569864b00ea18ac3028b7b15b2109461940258026283c00086db1bb6218c59180570b9e25c401282ed06120c4c18c831b138a276c5ee88b70e9a235c50a833118761fe43fb87bf15ba0b545d681d30c9631f403a402580021b6c6ed80570b9e25c42e685a50026283c4318b2310aa276c152874d01061d5c50a80710e0e14145ee850f140a05d42c587e30022387c36989ab14060cdc70885170049020e38187050c822f7202bc0010db6376c4318b2300f22f7402b8971026a18fc6548d3900fb000459188630db6376c09a806113b618fc0b98d5113560a540098a0f0e9a18ac5068a15066e339c4428b731942045c3698b8280af00044318b230db6376c03c8bdd00ae21544ed40798c822f4a02bc01300021b6c6ed88631646015c31f8ca900e234e450a40718002218c36d8ddb0c5628343078a0f0e9a170c591807516b6217c42e81b915ba17f45d6870f03a61bc44e240578026000436d8ddb10c62c8c2c288d719c2285400ec9c50e0e0cc450780010e9a218c59182ed195230ec21187f90fee1efc56e82d5175a074c325860900e9004e00086db1bb6218c59185c90c6a039c21f80130ece2f74384831319522be427e401380021b6c6ed8b230b92218c31a858702da039c4b88585087e281c00989db054a1b3436986d5142a280c538808d1356149c4428b7303662c046508afd09020074050817f075e27bc2d1839f030a047c0748014808b0ebc1e5813f140500763a785c703cd004e00086db1bb62c8c1018862800328443638a110026283400f8a0b000200745078057008a281c4b885b30d8a1b243658a1516721d2439c878c808b282c0008971003a283c2d9801300b2007c50286c5142a01c4022885506f90116505801f140a0074507801300b200044b885b30d8a28540388771057601141188642808b000402240718ee22d8c509881d05761b2439682311406073c4f7405794220074507800112e2282c0098a0d13b6015c4d58891109a1fa401a81be80af1b2c508401d8002007c5028a0b0026283400e87290eb61dbc3b68a1513b6281c2908c03110a2dcc365803592e226ac3a48166803b00045058013003a1b2c4d58749006a2d8c509881d0bb21bcc3628287057628542f689db066e1cc45824035803a1b2c0008057006a0aec6728044806b007436580570002282c3a489ab0d92280c4b8801f140a)))) (q (q (q (ReplayFast.packedGroup 6 0x218c591801d0b4a05e45028035140e003450a85210e6a00941848313138a276c64088851602015c50785dd0bb625c407d8d4880af004c00086db003a05e45028b2310c6009418489c5001a285418989db06620bb401a8a070a421cd464088830f7e0b5c07280e305aa222c3c9888516de16945058ddb1162248447686511876164c2ca8971043605542f1802f13dd009601a8a070002003450a873500261b6c00e8179140a14842d28a0b1bb6218c5918025141e1944386888511062dbc3e1859500ae1df403089c510a21d240bd80db14ea13b4269406180021b6c012800d006a2c8c4318ddb003a015c3be83630026282c2d28a15141e1944503873502f22814290870d110a2dbc2ca8593111220f444181b90f861efc35886b711622484476814300c2283463a84ed09a613445c280e301ca10f41c689ef005a178c4b840618ca233fc02c806100971e1419d87a50fe60bec16b80e3009501861fc83bb0c02135c0aa8a9e80b3185c0ea85fc80971e043d28bf30f521fcc0eb82fb05a9011667f859309a6134458480e301ca10f41fd804a804b000401a801d0db6376c2ed80fb13de17744b88a07001a285439a801302f228144318b23040619f44ed84ed054a2e6c436886b0f862b745768ce31389003600e80010db6376c4318b23008a015c3aa8045006a281c00980010db600740bc8a050b4a282c6ed8863164622c449088ed141e1d2c01289db00b205cc15685e304d226ac53b89ef01f60af436f895110e621d40a08a8b109220f400680370a3e148c27684f5016231d4506405980022c8c43186db1bb6004c00e8035140e011401289db141e05e450589710bea1b444d587490482018438380710a260e8c212858b141e09042d28161029e192c302805880e3000414c801d0b4a004c50588631646384c087816103621f3c54d8571155a27141948af080c318fc45b857f0f89015e3818705116e15fc70940258eb201d4381863f116e15fc01240458002218c01a8a07003a004c50586db1bb62c8c176830906260c6c65489c513b622dc3a780450c96015c50780590c0a108c19e817312e22f640c9405793b61774400875512e210ac3558235112e064a022c001006a281c4318b230626276c3a7801d0b4a004c50586db1bb601144f780fb00ae17744b882a5173621cc42485950da21d2202bc001006a011407d89ef140e218c591831313b61d3c65484150612271417680130db600740bc8a050b4a282c458892111da283c0b886d11356368414a86df10da21cc3df8a8b10920b5c1008593180e0ec454f4045800200d4503886316460c4c4ed874f1952105436d8ddb0612271400e85a50026282c1e985e30bb6283c36881b4806b000436d8ddb10c62c8c01a803980ae0c6418d88b7012d00d600980010db600740bc8a050b4a282c6ed8863164622c449088ed142a011401a82ed06120c4c4e289db06621cdc38788851106222c5b787bf0f2616542c982d705aa0394071821b02aa00bc4f785e30bb625c461d8a0e806b285400e80010db6376c4318b23006a002c4ed8039055a25c4030863500e1018600088630e060004591801d10c61b6c6ed80350016276c01c826f04d20abc0978013141628543b38a0f055e0a1c13f86d705ca12544e283310b5d00e650a80010e6e2c8c4318013141601142d286db1bb605840b9857f02ea16044b88bdd054a33843848c75138a1d9c5068331175a283c2fa82e7110a221c2d78241075e1f4c545848f0d2606dc22a803907d5002e3b582ab04d215fc0ba800a806b000459188630026282c0228a150db6376c42a8034808b2854328888d141d00d64d589db066e000439b86db1bb629dc00e85a50026282c5918b050e1e1d2444281730bc62c0413486df057a057a00ec0131416000436d8ddb10c62c8c4588921008a276c00e860f0c5618d431f820b141a01645078ca90e9a00d402b8a1500e225c40b98d511a2e26ac53b82bd12a22afc19b8b05110a0b9c04f8b73071a10f413b833f014a2aca02bc757010500d600086db1bb6218c00e86350026282c3158059041601144ed803501122714030832906a2015c4d581470e922ada030c00110c62c8c36d8ddb01122714023804513b6007431a8a0f0e9a18fc6548013141618ac02c8a0d0c82183c18e82e5037219e442f87cb02620182044c035008a02243688da08113281c02289db00021b6c6ed8863003a18d4507874d164618fc654862b141a22dc30780131416015c4b882a500420a9c430895116e6026c044889c80af00d40138a05140e01144ed80010db6376c431801d0c6a283c3a688b701fe2c8c31f8ca90c562834009820b0c1e282c458892111da05cc6a88d17135629dc15e895100b61b7c436887310d606e45458849153607d405380b0806b00044318b230db6376c00e863f195218d4507804513b6004c5058a150efa01c40238971138a05cc6a883311a2e29dc2d782bd00b5007602289db0026282c00086db1bb6218c5918079193216144b885b7003a026450a80a9140e015c4e2830919c213b444c842f140a01542908119021e202c1358af112a20ca41578aef16ea00d202bc00110c6004c50589db16461b6c6ed8c9912e201e404c80a9142a0a942db858702da1614169833100ae09140b4884f044e0e7c207844b00d622aa02bc9db0002) (ReplayFast.packedGroup 6 0x6cc5b9801f1672006c024802d02d205ac38f8445001a1a1419180c501ee308c0f04049950a00b603c81f1063601fa00dc6c7001e012400680090046361c00d80570a4e1c2c342866d03562c5444281b3019a030c00f81cd1292111401640578e1606ac342866d03be2dcc44286c7123d006e02480231b0e003c3858009001a1a143b28d7900ea2ce400d806f12ae26c44e4833900572b5c5b0401b8e162ce41b18d87001a1a1400086bb0d6a1b0c39c88ff110a220c44481b30f7e1f0c0dc883d00563184066879d1256006c46984ef028616ac22c86c70e3e015c4db80590095015e39c8b6112ba2c240884049801e1c2c0118009001a000435d86c311e2249445a8a19138e26b439c804906c61d946bc8075102e2ce450f84ef16b2193c026c8830f7e1f0c0dc814309a2016467f83f90095012600489c7001e0ce4006802314321ce46c3870b0d0a0004363801f123e2ce450b888909de20f40d2400f801e1b14513400f8d8e003a01ac173026a22dc37d827080671d445ca400f8046003434280010d9600cc03a86c50012033c222800e8067007c00486850e521d943a98a4314b205140a88a010bbe041c618807905da01fc0f8402d91b6069a012c73b1759008e3b1813701060c6c45b400d80021afc35d86b50d860034531899d1492299400489d1004628f40e48763007228bc03a8a670d9228842958025169a1b2c4af89b9092e1dd442a89e6804b28842d285cb0bbe0dc46da40238002003435a8a630046023c51785210d8a299a011c001001a1ad453186c7001a000435a8a630d86267435d8a650046257c25486c514ce00244e886bf14a6007c51784ef005a00940d983130eca2214365806d067226e2016c54b0d921b2c46a40258ee6279c6988c808047003400086bb14ca1b0c4ce86b514c600244e886bf1492008c39487650ea6279c5338c81110a2dcc36586c7088a10c2011c0010d8600344ce86b514c60b042a586bb14ca1afc52480750d920f6c54286c50d8e11146da897f14a5003600086bf0d6a0034525881d06fa1e5c3b08025146e00b42f286c903a22f9c011839112b1008e35f86b514961b2c4d9800913961e5c51580bd004601340d986c500661b1c4428a4f079a2daa019c625027500be4f085690e7a12ca016c02d00021afc4fa8025146e20741be86b5149600244e587610d8a1b2436386cb0dd6350452781d1098e29144d986ff0672126409d873d13c100b600086bf004a28dc4fa84a5103a0df435a8a4b0012272c3cb86cb0d8e26cc52286c50d92293c03281d1067220bc24c88250e7a21244f088c501a1009640e888d06f9003600086bb0d6a00345348b630d8e1764012802d0eda1b24118846f097a2d3415d8d11029900b601280010d762d8c35a8a690d8e007c5198a571482385c6f4802d0d9229f42228a2512c6260c0558023052e062c46f402d80021aec35a8a690d8a000435d89eb1c2e37a4520802516c61ad453486c7003e28cc52b85d91bda076c69d8885088a2dcc113841901e5009600086bb0d6a29a43638a5713fe0094394876d0ede1d6c52086cb1bda000435d89eb0d6a29a46f483370d921264512402580021aec4ff8b630d6a29a43638a57003e17643658de9003a258c01e8093130603643648a24803b1b245a68a250d8a111459c8479076e260c35e8824801b003400086c30d6a267c2ec87610c6a1c04381801d16be2baa00ec6350ec21c0c38085d9003a340c1858d2b02a6146200ec6350ec217645ed83d880272a7c3c0818102ad003631a800d0bb205642c2400d8c6a000435a8025001a2e7452a400d8b1e000435a801302da05cc4c08025003a297410189e9111a28fc48288cd1276058431a85850b4a05e42ed8a31034627f40168755169e011c17689d30da221dc4dd87e1065600343df80e505ad00b600086b513d229ac3ef802c803b080c00086b5111a28fc03a8c7f0e521d542e481790bb623845358a551462068c4fe83f5003a148425284d1105a06cc5b380298dae288a012c01302ea05cc00086b50b0200a452a80250cc200ba012c0010d6a18d410181750b0202645358173130227a44468a5d006a1b544dd82810066226422484290da61f1c270811f11ce0092019c29100021ad451f8905119a24ec51881a30a4234ec442888316e61f0c0c18afd04ee13442698187024602141fd83f90f0500a600086b50c6a080c00981750b02026453580030e5205cc4c089e9111a28fc0b681610b1e0074019802d11321b5c6708028805b000435a8a5d0cb228fc48288cd12761afc35d8a310346148460188830f7e1f0c26884d307ee0fec1fc80db0102274c1988b0901ca038c16a802d05e2055c02440358846383c1c9819f082500ce2c0817502e618d40178665006609140c8884e80670c24670834d05ca10bc093402f840618d46128a8f0c0a11243f18899032201ac232802584b21aa200ec58f14d627a44dd828103160a4457e8b0516e619644428a5d1a7628c41a580328027004c31a85db0b0d004e31a80131c1e161c00086b50c6a004c0ac80030eaa29ac394883114aa080c4f4888d147e2414466893b02f2238451881a300ee297429082ed0612300c4e98883066230d2009c6350b150036195857111ee1f843f28b730f7e21243f682d50192148c0ec802e8003004c00086db1bb6)) (q (ReplayFast.packedGroup 6 0x2600086b5000a1b0c4cf8d9f1bb600e4535800d0bee18ac03a83150e5227a40048c750a0a143c5ee850d146207e40ba807918a21694007801b13a6005c4c0801d8bc60e940088d8e80371a640f2844b0321005e006824100021ad400288cd12761afc35d8331004a220c44387bf15162d6c349841d0c3e215c3d282f301be0b5a007c64b0ca222bc52a85cd1c1d002600280010d6a367c18a89e90d86267c6ed80750e5200e4535800d05da0c2418d89d3066200244b0800f1302090415183670ff21fdc3df8add05aa2eb40e9864b10f5003e00086b5000a1b0c4cf8d9f0612274c19882ed1bb618ac0068173026a326419e8a550bc6006a004c00500021ad46cf831513d21b0c4cf8ddb007229ac18489d3066201d437e831b05da1ca4315800d0012003c4dd8017130205cc15e8035067a295400dce0f0ca2182c01281d30f6d005e1768241198a22e43fb81d315ba21ec3258bac801f001400086b5001e1b5452a400f80021ad43618005133e376c6cf8309001a00e453580750e520c544f486fd001227f44e9833117be0edc01440098612274c1988ca906360c64176862b097e06141d1846902de173419e8435130229540b6826504ce10141208bd90ca200544dd8025016e222c069879302720daa002c00f103a0df400d80050ec6005a002c00f00021afc00e89e1000a27d41be881d0012272c0068a370ea21b1c522801f145606743628a4f00ca2bb4442888916e606cc41e802b12b2130c365840d0bd61b2402081d1092206f460e85aa80571afc254802e8037003c40e802b0ec6006a015c00d001e000435f801d13c21b14527873b000a27d41be868500361b2c25e86c705b60afc0e0401b8d8e003c00086bf146e003434286c5016a0df440e80091396291c00e89e1149e009444181b900b21f0c4428b6f111615a439d892f11f222fc522801f145601940ce8cff0036050c58484d30f020fec1fc80450bfa038c54f87a90d16063410e401d801e0df440e801d0eca0c4c18b805d189d0076007837d103a1d9415d800d0d0a190a002c00f00021afc1be881d001a1a140028729003a278415d86c5149e1ce451b83150c85007600780010d7e0034002873b00390016000800f0d7e001400ec6c5149d0016000800f0d92074424986bf001a001451580310d8e2912002c70b0009005e5bd805f007604da007c6c9001e2d8c00680010d86264400e8947092e00ac4b3802d132a014401e80170e521d943a9898b134609040a080430f26023c6a288a713260cc417684ef032a2622021c8410aa613bc0478992807b1b1400086c3001e00b44ca80510092266c00e802b008626444a38497001a268c39c867b007a22144448bcd036620f424083af011e264c27785ab188a154c22a83d5017e02bc1f6405193222d242938027134500b6362802c80930004361800f132200744a38497001a1a14024402d801e2d8c3b1809d00021b0c4c889a300a20004361800f132200744a384970056259c5b18763013a26244d1802d0a8501262e585df07ad00b6055829716c22c2c5fc402b80021b0c0078991003a251c24b8b63001a1a142f0802d0d96019c4c38049013a262436289a318ca0ce401580518a3614ac06a899280930004361800f132200744a3802d0d96261c0558b630bc2019c4cd800d132a045401ec25b0cf500b600086c3001e264400e8947092e2d8c00686850e521d943b18753131626544d181411962149c4c386d5003e319c4c981c50e1900760078b63001a1a1400086c3003a259c2f0803d132a01243a989a30d8e00b2024c5e1007a220436380670d8a1d0201ec7630d3900b600086c31322007c4c9852b001a1a14633899905922d8c2a584910e7203d45d380a107aa01a43b28880803b0004361800f003a150a00bc01700a1007600086c3001e0454006800f00021b0c4c8801d07aa171434286c71332007c63380e11325007600780010d86177c36289a30d8e06b400680010d8626642d980010d86007c4c9899904e600343428c670a5630ac42488870e1a2f0c39c898b088e2652007c00d0d0a000435d800f003a11144c1802d05820f6c36486c7172e1b143948a2514ae007c6f681c70b6628cc2628cf0805b1b2400780010d76258c512802d00021aec00789eb092e1b2c3628de91bda2e8c2958005146500b600780010d76258c00e82bb005a1dc4118402d801e1b146f680010d76289424b800d0d0a369436386cb14ae007c6f481c7146602ac07a401d8d8e000435d800f0d92289401689ff14ae007c02486cb1bd200744b1803d01b2024c4c1404980021aec00f8a3314ae124c0068729006237b43ae8a410336147440d402d80021aec00785cb0bc2260c52b89ff0d92289424983b7005a20944248597174900b600086bb003e28cc0de86c51bd9003e364800e8047154c41c883716de1f0c0dc81430089006e2778521124e3434268400f8d96006c0118049001d008e160831304d6026c45b813a801f006c016800f0e16008c00686850cda27744ef805713b100b62ef802c80af00042488527001a2e9c03d4049801e1c2c00481ab00460034342866d00021b1c00f891f167222144448b73036620f402485df0bc22a146bb816b101e03145be84ef12ea15c451640498046003c385800d0d0a19b400481ab123e221c545888516de) (ReplayFast.packedGroup 6 0x367c00086b50d86267c6ed80470012002c3be871d15e1002e00086b5001a00146ed8d9f0d86267c004804702ea338444c8a3109da1ca41848173130205b451f875914d614840058af1012a0ca41bc871104d62214444811916de20f402a8b7d085e10944fe85850c0a17342d2864b14aa2dfc0bd89ba8017001400086b5001228fc6cf86c3133e338444c8a310a4213b46ed80470e52003406d810f09a601543e1842511061c345ac864b0c0a2972004c00500021ad46cf86c3133e376c00589d3008e1dac4f487290612003401c8a6b0012297432788cd12761aec0078ce10a0a2f7451881f902ea01e42c5826f04d20a1c00889810482004c441888b03721e4c67f801706ce041417c4017861209bc194828115e2022c076401380021ad43618005133e367c00589d31bb6003c67085051462011c3b587290012297401c8a6b001a339c45980290501003e0028d9f00021ad4361899f1bb6002c4e980470e520c24006803914d6002452e864f0c1e18fc320800f0b0609bc33c8af105d20ca40e98ce7075a17f2007c0051b3e000435a86c3133e376c00589d3008e22dc3b587290012297401c8a6b001a003c0dd888719ce0ca41408af101e228c44598028801f00146cf8ddb116e03fc00086b50d86267c00589d3008e1be4320863f0c1e1dac4f487290612003401c8a6b0012297432788cd12761aec18e85fd0652074c673812d05d2222c5188a750cf21e4c67f858904d605cc143898104820d9c0fe82f88017003c00680010d6a0014361899f1b3e376c01c8a6b00122974327854b002616142c585a5001605cc0ba898117ba00bc441888711161efc0dc8a8b0f26016400b89e90e762d6c30a8b57001a090400086b5000a233449d82d706ce0dac1518101023a1e7a00bc3130ed61c22009c00500021ad4361899f1b3e376c01c8a6b116e004c00b832906620ce44f489bb0ed6052457a401780021ad400286c3133e376c0b989811b3e22dc07f863f1952183c00b800d00021ad400286c3133e367c6ed803914d6002452e864f0a96233449d8ce7013e220c44387bf03722a2c02c801916b609042e2801d0d21006600280010d6a002452e86c3133e367c6ed803914d62414466893b0d7627a43b588a914620fe41fb804a802700146cf8ddb0c1e003c00680010d6a1b0c4cf803914d6002452e864f0b1216940058013175e260400c8ce7110e2a2c5ad801e8033001400086b51bb61b0c4cf8d9f0c7e32a400b401380021ad40028ddb1b3e1b0c4cf800b0c7e32a401c8a55003228c400980178e52020a009c0051b3e376c45b860f001a000435a86c3133e00e4535800914ba193c0d7809f0036220a007c0010d6a00146ed8d9f0d86267c007803914d60cc400f400f801e001400086b5002e28c46cf83991bb6007c00680010d6a0014361899f1b3e376c01c8a6b001229743278905119a24ec39d8025013e220c30b86150f8606e430081d70026135c26a852f0a5a13e2009c00500021ad40048a5d001a1b0c4cf8d9f1bb600e4535864f037218040eb81d9120a233449d80e301be2a7c3c0838f0f520ee41dd8a230da62952007c00500021ad400b8a31001a1b0c4cf8d9f1bb600e4535800914ba193c48288cd12760fec1fc83f7001e05840b9898110aa27a4198802511061efc0dc805900560b5416c810301c6004a015c00d00021ad400286c3133e367c6ed803914d6002452e864f004a220c0dc8059110e2a2c3df824106621cec1fb83f907f6152c48288cd127607642fc8a9f0d1e1a4416b85c505e600fa007c00500021ad400b8a310056002452e83f707f6367c0078bdd001a1b0c4cf8ddb007229ac3278905119a24ec2c3800b005e220c3df81b900b200b40ec8a9f16ae0b5a017c64f004a339c4f4872906261c22005c03914d60cc419c89e913760c4c005402d800a367c5ab82d48057001400086b50012297400686c3133e367c6ed803914d6193c30788b70b06006c4418025003f21544f4401b81fe001400086b5001229741fb83f907f60034361899f1b3e376c01c8a6b0c9e2414466893b0f8606e402c85fd0f0207640eb877f153e1ea429784d308f6021c05180ad12c226ec04d8c92802f00146cf800f17ba003400086b50d86267c6ed803914d6002452e864f0a96233449d8ad310aa1ca44f480251106221c0dc8a8b00b2005c30788b70df6160c2fd80ff07ea006c4c0824116b6072c2e2801d882e10e401f401b80021ad400280090d86267c00686850d760ab403984e0802f003400086b5000a1b0c4cf8d9f1bb600e4535800914ba193c42a89e9004a222c3c988830f7e22143e9833115a61ca4089800f17ba152c482893b08921c1c64c85870746108c176898102c227f403184e705ae0b5412085c51676288c0eb836b076604ca007c0010d6a1b0c002899f1b3e376c3208079001e001c518400f80021ad43618005133e367c18c8ddb0c82003c38340118bc60af463b400f89da000435a86c3000a267c6cf8ddb00f20c640ba804f00a60e64006803914d6002452e864f10aa27a4012888511062f345b987c3037233fc00e8981001e173443b80ed04de023436b8091094611f2007c0010d6a00144c084ed0d86267c6cf83191bb605d402981f9120a233449d800d0d0a0e942fa8011071603b436989bb1446060c2958a9f09a5))) (q (q (ReplayFast.packedGroup 5 0x1b344fe851d10362952008c00500021ad44dd8009001a1a146ed8d9f0d86267c00981a3146227a40058a3f0636004400b896100b6006451186cf1c261df438240198a3a00ca00bc2bd04e1004e013877d15a5004600280010d6a1b0c4cf800b1b3e0c6c03e8011059e2f5a008c31b013609ba005c0110d9a004436880010d6a0014361899f1bb605cc4c0800d14aa16cc00980090022009c0d18a311b3e002c4e98a3f120a233449d89bb16fe211442687c303721fa443b89e906261d6403a870314ba183c45b805919fe07d42fe80ff0f0a075c58485231521004e002801100021ad4006864b0026297432686cd14a9004e0028d9f0022009c00086b50016274c361899f1bb605cc4c0816d02ea0584006862b00ea213c303875903de27a40358241032216142d286d113760a443668a55168e21da008c00b000a376c00086b50d86267c0b68175001228fc6cf800d14d61ce4008864b0ca2193c52a8a5d0c56037442786071462068c1fa81ef0a42134403587c3032220dc0b28b7d13f90046006800500021ad40048a3f14d61ce400586c3133e367c6ed801114ba18ac06e884f1462068c1fa81ec8023001400086b514d6002c4e9801100021ad40028a6b001228fc48288cd12761b0c4cf8d9f1bb6003434289e90efa0cc40128ad3110628c40d187bf0f8606e42908b090bfa211c16a4011801a001400086b5001228fc39c800b13a61b0c4cf8ddb02e626040ba8d9f06c60c4c0078a3111321c1c31f826d12c200446ca86d70da626ec52a8339052e07a2008c0050012000435a86c3133e376c0ba8d9f0626002c1b1800f14622264383863f04da016c4b088b701fe183c0068a3f0e72274c0b98981120a233449d86bb16b222144418887111206cc3df81b9151620f402c85fb0bfa20641fa81d713fa004427d8c470f0e1fc417d801306760432009c3f5000a002402d8ddb0afe000435a86c3133e05d46cf8899001a1a1421b843d126e1204103848b144500462a981290aa1003e006800500021ad40048a3f0e72274c48288cd12761aec36184ef0a420134386400b800a376c00086b50d86267c0b68175001228fc6cf800d0d0a011c184800b0c5618fc6098a5d03c619e406d8a31034609ac007877d14d60de4290864f063a134c3d88852801f001400086b51b3e376c005862b14ba1b0c4cf804702e626040b0800d0eb227a412086cd0da229544dd864d0b66053a005c00500021ad40b086c3133e376c0b981751b3e011c0068009001627a4342877d130209040078ce1021e0154212842f0b0a16940088a5d0d9a1b4452a89bb0c9a053a008c7190c09003e002800d0d0a) (ReplayFast.packedGroup 4 0x1cc2ff401182c6297418989fd08c2161c307863f116e19046cd89bb002226042e282691bea384c136870506f204bc6a3872915e229ac4e9864f17c50046189812a8007002c00280010d6a0024361899f1b3e376c00686850026068c008831b0005004600086b50d8600144cf8011001200343428ddb1b3e004c0d189e91b86002c51f8905119a0ab413782691302024414382af0482258402d812f0282006c4e980191a8a0dbc0bb832f05e20bcc57d8ae50ab20e6441d80171516183c34a85a50b11006600086b5000a00343428ddb1b3e1b0c4cf80090022002c1378269055e04bc00d89d300b625840488013034627a451f87fb0ffe2f3441e847d006e0e644fe80191892295200dc047162e1df200cc0051bb6002c00086b50d86267c6cf8017116e16242d280ff0c1e0cf452e89e9001228fc0088269055e25840a0805b001a0ab44c08241050e1a1400981a31462370c48288cd0c9a008400c844310c2219c29182f116de20f40c4856c80330034326800500021ad44f48009147e25840a0805b0d0a376c6cf86c3133e004c0d18a311b862414466893b0045000e45b8002802300146cf8ddb002222dc00bc0051bb6000435a86c3133e00343428d9f0012004c00581a300071a140098a311b8628fc2c58077000632a43be83a3165e)) (q (ReplayFast.packedGroup 3 0xc4c00580091bb637d413482b9025e003400b8006801b18ac19e818f00ed001e00180010d6a1b0c002899f001637d46cf831304d20ae40978ddb14ba001c30788b71c26004a003c0051b3e000435a86c3133e000c1898ccd0022000c1b180010d6a1b0c002899f1b3e376c0068a6b0c9e003c5188dc7000e06a2008c0050016376c2c380010d6a00340028ddb1b3e1b0c4cf8009147e002c001801102c60c4c307863f116e19046cd807d0b120e7c00a88bd1bea384c136812f0026005e48d80468027003400280010d6a2974361899f1b3e000c6a38a6b0c9e002451f873913760d8c34286bb13a6003c19c8a31013e) (q (ReplayFast.packedGroup 1 0x365c0028d9f0016376c003863f0b1600146ed8d9f000e18fc00880010d6a1b0c4cf80030626002c004811300ed001e0028d9f00021ad4361899f0006) (ReplayFast.packedGroup 0 0x21b0c35a80051b3e267c00580030626)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095578 : (runProg 6 (evenMask 217) (s1095578,get4 s1095578 0) p1095578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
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
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  intro h58 h106 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s1095578 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u6 Z1073 6),Z4112,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1880,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z368,Z3881,Z368,Z368⟩,Z1365,(R (R Z2191 u41 41) u59 59),Z2857⟩,⟨⟨(R u6 Z635 6),Z3970,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1510,Z2354,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z899,Z4045,Z899,Z899⟩,Z1635,Z2583,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3718,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1142 71),Z4128,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1935 70),Z2779⟩,⟨⟨Z474,Z3909,Z474,Z474⟩,Z1390,Z2232,Z2903⟩,⟨⟨(R u7 Z694 7),(R Z3993 u106 106),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1530,Z2385,Z3247⟩,⟨⟨Z939,Z4061,Z939,Z939⟩,Z1725,(R u123 Z2638 123),Z3375⟩⟩,⟨⟨⟨Z187,Z3764,Z187,Z187⟩,⟨Z1181,Z4145,Z1181,Z1181⟩,(R u71 Z1988 71),Z2797⟩,⟨⟨Z550,Z3926,Z550,Z550⟩,Z1417,Z2268,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z758,Z4012,Z758,Z758⟩,Z1561,Z2422,Z3276⟩,⟨⟨Z988,Z4077,Z988,Z988⟩,Z1768,Z2664,Z3445⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3828,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1215,Z4161,Z1215,Z1215⟩,Z2028,Z2833⟩,⟨⟨Z592,Z3946,Z592,Z592⟩,Z1468,(R (R Z2323 u105 105) u125 125),(R u123 Z3083 123)⟩,⟨⟨Z845,Z4029,Z845,Z845⟩,Z1586,Z2466,Z3301⟩,⟨⟨Z1035,Z4095,Z1035,Z1035⟩,Z1836,Z2688,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1093 70),(R Z4116 u106 106),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1889,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3885,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1376,(R (R Z2196 u41 41) u59 59),Z2871⟩,⟨⟨(R u70 Z661 70),Z3975,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1514,Z2363,(R Z3210 u122 122)⟩,⟨⟨Z905,Z4049,Z905,Z905⟩,Z1639,(R (R Z2591 u113 113) u122 122),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3724,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1150 71),Z4132,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1944 70),Z2783⟩,⟨⟨Z481,Z3913,Z481,Z481⟩,Z1395,Z2236,Z2908⟩,⟨⟨(R u71 Z720 71),Z3998,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,Z2389,Z3264⟩,⟨⟨Z949,Z4065,Z949,Z949⟩,(R Z1743 u106 106),Z2649,Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3789,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1193,Z4149,Z1193,Z1193⟩,(R u71 Z1999 71),Z2805⟩,⟨⟨Z566,Z3931,Z566,Z566⟩,Z1421,(R Z2272 u106 106),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z781,Z4017,Z781,Z781⟩,Z1565,Z2434,Z3280⟩,⟨⟨Z999,Z4082,Z999,Z999⟩,Z1778,Z2674,Z3479⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3854,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4165,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2048,Z2838⟩,⟨⟨Z607,Z3954,Z607,Z607⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),(R u123 Z3087 123)⟩,⟨⟨Z876,Z4033,Z876,Z876⟩,Z1610,Z2473,Z3305⟩,⟨⟨Z1043,Z4099,Z1043,Z1043⟩,Z1846,Z2692,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1100 70),(R Z4120 u106 106),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1901 u69 69),Z2754⟩,⟨⟨Z421,Z3901,Z421,Z421⟩,Z1380,Z2224,Z2883⟩,⟨⟨(R u70 Z670 70),Z3980,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1519,(R Z2376 u106 106),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z916,Z4053,Z916,Z916⟩,(R u65 Z1670 65),Z2604,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3749,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1156 71),Z4137,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1950 70),Z2787⟩,⟨⟨Z490,(R Z3917 u106 106),Z490,Z490⟩,Z1405,Z2241,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z727 71),Z4002,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1538,Z2399,Z3268⟩,⟨⟨Z973,Z4069,Z973,Z973⟩,Z1749,Z2653,Z3388⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3806,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1200,Z4153,Z1200,Z1200⟩,(R u71 Z2004 71),Z2811⟩,⟨⟨Z575,Z3935,Z575,Z575⟩,Z1427,(R (R Z2297 u41 41) u61 61),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z789,(R Z4021 u106 106),Z789,Z789⟩,Z1573,Z2456,Z3284⟩,⟨⟨Z1003,Z4086,Z1003,Z1003⟩,Z1798,Z2678,Z3509⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3861,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1321 u122 122),Z2059,Z2843⟩,⟨⟨Z616,Z3959,Z616,Z616⟩,Z1483,Z2331,Z3098⟩,⟨⟨Z884,(R Z4037 u106 106),Z884,Z884⟩,Z1614,Z2483,Z3309⟩,⟨⟨(R Z1053 u69 69),Z4103,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1850,Z2696,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3707,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1110,Z4124,Z1110,Z1110⟩,(R u6 Z1915 6),Z2764⟩,⟨⟨Z453,Z3905,Z453,Z453⟩,Z1384,Z2228,Z2892⟩,⟨⟨(R u70 Z677 70),Z3987,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1525,(R Z2381 u106 106),(R u123 Z3242 123)⟩,⟨⟨Z928,Z4057,Z928,Z928⟩,Z1693,(R Z2619 u59 59),Z3352⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z1170,Z4141,Z1170,Z1170⟩,(R u7 Z1962 7),Z2792⟩,⟨⟨Z525,Z3922,Z525,Z525⟩,Z1413,Z2257,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z739,Z4008,Z739,Z739⟩,Z1547,Z2412,Z3272⟩,⟨⟨Z978,Z4073,Z978,Z978⟩,Z1757,Z2657,Z3432⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3817,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1210,Z4157,Z1210,Z1210⟩,Z2019,Z2817⟩,⟨⟨Z579,Z3940,Z579,Z579⟩,(R (R Z1454 u25 25) u61 61),Z2304,(R u123 Z3050 123)⟩,⟨⟨(R u65 Z821 65),Z4025,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1582,Z2461,Z3294⟩,⟨⟨Z1022,Z4090,Z1022,Z1022⟩,Z1823,Z2684,Z3543⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3866,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1346 u25 25) u59 59),Z2063,Z2853⟩,⟨⟨Z625,Z3965,Z625,Z625⟩,Z1506,Z2336,Z3198⟩,⟨⟨Z894,Z4041,Z894,Z894⟩,Z1620,Z2487,Z3313⟩,⟨⟨Z1057,Z4108,Z1057,Z1057⟩,Z1866,Z2710,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1086 70),(R Z4113 u106 106),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1883,Z2736⟩,⟨⟨(R u1 Z370 1),Z3882,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u123 Z1367 123),(R (R Z2193 u41 41) u59 59),Z2858⟩,⟨⟨(R u6 Z641 6),Z3972,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1511,Z2357,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z900,Z4046,Z900,Z900⟩,Z1636,Z2586,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3719,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1144 71),Z4129,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),Z2780⟩,⟨⟨Z475,Z3910,Z475,Z475⟩,Z1392,Z2233,Z2904⟩,⟨⟨(R u7 Z697 7),(R Z3994 u106 106),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1531,Z2386,(R u123 Z3256 123)⟩,⟨⟨Z945,Z4062,Z945,Z945⟩,Z1731,(R Z2643 u113 113),Z3376⟩⟩,⟨⟨⟨Z188,Z3784,Z188,Z188⟩,⟨Z1184,Z4146,Z1184,Z1184⟩,(R u71 Z1993 71),Z2802⟩,⟨⟨Z552,Z3927,Z552,Z552⟩,Z1418,Z2269,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z760,Z4014,Z760,Z760⟩,Z1562,Z2424,Z3277⟩,⟨⟨Z994,Z4078,Z994,Z994⟩,Z1769,Z2665,Z3467⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3829,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1269,Z4162,Z1269,Z1269⟩,Z2033,Z2834⟩,⟨⟨Z596,Z3948,Z596,Z596⟩,(R (R Z1476 u89 89) u125 125),(R Z2324 u105 105),(R u123 Z3084 123)⟩,⟨⟨Z872,Z4030,Z872,Z872⟩,Z1587,Z2468,Z3302⟩,⟨⟨Z1037,Z4096,Z1037,Z1037⟩,Z1837,Z2689,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1095 70),(R Z4117 u106 106),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3886,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1377,(R u123 Z2202 123),Z2872⟩,⟨⟨(R u70 Z664 70),Z3976,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1516,Z2365,Z3211⟩,⟨⟨Z907,Z4050,Z907,Z907⟩,Z1640,(R (R Z2592 u113 113) u122 122),Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1152 71),Z4133,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1946 70),Z2784⟩,⟨⟨Z484,Z3914,Z484,Z484⟩,Z1402,Z2237,Z2909⟩,⟨⟨(R u71 Z721 71),Z3999,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1535,Z2394,Z3265⟩,⟨⟨Z950,(R Z4066 u106 106),Z950,Z950⟩,(R Z1744 u106 106),Z2650,Z3384⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3791,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1194,Z4150,Z1194,Z1194⟩,(R u71 Z2000 71),Z2806⟩,⟨⟨Z569,Z3932,Z569,Z569⟩,Z1422,(R Z2275 u106 106),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z784,Z4018,Z784,Z784⟩,Z1570,Z2435,Z3281⟩,⟨⟨Z1000,Z4083,Z1000,Z1000⟩,Z1780,Z2675,Z3498⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3858,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4166,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2049,Z2839⟩,⟨⟨Z609,Z3956,Z609,Z609⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),(R u123 Z3088 123)⟩,⟨⟨Z878,Z4034,Z878,Z878⟩,Z1611,Z2476,Z3306⟩,⟨⟨Z1045,Z4100,Z1045,Z1045⟩,Z1847,Z2693,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3658,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1102 70),(R Z4121 u106 106),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1903 u69 69),Z2755⟩,⟨⟨Z434,Z3902,Z434,Z434⟩,Z1381,Z2225,Z2884⟩,⟨⟨(R u70 Z673 70),Z3982,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1520,(R Z2377 u106 106),(R Z3235 u61 61)⟩,⟨⟨Z919,Z4054,Z919,Z919⟩,(R u65 Z1673 65),(R (R Z2615 u49 49) u59 59),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1158,Z4138,Z1158,Z1158⟩,(R u70 Z1951 70),Z2788⟩,⟨⟨Z493,(R Z3918 u106 106),Z493,Z493⟩,Z1406,Z2242,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z729 71),Z4003,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1539,Z2409,Z3269⟩,⟨⟨Z975,Z4070,Z975,Z975⟩,Z1751,Z2654,Z3390⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3808,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1202,Z4154,Z1202,Z1202⟩,Z2005,Z2812⟩,⟨⟨Z576,Z3936,Z576,Z576⟩,Z1428,(R (R Z2299 u41 41) u61 61),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z790,Z4022,Z790,Z790⟩,Z1575,Z2458,Z3291⟩,⟨⟨Z1004,Z4087,Z1004,Z1004⟩,Z1799,Z2679,Z3510⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3862,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1322,Z2060,Z2844⟩,⟨⟨Z618,Z3960,Z618,Z618⟩,Z1484,Z2332,(R Z3104 u122 122)⟩,⟨⟨Z886,Z4038,Z886,Z886⟩,Z1616,Z2484,Z3310⟩,⟨⟨(R Z1054 u69 69),Z4105,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1851,Z2697,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3708,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1122 7),Z4125,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1920 6),Z2765⟩,⟨⟨Z459,Z3906,Z459,Z459⟩,Z1386,Z2229,Z2896⟩,⟨⟨(R u70 Z679 70),Z3988,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1526,Z2382,(R u123 Z3243 123)⟩,⟨⟨Z931,Z4058,Z931,Z931⟩,Z1707,(R (R Z2620 u49 49) u59 59),Z3353⟩⟩,⟨⟨⟨Z161,Z3761,Z161,Z161⟩,⟨Z1172,Z4142,Z1172,Z1172⟩,(R u7 Z1965 7),Z2793⟩,⟨⟨Z526,Z3923,Z526,Z526⟩,Z1414,Z2258,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z746,Z4009,Z746,Z746⟩,Z1549,Z2419,Z3273⟩,⟨⟨Z982,Z4074,Z982,Z982⟩,Z1758,Z2658,Z3433⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3823,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1212,Z4158,Z1212,Z1212⟩,Z2022,Z2818⟩,⟨⟨Z580,Z3941,Z580,Z580⟩,Z1456,Z2306,Z3052⟩,⟨⟨(R u65 Z824 65),Z4026,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1583,Z2463,Z3295⟩,⟨⟨(R Z1025 u5 5),(R Z4091 u106 106),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1824,Z2685,Z3545⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3868,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1347 u59 59),(R u58 Z2136 58),Z2854⟩,⟨⟨(R Z627 u69 69),Z3966,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1507,Z2340,Z3199⟩,⟨⟨Z896,Z4042,Z896,Z896⟩,Z1622,Z2541,Z3314⟩,⟨⟨(R u6 Z1060 6),Z4109,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1869,(R (R Z2721 u49 49) u61 61),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3623,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1089 70),(R Z4114 u106 106),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1884,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3883,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1369 u89 89),(R (R Z2194 u41 41) u59 59),Z2859⟩,⟨⟨(R u6 Z647 6),Z3973,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1512,Z2358,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z902,Z4047,Z902,Z902⟩,Z1637,(R (R Z2588 u113 113) u122 122),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3721,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1940 70),Z2781⟩,⟨⟨Z477,Z3911,Z477,Z477⟩,Z1393,Z2234,Z2906⟩,⟨⟨Z709,Z3995,Z709,Z709⟩,Z1532,Z2387,Z3257⟩,⟨⟨Z947,Z4063,Z947,Z947⟩,(R Z1741 u106 106),Z2647,Z3378⟩⟩,⟨⟨⟨Z189,Z3786,Z189,Z189⟩,⟨Z1190,Z4147,Z1190,Z1190⟩,(R u71 Z1994 71),Z2803⟩,⟨⟨Z564,Z3928,Z564,Z564⟩,Z1419,(R Z2270 u106 106),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z761,Z4015,Z761,Z761⟩,Z1563,Z2432,Z3278⟩,⟨⟨Z996,(R Z4079 u106 106),Z996,Z996⟩,Z1773,Z2666,Z3470⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3830,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1306,Z4163,Z1306,Z1306⟩,Z2043,Z2835⟩,⟨⟨Z599,Z3950,Z599,Z599⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R u123 Z3085 123)⟩,⟨⟨Z873,Z4031,Z873,Z873⟩,Z1595,Z2469,Z3303⟩,⟨⟨Z1039,Z4097,Z1039,Z1039⟩,Z1839,Z2690,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1097 70),(R Z4118 u106 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3896,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1378,(R Z2218 u105 105),Z2880⟩,⟨⟨(R u70 Z667 70),Z3977,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1517,Z2369,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z911,Z4051,Z911,Z911⟩,(R u1 Z1653 1),(R Z2593 u122 122),Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1153 71),Z4134,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1947 70),Z2785⟩,⟨⟨Z486,Z3915,Z486,Z486⟩,Z1403,Z2239,Z2910⟩,⟨⟨(R u71 Z723 71),Z4000,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1536,Z2396,Z3266⟩,⟨⟨Z951,Z4067,Z951,Z951⟩,(R Z1745 u106 106),Z2651,Z3385⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3792,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1196,Z4151,Z1196,Z1196⟩,(R u71 Z2002 71),Z2807⟩,⟨⟨Z570,Z3933,Z570,Z570⟩,Z1423,Z2276,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z786,Z4019,Z786,Z786⟩,Z1571,Z2446,Z3282⟩,⟨⟨Z1001,Z4084,Z1001,Z1001⟩,Z1796,Z2676,Z3501⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3859,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4167,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2051,Z2840⟩,⟨⟨Z610,(R Z3957 u106 106),Z610,Z610⟩,Z1481,Z2329,Z3095⟩,⟨⟨Z880,Z4035,Z880,Z880⟩,Z1612,Z2479,Z3307⟩,⟨⟨Z1048,Z4101,Z1048,Z1048⟩,Z1848,Z2694,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1103 70),(R Z4122 u106 106),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1905,Z2756⟩,⟨⟨Z437,Z3903,Z437,Z437⟩,Z1382,Z2226,Z2885⟩,⟨⟨(R u70 Z674 70),Z3984,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1522,(R Z2378 u106 106),(R Z3236 u59 59)⟩,⟨⟨Z925,Z4055,Z925,Z925⟩,(R u65 Z1679 65),(R (R Z2616 u49 49) u59 59),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1163,Z4139,Z1163,Z1163⟩,Z1952,Z2790⟩,⟨⟨Z501,Z3919,Z501,Z501⟩,Z1408,Z2243,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u71 Z730 71),Z4004,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1540,Z2410,Z3270⟩,⟨⟨Z976,Z4071,Z976,Z976⟩,Z1752,Z2655,Z3403⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3810,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1204,Z4155,Z1204,Z1204⟩,Z2011,Z2813⟩,⟨⟨Z577,Z3937,Z577,Z577⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2301 u41 41) u61 61),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u1 Z804 1),Z4023,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1576,Z2459,Z3292⟩,⟨⟨Z1013,Z4088,Z1013,Z1013⟩,Z1804,Z2681,Z3512⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3863,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1344 u25 25) u59 59),Z2061,Z2846⟩,⟨⟨Z619,Z3962,Z619,Z619⟩,Z1485,Z2333,Z3158⟩,⟨⟨Z889,Z4039,Z889,Z889⟩,Z1617,Z2485,Z3311⟩,⟨⟨(R Z1055 u69 69),Z4106,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1852,Z2698,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3710,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1132,Z4126,Z1132,Z1132⟩,(R u6 Z1921 6),Z2766⟩,⟨⟨(R Z469 u106 106),Z3907,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1387,Z2230,Z2900⟩,⟨⟨(R u7 Z688 7),Z3990,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1528,Z2383,(R u123 Z3244 123)⟩,⟨⟨Z935,Z4059,Z935,Z935⟩,Z1720,(R u123 Z2629 123),Z3372⟩⟩,⟨⟨⟨Z162,Z3762,Z162,Z162⟩,⟨Z1176,Z4143,Z1176,Z1176⟩,(R u7 Z1971 7),Z2794⟩,⟨⟨Z527,Z3924,Z527,Z527⟩,Z1415,Z2266,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z749,Z4010,Z749,Z749⟩,Z1550,Z2420,Z3274⟩,⟨⟨Z986,Z4075,Z986,Z986⟩,Z1760,Z2660,Z3437⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3826,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1213,Z4159,Z1213,Z1213⟩,Z2023,Z2819⟩,⟨⟨Z583,Z3942,Z583,Z583⟩,Z1457,Z2311,(R u58 Z3066 58)⟩,⟨⟨(R u65 Z830 65),Z4027,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1584,Z2464,Z3296⟩,⟨⟨Z1032,Z4092,Z1032,Z1032⟩,Z1825,Z2686,Z3546⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3875,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1353,(R Z2139 u41 41),Z2855⟩,⟨⟨(R Z628 u69 69),Z3967,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1508,Z2341,Z3200⟩,⟨⟨Z897,Z4043,Z897,Z897⟩,Z1631,Z2579,Z3315⟩,⟨⟨(R u6 Z1065 6),Z4110,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1874 u5 5),(R (R Z2722 u49 49) u61 61),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1091 70),(R Z4115 u106 106),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1886,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3884,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1375,(R Z2195 u59 59),Z2869⟩,⟨⟨(R u6 Z648 6),Z3974,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1513,Z2359,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z903,Z4048,Z903,Z903⟩,Z1638,(R (R Z2589 u113 113) u122 122),Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3722,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1148 71),Z4131,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1941 70),Z2782⟩,⟨⟨Z480,Z3912,Z480,Z480⟩,Z1394,Z2235,Z2907⟩,⟨⟨(R u71 Z714 71),Z3996,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1533,Z2388,(R Z3261 u125 125)⟩,⟨⟨Z948,Z4064,Z948,Z948⟩,Z1742,Z2648,Z3380⟩⟩,⟨⟨⟨Z190,Z3787,Z190,Z190⟩,⟨Z1191,Z4148,Z1191,Z1191⟩,(R u71 Z1997 71),Z2804⟩,⟨⟨Z565,Z3930,Z565,Z565⟩,Z1420,(R Z2271 u106 106),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z778,Z4016,Z778,Z778⟩,Z1564,Z2433,Z3279⟩,⟨⟨Z998,Z4080,Z998,Z998⟩,Z1775,Z2667,Z3472⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3831,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1312,Z4164,Z1312,Z1312⟩,Z2045,Z2836⟩,⟨⟨(R Z601 u5 5),Z3952,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1478 u125 125),(R Z2326 u125 125),(R u123 Z3086 123)⟩,⟨⟨Z875,Z4032,Z875,Z875⟩,Z1609,Z2472,Z3304⟩,⟨⟨Z1041,Z4098,Z1041,Z1041⟩,Z1841,Z2691,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1099 70),(R Z4119 u106 106),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1900 u69 69),Z2753⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3900,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1379,Z2223,Z2881⟩,⟨⟨(R u70 Z668 70),Z3978,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1518,Z2371,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z913,(R Z4052 u106 106),Z913,Z913⟩,(R (R Z1661 u41 41) u49 49),Z2594,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1155 71),Z4136,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1949 70),Z2786⟩,⟨⟨Z487,Z3916,Z487,Z487⟩,Z1404,Z2240,Z2911⟩,⟨⟨(R u71 Z726 71),Z4001,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1537,Z2398,Z3267⟩,⟨⟨Z957,Z4068,Z957,Z957⟩,Z1746,Z2652,Z3386⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3803,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1198,Z4152,Z1198,Z1198⟩,(R u71 Z2003 71),Z2808⟩,⟨⟨Z574,Z3934,Z574,Z574⟩,Z1426,Z2285,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z787,Z4020,Z787,Z787⟩,Z1572,Z2453,Z3283⟩,⟨⟨Z1002,Z4085,Z1002,Z1002⟩,Z1797,Z2677,Z3508⟩⟩,⟨⟨⟨Z315,Z3860,Z315,Z315⟩,(R (R Z1320 u89 89) u122 122),Z2054,Z2841⟩,⟨⟨Z613,(R Z3958 u106 106),Z613,Z613⟩,Z1482,Z2330,Z3096⟩,⟨⟨Z882,Z4036,Z882,Z882⟩,Z1613,Z2482,Z3308⟩,⟨⟨(R Z1051 u69 69),(R Z4102 u106 106),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1849,Z2695,Z3596⟩⟩⟩,⟨⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨Z1105,Z4123,Z1105,Z1105⟩,(R u6 Z1909 6),Z2757⟩,⟨⟨Z450,Z3904,Z450,Z450⟩,Z1383,Z2227,Z2890⟩,⟨⟨(R u70 Z676 70),Z3986,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1523,(R Z2380 u106 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z926,Z4056,Z926,Z926⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2618 u49 49) u59 59),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1168,Z4140,Z1168,Z1168⟩,Z1958,Z2791⟩,⟨⟨Z503,Z3920,Z503,Z503⟩,Z1412,Z2255,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u71 Z732 71),Z4006,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1541,Z2411,Z3271⟩,⟨⟨Z977,Z4072,Z977,Z977⟩,Z1754,Z2656,Z3405⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3816,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1207,Z4156,Z1207,Z1207⟩,Z2016,Z2814⟩,⟨⟨Z578,Z3938,Z578,Z578⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2302 u41 41) u61 61),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4024,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1581,Z2460,Z3293⟩,⟨⟨Z1019,Z4089,Z1019,Z1019⟩,Z1820,Z2683,Z3524⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3864,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1345 u25 25) u59 59),Z2062,Z2847⟩,⟨⟨Z622,Z3964,Z622,Z622⟩,Z1487,Z2335,(R u58 Z3175 58)⟩,⟨⟨Z892,Z4040,Z892,Z892⟩,Z1619,Z2486,Z3312⟩,⟨⟨(R Z1056 u69 69),Z4107,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1860,Z2700,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3716,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1139 71),Z4127,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1924 6),Z2778⟩,⟨⟨(R Z472 u106 106),Z3908,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1388,Z2231,Z2902⟩,⟨⟨(R u7 Z691 7),Z3992,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1529,Z2384,Z3246⟩,⟨⟨Z937,Z4060,Z937,Z937⟩,Z1722,Z2630,Z3373⟩⟩,⟨⟨⟨Z163,Z3763,Z163,Z163⟩,⟨Z1178,Z4144,Z1178,Z1178⟩,(R u7 Z1978 7),Z2796⟩,⟨⟨Z528,Z3925,Z528,Z528⟩,Z1416,Z2267,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z755,Z4011,Z755,Z755⟩,Z1553,Z2421,Z3275⟩,⟨⟨Z987,Z4076,Z987,Z987⟩,Z1763,Z2661,Z3439⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3827,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1214,Z4160,Z1214,Z1214⟩,Z2025,Z2823⟩,⟨⟨Z590,Z3944,Z590,Z590⟩,Z1462,Z2317,(R Z3077 u59 59)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4028,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1585,Z2465,Z3297⟩,⟨⟨Z1034,Z4094,Z1034,Z1034⟩,Z1828,Z2687,Z3572⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3880,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u123 Z1355 123),Z2170,Z2856⟩,⟨⟨Z633,Z3968,Z633,Z633⟩,Z1509,Z2342,Z3204⟩,⟨⟨Z898,Z4044,Z898,Z898⟩,Z1634,Z2580,Z3317⟩,⟨⟨(R u6 Z1067 6),Z4111,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1879,(R Z2724 u61 61),Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095578 ok1095578)
