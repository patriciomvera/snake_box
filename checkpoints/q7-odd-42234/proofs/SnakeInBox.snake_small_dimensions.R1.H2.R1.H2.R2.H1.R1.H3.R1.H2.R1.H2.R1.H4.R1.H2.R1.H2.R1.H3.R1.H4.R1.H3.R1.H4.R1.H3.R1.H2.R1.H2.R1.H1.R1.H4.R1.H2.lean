import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2465292 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109961363914776) (lf 286725) (lf 286725)) (lf 91882494649641645491191824) (lf 1540282755446259734) (lf 141304359002361)) (node (node (lf 1187977) (lf 139651399532616) (lf 1187977) (lf 1187977)) (lf 103916399583387) (lf 106390194929471084095537232) (lf 3506473)) (node (lf 4228112407) (lf 96716463925156082222497824) (lf 130857655943338) (lf 3482023)) (node (lf 89462576903014139050622984) (lf 5167996997) (lf 9445818464107209818288) (lf 1187975))) (node (node (node (lf 319495) (lf 123156577386536) (lf 319495) (lf 319495)) (lf 103366442385556) (lf 14564270233) (lf 141303956250849)) (node (node (lf 47832447000599) (lf 15033221216) (lf 47832447000599) (lf 47832447000599)) (lf 12685107373) (lf 15906709701) (lf 3473729)) (node (lf 53330676293663) (lf 9445602264933595545776) (lf 16175177933) (lf 3473789)) (node (lf 58827831861283) (lf 1695823) (lf 8389501021) (lf 15033171975))) (node (node (node (lf 368669) (lf 136351656640566) (lf 368669) (lf 368669)) (lf 66524279136297) (lf 53332555816989) (lf 3547567)) (node (node (lf 101715094462601) (lf 138554572243056) (lf 101715094462601) (lf 101715094462601)) (lf 35738356244511) (lf 1908841) (lf 3342673)) (node (lf 11208532131) (lf 47833655337027) (lf 61030076833871) (lf 10200743941)) (node (lf 15906218155) (lf 1712209) (lf 1720445434923434046) (lf 11274616849))) (node (node (node (lf 9961593105864873607174) (lf 12885639232) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953526425) (lf 69825498701915) (lf 3473689)) (node (lf 2214830107) (lf 140200686117047) (lf 15638012073) (lf 3539297)) (node (lf 1368103) (lf 119310502109321) (lf 70926084202605) (lf 15033171973)) (node (lf 11879702699) (lf 8855446076609906966672) (lf 70927023808625) (lf 835601)))) (node (node (node (node (lf 10872733828) (lf 10201382936) (lf 10872733828) (lf 10872733828)) (lf 132504104607917) (lf 53332287348761) (lf 141304358969585)) (node (node (lf 1812127763) (lf 15704342614) (lf 1812127763) (lf 1812127763)) (lf 103366643761306) (lf 106390194929469984315408416) (lf 3359031)) (node (lf 10805829783) (lf 96718788228421268019740704) (lf 68727060930637) (lf 3408249)) (node (lf 89464347826477860678565896) (lf 7315529805) (lf 2039929) (lf 11275395112))) (node (node (node (lf 1368199) (lf 136350717116456) (lf 1368199) (lf 1368199)) (lf 1396146674501730326) (lf 136904298930329) (lf 9482770506746634698944)) (node (node (lf 86871620378758) (lf 138553498501216) (lf 86871620378758) (lf 86871620378758)) (lf 139100906021021) (lf 15839592644) (lf 3391811)) (node (lf 87046200935750735069642768) (lf 9445602263833815416992) (lf 16980484301) (lf 3408255)) (node (lf 129205167055019) (lf 7449747535) (lf 14020102025498287898684) (lf 15704342535))) (node (node (node (lf 1417361) (lf 109963645616186) (lf 1417361) (lf 1417361)) (lf 66524816023577) (lf 68725987057693) (lf 3195149)) (node (node (lf 7969822190145161576596) (lf 139654889193596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 69823350956087) (lf 66527500755017) (lf 3473751)) (node (lf 1351717) (lf 56630687883331) (lf 69826438291535) (lf 12214255621)) (node (lf 12684992677) (lf 62128917192781) (lf 141304358756543) (lf 12482723857))) (node (node (node (lf 1302663) (lf 131954281152576) (lf 1302663) (lf 1302663)) (lf 16711622809) (lf 52232909938767) (lf 3440927)) (node (lf 10537361557) (lf 105015911309471) (lf 1117024664621220008) (lf 3457383)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 111225898279995991999184976) (lf 15704342533)) (node (lf 12819226795) (lf 1810629) (lf 70927023743041) (lf 16107044881)))) (node (node (node (node (lf 303109) (lf 138548666662936) (lf 303109) (lf 303109)) (lf 8855301943827497320592) (lf 66526963769417) (lf 141304358904001)) (node (node (lf 10537345173) (lf 17046683734) (lf 10537345173) (lf 10537345173)) (lf 35738222026781) (lf 141302345474257) (lf 3506487)) (node (lf 12819095707) (lf 106115691389105) (lf 132507057873101) (lf 3506553)) (node (lf 6789194545579406164104) (lf 15906480331) (lf 141303956185273) (lf 12885426183))) (node (node (node (lf 79790579942186610048679940) (lf 105565330604086) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 101167352037526) (lf 52233044189211) (lf 3195139)) (node (node (lf 48930482233367) (lf 16643981414) (lf 48930482233367) (lf 48930482233367)) (lf 139101174472877) (lf 129757942939812) (lf 3375433)) (node (lf 123708011454617) (lf 1450199766641705027) (lf 62129856929895) (lf 3539327)) (node (lf 3020251173) (lf 14027448519) (lf 139104127525053) (lf 16643981319))) (node (node (node (lf 1679493) (lf 12483084346) (lf 1679493) (lf 1679493)) (lf 12416639129) (lf 139103322218701) (lf 3326221)) (node (lf 1269787) (lf 69823216705583) (lf 66528037642281) (lf 3440987)) (node (lf 11342749859) (lf 13826056326) (lf 140203773485263) (lf 12885426181)) (node (lf 1433647) (lf 123709085573321) (lf 140754602934462) (lf 13422362641))) (node (node (node (lf 1695903) (lf 13422477384) (lf 1695903) (lf 1695903)) (lf 9150449853405433495704) (lf 69825364451359) (lf 3178789)) (node (lf 12684894365) (lf 140200551833775) (lf 61030076604459) (lf 3441003)) (node (lf 100617059377319) (lf 58829979639883) (lf 132507192107241) (lf 16643981317)) (node (lf 16040583343) (lf 14832672917) (lf 70926889590849) (lf 16912449553)))) (node (node (node (node (lf 1351813) (lf 105564391079976) (lf 1351813) (lf 1351813)) (lf 12617973924) (lf 15101272265) (lf 141304224751809)) (node (node (lf 30238247673875) (lf 16107044954) (lf 30238247673875) (lf 30238247673875)) (lf 68723839311917) (lf 9445746397716005191840) (lf 3350935)) (node (lf 14966841503) (lf 106115557171361) (lf 15906726061) (lf 3375485)) (node (lf 8560118009301034107016) (lf 14832738501) (lf 140754200232120) (lf 704519))) (node (node (node (lf 7379454313395251101828) (lf 123157516910646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737953558569) (lf 1558296054712582170) (lf 3416479)) (node (node (lf 84626873552489231146975240) (lf 136355146301546) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9298023808194401632412) (lf 1612349146718330918) (lf 3490121)) (node (lf 1335331) (lf 13758963909) (lf 62129856897103) (lf 139269)) (node (lf 7315365933) (lf 16040714443) (lf 139104060407996) (lf 17046683655))) (node (node (node (lf 918828892453732484) (lf 138550948364346) (lf 918828892453732484) (lf 918828892453732484)) (lf 136902151184567) (lf 1135030266232406172) (lf 3326223)) (node (lf 10404224882845128286226) (lf 106115691405487) (lf 16175145161) (lf 3440993)) (node (lf 11611218085) (lf 99135754527523827993837576) (lf 1080995317913600174) (lf 704517)) (node (lf 4228243495) (lf 132506252353741) (lf 70927023841401) (lf 737297))) (node (node (node (lf 139273) (lf 128656283091016) (lf 139273) (lf 139273)) (lf 1414164371881811994) (lf 140202833862815) (lf 3375401)) (node (lf 14832607389) (lf 9371810785588483047582) (lf 131407546245291) (lf 3375473)) (node (lf 819750800968704134) (lf 13826097355) (lf 132507057856721) (lf 17046683653)) (node (lf 62126769446959) (lf 1540282755513507910) (lf 70926621089889) (lf 92369177608216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201251864) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030849709) (lf 1777753) (lf 141304359002353)) (node (node (lf 1319057) (lf 737366) (lf 1319057) (lf 1319057)) (lf 105015911211163) (lf 106390194929471084095537184) (lf 3522857)) (node (lf 6375858207) (lf 96718788228421268288241712) (lf 1941613) (lf 3506545)) (node (lf 89464347826477860678582308) (lf 7315497035) (lf 9445818464106941382832) (lf 10200743943))) (node (node (node (lf 581639) (lf 11275124776) (lf 581639) (lf 581639)) (lf 1499191) (lf 16711884953) (lf 141303956250817)) (node (node (lf 47832446984211) (lf 128657893703776) (lf 47832446984211) (lf 47832446984211)) (lf 12685107357) (lf 15906709669) (lf 3506497)) (node (lf 35736342732825) (lf 9445602264933595545760) (lf 16175177901) (lf 3506557)) (node (lf 129204227498147) (lf 5436465227) (lf 8389500989) (lf 15033491552))) (node (node (node (lf 630813) (lf 138550679928886) (lf 630813) (lf 630813)) (lf 66524279136281) (lf 68725718605901) (lf 3383707)) (node (node (lf 101715094446217) (lf 139654083887216) (lf 101715094446217) (lf 101715094446217)) (lf 69823350956091) (lf 66528037642343) (lf 3359063)) (node (lf 11476967587) (lf 56629748359235) (lf 61030076833839) (lf 10201636888)) (node (lf 11879686309) (lf 62128917192783) (lf 1720445434923302974) (lf 11275477032))) (node (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (lf 16711688377) (lf 53332690034719) (lf 3490073)) (node (lf 4093911069) (lf 140200686117039) (lf 136905372803273) (lf 3359079)) (node (lf 56627600613411) (lf 7969930299079227113608) (lf 62129856946225) (lf 15033475168)) (node (lf 11879702695) (lf 1810649) (lf 70927023808609) (lf 1187942)))) (node (node (node (node (lf 1089541) (lf 128653061865496) (lf 1089541) (lf 1089541)) (lf 132504104607913) (lf 66526426882121) (lf 141304358969569)) (node (node (lf 1234000593027235859) (lf 16107044950) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 104466155389082) (lf 123710025212121) (lf 3408183)) (node (lf 12819112095) (lf 96718788228420168508112928) (lf 68727060930605) (lf 3424633)) (node (lf 128104447402149) (lf 14027432139) (lf 8658034777) (lf 12214255623))) (node (node (node (lf 1630343) (lf 138549740404776) (lf 1630343) (lf 1630343)) (lf 11437260579666835849238) (lf 136903761928345) (lf 9482770504547611443392)) (node (node (lf 100066162565254) (lf 139653010145376) (lf 100066162565254) (lf 100066162565254)) (lf 12953559213) (lf 15839592612) (lf 3178821)) (node (lf 106113677893785) (lf 4765294659) (lf 16980484269) (lf 3441023)) (node (lf 129205167022243) (lf 5302214727) (lf 141304224653533) (lf 15704580202))) (node (node (node (lf 1679505) (lf 12482953274) (lf 1679505) (lf 1679505)) (lf 66524279021593) (lf 15101305037) (lf 3244301)) (node (lf 7969822186296669536392) (lf 69823350956079) (lf 66527500754985) (lf 3490135)) (node (lf 1315075282931302404) (lf 56630687948871) (lf 140203907735787) (lf 12214902838)) (node (lf 15906218149) (lf 62128917192777) (lf 140203773386943) (lf 12483436602))) (node (node (node (lf 1433735) (lf 136352327729216) (lf 1433735) (lf 1433735)) (lf 136902151184553) (lf 69825364451415) (lf 3522847)) (node (lf 12684861595) (lf 140200551866551) (lf 1925227) (lf 3506535)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 111225898279995991999184944) (lf 15704563818)) (node (lf 16040452267) (lf 1810581) (lf 70927023611969) (lf 16107315312)))) (node (node (node (node (lf 565253) (lf 139648178307096) (lf 565253) (lf 565253)) (lf 12685090981) (lf 53332287234073) (lf 141304358772929)) (node (node (lf 1253525) (lf 15033172058) (lf 1253525) (lf 1253525)) (lf 68723839311931) (lf 123709890896033) (lf 3522871)) (node (lf 14966579355) (lf 141300197744825) (lf 132507057873069) (lf 3539321)) (node (lf 8560081976655523119240) (lf 14027432133) (lf 141303956054201) (lf 12886007872))) (node (node (node (lf 110512261243017) (lf 109963377180726) (lf 110512261243017) (lf 110512261243017)) (lf 855785096552431766) (lf 52232909840411) (lf 3219847)) (node (node (lf 31337759301641) (lf 16912449638) (lf 31337759301641) (lf 31337759301641)) (lf 139101174472861) (lf 61029942616135) (lf 3408201)) (node (lf 7084274890716363292816) (lf 1613893) (lf 69826572574827) (lf 57349)) (node (lf 3288703013) (lf 14966989007) (lf 140754468831452) (lf 16644104312))) (node (node (node (lf 1417373) (lf 128655343566906) (lf 1417373) (lf 1417373)) (lf 16711622839) (lf 139103322218653) (lf 3162383)) (node (lf 50031738724379) (lf 69823216705567) (lf 62129453998121) (lf 3318163)) (node (lf 11611185315) (lf 1646665) (lf 140203773485231) (lf 12885991488)) (node (lf 3288719403) (lf 132506252353743) (lf 1153061708313116862) (lf 13422960712))) (node (node (node (lf 1695919) (lf 13422510152) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 69825364418639) (lf 3195173)) (node (lf 14832378013) (lf 140200551833759) (lf 1630363545496281162) (lf 3457387)) (node (lf 100617059360931) (lf 58829979607107) (lf 141303419363565) (lf 16644087928)) (node (lf 1450033) (lf 120960776175764) (lf 70926889525345) (lf 16912621692)))) (node (node (node (node (lf 1613957) (lf 109962437656616) (lf 1613957) (lf 1613957)) (lf 12617973908) (lf 16711950553) (lf 141304224686305)) (node (node (lf 47830433718291) (lf 16643981402) (lf 47830433718291) (lf 47830433718291)) (lf 68723839311901) (lf 9445746397716005126304) (lf 3375425)) (node (lf 1318945) (lf 141300197728441) (lf 139104127639757) (lf 3391869)) (node (lf 1400875) (lf 15906480325) (lf 136904768684216) (lf 1106006))) (node (node (node (lf 237585) (lf 12214648886) (lf 237585) (lf 237585)) (lf 35737953558553) (lf 1810525) (lf 3449251)) (node (node (lf 84628054252196339615170568) (lf 138554169589866) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1564735) (lf 1612345848116068390) (lf 3539273)) (node (lf 2617548835) (lf 1646789) (lf 62129856897071) (lf 1187845)) (node (lf 11879686315) (lf 14966972615) (lf 1153060608667254972) (lf 17046757502))) (node (node (node (lf 253969) (lf 139650460008506) (lf 253969) (lf 253969)) (lf 136901614297257) (lf 1826911) (lf 3391763)) (node (lf 102815008792731) (lf 140200686117051) (lf 16175145129) (lf 3473761)) (node (lf 11611218085) (lf 99135754527527676485877768) (lf 1144046262788145326) (lf 1089622)) (node (lf 7449468967) (lf 132506252353737) (lf 70927023841393) (lf 1187930))) (node (node (node (lf 270353) (lf 131954818023496) (lf 270353) (lf 270353)) (lf 11584834534455803985946) (lf 123160269275294) (lf 3408169)) (node (lf 1302559) (lf 1581121) (lf 130857723322570) (lf 3408241)) (node (lf 819750800901554310) (lf 15705145547) (lf 9445818464107210014928) (lf 17046741118)) (node (lf 62125695672361) (lf 1540282755513507862) (lf 70926621089857) (lf 100065759117336))))) (node (node (node (node (node (lf 1335429) (lf 10201284632) (lf 1335429) (lf 1335429)) (lf 132504104607919) (lf 53332287348809) (lf 141304359002337)) (node (node (lf 1450129) (lf 15033172054) (lf 1450129) (lf 1450129)) (lf 104466222637226) (lf 106390194929471084095471648) (lf 3440943)) (node (lf 86441664369572614550798358) (lf 96718788228421268288241696) (lf 68727060930667) (lf 3252619)) (node (lf 89464347826474012186542088) (lf 5436448837) (lf 9445818463007429755056) (lf 10201653272))) (node (node (node (lf 1122439) (lf 128654135607336) (lf 1122439) (lf 1122439)) (lf 1396149973103861798) (lf 136904298930377) (lf 141303956119745)) (node (node (lf 47832447049751) (lf 131956428636256) (lf 47832447049751) (lf 47832447049751)) (lf 16980091067) (lf 15637979301) (lf 3522881)) (node (lf 53330676293661) (lf 9445602264933595480224) (lf 139104396091597) (lf 3359103)) (node (lf 102816082649251) (lf 5436465223) (lf 8389369917) (lf 835591))) (node (node (node (lf 9887797121271134814212) (lf 139650191573046) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 35737953443865) (lf 68725718605853) (lf 3227913)) (node (node (lf 6789122479188201341064) (lf 138555109113976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738356211759) (lf 62129454243913) (lf 3408215)) (node (lf 11476983971) (lf 56630151028807) (lf 69826438324303) (lf 11274616837)) (node (lf 12685025453) (lf 53331750395977) (lf 1720444884026638398) (lf 12214255633))) (node (node (node (lf 1433745) (lf 12885737536) (lf 1433745) (lf 1433745)) (lf 12416524441) (lf 69825498701911) (lf 3522841)) (node (lf 6241394717) (lf 140200686117023) (lf 136905372803241) (lf 3408231)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 70926084202577) (lf 835589)) (node (lf 12819243183) (lf 1777861) (lf 70927023808577) (lf 15704342545)))) (node (node (node (node (lf 73733) (lf 131951596797976) (lf 73733) (lf 73733)) (lf 7084346957107568115856) (lf 48934106505241) (lf 141304358969537)) (node (node (lf 1220629) (lf 16643981398) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 123710025212113) (lf 3424567)) (node (lf 14966595743) (lf 106115691421881) (lf 13429788191944845393964) (lf 3449251)) (node (lf 128104984289445) (lf 13758980293) (lf 13872528070709319761976) (lf 12214919222))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 104465954168998) (lf 1117015867454455960) (lf 9482761497348356702400)) (node (node (lf 1253401) (lf 15704342630) (lf 1253401) (lf 1253401)) (lf 12953559197) (lf 15570862244) (lf 3195205)) (node (lf 123705863938201) (lf 5033730115) (lf 9298240007368015970476) (lf 3473791)) (node (lf 837765199746654370) (lf 7449731147) (lf 141304224653501) (lf 16107044871))) (node (node (node (lf 1286277) (lf 12482986042) (lf 1286277) (lf 1286277)) (lf 12953526455) (lf 16980386013) (lf 3260685)) (node (lf 7969822190145161576584) (lf 34638576148511) (lf 57731273269289) (lf 3539287)) (node (lf 95119098552483) (lf 98531217821735768159698950) (lf 140203907735759) (lf 12482723845)) (node (lf 15906349229) (lf 101553310987325458780586000) (lf 140754603065566) (lf 12885426193))) (node (node (node (lf 1695879) (lf 138551351017536) (lf 1695879) (lf 1695879)) (lf 136902151184537) (lf 52232909938719) (lf 3178785)) (node (lf 14832345243) (lf 140200551866543) (lf 61030211084363) (lf 3539303)) (node (lf 88859811120685952352403462) (lf 1663051) (lf 111225898279995991730552880) (lf 16107044869)) (node (lf 12819226791) (lf 1613973) (lf 70926889590897) (lf 16643981329)))) (node (node (node (node (lf 1122437) (lf 100066832859176) (lf 1122437) (lf 1122437)) (lf 12685090965) (lf 66526963769369) (lf 141304224751857)) (node (node (lf 1286293) (lf 835674) (lf 1286293) (lf 1286293)) (lf 68723570860077) (lf 9445746397716005191888) (lf 3391803)) (node (lf 12819095703) (lf 106115691323553) (lf 16980484331) (lf 3187075)) (node (lf 8560118005452542083208) (lf 14832771277) (lf 140754200363224) (lf 13422362631))) (node (node (node (lf 6198790635083801870468) (lf 12214517814) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 104465886920854) (lf 1558297154291458122) (lf 3227907)) (node (node (lf 48929945346057) (lf 17046683750) (lf 48929945346057) (lf 48929945346057)) (lf 16980091053) (lf 61029808136231) (lf 3424585)) (node (lf 8264866511433774596240) (lf 1459208065340948484) (lf 62129856929839) (lf 1105925)) (node (lf 7315267629) (lf 16040730831) (lf 140754468831420) (lf 16912449543))) (node (node (node (lf 1679517) (lf 131953878499386) (lf 1679517) (lf 1679517)) (lf 106115288719529) (lf 16980353229) (lf 3211535)) (node (lf 50031738740763) (lf 69823216672815) (lf 66527500509225) (lf 3375457)) (node (lf 11611185315) (lf 48933703852103) (lf 1144046262788374734) (lf 13422362629)) (node (lf 4228259887) (lf 123709085556937) (lf 140203706269886) (lf 704529))) (node (node (node (lf 927837191354318982) (lf 123158724870216) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638710399003) (lf 69825364418591) (lf 3309861)) (node (lf 12684861589) (lf 7084410014100092207262) (lf 1630363545496281130) (lf 3309933)) (node (lf 783718705347707014) (lf 12175256455500821782594) (lf 141303419363561) (lf 16912449541)) (node (lf 35737416622121) (lf 52232775720983) (lf 70926889525313) (lf 17046683665)))) (node (node (node (node (lf 73735) (lf 11274993704) (lf 73735) (lf 73735)) (lf 12349374612) (lf 15101272217) (lf 141304224686273)) (node (node (lf 30238650343447) (lf 16912449626) (lf 30238650343447) (lf 30238650343447)) (lf 12953559227) (lf 9445746397715736690848) (lf 3408193)) (node (lf 35736342749209) (lf 141300197728417) (lf 139104127639725) (lf 3416479)) (node (lf 58827831877675) (lf 15906611405) (lf 1153058409375531192) (lf 737287))) (node (node (node (lf 368657) (lf 128655075131446) (lf 368657) (lf 368657)) (lf 66524816023607) (lf 53332555817037) (lf 3482023)) (node (node (lf 84628054252200188107210760) (lf 139653681234026) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738356244535) (lf 13208364209916567142438) (lf 3162443)) (node (lf 2885984291) (lf 1679557) (lf 69826572574767) (lf 1089553)) (node (lf 11611234469) (lf 16040845519) (lf 2089087) (lf 10200743953))) (node (node (node (lf 385041) (lf 109964048269376) (lf 385041) (lf 385041)) (lf 136901614297241) (lf 53332690034775) (lf 3375385)) (node (lf 10604478619) (lf 106115691372719) (lf 16712016073) (lf 3490145)) (node (lf 1384613) (lf 99135754527527676485861384) (lf 1144045712696787118) (lf 737285)) (node (lf 7449600047) (lf 8265082710607389065360) (lf 70927023841377) (lf 15033171985))) (node (node (node (lf 401425) (lf 136352864600136) (lf 401425) (lf 401425)) (lf 1414163272302936090) (lf 139652943691934) (lf 3424553)) (node (lf 2214846491) (lf 35738356260921) (lf 130857723322538) (lf 3441009)) (node (lf 1384489) (lf 1679437) (lf 9445818464107210014896) (lf 1187847)) (node (lf 62126769446957) (lf 1540279456911376406) (lf 70926620958785) (lf 102264782405656))))) (node (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (lf 132503030833321) (lf 66526963769431) (lf 141304359002305)) (node (node (lf 1712273) (lf 835670) (lf 1712273) (lf 1712273)) (lf 104466222637210) (lf 106390194929471083827036192) (lf 3178801)) (node (lf 10805829787) (lf 96718788228421268288176160) (lf 62129722712109) (lf 3375481)) (node (lf 89464347826477860678582280) (lf 6241787981) (lf 1024121) (lf 11274616839))) (node (node (node (lf 1237127) (lf 131952670539816) (lf 1237127) (lf 1237127)) (lf 1396149973103861782) (lf 123709622395033) (lf 141303419248833)) (node (node (lf 100615985504407) (lf 136354475212896) (lf 100615985504407) (lf 100615985504407)) (lf 139100906021037) (lf 15906414757) (lf 3547567)) (node (lf 53330676293657) (lf 9445602264933327044768) (lf 139104396091565) (lf 3383707)) (node (lf 129204361715875) (lf 6376005711) (lf 68726792364093) (lf 1106022))) (node (node (node (lf 1286289) (lf 105565599039546) (lf 1286289) (lf 1286289)) (lf 66524816023593) (lf 68725987057741) (lf 3178765)) (node (node (lf 7969714099905612644488) (lf 139654620758136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356211743) (lf 62129454243881) (lf 3424599)) (node (lf 93469629776035) (lf 56630687899719) (lf 69826438324271) (lf 11275378728)) (node (lf 15906250925) (lf 62127843418185) (lf 141304358887615) (lf 12215001142))) (node (node (node (lf 1695889) (lf 128655746220096) (lf 1695889) (lf 1695889)) (lf 16711622825) (lf 69825498701903) (lf 3277083)) (node (lf 10805813403) (lf 105015911309487) (lf 136904835670185) (lf 3424615)) (node (lf 56628540153895) (lf 8560262138234951729288) (lf 62129856716849) (lf 1089638)) (node (lf 11745452199) (lf 1777813) (lf 70927023743073) (lf 15704662122)))) (node (node (node (node (lf 172037) (lf 136349643374616) (lf 172037) (lf 172037)) (lf 8855234388183685070992) (lf 66526426882073) (lf 141304358904033)) (node (node (lf 10537345173) (lf 16912449622) (lf 10537345173) (lf 10537345173)) (lf 35738222026797) (lf 141302345490653) (lf 3473719)) (node (lf 10671579287) (lf 141300197744829) (lf 16175177963) (lf 3473785)) (node (lf 128105521225897) (lf 14832738507) (lf 141303956185305) (lf 12483354682))) (node (node (node (lf 40134926082057) (lf 102266795671606) (lf 40134926082057) (lf 40134926082057)) (lf 104465954168982) (lf 52233044189259) (lf 3162371)) (node (node (lf 31338296188951) (lf 16107044966) (lf 31338296188951) (lf 31338296188951)) (lf 16980123837) (lf 15839297700) (lf 3162439)) (node (lf 123708011454621) (lf 5033746499) (lf 1957999) (lf 3506559)) (node (lf 1053937981860438178) (lf 14027448523) (lf 141304224522429) (lf 16107233392))) (node (node (node (lf 1417349) (lf 123157785346106) (lf 1417349) (lf 1417349)) (lf 12416639145) (lf 15101304989) (lf 3293453)) (node (lf 7969822190145161560200) (lf 69823216705591) (lf 66528037642313) (lf 3391835)) (node (lf 11342749859) (lf 13423403142) (lf 140203907735727) (lf 12483338298)) (node (lf 8707709976289488486564) (lf 101553901350691461298487312) (lf 140754603065534) (lf 12886089792))) (node (node (node (lf 1433759) (lf 139650862661696) (lf 1433759) (lf 1433759)) (lf 136901614182553) (lf 69825364451407) (lf 3391779)) (node (lf 10805813397) (lf 140200551866527) (lf 61030211084331) (lf 3391851)) (node (lf 100616656707747) (lf 58829979623499) (lf 111225898279994892218925104) (lf 16107217008)) (node (lf 16040452263) (lf 14564237461) (lf 70926889590881) (lf 16644186232)))) (node (node (node (node (lf 1220741) (lf 102265856147496) (lf 1220741) (lf 1220741)) (lf 12416491669) (lf 66526426767385) (lf 141304224751841)) (node (node (lf 1237015) (lf 15704342618) (lf 1237015) (lf 1237015)) (lf 68723570860061) (lf 8302034753247350751392) (lf 3522875)) (node (lf 14966579351) (lf 141300197744801) (lf 15906726093) (lf 3219847)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 140754200363192) (lf 13422878792))) (node (node (node (lf 7379382255801213173892) (lf 12214550582) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1515577) (lf 1558297154291458074) (lf 3350935)) (node (node (lf 48932092846103) (lf 131957099724906) (lf 48932092846103) (lf 48932092846103)) (lf 16980091037) (lf 1612349146718330950) (lf 3457353)) (node (lf 8265006124671624773776) (lf 13758963909) (lf 69826572574823) (lf 1106053)) (node (lf 7315234853) (lf 14966972619) (lf 140754468700348) (lf 16912539772))) (node (node (node (lf 1679533) (lf 136351925076026) (lf 1679533) (lf 1679533)) (lf 106115288719513) (lf 16980353181) (lf 3244303)) (node (lf 50031738707987) (lf 106115691405495) (lf 16712081641) (lf 3408225)) (node (lf 1351843) (lf 99135754527527676485877828) (lf 1144046262788374702) (lf 13422862408)) (node (lf 7449485359) (lf 132505178579145) (lf 2105473) (lf 1187926))) (node (node (node (lf 1187857) (lf 13422608456) (lf 1187857) (lf 1187857)) (lf 1414164371881812010) (lf 140202833862863) (lf 3227943)) (node (lf 14832345237) (lf 9371810785588751483038) (lf 1630363545428901930) (lf 3285391)) (node (lf 819747502366670982) (lf 12175328513094859710530) (lf 141303419347177) (lf 16912523388)) (node (lf 62125695688745) (lf 52232641372183) (lf 70926889394241) (lf 17046839422)))) (node (node (node (node (lf 188423) (lf 11275026472) (lf 188423) (lf 188423)) (lf 12617810068) (lf 16711885001) (lf 141304224555201)) (node (node (lf 47830836387863) (lf 17046683738) (lf 47830836387863) (lf 47830836387863)) (lf 139101174472891) (lf 9445746396616225063072) (lf 3440961)) (node (lf 53328528793625) (lf 7121298999747529801888) (lf 16980517101) (lf 3441021)) (node (lf 58827831894059) (lf 8707854109071898132676) (lf 2072701) (lf 1106010))) (node (node (node (lf 630801) (lf 131953610063926) (lf 630801) (lf 630801)) (lf 31339772715033) (lf 68725987057755) (lf 3514795)) (node (node (lf 84628054252200188107194376) (lf 136355548954736) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738356244527) (lf 1612349146650951718) (lf 3342667)) (node (lf 1306066984232058915) (lf 1630279) (lf 69826438324327) (lf 1187973)) (node (lf 12684992683) (lf 8781650092566125297862) (lf 1720445434923434078) (lf 10201735192))) (node (node (node (lf 647185) (lf 12885606464) (lf 647185) (lf 647185)) (lf 12953526441) (lf 53332690034767) (lf 3424537)) (node (lf 1286173) (lf 106115691372703) (lf 16712016041) (lf 3514795)) (node (lf 1417381) (lf 128107132035269) (lf 1974385) (lf 1089626)) (node (lf 91277957943850287122169894) (lf 8855378520966094717072) (lf 70927023841345) (lf 15033573472))) (node (node (node (lf 663569) (lf 138551887888456) (lf 663569) (lf 663569)) (lf 105016045559979) (lf 1843297) (lf 3457321)) (node (lf 2214846487) (lf 35738356162593) (lf 129758144315562) (lf 3457393)) (node (lf 57727649128457) (lf 5436448843) (lf 8892402629997261095088) (lf 1105937)) (node (lf 62126769446953) (lf 12617996333166656798742) (lf 70926084087873) (lf 105563317338136))))))
set_option maxRecDepth 524288 in
private def p2465292 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2be1348598800300043a0842300021d0433080010e8209a4057466184d2166a31ec7270d8512ce2338480875307fc0c440af812e1cec39a800b0126137c26e803901950006057877112ba0002058c09502be016429484550b71003e0ae84db095500063ac80a10e9202bc3b8809700021d4439a88e680031d640508749013e02bc3b880b1012e003c0068587125a1dd43a280010ef2251c3b085fd024e02fc331863f0e22246c2c640018e76002c0008761089a24cc30d890909a21db2000c5e5001e00340938465017e197432f86610cc6190c31d863d0c7e1b0c39286d90cfe1c441fc83f50b7e0ea42c682cb126e12cc0004959898625361a384b691cf24e412682dd0462161c4968775055e239a48bc15d09b6143c255490984920044007800d0bae163438787110c7a18fc33f8663031202fc0ff81270eda186c3b0468187e2087a31bc25f12b1163e14e82188317018431b8658815f025c3ac80a10e921a0411b80b1015e163c4c88751131a190c2cc80ad0e4a264c4a582e10ef20b7c16e82bb0e7611fc1fa85dd0eea0abc0c5821b01de04d23a6c3cb090d163e3a685d7129623f415d858f0ea2189430686230ec21de43b6846507ea1c9432186d5090e0f2c20f87548b1f07b42c78237015a0bec12287450e761cd4005841f02ba00dc10e821903320fbc04a81c50962016429082108e9b08dc2cd8735129623f40f6874d0e8a09143a8830f11cf08640a081748e9b1304009800d12d21d5448b87648d731b8c39386b08d031d640508749012e02c43a689a711ce1d4412c859709820034008893911fa262c17081610c861de437189970e8a0614340863f0d722422473c8e7024e264a473c00f001a02fc330863d0cfe1adc4a6474d8e921d343b0894b11fa0aec0b088e68e9b1d243a681270ea2259449c474d8bae003c00680bf0cba190c392874d0ea218343bc898507e91d36006800f017e197c31d869f0cba190c392894b0bae0aec18283f50ef21804175877505261d324d3c9550e9126962a485be816f094c2cd40b1816202dc3ac49a38a4201624d0c713030a1a0e32086828cfb1c3433e499f91d212ea4cec4df1251257612582490e8a1d4411b895c926f0044006893693370cec254497b8a4a25ea4ccc2e11271257649a82af12b9264611b8013001a09143a288fd0b2e1d9426084e70eaa245e4c88347122e1baa4cbc5970982139c27287650eaa1db44cac3470a6e12da4c9c41b0ec12646260816109ce1d943aa898f868e12ea4c6c23713171ac44aa8597098224263b28013001a107c4844989883e261e26e859a92a30d1c1fc494d8026003447e825302c2165c2608951129925ae175828687eb11942e140b781421d2404b8403081e102420683f5016e1dc43b0875512aa26142eb86250c42182c3a8876d0ef2170c39286430d3625ac18449858576252a4c1c9230da926060f6807488cf18ec36c43a98bc6119c24383a90b7d2546008800d0982139c4a8497f84c616624bec4df0b2d25ee293805892f3235c33c49778e2225d636f866292e723d436a44bf8a7e12fa4b8c72b0c761a3411246898d121c9c34d496f8c761c2a4b5c1ff12d525b6385870d0d3d18e631c86ef09ed25ae3a2896989ce24a24b3c2c9044925364a6875492cb096439a82dd061e23f410c815702ba05d20c5c2590c32165c39d82af11fa0864194818b0386135c107496384b224fe312893e924b24942e149618c3e11344afc2af0b6d25762c3877492b70abc126832292b3082c1934957854a0a1a4aac2530b31254e129893f88361662473c60b0ef2106c129859b127e1d14473876492a306143a2493f8982182c3bc84e70eca1d5449f83470e5a253e47084ba929b0d641a387649297094c11749498c7a19fa4a3c73b0016161c3ba844d0c0a24ce2db85b3056a0adc49949458a5601624a1c26b0b2d1c6e38e871a928318942ca48e780220034129859b0b32130449f818511ce1c9249fc5d70c42170429b876c927b0b6c46a493b88c2170a49cc24d045d24b639a800b125a05bc00449379236061249ac15d043124ce29480589263147c2c2492f85620162496c24f046124ae30c85989253099c2cd49278bc214dc2c685c1124b1c1c491c7270e4923de385870d0df91ce6387858c8e67145447b40018e720004399806102da195c33bc7050ced248630c891f84b2165a48ec2630b2d246e265876492330cec1b5491786b2245631f86b8922714542da4911883e1652487c51f0b652436363870d0e55242e13186230b2d24263aa834706b1241e29f85c0920b113428f89038c3616ca480c46906960fe247fc33f096d23f6129823091f718842ca48f98c0e23de15785b491eb1c9c371439987320162479c60b08521662478c2ab00b123461c788d091df12b4255839b0a460162476c6090b9923ae0c188e98dc6239e393867891a30e442d940a58a9a180c2e640a3814a028c46848e5844a12e4471c68f11c31c0437448df8142089a46ec1670449195627e8501039a0e4402c46498caa18ce02286330c91236e29888a091b314c425c462f8006011431787150c8d235e39386888a3b1b8c25b451b8a3a146c02c48d5853a0a1a469c2cf0b8123460b4816b0c63000c03086310e2e1952467c65500c1233612388149197232c442841110e1232e203840b10e9) (q (ReplayFast.packedGroup 6 0x1f9c51784c109ba137c3e987e30f8614c451887df079628dc2cc85cd0fd613743e983cb09be1f0c3f184c10fee257423085bf0e561cb438687010dce1bfc4f7856d0f8e07fc4ee4a378bae180430c87f70f9e11842df81ff146b1cb42b68a338e021bfa518c617093928be1f185950b560fa42544a2b898a25324f7c4c109be27ba510c067009614544e8c37909f503f61f184b300ca019c07e8a2b0fde28842ad86010b6a27442e84a2180ca019c5104a2b81fa01940338a211455265e4c98083010e28b43ef87d708ba265c4c7858c945b181424e4a2b81fa0f8c51583e90b1212a44fc84ae9457021c040833b06c61e0403383509453019c025814306f213fa374c4070fad03f629783e30fb612cc04380830876147c37484eb0a961fdc3f186590fde1afc3ef80fd08221f4c385c4d913351afe30d849c8cb3147c04380850c2a0dde26b858481fb11843be8085010201dc2f185bf0e561ca4392870d0e3a1c9c373870b0d9e1b5424084831452163411b84b9096e10d421b8161074a0cbc1bf80fd06ee1afc34c865900c205943e184db032d28a626084c90952271e19d87d28dd30f8c259808701060194033855d0c0612743ef851f010e0214301858509ae1fbc26c87d30822136c3e184c1138a0abc3e785fd048e163438787010dd2271c3eb4a2785861702512c537068e198c2df4a2393ca089a510c5150ab124c649884c30fd5195e32b8060938f14bc4e34a1f868e0ff250ec587089a1fca50ac34714270fe436489e18e021ba425b49db898a1f8a498c087010a130449846dd89aa163218fc5e3010a020c30e87eb099e280436c86dd0e1a1b7c385872f0b1a170c11b82bb063d260e4c1848288cf049c2fe848308ce16324e9c607126d25ce36f86dc8c870d8c3e945c98c162812259c43b08b61f5c5088a1312e61fac4ed87ef09661f3c32187c7142e1efc4f0848f0b921f7c4a58409142a025c4e986d493c3190c3e389db0fde0f8c4aa46438966276c3f789730fd6284c3eb845b0876278424787df0c86102450dca170f7d190e3e78a150daa190c3618a1713aa1efa50bc083010209a42118a06942b020c040848109060f2c09387d30f7e107c1348a0693c31f5c25987cf13b61fbc509845b087627842018595015e13743df840d0fa5278650a85950b3202bc26e84df046e1efc3e987c313aa00bc366868313c12856211841b0f7e1f7c4f1c12713aa1b1e50c8482896728444ed87ef12e61fac50987d708b610ec30689e30f8e25fc2018423083e106c3df87d30fbe27541e584b30d8d278e306808501060b8412c832693b7285c504498f8492278c3df809313b525ce50b87f3142225cc3048a0492e7284c50b8a110fae116c21d898f0f9e28543e38a090fde135c04380850b2a165c2c184030846107c20d825b0a5e1efc3e987df0f861f8c0938347099a120c4b984b6942b10ec3eb8a11142e284c4c787cf0fe6116c50287e3142a1f0c27285950806108c20f841b0f7e1f4c3ef80a1024e0d1c24183ff143318f436a4a1582ce135c2ca84030846107c20d87bf0fa61f7c0938347099a120c4b984ba931f1fcc0438085010628543e38a19064e0ca42e5828d0b06160426085030b521c6432186e30b0e1fbc27284e30fc61f0c3e98167131d28661318a04942b1fcc042808305c20c9c12c8a049427285c3f98a050bae285c3f98a150b32165c20d87df0be6284a50aca170fe6285420d87df0bee098c3e74a1780ce018c226847a942b175c2ca85d712fe1f3c2fa8a1389ae1faa508c06700c611f2507c569141b1c94505c7270df128262c387f2940f024c0674a058b0e1fba501c531096d28062fc83cb082212024ffc28d0a0616d24fec9fd061118fe31f86dc93fb0aec4fdc52f0b9d27e60ae84e893ef024c13849f58a3e16024f9c087010a160c2d5857e8c771b9c31d872b0b7d27c6093848293df1f0c4f6c167097127ae1e5848093d31cac346c70d0d19279e39589b78e1a1b9a31fc9b70c7e1c0a4f2c6cb0dbe1a424f1c083010208dc12480cd0f7d119e233870a93c3130426b87e30fd6059c4efc1ff030d277612c87ce93b7020c04080630f0202a40558251019d276631e870693af094c3e349d581420fea4e9c6430d860fea4e8c599061a019403182a512aa0bd24e7c1ff0ad5273629784b6939714cc2df47458bd61d124e4c2670b2d271e4a687e292770b0c49d49c58c0616d2352c6030b65190632086a493870d1c4e0c53f096d26fe23285be937b0f2c2f9856e9377094c10c49b9879615a24dbc5ff079615ba4dac53f097126ce05089b1857a089a4d7c093043926b630085b28c93192403049ab8d720d5a28ec7270a3926a629f891a934f099c0cc46478c8e01124cbc7070c861b0c4a887e2932713243f1499185c20c9a4c6c19d034210dc21a80d301ae0dcc1b7862e8d7b1c5435e492f856624ba4c5c255045923464688378930b2614413881b098a208a4c2c98509a61334457498590f6131c43b4965899a1f8a4aec7eb0bce1fda4a3c757099a1d9a49bc2e10ba1124e24983f28d6f1c0435b493386760fca496c2cf07e9246e16485c0921309a42cb48e782c208c23bcc6430d860fe23b6c4230b35000600087708ea3190c37184ba8e93152c476474588ca1d0616485c28cff11941fa8663921a0fe2330c70d0d8d) (ReplayFast.packedGroup 6 0x220a53ec8ab1122117444f4a7b914e10fc44d43bb87660eec1b44a79857a0a4c1814655835619521e1c3c90786192253bc095055a086a53ac11301b929ce455843f113d29c6086813494df1c5402c8a47867a12ba4f7c1eb03de051a0e0c073076e14040e081ac93a320344048959100126fe1dd8350924f228c21f88968f671eec3d948db85860b3c41847bb8b861ebc52347b78a6213ca3d9c8470e8220ba3d7c2cf0b851eae1e5802f06b51e9e037855a8f47006400b821c8f3f045c054479b93ca08a23c4c7890f36104420b88068f3721d420a88008f13229c407841310f90cde19b83628eff1e243bf479791b6228a01cc08100711e4e3c7881504761fe23c7c24504721fea3c6c805014220da3c4c789110a103c4034789880e105440147858e0a101c39b47818d2a10fc382477f914e2234204880e8eef0af411c8302838313ec0e085008ed7049c122830a8ebf0af411c8167044a1a24181456f867a2742242c4850dfe15ba3a7c4c3124d1cfe31189ee8e7b17744df40098ede002239bc75b0f011cd63a9877e8e3b1d2c39a47178eee1c72382c7630e2d1bde3b987048dbf1dec37b46cf8ed61b7a365c7570d9d1aa63a186ca8d4f1d9c35446998e8e1a9a34bc74f0d311a563af869680eb1cfc03a46858e7e1a52339c73d0d09009600a80248017002c3394039802a00e201ac015006900de00a8036806301e400e803080eb1cdc03a4007800e01d2004c7af00111e063cd80088eff1e4c00447358f1a002238ec7b700111c5e3d180088e0b1ecc00446f78f76002236fc7ab00111b3e3cb80088d971e1400446a98f4e0022353c78900111a663c780088d2f1e7c00446958f020022342c77f001101ae035800880d301a4004402b80560022014c0290011009601280088ce71cd4004406d80da0022013c0270011011634c80448c6b1bdc31a40038e0a000a322c7050c8919be38b867286631c74198413f8e3a04fa045c71d011519ae38e86ce8cd31c7434a41058d4e0412332c6a70d2d196e35386648ca31b7c36543318d520cc20efc68503bd04fe337813e820b19ac082464d8cd20412045c65b0115011632880448c97192c02246358c9a0112001c635000528fe19d84ac8147007c05149598be628fa4a1c5e513510d3629889588403137c4a1414b80fa0802094c07b02510046008814a82db00840b6433580460d32009c01306690f3603f83cc8063003401843cf80fe0f3a536c2630b1d28e60438a3886a300ac1a8434f80560d3a01cc02500710f7604383dc87c3021c1f043df810e0f7a107c085041d0836042820c8267020c0994035804a00d201bc025006d04d604181348153009c0544179805205e2055c027015508460428210826f020c09b4177805205da0bdc02902f505d6014817494d7137c2cd4a4f881e2752380c25f149d1bce38086f28ddf1c1c49189ca8ca71c743774339867212c2289c113050d1446288851300b10186329806094d307040d74a6786b60d7419583348da707740ed82248c9f0114369864e8e1b11ac1fc46ff8dfe1c0436d46b58e1a1ad41ad46ad8e2e1ab2532c1450509298e506856a94c310ac2cd4a5f8a5e17520b4c169097129761ea849694b714fc2df4a5983560a1252bc33f14ab0f041b14a5389ca165a505c5690dc7282c3714a5189ce166a527c15d0b1d293638d86fa93470ce4254465585160a1407586548e2b148c4d146af8e2a1aba525c5370971292646985c1148f0b0c4184a238142288c522c0a1081a0ff24eec9dd0b81290e22b845500b12906228845300b10c6e18d830f045928fe1e58531098a14142b44a3d85be029c1174a3b90a60a4c4334a39872e0f72361c2af0d8528de11c8a31857a0892517c4e5139126060148980945b153c17685ce9443135c25846538e2a194a500c89b083e21ca4fac6e707f127ce30085cc93df135c48e49eb8c1216524f0c1ff0add190e0438081067e0d1c3214217842e12b2315c41f0c55197e386865e93bb278439649978c4625fa47fc4a504391c9e38686b48d271a9c34947258a621f9a373c8e10d911b0e15282f48d7f10144f545c992de163218fc4170b1903f6259808707c6020c023804b01fa116424e87f3063e17243fb431f8fb61f5c259808707c6020c023804b01fa116424e87f308d6175c2c387ef0c42285c3f587bf063e1f4c315c4dd12310c7e2068a250fc503f61f187db0966021c04180fd13ba1fbc39285d7063e1fac4f986bf09b2136c301861d09821f7c3f187d30f861fdc3e7841108c2091c2c687070e4e1b0c4a887d6863f27743f78a1d063e1f4c31587f713ba1fbc1f187db08761f7c48c84c10dce1f8a315c7250bae27743f783e30fb612cc0438083010228b430387df0f9e0cec48c83630982138419f87c3048e1f5c22e840707f216be4ec858c863f27743f787250bae0f8c3ed84b3010e020c18f8a2d0c0e1f7c3e78411132d0c7e4ee87ef0abe1c942d787db08760c7c50e87de863f1fdc3f7847f0822118418f862a8e4b27743f780fd07c61f6c259843b13de1fac47f89190fa6133c3924919810e020448c49ef810e02144fa48ff89821c963f18087010612743ef85cd0fee1b9e29b85f9010e020423085bf0e561c9438687270dce1b5450087d3067623fc1b149dd81fa0f8c3ed84b3010e020c32c87eb1442))) (q (ReplayFast.packedGroup 6 0x5c00c821d04ce1a640b387a304d21aa4050822b0d1a1a7c3488975043e0a3400a8403169e1d4c0938301060a02f42fb817f0e2e2d7422d89f30e8714bc5a945b1802e0064028c2a5043d00565a787530e96005c0028019002a0af434b85b1043e0a9402845b1800a00545b6804d8e962d3c3a982c90ef6182c53a40158f462d3c3a9874b009e013400b8005003216c42eb821d043e1d0c3b982670d322be438b82b90bee17d42ef87630ede1dec00a8a2d0d4e2d4c29788ed160f11dc59e4af9800a005c00c87a30b6208743a1877304d21aa410f828d169e1d4c3a58b070ec617ac2ff877b0ede27ac3ad8af908b62d72583c74306ea1dca3a1c7a30b622d3c3a985fd16dd16c65a78753002e001400c87430d1e1a34470869f0b621dcc10e821f04ce09a414686990d520c1418181ff024e1dbc3b18b6b0c42005400286a709760014353875b068e165427186ca8b63006c00b80050032087c2c38717160e16c425747438e96089c112874b002e001400c821d16e61d0c1328b4296e71d2c0028b7181421cda5b7c76316ab00145aa4b6d8dee2d562c38b5496d71d2c00b8005003208741338b4296d307fc5b3c3cb0ad9191604b8b66806319140184a75969e1d4c3a5804d000a0aec15e85d10b9e1a5c23b847914e92d9e08d80c696cb116c2e64b63800a1e0253aca7500ea07ac1454051809a014422c8b0696c3188c271859c8a8b15140304b4189961d9a4a3c1ef02f5146e00d801909b612c200ac01b002a13045a0894686eb106c28d432d865a0dd25afc69304512d762048b3091e709b44794b5b89861d9a5a8c34714892d3e0028b4f16a12d660028b578b0e2d465a8871696ab146c38b4b5382ce1e8c4724b51802e0064157821e8f4708dc3d14b4f802e00642c3877304c608725a6c29d05092d2e22d85d49693117435f40e38612038c1814b4396861a625a3c5870e2d2d162c387170a3e12ba5a1c1670ecd2d061ed836a967f11dc0524b3d88f201d259dc54f0a9a01d259cc62512fd2cde1378598966b07fc3bb4b33868e280a09bc0cf0196042409b4b318142089c348865113a92be609389f30a5e08ec26080050142089c347868d11c21a7c18285ff0ede138c57c86a6965f146428b8058965b09a4595c09304352ca61fe8b278dce12ea592c347099a00bc25d8b238d720d6a17fc16701420d1c266802f148a1b2436689490cb61a4c0c380bd05fe08aa590c3b106a12c7e15a82b700b10e662da85b3056a0adc1cc4b1d850e06fc1454b1b8526038258cc15d09552c5e0ff84d10ad90d7e14d812306150c6622685b30b6e07341af8059072e125424f8319021b0434099435f81e203d41af4b1584a623f411682e901512c4e17582849623057428c85170432087407a8058961f1f7c0038704961b094c1164b0b8dc615aa081c103119d076611381d904510d061a083fc958b188c56248f194ee23c2584c007004d2c1e00b801b07e52c1626688b09607105c206888c96030f6424f4aff817a196c3664afd89d212aa57dc1f906050d7e30b844d07e6127c24c83b3072616541af83de95f325343ab4af78932127c1d983de856726dc4a642b18566114c1584af587821272579c07f00fa15b24a2c52912892bc628a8019003612ba259c4b315e1146e00b801b089a0fca259c083010e12cc24f42b18566146c1588a4095e3020c043849c95c7132c4574ad3848a2b4a195c413065511261e58413066a0f14243844915c5075e0eb81db030d2b3e12281270611058e0b184b8947f0b0c567464b89ba28fa322c6450c952bbe32086e095cf2b9c1ab4ab982922ae20eac1d5030d2bb6215898695d714242b44ae983f6142c2b543c380fe0f0a573c63d0d612a8e3b28aa295cb0b0c2e14ae3823e192256fc50f095111062208ade81cb10141e586bf01ca121a570c16711412b7e069843695bb00bc1ac427984f22b6e334869c95b314dc44a432b805e0d6c195835c9507008c00e8a830f292b5e28a85b895ab238425e4ad385862b421c5c38b07b92b461498acf824e0c12566c0070d312b2e00386f6959319a413c4ac78e46111e4b98482878b111c1e24ac589ae247a543ca8711712b0e12c8598934b108c4014663867612c2239c4730cc62692560c53f11452afe0a281ac956b10ac55a4abd90de0af44224abb80f201f40c44ab9866612ba55bc8690a6e219255ac4dd0b292ace2b5856903ee0f0a558c0a10ff12abe28784e8955b14642574aab805e0d72554c53f1165146e28d85b48ccb19943984aa7914214dc4524aa58a6e234a19ac3cb08261202195c32b06692a8e3f087a50c912a860b281630c610f161e2848082db07fc181413b8312061c09d816c953f07fc3b548d18a2a234452185b2953b059c4da4a9b916e0f2c43c48d18a5616d40df84fd09fe0ee44684a998ef21c1a54bca190d7d2a5648685be952719043984a9189ae12aa547c2cf11b92a36136859c95170b3c1134a898e5216fa53fc8790eae1f4c53f42d185a60b443244a878a7e22c2542c42304ba1662317c097045d035e06b862e81b3108c06c4a8387960d6a540c07f00f6121a53fc2b308ae115428d892f0b691f6e3ed80070d2903860ff875e81b309b42cc408981fe022407080d8856716cc2db82b30a3509d613a843694fb29f453f889308d6221253fc46108ca) (q (ReplayFast.packedGroup 6 0x109e31587ee8107109c3f98083140912ce12d8a6a810712cc305808301fa021c20d8a11092d2dde159872a91bf235c46f4b7588d62542259c4270fe612cc20d8a0496e313443e14b3184ba166a55fc1f91661255e3bc86b0924b025c4a5461b82ae087a1d4c4d3005e09141d444278fae249430b87ef0bae181430d84270fee0194031806708d61f6a498c2c911bd249649287d701fa255c3f780870106126c22d84b30fc624c428f85150fd61f9c2988b7116e9255e4928087010603f424d845b0966100c21287d70fa61f8c4a886c911c20d1c32c85150fd61f9c2628a02924b03f42d944278c3e1f3c3fb842705760b0c3e58063008e03744ab44278fee187c3e787eb010a0204032804900ce24943df85c30e5626dc4b78427046e091c3e1815d033208640c884c10fc6156c2d682a502c22afc4da84fd0fcd109e3eb86430806109c2c684cf0fa524963eb861f0f9e190c2078925049216342678b7588321f4a0dac1b506052dce30285b696e3102c50a4b6d91c21cb439e4a1d898a2d4a4c7c6c513a9190e3f18b71143a263c3838b6d1232190c3e949198c7a2542321c91909b20cec3f586430a6e14725b6c5bd010e020c031806716d9263e2de80870106018c033898f16db101c3ef847d01fa125a4c7ca1d16e22db404280830b1a161c11b87f3131e1f3c15783290c3a1fac29b8a13068e271c3214b71810e020403384c109922dbc3e94a1d88ca1f7c041845b010e287424b4b6f86a20da25b6c5d70bc612cc3ef4b6b85ae2dac07488d496d7093410d4b6389ca096c2cb4adb8bc216fa28dc51b046129e62fa8a788eef0af43bb8adb04ed2d760d584fe96af087410c80f516ad2d6e10c82a185420a8c02c4b59843a086425584ad01ea0e6c5abc1cd00b12d56133826900692d4e2068a14969f0e7407c805892f716dc2d982a912f52d1e17285d0968b1f1c003871c96872d0443685e511912d062ec85f110dd28c643688591462210a354c7bf000e1aa259fc22d046204540544b2186d62c841b342279676089411381670142202259ec1ff0bfe1d7a59dc8dd110d2cc60fe8648965f0194031806707f20e6622e87da800b00141cc48f1800a23c258fc005163d2c260028b08928b00144a24b11800a2cba583c00516210c660028318805300140144a6f800a29ba468c00511a11956002865480d700140354069800a01a2013c005004d01b6002806c805700140154a43800a290a38ac0050e2929060028a408a230014288497b800a25ea497c005125d23be00288ee80b3001402c4af988d616fa578c421018d0e361c6837892070714108474b83e6064a37bc44d120502c60028685055e1bdc10c80b104351c160de81ac8def0014578861f0e0a181c36f86190dee1dec00482af00d608dc130824d06261aa438e84150e961a5c57c82850b7214545344af9800a255c03487a28e970b3c3a54af1800a0abc3428af1128a16d2578c0050d0a014c521895e94eb0abc07985b691cf03cc09a47a381da03723bdc61d055e0e9e28f85b482070e9c08142b1800a0ac23b9c6050b650ac630f82b08edf138c3b3c4250b29146e28d822e8ec7180c2e7475b821e02a23abc45d07f11d4e04f8752820b035416081048ea711b41fd474b8e9e1a9a3a3c09711cd1d0e23583fa89170bac2e7407588d6170a026c45d07f500663068596802f18642cb40158baa15d42e84005800a005c37b8b47000a005c37b80190e861dbc026801516ae1cd200ac7430ede175c00a85fd0bca1d8c3bd8b3f09160bc417980748e87175c00a80050bf617842fc87350ef61d8c4e982e1160e11e42e781ef045a08d412b80a88b631b9c1fe451b83da05d200dc3471651006600d8773002f005400b801904a6087200dc01b0ecd05fe38d869c8037006c00c817f0a0612ba0bfc00502fe1a645a087a30b621c3c5198b590ea6146c00481ff0ad614c43678af1168d16c6002858d08062d543c2451b800a006c00c8b448917005400285cf0ba22cec2a7811702ea08d2223c61105c2173a180c5310ad505fe00a80170032013e127821c809b147c28d4015800a013437b817f0ede00543a3851b0a3e2d1a00ac0050d4e013c3a5804d0dee005420187a316820c042c6870706eb235c46e4301800a013437b8b4102fe1dbc0278015169e1d4c3a585d70be217f42f287170ec61dec28f86a50d4e122c3a185cc82ff005420187a3000a013437b8b4f0ea617ec5ad858d0e96013c38388d7044e005c00c821d043e0a343898641060607fc3a3826516e21aa2027c005009a1bdc5a787530e960af434b85b1168d013600a84030f462d3c3a9874b002e001400c821d043e099c1348593051a1a64354804f001207fc0bf82bb057a0b2402686970ef61d8c2d881270bfe1c5c2e8830b16c6116c22386a282ff001439b8b4f0ea6001400b8019043a099c34c804f001207fc13486a9043e0a343d1874b0142089c346869f06020c0c09385f50ec60dd438b404f800a005c00c821d04d21aa400a84030f462d3c3a9874b009e1dec164875b166211ac34a404f802a005c00c821d0b262d3c3a9874b009e00140bf82bb057a1a5c2e78a2d0ba22cec2a581af02260a2a0bfc0050e6e001435380170032087413486a904ce1a6400a84030f462d3c3a9874b02fe1d8c21282ff0ead05fe00286a70e96) (ReplayFast.packedGroup 6 0x11c00386a680c7011c00387348097011c4c04029800e00a2024c25d15d9011e02480630fde012c3e18047048e1f3a023c0630fde012402587c304961efc11b804700cb055c4d7404780c61fbc024804b0f8609043e3823700ca05d402380670fed011e03187ef008e1f4c02587c30fae012412587bf0842190a025c049046e011c3e980850102057427081988093011c3e9862b00ee1f3c02487ef098202cc04187df008e1f4c26c87eb0bf216343838923009616ec50440fd849a019e170822c80971fbc02387d30fc6020c3ef84d90fd617e403280670fee156c29b834d0fae271439e87e70fe603f40d640498fde011c3e980490fee0cec04187df0fae11942f180b309520d5c4de829f0b1a1fac37787e6809301dc3e7804900960d3425489bd053e16ec2964357895212b44de815d16e21faa1a6c047138d01de03180770167011c3e986e9084d021e129898680ef011c3e9833b0fde01dc4eb84ae80ef011c3e9833b01061f7c2fe89bd0fd61a140ab84ad098213842c687c30fc61c3c0ff8a330a060a7c392856a80c71ad4023c0830fbe021c04283990f9e011c4de80630fe601dc3f784d706ee12ac2bf8609029214bc3fb80b306ae1f1c39d82530f86166c201856f024e091401785850e560d322c2c65f0cfa02f43a381848adf01dc50d87ee86af0e643e780770fde1cec3e1823906ae1cac32f80830fbe285c3df8127005e2e221abc0630fe601dc3f78047137a0ddc30487f7010a021c26b857f0a5e020c3ef834d8e7a1f5a059c0770fde1cec4b287c280ef2824031c047137a018c3fb80fd0d49018e04187df07321f3c02386590fde17f44de807700c61c1c49180fd0b720a943e582c307ea1f5a03bc0470cb2264c3f7406381061f7c1cc87cf0bfa104402389bd0b1a091c00787c2808f011c3fb80830fbe1fac1e5806306661f8c26285370fae10141a383570a3a1ac2023c0b30b0a1fbc2b780770fce0e640318049008e019c02583790d0a2d7415c834c8b0b1f8c04187df0fd60f2c03183330822133c3eb834706ae1ac431e8b2e869b0fb4514821e80ef1fac05980770fe60d342b7c0fd135902ce3f5829f0fce02cc1a6c7ef00c6133c04187df08220f2c19987d70fc60d341a389aa81670a7c024804b0a5a15bc30087e70a06020c3ef80b30fd515be03184a107ca16521ccc0830fbe23dc1cc8503137a0a7c3f587e701670f2c3eb89db01650e661cc8087010a15bc26b86230b0915be1cc80fd0fd615bc3f3807711fe1fca03bc50500ed15be03188f700ce01942ad80670add23fe30c85b286ef021c042837691ef0e64031860d04c625fc2cb83ef11fd0e663f78a09073216ee07e860687331fbc031804900961fdc2dd84a7137a0a7c3f587e70a5a133c29982af073208dc10c45bb8fde1fdc04187df0bc610442c387f3055e03f42dd861d0fd6133c47b872b12de24642c687c3046e24d247bc2af15ae020c3ef87e7138a1f5a1ccc0830fbe104428189bd0fd60f2c2fc8569061b23dc2c6406380c61f5a0c4c02f048a0622031c0630fc502ce3f580830fbe1fdc4ae8533141e2712031c06301061f7c032804900ce012c2548503137a0a7c3f587e70a5a15641e584c50a622ccc4db86fd0ad2175c2fc85ff12ba1fbc3e780fd0b2e173c18685b680c7020c3ef84c10fae101405987ef09ae137c3f587c30fc60d1c03183f9068e020c3ef83cb080a1b2435b835b005e286a031c0830fbe019403180670731275e0ab8684938b11944e549198b1a08dc123824b0f9e1efc1578b2a81671f5c2c484c106a61f8c48c87eb09d2271405988f516661f9c257829f8a06145414f40b381061f7c2fc83cb0fae0d1c202808501021c1c358858d06b608dc0c88161135e2ca405987be938b24642c4835313f1253e175822c92331f5c3f1834701061f7c20284c109b626f43e189d70f8e090448c87f7129e16342f785fd0fe61f3c15789c4929f059c4a7870e93af13043eb87e301061f7c202834709b626f44eb89190fee03f43528a08940b10144a8491981061f7c20285e308ca163448c870693af1f0c3eb8065046e091c3e784af02ae05d404187df045a08c415d82e1012e1fdc2f1846507fe24341fa49bd8a06147c14fc0770fe506b603280490a2a13f456b84af02860a7c0d640778b0e1fbc03b873b89be0214040873a934f024c132821c8e7705744d340778f8601dc3f184cb099a1fbc35ac62b0fa501de50287c30fc61f5c04187df0c561f4c50b87bf082600bc1a3873b0fd60f2c35a80768e7718ac3e987d7068e285c3df8087010a135c39d87cf0c462b142cb85830f8e08dc2978167014212f43becb5f0dd91cee26b862b0fa60d1c50b87bf005e020c3ef8087010a049c122873b0fee18242cb85830a5e12dc37589751712275a39dc0830fbe17dc0938347082611943bc86d516fa120a224c4d70b3501de04187df079617cc36c86fd13c226f42b487cf03ee07ec29780830fbe17cc3be80770e7614dc29c87f7089218345b24b8981061f7c31587d3082602f405087d6951b188c5464b878c1a03625c2c40700992e0e15285b8970306ac27e46e981061ba43ef4b7f82de08b25bec0830fbe01940318067087e1f6a5bdc2db0b9d181e303895e96f30a344b5498b85c2262a4bcc22912f20612508c5eb08c21d024b4c41f12d1)))) (q (q (ReplayFast.packedGroup 6 0xa1a2f6c5ed1185276e0f28580936b160c2bd81c70419268607881328e6f001c39b498d8bfa018a4c1c29107851cd6156813484231054268873502a1065e0cb8195038608424bbc5510ba918ae127862a8177092c017858d12ee02ea4b6c24b005e26842c648f18386083a3acc15f137a12ba39ac96d0b19151e17585d48a8b151c2a2463b85ca173a292ca2d0b9e153432142ab855a0aac02c4511889a2dca220c4e7083e096c2cd43a7874e1ffc11e87fa874f09241218830821b127c0868494833b0e9c292819c87c7107c27189ea833b16d42d98455132505462ff8a1080cb05442564017942e223439b85bd002e0aec16182cf10be20d44b18259045a29f40b081450282221c032819d04ea222427e852f05a31cd42df42758a7e18ec4da419d898212aa032c017059e20d415d82c310be285c4468259045a221c0b085bd12c629f444288830faa1e643ac850300ca222429f85bf0e561ca44db866b0ca612fc22084f309ea0eac1b7819d05a1019639b8017059e20d415d82c310be285c4468259045a05040a285bd12c629f44418065111e070630c873280cb140c44282cf106a0b0c42f843f00ca16fc394871b0cd609d42d4406584b214bc28083911379005e00b885f00ca223c14981c107c623c42e1845b130614444ee888a8a23285c44686210b2a221c2bc8907092a22242278510930723c42e08a17111a1cdc0ab84ab09ae276c44548f180ca223c00b885f0382285c44687370e5219a439589b70d1a0a4c13b819b02ae051c0b088f10b36130426b8a1b110d23c611b825312ce20d21f1c5bd11061f543cc8759110a29f421f85c30e521c6c334866b0b5210d4281836d04ee066c4c684ff111107062de8a17111a220c201841b134a221453e8127087e260c2e14065802e217c2de8a17111a23c4032840307c60f9c20d841f134a221453e8871024e170c3978973090e0f2c445821b0c2a287a032c8f1002e217c2de8a17111a166430b8a7d0b861cc43208a17111a1cdc44181c100ca200a514c157043907062cc8617110a185444580ad038220d459f816f103a28460ff8ace838308ec50881c1103a0a340a7821891e3005c42f8a17111a220c11b826904a6099c4018835103a23c450888850c2e1134134890f0631287e2d985258a4a264a508ca110e561a3459d48f1846e285c446888307c6106c2c985b7110a0a340e08a931421005e50b888d002e221438cc41b1671005e4418a17111a1cdc23085c30e521c6c00b888f04c61c640ab82188e33285c446826311e1005e44184610b861cb4519872b0d1a1c6450b888d0c321dec399888b111214cc00b825904d624fe41a8b3b1039005e3bd888b142e223430c80170b3213041f1841f143d1c662de8a17111a08dc49f888514fa170c49186f90e32223c30c877b002e1ccc2cc888b098222241f1841f0a66287e2d988710a0626e238cc5bd142e223411b893f14fa170c49186d50e32287c41a8883142e223411b893f110a10fc51f8623111629042cd8a4310062cb4478c28d145223c2521c23f066a207427388709483107c4d2833510e128fe11b8a17111a1cdc06c897f10060f9c11f821d029e2072514c8830e6e10fc2d48503067a055c2574a1f8b7a285c446896314fa170c39589b7143e2cfc1168b2d061e036250fca17111a1cdc0b08141043a221c1f3897f0b36188c2608a1b9496222a50bca170b0e223a0d3c1a7000d285e39b815713ef285c15a82b713ed285e10f8a0f07d625142dc4a0f812a087a504c2a9054e01624fcc36f0c9127de02c8945148d1e9e03887a693bb17044edc537110d25ee4bd83a7054e24c24bdc60312f5275e10c89f7043d06e64458531110d06d60dc81b4938f08dc10e4047808e2d3a4e2c04716a926f60238b56935b011c5ad497b808e25ea4d5c04716b10ac602382b0800b011c00248f1808e23c24c9c047163d251602389449303011c5884965808e2c1a18cc047063125760238a6e91a3011c4684655808e1952003c047000d24c60238a428e2b011c38a492f808e2902288c0470a212466023892e91df011c4774035808e00d201bc047006d016602380588f470a2414281110f4523fe44e8075119123de22e89508fef03c459547f38492103c2c647ef8816287a3f5c1cb043d1f9e0238aca8fc7173c29682348737011c0ae8b19095a0e6c5ab47df95c220e23ebc537098a27721cac499093a0e541ef42a1808e0a823e9c04715991f3e0ae821c8f9729342b447c78f8e17b42f788a48f8f229c2f988be8f8717b42f888688a27046428947bf95ce0ff239dc0470896113c02c473593ce12e2392cb4311891c1642385e510ad1bbe3758651080a11944a846e982ce133425d46b5868e103404186a78dce0ffa1d7c4770a9a1732101c2030b010e2e1d7838a8d4b0f7c24a412182420f0a342c0a11651196611d82bd0359190e0238b088c5705c411645bb84b60a2c0a281748b0b0bc42ad456f8aa217322adc5530b9d155e0f885588aab011c00387168a5b07bc014c04700510bfe20682fe88cf08ec4984103882a040a213c5e713890e662aa80730aad0bfe11c82fe86ef008455043578a6228721a6c40d16490a7e2f58ad2838317ac51f41ad8bee2b42081c24908cd02ce2fd8b16810b0ef40e04083898a2cca040c07f020501de0a1870480cf) (q (ReplayFast.packedGroup 6 0x1a2451b467f868e19fa627c347080a284a626c8910a7e2222619c85910fe20ac4368c33108517f62fd85fd1149300e6018862949b0a4c4e78a4d0b51312e050823f04512ab60af8aac9893057c2574c4790aa205c4e78846988b22bc621c869107e28dc4134c419146049c405404f82ba013a5c7c071171d30fe17885d4987b28ec5f34c3b8c2624da5a3c613168d119e12f8c1a83e317440f88466943f287c178855498730b8c1728554986f12ec375865112a130be61788b0986b153c17185d298670d1c5d94c3180ee12ba617ca371081149617585250fc530b603880730a9a0bd42e94c2b85e2173a233c2f30aa90726395868d08cd06460e481c5032130a61f08362882b22a420a8810978306ac0a3427d918221b45e0885881df03bc078821a839f066c13e41a384ca203a0a6c14d0346073a613c9930b6d15262a4834b096d309603d807d061108c604b82308eb3015c3ac4c23916e228c54d856898431bcc3964c1f93da20a260ec811082a1a1a60dc15d12ca12ba1e7c4a30a2e26f2110c08f04410e160c586c1070907560b281d4870b0d641ad8385079d048e091864898332ed42e04bf997f2231a60bc87f068e223a60ac2e905ce001a5bbcb770b7d125e45d8a0311810c7624a831d092d304e003873708161b2a5ffc2d917fd1a1e2c685871056092c408414b80c21a1c0a54c119042228c54e8838850f0a1c14481e9035d303e1e5887091b7236c55e4c0d903a221c4f6883497f72e640de8bfa97872f0c42c4c0b914617fc4334c0989ae2c1a603c1bf09fd1a9e4a683470d4d3016424881b10ee20cc51b885c980717e443442038a9e080a600c17516192e465c8886697ff08141924bfd973e232445585f710dd2fde2df853f17ed2eee5dd85be97f70a841424bf990820b244354bf790ce1d0441e4bf58dde25325f9c60914591d463a886b097e32ed42df4bb98a9e18445dc4a63939614cc5314bef916a20b44408891108a21bc17f881297db2194164883a97d706ac1454be9853a291a5f3c867107a22b4070882497a7219415e883a97172b845c54bc18a6e289a5d9ca3717a61a3a51bc167146d1ce635b87388f871f0c5d94ab795ca2adc2df4b0397822c0c20788709777170c5dd853f17c52f96282856a8b9317243954abd957a216a5f1c851058621925f0c24f04312f7e450894d10e92f7644389d510112f6e43d880d107e2c245224bd9868e0af45114bd78a96174a5eac3470e1e2f4e47086e897a3212c41a885f057a24fa5e7c83312a220ea540ca810fb92f3642b8829116222fc4358b1b10812f2e12f821c979313ec0f584fe82b3056410c4bc7908e0b2441746658cca09da5e2c88f1166254443f4bc3857a210a5e0c803081620025dfc859059e210a5dec859058621b25ddc8530586219a5dcc2050b012ede5da85c113ce2eda5dacbb50a6e14cc4564bb78b821cb4519856d115e21ec4a6888a976b22bc29f88b6976723042fd886c8bdf17bc45488c50bfa21b22f7c5ef10d617dc45345ef8bde17c44314bb18c1a25fa573cae7176222942f488629763179c2f5886895cf22ac46185ff10dd17862f285e110d117b657385ec975f03dc07c821e975b22ec43f888f1166020c4604bab85562b2a5d4c1f10b992e9e45388bf0bfe21aa108c24904212e8e5d18ba58f8622fc2fa886a974721b446285fb11812e86128821c93b707c44ed4b9f973e22a42f5886c973f177c2ee8862967b2164454884310da22cc4608b3d10552e764548407111d2e6e30c8ac297330a8410f490793ce241a585c1ff0bea14c42828b0a89df13bc13b4b979176210c4598a9d105517662ec88c9118a17844604b9590a214dc42a4b93914a22844518839171a2082596c2ab043d2b9e5738b2d0bea21ba5c8c85f10ba21940418868971f01cc17a434d82ce0d322e2c53f0b892dce5b98ae495532aa445d4ae195c221a42fb88a4942b14fc50a4b8d82ce23622ecc5d9118e176c45f4b8b918221b42ff88a8960f2c1c46488c10bce22a25c4c05500ae0ae22f6c8c9118217a443645d98bb217b25bec8bf116221f445c8841111a203c05086b496e72a4c14f4b7183da06940a34b2d8bb62b9a592c5c30b822c9429b8b2c96cb07c40f484fc82a72d0c04a815300b12d6e465887d111a101445343138bc6231c18988c896b3232445d827511652d5e371895896ab264c2dc4b4f8fbe20825a1c2ab1677093410c43138bde22aa188c313062216022f1c5e3167623122f1c5d90bc622a2523c26116551c9652387249683231c2c388c8967717744534b3384ce0862597c8c9111e11944544b2d914211944434b259186222c23288a4963f22d443288a1110e208c4568809084e2a4c0a84b178a7e284a588c8c3115e09d445b4b09915e0d1c43d4b079602230c2ee88a49603176c2f988aa95cf230c2ef886895c317d42f9886295af1f1c46088c50bf222a2569c5870aa92b4608a810f05152b360678a6b00712b2e0ae825f04412a8632986e494df05942a184b89497001c36f46278c4e2c020ddc5810af607840dd84db0419291e5a0886b0bbe231a521c06f00e21562520c4db0735049622e840707f100c6092812700610486090830881af034c06b416d8bf6091c0b64a3f8c06067250fc2f308f2175250dc1130516144c0df81ae942305c411a49dd85ae) (ReplayFast.packedGroup 6 0x2f1a67cc8470bbe216267bc8370592218267ac803110a27c442f4cf3852616a2678c4e51251262e4648c590b7d05c60b8898a99df0f4424a4a4994922f1c2e0415982b20162676c2670b3133ae0508409009933a63308b5097df1ac431e88da9347057c02c434598fa21121a1c343068a18c2153c5b50b660a9c497412386060c140fa81229327045c23d492580b225144d140cb8126032a36fc8bf1162236445c43b5876a0ef424e44a5894a192c0ab86de894b1fdc673892501f2322c5f740f9812a094c05b821d0436129407c83f2924b339c43787f71026220404a80550806106c455812719d633a4422804f04a620b410d8245005e264c150889f14fa232442d843f09061b64370865f0c8202f449281ac99d3339c20d8ce919d7014c02a85d717fa264c49885b699d3106c45588910806339c43787f71026025402a8a7d19ca278c464843b132616dc2c9821a99cf098c53b47f7994600e4067c09504d2108c3fb80ce800b185400248eb8472059c47589ec935b0abc30c85b488a3185c2da85b308a2264a0e5c21b135a02540e5805899cb11fc44f8a7d087e278a07ac5110ee603d44a24ce38a060abc2dc4ce197f622d266fc23b101d30fe2a98c3e99bb0bac2e846cf800e1b3a66dc54f185526363f3898d161d33660bf85a899af28cc6624cd58ca20ff265dccbb13d91d2e0b0874b0611304660888a097af18445eb4cc7898612e2090c0e3024106be0de81ae814f029c66345078a0e07ec2b54cd3824e2002668c84f10720af443148cd847a2332667c3490696028c1fd4c91851a05b2267cc9110ee133c45741a390ae068c435403380662bc20b9c2f102e608d23f5c0470fd50196270806494230bc45084ccd948604442ea48df8576237a563c127158e16a2665c9b7171915fe2c3888f1022293c42141e1895615fc0f080769993057c2554cc784a208ba648c4c3099221ea193c5310a0a0c9c04141a3908230bc4d981a3105105560aa84aa974f22b44448879192220922fec5fd174d3316460882b139e21b2661c85d10662cd440d403180620d6a660c8c1198221a2651c42319451b8e3718c6c94470d1c511498f8e36263a660c80d107e2294445885518cb319432c4cbf9432121a62fc3470796317a65ecb5f0ff9324e4348c9310cd32ee3718b6899732d7c3e94cb790ca1ffc42f885d10322d7c4184cb5914217dc4324c7998f222ca273c41f09ce16524e8c9d1100d324e43288631926217a659c4dd12211eae20484c70f5532c6306891c995f14bc4a64cad85c209641174b5f868e1ba40b38b5e9957188c48f4ca990da0b244214b1d963a0a2a610c4f318421702637c87110ea21ec213887896c3098c5b04c6d898e273a62ac1670a6e25c2550c75b05150c9e55084f285ff223c459887f102220ac17f884285bb0b6c2e84205840a0b7419347e58ed21ea43f2864894a709ac3118a528f6727a43d94c11909e31b44314bf790b231bc4364bed914220842668c1087272fdc5f685c286d30da41b3839307c1311e6238569079631544544c45988a2152653c037194b137c1338c82994709bc53540318062121a025c04b11f932864248b69102d012e025894a832f00a40cb4c9f859225c264ec26712f9326e12d897c9933219413a8866920f241c4e04a098b720e7c5044327864e0c84078813492e325c42e04b3382ba2cca64bc609145d32565fe85be991b14c46464c93941621725e0c157178132461a386e8991f0f5c1b24c8d898e2e3437189ce991309a46444c8b89be099c1cd4c89854226b410d815f011e01625b3c4c516cd2c7658e81ae990f22040248844990b0d2425b47ab868e1eaa505c5310796020c2628a0a8b7708bc2dd823494c3138c5304b1989be2c624c3c425130d320e0ae89ab02f706640ca81e302f532064db8c0c98ff20645c6883098fb27544f289b298f7190c01488fc98e30bc46384c799866223a63bc161161931d613584e70b3928e6444855b0e6d160e2c18a390af9156e171855a98e318242a785ce8d97001c3654c5784de25f261acc71112130a6271842b13d5300e1cb83e0964b201c2fb87fe92db16f459243198c2e0c62018c07b006108462fc82108177105c05d44d589aa25b250dc11914352e362638b8c97f7157c62b4b6b85462daa559caf3156529362fa8a4c8cff101433f4b73804a30a25a3c5dd16e50c6620d831888e70d2c239414b80fa052a018c00d006102ee26a80ba92db105c4b64a1b80de286a53ac05717f523de23c8b4691b7101447b4317862e29d2139c27311b52c0e3088c348bfb17f4601432d8b122c0a0e6c3810659011e0e6804698e701ec03e830a8b5b145425545398a72233a0b5c16b09710ce62d6833913252f765ee883a98e3217c2f5888498df210c51b882a98db20e451b882098d705745f049ab82ae26aa62ec887111620742638c5c966310a45984c698a0615a25e4cbc900ee13fa633c26915d9319634489b298c7094c2cb49b3847626ca630c1671651317e28e86f90ad9249615d892498bb3034471893e98b717342a881f098b3230429b88c8985300ac0368c2898af2ed429888bc98ab208441c8b1b10c5314e0038008987b30f44294b23964612da566c8fd1296058415d890711b107161348429011e04b456641c38386071410f4b5f8dda08fc0508b5e98a3))) (q (q (ReplayFast.packedGroup 6 0x19c5c18063054a25142948095039601442c984a707e502c646188bd116a2244505888080cf018c15285ab0f4624c40de82190d0216442584063854a16d42db8913128a14ac0768baf02ae0a1a015c60104c626b4157860700c625840154063855e26b4131894509460882015c02b064617440798a7080570b9417188e70652071c107402983122ae4555400b824e104c244400780ce001c32180290b5e1c7407a8007004a1f9c05887d30056018c12384cb06ee002c52585e50b1a1c1c491873700ea1a522dcc02f070916be01287e701621f4c0158063048e132c1bb800b149617942c6870711ae059c4b3456584822a3a2aac53118d9002e01287e700162b4a0cbc1670e1e238426584b88017065c05887d3004a1f9c2658377000e00ac03182470b1a1c3c38388e111ae155451b8697001623443678b8d12f6314a005c007032e02c43e980250fce132c1bb802b00c6091c2c687070c7a002c36587db0c0a2c3c46d8a168aab065c05887d3004a1f9c26583770056018c123858d0e0e18f4003800b0d961f6c32180290e3a08d415d85550c0a2c3c46d87368aab02c43e980250fce132c1bb8063048e163438986410e1e28cc46886cf0aaa06746294555899605b429889ff139d0bd626485af0fdd065e01581968163001c0ae80b113ee1c5a0cbc063004a1f9c00385f1131a17ec38b890518a503d615d8234816300942c387e6809717e43a6402b804a1f9c0038587124900960038673001200940158a4b0bb61c5c2f4877a8057012c03380250bae001c3398009139200ac26387d280971304015c0250bae001c33980090c86012c01580630bfe17d4587871708a2145453485590b9e0bd436187a30b6d00ae321804b168a1cdc0338025000e19cc0048377176202c42aa85f3161e23cc21286a90d96028434c83470fa60ff40b3834d0d92159456a40258056292c07a80630c86012c5a282c9000e19cc00480250fa608e42dc402581ea19cc003802504ce137c0cb45b998aa019a015c02b161e16e421286cb08521aa439b864300962d142f086998c86012c0038025194916e60158b0f0c16001c2dc8ced0d3116e6003864300521e042dc499f933e277a3c0c73700562c3c3058781014202bc35449f593ea12f23c0c06702ce03d40318239000e19cc00484c70e6e07fc0158b0f0c160ddc3c0865107f6116c114868f0d1a28cc34f85d10b9a0aec29783090ada046c57a478182ce08e4348822886d325d432880bd07f6046c22d839481eb0da45d8836900562c3c312878101e928263a1846b15291e0651a806714961cdc003867300120ddc67d869486d300ac20d8b0e80571e04365847f0ce6001c015802515b628241b44adb8f0228d626e86ca94131e0420f86ca8f031cdc00386730012019c2628781149614dc5fa4781800e19cc0048067098a0f2c23f847b0e6e0ddc3ed845d11b61b243308a330db2120421d87810e2e18044f985b30a5e31a2492c0b10e2d1dee05880628ce7001c33986cb09c60094015841f0ef519ce00389250d5219cc65186988ce7001c39b8067068e31ec5a2867314960ddc37486eb0ca22dd434a492580ce1cdc63d8b45124a32e22f0c5e10fa52496272867314961cfc0318c7b168a072458787858c42106c133859c8ce7001c3048673033a1c5a339c7db000e1cdc39f806318f62d141bb84d713d6106c2118b0f0f021aa42fb845d13c5084e2588597042616d22f0cb5f00cd124e20f8b6086ef1cdc2f086cb06ee10343548403000e009432180ca86ef178436583770e6e103424945e186ee100c003802b004a178433985910ef70cec1b3467399660dda2f0c98906ed16e647e871c892709a435440c7812204b4063437788061f9c00387850e6e103c35480250056304c321833b06c6024c24980c6866f0f5419b40f584c61672005c33b005601a4036806b004a002c20c844d0fb60d9c1b183f30e6e130426c84e109ba0f0407a896100ce00243e987e71496018c2f081ff08d614dc51a8ada80170cec015806900da01ac0128b0f0016136428f836706ca12c420f842107ae1dec03387e70e6e1aa40318b55087624c43ed815b08ba1f4c2658102801701b4034806b0676002458780271892002c02a80570a52249425784c109c2137403387d30fce02c45c185f90f0a018c34b82470b1a1c1c46b8a370b721c74109851a80173124036806900d60cec39b8009161e00ac339802500160f845b983650806107c21084c109c21f9c35480670fa617e412587db06f21634387870711c218f4092804d12020d2404d809f06ee23643678515095e28245e44c49867624c42958c488e83223c5fe8740943f17342e78477143d341622d8bc494bb112c52e43dd8b060f744da4d03857631da680c03506d508962f5884b044a1a3439583f4893b125424e80f3026531d6312842518e9301e603805899ff117441b4bef97de1eaa5b3c1ff098a0f2c017812709121b6436d867d0e4e28cc4ef835b096a2d9a67ec537098a2db267dc46b14492db65b6894c87bb0f7402b820c98832324230889c978f310443347418e822042597c8631072201c4d9884e8e8321b43a0884294e729cc4644745910a223c21f8882839307243a2474191922cbc0e48740957b204441588a910da210c44e887f111e049c675802f01422bfa139cabd04e6) (ReplayFast.packedGroup 6 0x1bbc4594af588ba114c33086d915c61e4c43f4ae388ba0f2c5a48487087e249256dc899113e22544398cfd11052b0e21f800a956f230446488b3113a21fc408888f14d7103467d4a0f8b7e2adc5ca4009801220324e1c81f18aa22524cac12f15ed256e65488c89257221c263881c804b18342ad85cd0ba215441728024924b22a44368127102124763068ac291c726e44e7885c8fcf20845af880685ff0bfc436479390ea21cc400883310ba10fc340c4091239164e421882b09f3223c4088b5f10fd114e5ee8bcf07f62544050880087c316141798452879f222c2fa811486c306b4346866117a225442b741ad8f261ffc40c823f1061045608a88348233213c41c8863100e31f44424115911e221c425881d1636217a07cc0f90a2e322c08a8119054206b40358157178219545b88178838b21ec43a8871100221744718832835b154c2a884f9004a0bbc14241a78c160eec17782ed08a5046608a8c8b01f206b41e7859104c6145c0e583790b2601ac2e785cd0a0204640d341ad838a045464589810a2a143c2818ad3046e098c1b083e1171601ac0ab8a0f051a330459e86810d3e1bf438f85a90e8a32dc49287e710a220244508bd30359249666188488fcf0d1c49289c30fcd249621f83cb0512207a340c68d0cc230446028bd10ade10141a386808b27154c27c817900d6051e0ab814687c303e420d87368777182c2e885cf0aa61b0a1b0c0f906c2109439b436195a6098c64581c5022a03e428b850f06c20eec5c7841f006a2dba1ddc50f0a2e03e408a8ad304c60d8464581c5006a2494659859307760f82492cc8b038a00d407c85d112ee0f862c98b6e86c30f841d98323971e25da0e2c98118ce1fda08ac253079e2b4a07cc51701f20a8464481c504a626ec1e781148513131c4f041c581f2145c15081c500d606ac0ab8a5916e20a220e2cce7130103e64c08ce71302145428781c504a603e41e7841b0c52165a0e2c5ed094a140c13981c50c52327465987f7130a0c8c4b68cc10e561cb429b868d1466311c6024323915e214444a88231012219445081ff124907162f684a5012a113c20d8217064607141f984a10b3608dc65b836110a2256c41d8887101221dc2068c7c86c309cc1b0872b0b8214dc4954361930a1a344db8c4517a22654602432384ce05741b0842914d5079619481e506452b5626188229457316445946ef8a6e22a4447887f0dde28aa569c9ab00d52b3e2308bf0958308b40f189049573117444c48f195c6209a0f2c1e511e1127e22e89ac87bf126424f847707bd002663380091557328c503c039019609a42118a07021202aa004ca9702ae002254bc09317412a560a081769527253c175860b0ba2173c23c84770a592a4604981368d33107c34c4a8f91422b044554a71914622b443c8b6d111129a641c8cff1069292e1778006947b121c50c89d4946b2ad440242a78c2e0a9a4ffc5ff197507b60f6817893f3135c4f543958a6e327a079c0f302160e52079c39501e604ca4f2c5510aa6001a4f1c37113f10c66002841b063216624e5cae70e6622dc2f388a29387103440349ad868e30da4c6ca3d000d262e44382751111260e40d881d12a2208a1a2c85b10260d14437455d80e201bc2ae490f90c20b0c4264615904a206c4e1881c800b1854002890e92f7173c08c85cc8a4f30d467a4005800a149c498495b910e11ac44a46a58c1a2dea079c39500aa03cc352420580de081249bc22f12b604242f2492f99b6241649b88f7120924ae46188551132222c2358ae4851f0afc160828f13052496161893b15262b3a31fc63f0015247622e88e2920b11dc00346cb89a61b2a479cbe710a5239e669885c91c717fc4f147e7900e2cbc41c8691014233522dbc11908f516c61a385b088a30d1c1bb42b78c2e11442db82b712891e6e0508ceb047e059c3cd477381421e6c675421391c62372002c61509ae001410945118a220ad415b8945125e1dca3edc1ff11d516de2da85b70a5624ba361c4770d851f4e2698b688f4718043c6c5d10b9e290c3c5c3bd08f51e0626b8c628ef728344e547378c16165238ec9e519d51c5e2878a9086c3137c6418a6b095a0d8401b420f86460ca40f2820e8d9f117463e46cb96d2283451346c388f2001a354c94d13ce2be20bfc17f06151a662cd859909c618a234bc5f70812339234ac8e313d91a061fc83fd08ba1e32065c42304d2032a339c26d125500a60ff84d313c2140c01442f9952e236a144c289050a044417c46438a6e2be2303ca1912a118162b485fb8dfe1202005c5ff0796002a2fcc98b1165045612989ab02ba0454054851a822b094c28d806f022a30022f8c9ab004e146a2f2c0ef026917860d58288875f183c1d7406580d60cec032432d865a2234407840d10f916be25584a902be0cf402c408f855a023c56541598c322472035c06900d501b612f8a7705560562035c06d00d6001a2d5c46b113915be4288865107626cc4044561953a238c2b244a7803e0084114878a8923137c00c448989c2266a229c00708ee15ba154c02b12390a9e153894508a60aa42db437788d62c5a10bc4dd13120cec65989c506d6124410b83f2854b209412d883c850f15842b1830a84430bcc00341cb971e173c1de85d0837b098c495418984a6086a07ac80b107a019e20489e280a3)) (q (ReplayFast.packedGroup 6 0x10141a3884d17de1d5c3fe8661150a1b643008b49087e21621d8c22504b7107c043422584aa2144112856104b6107c4c4833b09ba27141b3c36b06ce0ec4601899a84b7205c12d882e8ac3095440b882f10a2106c10b825a8a67212c5f7884c844b20bc12a881710a2135c11283e313d621242118cbd1095089612a8817105e14cc311884704721884427827310b621440b382248a67214412a8817105e32cc12dc84b1092281c65e425584ce096c4288989109225f42eb884b04aa1824311862110b609cc33f884e84ab212c4be85d713122124428825b105e215412a884f0c161894651885b0ffa14dc5248ce90e55095623f885512fa175c4c4884904b6101412a84910c0221346518af484ab215412a885084b7137c259825b0882326c651841b1092175c425853307ff106c427884b10b611944288849068e100c1ff885301f20f9425443ff94b61cac33089b707fe1d1c25f453d887e113a299c84f1936175c259840304b6214424884990c02213442a8ae30943286446d44998c122d8a18cc60b0631113e22e86c711b50e562fb85ff072910ae2158672872b0e5442c43cf879e135c2118a8c879f21541368851170e262412ac85b0bce2124425840519f62132105c4c50d51062e426885110aa205c26381ff0a6e0f3c17d820b0e5a28cc2b6818b07821374024841f06763402105c461141d0426105861105c2266412a863702121cd212ac2e104aa0c8221ec9f707ef055c03542cb8a7a0b2c2e043df8d8617421e7c2fb19f21c142f48395800a21521c3c9810b5d0dfe282853308c21dec4dc434d8c02173a186c8a907962302091c245024504862ff812085eb06b455e41f985f60f3a0e8c6ef1191062e2ff8ca0825f16f464a412b881228f2081c5e9072903de00287a2810b17fc04240ed974a2f3206fc1c90d2d00ae002802a8193102c17a40c782263332051c4cb0ac102462f5893a80971044025408f8bfe1f4a042c24516cd00ce408882b017621fa016c5150a1e03e446288b3111e00b44088085011e1f0c2ec84a11086143c28a87c30bae260428b80330ab61b0a019c44f0f8604bc2eb8499093610641e0887f069a00cc415408f810a145444780f9118a00b4408840f113a143c46088b31302145c28180910e1e1c1c51989230c86232431e808f1086090c52780a105ea116c1fe887f014621b430980c70a5e237c2e940c7825e1c3c51984c30a0615a40cb83c11056126c02380f71595028e19f80a2811f145428788c11166227407c88c5111e145c4c0802d01221c1c491864311921c3c51980851022103c281808f07f61fbc1fe845b10fe0cfc61d886d01470cec0328419105600d452a8288811f1454447802d01f2231445985171302143c46080910e2619043838923011e0aec47f82e110da145428788c113020254035804f02ae20ac648821e8123223c4628811081e130c3f98687006621b2047c0970a2a223c07c88c5005a204428788c11166130c04787f3127221b2047c515111e00b4408809f012e03e4462840f113a22cc480808508fe143c46084c30fe21ed428187090e1e1c1c3358a3311c2248c32188c9012215a42b580a3129a12dc1fb808e814707440fc86c3187621b2047c18b0d82023a048c8b3120211fc3f887b50a5e14ec52f8a1f0316116c36186130d822544436808f05122844415408f879a0dfc1c38434810b145444780f9118a00b4408840f113a143c46088b309861fc43da87751302037c2818ad711522c3c042862d10da249412487f302061c3c3838713087a28cc491863d0c8217e4480804d013e2afc4fe856a810b145458788a90a1e03e456b888f118a00b4408840f113a230445989810a2e021438389230c7a17e40268a4f012e26644214085918a130c3438033812a2eaa016c5150a1e230407c88c51166130c44e8981018e2b5c4548b0f173a0214076812b005a1634120808e805b223c45987f10eea1c1c31e8757120201345e28349012e028c38889730e1e2524261809108420cec0198af101920fcc415802d046e10ec0cb81870ace1202076c0850446145407c88c5018e2e7458788a90a1e2b5c44e888f118222cc26187f10eea2604436823d0b1a1c1c46b863d0eae2f146678a310122108419d83f3008e03b4116c5e100d5021628a8843018e03e42878515045a18b4281898115ae22a44628b9d07be316c048830d0a5e173c17582f308f60edc042850102862e82186c8c1118a22cc261804f10da20ac662824706190f7e46088c51166130c62c85f90e5a28cc048804f198908b628a80f9118a031c5ce850f15ae223c44e88b3118226040958257012208b44648c5914121bbc04b8421019108b6170812d045a25dc1ef422d825a0b8412b83df0aa20edc280822d028a01aa1efc257131904b6039806f08f630fa063c515116603e4462850f1302031c1ef812c8943175c25085d887bf223c201840b07be21fa096c41d025912862c28904811f023c415412d93021454287889d0a2e04b41efc091089e24ca096c12d07be175c227899487bf21fc44788c119f62324227861307bd031e44788c11166130c3e18091089e10741f984a1067601ac43f840b068e031c04b82f5046e26aa063c091083a113c1f98333025a031c064802d046e1ce41ac4b0f913a22a422e888e8bf331042fc4af79192) (ReplayFast.packedGroup 6 0x29f450e409f813e026c318410b8c32098c15783210652042c18b8134868b204c204834487631014571425d84ba1db2152c26d0ed90a2643388791146002c405428789da0a24298828706d20b7c444815909da2ed4670828706d20b7c3008595083e13b45da8ce1015e0a242988c0b0a6a2f1c44b880b0a5e0a1c1b489f308b60b7c30085970f2e0ec454d8bef02560a92144cbb509da3384143836905be18042ca8423176a13b4670828705be0da4300852f13e6165c4bd80af0f2e0a24028825309a90a264048895046e0d3415d892104d620ec41188870e3a089a143c28709da2ed467082df19621792143c4ed176a338405787970be60b7c298828705121db45c3826f04ba30f2143c4ed0a620b7c143853310150a1e2978bb509da338435283bb0a62225c05787970be6144416f80ad050e002c43c841f016e20f40338888851313b4298880b176a33840578511050e1e5c14483bb001621e42f982df1476107c4b480b711e50a265da84ed19c20b7c658428789da2ed467082df196213b45da8ce1015e1e5c29886d70e361b8432086db14661b64330880b0a7617cc28882df07762f1c1448563078628ec143876b046e0e6c41243c389da2ed467080af0f2e144429886d90cc20eec2f988891016225c204845d01ea013412982eb0c5d0a2644b87690f5217cc2d4828d05320a6c5998889104a10243a983c3051117961dd84ed176a338405787970be6144445688950a0a14d44048127110e102422e8681090620ec36b871b0cd633cc2d4843710a20a34068896a8a6b0b7c299c2690ed914463cb8927087e14c444a44ed976a230c44c80af114a14bc16f88b70a22230421f800919620a9c43481270a6602dc201888b08ba120c36b871b0cd610d421b84ed01a233cc2d48b7910a914ce16f8bb5118632c4434852f0a2223041538899015e229421f8009107e222c033c45d00cd1446057860113e625ec0ac805118c613560e5847a893b2bfc3a143bb90d2219c298886487630eec43d4105813e041216fc43d0371079649b81e505be179214bc5f30bb6228c05788bc852b025c4cc40cf84d2108c0678a90837313742608bb506d20ec41dd84df0072338405781b90f2e0a5c4568823112a2194282843f03fe18fc14a8808852f00e4298882510ce249c042880b052b108c13487f7152102162098084837313741d883bb06d22ed4297849d116a22b43b287e10f4a225405786a50a0a14d43cb80cb0be610fc5c38809082613542d48297052a06e422e86bf0db21b5c330866b0ea614ca26ac72312e62d24443449d89be14c444b8bfb015e1e5c298882507762e1c4058bef11110eee43b853110f10ec65da83bb118614bc1d884dd06d22ed446180af17162ed446180af114a226421f800910f6104c24e88ae87770eec41f449d90d2049c22bc44f11150eee26e83bb09be209a1ddc8af10f600245af888a87630b8430685ce86d322cc46085311175079615781e504310a9e1538ba28633161c176c43d10d90ad622e8860854f167c2f680af15c107ae234846d0cad069e49882b5034d02ee05d874709a9069e498815f043e24c40af8457128a0fc425740f38d8618da074c0e9021d02be30580af01e5046e44481b918b903ce20d8b3908361cdc26e860b072a046c0d383bb076203e45c78b650d8603ca08dc60b0836166411b873709be1374260839503d6221c43b88ad115e2024432882303fe00bc20682a71076144405082ff0bea0c64176852f02362f9218cc83b10ca032c2b7868914f10a9e305895283d7106c39b84df09ba1304305839503d621a442e885f1722219c3ff88190a620d1c375802f081a284c3288b2308b629141e08831093a01bc52182f307fd07ae20d873709be13743058599072a07ac413881d103620943fc8083068e1bac3288a4504a620520f5c41b0e6e137c260860b072a07ac444888b037207fc15385f517ca255464086fc854f0c6444741eb88361cdc26e84c10c160e541b481eb10f60a9c18c887e854f14c40ff85f517ca255437e8ccb106507ae1b4841b0e6e137c26e84c10c160e5436380cb03d60bb4153852f05fe25341da86eb0ca21bba363c34706d2106c39b84df09ba1304305839517661b1c4aa851105fd1b1e1da8955107d0ed6585808286d3106c39b84dd0c16166443c880b16be094c41e411b8dfa1c0c32f8369017a046c1da45398a7614e2176c5cf0b9a0bb436144798b9a30ac36141eb8c160bac5498cdd0b9e097423c86c308ee07ac36347358a0a2932382c5050aa91bbe5ed888a8d8f2a843f146a9939e1a5e5068af88ce7058404b8b288c97153431bca4b0ba117ae310841b0b39076e25d81db096d16de1288b2a8ac3183c51686c30b9914ce4f18434885325bc36e41378072024c2118a85019e188409b43ff8d86174a087c10f01b90f863098990879f0edc2db42558292192a112c4d313c102be21480ae8197214412a8817044a032c4b18259158a213c4c48855079e1ff42998848831713744cd40cb83160f84305885b0bae106c1ca885504aa214410b884900722134425834708d6190c535872b0ffa1984065809708010f86112895303150ec61f083ba872b135c47d418b908e089442783950762094c0c584d7016e318c30483fe8317215442783b104aa21241ca8225102e21440c5885b1096))))) (q (q (q (ReplayFast.packedGroup 6 0x2274436884310221a04447403b90c6294c452400d8032003400e864880331f6415780b90fe21f5400c805b00ba00f402f803b007e2a8c0c087ed00f21f0403d807f00fa1f741eb812b087e10243e2844f08821f4203ec1810fda02bc3fa82b100f21f0403e87850fd101f60c087ed015e1fd403c87c104ce01f2158c1810fda01e43e084c109ca139a157c2af0f7901f602d805d007a017c01d803f154606043f6807d098a0ac2273c07d0fd10ac64c487d081731f643ea801900b6017401e805f007600fc55181810fda01e43e080b90f7a0ac43fa80af0c021f7427384090fa212842ce42b181721ef40c087ed000a1fa43ea801900b6017401e805f007600fc55180790f8229ac4b487d0817306043f680050fd201e43e0826f084602e43fa807d0982166a05cc1810fda108c03c87c10c022cda03ec7d50032016c02e803d00be00ec01f8aa300fa01fc05c40198faa016c02e803d00be00ec01f8aa303021fb400c87f1000a1fa431887cd0a661fd42f387dd05621f9403c87c118ea1f443ec85d708d60d5c62b87bc8a6701e43e081810fda00643f880050fd218c43e6849184d6124200cc1810fda01e43e085330a6a1f343f4826b09ca17ac3ee85dd00321fd22f5c1810fda01e43e085330f9a14d43f484e504d617aa2b0c44b0c4d03ce3078561145a1534079459d8fba117454043d788ba1f62173c24f05510abe03c814f0f810aa6270839a829f269c0a7806a80f301e43f681818b0e10f43f84137855e2cea03cc1370fba1c6403c87f1026e1f743ec805b00ba00f402f803b007e2a8c00287e9015e1fd429b84c700fa01fc3e6863105ce1f5209bc7d908fe04dc3e8805b00ba00f402f803b007e2a8c03c87f1000a1fa40be82a903021ef2154c0390846033c5cd8a0683032fbc3ea413780f21fc400287e902fa04dc3ee81810fea18041eb85ff05521f321ebc0790fe206043fa83d7000a0a1c242c60111a10f5e03c87f103021fd4300805b00ba00f402f803b007e2a8c00287e9098e2bcc37e89b713da1f141b5c41f12a9060609b87dd00b6017401e805f007600fc55180790fe200143f484c70b7a14dc2f38af30df2248c1eb8acf0fb104de03c836b0fe101e602d805d007a017c01d803f154601e43f484c70faa04dc0c08425884a085a0c0c7e90fba1f6429a807d00f601fc21f845d090a140c0c541378faa01e43f4853500b6017401e805f007600fc55184c700f61f440c087dd026e14f43ec418180b6017401e805f007600fc551807d00fe02bc3fa853705ce1f6209bc59d0fa102e629b82e680f301e439f87cc80f305f417d8079046e091411c87bd0f8a298409b40798a6605f403c8c73184a0a3414982bb0f9202e43e282c90fea02bc30485d10b9e144c3c540b993762c340a0817500e6079c12a40798a66016c02e803d00be00ec01f8aa300fa01e434f869b0cfa248c05c84c1099a1f4420f89eb0fea17c405b81490f8a059c0c045f180b6017401e805f007600fc551817d0e2e1f9428a89a90f89145612985f0817319f432f805b00ba00f402f803b007e2a8c03e807900f62aec0c3814902c2059c3e2825311fa087404b808d01721452299c5f70bbe14ca318c5e90bfe14ca2cec7dd080a1f5228ac0930f790ca644c870d111502c60588329083624a426f8328885702c420d83290c42139428a859c816310ac058832901f22c62215c32919e210ac194851184d6137c1cd442b9156108c409886f024e22d420f88811122100c2888005113e29f446d8a19085514464558423102621bc09384d5116a107c440889108061444464462f8a0612aa2adc6130ab6184c17188f70aa2001a305c7b10ee218c2171c5cf0b9a0b8c36146078a9613f22fac88b0be622122f2c5cf195a15444c94591914217cc457456390c22b1441b45358be6176c299c7f5015e1f7228ac2670651141e212894089db13741318ad2894b01dc039838c8777131c395872d136e28cc53785070c910dae26e86170ecd0ca61dd832906d602c41ebc4dd037a14544cd436b8652137420f833b131212944e2871506d628841eb89a286530eec41684ed0a66204c44088ab112222d42668329158a230c5f7889e8a6713b440983bb11562204448840510de049c21e88c917fa22d4288c53d113d13b62768a0689ab13545fe44ed80720eec0678a850c46230c2118b9b0bae0eec45588811122101445a8a7d14e6181c35f44d5800a2b9a215c8ab11862b9c3a643c3824e091405e43bb862e230c1a2c41b07290c5e0358317068a055c25584af0b220fb451443458abe03e405843178836255418b8881116a20b42698329140e204a194c891081a224442280a1068e3182190c61711a1044608880dc862f13743b38621016203e40c542e989fa13fc1dc837885cf1a5c2b64255850a0ba41738006826b18843b740b181620adc058841b133a02c420d82171102230c45a84c511922ce443788bd105a0ed444840b1915604d458381bd117a230c4648505016106f6659898904c618a209ac8ab11860a1c45a8135037a20b44b48881112229f42628c4e837b22d445588c3050e131c4488a7d037a313c44041bd850e10ac1a988c3098e21bc0ff8c8704aa23aa09ac8b511220a1c4618813026a20b444f88ab17de1174440841f00a206f44558087068904d64b488811122) (q (ReplayFast.packedGroup 6 0x204420b87750702210c2bf80a1086607641a0808b000607aa0e9c15d009e2e6442189b310b1049604f815d095e10f42c3809f01fe2304459807f10fe074c0ae802d1176285c04186eb11c21944387858d046e26bc2c3887f11661fbc04b834710222adc52287f31086266418c40ff89b601f204fc43d0b0e01fc43f877507020db441580ff024a074c0d08a170582148c287873b11760fcc1b98371083a01ac40886870272092c38788b311c20324537809e82771484225813a8343025438a84af02be1cec02c813b87b20e7a092c3ed024a10f42c3833d066601fc01c882b10fe04ec40886870e1e1adc56e8c17116504ee20e83f70b0e20ac54b8b99043e2cb442189c710b20a3443686dd057a1c1c38988d70c8226c43228304824b10f42c3807f034221fa07fc587087a01fc43f81a10b1210f42c3836f067a0ccc03f887f1056230409283f7075a0e0409d8093012a1a1c07f83648277161c10e8b99165a087c11b885910da0a3436e827903fe1c3c38989490d6e190459a816d10860afc54b851f102219dc0178add027612d44ef436f8b1201fc14ac4e900f903fe38889750e1e1adc4a483ad118220ac43f8775011a024c04a803310222604017824b1176075c05f836f0a6203fc299851f111e1ab433b80a114ce159c09d4125824a0fdc14a436589d216ba14ac58900fe140c57e41258b0e10f4415807f10fe049445d83f7052a074c25789810a2e025410e82370dba2cb466b870e852b161c43f8589052a14642748cc8852b161c19e882b00b2025410e8b2d046e223c662840b08521bf2092c3f7024906862058a16824b161c21e807f10fe074c1c0837106e6230409281a11085074e205888e8343161c21e882b048201fc43f86dd0e1e23845c688b2824b161c460882b10fe1dd454b8811082e092c36e87090e1e194c51984f5198a15ac0e9824d043a163c04688590066068404f8a1680ff161c21e833b0c62140c319812508320abc26084a309b2138403f88c1116600b41b4882b102200d445d8a17081e1a1c3878197146623844218cc514062d0c19f8336824b18cc31885030b0e10f419d88a9024a0abc26084a309b21384016836911760a5460e8093043e011c1f94295905622cc460870f0e0e28cc4708923198a2e3446c85f91086058407e4125887a161c45486330c620cec1c084030842223c587864705ce0a54492863f006a140c19d86870e1e1c1c3888a330c7a25cc0928487067e0f041b284d9198a00b41b442958b0e20ac2c4824d14ee260438a88bb118213443438707124618f4213804d052a2d02323c5871022210c2bf82430ca21c442c6863f898201f231bc15d105518ce318843d0b1218cc31ac33b00d6055c256821f09b2011c56b841907e518ce2eb80950e2a17645d18ad7083201ac1f582e311ee055c4f786c319de001a318c33b05830fdc25742798582035413c816c8c4f066c0a3461d905a024440b460b833e068404f4381887a0e02294c529184d0e062c3889c80270e0400944b18a4212c22fec8a7111a117444d40df9126037c43045f18ade221a2dac00b100514ae203887088ab257c22a8931123214ac2da45eb847223722d5c81d0b56207c41188270ff229ac40d45b990ee221c44a88090142103450442d182ce0b422d5c8270bb620aa1ddc82b0bba2082115c0a1047e08aa00cc0190c15007600e8019077507ae00e801903d5027e00e8019013d14e600e80190a710a3e00e828e8687007400c83428247007400c81228b3b007400c85b882430074090414b803a052a1c2c019003a0e1206bc01d0032035a2a2c01d00321512040c01d010114d600e8ab2800700740014533803a0064467451f803a006432b40618032007403044e7803218d2272c0190c9d011600c8044897f006431944bd8032191a253c0a10d4d0ad643182b510bd101e42e81c91001100626b87150b5d0f0e266894c862f16044ed820c85e7059c41542b182261e2a0cec8fd161a0bcc0544181907220c42ff85f7107e0014421415b8bae17f40ce85ee8257098405cc093004728a4035401d803a1e92010c25f126a136c0ae82ad11dd007e47489de803b1e6400f80230f3a02e401087b902b60ac405784010f42198436c801d0bae180430487b50f5a10fc35f84c70f2a25a43c3401d8f3a007c011815b0562100436686930cb600843dc80af0f4202e4095801d0b2a100c0c08787098e13343d6879518521e0c1e18cb10f2106062cb82371936129a0adc7b1030202e4265878709921e5426187ad00421ee409586030a3e16cc331815b1261008605c879d0042007c011846b08021b2447084bf0f520c5c3d884c309921eb43ca83d78a1e1c2a18bc79d003e008c23584010d92238401084bf0f5202e407c818b0f2a2c64266878681731e74010801f004602e43d882b1164e1002158c46b08ba02c405787a0855f0cec03e41818b0e1ed2095c12b0f621304010802309ae13743d682af0f421d440c042af82561ec426b87ad09be1304010801f004602bc18b8537097a1bac328879d08d610020c0c795080a2a0a095c4c10173008400f80231652103c3c184070f42102c3ca840306760fdc03fc09307e612bc3f5873a80fb0fdc256407b898212a203cc1ab00d5017e30e873280bb2264002889a80b716ac447403f91a629a42df403d9152) (ReplayFast.packedGroup 6 0x8544de8337072e26fc1a88a5d063a01c44d0404f952e0db421e80030132013c1278be1013e025414680f11172306c4b2833d180d03c600188bf118a141400188bf10fa203c462889b1162012c446832d068e0d5c041837708b610bc3728b4118761c6c5d185a88133000c43e810d1162012c1b68829039e026425784ad117213a40d087150af215c42bb83f3043e03c424d84790806223422d8a15118d073e001887d152e203c017836d087a226c458804b06660cf45a1886b07da2234196821f17320d1c1798359051a215c45c86b30d6219a447a863d129a25442978433039e1402086c43d07d20fdc0868baf04f2116209fc083117102662578aaf0959006e0178167047e012c4bc8185013a026433d867911ea235c37489ed003613c409f8342860b256437f800a85e7000c462889b1162012c1a3840d076a2b741bb88bf0d622d0430788f5139a11e2178c347057a288c5d9880f029e20a20e3c10b12be071c4984295867a0fcc13cc39d0581097e2f680af171509061f2807c84432ae44454207879617ec4dc42058ffe21843b9885e81af035c21b419387ee12aa025c43d009505ae23d80071752174203fc16b1031012e26081930066012c001807e832713040c9814f055e000c025887d160a20a20c9c0030096064c03fc82900fe2c1443e419389820abc0258003101e00dc001804b10fa057442084c11162320c262823704be22fc435812f02762e6442b82bd144622320aac00310d622fc097813b1732215c420847f14f6196434e871b0c5e33ca09dc09511dd04be19e84b08097322c260813b083e012c4858984809704ec20d841f009604bc0c985f702a904be09d841f0096000c09780b103b226120f5c06709a61e4c4384067901a222c44c8067107d076620f86090326108c20d841f0982318c0ec88210ff2207440f8067102907660e98153038613344008a0100ce20ca0e1c809112a20ec033c43f00cd064e42e81c3103104be09d84230836107c201804b06da064c097885d03871334432412f8806107c20d8423032613040e9815308ca070c22986610e5604bc1c9852f01f213ea0e1c2531356146c3ad81c282a7054c43a41d390e2133444341c384a6146c04b846507f6198439583f515ca0aec0658b0d02ea079c14541939032208440d87f9103a049c41181918a7a207a0b5c85d09a621a209dc4c1055e04ea061c0c3006904ee09d8395130904ee03f813b1309057e43a882109a622920aac8751042054e26688a0827701fc31f833d098216542eb862313d602dc2cd82690276100404a842b00d629f40ab81470e2e2e6410f819b0726032c139828d0cc904ee2158a95080202545cc80cb14fa005c3dd872b0d1a19846028c11140a15ba03fc4c1055d012e2608003118a22cc025899d10561334157887e8097000c46288b3083e108c43f8037099a131441588c10047027c65240038b0e10f403f887f00061324459401b8da605aa001c381087a161c00188a900962044011884300fe21fc208801b04861634383863d19d6285a084c3ab07460d6a025c587087a008c4218093009608dc12086370439012e21e858700fe21fc00188a90822006c0844023803610f42c3807f10fe000c45484110702008c43681531182012c049804f0275012e43688a90822204449282490b1a1c444b9800b085e012a0a9c43d0b0e01fc001801b004621b443f88a90822027c09dc82b048e04262c687070c7a02ee43f88a908222c3c5e2409f89b600ce127839a8047093453b808b0066008a045c9a3168500ce2c38093011a21fc045809f133203f404b803302de01aa04fc58701262ada045c0570b0e024c408808d049a29dc38a895d001e052405d882a8037000c21e85890bae2b5c18985ef0036093407e8a77013e024c102810902ea055c0458152813f0934011401b8006162421e858700fe21fc45484110035022e02b895c8037210c2f78ad710fe223c58788b300420bcc4d64003887a161c03f85890006022c00d809f067a210c415887f111e04ec1558a4710222d7c459413b8e4a2e8c0798c78821b1cec1f587eb0581027e2c3843d011601fc2c4836d142e01ac1608157052a14840d088b317322cb4619401b8006162c21e858700fe21fc2c4809f0bb22e8c4cc80fd012e058450b801b1165027e2c4843d0b0e000c045882b0b1601fc1b6810d013e093453b8059067a04ea04fc5890b0e10f400185d70e4a11e42a7854d013d04362eb887f00ae014c0af8523152e2d0c4088725116600bc160833302aa06442c081c307e20fbc086419190fe0f041e9835d0d6218f40b88d050ba505c6178822082ab2044297887f111e305c092c3c30d722b7204fc6c303e1022e2eb843d0b12022c127839b09b617645d181711209022e2c4843d0b0e05742c5807f10fe0e04421808b029e204404f80ff067a0164036809510da087c5cc828d111e21640e98c7d057a1a2c2198ac8813f161c2c488c1174601b412f833d1836285c45d88b30142020c37387ee8117014c02b815d0bae01b40a78ba3006e136c38a820702aa064c4a3857c800710f42c3807f10fe027c092833d00da21b40a78811082e09242c687090e0e235c31e8a17087a161c036886d1022092403f803702ba074c046809500d6016409c800317c2093c0b78190800710f42c3807f10fe))) (q (ReplayFast.packedGroup 6 0x5840a2803f0576305460c83bf0e5a116c5198b11139e326201fcaa11295006e02784d70a29004e40888b310fe22ec4478c17113a10341bb80b1015e006c2978287158a126426b86090025006e40888b310fe223c5878b528027336c086400d8326013a001c33b164100060278193009e000c21e800d04be000411181c7006e32943fc8823035a206440d8827103a33a451186d9059202c4057881f07622082006c04f04c61c6400180010446071c21e836d131200dc652882b1042209c40d88230ff220741a38cfd148a02c4364860d146623840098959174d000e027873f0002071c21e804f09ae0d14157803700461fe4415882310322074410881b0bee049c20481908003088c0e3804f02fa0034000873f035a21941a28167040a218a000c00d038e10f4027804b0002204443688b3047e059c44780a116be08a443f868f083e23844f68bb114550006000800d02fa088c0e3804f000603e40c58cb68007000c0e3804f003622bc404888709da1c6443b88a1112a33ac21f8a191691006e0018001009e012c1b680130c4a183405880f909f614bc53e82d0802725fc13180f909fe01e45e4821d07de12ba001c1c7087a013c2eb8003002617cc2ed80b1015e2284403888519662d7c43a4003809e10f412f85d7038e012c40888b302ce25fc201841f182e1a144474001838e10f4027804b050e000400d8811116608fc0b389ed0dda1a4c001401b8bae004c2f985db052e02c405788a1100e08fc09f82bb0f19004e12f85d7001222bc659871910f62d7c2fa4001809e0a1c0e382230096004c4f686eb0ca200040c986ee8003012c0278287002627b4376869302ce071c21e8001102208fc001c2290142223a000c04b009e0a1c00989ed136e1bf400681c700021ffc405871903262742000c04b050e27b44db86fd15d21bb43498167047e237411481010006219c2828be50ad207dc1d180610ce20002001c16700960a1c4f686ed0d2608fc11480a100061414444400380960a1c4f686ed0d2608fc46e8167045204044db86fd15d215a42b583a303ee018433880010e32064c611400182ce012c4f686ed0d2608fc11480a100060004372865309ea007c00d819310e1007e09e80108027013c143800d038e10f402588b310ca22b445788090a0a1c640c988a110ee0f2c017841313721bf4393866106b60d74084832f00261aac35786bd065633ac0e6400d838e10f4027804b05f6007c01f825f050e003445988ad115e202428289cf0df21c0c4918973036e246c05841b7915e02bc44a819311422b0c43b400d809610f400f803f009e0bec12f8287038e088c3c7816713da1bac37686510d2623744b382c7058a02c405781930dde27b44db86fd0dda1a0c0b382230f1e07fc4ef89cf11d615b41c181b707460034109830d10fd084e4db86fd0dda19045f2835f1015064e26e82ae821b182447683dd076626d201fc04f09ae0abc1a281930802148404a810d007e073e12089f8821b0fdc5cc403f809e02c416482fb09aa05f421e8223038e0bfc00f878f0196089c149868b0d1e1a3433488e10e5609dc5d384f1007d007e027801f01f2135c0c9401f809e0bec21e825f038e088c3c7804b06da03e427d818b09fe14bc08688111166230443f816713da00bc00f410d83360bec0be822300f2032c08681ff05261dda0e3c04f034b09a405c41a38812114a0d0c7a705ed055627286f50a1904fe1098b8c827721cc22e887481ff0adc07f88f8821b22bc41f88270d2a310a07fc61901b2071a061c33b1312137459083f300ca030a078cbdf1109026605780f70c0200140b5855712f501f629b86a8809f000c086804f108201f404c887d1162012c035888d068e03c4414814f101e0cb40508a4516521b240b088e1028e2534297813b012a0fb416080ff130204fc45f413b908222c41a3814f101e2914366869302ae087410f8bcb046e068c13f8a23034a2fe436185d481e322c4446834700d6055c4208b5f0dd2203c3768093083a02e4349821f052a098415081a28133000c458804b06761064032888d055e0fcc160882909b2024c04a8167101e260411f80a10efa1b7a03ec3f70006013c42088b100fa0cec19e887d0132024c10e8b2d173208dc435885705e2223204cc07d00060cec43e833d0666229c0278841087a22c4025880f0f122234050834716be1efc41483cb117e136c00188a7118a157c09d8b2d0bde055203ec003087a231453d804f021a226c00188a7108222c4025807d058222342fe8099012602544078715130233ac45f8b7d11721b24270853111c2307a04cc0030bfa2234160804b07e6087c201828d013221f421689ad029e059c41440998806140c44688c50c6a10842d4898f101d013e0868003087a2314458804f114e29ec1fb8a97101e026416085fd0efe140c07883f3043a087c216824d051a18d4563886a81e30b04281877f000617f4446880f114e012c04a83e70e2a260445f87c7117214c41ab8a1310fa0cfc173803506c60f043024099952e203c4628a7b114e226c458833b067a21f43c48b4310d617bc093844f1119013e1fb810d087a000c458804b152e013c19d82e7083220a401a82af07e601ac16084d9012a140c4c088bf117214c404c8b3b10d62e8c2aa86fd0df626dc32984b909ea058431340998832) (q (ReplayFast.packedGroup 6 0x21d41dd8b5f14d104d605e80bf0b3e302205fc0bd196202fc05e84d70be902fe2eb845b0ba202f400d845d08b600942eb82e114d22e1c2488cb30e7e25fc0c8882110ea0a1c0af840316be04da05ec5870bf902de47189b9103502362c4877f0126100c4658933034e161c5ce40838c1a02bc49e82dd05621a92018cc510cb100ae137876c803700ac00d88610c4a224c30c889d0c1a188c0de8ada80370804645802b006202c43048899112a02bc44981a5100a104c093881f005e0914041883711061eac35d865b00d602fc046801a81072d7c44140818a5e2d2a018c1a51916207c018889d0056175c3ae8805048a020c310889903fe22542638537017a0b2c2e085bf016e252433e86a10dfa0d7c636856d15d2142425f8080816f2014645881f00560bec01a808301be21cc01786211132225429b85d7017a170415d8245016e131c63b89de81bf137420f8002817b00ac2eb82fb0062322c40f8805048a020c3108899016e225429b84c703fe22743ae872b0e5a1cc433e89b7146619040b18c6d15d20d7c28484e50cea00ac31088990022094c1d4898710e502de41b8cf71385020e40282fb005600c42de862909ae224c0938c8b103e091444e8083106e037c4414083912a207c2de858904a602dc4d5851b080628044418a7d012e00bc1a380bd0ef2197202ec15d09be099c0ca819903c6240c4dd817a80630bec01585d70c2e224c028890f11060fd439589b70062137c133815d00ba0ce449a405d89be05742d688971106162402e887301062252018c02b0bae0bec028890f0c2e224c44183f50e621904065858900ba207c0a8880518ce21cc365858915b20172015c02b006202c40fd8135193a07da09ac895040e20140fd803100562274109889909ae165c133881f1106037c5af813510e5084e01880b10056218444e85df112a07ec103880504760b2429b85c10e561a3446e8212840f2ad462b81fb0446281a0fbc861103e08e42c4805d0bd207dc02880ca83f7225401880b1110620dc64d881f0b1207ec44e805d196621cc269802b10c217a41a38537040e032c48786cb120e224c1908896840f07ec031889c83f720dc3c080311966255456d841b112500c6441802b10c200c4002889d03f608540578893040e201463281a1106d08560658bf30c961732103c03109ae081621189ea806302bc449802b10c200c440281fb0ba2225415d88991106081441b82070427327440f4207847605441ba869a840b2254018880503f6174415d8899015e224c01588611936207c0a8869f0e4e1eac100c19310e500c60188897112a0a1c44c80af112600ac4308c57156a207c439808f0dfa26dc041888283f7225422d81fb0402135c4f58837196621cc1028c97103d0816441840302ce13344d64201906e00c444a80af112600ac4308899050e1e3415d8c9d103e08e4263837513fe1a6c4398151146907f617585cf077a31c42928117022616ea0fdc1a11936207c0158861113207fc44a84c7015e224c2ff8031050e220c62f836b10e500c6057802b01f200c407281fb0f16172c08b894a81cb33743a480e4806320dc44180af112600ac43088d1113a17dc44a80310e9217342e888990aa205ac17780cb05263194070880518ae207a018c0f9112a220c057889300562184468889d0bee116c0fd852f0a9622646598873080a13141a383cb18be14740ff81fd0daa1ac41e2803083f7173c1e784fa8057080440f81fb015e224c6598873112a1334102802b01f2220c2028347037220dc0b382070c7613ec1db847a840f116c29789f4837302bc17085e480572254659887303f602bc44982fb112e00ac41b856303ca06e2102c895196621cc0fd80af11260bec0128897005620dc2b189d30373226444e85f30a0a282c441402b912e32cc4398201103e225426681fb015e224c0b38cb10e7e00ac0dc8899113a2d5c25c41fb83f61cfc44c41fb912a080440f8cb310e60364402897f0e32100c449888314fa0d1c4ab87aa83ef0b3c4e141e5815e0014170878c839f0f2c0e740e58b0a173407285d0839f32fc50241cd80e601bc23d41c78a6e082a036c467067a01b20dbc66b0d89068e26c82ae834318243c04191900a1174403418d8a0a17cc1034137826e22ba09ec5b1129904de4508895115a164421f845d024b1414103410990662004438887518ca2172080c8b3114220244118b4710c903ee0028253026e1864085818d03c9013e30c80d88097068c22984051001004e2508b48801b1774232867f1a0626b2000c0010026071c0068037009e329440a883310761fec0258837106a0d1c20680fb107a0ddc0588101015e20fc5f788388203135c0e740fb801a00040098833038e1fec0278835081a20ec1a38037194a2054025836d01f213ec160852f06660492009c04f06da01ac00980f916ba2f2425783ed003503960d0855102e1006e1298a288027013c035800d038e10f402580131916006c143825302ae28a410c809507ce0fb42cc84af0eb2175c28189bd072e0404084891d06360c3c0588a7d02c2252c2d58a7117e22c444c580a904ea298c396872f01f61d9443b88a103f628cc4b980e50a69042612982b90c52253c1758145007d040602782530b32175c04a8287001a0d3c0e3843d00960db40578b3901620e6415c85ab162a) (ReplayFast.packedGroup 6 0x4d205ec86317fa2b92043c1fd19b9016e15b802a808b20f43fd883306ae20ea01ec3cd008a1b02019c41f14a100ae015808700b6256c01e88b3182e00cc43f88c9068a230412f87d680b7223c01e887f00b610340d2881080b700ac464805b010e02f42eb87810bd902f601e88b3182e00cc015888f10fe0fe436488e1017a2cc426084d71456253205ec033007a00ac1a28ab6809319844a840338056006c04380bd124a1d04408888f007a21fc4548405009221b4464803304a626ac415851b048a00bc04b849c817b012405e825d108502f6015808717fa22a443688c9111e00f443f82c90cfe22ca043c03d005622cc38c8049010e2b145298623108620ac2cb826d09f1021e0e888c0809300f401584d715ee230201ec41f010e319c015803d083e13742838b61037900f601584250e8100ae057802b017a012405f86090c1a2304633803c817b10ec20f80c2809300ac02480bd083e110401a8002817f02f4488802a817b137401540a783720092044c14102e9010e37d865300021eda020c2eb0ca900ae0158c970082010c01586091166165c655826d0b25010e4158041015e22a443f888f080a2c3c01588b3178a133436488e100860bfc6388caf0219010e102802a8083135c015c1a510222304015882b10fe02bc454801b11662fbc447402b911e02bc58788a910fe137c0158811082612445e286610db2327405788a90036175c30483b1118100fe03782ef1639001e003873f14fa001c5d88cb1083e1304008c01103c608042828287017a000427986f10ca626dc37d80f10ad206546074011800e116c0128a7c800f006c008843f0b3e1d1400386fd0d3e0ad464581f9017e29f4304820103fe02f422d81a5007e06442d28193048a0c0c0af82bb14be273a01fcc8b03f20ad42cf80110e8a06940c88245003610fc3b0846908da111422180070d3e02fc53e8609040207fc05e85050a16169c0f184bd0606018415d82c5057e29a40658079007d004600386d9056a02fc53e8609040200440ca821280230ad405e80070e3e006c37e86d10d3e322c0fc80bf14fa182410081ff0ec2221400881930276057c00081a508720644068824506be103402085a919e6273c14680cb045a0a1a020c01b08d211b4003869f056a322c0fc80bf14fa182410081ff017a142c2d184e7097a0c0c185866700c207740fd82bf011204f2008c509032604ec1e38224800f02fc53e86090402322c0fc801b056a116c346800708ba11b43b081fb002214e429785d5057601041498299053603a406584bf14d21f7c1be822b19120642020c0bf14fa182410082b5191607e400d81d908b6004429785d5057604a407c84fb06da001c234846d03f614ec030866d09fa14e422e8761017a0104053804301a61a7409181a50321034e335843901a60392053c04103fe12fc053850919b101060ff80410a163364053412994fa0764645845b01f2004429784fd0336175415d801b000e11a423680bf0c1208040fd853b00c219b429c845d0ec20ad40fc81ff017a10c42218445097e0a64053869d0cd209ec072c0790195029e1818307048a04a2008ca7d017e18241008c8b03f2081c00d800708ba26dc0c98bde800f001c05f8a7d0c12080464582211256221c297801b110a117c231859f0e8a26dc33e82b503f207fc05e80a7053203a417e8a6902ce05a41628183002219bc29940a783fe08543b580e4800f076453e82210aa6154400380bf0c12080464588870b8e167c3a288850d1a07e415a80bd0bd629a405380e91006085454f4221817e29f43048201056a322c0fc859f0e8a116c2ea82bb110a08540a880e4842b1a8c4b98213832606942da887083b302fc53e860903b2080611088a483b3006c0ec843f085e02f415a80bf14fa182464581f9050e078c2828200840f131c0fd420189e6064c329815f0df6273a0ecc1e30a0a0ad464581f903fe02fc53e8609050e02f400084f30de6194c0c981a50e421bec2d48be501d207ac0af418981d6043a0b5c0f9095503a614682930312032c175896b01d2252a05fc16b017e0ad405e845b040207e41038a6914fa05ec0658c2d0b2a07640fd80cb05261d7c0f983e30b05076653482b514fa07e42c480bd03f614bc0b38a370d1e23840ec84b8840f02fc6314201945e05ae05f816b139207e20b5c1fb056a05ac0658293017e02f42cf890918c629a40708cc083f722840ca888683f320840ca881c83ef0004610416b817e0ad422d8a7d0ba2173466e82bb05de29a40b5855103c607dc44288a10b2e165411b841f084621d4511819083ef006c1108195087e221c2ca8cb3134a0c1443841e3914622240cac45d003502fe05f8a7c81cb069440140bf89ae0ad405f8195003610fc22e845b0442137c07241998f9633ca072c0cb0982167c40e81f901ca0b7c39a8888832b006c22e845b110e17442e68cdd05de14bc41a816b0a9a08840ca84dd10e1065626089ff09be20720bdc5d10b9a0bbc2a6816a826f000419341359142229441086e3172502fe53e88a1110a116c26b88a50002064c0d284df10ea0644410832716be228c0728a68817b167c05e80bf056a0a9c2fb888509ae32d42fb85d7139224246318821164a06045af8193027502fe05e859f017e2c1c05885dd026a22142eb88a1054a124c529891f100e)))) (q (q (ReplayFast.packedGroup 6 0x22142fa888b066a020e0a386d6806300c421e802a80a3088c4518cd1027d00c60578885003610fc0be803f0196088c444887103a6281c4018031082601540284067823e027416680d504521a3432640558a620632028c85f0e7e222a020c85f056a219c43288690ffe0d5c42e403f8082069401f40418096014201fc03f00aa1ffc028841b10ca217c020804510322d7c10b885c80ab1c64028c03f0082011402880670bae015442f886509aa28bc1f18a07103221745af87fe80ab019c02880050056001c02a8041008a020c4cb890b0162100c26084e30bba2fa444288a1151e201c253887480cf014439f803f10c6219442f8051000a00ac003801b0186019c42e410d828e1b12061c005005600fc431886500aa219c1f180b1016f14fc03f4051807e015402080b7018621a415a886710ca218c028802b0a0a324c4b48c7f017e006a061c051016e29b40ae802b000e030c058826317d2262402a8287008201142d585b9130a0b4207ac143035d030e02a860d018502de02a85d7016e014458380c385b61e3201fc2fb007e02dc01f82fb018613540208045000a00ac2fb8cb5110a0f8c64b8a070fce21d2061c0af00b6177c05840bf828e1b92033c1470d8a236a01fc06705f61624061819107c627e421180370046182426b8bf3015e05ec1f18055021a1e2c2e58125007e144c53a815705462572033c04100ce328c0328ca680cf1624061819100360bec05780510056015402080bf034a037c03340c3821e069406180f192d2037a061c2fb0082011416481730e5601540d289b7006e32940618287130a05dc0788c0d000e072420280f48187010417d8045034a00dc652834503920bec0208045059205cc39589b700aa0d145f681a50036030c0d5c1c3110d030e4db8345008201545f681a50cc216f402281ab11b6313406141c98a5621d20d5c9b70cc213340888bec82ef106c4db868d008201141648055034a267410b85b90bd61852061c2fb008201140d281250186329406f8c0d01e20724203894d101105ce020805518320e4c1a28006824b025420040f58cc2114a05bc05104bd01fe23081471511019e21f8055050e0104022800700fe019c05b850501ea222205bc067028e1b1437d811103d602da03fc07f10ba219c43487ff08260492088c7f919d62072043c48109060f2c473405580aa01ac52c8beb01d6260402a806b02ee296202ac0870506044402a80f905d1021e03585e100f30a8428b8176808301e4175808700d601040d589e515a2252a043c06b00f2021c17581cb046a05cc53285bb01d6031c06e41cb80f20bac09d8b0c837b290c08b85468277051409d8a6480f301e4087c051005501e60878078828f19ac074c43f011d01e6074806b00f2055c38b40e98b3e03a40588b9f0036051c0de8629193626140e781cb115e22b41bf8876839702c400d8985039e118421f859f0c522a145cf8bf10e5e25cc0e58289116d072e2cf8629150a167c0588b9f003626140e7846117e21cac4db89c10e5a28cc2d58b910e0a072a0e7c59f173e229443188a311422084282807d1109051e26b825315a503a62cf841b09660e544b1825b130a097c00d80b104a6069403c828700d6055c10c81770a062c5407485ab02c211ac58886a9193103a644581a504a601ac59f8887111205145668ad1015101e607c807900d603a40a340d381a601d20e5cb09111506e60658856832302c4463418b8c3a20620c4c50f09fa1c2c27d838b037502061088a9f05760a3c24380810165060e2a5876283030f24575417981d6037201fc113007d05de1508169867a0b0205cc2510171006e00d843d1139057e12a813b83120a2a09ac0010c7104a61ed84d90af5043e16b893916d6043c46a4123826210742b082ab148d006e00d8587113503a627f84fd0f4e0ee4296409986662b72031c1cb013101160748845087a210c02280630bba1c6441c4045834a011421e80df10661fec41a840d1076210c091883f09ae0d1448588391062049c29e801a8247069402280e901be20cc3fd8835081a211441d8cfb0035037e01a80de81d306940228035015e03a441984dd083e0cec1f1836681d310f442180af107220dc21f883b106a29a446d86c50cd6023e0008434808b011441c804b88362672022c47f009603a4534808f008a210a074c969034a1fec41a840908fe29a4418812700c620ec41980e9000a073c41f40e98096210c047c43f0035012e0d287fb009620c4093806308fe29a441a840909061b64330896908a5012e047884308fe06943fd826b14a600cc41f8a69106a20cc02585f314320cd2047c1a50ff620d4204847f14d2001441f883b008a20c4031812712d2073c4194045906a001441f81a504d6186439980330089018e418818100b602bc2ef884480530b945eb400b90ca22bc05788a1034a2024014860100c62344659828710ee03a400586d90db61a34519808f1046326c2f840e98c0210ec29485b2805302bc4508895116610fc05788a1116600a42048886805302bc45081270052001c2414029915e1b6436b86db0cfa1c9c3298a33005222b4143850501cb00042794029815e228407c818b163221dc41183cb0051034e486870c81a305dc0bc81ed03de1952061c035138a1f3a043c609010d02fe45088a51042131c45182870a0a) (q (ReplayFast.packedGroup 6 0x1401f80cb081a0d1c01880b1001a0aec1678045045e025c1fe86610e5600ec0158007003a002c38c8b07016200145128033114900ee005871901f60562019c0b1003a002c38c800500562c1c67e8bf100da209a018c005081a002c38c80230056001c4a886c5003619ac074800b0e321244410402381fe002a006c005081a0074005871900462294006803114d6006a018c5bd003a002c38c80050bae2c1c4e584510035008e2de801d00161c640028195140a19fc33085d7160e272c39585c4803b1cfc005400d914200141a9800b05f6054c262803b104100160c98871001600140c9871910e90016005801d04b22624005801d032a11fc01f80cb0eaa008c00281c10c32013c53f8921050e21ec00d800d1002130443b81e5142602c41a583490bce31bc50487290c1604d2011c00b003a11fc56280230c1a0b84053878c804700ac005801d158a21ec2f98c8b130a206c43b8755016214dc39e872b0e521cb44db866b146632140b1818115d2006c0ca803f019610fc06b401d803a319c555401d808a007406f8045003a206c0068801014208fc00d804d0d9a1a4c114816710ed0076005826b0066003440080a10036002c529826b006621ec01f80cb009a1984395801d0162179c496401d8922002a006c40500b5002e005826915da002c02580cf029e00e2005c00b032600dc011800b04ce064c01b84df13560172005c193003a10f4015800b008200340d58864801b012c00e8193087a00ac0058045001a006c21f8007009200c2020c5f7196d002e00581a1001b00340c9843d0056002c058804b09aa00fc00380631775002e020800b01620034025803f115e2f8c58f400b8016010621e802b003a006c21f819304be0104434800910f6049c2098456808310f4015801d087e064c006804b00a20104438881d010a200a028c43d0056007421f825f0326065402882f900b71024400400d834a03c4006404980921b440474049808a007401f80cb0d1a19842f8811119d628dc3ff400d887a012c00684d5013a097a006c049034a003404e8c9d0056007400d843f0096001c01f80cb0016016c4aa80450212330417c803080170074432800b115d016e201801d087e014442f8871134a222c042881c80a3007421f804b000e014443d880110ba206c0e2808715de016a028c01d087e0be429e8869024e0022006c049193a02c4015804b000e00fc06581a5003a0144006810112aa283c00d8403015d01262eb8049009618a40d2803700460036015804b000e02c401f80cb034a007408080510036018c048818b10be1ffc42e84cd08120032031c02b003a006c058803f0196012c003810100c602bc2018448815f1cc4320872f12e61cac330843f0a4e236c4c18801053e2172028c0b1007e09cc0d6805080c702c401f804b046e099c1298273000e01463d980628093175c01581a5003a012c01f80cb00361824024826704a604246608115000e0ec420283610db101261fb821d0432025401f8b89057226f40df82e8803b012405e85d704be00fc00e8253008a012c02488a5015e218c6458821048a22844688050817b00fc065801d04a601140258c8b1042218c02488a5015e09142c480bd0322228402880e10526121401540bd803a094c022804b191620844318049114a02bc12288a1169e040a024c04b000a00ac00e80af015a00fc442800700921cac05e83e310ea094c2068118817b012c01f80cb017a02c2024c04b015e00fc00e80ad110a1a341298b2e803b030c058804b110a00fc0658863058613540578c8b104209143b088a100922294553896d03fe131c395872d0e6226dc519864118da15b4181830901c606d41c48293023a05542a4801c8093012c45080c30162221426a8863007e032c00284d70056166c003840315ca1a64395804910e9030e02588851916208405780ad10c622844c4887502a600bc5af8347008a068445280c302c20672061c245133d02be0258067834a201a005c55f0bfe002a02dc1ff007e032c2c481510ed60aec161828d05262c340c889bb005602240f7834c8097016c2cf804b068a097a025c3450095018e01f80cb008a089c5458ab117a1012e0258067007e032c05780b100c60b0c21280d50186002443d840d1612034c00d40d5834a016c2cf80af0b5602c2061c1a5015e02c401f80cb00b60a4c16181ff003601d439886410606091440081c71011019e01f80cb015e005c0584063884a02bc058885d10d2006c42f81c710c900c6012881d092200941118031103a00fc07c84df02d612a45e4838d076e0c8a018c02510e2207464b80af110a2224111803f01960a1c44584c5079600c442f85ff00c600ac3a285050331018e01f860100c500c6248881c804b02bc111817d006200940338b87000e200c015823f000a03dc15d811a80cf009401880af02fa088c01f80cb10be001c15e82390056001408d40258062116c057803f019600943a48201110a217c00385ff01c2030c015403182fa02bc111803f019600c4033809d110a217c44585ff01c20454061c28d0c02244a04ec0af0c12152c0c44067806213ac0b3817d007e032c00d80af04460bec0e0860d170e00ac40188710e8a22140e9823f005e019c04e855f0a9618ec2e78a3905760e8449f868f129223840c381850366052c0eb84b8813b) (ReplayFast.packedGroup 6 0x1cc03d85030c1e1b0c2a683ff0af604a426d831700ae0d3c1bd83be80cf01ec028850300ce123c246844d0e76068c01480c104061b0a060c02508b611f402681910076005c002855d14b615ec39584c1056502b604484ae80cf01ec0188051003611340d180ad01720094014807701820644026846b0b7e1cac33080668183183c0b885d0815b14bc002819102e2183c2e9407b80f600c41fb8b3a80f7140c0b482aa80cf2dd400b40318076140c02880ad01961bdc018803f00f600a403381b90526003c01c82bd002e01140608069099a059c34588e50cd213ba033c017007e00a401c800f008a0304266816701e6005c01c819100ce001447240ad80a202b40618961006102b603d8051007202b40918022815b0094014801716be02b203dc03900a200ec28181a3002e030c01980310a6211342d9861f00f600fa028c0510197030c063407b867600cc00b8489095e01ec02281490fb5003600d8041004a00340db88da80a3005c0288191003601042818a3f006210fc01280830082023c368866111b61c2c01440498436087c0ae8048815b00840224051815a00ec028801a816f059c6254051802e014401880b7008102b60d38ce3015a031e21e8030815b16840618503015a008c38580290082053c0228017000a133406540ad807602b406340cb96da0092063c03f0082049c042808309061b544918a5b002d02b6056804a818b02e403b40c38076141401940c1919a00e411c8044817b15ac1c4856c81770934560407d898e01f203fc5dd00fd02ae08e80aa8163131428285f30a620f2c021856880fb17a403e40af80c63312055c46d020902a6031827c814f183c49740a588320cda04ec4150061024613282a8803f06c400f4087973a00c2002c005150d0216002815a810700142fe4019800a006203bc005065901be00286de80d300146174067800a2fe2031c0051745017e00285d880bb0014189405b800a03b202ac00513ad014600285e2809f001456b404d800a1c92025c0050efd01260028270808b00144144041800a229a01fc00510d500ee00288b8807300144204033800a22fa018c005118900ae002862c8053001443e4025800a2232011c005101d007600284e8802f00144584011800a0e9c4208cdf10d5002e2a580110c1e0b8c008860f0a96143c00581bb07a613ec1ec8378802300442a580158a1e2e040354011802a152c00886110b9900462a5850f09f6002c0118077095e0e3400e84d90716136c2608017002a004404681bb014a175c34387070c7a161c05d40238a96143c27d800b003a13641c5801709b6004404681e9025a2ee40c1858705e90076287801c802f152c28784fb0016005c26c801d8956129456f40178a96143c27d800b071607842a5850f09f60e2c00a800b09b600e400b8bd70c22111c5dc80290622160403b8315095e02ac06683ef0189005e26d854b0a1e13ec1c58011001606ec301858718f22a5c0968076802b152c28784fb00160edc0e6838d186100461eb854b0a1e13ec1c58011000a21f4453836d111a17f44588a05036e0032008c00b0a1e152c301805f03750036002801b0bfa231453d84348017143c303400385d6000c11a800d14ca2c4c0f381750006002a006c2eb000608d4006814503ce0a0458e400d801a0bac14580c700210036175828b01d6000c38a800b01e60bac11a800d02ea07bc0e68546801b0bac14582350282004408980150955002e175824f045d000e035800301e606f4175813b0019000e175813b129e002c00b854719ba000c04b8587000a006c44685fd114e04341fd4003800a100c3bf8b5b04ae030400185750c59005e175813b002e253a005c2eb001601ac0088145046a0036006894e802f09443cf4011850a05e4145400d84a202a2005c2eb00e201bc005811702be151c0f880f5148615cc2ba84aa80170bac11a800b0a8e286c08981450515002e175823500de01c40348141028a1564145811301b6005447740098c1e126a003ca1700d601340b78230800b006c003888700161c644508005003a22bc00480310056164421f808316910026003800b0e3207ea003c01d00161c6401f80cb0062002400385bd160e005a003c009003a00141a9800d006200ac266800b0e3216240c8860d176200942018045000e222c4428745014e01544444009800a0034018802b0012133400587190b1210340038011032218345af8951008a1b2407e82e111c205844fd84b88023002c38c801d000a0034018802b000e0d1c004840d005e13342de8b070ef21ac41ac833300221cac5f880f905810046002801d006200ac0118cfd068e002420680108063002c30c84548047002c38c801d154e22942de8005001a1334580800716ed004633083288013002400880b1034a002c30c80330046006a004c01d000a0044058800900161c640d28807005633f4401400d8076006c0068011006202c400e800900161c6400280230bae2894202806680470044058801d0012002c38c800501b225fc40384030bce33ea008c005003a0024262800b0e320d4c00d8b871762008c40389a5005600442f9843f05f10036006803b8016144440e4033803a002c38c800506a600fc06581c102b2042c01d84c103e601144458885059e0f2c2f38bb68063002c38c8a7c801b02b4005871904c6))) (q (q (ReplayFast.packedGroup 6 0xf607e8a7701161c5419e80ac800f001c049805d0079024e02e80070256161c02b4081889610641ea80a500e301ac4df8157063a2cea036c0710dc90176003814f00da161c02e406d800e08dc065405d81fe090c07d405781ca092c07d405185da08f407f403d8b0e0bb412380e4801303a420785b701f5001e2c380f7000e0504075805701f603a4207803d001203e4261805d00c60c7c064870f01421adc47080ff021e03ec028807b0132039202ec0f7028203ac074840f01f2130c02e80ff16be291407286c911c201b4087405d81fa19cc4cc40078b0e015c074803d0012001c07d805d05da03e407b84c3081e018c2c6870f11c228cc20c80650676039401a807b027604a452b80b280f700b4160405d8c2603ec20780f901ee130c20c804701fe0284032833b01ca00d405b81670d1e1a4459488e10ca20cfc66383fb06c614bc22d83d10236174a02bc0090b0e03e407b84c30256018c074803701d6102c2c6870711ae053c05c811c80a704c4130861305c202ec1f0405180d6093c0604047806e184c4cc80530116112c1ea84190f3e1252003c587008e00f400480e301f60274028813305da03dc07c84c3009e163438986410e2225cc383863d0e1e28cc078801b00ae03e400d805d01ca093c003405d82060202028c0f701f2130c027858d0e0e18f4078801b00a2015e07f8ceb01d10146078801b1332025c5c280e8808f0024027801b0b0e03dc07c80f1098600dc0758411013e163201bc33b012610841f9806b0582011c30d4009807a161c071805d006e014407280a90346047c07d80eb005e105c07b84cb08fe0bb400581010abe006c074814100ae14bc2a1854100121ac41c280ab0d9a1d4a004c0e901ee050407d80eb082e132c00588f50c7a12ec08a87ef02c2116c04b823502e20d3c1e983bf00f6033c00440a98b0e014402e81a30172047a028c0370b0e017417680f7007a053c07d805101fe050c0d180eb144603a201bc587006e0394078805d010a03dc00d81a301d6104436e809f8e0e18f446d80e8806f161c078805d010a0bb407b814f01f604cc04e815d09b602a4075803709920c7c383871311ae190404f81430e960412054c0fb05da038c00d82e701fe1b3c074405d8b0e03dc01e805d014e03fc09180fb004203940d180a381d62d7c074405d8b0e03dc01e80f100ba008407280eb0822132400d80a301fe059c24f80e8814703f44cc8161012e03a40a08b2880bb03c407b801b025603ec01080e501de03fc3cd80e880a3183c06d8050807b0174026858701ee038c0768109014604fc07c80a909861d3c395872d0e6226dc4b78a330c82331c25b815b01f2130c176810301ca02bc059816d03fe05940da83a506aa0a44090803c8147161c07b80a30992068c07540a38b0e042c07f80ed00ba042407180f7009a052408b81011492028c0fb872b01ca140c4b7814f091205620a4c10b0b0e017401689170e16047a085c58701da017408480e301ee013404f80e50996042c080890703460502085c0f7013e0394265855f005a1c2c07480eb0282031433f86dd08e61c3c38380b90d6e238449180fb03b605242ce405d8b0e03dc02e80f9098604fc02f80ed01c6055407f810b154a25c4395816712de03940adc065029e0566075831f01f505562c380ed0036017402f80f701f2130c05c80fb01d2190c20785c8810f03c423085bf0e5625bc043858c80bb161c01080e501ee01740d18123029603a407580fb16be03fa02ec5870042039400d80ed01c603dc02e80f108c2055407f856513d21eba0aac58701da006c078846100ba03dc01080e50996021c077858d13b204520a9c24d14ee022c0a8c33d0a2e0b020a5c24d14ee1c540b4808a81df093453b87150e15014e1268053055a03bc635820e829311d416985c2828b019407540618a8a018416a85c0801b10f40064143887a2f0a04ec43d0139000e21e8002828310f460b413f887a28aa09dc43d06d104ce21e8924825b10f44ad4129887a125a043c43d010d049621e8b58815f10f4057411f887a31e208ec43d17ed046e21e8c38815310f40544063887a018a08cc43d0d0d045e21e8aa880bf10f402f405d887a017208ac43d1789044621e8b96821f10f45d6410b887a2efa084c43d1779013e21e804e809b10f40264105887a28c2081c43d0ee9040621e88ba81ff10f4421402b887a00aa07dc43d102103e621e88c081ef10f445940f1887a22a2076c43d119103ae21e887e81d310f444740e5887a20aa071c43d10b10386266845081bf134456a403180620c0401d40db88ee1b0c0b8862a817b323400b403d817a00f42b640d9857e2bea06bc03b006207da06ac24f0195033e1c8837a819701ac0a780c182de2cfa03dc38f06f5004e21f801280e7131c261804480e3194c07240318062032a004c60f00e201cc1e9854d001216042bd813309b6014c1064057848a00bc266834707862d4c37586ed136e11b423489150d0616740cf81d503ea05940ef40518ba211e42a681708063140c03d805700a200c403380c10322001400b83f70956136426d8029008a006c066c02515f2279c1e140c18bae16cc02640678c1e0ebc66d817107bd015e028844d00ae01ec02681910062005c00281a3003600a40128af908d61cac33080c512a1015e028806707a6) (ReplayFast.packedGroup 6 0xc005815d029e008c00880650052009400781b900f2012410c8095070e05444c08059031e0534035400f800e005c005803f00062f6401c400d8132016a001c013001a000c03c805c801b00040038009000a002c01f81b90526006c00b800f00521314031806b01aa04e40ab8025008a02e400e8347004601dc25584ad048a00bc281833315ba1acc35886bb0e3618f43208cf312020ff406c809b0019004e00381910002001c002800f0052002c0318017004a02e400d807719f5003e0008005000e004c005803f00c6005c173803706760114039802303fe091400780190832005401d8043006100660008009000e006c01f8041005610fc09380190372020400140198002001c004803f00c60a4c0bf8cf28027001400380170322002c01f806500360114009807d0049004e19d800f8a060b02005c007002e003c01d800b0026001c0028009005204dc01240138002001c0028009007200ec29880c300ca0114039806d13d9002e0048001000a001c007803b0016005c126899905c203f404b8013005202c4020861300a6008c00c801d135605d40f785d308b61ad40124019849a0b844cc8b7f004d004e000800b008e001400380010012005c00582e700e603f40b0800f0036010404180bf00dd003e003800b0036005c0a98025001e00a42ad8007000200240028041009e004a007c0070072006c0038009004a006401b80410106008c025810d13a9002e0008007000a006c0058029002e064429b805f04160092005c001000e00140048017032214dc00780390016030c01d8065008a01cc0368a9c8017002c00cc33b083200561608aad13021cec04a83f2801f002c1268065006e106453b803501160f54052844b00e1002e0028009000e005c0c88537008201fc00d40058002001c0194001800e0094000803f002e068c014801500720014011801116be288c02282bd001d001600380150072005c012800b034600a41a38001007e0014079814f03722ecc022400f801e06e200ac00b00ce0012006c007068e0d6435886bb0c7a02ac4a88019085e0cc2005c0070012000401f801b002e0104042843f004a020c0a386c50dae236c0148037000e020c0208023009627c2000c007002e00840228001000a029c01c8025000e04ac0d1802316be00a2000c007000a002c0108045002e005401c8009000e020c012801b008210fc000808f001a1b44014868d006e02dc0114015849a00f2005c1cd16050016003800b0036064400b800f008a007c0268015000a068c0668028802b001c00f804d0016003c022801b0322005c287870b00521334012846b002a14bc5bb400b800e06e40c88017005a007c01f804d144e1cac4db805100160092028c00703220b0c06b401f800e006c0c880170042007c02280250076068c095802900ee0382016c0070372006c0c88017000a143c48b870b008a00a400f803f009a0b0c012834700ea034c39580770d1a02e4034401f800e005c01280070a1e1c2c0148917008a04ac0a5802316be00e2005c0070a1e245c3858045078600a2004c0c7000f0024003858701ee130c26580f9001e0392004c58701d2161c005802d0276015c03180070012000c07f805101f60bb412480f70fe602840cb80c9003d00b62c380e9000e015c005800f00aa0a8419e858701ee002400180ff01ca059c028803501f6103c0508b5f165203ac19f84d9191d002e028858701f6015c17680f7000e0024016800b00c603a43f987070c7a018407f8b510c6203aa030c07b0126017202bc58701ee001c00482db0e02015c5a680e5033601840808003027603fc4f681350dc90156003800900060fdc02a405d85d60172040c2eb19ba122c03589e502262faa030c2db053a017652c806a80af0024308800b000e0b6c5a6893d00ae039c08380dc80af0a741928bff041203d410f809512b9007e0a280e48013161c00f813f0012013417680ed00a203ec07487f30e0e248c57c801a803f00242c382ed01ee03b4003800f00ae03fc00f8007001e026202bc01b00a2161c07d80f701da015c08081a301d6105c22880e880af006c2c38009009a0bb407b80ed00a203ec016870b01d2050406287f308d62a6200fc1010222279c4a140098b0e03dc02880fb000e1c04072800900be052c0d180a301fd00262c38051000e1c0402b80e501ee03b407d8089027e006c00480ff02ce01740808111024a1b9437688e108e211bc32986830d261c3c396806100020464338822909ee007c05a81848013161c0768089027e0144003870100ae006c0438035053a03dc5b581530116040407480090102114407540898b0e001c38080e501ee03b400d814b01fe059c044812508d603a2044c0070e020262007c15d09b6003c0978715012a2e6202ec0070e020264003805d053a014459d824d05ae2774044875b0465017616c81a916990146048858700a2027c07b40518b0e03a402e80b900a20234031809c813f161c074814f01ca02e407f8bd5013d02762c68037081603aa049c33d0541024604684cf0122037c478408d800e0274079858701ee027400d858701d203c422e808d000e024c072800b000603fc2658167135a027e01b80ea813b006c2c380ed00ba013407b803701d603a40a0840b01a602e4096409981a22f04035409384ca290202ecbe9000d)) (q (ReplayFast.packedGroup 1 0x40228065029e00a401184c5004a01dc050813c800300240008007000a00ec06180030072002c01f8063017900360008009000e000c005800d000e) (ReplayFast.packedGroup 0 0x1c00280030072005c006803b0a62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465292 : (runProg 6 (evenMask 217) (s2465292,get4 s2465292 0) p2465292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h90 h105 h106 h114 h115 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2465292 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4020,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1187,(R (R Z2196 u41 41) u59 59),Z3291⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4112,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1462,Z2456,Z3514⟩,⟨(R u7 Z703 7),Z1608,(R (R Z2752 u113 113) u125 125),Z3830⟩,⟨Z972,(R u6 Z1912 6),Z2909,Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4040,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u90 Z1321 90) u122 122),(R u106 Z2264 106),Z3307⟩,⟨⟨Z484,(R Z4141 u115 115),Z484,Z484⟩,(R u90 Z1512 90),(R u114 Z2579 114),Z3617⟩,⟨Z749,Z1635,(R u114 Z2791 114),Z3877⟩,⟨Z1022,Z1958,(R u58 Z3175 58),Z3963⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4074,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1384,Z2333,Z3339⟩,⟨⟨Z561,Z4163,Z561,Z561⟩,Z1537,Z2647,Z3696⟩,⟨(R u65 Z821 65),Z1748,Z2818,Z3903⟩,⟨(R u70 Z1093 70),Z2011,(R (R Z3233 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4093 u109 109),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u90 Z1413 90),Z2385,Z3436⟩,⟨(R u6 Z635 6),Z1567,(R u114 Z2689 114),Z3764⟩,⟨Z898,Z1840,Z2861,Z3923⟩,⟨(R u71 Z1139 71),Z2061,Z3269,(R Z4003 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z4026 u115 115),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1204,Z2230,Z3295⟩,⟨⟨(R u1 Z379 1),(R Z4127 u107 107),(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1479 u89 89) u125 125),Z2461,Z3572⟩,⟨(R u71 Z717 71),Z1612,Z2767,Z3859⟩,⟨Z977,(R u6 Z1921 6),Z3052,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4045,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1346 u25 25) u59 59),Z2268,Z3314⟩,⟨⟨(R (R Z522 u73 73) u107 107),Z4145,(R (R Z522 u73 73) u107 107),(R (R Z522 u73 73) u107 107)⟩,Z1517,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3623⟩,⟨Z761,Z1639,(R u114 Z2796 114),Z3882⟩,⟨Z1045,(R u7 Z1968 7),(R Z3182 u61 61),Z3969⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4078,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1394,Z2345,Z3373⟩,⟨⟨Z576,Z4167,Z576,Z576⟩,Z1541,Z2655,Z3721⟩,⟨Z845,Z1760,Z2823,Z3909⟩,⟨(R u70 Z1100 70),Z2025,Z3247,Z3987⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4098,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u90 Z1417 90),Z2393,Z3463⟩,⟨(R u70 Z664 70),Z1572,(R Z2698 u115 115),Z3789⟩,⟨Z913,Z1850,Z2880,Z3929⟩,⟨(R u71 Z1150 71),(R u106 (R u105 Z2148 105) 106),Z3273,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4030,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1213,Z2240,Z3299⟩,⟨⟨(R u106 Z460 106),(R Z4131 u107 107),(R u106 Z460 106),(R u106 Z460 106)⟩,Z1484,Z2475,Z3578⟩,⟨(R u71 Z726 71),Z1618,Z2782,Z3863⟩,⟨Z998,(R u70 Z1941 70),Z3096,Z3953⟩⟩,⟨⟨⟨Z162,Z4064,Z162,Z162⟩,(R (R Z1372 u89 89) u123 123),Z2280,Z3319⟩,⟨⟨Z534,(R Z4155 u115 115),Z534,Z534⟩,Z1522,(R (R u114 Z2593 114) u122 122),Z3652⟩,⟨Z784,(R (R Z1661 u41 41) u49 49),Z2807,Z3886⟩,⟨(R u6 Z1063 6),(R u71 Z1991 71),Z3204,Z3973⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4084 u115 115),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u90 Z1404 90),Z2369,Z3380⟩,⟨Z580,Z1549,Z2665,Z3737⟩,⟨(R u114 Z875 114),(R (R (R Z1798 u97 97) u107 107) u115 115),Z2846,Z3913⟩,⟨Z1110,Z2042,(R (R Z3260 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4103 u107 107),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1426,Z2398,Z3488⟩,⟨(R u70 Z673 70),Z1578,Z2716,Z3805⟩,⟨Z929,Z1866,Z2886,Z3933⟩,⟨(R u71 Z1156 71),(R u106 Z2161 106),Z3277,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4035,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u106 Z2260 106),Z3303⟩,⟨⟨Z477,(R Z4136 u109 109),Z477,Z477⟩,Z1496,Z2484,Z3613⟩,⟨(R u71 Z732 71),Z1625,(R u114 Z2786 114),Z3873⟩,⟨Z1003,(R u70 Z1949 70),(R (R Z3101 u122 122) u123 123),(R Z3959 u107 107)⟩⟩,⟨⟨⟨Z190,Z4069,Z190,Z190⟩,Z1380,(R (R Z2301 u41 41) u61 61),Z3331⟩,⟨⟨Z548,Z4159,Z548,Z548⟩,Z1531,(R (R Z2616 u49 49) u59 59),Z3658⟩,⟨Z792,(R u114 Z1731 114),Z2812,Z3899⟩,⟨(R u6 Z1077 6),(R u71 Z2000 71),(R (R Z3209 u122 122) u125 125),Z3977⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4088,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1408,(R Z2379 u109 109),Z3390⟩,⟨(R Z601 u5 5),Z1562,(R u114 Z2685 114),Z3760⟩,⟨(R u90 Z882 90),Z1823,(R Z2855 u115 115),(R Z3919 u107 107)⟩,⟨(R u7 Z1127 7),Z2051,Z3265,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4108,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1451 u25 25) u61 61),Z2418,Z3508⟩,⟨(R u70 Z679 70),Z1585,Z2730,Z3826⟩,⟨(R Z949 u115 115),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2897,Z3937⟩,⟨Z1172,(R (R Z2191 u41 41) u59 59),Z3281,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4022 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1193,Z2223,Z3292⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z4123 u107 107) u109 109),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1468,Z2458,Z3515⟩,⟨(R u7 Z706 7),Z1609,Z2753,Z3831⟩,⟨Z973,(R u6 Z1915 6),Z2910,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4042 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1322,(R u106 Z2265 106),Z3308⟩,⟨⟨Z490,Z4142,Z490,Z490⟩,(R u90 Z1513 90),(R u114 Z2580 114),Z3618⟩,⟨Z751,Z1636,(R u114 Z2792 114),Z3878⟩,⟨Z1037,(R u7 Z1962 7),(R u58 Z3176 58),Z3964⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4075,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1385,Z2337,Z3341⟩,⟨⟨Z567,Z4164,Z567,Z567⟩,Z1538,Z2652,Z3716⟩,⟨(R u65 Z824 65),Z1749,Z2819,Z3904⟩,⟨(R u70 Z1095 70),Z2019,(R (R Z3234 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4094,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u90 Z1414 90),Z2386,Z3437⟩,⟨(R u6 Z647 6),Z1569,Z2690,Z3784⟩,⟨Z902,Z1847,Z2863,Z3924⟩,⟨(R u71 Z1142 71),(R u106 (R u105 Z2144 105) 106),Z3270,(R Z4004 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,Z1207,Z2231,Z3296⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z4128 u107 107),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1480 u89 89) u125 125),Z2462,Z3574⟩,⟨(R u71 Z720 71),Z1613,Z2768,Z3860⟩,⟨Z981,(R u70 Z1935 70),(R u58 Z3064 58),Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4046,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1347 u59 59),Z2269,Z3315⟩,⟨⟨(R (R Z526 u73 73) u107 107),Z4146,(R (R Z526 u73 73) u107 107),(R (R Z526 u73 73) u107 107)⟩,(R u90 Z1518 90),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3632⟩,⟨Z777,(R u1 Z1644 1),(R u114 Z2797 114),Z3883⟩,⟨Z1048,(R u7 Z1971 7),Z3198,Z3970⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4080 u107 107),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1395,(R u106 Z2366 106),Z3375⟩,⟨Z577,Z1543,Z2656,Z3722⟩,⟨(R (R Z870 u26 26) u50 50),Z1763,Z2834,Z3910⟩,⟨(R u70 Z1102 70),Z2028,Z3257,Z3988⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4099,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1419,Z2394,Z3467⟩,⟨(R u70 Z667 70),Z1573,Z2700,Z3791⟩,⟨Z916,Z1851,Z2881,Z3930⟩,⟨(R u71 Z1152 71),(R u106 (R u105 Z2150 105) 106),Z3274,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4031,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u90 Z1306 90),Z2241,Z3300⟩,⟨⟨(R u106 (R u90 Z463 90) 106),(R Z4132 u109 109),(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,Z1485,Z2476,Z3579⟩,⟨(R u71 Z727 71),Z1620,Z2783,Z3864⟩,⟨Z1000,(R u70 Z1944 70),Z3097,Z3954⟩⟩,⟨⟨⟨Z187,Z4065,Z187,Z187⟩,(R Z1373 u123 123),Z2291,Z3320⟩,⟨⟨Z535,(R Z4156 u115 115),Z535,Z535⟩,Z1523,Z2600,Z3653⟩,⟨Z786,Z1693,Z2808,Z3895⟩,⟨(R u6 Z1069 6),(R u71 Z1993 71),(R (R Z3205 u122 122) u125 125),Z3974⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4085,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u90 Z1405 90),Z2371,Z3382⟩,⟨Z590,Z1550,Z2666,Z3756⟩,⟨(R u90 Z876 90),Z1799,Z2847,Z3914⟩,⟨(R u7 Z1113 7),Z2045,(R Z3261 u125 125),Z3992⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4104 u109 109),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1428,Z2399,Z3489⟩,⟨(R u70 Z674 70),Z1579,(R (R Z2721 u49 49) u61 61),Z3806⟩,⟨Z935,Z1869,Z2887,Z3934⟩,⟨Z1163,(R (R u106 Z2169 106) u122 122),Z3278,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4036,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u106 Z2261 106),Z3304⟩,⟨⟨Z478,(R Z4137 u109 109),Z478,Z478⟩,Z1497,Z2485,Z3614⟩,⟨Z739,Z1626,Z2787,Z3874⟩,⟨Z1004,(R u70 Z1950 70),(R (R Z3102 u122 122) u123 123),(R Z3960 u107 107)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4071 u115 115),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1381,Z2329,Z3333⟩,⟨⟨Z551,Z4160,Z551,Z551⟩,Z1534,(R (R Z2618 u49 49) u59 59),Z3660⟩,⟨(R u1 Z795 1),(R u114 (R u106 Z1733 106) 114),Z2813,Z3900⟩,⟨(R u70 Z1086 70),(R u71 Z2002 71),(R Z3210 u122 122),Z3978⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4089,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1410,Z2382,Z3403⟩,⟨Z609,Z1564,(R u114 Z2686 114),Z3761⟩,⟨(R u114 Z884 114),Z1824,(R Z2857 u115 115),(R Z3920 u107 107)⟩,⟨(R u7 Z1129 7),Z2054,Z3266,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4109,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1452 u61 61),(R (R Z2430 u107 107) u109 109),Z3509⟩,⟨Z686,Z1587,(R (R Z2747 u113 113) u125 125),Z3827⟩,⟨(R Z950 u115 115),(R (R (R Z1903 u69 69) u97 97) u109 109),Z2906,Z3938⟩,⟨Z1176,(R (R Z2193 u41 41) u59 59),Z3282,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1198,Z2228,Z3293⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4124 u107 107),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1476 u89 89) u125 125),Z2459,Z3539⟩,⟨Z709,Z1610,Z2755,Z3854⟩,⟨Z975,(R u6 Z1918 6),Z2911,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4043,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1344 u25 25) u59 59),Z2266,Z3309⟩,⟨⟨Z493,Z4143,Z493,Z493⟩,(R u90 Z1514 90),(R u114 Z2583 114),Z3619⟩,⟨Z755,Z1637,Z2793,Z3880⟩,⟨Z1041,(R u7 Z1965 7),(R u58 Z3177 58),(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4076,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1392,Z2339,Z3353⟩,⟨⟨Z574,Z4165,Z574,Z574⟩,Z1539,Z2653,Z3718⟩,⟨(R u65 Z830 65),Z1752,Z2820,Z3905⟩,⟨(R u70 Z1097 70),Z2022,(R (R Z3237 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4096 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u90 Z1415 90),Z2388,Z3439⟩,⟨(R u6 Z648 6),Z1570,Z2691,Z3786⟩,⟨Z905,Z1848,Z2867,(R Z3927 u115 115)⟩,⟨(R u71 Z1144 71),(R u106 (R u105 Z2145 105) 106),Z3271,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4028,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1210,Z2232,Z3297⟩,⟨⟨Z421,(R Z4129 u107 107),Z421,Z421⟩,Z1481,Z2463,Z3575⟩,⟨(R u71 Z721 71),Z1614,(R Z2778 u50 50),Z3861⟩,⟨Z990,(R u70 Z1938 70),(R Z3077 u59 59),Z3950⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,(R (R Z1370 u89 89) u123 123),(R Z2274 u107 107),Z3316⟩,⟨⟨Z527,(R Z4153 u115 115),Z527,Z527⟩,(R u90 Z1519 90),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3633⟩,⟨Z778,(R u1 Z1647 1),Z2803,Z3884⟩,⟨(R Z1051 u69 69),(R u7 Z1974 7),Z3199,Z3971⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4081 u109 109),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u90 Z1402 90),(R u106 Z2367 106),Z3376⟩,⟨Z578,Z1546,Z2657,Z3724⟩,⟨Z872,Z1772,Z2840,Z3911⟩,⟨(R u70 Z1103 70),Z2033,(R (R Z3258 u123 123) u125 125),Z3989⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4100,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1420,Z2395,Z3469⟩,⟨(R u70 Z668 70),Z1575,Z2703,Z3792⟩,⟨Z924,Z1852,Z2884,Z3931⟩,⟨(R u71 Z1153 71),(R u106 (R u105 Z2152 105) 106),Z3275,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4033,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u90 Z1307 90),Z2242,Z3301⟩,⟨⟨(R u106 (R u90 Z466 90) 106),(R (R Z4134 u109 109) u115 115),(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,Z1490,Z2482,Z3591⟩,⟨(R u71 Z729 71),Z1621,(R u114 Z2784 114),Z3866⟩,⟨Z1001,(R u70 Z1946 70),(R (R Z3099 u122 122) u123 123),Z3955⟩⟩,⟨⟨⟨Z188,(R Z4067 u107 107),Z188,Z188⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2297 u41 41) u61 61),Z3321⟩,⟨⟨Z536,(R Z4157 u115 115),Z536,Z536⟩,(R u90 Z1525 90),Z2613,Z3654⟩,⟨Z787,(R (R Z1718 u42 42) u50 50),Z2810,Z3896⟩,⟨(R u6 Z1073 6),(R u71 Z1994 71),(R (R Z3206 u122 122) u125 125),Z3975⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4086,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1406,(R u106 Z2372 106),Z3384⟩,⟨Z596,Z1552,Z2667,Z3758⟩,⟨(R u114 Z878 114),Z1804,(R Z2853 u115 115),Z3915⟩,⟨(R u7 Z1118 7),Z2048,(R (R Z3263 u123 123) u125 125),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4105,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1431,Z2401,Z3495⟩,⟨(R u70 Z676 70),Z1581,(R (R Z2722 u49 49) u61 61),Z3816⟩,⟨(R Z947 u115 115),(R Z1874 u5 5),Z2890,Z3935⟩,⟨Z1168,Z2177,Z3279,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4038 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u106 Z2262 106),Z3305⟩,⟨⟨Z480,(R Z4138 u109 109),Z480,Z480⟩,(R u90 Z1508 90),Z2486,Z3615⟩,⟨Z745,Z1629,Z2788,Z3875⟩,⟨Z1013,(R u70 Z1951 70),(R Z3104 u122 122),(R Z3961 u109 109)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4072,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1382,Z2331,Z3335⟩,⟨⟨Z552,Z4161,Z552,Z552⟩,Z1535,(R Z2619 u59 59),Z3661⟩,⟨(R u1 Z798 1),(R u114 (R u106 Z1736 106) 114),Z2815,Z3901⟩,⟨(R u70 Z1089 70),(R u71 Z2004 71),Z3211,Z3979⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4090,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1411,Z2383,Z3432⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1565,(R u114 Z2687 114),Z3762⟩,⟨(R u114 (R u90 Z886 90) 114),Z1825,(R Z2858 u115 115),(R Z3921 u109 109)⟩,⟨(R u7 Z1130 7),Z2059,Z3267,Z3999⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4110,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2434 u107 107) u109 109),Z3510⟩,⟨(R u7 Z688 7),Z1588,(R (R Z2748 u113 113) u125 125),Z3828⟩,⟨Z951,Z1905,Z2907,Z3940⟩,⟨Z1178,(R (R Z2194 u41 41) u59 59),Z3283,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1202,Z2229,Z3294⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z4126 u107 107) u115 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1477 u89 89) u125 125),Z2460,Z3545⟩,⟨(R u71 Z714 71),Z1611,Z2757,Z3858⟩,⟨Z976,(R u6 Z1920 6),(R u58 (R u57 Z2947 57) 58),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4044,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1345 u25 25) u59 59),Z2267,Z3310⟩,⟨⟨Z506,Z4144,Z506,Z506⟩,Z1516,(R u114 Z2586 114),Z3620⟩,⟨Z758,Z1638,Z2794,Z3881⟩,⟨Z1043,(R u7 Z1967 7),Z3178,(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4077,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1393,Z2343,Z3372⟩,⟨⟨Z575,Z4166,Z575,Z575⟩,Z1540,Z2654,Z3719⟩,⟨(R (R Z840 u89 89) u113 113),Z1754,Z2821,Z3906⟩,⟨(R u70 Z1099 70),Z2023,Z3246,Z3986⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4097,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u90 Z1416 90),Z2390,Z3446⟩,⟨(R u70 Z661 70),Z1571,Z2693,Z3787⟩,⟨Z907,Z1849,Z2869,(R Z3928 u115 115)⟩,⟨(R u71 Z1148 71),(R u106 (R u105 Z2147 105) 106),Z3272,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4029,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1212,Z2233,Z3298⟩,⟨⟨(R u90 Z459 90),(R Z4130 u107 107),(R u90 Z459 90),(R u90 Z459 90)⟩,Z1483,Z2464,Z3577⟩,⟨(R u71 Z723 71),Z1617,(R u114 Z2780 114),Z3862⟩,⟨Z995,(R u70 Z1940 70),Z3095,Z3952⟩⟩,⟨⟨⟨Z161,Z4063,Z161,Z161⟩,(R (R Z1371 u89 89) u123 123),Z2278,Z3317⟩,⟨⟨Z533,(R Z4154 u115 115),Z533,Z533⟩,(R u90 Z1520 90),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3642⟩,⟨Z781,(R u1 Z1653 1),Z2806,Z3885⟩,⟨(R Z1053 u69 69),(R u71 Z1988 71),Z3200,Z3972⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4082,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u90 Z1403 90),(R u106 Z2368 106),Z3378⟩,⟨Z579,Z1547,Z2664,Z3735⟩,⟨(R u90 Z873 90),(R (R (R Z1796 u97 97) u107 107) u115 115),Z2841,Z3912⟩,⟨Z1105,Z2035,(R (R Z3259 u123 123) u125 125),Z3990⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4101,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1421,Z2396,Z3479⟩,⟨(R u70 Z670 70),Z1576,Z2704,Z3803⟩,⟨Z926,Z1860,Z2885,Z3932⟩,⟨(R u71 Z1155 71),(R u106 Z2158 106),Z3276,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4034,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u90 Z1309 90),Z2243,Z3302⟩,⟨⟨Z474,(R Z4135 u109 109),Z474,Z474⟩,Z1491,Z2483,Z3596⟩,⟨(R u71 Z730 71),Z1623,(R u114 Z2785 114),Z3868⟩,⟨Z1002,(R u70 Z1947 70),(R (R Z3100 u122 122) u123 123),Z3956⟩⟩,⟨⟨⟨Z189,(R Z4068 u109 109),Z189,Z189⟩,Z1375,(R (R Z2299 u41 41) u61 61),Z3328⟩,⟨⟨Z537,Z4158,Z537,Z537⟩,(R u90 Z1526 90),(R (R Z2615 u49 49) u59 59),Z3656⟩,⟨Z789,(R u106 Z1730 106),Z2811,Z3898⟩,⟨(R u6 Z1076 6),(R u71 Z1999 71),(R (R Z3207 u122 122) u125 125),Z3976⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4087,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1407,(R u106 Z2374 106),Z3385⟩,⟨Z599,Z1561,(R u114 Z2684 114),Z3759⟩,⟨(R u114 (R u90 Z880 90) 114),Z1820,(R Z2854 u115 115),Z3916⟩,⟨(R u7 Z1120 7),Z2049,Z3264,(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z315,(R Z4107 u115 115),Z315,Z315⟩,(R (R Z1450 u25 25) u61 61),Z2416,Z3501⟩,⟨(R u70 Z677 70),Z1584,(R (R Z2726 u49 49) u61 61),Z3823⟩,⟨(R Z948 u115 115),(R Z1875 u5 5),Z2896,Z3936⟩,⟨Z1170,Z2188,Z3280,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4039 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u106 Z2263 106),Z3306⟩,⟨⟨Z481,(R Z4139 u109 109),Z481,Z481⟩,Z1511,Z2487,Z3616⟩,⟨Z746,Z1634,(R u114 Z2790 114),Z3876⟩,⟨Z1019,Z1952,Z3158,(R Z3962 u109 109)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4073,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1383,Z2332,Z3337⟩,⟨⟨Z553,Z4162,Z553,Z553⟩,Z1536,(R (R Z2620 u49 49) u59 59),Z3670⟩,⟨(R (R Z814 u25 25) u49 49),Z1746,Z2817,Z3902⟩,⟨(R u70 Z1091 70),Z2005,(R (R Z3232 u59 59) u61 61),Z3980⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4092 u107 107),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u90 Z1412 90),Z2384,Z3434⟩,⟨Z633,Z1566,(R u114 Z2688 114),Z3763⟩,⟨(R u114 (R u90 Z889 90) 114),Z1837,Z2859,(R Z3922 u109 109)⟩,⟨Z1132,Z2060,Z3268,Z4000⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4111,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1456,Z2435,Z3512⟩,⟨(R u7 Z691 7),Z1595,(R (R Z2751 u113 113) u125 125),Z3829⟩,⟨Z970,(R u6 Z1909 6),Z2908,Z3941⟩,⟨Z1181,(R Z2195 u59 59),Z3284,Z4019⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465292 ok2465292)
