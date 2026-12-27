import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129454243941) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 3178789) (lf 12013887651) (lf 12013887651)) (node (lf 68723839311931) (lf 126455917625396) (lf 68723839311931) (lf 68723839311931)) (lf 6107619411)) (node (node (lf 1302673) (lf 139104396091565) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 3490135) (lf 129204361732267) (lf 129204361732267)) (node (lf 9371810785588751548574) (lf 15705227350) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 66526426882073)) (node (node (lf 47832447049751) (lf 1007699) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 1106053) (lf 3557187619) (lf 3557187619)) (lf 8412670172896167501956) (lf 14832853197)) (node (node (lf 1286173) (lf 8523849849) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 1917063) (lf 105015642742935) (lf 105015642742935)) (lf 129206375243971) (lf 15504023779))) (node (node (node (lf 1089541) (lf 16175145191) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 3424565) (lf 15369347237) (lf 15369347237)) (node (lf 103916399665309) (lf 136351656640566) (lf 103916399665309) (lf 103916399665309)) (lf 51133264076883)) (node (node (lf 1319057) (lf 132507192090855) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 3457381) (lf 7315234853) (lf 7315234853)) (node (lf 106115557105825) (lf 138553766936676) (lf 106115557105825) (lf 106115557105825)) (lf 16711885013)) (node (node (lf 7896026202252887867526) (lf 8523800631) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6863008549520194945170) (lf 13422862408) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 118211393151171) (lf 1826911)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023577) (lf 12483436602) (lf 66524816023577) (lf 66524816023577)) (lf 14027432139) (lf 57731139018789))) (node (node (node (lf 1368199) (lf 131407546245323) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 3522875) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356244535) (lf 116561118134336) (lf 35738356244535) (lf 35738356244535)) (lf 119311307415701)) (node (node (lf 7748434236364146507923) (lf 9372026984762366017742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 3375473) (lf 4228259887) (lf 4228259887)) (node (lf 13624713411) (lf 139654889193596) (lf 13624713411) (lf 13624713411)) (lf 104576584825608357357961290)) (node (node (lf 101715094462613) (lf 136904768684216) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973740197) (lf 16644087928) (lf 101716973740197) (lf 101716973740197)) (lf 99135754491495030974873608) (lf 17114587295)) (node (node (lf 12819095707) (lf 3178765) (lf 12819095707) (lf 12819095707)) (node (lf 16711622837) (lf 1917073) (lf 16711622837) (lf 16711622837)) (lf 7449731147) (lf 1062977070778040516))) (node (node (node (lf 1286289) (lf 68726792429613) (lf 1286289) (lf 1286289)) (node (lf 15637815461) (lf 3539273) (lf 15637815461) (lf 15637815461)) (node (lf 106115691405471) (lf 131954818023496) (lf 106115691405471) (lf 106115691405471)) (lf 119311441748167)) (node (node (lf 99516339658901) (lf 132507192074417) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 3187075) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55531042086981) (lf 999920078253867162)) (node (node (lf 32437673615379) (lf 16980476092) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638307680279) (lf 12483354682) (lf 34638307680279) (lf 34638307680279)) (lf 128107668906181) (lf 14832836769)) (node (node (lf 10805813401) (lf 3211543) (lf 10805813401) (lf 10805813401)) (node (lf 105016045559963) (lf 119856968712216) (lf 105016045559963) (lf 105016045559963)) (lf 12396716465226540220432) (lf 108203214782563297027211302)))) (node (node (node (node (lf 548899) (lf 62129454243913) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 3162407) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570860077) (lf 138550545711156) (lf 68723570860077) (lf 68723570860077)) (lf 6107586579)) (node (node (lf 1433735) (lf 9298240007368016167084) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 3440987) (lf 102816082649251) (lf 102816082649251)) (node (lf 1581121) (lf 139652339056726) (lf 1581121) (lf 1581121)) (lf 66526426767385)) (node (node (lf 87421443301523) (lf 679987) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691405331) (lf 1187973) (lf 3691405331) (lf 3691405331)) (lf 47834058006599) (lf 139103053766869)) (node (node (lf 4093911069) (lf 8523817025) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552431766) (lf 16644104312) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314800843) (lf 15772475619))) (node (node (node (lf 565253) (lf 136905372803301) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 3359031) (lf 1368103) (lf 1368103)) (node (lf 106115557138605) (lf 109963645616186) (lf 106115557138605) (lf 106115557138605)) (lf 51132995624981)) (node (node (lf 3422724115) (lf 140203907735783) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 3408231) (lf 12684992683) (lf 12684992683)) (node (lf 869299194305118368) (lf 136354877866086) (lf 869299194305118368) (lf 869299194305118368)) (lf 136903762026649)) (node (node (lf 13745439023113) (lf 2039929) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638579221) (lf 14362386518) (lf 31339638579221) (lf 31339638579221)) (lf 7896134315035445444742) (lf 69825364451359)) (node (node (lf 1302559) (lf 3326211) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 13422960712) (lf 101717107974297) (lf 101717107974297)) (lf 14027432133) (lf 13134550210374361710628))) (node (node (node (lf 9740205138888510980100) (lf 129207851638955) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 3375425) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823350956087) (lf 126456722931776) (lf 69823350956087) (lf 69823350956087)) (lf 990910679573217428)) (node (node (lf 46732801122323) (lf 9372026984762097385646) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 3424627) (lf 4228243495) (lf 4228243495)) (lf 14161600707) (lf 122610379350227)) (node (node (lf 119307280490633) (lf 8389615675) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916265447573) (lf 17046741118) (lf 103916265447573) (lf 103916265447573)) (lf 114912455614661) (lf 140202699612367)) (node (node (lf 14966841503) (lf 3293453) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 16644186232) (lf 136902151184537) (lf 136902151184537)) (lf 14027448523) (lf 1062977070777794724))) (node (node (node (lf 1417349) (lf 139104396091627) (lf 1417349) (lf 1417349)) (node (lf 15637815433) (lf 3211601) (lf 15637815433) (lf 15637815433)) (node (lf 140200686117047) (lf 117661971955796) (lf 140200686117047) (lf 140200686117047)) (lf 122609976533143)) (node (node (lf 6641530511650192507012) (lf 132506789224625) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849709) (lf 3416479) (lf 132503030849709) (lf 132503030849709)) (lf 125907571876035) (lf 1810525)) (node (node (lf 10404368998033204142098) (lf 139104060407996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 65424633159703) (lf 13422878792) (lf 65424633159703) (lf 65424633159703)) (lf 8560262142083443769540) (lf 999920078052524192)) (node (node (lf 2617548835) (lf 3408153) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276715) (lf 131951596797976) (lf 105015911276715) (lf 105015911276715)) (lf 132505178595529) (lf 131407277777063)))) (node (node (node (node (lf 1597573) (lf 66527500738633) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 3162411) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 68723570810925) (lf 109963377180726) (lf 68723570810925) (lf 68723570810925)) (lf 14295916691)) (node (node (lf 1695919) (lf 9298240007367613317292) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 3342685) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 4362575905) (lf 131956025983066) (lf 4362575905) (lf 4362575905)) (lf 119311441764505)) (node (node (lf 118208171548823) (lf 1728691) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 12080685108) (lf 12550840499) (lf 12550840499)) (lf 56630687948871) (lf 14832804045)) (node (node (lf 6241624093) (lf 8389533761) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813337) (lf 17046757502) (lf 31339772813337) (lf 31339772813337)) (lf 1053962173398221003) (lf 15772442787))) (node (node (node (lf 1613957) (lf 16712016101) (lf 1613957) (lf 1613957)) (node (lf 10847144912192639614982) (lf 3506487) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 139101174472861) (lf 125356808634426) (lf 139101174472861) (lf 139101174472861)) (lf 48933972254741)) (node (node (lf 10403094675) (lf 140203907735727) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 3539303) (lf 15906250925) (lf 15906250925)) (node (lf 1597507) (lf 16644915320) (lf 1597507) (lf 1597507)) (lf 136903761928345)) (node (node (lf 31337759301641) (lf 8121032793) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638464533) (lf 15301910628) (lf 31339638464533) (lf 31339638464533)) (lf 8486466157489704943750) (lf 14967070935)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184567) (lf 14362484822) (lf 136902151184567) (lf 136902151184567)) (lf 15906480325) (lf 128108474425541))) (node (node (node (lf 368657) (lf 1062978719843958954) (lf 368657) (lf 368657)) (node (lf 15637733541) (lf 3547567) (lf 15637733541) (lf 15637733541)) (node (lf 69823216705591) (lf 138551351017536) (lf 69823216705591) (lf 69823216705591)) (lf 1761367)) (node (node (lf 46732801187861) (lf 62129856946257) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 3252619) (lf 12819243183) (lf 12819243183)) (lf 1613893) (lf 121510733439131)) (node (node (lf 7969714099905612644488) (lf 2072701) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846777897163571348) (lf 1187975) (lf 846777897163571348) (lf 846777897163571348)) (lf 119311039013063) (lf 9371950412022486253726)) (node (node (lf 10625473221738958618640) (lf 3244303) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638710399003) (lf 17046839422) (lf 34638710399003) (lf 34638710399003)) (lf 13893198023) (lf 61029942616103))) (node (node (node (lf 1679533) (lf 130307900350669) (lf 1679533) (lf 1679533)) (node (lf 1044936279761125512) (lf 3424597) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 105015911309471) (lf 15705210964) (lf 105015911309471) (lf 105015911309471)) (lf 999917878962077846)) (node (node (lf 7822230220957885309060) (lf 1085498367919390896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953460909) (lf 3359103) (lf 12953460909) (lf 12953460909)) (lf 117111747322053) (lf 68725718605901)) (node (node (lf 120407060603027) (lf 8523604031) (lf 120407060603027) (lf 120407060603027)) (node (lf 93696104730989123407757334) (lf 14362402902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8560262142083443769480) (lf 120960776274080)) (node (node (lf 3422871587) (lf 3162395) (lf 3422871587) (lf 3422871587)) (node (lf 7010609527555859234970) (lf 100067638165556) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16174948557) (lf 131407143297191)))) (node (node (node (node (lf 1335443) (lf 128108608659657) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3309867) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187757) (lf 125356540198966) (lf 106115557187757) (lf 106115557187757)) (lf 14698569923)) (node (node (lf 270353) (lf 62129856897071) (lf 270353) (lf 270353)) (node (lf 3288703019) (lf 3342691) (lf 3288703019) (lf 3288703019)) (node (lf 106115691421857) (lf 126459138850916) (lf 106115691421857) (lf 106115691421857)) (lf 136903762043081)) (node (node (lf 118209782145171) (lf 8121147479) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 12483338298) (lf 12282388643) (lf 12282388643)) (lf 127007083520195) (lf 16980353181)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136281) (lf 12080783412) (lf 66524279136281) (lf 66524279136281)) (lf 6241787981) (lf 59930162520133))) (node (node (node (lf 319495) (lf 16175145161) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 3359035) (lf 15503515811) (lf 15503515811)) (node (lf 9298023808194401632412) (lf 136351925076026) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 12544182333624451366932)) (node (node (lf 12013723795) (lf 140203773485263) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 3342701) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6644342851) (lf 138554572243056) (lf 6644342851) (lf 6644342851)) (lf 52233044189211)) (node (node (lf 84628054252196339615170568) (lf 16712007896) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11363446580124630417428) (lf 1917061) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 48933703852101) (lf 14967038159)) (node (node (lf 10805829783) (lf 3178761) (lf 10805829783) (lf 10805829783)) (node (lf 12953526453) (lf 15302008932) (lf 12953526453) (lf 12953526453)) (lf 5436465223) (lf 130307766132933))) (node (node (node (lf 630789) (lf 62129722662989) (lf 630789) (lf 630789)) (node (lf 15637880999) (lf 3375433) (lf 15637880999) (lf 15637880999)) (node (lf 69823216672799) (lf 119860189937736) (lf 69823216672799) (lf 69823216672799)) (lf 103367511405016791359471638)) (node (node (lf 117108257235091) (lf 132507192107241) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 3449251) (lf 16040452267) (lf 16040452267)) (lf 55531042021443) (lf 122610245001371)) (node (node (lf 7969822190145161560200) (lf 8389369917) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1499191) (lf 12080701492) (lf 1499191) (lf 1499191)) (lf 119310502125705) (lf 14967054545)) (node (node (lf 106113677910169) (lf 3178773) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665754) (lf 105563317338136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040714439) (lf 108203214782563847118798918))) (node (node (node (lf 647185) (lf 139104396091621) (lf 647185) (lf 647185)) (node (lf 32438747504683) (lf 3359063) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200551833775) (lf 139652204838996) (lf 140200551833775) (lf 140200551833775)) (lf 66526426882133)) (node (node (lf 30238650343447) (lf 974947) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855301943827497320592) (lf 3309953) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7822338331541218279556) (lf 12839352759550854397980)) (node (node (lf 120409073901723) (lf 17114710206) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 15301927012) (lf 105015777091751) (lf 105015777091751)) (lf 1486230763086635074) (lf 6778806307)) (node (node (lf 12013838499) (lf 3178785) (lf 12013838499) (lf 12013838499)) (node (lf 846779546229620890) (lf 116560312827956) (lf 846779546229620890) (lf 846779546229620890)) (lf 5839167571) (lf 1044962122311188646))))) (node (node (node (node (node (lf 286725) (lf 66527500755045) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 3227941) (lf 15235113123) (lf 15235113123)) (node (lf 33539064504365) (lf 15704948788) (lf 33539064504365) (lf 33539064504365)) (lf 5839151171)) (node (node (lf 1433745) (lf 139104127590605) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 3539287) (lf 102815948431523) (lf 102815948431523)) (node (lf 9371810785588751483038) (lf 131955757547606) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 66526426865737)) (node (node (lf 84022336846697872777953286) (lf 1007667) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 139269) (lf 3557187603) (lf 3557187603)) (lf 1630279) (lf 16980353243)) (node (node (lf 2214830107) (lf 8523849841) (lf 2214830107) (lf 2214830107)) (node (lf 855785096552530086) (lf 16107044871) (lf 855785096552530086) (lf 855785096552530086)) (lf 129207314784459) (lf 15772459235))) (node (node (node (lf 73733) (lf 136904835915977) (lf 73733) (lf 73733)) (node (lf 15369412773) (lf 3473717) (lf 15369412773) (lf 15369412773)) (node (lf 139100906021045) (lf 138550679928886) (lf 139100906021045) (lf 139100906021045)) (lf 48933972369477)) (node (node (lf 1450129) (lf 140203907735787) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 3506533) (lf 7315365933) (lf 7315365933)) (node (lf 106115288670369) (lf 139653278580836) (lf 106115288670369) (lf 106115288670369)) (lf 14564368537)) (node (node (lf 7896026205551489900678) (lf 7986798679) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482805) (lf 14227767301) (lf 1482805) (lf 1482805)) (lf 127007486173379) (lf 52232909938767)) (node (node (lf 14832345237) (lf 3285391) (lf 14832345237) (lf 14832345237)) (node (lf 11511308769138242404376) (lf 12885426193) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 13758980293) (lf 59930162274341))) (node (node (node (lf 1630343) (lf 131407546245291) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 3195197) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823350956091) (lf 117660629778496) (lf 69823350956091) (lf 69823350956091)) (lf 121510330671253)) (node (node (lf 1220629) (lf 9372026984762366017710) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 3482023) (lf 3154468903) (lf 3154468903)) (lf 14161584323) (lf 104576584825608357357961242)) (node (node (lf 101715631349911) (lf 136904768684216) (lf 101715631349911) (lf 101715631349911)) (node (lf 103915996995749) (lf 16912449541) (lf 103915996995749) (lf 103915996995749)) (lf 99135754527523827993837576) (lf 122610245099727)) (node (node (lf 14966579355) (lf 3195149) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280857) (lf 16107044881) (lf 136901614280857) (lf 136901614280857)) (lf 6375989319) (lf 1062977070778040484))) (node (node (node (lf 1417361) (lf 13429734148748914294828) (lf 1417361) (lf 1417361)) (node (lf 12416491657) (lf 3244363) (lf 12416491657) (lf 12416491657)) (node (lf 140200686117051) (lf 136352864600136) (lf 140200686117051) (lf 140200686117051)) (lf 122610110881991)) (node (node (lf 117108525703317) (lf 132507191877809) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 3219847) (lf 1450033) (lf 1450033)) (lf 97926681079912863791333380) (lf 999920078253801626)) (node (node (lf 50031738740763) (lf 16980345020) (lf 50031738740763) (lf 50031738740763)) (node (lf 30239992635415) (lf 12885426183) (lf 30239992635415) (lf 30239992635415)) (lf 119310502109321) (lf 14832771233)) (node (node (lf 12953329821) (lf 3227927) (lf 12953329821) (lf 12953329821)) (node (lf 103916399648939) (lf 125354526933016) (lf 103916399648939) (lf 103916399648939)) (lf 114912858317001) (lf 131407277777123)))) (node (node (node (node (lf 9518817198302440767492) (lf 66527500755017) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3211559) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738221977645) (lf 139650057355316) (lf 35738221977645) (lf 35738221977645)) (lf 14430150867)) (node (node (lf 1695879) (lf 8855504637150434525356) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 3490139) (lf 129204361715875) (lf 129204361715875)) (node (lf 35738356260897) (lf 125358956118106) (lf 35738356260897) (lf 35738356260897)) (lf 14564384981)) (node (node (lf 100615582834835) (lf 13651140118577370775602) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840803) (lf 10200743941) (lf 3959840803) (lf 3959840803)) (lf 56630151028807) (lf 121510733455517)) (node (node (lf 6241394717) (lf 8523751489) (lf 6241394717) (lf 6241394717)) (node (lf 855784546461073558) (lf 16912449543) (lf 855784546461073558) (lf 855784546461073558)) (lf 129207314768067) (lf 15504007363))) (node (node (node (lf 1122437) (lf 132506789388489) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 3408183) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557138589) (lf 116560715481146) (lf 106115557138589) (lf 106115557138589)) (lf 46734814781461)) (node (node (lf 1812127763) (lf 132507192058063) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 3424615) (lf 15906218155) (lf 15906218155)) (node (lf 869299194305052832) (lf 138553901154406) (lf 869299194305052832) (lf 869299194305052832)) (lf 16711885001)) (node (node (lf 31337759301653) (lf 8121147497) (lf 31337759301653) (lf 31337759301653)) (node (lf 33538661834789) (lf 14630469637) (lf 33538661834789) (lf 33538661834789)) (lf 8486430125394151096454) (lf 69825364418639)) (node (node (lf 2214846487) (lf 3350935) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297269) (lf 14227767313) (lf 136901614297269) (lf 136901614297269)) (lf 14832771277) (lf 13134568224772871192612))) (node (node (node (lf 13490135177) (lf 1071986469458690250) (lf 13490135177) (lf 13490135177)) (node (lf 11879637157) (lf 3408193) (lf 11879637157) (lf 11879637157)) (node (lf 69823350956063) (lf 15705047104) (lf 69823350956063) (lf 69823350956063)) (lf 972894631594852500)) (node (node (lf 29139004497941) (lf 9372022478413690945710) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 3473779) (lf 7449468967) (lf 7449468967)) (lf 15235342531) (lf 122610379350219)) (node (node (lf 119309428007061) (lf 8523833435) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973625493) (lf 139271) (lf 101716973625493) (lf 101716973625493)) (lf 119310502125765) (lf 140202699612319)) (node (node (lf 8191210140627843104918) (lf 3326221) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622809) (lf 16912449553) (lf 16711622809) (lf 16711622809)) (lf 14027448519) (lf 1892455))) (node (node (node (lf 1679493) (lf 132507057873101) (lf 1679493) (lf 1679493)) (node (lf 828759099600830600) (lf 3342673) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 140200686117039) (lf 119860995244116) (lf 140200686117039) (lf 140200686117039)) (lf 999917878962176198)) (node (node (lf 7822122132367603810436) (lf 1085498367919587536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460911) (lf 3441021) (lf 12953460911) (lf 12953460911)) (lf 117111747289283) (lf 51133398294605)) (node (node (lf 102815008792731) (lf 2089087) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104730989123407855654) (lf 14227767303) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7969930299079227113608) (lf 122060556402848)) (node (node (lf 2885984291) (lf 3473689) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276699) (lf 136349643374616) (lf 105015911276699) (lf 105015911276699)) (lf 16174948559) (lf 128108608413863)))) (node (node (node (node (lf 1204359) (lf 66528037642313) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 3195179) (lf 11611185315) (lf 11611185315)) (node (lf 68723570810909) (lf 116560447045686) (lf 68723570810909) (lf 68723570810909)) (lf 14698602707)) (node (node (lf 927837191354318982) (lf 1957999) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 3318163) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 96716463925156082222497824) (lf 136354072559706) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 14564384969)) (node (node (lf 118209782161559) (lf 15168323762) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170915) (lf 12214255621) (lf 12148170915) (lf 12148170915)) (lf 98531217785703672605851654) (lf 16980353237)) (node (node (lf 10805813403) (lf 8121098305) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 10200743953) (lf 66524279136309) (lf 66524279136309)) (lf 1679437) (lf 8634112179769926238370))) (node (node (node (lf 1105927) (lf 15638241481) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 3522871) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100905971885) (lf 126456320278586) (lf 139100905971885) (lf 139100905971885)) (lf 51132995510293)) (node (node (lf 12013707411) (lf 140203773485287) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 3178861) (lf 12684992677) (lf 12684992677)) (node (lf 4765294659) (lf 16913350780) (lf 4765294659) (lf 4765294659)) (lf 9150562459341049888920)) (node (node (lf 48932092846103) (lf 8120901689) (lf 48932092846103) (lf 48932092846103)) (node (lf 93089501971846011145191444) (lf 15435874309) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1646665) (lf 14967070927)) (node (node (lf 4228112407) (lf 3514795) (lf 4228112407) (lf 4228112407)) (node (lf 12416639129) (lf 14630469649) (lf 12416639129) (lf 12416639129)) (lf 15906611405) (lf 128108474425509))) (node (node (node (lf 630801) (lf 1071985919098699946) (lf 630801) (lf 630801)) (node (lf 12416589991) (lf 3359043) (lf 12416589991) (lf 12416589991)) (node (lf 69823216705583) (lf 139650862661696) (lf 69823216705583) (lf 69823216705583)) (lf 52232641470487)) (node (node (lf 83417800140907063963435012) (lf 7584211025) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 3375481) (lf 16040468655) (lf 16040468655)) (lf 46734143692867) (lf 121510733373595)) (node (node (lf 7969822190145161576596) (lf 8389615725) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 828761849185206420) (lf 10200743943) (lf 828761849185206420) (lf 828761849185206420)) (lf 128107132035271) (lf 14967087321)) (node (node (lf 10625612834976808796176) (lf 3260687) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 33539064487963) (lf 98966247473176) (lf 33539064487963) (lf 33539064487963)) (lf 14966972619) (lf 57731273252903))) (node (node (node (lf 918828892453732484) (lf 130307900350637) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1044936280432230536) (lf 3473749) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 140200551866551) (lf 131955623329876) (lf 140200551866551) (lf 140200551866551)) (lf 999917328870719638)) (node (node (lf 1237015) (lf 1085498367650955440) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 3383707) (lf 16174686381) (lf 16174686381)) (lf 125907840344261) (lf 68725718605853)) (node (node (lf 120409073885339) (lf 115457101795695841518534718) (lf 120409073885339) (lf 120409073885339)) (node (lf 93696104730988573316399126) (lf 14630469639) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8560262142083443753096) (lf 1859683)) (node (node (lf 6644129827) (lf 3195163) (lf 6644129827) (lf 6644129827)) (node (lf 855787295844221098) (lf 102266661453876) (lf 855787295844221098) (lf 855787295844221098)) (lf 16174948553) (lf 1071984270166999238)))) (node (node (node (node (lf 1597587) (lf 15638257893) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 3211569) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187741) (lf 126456051843126) (lf 106115557187741) (lf 106115557187741)) (lf 14698569875)) (node (node (lf 401425) (lf 69826438291535) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 3375461) (lf 3020251173) (lf 3020251173)) (node (lf 106115691389089) (lf 15705342052) (lf 106115691389089) (lf 106115691389089)) (lf 119311441666201)) (node (node (lf 118209782210711) (lf 8121147447) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 12885426181) (lf 12282388627) (lf 12282388627)) (lf 118211393167559) (lf 139103053717709)) (node (node (lf 10805813397) (lf 3195139) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542169) (lf 12214255633) (lf 35737953542169) (lf 35737953542169)) (lf 6241755205) (lf 59930162520101))) (node (node (node (lf 581639) (lf 16712016073) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 3391803) (lf 12282355879) (lf 12282355879)) (node (lf 9298010295745849426076) (lf 138550948364346) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 12544200348022960848916)) (node (node (lf 14161207443) (lf 140203773485231) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 3285391) (lf 1433647) (lf 1433647)) (node (lf 5033746499) (lf 139654083887216) (lf 5033746499) (lf 5033746499)) (lf 51133398278171)) (node (node (lf 84628054252200188107210760) (lf 16712007864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11363464594523139899412) (lf 16107044869) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 57729259970569) (lf 17114587351)) (node (node (lf 12819112095) (lf 3211529) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703129) (lf 15435874321) (lf 106115288703129) (lf 106115288703129)) (lf 6376005711) (lf 130307766132901))) (node (node (node (lf 368669) (lf 62129722662957) (lf 368669) (lf 368669)) (node (lf 15637733513) (lf 3408201) (lf 15637733513) (lf 15637733513)) (node (lf 96114251527134608588390430) (lf 125357748158536) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 103367511432038939215052822)) (node (node (lf 99516339626131) (lf 132507192107217) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 3473785) (lf 12819226791) (lf 12819226791)) (lf 46734412161093) (lf 120410684874907)) (node (node (lf 1269787) (lf 14020088513050138345532) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 12214255623) (lf 34638441930775) (lf 34638441930775)) (lf 119311039013061) (lf 14967054497)) (node (node (lf 10805829785) (lf 3195157) (lf 10805829785) (lf 10805829785)) (node (lf 94905178115550791936065562) (lf 109961363914776) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16040845519) (lf 108203214782563847118798886))) (node (node (node (lf 385055) (lf 132507057823949) (lf 385055) (lf 385055)) (node (lf 1342097980676988962) (lf 3408215) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 140200551833759) (lf 119861129461846) (lf 140200551833759) (lf 140200551833759)) (lf 48934106603545)) (node (node (lf 47830836387863) (lf 974931) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 57349) (lf 1466419) (lf 1466419)) (lf 8412634141899923931268) (lf 12839492372788972978204)) (node (node (lf 120409073868947) (lf 17114579134) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 15435874311) (lf 105015777091735) (lf 105015777091735)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 15235063971) (lf 3211553) (lf 15235063971) (lf 15235063971)) (node (lf 855786745484361882) (lf 117659824472116) (lf 855786745484361882) (lf 855786745484361882)) (lf 6107603027) (lf 1071984270166769830))))) (node (node (node (node (node (lf 548869) (lf 57731273498697) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 3260709) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064504349) (lf 131953475846196) (lf 33539064504349) (lf 33539064504349)) (lf 5839151123)) (node (node (lf 1695889) (lf 139104127590573) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 3359067) (lf 129204227498147) (lf 129204227498147)) (node (lf 9371810785588483047582) (lf 136353804124246) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 48933972287513)) (node (node (lf 84023517438318590189256710) (lf 811091) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 1187845) (lf 3959873587) (lf 3959873587)) (lf 47833655337027) (lf 14832853149)) (node (node (lf 1946378261) (lf 8523849793) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552530070) (lf 16107233392) (lf 855785096552530070) (lf 855785096552530070)) (lf 120410416439491) (lf 15369789635))) (node (node (node (lf 172037) (lf 16712016103) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 3506485) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021037) (lf 139650191573046) (lf 139100906021037) (lf 139100906021037)) (lf 48933972369429)) (node (node (lf 1712273) (lf 132507192090831) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 3539301) (lf 11879686315) (lf 11879686315)) (node (lf 7121298999747529801888) (lf 15705358438) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 136903762026697)) (node (node (lf 7896026205551422750854) (lf 7986798647) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538930286643) (lf 14228168788) (lf 33538930286643) (lf 33538930286643)) (lf 127008023044291) (lf 69825364451415)) (node (node (lf 14832607389) (lf 3293443) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719541) (lf 12886089792) (lf 106115288719541) (lf 106115288719541)) (lf 14832738507) (lf 13134568226422340206660))) (node (node (node (lf 1122313) (lf 130307900137643) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 3162431) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356211759) (lf 119859653066816) (lf 35738356211759) (lf 35738356211759)) (lf 990910679573217476)) (node (node (lf 29138736029715) (lf 8855513644349823500462) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 3359091) (lf 4228243499) (lf 4228243499)) (lf 15235326147) (lf 104576584825608357357895706)) (node (node (lf 88520954912905) (lf 8523849851) (lf 88520954912905) (lf 88520954912905)) (node (lf 99517816152213) (lf 16912523388) (lf 99517816152213) (lf 99517816152213)) (lf 99135754527527676485877768) (lf 140202699612375)) (node (node (lf 12819095703) (lf 3244301) (lf 12819095703) (lf 12819095703)) (node (lf 12953526425) (lf 16107315312) (lf 12953526425) (lf 12953526425)) (lf 7449731143) (lf 1044961022799544484))) (node (node (node (lf 1679505) (lf 13429788193594314162220) (lf 1679505) (lf 1679505)) (node (lf 15637880997) (lf 3342667) (lf 15637880997) (lf 15637880997)) (node (lf 106115691372719) (lf 138551887888456) (lf 106115691372719) (lf 106115691372719)) (lf 122609976631447)) (node (node (lf 117110136316053) (lf 132507057856721) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126800) (lf 3375485) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 112713432342723) (lf 990912328639266970)) (node (node (lf 50031738707987) (lf 139104060407996) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 12886007872) (lf 34638307581975) (lf 34638307581975)) (lf 128106595131529) (lf 14564335777)) (node (node (lf 12953329817) (lf 3277079) (lf 12953329817) (lf 12953329817)) (node (lf 103916399648923) (lf 126454038577176) (lf 103916399648923) (lf 103916399648923)) (lf 14027448525) (lf 128108608643271)))) (node (node (node (node (lf 1204357) (lf 66528037642341) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 3227943) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221977629) (lf 102266795671606) (lf 35738221977629) (lf 35738221977629)) (lf 14698586323)) (node (node (lf 1433759) (lf 9298240007368015970476) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 3195229) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362592317) (lf 126458467762266) (lf 4362592317) (lf 4362592317)) (lf 119311441764553)) (node (node (lf 118207768879251) (lf 1859795) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840787) (lf 10201636888) (lf 3959840787) (lf 3959840787)) (lf 56630687899719) (lf 139103053766861)) (node (node (lf 4093878293) (lf 8389599345) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 16912539772) (lf 1515577) (lf 1515577)) (lf 981897982156300482) (lf 15504007331))) (node (node (node (lf 1220741) (lf 16175145189) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 3424567) (lf 56628540203047) (lf 56628540203047)) (node (lf 139101174472885) (lf 117660227125306) (lf 139101174472885) (lf 139101174472885)) (lf 51133264076869)) (node (node (lf 5570256915) (lf 132507192058031) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 3457383) (lf 11879686309) (lf 11879686309)) (node (lf 869299194036617376) (lf 139653412798566) (lf 869299194036617376) (lf 869299194036617376)) (lf 14564270233)) (node (node (lf 31338296188951) (lf 8121147481) (lf 31338296188951) (lf 31338296188951)) (node (lf 33538661834773) (lf 14630821978) (lf 33538661834773) (lf 33538661834773)) (lf 8486466154191170060422) (lf 69825364418591)) (node (node (lf 4228128799) (lf 3416479) (lf 4228128799) (lf 4228128799)) (node (lf 12953526455) (lf 14228267092) (lf 12953526455) (lf 12953526455)) (lf 15906513101) (lf 13134568226422339960868))) (node (node (node (lf 7379382255801213173892) (lf 1071986469458690218) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416508069) (lf 3440961) (lf 12416508069) (lf 12416508069)) (node (lf 34638576148527) (lf 131954281152576) (lf 34638576148527) (lf 34638576148527)) (lf 990909030104334484)) (node (node (lf 46731190542357) (lf 1974385) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 3506547) (lf 11879702699) (lf 11879702699)) (lf 14161633475) (lf 122610379350171)) (node (node (lf 101715631349897) (lf 8523833403) (lf 101715631349897) (lf 101715631349897)) (node (lf 103915996881045) (lf 1187847) (lf 103915996881045) (lf 103915996881045)) (lf 128106595147973) (lf 140202699579599)) (node (node (lf 1318945) (lf 3162383) (lf 1318945) (lf 1318945)) (node (lf 9150449853405433594008) (lf 16912621692) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14966989007) (lf 57731273482311))) (node (node (node (lf 1417373) (lf 132507057873069) (lf 1417373) (lf 1417373)) (node (lf 1044936280432230564) (lf 3375445) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 140200686117023) (lf 125358553464916) (lf 140200686117023) (lf 140200686117023)) (lf 999917878962176150)) (node (node (lf 7822230218758660702340) (lf 1085498367919587504) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686383) (lf 3473789) (lf 16174686383) (lf 16174686383)) (lf 125907840311491) (lf 68725718605909)) (node (node (lf 120407194837147) (lf 8523735135) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123407855638) (lf 14228185172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8560226109437932765320) (lf 122060556337312)) (node (node (lf 6644080675) (lf 3490073) (lf 6644080675) (lf 6644080675)) (node (lf 105015911211163) (lf 138548666662936) (lf 105015911211163) (lf 105015911211163)) (lf 14027432137) (lf 131407143526599)))) (node (node (node (node (lf 1335431) (lf 132506789404901) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 3244331) (lf 12148056227) (lf 12148056227)) (node (lf 95509714830349899919622172) (lf 117659958689846) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 14430134467)) (node (node (lf 1187857) (lf 69826572574823) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 3342687) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 106115691421881) (lf 138553095848026) (lf 106115691421881) (lf 106115691421881)) (lf 16711885015)) (node (node (lf 100615985488019) (lf 8523817079) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 12214902838) (lf 12148170899) (lf 12148170899)) (lf 113812943986883) (lf 14832803997)) (node (node (lf 10537361557) (lf 1729451534465237056) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558553) (lf 10201735192) (lf 35737953558553) (lf 35737953558553)) (lf 5167996997) (lf 1876069))) (node (node (node (lf 73735) (lf 136905372803273) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 3178809) (lf 11745419427) (lf 11745419427)) (node (lf 139100905971869) (lf 15704997946) (lf 139100905971869) (lf 139100905971869)) (lf 12544200349672429731908)) (node (node (lf 14161191059) (lf 131407411994831) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 3244397) (lf 15906218149) (lf 15906218149)) (node (lf 5033730115) (lf 17047568510) (lf 5033730115) (lf 5033730115)) (lf 1794139)) (node (node (lf 84628054144109948558278664) (lf 13872496543862660726840) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11363464596172608782372) (lf 15436128358) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 40136939708425) (lf 17114587355)) (node (node (lf 6375596055) (lf 3547567) (lf 6375596055) (lf 6375596055)) (node (lf 16711622839) (lf 14630920282) (lf 16711622839) (lf 16711622839)) (lf 8707854109071898132676) (lf 130307497681093))) (node (node (node (lf 237573) (lf 1941613) (lf 237573) (lf 237573)) (node (lf 15637815463) (lf 3342661) (lf 15637815463) (lf 15637815463)) (node (lf 69823216705567) (lf 116561655005256) (lf 69823216705567) (lf 69823216705567)) (lf 103367511432038939215151174)) (node (node (lf 83418980732527781374738436) (lf 7584194665) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 3408249) (lf 11745452199) (lf 11745452199)) (lf 55530236715075) (lf 122610245066955)) (node (node (lf 7969822186296669536392) (lf 8389501021) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846776247694688404) (lf 10201653272) (lf 846776247694688404) (lf 846776247694688404)) (lf 114912455614601) (lf 14967087313)) (node (node (lf 106113677910173) (lf 3293455) (lf 106113677910173) (lf 106113677910173)) (node (lf 67624193450011) (lf 100065759117336) (lf 67624193450011) (lf 67624193450011)) (lf 16040714443) (lf 56631493189671))) (node (node (node (lf 253969) (lf 139104127639757) (lf 253969) (lf 253969)) (node (lf 1044936280432214152) (lf 3490133) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 140200551866543) (lf 136353669906516) (lf 140200551866543) (lf 140200551866543)) (lf 1777753)) (node (node (lf 30238247673875) (lf 1085497268139327664) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607917) (lf 3408255) (lf 132504104607917) (lf 132504104607917)) (lf 125908377215173) (lf 68725718556749)) (node (node (lf 102815008776339) (lf 140203773386943) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091763) (lf 14630838362) (lf 105015777091763) (lf 105015777091763)) (lf 1663051) (lf 6913040483)) (node (node (lf 11208532131) (lf 3244315) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844221082) (lf 105565196386356) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855378520966094717072) (lf 1071984270166999206)))) (node (node (node (node (lf 1597603) (lf 136905372803303) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 3375413) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472891) (lf 15704965174) (lf 139101174472891) (lf 139101174472891)) (lf 8043744303020015894674)) (node (node (lf 663569) (lf 69826438291503) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 3391845) (lf 7315234859) (lf 7315234859)) (node (lf 106115691323553) (lf 131956697071716) (lf 106115691323553) (lf 106115691323553)) (lf 136903762043033)) (node (node (lf 6715326495144419672198) (lf 8523800679) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824099) (lf 12885991488) (lf 12550824099) (lf 12550824099)) (lf 127007486189767) (lf 139103053717661)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023605) (lf 12215001142) (lf 66524816023605) (lf 66524816023605)) (lf 7315497029) (lf 55531981545509))) (node (node (node (lf 1122439) (lf 9150666052579048063176) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 3440955) (lf 15503581351) (lf 15503581351)) (node (lf 9298023808193998979228) (lf 139650460008506) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 12544200349672429617172)) (node (node (lf 12013756563) (lf 140203773452495) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 3309935) (lf 3288719403) (lf 3288719403)) (node (lf 97322144410151951708749891) (lf 138555109113976) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 52232909905947)) (node (node (lf 84628054252200188107194376) (lf 16711876792) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11363464596172608667668) (lf 16107217008) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135754527527676485877828) (lf 14967038111)) (node (node (lf 14966595743) (lf 3227913) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184565) (lf 15436226662) (lf 136902151184565) (lf 136902151184565)) (lf 7449747535) (lf 128108474179749))) (node (node (node (lf 630829) (lf 68727060930605) (lf 630829) (lf 630829)) (node (lf 12416589989) (lf 3457353) (lf 12416589989) (lf 12416589989)) (node (lf 106115691405495) (lf 126457259802696) (lf 106115691405495) (lf 106115691405495)) (lf 103367511432038389123694614)) (node (node (lf 117108525670547) (lf 132507192107185) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 3506553) (lf 16040452263) (lf 16040452263)) (lf 55530505183301) (lf 999920078253867210)) (node (node (lf 32437539397651) (lf 139104127525053) (lf 32437539397651) (lf 32437539397651)) (node (lf 31339772698647) (lf 12214919222) (lf 31339772698647) (lf 31339772698647)) (lf 128107132035269) (lf 14966988961)) (node (node (lf 12953329823) (lf 3227925) (lf 12953329823) (lf 12953329823)) (node (lf 105016045559987) (lf 116558433779736) (lf 105016045559987) (lf 105016045559987)) (lf 8781650092566125297862) (lf 108203214755541699262988326))) (node (node (node (lf 647215) (lf 132507057823917) (lf 647215) (lf 647215)) (node (lf 96218878664867) (lf 3424599) (lf 96218878664867) (lf 96218878664867)) (node (lf 7084410014100092207262) (lf 125358687682646) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 66526426882121)) (node (node (lf 47832447000599) (lf 974899) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 1105925) (lf 3691421747) (lf 3691421747)) (lf 8412670170696942895236) (lf 12839492372788570325020)) (node (node (lf 837756402579759250) (lf 140203706269886) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642841255) (lf 15436144742) (lf 105015642841255) (lf 105015642841255)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 11476983971) (lf 3244321) (lf 11476983971) (lf 11476983971)) (node (lf 1548349) (lf 119858847760436) (lf 1548349) (lf 1548349)) (lf 5704933443) (lf 1071983720075411622))))) (node (node (node (node (node (lf 286739) (lf 66528037642343) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3309861) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 136351522422836) (lf 68723570860085) (lf 68723570860085)) (lf 6107586627)) (node (node (lf 1302663) (lf 9298240007368016167116) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 3391835) (lf 129205167038635) (lf 129205167038635)) (node (lf 9371806279240076607646) (lf 138552827412566) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 66526426865689)) (node (node (lf 84023517546408279781031942) (lf 811059) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405347) (lf 1089553) (lf 3691405347) (lf 3691405347)) (lf 56629748359235) (lf 121510733455565)) (node (node (lf 6241361947) (lf 8523817073) (lf 6241361947) (lf 6241361947)) (node (lf 828762948696850582) (lf 16643981319) (lf 828762948696850582) (lf 828762948696850582)) (lf 129206509461699) (lf 15369789603))) (node (node (node (lf 303109) (lf 15638257865) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 3522869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021021) (lf 105565599039546) (lf 139100906021021) (lf 139100906021021)) (lf 51132995625029)) (node (node (lf 1812111379) (lf 132507192090799) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 3359079) (lf 11611234469) (lf 11611234469)) (node (lf 869299194305118384) (lf 131956831289446) (lf 869299194305118384) (lf 869299194305118384)) (lf 119311307448473)) (node (node (lf 1253401) (lf 7986667575) (lf 1253401) (lf 1253401)) (node (lf 31339638579237) (lf 14362001413) (lf 31339638579237) (lf 31339638579237)) (lf 127008023109831) (lf 52232909938719)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416639157) (lf 13422362641) (lf 12416639157) (lf 12416639157)) (lf 15906480331) (lf 13134568226422340206628))) (node (node (node (lf 9739988966106397196292) (lf 131407411765419) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 3350935) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356211743) (lf 125357211287616) (lf 35738356211743) (lf 35738356211743)) (lf 8117540287063797563540)) (node (node (lf 46730922074131) (lf 9372026984762365821102) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 3391859) (lf 7449468971) (lf 7449468971)) (lf 13624729795) (lf 104576584825607806998102042)) (node (node (lf 101715631349909) (lf 8389615707) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447589) (lf 17046683653) (lf 103916265447589) (lf 103916265447589)) (lf 99135754527527676485861384) (lf 122610245099679)) (node (node (lf 14966579351) (lf 3260685) (lf 14966579351) (lf 14966579351)) (node (lf 16711688377) (lf 16643981329) (lf 16711688377) (lf 16711688377)) (lf 7449862223) (lf 1062975421309026468))) (node (node (node (lf 1286277) (lf 132507057873125) (lf 1286277) (lf 1286277)) (node (lf 12416589961) (lf 3178833) (lf 12416589961) (lf 12416589961)) (node (lf 106115691372703) (lf 139651399532616) (lf 106115691372703) (lf 106115691372703)) (lf 118211661586583)) (node (node (lf 117110136348821) (lf 132507057660081) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 3391869) (lf 106114751783085) (lf 106114751783085)) (lf 117111478853827) (lf 999919527894007962)) (node (node (lf 10404224882845128286226) (lf 139104060407996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 65425170161687) (lf 13422362631) (lf 65425170161687) (lf 65425170161687)) (lf 128107668971721) (lf 122060556402896)) (node (node (lf 7084274890716363292816) (lf 3375385) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399583387) (lf 15704719384) (lf 103916399583387) (lf 103916399583387)) (lf 14027448521) (lf 131407277777095)))) (node (node (node (node (lf 1335429) (lf 62129454227529) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 3260711) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 68723839311925) (lf 105565330604086) (lf 68723839311925) (lf 68723839311925)) (lf 14295916739)) (node (node (lf 1695903) (lf 9298226494919463764140) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 3277149) (lf 129205167022243) (lf 129205167022243)) (node (lf 4362592289) (lf 15705260122) (lf 4362592289) (lf 4362592289)) (lf 136903762043093)) (node (node (lf 100615985504407) (lf 1859763) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 12080021509) (lf 12282405043) (lf 12282405043)) (lf 56630687883331) (lf 139103053766813)) (node (node (lf 6241361941) (lf 8389599297) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558581) (lf 17046683655) (lf 35737953558581) (lf 35737953558581)) (lf 1053955576194228418) (lf 15772442819))) (node (node (node (lf 1351813) (lf 136904835899593) (lf 1351813) (lf 1351813)) (node (lf 10846928735012479320070) (lf 3473719) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 139101174472877) (lf 119859250413626) (lf 139101174472877) (lf 139101174472877)) (lf 51133264076821)) (node (node (lf 10134659219) (lf 140203907735759) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 3506535) (lf 12685025453) (lf 12685025453)) (node (lf 869298094524989600) (lf 16108044400) (lf 869298094524989600) (lf 869298094524989600)) (lf 16711884953)) (node (node (lf 48930482233367) (lf 8121147449) (lf 48930482233367) (lf 48930482233367)) (node (lf 29140480991253) (lf 15301640197) (lf 29140480991253) (lf 29140480991253)) (lf 8486466157489772093574) (lf 12913288357382577569822)) (node (node (lf 6375612447) (lf 3449251) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719513) (lf 14362001425) (lf 106115288719513) (lf 106115288719513)) (lf 14832738501) (lf 130307766132963))) (node (node (node (lf 237585) (lf 1071986469458493610) (lf 237585) (lf 237585)) (node (lf 11208532105) (lf 3522881) (lf 11208532105) (lf 11208532105)) (node (lf 34638576148511) (lf 136352327729216) (lf 34638576148511) (lf 34638576148511)) (lf 990910679573102740)) (node (node (lf 46732801155093) (lf 7584211053) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 3539315) (lf 11879702695) (lf 11879702695)) (lf 8338874188302428700867) (lf 121510733439179)) (node (node (lf 6789122479188201341064) (lf 8255135803) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163571364) (lf 1105937) (lf 846777897163571364) (lf 846777897163571364)) (lf 110514274869385) (lf 140202699579551)) (node (node (lf 35736342749209) (lf 3211535) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 17046683665) (lf 1531963) (lf 1531963)) (lf 16040730831) (lf 57731273482279))) (node (node (node (lf 1679517) (lf 139104127639781) (lf 1679517) (lf 1679517)) (node (lf 1044931881714614408) (lf 3391829) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 105015911309487) (lf 126458065109076) (lf 105015911309487) (lf 105015911309487)) (lf 972895731106496662)) (node (node (lf 7822230220957683957892) (lf 8892402629997261095088) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 3539325) (lf 132504104607919) (lf 132504104607919)) (lf 125908377182403) (lf 51133398294557)) (node (node (lf 102814874558611) (lf 8523735103) (lf 102814874558611) (lf 102814874558611)) (node (lf 93696104703966975552176150) (lf 14362001415) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8560262138234951729288) (lf 122060287901856)) (node (node (lf 2886000675) (lf 3522841) (lf 2886000675) (lf 2886000675)) (node (lf 102816351084699) (lf 139648178307096) (lf 102816351084699) (lf 102816351084699)) (lf 132505178579145) (lf 127008828350631)))) (node (node (node (node (lf 1597575) (lf 136904835916005) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 3260715) (lf 15369281699) (lf 15369281699)) (node (lf 106115557187765) (lf 119858981978166) (lf 106115557187765) (lf 106115557187765)) (lf 14430134419)) (node (node (lf 139273) (lf 62129856897103) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 3514795) (lf 1417261) (lf 1417261)) (node (lf 106115691421873) (lf 139652607492186) (lf 106115691421873) (lf 106115691421873)) (lf 14564384921)) (node (node (lf 118208171532435) (lf 8121147495) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550856883) (lf 12482723845) (lf 12550856883) (lf 12550856883)) (lf 118210990497987) (lf 16980353229)) (node (node (lf 12684861595) (lf 3162371) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023607) (lf 12080021521) (lf 66524816023607) (lf 66524816023607)) (lf 5436448837) (lf 57731139264549))) (node (node (node (lf 188423) (lf 16712081641) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 3211577) (lf 12282290339) (lf 12282290339)) (node (lf 7084401006900703232156) (lf 131953878499386) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12544200349672429731860)) (node (node (lf 10403111059) (lf 131407411994799) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 3309933) (lf 15906349229) (lf 15906349229)) (node (lf 5570601027) (lf 136355548954736) (lf 5570601027) (lf 5570601027)) (lf 67626341212251)) (node (node (lf 84628054252200188107210772) (lf 136904835801273) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363464596172608782356) (lf 1916933) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 57729259986953) (lf 14967070879)) (node (node (lf 10805829787) (lf 3383707) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297241) (lf 15301640209) (lf 136901614297241) (lf 136901614297241)) (lf 1695823) (lf 125909316706469))) (node (node (node (lf 368645) (lf 68727060930661) (lf 368645) (lf 368645)) (node (lf 12416508041) (lf 3162439) (lf 12416508041) (lf 12416508041)) (node (lf 69823216672815) (lf 117661166649416) (lf 69823216672815) (lf 69823216672815)) (lf 103367511432038939215151126)) (node (node (lf 99516071190675) (lf 111225344864161882050265136) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 3424633) (lf 12819226795) (lf 12819226795)) (lf 55530505150531) (lf 122610245066907)) (node (node (lf 7969822190145161576584) (lf 8389500989) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163456660) (lf 12080021511) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107668906183) (lf 14967087265)) (node (node (lf 10805829789) (lf 3326223) (lf 10805829789) (lf 10805829789)) (node (lf 94905178124558541550665770) (lf 102264782405656) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14966972615) (lf 61029808136231))) (node (node (node (lf 385041) (lf 139104127639725) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 3539285) (lf 1400875) (lf 1400875)) (node (lf 140200551866527) (lf 138552693194836) (lf 140200551866527) (lf 140200551866527)) (lf 48934106603593)) (node (node (lf 47830433718291) (lf 1007735) (lf 47830433718291) (lf 47830433718291)) (node (lf 16174817457) (lf 3441023) (lf 16174817457) (lf 16174817457)) (lf 125908377247941) (lf 68725718556701)) (node (node (lf 120407194820755) (lf 17114710238) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107957927) (lf 15301640199) (lf 101717107957927) (lf 101717107957927)) (lf 50033081278531) (lf 6778806339)) (node (node (lf 11476967587) (lf 3277083) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844155546) (lf 109963242962996) (lf 855787295844155546) (lf 855787295844155546)) (lf 1728595) (lf 8781695141208057757862)))) (node (node (node (node (lf 873787397950718084) (lf 132506789404873) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148121765) (lf 3391797) (lf 12148121765) (lf 12148121765)) (node (lf 103916399665325) (lf 131953610063926) (lf 103916399665325) (lf 103916399665325)) (lf 1744981)) (node (node (lf 1187977) (lf 13503584177088541343790) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 3424613) (lf 4094009381) (lf 4094009381)) (node (lf 106115557171361) (lf 136354743648356) (lf 106115557171361) (lf 106115557171361)) (lf 14564368585)) (node (node (lf 7895918115861830975622) (lf 8523800663) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 13422362629) (lf 12550824083) (lf 12550824083)) (lf 127008023060679) (lf 9298154428528259072156)) (node (node (lf 14832378013) (lf 3227907) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119897) (lf 12482723857) (lf 66524279119897) (lf 66524279119897)) (lf 7315628109) (lf 59930430971973))) (node (node (node (lf 1237127) (lf 131407546245347) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 3506491) (lf 15503646887) (lf 15503646887)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (lf 121510599237829)) (node (node (lf 14161240211) (lf 140203773452463) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 3342703) (lf 3288719399) (lf 3288719399)) (node (lf 13356277955) (lf 139654620758136) (lf 13356277955) (lf 13356277955)) (lf 67626341195803)) (node (node (lf 88520954929301) (lf 136904768684216) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447603) (lf 16643981317) (lf 103916265447603) (lf 103916265447603)) (lf 99135164195684672269221896) (lf 17114587343)) (node (node (lf 10671579287) (lf 3326217) (lf 10671579287) (lf 10671579287)) (node (lf 12416622745) (lf 1916945) (lf 12416622745) (lf 12416622745)) (lf 5302214727) (lf 130307497435301))) (node (node (node (lf 9887797121271134814212) (lf 68726792429645) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879620745) (lf 3490121) (lf 11879620745) (lf 11879620745)) (node (lf 106115691405487) (lf 15705112648) (lf 106115691405487) (lf 106115691405487)) (lf 122610110882003)) (node (node (lf 117110136283283) (lf 132507192074449) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 3539321) (lf 16040583343) (lf 16040583343)) (lf 55531042054213) (lf 8191345281055680184474)) (node (node (lf 50031738724379) (lf 16980476124) (lf 50031738724379) (lf 50031738724379)) (node (lf 65424767508503) (lf 12482723847) (lf 65424767508503) (lf 65424767508503)) (lf 114912455598217) (lf 14832836817)) (node (node (lf 106113677893785) (lf 3162391) (lf 106113677893785) (lf 106113677893785)) (node (lf 105016045559979) (lf 117657945423896) (lf 105016045559979) (lf 105016045559979)) (lf 1712209) (lf 108203214782563847118569510))) (node (node (node (lf 9961593105864873607174) (lf 139104396091597) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 3473751) (lf 102816082665643) (lf 102816082665643)) (node (lf 9371810785588751548590) (lf 126458199326806) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 48934106505241)) (node (node (lf 47832446984211) (lf 1007715) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959857203) (lf 1089543) (lf 3959857203) (lf 3959857203)) (lf 8412670172895966150788) (lf 14832853205)) (node (node (lf 981871590655615122) (lf 140203706269886) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642841239) (lf 1916935) (lf 105015642841239) (lf 105015642841239)) (lf 120410282221763) (lf 13060754226330580041762)) (node (node (lf 12013854883) (lf 3293473) (lf 12013854883) (lf 12013854883)) (node (lf 35738222026805) (lf 125356405981236) (lf 35738222026805) (lf 35738222026805)) (lf 5704933395) (lf 1908841))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c7c28f86930cdd380659987ff04521fe43fa851f163e204c59d88a91bb937fe3ff81cd100e200c4058b3b165e2c7c6f78b1b1beb0bdc6fa4dfd885e01ca6facb0515fa008434985f311e61dbc3b888f50e721cf443d887d012601cc16f81a5095537be0e68dd78d26375a1b4c229025a06c407980551606000c0008afb06d22c4c08389df13c227944cc899d134627e44f98a0f02ce05a4117894f05920b0c2dc8b0f05fe368450e89b714720f5c1ff81d299c324d456a8ae9143e0ce22dcc30f074e0e1a1b4cb27025e04b40d880f30052009c012836306d20d942dc8b3f1b1220ec4188825163e2cbc59987751bea24046708dee9bf718e46fcc9b314e937de54e87a89beb1a546f9c029004e008c3d48a9b153a26dc4d68ac514b6242c2a185f71be3140c3374def964637b63d48deb8c7237a65508ac314e5379e53a8de5952e28926f1c3c7127537865748a6e9bbf0f0449f4ddb9a46288a2dccb27005200942dc8901126a376656a8dcf935a29bc31c8dcb99c22c8a6b2c94d168d3386305868b0cda1cec3988b4712962caa2dccb27024e35946e5822916062bec6e78b33045a376458f893515b626c452e8ddb0b7233826edc22d00ae0154001800113e6284c0b3827b126a2b4c4db8a391bb537764c48b469bb712441eb4dd99bb22c9a6eacdd50cd9376634981cd13262cec6ebc5f313121dbc6eac73b168d373e6e787f51312264c5a388a91675372e1148dcb1666374c597882d13262cea6e6c339161e36f61dc822304d9364e5798af09acb2c6c593822900aa2c0c013802500022bec6de8b1702ce27cc4ce89cf1b2635945998935045a374c56a8adb00fe2cbc4d689b1143e297419c85b9161e2c7c1dc84171ba1364e1148b0315f6364c6e5807f045a2cca6decb1b164e08a45828afd004e00940108dbd1b9a3594599893515a62b544db89ad1472287c1eb833907fa2c3c1dc8dd3165e088c6e8804d04e1374e3ba8dc69ba32bf40108223069e243c18a83130f8a13a400f4d658052008c6b28b1f126a2b6c4d88a5d0a86140c3fc8dcf8ee61e046e38b2e9b9b08a402a8b0315f6364c6e58b33045a01fc6b889cc9b9700a40128023103635945978b1f1b8e24d44828ad515b626b44d88a6f14ba18e42a18b230a06182c345866e9b9335845694dc78052009c3d48d351269370e3a286729b7b0b0c02a8b031ae236f26c9cd931b862cca6e2c50b0fb1370e0148027126a2b5456d89ad13622a7452e85b9163e20cc5978dc18eea1ea26dec057000636f26c9cd651b262c7a6dfca5d15862b6a6deca1104f535164b183f912c21c642d98d449b771a8449c4db995fa008418d8319003d08ce581800315f601fc11989d11b6f2b445064db587ae0ffc58d8db3876224ea6d8cd9b127536be58d8dad89220cf26d5c2ff067136a60b3894f02d1369e4db8a389b4b2b4c49a4da39ae227c26d0c2ff004e009419c4d9f876224f26cec51f1af1366e1de8d9986722c3a6cbc817127136562a18a5f9366297a6c9c5b914ba26c456d89349aef21bc4b04d658052009c0128d650a3e2b546bc89ad164629bc54e8639120a1ea46bb4d91922e24d26c7c5110caa171c3ec4d8d92e629f456c8af69b170ef449d4d898d2a24e26c1c51f0ff135966b28d829b0f2c7c28685429b0b248c30087230a2219526c1c935167d36061d28d6e9aff195428187f90ee6242a6bec5b9163d35ee2fd86389af3182c346866e9aef2cbc3c088190ff135d645488f29ae71a4c39d876e8667009c0128333126a34ce6998a1e9ae326644fc81d28b7300a401185b89adf10b42574d6d861e0eac1c34d6b903a24e26b4c42d1685359e21689608b73150c2dc85469acb147c41186990ff224343374a179576285a6b1c2ff080e0cd26b0caf3154d357e26f87a89abb1dd43d34d5b8d5e24f26a0c5a51a813566305868f0cd9355e3e287c30b6221f40394d558f8a1f0c2d884f89a9317646a44d53917e17640494d51851e214a6a7c239104a1fe26a6c8ab0125352e45088529a930b7c0494d478b160a3c00f4d45855601ca6a1c28907f535062d3895e9a7f24441f286e09a7b09fc1fb4d3b88ee11d40494d398f0e244a69bc8af12ed34d654e8d3395d22b52698c10101fe3392697ca2f1a5b2b0c5564d2b88ee1d3c4bf4d2987ea07243704d2782f61b82692c6e912c5348e4d88aa09a4303f41b64d1f8cae18dc689cd1314f1347642189609a370fa44894d198e961d240494d17935a287c19b4d158f12244a689c9b714d933e6005820d19f1344638680729a1f109c6784d0d863a0c7c00f4d0b909a214c15b85a700e5342667889609a0f0b6c1024d05917622e40494d03939e270e02f899d138534064cb800a99ff1e3c2c5885099fb034467dc00b19f3017c4cb8ae1138133de5698cf595e628a2679c80d0f4d33c643b887500e533be2c487490db933b6188841707e933ae4878cd299d3147c3354ce78b0a133a672c22b045a338e005807f13362b8c4e74ce1933a337e4e7807e99bb26bc5754cdb898a13044254cd98c2a185c00f4cd784721fe266ac1130cdd334e11f87f899a308541a94ccf84461f12666c39d181d332e637880718e53326608867d1829331e6628c0f073a2fc2662c393072e2fd2661ccc3193e32a44008cb69987330c64c88071939330e401880d194d) (ReplayFast.packedGroup 6 0x2bec7138e191636368c5898107076237344f08385161e267417d89111b720ce44f98a1f144a05a44d689b314b629d46bd8b230d1e24fc33787ff0a06145c7004da3963606c40798da31c6b2ccc710c8251bc5368e02a8b03000238845a384511b46059a6e8cb1f1ba22cba710c7cb1c41386659381cd01e62c1457e8e33168e38645044e33836201540008afb088611240b3810713e62b8c4f04e2786862c9c097812d03620154581800115f6123c7138d71820e35c44ef4e27836203cc1b08b3f163610fc0e6815b004e00947138b0f067228944d98a751c662d1c228898713022c5c59d8b43083a0bdc2554e339c562cac6bd8e149c6322a44bc4e2f93022d0a6facb2f1bea2c7a716c71b12bd389e58d83b91c4d38ae5828afd0c261d1437086e70ce6072c4bf84c70b4a1744682858e9c532ba45734e27963610fc0e6815b160a2bf402a8b0300022bec0e989f9133227344f8816708a211345a3807f0e7616dc0e584ad05d6024a505cd9314390d0e5938343167e08c4097812d01e6282c70f8b129c4b1a3c49e4e23875624f2710c1cd15fa28226bdc029004a35ea70fc3b51c3b1a5449e4a0b839a2c145058921124a2d1c70c8b329c371a3c49c4e198d2a1cec3b786710ed6172c28f85ab127220742fa4e17867228944d98a750c7238566bf8b229c23182c33785030a3e2c7c49c87ff0a853836305866e941737cc5878a0b1666381e4128dee9be7009c01282fd06720dac6f8ccf5143937be1e0893a9baf118c6764a0b8f96073457e8029004e1a545048b471416241c17e8b0f1bbe38344188837165e2cec3d48895153a1f6c6eac9ad1551282e013802506d628a44db8a1d06722c3c6ef8e0d107620c458f8b2f0eea37ca504c6950e761dbc33686710b96185449c883b0a550d0e5938231025e04b40d880f300aa000457d83431626041c4ef89e1133226744fc89f302ce05a45058a091665373618783a50709371e59d8b1f1b6b1a4c2f9876e9aff182c3458ce18e7619b2504c05516062822505cb2715fa015458180211416242417f8b0f0b7208dc66c81d3122e26245a382c30e7624d4336880b0d262c7a505c0551606282c0e94a2785ee12b2505c1cd1416201c4058b3b1bae2c7a505c91715fa00845078935046e2b4c1618cd9136e24142fd8aa716461f743458df08687246c0ad8055160600041a182fb120e242417e8305161e2c5c0b389f1133227e435f8b33141328240e946bf8d7e2c6c1dc841714162cbc111834e9417200c6e346bf858624d44038803131e2cec5978b4310f2108c4b042c38052009456a89ad14de18e4591860b0d160b0a1a1c91b039a0dac51489b7143a2b4c1a186bf1666282458d802115fa08e466c823d004e009419c8b0f0772282c5a38981130e2d0c59d842d141b0bdc2574a0b960a2bf4505874d0e9e024a505cb0515fa19cc29387f1012611b44be46bf9bfe24d21a1c9350ffe073457e8027004a008435f8b3314122c6c19c8e05161e2cbc1dc880d10222cec58f82f70a3e12bc13687f9068608541a6890d0f16030400f4a099bba1f4e39d87cf9326382c59d46bf926a1ffc0138025100e200c59d8b2f06d22c6c17b8dcc86d3202c58f88071bde2cea161c9891ba908c6097812d036203cc1b480fd141a0b0c1188903120223dc3ff8b13045200a401380250b722c3c19c8a1d144a26dc4d98a7914ea18e459186bf0caa140c3e98e0716651afe0ad87210d7e2cac329c60d19c10b0e5898229087e0e241d6848f163508c607981b1025a04bc1b480fd141a1ffc5898231167e08ce1da893a846303cc1b480fd162608c417d82290b720e2c1c38b0f075a0bfc58d8b1708e63772118c0f3036204b4097836901fa283448c87ff162608a40d880f300aa2c0c01380250006000457d85b9161e0ce450e89b7147229e45628af10ca608c45998a09141626644ce89f913e6059c0b486011afe1c8c11981d305860ffc1eb4653923206c45828afd00aa000c0008afb0f9e1f44403890b167618043298b2b02d225cc4f98b47133a282c11782bb1a3225dc4518b36941b2c4c11481cd02b62c1457e8027004a289c59f83b51ada0e1c1c48b0f05f6244418b8db9087e2c5c6da833d143e26b452d8e11166628344a6894f168e2cdc59584791a32384e2c586e69c2336e40148023104a33ac28185191c03150c58f4db5960a00841fe840707fe2d0c58d896112c612bc2d982f11b5f1c640394a0d80aa2c0c01380250006000457d833d143a26dc51c8a7907ae0b0c1178a0b141a26744d089f313a205a46c2807e944f2c4c1148919141e24d456a89ad143e289a670c6ff0dc1289e17d8027004a16e41c38b0f075a36ba507c027004a16e46708b0e934726d45134369845204b40d880f300aa000c0008afb164e0da43ff8e011626041c4f089e50b7226744d18b0f13e6283c0b38169045e08c417f894f05920b0c6ff8b3f1b4228744db8a391b6938061b48b27025e04b407983631c02383459f4e0f878e0bdc1394e0d8ffe3622705c8a912ed382645880929c031ffc1148dff1666380458d8e05165e204458f851f1c0f1fe43c48b369c0b1ffc0148027004a008c3c087f90fea140c28f8b1f10262cec17b88a91b7a2d1c5878339143e26b452d89810a7e2d0c2ef8e0390f223d2700cb331c0224343c08b2f1022)) (q (ReplayFast.packedGroup 6 0x366c49e4e598d3227fa507ce59168e08c45078b3e9cb319d47298b3f0d0e1a245918e55163d395e2f9883905ee23ca72ac60b160a2bf40108d790cda175c39e809305d626044c38b4316761c4c2f988390ee2191447a81e309e238d2729c6751c5d394641d8ddd878e25021afc0f30052009c012802311f623f4492835f123624845998b3f168e377409e89e9135a287c53783390c722c3c59183bd1c49377633a8d7f1bb937ce002815b1be639441c683991c3a2cfa54ecae9153939460148025004604f44f389e9136e26b45148a6f06d6242417e83050c722c3c58b8b23082e38e459f8e511bae2d1a728c023004a04f44f389b714520dac1828b1705f626046a28b429c731a3c7174df381e619d40998e2f167e1a1c3448b23163e37cc1188b469be7182c33a8e2f167e2c140108981130e2d0c59d8df30e2617cc58787710c8a10b40f184f112d238d644080729c5f0f1c49e4e15827a384656e8d99952e27b2096cb2701e604b46cc8b269bbb2c8c3428b1f0e76295a6ccc675160a2bf46ee8d99168e08c46bf8b3f16461a1449c8b1f10461cec5048671037635244bb4ddd8b7e36666cc8da993122cfa6ccc67515f32be45918685163e262c59d8d3b906a24e257ccafd1ab2182c49c866f0bae2b5e4c2898b16862cec41a881d0e2614ac25f864494af147c3384a4989e21912522ca2915e62922507c67513e127fe41d893893e324e441d8b1f0d0a38524d3c2311bb926564d78ad68f9b2b844f846fd93162cea118c6871c2904b65898395000a03cc0128023027a279c4f489eb136e26b44d88a2914de29740968231134e2d0c4c78b3f0f9a10fc014802500461bf41b588fb124a18e44ca8b328dfb2c1457e8029004a242418286fc934f10fc2448b1302b600a4012848f168e24844c4836b167e0bec48482fd060a18e45878b171646108c1fc8d5905ae0724242499596461a3c70846fd8c722c5c5918d3b0e9a3562118c0f306c6056c11889e9135a29bc247c029004a1cec6bf8b231af618e431e8b2b0bee1ba4370412d93ce26dc514848f025a1bf23e6c985168d04b60ad812d168e2484224836b05f60bf41828b0f1c9e2c5a247c363091d1bf65a189850b7f389c5a3448f825a08c65a38989167e1a54097c9e9135a287c0138025127a0f046cc412d960a2bf44bc897b0e9e123a002c1b102b603cc096812f046203f45898a0f16360014289c51308d211745a3894d162d144e5828afd0a262d0c4a38949128a2cac58b8b47062e0fec4bd838b05aa3462289cb0515fa144c58b894d129e2d1c59b8b2b12f225ec45d8d188a270c5c20e83f488b701540008da8868700a40118e49127624f459187ff0d4a2c7c2a1850d1c690cce42b88011ab9001658d8b13039a0154581800103a627e44fd89ff133226744d389cd13e2291452b8a8d15f2059c0b48601000a11a45a3872506662cfc1a18b43004e38e47228d63161d0d0e013802500fa2c3c17f8e50866711a45a38e2f039a11a45a3891f087e009c01287cd00fb10b418783a5095e0d3c1258386800b2c6c5898027004a001459f83b11a3a12a458783fd1c720cf2002cb13000a2d0c48c834313022d1a002c9190c022c6c589805900aa2c0c013802515f6254472a8b0f05fe394c19c83d1143a289419989b7136629e45428a751c921bf4002872508a61b0432a85bf00fd00164a88919000a2bec5a3845b132a25ec03e880710261c8428986549cab10b41d284a89ca724643008343168e1c9448c8027004a37343e6cb0f05fe0ce450e8a1f136e26b453c8ac515e22b5432a890b12e624d428187730f9a224c3ff87f31665394671c83389c9f108c1fa4e47862e0e12507c23101fa2c4c097812d02b603cc0138025141e2cfc7238b431c8a2c3c71c840f067939363508e4b876a24f2724c029004a351a723c0f3004e009471c8e45161e0ce419e82fb05fe0ff458b8d45960a00846a24e45805200940118d6d075624f449d86a10d561ffc5918b1f0bf218e453789ad14b6390e2a1850d047e2cca507ca0f046203f45898b0515fa26245a384791c7b11ec71e80929c8322bc71fc5eb11e138f639f897711722cda507c23102b604b409780fd1626283c5a38989167e03cc68e8b0f004e009471c833d06720ff41ff82fb07ea2c5a71cc029004a28944d98a75076a24f43508b231a8f17e431c4d1d861e0eac1c24a0f960a2bf44bd89790e82123e6828b3687ab242c50e8af315890d0e5828afd12f625e439f8741012622fc16e88b116660e2c59d880705f6283a118c1cd0362056c0798b0515fa0154581802100022bec5938343046210fc1ea8b1702ce27cc4ce89cf13c2041c2478b1b1a3a2d1c4a2894b08ae2d0c5958b3700fe107430985b707ea0fdc18f828d1a8e024c3a386e6891f123c118c343046204bc0968e389c771d0c2c486e69c572c1457e846b08da024c3a68b371a0a25da68ece2b1656253c4a38b1716862cdc20e83f71a3a25e271cc903120223dc59381b102b603cc02a8029004a000457d8e37168e35fc7138b230c7229b44db8a2906d62c4c083847313c22c5c4ce894f13e605a271bc94512962d0c59586130e061cc43704e278e7625ea70cc4eb0c893806582802112c6258438d871d1b4722140394343868610fc593812f025a06c407980550052009c01280230002) (ReplayFast.packedGroup 6 0xfea097cb27025e2cfc09982311635116e43d8072846303cc1188b470d122c7c3438b230cea39521b3c42d12c504ce0978b3f01e6269c593412f9b622c9c33a80f3025e27c45a3412f8cea03cc57c40058d862caa001c0f3004e0094011815b000a000c481812f01fa2c4c2898b1b02660d9c59f83a1027a27a44d68a1f06722c3c4c48931168d0d9e0ad8513163636544818027004a008c09e89e913d626b44d88a1f14ba0ce41b38b0e826704b4097c1b10006116c4f9899d13c2240400280f300520094011800115f62c9c0838133025e2cfc1cc813d1b9e27a2097c1330362000c22d89f3133a278457d8001020e2c9c002812f120223fc0148027004a0e341c88395161e2c6c6cd893b0d1e1a643ff883116462c7c59783659bd6357a097c90100520094011813d13d226b4537863916461a3c481812e82672c9c001815b01e604cc59f82311c6e2d1a099c00301e62c9c0998b1f107619d449c41338d0a372a001c00501e6000c07e8b13025a04cc1b28b3e9b8300a40138dc09c6713d43e0436586ca2c6c719838d073e2c3c721c30f160a2bf40108dcd0b7211942348467168e024c4c3898116762d0c17b842d00fa17ac1a781e304a2087c039887f11e938f643d88f49c670d946b48b1a9ba321e44b04d698046009409e89ed13662b744f489ad143e0eb46b48b0f1b4216fc58b4db990fe38d26b4c3ad123237342dc893508d208fc5a38b33130235a415d4dab88d237321b2c15b004e009401183a1027a27a44d68a1f13122d1c4988b0f131e36841b2833916862c5c1fe82fb1a89273e2f988f292630c3c5828afd0b720e9c11d8e3d0709059e66e8a208267000c07e8b13000a04b40798133071a059c5a38d95163611a44988389136e2a9c49d8825139e248c5994d95871a00a4011839b161e35b411f893b16661ffc41d8923163e273c2868d95155d361e66e8a7082cf03cc002800301fa2c4c0968133071a059c58d8931136e3436553891f127638843ff883b106e20c45998b1f16762cbc286889514cf1dd43ec49cf8ffe08a411f883b10622ccc58f8b2f0a1a26863ba87dc92630e3437eca5912760f4e3ff80290046388441d8d871665059e1c6893b106e1bf2099c025004604f44f589b114ba0d9c587836507fa04cc5a3816716360ec423484a70712095449d41338046009409e89eb136229741b38b0f06ca27a44d68a1f004e04cc58d83b10b7e2c5c1e983388b7f1174723448f847e1fd21b3c029004635b41d5893b0ffe20ec7218b1e82cf056c1fe8167162e0ffc7228b0e82cf0c5c23983f48267056c4c28b4302662c5c7228b0f07fe0d92099c3171a8a0ff42118365161d04b607e8b130cea1a047258b3e800700140d880f300aa000457d8b27025a0d6408389df13c226644ce8a6713e6059c0018133160a2bf40108367071a0e7c1d08b0f163616e411b823b061e373466c846908ce2d1c0498981130e2d0c59d842d0e7217ac17b834f0ce6094422bc5d911e50d9e0128023027a27a44f589ad1362287c5378a5d1b422c3c22b8b1b1b9a11a45a38981130e0d9c5a1445793122d1c0ad848e87e31d341e8c8bd12ed0d9e5828afd00b22c0c014802300420c3c6e683a5085a0e1c2328467069e024c0fa85b70e7233642f086730a06146c29f8b1e86b7147c3f942bb8ffe202c4018dd08267000c000805503622bec0968359020e27844ce89f302ce278c4d089d1164e03cc5828afd160619d409986870d1208c45918b1f168e182c6bc851f0cda175c28b8b330e7a36e404982bb00fe226c1ad843f1c660e141d68b1a86b72c1457e86750d0e2c8c305866d0d122c7c6bc85d70e7a024c3908231168e2454013802512e62bc44db8a1d06b611946e68dab161d0d6e1188b4713122c6a001c0550362000457d812d06b2041c4f0899d13e6059c593800501e62cfc001843f07a23474587835b06c20d960138025004604f419e8a0f13d10d6e0968b3f0cea392a001cb3f00aa06c40008afb025a0d6408389e1133a27cc0b38b27000a000c1ad8361871a38721afc2db01250d6e0128023027a27a44d68a1f1b422c3c15ec6951c45000e59f80550362000457d812d06b2041c4f0899d13e6059c50980050cea04cc6cf8675167e015c0018b1b1c462c3c6d082ff07fe287450f89b7135a28e452583d709260af413d412d964e00140d8815b01e600940118b13025a2c6c1af843f06b60d941b383611ca62cfc1f8813d13d226b450f85bf087e114458b8027004a0ce46768b0e87e310fc0ad80551606000457d86870d1208c45918b1f168e115c2288b1702ce27cc4ce89cf00fe16dc3058675160a2bf401380251af219b4281851f0a2e1cf4599809311360fc45878339143a26dc55389310fbd0fc657e80211a1a105c1f88289003e037c0604e53963637ce1e38e1c9b63394c58d4d9b877a24f2507cae9143d0d7e00280f300520094011835f1be608a41ae8363141e04f44f489eb13da26b44d889b3143e29bc52e8add1b362d1c6d88b3f0e7635fc59186391c0a17dc58f86930cd936c601480231cb22c7c6d887ff0a86140c39d86950ce136c601380251b61366e6cd8e5f167d398640589349cbf08a472f8b1f1c0b24d44058811166638145974e5f8d2600a40128e551646397631c8d7b0bee2cac72dc7310cd9366e34a8027004a))) (q (q (ReplayFast.packedGroup 6 0x38d26bdc2f7094d35c627487c49ad323d416988ea9acb0bc413a4d45846a09c2686c237070d3366488838494bb2b0c52e4b178e72146c3384b1391561fca587c245070d2bee6f08ad495f30acc0394ad7878624ea546cde10c79290e1c6893a93e726dc55387dc93e3228c4bb499d95b229f23e9cd130ca91f3e5798a78882b0f0c6ad42bb878624f2096c69d127901566b08a9a800b04b4599400181e6001459f800101fa2c4c02a839f07422c3c58d838d1c8504b66e08b2e80af088c41687c280ab000407e8b13000a2cfc48c80fb025a03cc5828afd05762c6c02a8b4708d2015c49a897b12f21d0439f8093116222fc59d8807166501f64bd89790e821cfc704405788d237345878027004a2b544d68a1f06720bec1d6838480ab2c6c02b80551606009c0128023130e260459d8b4300fa2c3c3e78b231c9229bc53a89ad136627a4512813d067a36840e9841513f62b8c52147cf8f9e2d0a03ec07d039a35a215dc001000a2cfc0968027004a008c4c7899316862cec15d8b0f0f9e2c8c7248a6f14ea26b44d989e9144a36b409e47cf8e26257c4348b3685772c1401082bb0e2e1c6403986bf91020f4e219896085772c14010896312be06ae21a84331a8904be28687d88003001459f80f3164e0004097838d073e0e641d08b0f16262c6c2df8dcd162e38ac6b2412f800203cc0968005167e2c9c0978b1b03562d1c7158e26835725344a2894b130e2c5c5a18b2b166e2cec20e88690e062592097c8f7004a008c0978989168e2be439d87d3027a2ccc0e686be825f240401480251bb1000e2348e26800303cc0968005167e2c9c00182bb162604bc58d839f00aa2c0c012802300022bec1e989ad13d204f40d58d7087a7287c6d08b1706d30eb42df412f873e00940118989168e0da457c812e86d300a4013802511f623f470b42bb800a2cfc1cf812d004e0094011891b05fa0ce450e8a1f144a26dc4d689b3145227a452d8ad514ea04f449a812d000a2cfc48d87ff01f203cc5828afd05762c6c1b48b471c4e10fc235846d06d6024c1148e05163e37fc28d8b33117a1fea1b4cb1b039a016402a8b03005200944c3898116762d0c0e989fb133a2a341b48b330f9e0f4c59147cf8052008c305868b0e263674337877113e22c7a1b4c7ff1006202c6fa42bb93120da46868b468007001459f800316260aec58d80f3161e2c9c6e68469168e2c1457e846708ca024c18783a5070e008411b8cd9130e260459d8b430bd60bdc2168739069e19cc1288d4911e50b0e111882d0f06219c3e142bb800a2cfc1d08b27025a03cc012802305762d1c161812f827a073439d812f0d7e1f3c59946bf922e24d44c9880b1b8d0b0e57c89171a190aee0028da8800703cc0968005167e2c3c07c82c316360e645938003160a2bf46bd8b470d7e2d0c21689630dd20aec599873b12ee25ec16f88bd08da024a15dc42d123600a401282bb126a374c56a8b2f135a380453789f28d7f0b0c58d8399164e01545818025004636c409e81cd03a61cec4fc8999139a263459d8e0b16661afc21f89b18772289a097cd7f16461cec014802500462b5456d89ad136229bc52e8ad7025d1afe0e6839912361afc6be8935131a202c59d8b1f0be635ca6bec39912362c0c57d8ad315aa2b6c4db89ad136228a45378a5d06d604bc6ff822d0d2635f403f4db1805200944f389e9136e26b451c8a6f1c4e10fc2318d7f162e2c8c18283d912b218f26bdc0f3025a001459f8b0f05862c6c1cc8b27004a008c6bd813d039a261c4c08b3b168610b46cac3b9141935ee014802513d226b4537898713022cec5a1842d1af62c8c692863c9af72c14010860b0d161c4c324896901ce36e26a2c87f00e50aee1dc82ba85870e6448d8b27004a008c4c48b4715f204f439d897711260b0c686c7d316650b0e1cc891b05860da449a42c392362b4c16189b70bee241455386730a0637fc3ec4af993d227b44d689b314de2b7449a812f0fa61a4c599880b163d2b5e34986390c7a2c7c2fb86e90ce61db44f8c5030bbe14fa4ebc311082e0d3a35fc39912360bec4838909060a1afc58b49ab87720bdc25243d38c7a35ec37d434380fe26ac4eb412f9afe04bc5914005800a03f4589812d01e60d0c1c68d95163600a4013893b07a638843ff883114b62ccc59789ad0eea37da37ec40707b10d0e09680f3000a03f458989f115ae2c6c37e8b0f076216fc58b82ff004e009419c8a1f144a26b44d98a5b14ea0d0a37ec00501fa2c4c079812d13e22b5c58d83b11b9a1bf423489b71a1a2d1a56bc027004a1a845918e45161e39245398a75136226cc5508a25067a0ce41fe840f07fe0bec4838b43162e2c140148027004235144b08963033221542d980730f56221459749f38c7a2c8a4f8ce4b1625269e487884c800b03cc59380050d2a269c5a3894b16560d863098e5a800b2c9c1b08b270d2a00147178b1a800b03cc001812d164e00145a389a7960a2bf439d8671127225ec4bb8d490fce06ec5044005934e2c8c4c58b3b12721ffc41a8b1f025e00a4012802314da29bc4db89ad150a27a452d813d0a86151c0e685030bbe19c433787710e421cc42fb86e90009269e3058d590cde175c6bf8b4712722bf456b4931897e14aa289c3ab127d04be01480251cb904b6096812e8463108c4b3413382f6) (ReplayFast.packedGroup 6 0x3b762688edd062a006c1d38ee91752137c5dc822306a53ba6052809f010a2d442b9856b104e14c276ec0a1013e02045a8811f024a0ea40ac4ead81e62ec40408b51018602bc0928e23179219e468fc5f91232347a746cbad176217e439086e9014a028404f808501022d44032806116121b2438f87511dba1d4c7788e8d1d5a03cc05d81251dce007c26484c30ad62ea433b8ee905760ea45e481591232030c68f4ee98142027c77483b302b13bae49a86571dc31f3c5694ead975a028404f8ead0cf219ec5e48b9502a20aec7744ead975a244477080a1013e3ab45ca8151077e3ba2756cbad12223b844b085f90e42028c0508ead1d86030c0678b9906aa3bac25583f5174a2e8477a838d074e3bcc5ce8a8101fa110418289b314620db2775cef5071a258448887210106018c21f89751dde29e454089b713662a6c51883a7173a03f41b689071dd60c1414983f917413bae10388551db221bc5e28bb90f4e0f044068bc89d5b2eb44888ee10e4229b44db8a791d5a25d477b8eef019e3bd45cc4ead94da26dc53c85f9014602844bc84ab07ea2e945d08ead1de62e641ff8eea9d5b2464493892317922e745de8ead12713bde53a89b3144a29b44db8a79071a1c844ba8eef11fa24644938ef517922e745cc83b108e60cdc5d283ff17413bbe4868bad0bf2029404f80651612195c32a80fd0a062e741bc87fd177a14345d4856b0ae21ee426184fe9dc317e439080a50146028404f893d095e055c5e48ba5172a246433c83a11db63b0c5368a6f136e26b453c8ad51dde24d44ba87ff132623cc5e24edb8186033c1a88b989d1b1b24778806500c21d4c38f8081010a1d4476e8911121a2eb45d885f90e421ba405180a112ba3b6c7708b950cf63b9c77b893d095a3bbc5e48ba514f224641d089b714da2b4c31a893509a21ffc74687c117713bde33d80851cfe3be453c89b714da3bdc74d8b989def020c0318ef69df325e40428e7f07fa020c0318eeb17323bde211829110a22f0277ac919124e2f241d58b9c9de7195c07e83a717393bae33d85f9019e3b0c6f38eea9de3020403080bf02fd3bbe49e838517922e7448c8eed81fa195a775c0a5013e020c031838d066e23f417e82ff0caa2e745d0850307160fec14988b3177a143412c857117513b9e0408b510176047a770cbad0142027c0408b511dc23ba40a8815901760ecc0924ee19762028404f808116a20aec5e489190cf23b840a8815901760ea40924ee18bf2028404f80c31dc13b6e5d68bb10bf21c8405280a30142027c4ba88f1178a3b9c5ca8edb1792246433c8eeb01863ba4770cec3069229b40ab89b701e63b82775c0a1013e02045a8815102b20dec7754edb8142027c0408b51127a3b6c1db8ee902a23bae05d81249dd3018458480b501dd3b9e03180610cf63b7c5e4893d1db612545cc8437019e11cc7618b9d1dcb29b4771c92701fa26dc770ca790cad3b7e33d83fd1232264c5d28469085a2e745cc839901fa0bf406786571d9f3b3c19b4edd803a0064364873b0c393b6e49e8495010602042118e2308f93b6605280a3114621a44784ed78e6a1db276ac5f90c693b4e44987d89da3028c04f83b51ce53b3e3e78a1c9d27186c0be49af8bf2029404f8af115ee26dc4d78a6d14fa3a4a766c5030ad93b2e38486dc9d93224c4bb4ec787622e72762c3b5070d3b0e2fc86369d8309143fe4ebf848a1fe275ec70312c5293e2c786e6936b26d45274deb9bd61eaa6c3cd8712b53aee07e8eb9860a0db266ec95b19ba2a7a75bc50d0fb93ad61d284ae9d6713743d24eb18c062662757c44106d93ab63f4838a9d57207449d4ea994522bcc4f34ea7969a2c1404a80c7019a33ea29ac6590a6a04e24cdcae31335340e681807e9d4b0bf41b64ea3814602841ce83931d1e2e92750c0cb066d351e0678d469d3f0bfc5d04d75814a028c6ba49c19382017a746c0a501461ffc4068e8c9d3b1c843b64e9b8bf2033c31b4e9990223a5e26f87a49d2b37ac3d24e938caa18e4680c50309a215b24ccc9991a013a4628686549d1f3a1c5ce4e899d122b72746c8f517893a2e4068bc49d1337e431b4e8788d212b2742c0a30142263c5d2895b13020ff42038bd10956118c5d04e83819e0cda740c4df0f4a37a431a4e3b8c2638ea73fc913099a398c367895e9cfb13042d184fe9cf718343704e2d9cf237f443f8e2c9cf3258c4b0871d1b7139de3ba8ca9114232c271ec5f11c7902e605c811c9ceb0eb4739c23f04e537f62188dfc9ce316b42d487c09cdf184c305871e9cdb22b412187f49cd70eb41c14e699cd21c5c441895e9cd3368c7324e6783c61c643b54e6592be258438c8dfc9cc735042c64e5f92ee25ec2368d489627149c5894e5d8b6601cc38c888e9cb716bc27c4e558d2a31f2729c6ab0d2a315a725c5af09fd391e45688f29c8b02840528bb10d2a1dba721cc7d100231fa71bc8a9177938d60318065014a223c47a4e099c02220c4428e089c572cd45988e178f021f12706ce01110221fc704cd1100e6381621889629c03257c4b0842f1a21154633685510ce537fe0dc81c5095534463878d109bef11ac6fac8b112f93766234897a9ba70f140f281569b9f1ab43b74dcb885a0d426e3c51d0fe536c63488e0c9b5b1ce43b34da983ca28326d0c2f7104223d26bec19f0b66)) (q (ReplayFast.packedGroup 6 0x2eb45d48bc50d5a264c4038b95174a2ef473a897b173a3b7c07e84af1a3e0ee474f4f458f2e0e347518b991e9e3c4c5ce8f311e893d365d289931e993d3e0308065179a1c7c4c786a3174a3a3c5ca4f4b92322ed430086750f2e0184032893515a62bcc53c86551e962f3438f898d131e1a7c3518bc5174a2ea45ca850d1dba2ef45ce88a908d225f27a5c6010cea246449a8ad315e629e432b80f30caa1e5c3748713175a3d2c5d486ad172a3bdc7a2cba513263d127a6cf4317893d2e2868bbd1e933cf44bb4f459e7e2f127a0c8a117813bce05280a30ffe3bca79fcf4312ed3cf64598bc09aeb1ffc4058813177a35d45e24f338c1633a2527c01b02f6293a742c0a3014211a451cc3b1095926de05280a31e8926b623989788f2f3ccc5e68f3f1e7a2ec43cb87210dd2028c050806300c23d045e48919131e26345d28bc50dfe2ed4300894714723a144db8a79150a1b0c0ad89ad173a0ebc2348b9509561a0432b80f31e920e9421d4f498106018c18b897907f6228c1c581fd052526b64a38601123226b47a44e85814a028c57283b917323a1442a8f4311e13d265428ac50d86242c0ad82fd060a2e646d2cdd7174126b61c68919014a028c7a188f3135a1ffc7a48a79175226dc33e8da4935b0e3448c80a5014623cc47887ff10aa3d245d4867d126a3b7456a8b95135a0eec5738e8517313d2640f882b177a1dd45dc4a39928e1c8405280a3014212b4257843f12ea118c23483fd11e22e845ce8855060a256c57289b714722a1456283d70d82242c13b85750ee6214c5e04f418f2e3d047a3c6a112793d067998bcd0f2e1a847a04f4591e63d0e4518bc09e8324e41e38ba5132220dc5e24f3f9e7a1e5c04280810dfe1d4279ec7970e762f447998bcd1302260c5e48bc51e771a8479cc83712713cde18883f49e6b11745d04f338e261e5a798c0a301423a1a797c2fd06693cb61fe885512c13cae21f89789da7140c7694f2981863c8a793c43f1e4b224c4bc4f2389a2192a746cf0312251e5e746873b0f2d3c8605280a311e53c6e05280a3103a23ca78bc81711913c3e42a87a49c07033c19c479797a21d4c3cb8bc9127a24e441b83c71c062f126eacdd5158d28b656c8a2c95572b645554f0d904a24e2701c98b17491e5e5e88e8d0e622ed44a58bad0bf61d4c78687210dd2245478b8b9913122e947878b9d05fa1e5c56989b7150a2b1457886c1121615d43b98e03177a2f047868f1b1e3f21a478ec98717893c6e425898711422f12701c7730eea2ee45e0886f12c2212c20e8893174211444b947978dd22eb47868bd11d1a1cc45da85fb12963c5c5cc87210ea626245d28f0f173a0e4c17e8797172a26cc3418ba9130e2f1441c80a50146027c04280830ae223d4479851f10d2232a4d9c915014a028c05089350ffe261c5e288f512ba0f142574797922a02940518687019e3a2431b87ff14da29d44db89b3158a28944858339130e1e5c5e28e0317713c3e48a86e9014a028c0508f0f1e362e5434380cf1d1218dc3ff8a6d136e2bc44c38bc511ea23cc4ae8893095610fc4b94f1b8142027c78cc113075e055a744c687019e3a2449a4f0f8142027c1c6839f1e1d3c5e7868bd11312261c5d28bc5085a258478ac86917813c4e05180a1071a0e5c6b78ba49e2326245d24f0f972a044c0ab4d81814602846c04e4f9c9e2e82786ce8d00ca0184398871e9e170e347514f099772344c5de4f0795022a5c5184f058f062f02781c01900361e4a780ca7b15d22b1a77fc0cf1df70eac5cc4d13924617e428684df0caa344c31a4ef990023ba65e28ead9db22f0274fc0cf17313a367468bad176217e439086e9014a028404f87531d5a3ba474f8bc9174a246433c8efb1df22b4c56a89b7135a29e453786551d8618d428180c309a205442b58b9517523b74067850d09be2e745cc8bbd17720c3c77ec78112253be64c4898f17a23be45e64efb8142027c1c683a102ae2e5277cc919014a028c49a87ff13262f14779c8f311ea22a443c8bbd10062ee274fcbad17623ba45e486791d5a1c8437480a3014201940308ef3172a3be439a8e8f0e3e3bec5cc80cf1a3e3b0c07e8a75173a26cc2348a2509560ff420e8e9f066d3bee05180a1085a0ee42574ef9810a02045e887510e063bd277bc6790bf2028c0508ad315aa26dc4d68a7914de3b747618b9d019e2e641d28dab095e2f442168ef593022f32747c0a301420e341cc8e8e9de7028404f83c502ad3ba649e8bb1175a1c843748ee907962e52777c5f9105e205c5d48bbd0cee1434776c7d31d853ba61e08b990bf219ec0678ec314da26dc53c8edd076a2e7276ec9271dd93ab60798bad176217e439086e9014a028c050809f1d5a2e6476e8bc9123219e432b8d1f14f2030c06789b7172a29b456981590c6a0e3426889350ffe15cc5d4881310162f145de83c511e62e94454898917a13b765d686e90e423ab45cc80f31d1a2ec42fc808116a23b745ca8123023e19ec067831b1d8629b44db8a790cae247c4918bd1177a24e4489893d0fc60dec4bc4edd8142027c0308b091dba042c1db80ef02b13b76050809f01022d4409280af07960562756c0a1013e02045a88ead1dba2f2471181230786056276ec0f3176217e4050809f01022d4448c86790cae29e44db8a6d0c6a3b7409183bf02b1) (q (ReplayFast.packedGroup 6 0x2cc40d58bfe93a700b4018864c820701fc08189d315762792798c2ff06693c4e1c68d011e622e72773c6351bd21ea2753c473071539fe4918f1287df018438180610dfe0fba573c40715d6256a550c2fd1a4129be40087a487df2f3472283ef177a248c3cb80a501421ba45d685f90ede19d435786ab172a2ea42868aa117723d145e288091cfe3b9c3ec88ff0ef61df45378ae914f619644c18f5117a129be05180a114de2b9c31a86371322136c0678ea7174a2e6442e83bd095e0ff44ad4f5181fa2e74742899117493b9e44988951dcd39fe2fc8bbd12462aa45568ae9158629bc53f86370cb2033c07e8b991cfe2e727a2cbbd124617e42868aa117720294051882911ea3cfe4338bc095430294051877509be201431a8a6d14e62bcc5618aa715421f647a48893178a20dc47949af8d9e244a1f7c797014a02841f78ba90d561dba1f7ce450f2e2f040308f4b17a21c0c5e689af0ca2020c0318b51010a14cc1f788a113062f12538cad914e10fbe3c487f30a52007430c858b10a61b9c14883ef122526be3cb881d178a3c745e68983135d3bd618b8912953f2b6454f4e459dea2f243cb8e449deb3cfc5e88f1d1de93cce3468f329e83037c1a84a3394a228ca790cf411e413cfe7a28bc50f2e3cfa424c84907f53d3e3c48bc09e9b02f40be4f4b916625da7a4c77510ae3a5a7a2cf1d131a2f3279ec4df0c793c7638180609e2719543ec8f119a5a29fa77cc32112253bde211847c9d8f3b1c256406180c21e5c778c0a501421dba774c2390fe935d63c1891295e3205c3fa47b38c1619aa030cbb50f2e018403286e90f662ec4722868b0d261a5c5e48bad0e3e2ea45ca85fb1d3e2bc45dc8ee91d5a1ba43458bad0d262ea434b8b950f2e17ec74f8af117723ba476d8d749bcb1e04111881b0f8935d63498ba91aea1a5c5ca8e9f0d162eb433a896107fa3bc45cc80cf1d1218dc47e8a7594ea379419b4ef192c22f14216899317493ba62fd8bd11e3a245474f80a5014621e447a89610ffe3a245cc842d1e213b9e4bb8bd095e319d440884df0c6a29bc5748ad51b2224d45de8915135f3d245e847b38cea2ed43cb806100ca1ba430089af17921a8435786ab175a1c7c5ca8ba90f662ee426f863514da2bcc53c8aa715e23b9c5e8894b123e1c9432a8d130a062ef47748bc10f123bbe41287f29dd319d476e8b9d123e028c050889312e610fc5e088a1178a262c51c8ba49dcf25dc4498f3d177a248c2868ef914cd3b6e4378bc09c9f03f41ca8edd089229f6783836c8f6726bc5e4806500c21a8438f86ab17521abc5ca8bad176a180433a808301021ba453e8bd11296247c3928ee9173235bc5d287b3173a121407e83951dba112453d8a8115d22a5c5438a310d860db40ad82fb060a393a3d9cd6f17a2247c5ca86510106020437483ab061e24ec77780c31db60d4c21187b31226120c7738d1c9dd3247c0678ec31dde29b45798a791dba19545ce850d1da22ef253ec9af17921abc5ca806500c21a8438f8bad0cea1e5c374897b087e29f47428b9d1ade2e641c88ee89adf028c05083bd1add29f60328061135e2f24350871f0f2e25ec21f89770d5e2e545d686510cea020c03180850dd22e9453e8ba108e62e741ca8ee917320c44211896110f221bc462878112263bc41fc82930032007430e4ee981fa249c06782fd1d860db476fccf514d929f65d2879712f619d404180810dd20f3c23e8a7d1d8629d454b8a251cfe2e641cd83ff1d770bfc19b4e7f8756347e418893a94fb1e5c4bb808300c6021406180cf17320eac187835106a624ec4ae821d1052205c3d98e7f0522214446249af976a1e5c03080650dd226bc3928bd11a3e29f438f4ea3905623d253eca7d12ed38de7798807178934061c68ea31e262e6253ecbad0c0219d453e86ad1a020e347518b991e262e747988f4c9a032ea46ba8919126a2b545698ae915e629bc53c8ec30c6a030c26884df17723d0c79e8d0093a3274403f4d019752028404f8083010a2ef4462850d10de1e0c32c87c10f8e03cc132814e94fb2eb449486010ca22e543598a7d174a264c7744a7d9d3e246433a80a50146027c7568bc51c6e1ffc4038bbd1cea25ec5ce8a7d01fa28ac5198ae914a229bc54186351a02196271bce9f1232028c0508e89126a2e64569842d15e612ac5148a7c9a3f2ed44d7872517a219d43cb80a501461a7c351871317522e545e68f4f131a263c5e28ba51a3e36063ff8e369a3f246449a8ad315e628a453e8f4312f929f621f846908c62e7475d8ba09367143432c49af976a180468f8bd112963b7c48c86510cea02045a886e9130e26244c08bc5174a2f343898bad13661ab45ca89af0ffe24d47448ef71732360409149af814a028c05088f51e42257444984ab087e25cc57b89af15b2033c53e8b991dba36045ce49b3975a246449486510cea1ba45d486b313662b545698ae915e629bc53c86350caa134426f850d17722ef43c088791e1320543e04edf9a3e2f4433a80a501460284374838d1dea1c4c5d68e9f172a1ab45d4898713122f145d284af12ba23d441688211e113a7e1d08399073e2e945ce8d811731347e5da8601014a028c03080651e8a3d2c3ff8d1f179a1c7c4c6869f178a2ea471bc8f3101638da68fc7ff0cea1e5c05180a1013e1ba43898d751de6) (ReplayFast.packedGroup 6 0x2c944c68fbf18ed01f603e81ad0ffe2eb45928de318ea269c62a881318e638c463c898118ee107455684aa934f06b43ff8de318ea01f45b68bad1fb631e44c38981134e31ca7edc07d16da2eb44bc88bd117e3fb2665ce2100fb31bc0d687ff1fb6378c63a8ccb00fa31e44c08c77083a374203ecb6d175a01f27f6c97b0e82024a7edcfdb18aa06b4636880318ea3fae1e38fae9fd312fc3fc4fdb835a202c4028c7518da3f261e38d1e9f47012c0ac4f818452140c3fc4df1844209d2510cad914410b8e0c984a8835b2eb459282e318ea06b44c3898118e631dc17b841d1be212aa792c60118d137c60f18d0918e135f62f8876c958731c445388a501252ab64b08d7d12c529e6435886d00e528a614383f2939b273403f42558afa212a0d6c25518260b8c63a891b035a315463c8e2718d219f4514838d078a2f7449a8ad315e629e47d14a2985c631d40d68c5518f2389c634867d04aa304c48d8b6d175a2c945148c77131a31cc17b84a7095a0ff420b81e517f22f740268393126a03f46f88f2515b62b4c4108ac315e631bc5568a791f013f1e15582929f473e8c3008c6b1f731cd44bd4fa39dba1c844bd4f818a1a3ea26a6c73f12f934660658413066d272602f8a9313912c8e3928a1f8c02195229cc91107e90b8e0d6825518262db45d68b25078e287c63489270a720b8c63982f7094e12b41fe841717f207945ee804d01fa0e446f84ac18eca23d2553c8ed0b5a23ca171cb25175a0f1c5148c771646287c63483c7035a315412a8c1316da25e44bd8d1f0bb631b41718c7305ee3e0446bc1bd09590b8e4bc82e31f4514e65928bad078e28a463b82551826287c63481ad18aa20c4412883718da31bc6398b2305c714343ba8b25175a28a463b8857124e25e44bd889300aa1f645538aad15e62b0c5608a7f0a72235c17184ad0e6a07946358bdd0c023e3229cc7210a1a14e473f87351f59341617e892701fa0e441b78f070cb5287e1e38fb9078e2c945d68a2918ee287c591c98318f128a620e896112c6129c25482b10b66067c0394a1f96da2eb468249a798ee107425585f3139e07747238d4c835b09546098533143e0e341e38c75078a2f741dc8bf9035a31e45d68b25134e31cc17b8839130231dc7e4841d1b7227b60f184aa934f09546098533143e0e341e38c75078a2f741dc8bf9035a261c63c41ad85fa246c7928fc70d0203f449a8adb15a62b745618af3152e2ab45148a7913da0dbc0d6836c9337266c00541ad81fa2db45d58b2316d62eb44bc897b0e423b7432d86030c0a18046358d19117e31bc7e98511001633944cb81ad15c204ec4dc80488583269c1f942bf85820afc1b54fcd87fa3f0e06183369f7f10747d5cdaf12c53e9e20e8960943f287c1758faf18ea2db45d68fa718f225e44bd87411f99287e12a8c131f7e3eac5ee80fd124e129c25683fd082e07345fc82fd07223ebc63a8681126a2b545698add15d22bcc54b8a1f145227b419a836f1fb63ef61038fc29f5f20ec49d4fab9fce0bac7d58fd718ea2db45d68faf1f793f9e0f284ac9faf20ec7eb4fe5816206540774fe383ee089a7f0c1ff03fa0fca6f8c2fd04ea09cc1038229066a37c41b74fdf81fa2f727eec207045209b27edc04500962f7407e839902753f6602585729faf1ac449f4fd5854e0fca7e9c92504561df43ed4fd186c219b430b817e9f9f0a3c1f94fcd8bb6024a7e5c22313ad3efe7df8c751f8e3ef27e4c5f311e93f1e7138c689a0b25e44bd874f1a093f163a2897e9f8708a41354fc18c26244a7dfc94118d13ef67d38c789f7707740bc81ca9f57012c0f286ad02ad3ea67d487d884ab0eb47d58c7504aa3ee66398fb7906e24ea12ac3ad1f5631d449d8bad16da0eb42df8317070608ec7d78c7904aa129c20e8fb5930631da4a0c83b0d3225027d9c74d12f53ec62c384ce9f570eb418b8383047616fc5b68bad1f5631e47d7c97912f6176c0e380929a0b34146384fad8c0231aa7d5c3ad1f4d3ea648286589f4f261c4c08c7318ee0bdc20e84a69f4b13cc3e0488987f60fcc0cb8d0a88b721f422d4887910e01c44444e8d817e3a327d1cc6f116631c27d0c775123a22543ed4f9f847e0e0a7cec30508a20f627cdcf9b1242249c6444f9b982a247c6124f99981a249c6164f979232246c60a4f95995a247c63f4f93848a0e2a7c8c06f00da222a7c7c60d0e12258c73d84818dba0adc0cb8d4100e511fe240808d08fd3afe3c68ebe9f1b03f433f86589f1714a42e585d911dd3e262388d489f0f1c7438d80729b5f1c5c6d74f8580de01c421b4f8386a60d3c0d080ea9aab355401887c49f03228c4588bc101253a063ba8e809def10b477b4f7f860a11041b54f7d85f6244a7bdc8371bdd3de66388f7795d217ec563cac712153dd610b87c29ee720a46c4435f80820d7a7b8c8b11edf11d44bc4f6d8e9a34da7b5c2ed116223ca7b4c02d0062192a504cead1ebe22bc45888a311522e04049874f12f606ec0e28a089ecf20a43e44f6588f625ea7b1c6130dc13d8615784369ebf1cec4bb4f5d85fe0bf46064f5b8c161a3c3244f599712024a7abc1c50ce5133637086e3099a163a7aac77519493d4e0cb86e49bab1434402890b1baa1f624e6cae113993d46260858e80ab1f6402a87a49e8b00b40d08db89e03242c78086548357))))) (q (q (q (ReplayFast.packedGroup 6 0x41f65dd8b7b1a053ca654e8a0f0f523ca419c507b8c161a4483cc1130cd941de3038a86a0eb1a44322507390f223aa838c1130709398e4378e631f0e257a837c6090c0e058c6714e63910a1e0c4b082b305521f1c426885109de1754731506d8c720ce426882071c2d41ae2868e7ea0d320a43e150678792250a832c45106d9418e2ec8528a0c31e0440b87f2a0bf1e043e0505d88aa114c681505b876e24f282cc16519f5413e354904ea0af167c4e05055904624e2732d0470e3a1c6c6788e64976b2ed400b8013002a2a62829c4e300162952828c2ff150d413e1e4893ca09b267c4fa504b876e24ea824c94d129e325a823c95f12c610c467850459a82133c2d885af12bd410e270863494c715e44cf8a62a0831dd4543503f929a252c617503d860a0daa81dc281109d40e63a6874f002d40de2e685d70ae140d61478888a067039c2158350a06303f432d502f838605fa816c45b00e613dc3e3502b85b20b74102502984861ff2813c28f14f22132812ca791095408e04885d32043214c5a28290a03f207c3f9501d929230d280dc5d70ba6133a80cc043007e19ba80bc1c7024540562eb8530a027251c6475011811e175c08e866ea01f110c2288c0ea01b070c0be4b85970a32ba805c02f005a0d4a804c7910626244a803c949128a30f27f1c60f0f1e244a689c1c7023d2e46278856a971b071c0924b898f161fca5c2c85719352e06006800f06412df65f080fd182d2de632581a30c892dd618a861112252d563cb870716a92dc608c838496db251c4a48c2e854b0a944264b69898213ac5ac4b6580de05f25b0c02f005a0d5a5aec04300821ff25acc84b168a22425aac6cb0e162d140394b518c1a162c2c186cb09f619125a7c58b099d2d1642582ab10a52cb633b8d12803f2cf400f4afd96522bf2579cb2515e52ba658e8ae895c72c545714ae1968a2b8256ccb4115b12b465a48ad0959f2ce45674acd96422b32565cb1115952b265868ac8958f2cd45634ac596622b1255dcb1915752a665968a9881272c240494a9796122a5a549cb07152500f6015803c80672bfc0194a478042291a580c02f1fc50136015804c808f025c0234049812e0122023c035008d012601a804881272c040494017802e024a00ac0150125004e0098092803f2e1400f4afd96e2007a579cb6d003d2ba65b2801e95c72d7400f4ae1971a007a56ccb89003d2b465c8801e959f2e0400f4acd96d2007a565cb59003d2b265aa801e958f2df400f4ac596f2007a55dcb61003d2a665ba801e952f2d4400f4a93969e007a044c089003d021e043801e8087010c00f40418082007a01ec03d003d00ce019801e948f2bf400f408b8116007a01fc03f003d017e523805e8017291c00549bf948e26fa03fca9300fd269654989a493532aec4d44a05957628124cfcad1133d280e5688a0293c72b444f149dd95a227724decad11379284e5718a1293b72b8c4ed4a1195c228424efcae113bd275656c89d4950f2ba45634a8595d22a1a51dcae91475272e57989ca897b2bcc25e4a5195e62a12520ca51148127be52889ee95172a5c5454a81952e2a02485cacf1215294e566890a93ab2b2448549cb958a242a4e3cacb12151dfe54c877e897b294c25e407f93aa01fa02fc9cb00bd27164e2805e9353271c02f400b9352002a4d2c9a50015267e4cf800a9aa31e446a84fa992463ea2727c9271c9d01563ba80549d0320147404d8f9246363a698c0371a61339601c8ce4955b02845564f8b80863e2a746c0bd1d193d264048f489d130e7c7444a4f8c36293a72fc0431cbd265e01389969f1b249c7c641ab90f206aa71ac0a31c6940161e58fd69f4320047d04f8980863e227c9c3191f2539b63c68e6c9aa7010c6a94105806e04126a5c7891a950b9604d82e483a702640e941d18132074206ac02501a9083e013820e8423009c1084107806e041a117c039045d138e01484e29a9f1e346a740478046011a2f0c09d0bc10126011804881a700940694fe3854e3f8a801c3bd13ad3f2e1dc8fca9263010c4984e5b8062396a768c8251da1392e0188e4a817300fc05c4531808614c2294c0430a5114b6021852c8a5f010c297452b808614aa27ec03109f917d605285f481d300b407440ed805a03b2075c02d01d503be01680ee83cf02840f3404d807a01326a4c0431a91047601f811c823f00fc08f4123807e048a090c03f0241049601f812489f300c427c40f1805a03c217cc0a305f10926020824889ff00c427f44fb806213ea280c0310a01089e01782269fcb00b47f24f518b463d4273ec0311cf94006418893e932f1dd43bd877d001608444cb8ae114013ffe3408edc9ffb0c5c7cf4ffb8096055a7fcc5890db93fde2c488509feb178c2b54ff38a4e1ff2665c1e50ee12b0e3b6876703ca1aca03ec07d08c631e45b68bad08be11840498ccb05ee3fcc1e38c750bd6260463b8ff516da2eb456188f09feb21a46384ff399960bdc03e846318f22eb45928fb71fe631d44c08c77083a36e44b04ff388363fc60f184ae9f6f0f1c7db4fef8b12212a7f6c1df095d3f6e2ed85cd11e53efe47685cf11e9332e03e846318f22eb45928c73130e260c63a8c77078e10747d3893d12c636bc3b082b1095d269e0258570835b16242ee407d80fa0bdc1788c73035a332c63a41ad975a) (ReplayFast.packedGroup 6 0x48464118528a41f228c59c520d92f625dc16f84772417024c45c8b38a3ff118c2348b8123f247fa904c46312f5481e795836ca40b20ec49f4de79bce18d2901c06900ce0c441e1843916c1480627084d919f547fe1de8b60a3fb22d481051fb8ba61b928fcc011001e00345c0833f1ab647bc56451f7801e0034216841d064147d6488868f1ed147be5c08b19162a0bec008800f001a2d8449e842d0cea2c74220839523de1c848f9873b15f947ce5848011001e003449380fd06da28c45408edd214218045798f53153147be58a8b8116c210b458e83951632110449e82fb23de25da8f8c9f1167147be34a86a10d562ca45928b210bf2249c07e836d14622a047c6850d166a22cc59c51ed83ce1d6c8f5c1bb12f53a464918e90a2831a2c8a051e990e621c403951e781ca0d428f2c06f00da223a788c9230cb23c443ee51e3906a15ca8f0c50f0a22338a8efc433086a01ca57cc96112be1f0c0d28af8a3bb29b453b8cf513de0db42458136a3b3109421391d8a3b728cc48551d99f0e01cc2d8895ea3af3d4c384896312be109421385b100e547562fc867b019e378431c51d38bf219ec89951d18bf219ec0678a750c71473e2f98570a39b12fc29851cb8be61dc28e4c67b1d35471e1b68d179a2e28aa8e2c3f505520fea8e1c99118a5470679b83f905ae3f1a8dfc2230f8546f654f8a210f4e46ee4838334a37318348ad86ff220a1b845a886e4a2c71c4c4af8963056e458c03985ad0ece1dc424f91b7837a079a8b1c19d0342458a8dac47307e546ce26f85fb236345443d251af844621cc438834f06a606840394cf9841633e2845c789211546b63bc8301150d46ae1d58382a353397c33551a7880e1bb48d2c3371bce18da8d1c3bb13ad468645e897ea33f06fc08e519d8f161e3456742c986da0b241b7519b8c06141432c5199847e0ed41385197818a0c0c19b5021921e40828cac015002e00fa8c9c1e502b1464645087f4a31f00b4018864e9b5b17ac6d6518d8cde462e2eb8930a3131a2433f8c84a30f1e0c46551858d42367a784c4f71e11460e061864d18e146062f88770a2ff17ec361517d815e03a28bdc2f511e145e60f284a8a27f1cc489f51779a660cda8bac679214138467088136a2e707b41085171819e04e28b7c13b22db27bc541511d93924472841c1e5075e420a8b5c63922d337e4529516783ca1daa8b2c39b1d05458e389864f0ee21dac2e685a9127215742fa5161856e10da8afcf5b0c961c448aec54d097e13ea8adc60d0dfe19220c5c18b03a5456638c8962a2af1dac3b885cd0be9455634a8c80a15f1aac857513da08e1c6489e51538e7a1ce484b51519a46271a8a7c68b0c16399c8a1866d023203a28a6c68b1901391605080a51c8a1db26d1c8831b45452e0f283af0951452689b8c8f167238228a3c4db0a7944de89b8ef18f0621bc01780310f8d1e5e3cb8ef0a28b00b40188b250e26193a3cbc0a1014a1e5c3b851438e26450630586489e33079434b8f18a27f1c0c3098480a27b411c684842f1b5d42960178031214a1f1a89dc03b006e196289cc7030e621daa872c2ff080a439289bcd77086239a2881c781220544d63758634a267033c31c4ce98d2633a2898c7d9120a1952883c319220d44be260912d8b4613ea895c9bd1389446e88d853ca25317ec31a512781861932892c6910c91448e2d186e4a2431f0c3e3882f09f1447e06185f70c95447655b8862a2371f3c52c51198bf2195288bd00d0dc9445635290e8a217442c36e511390ce1f02888c61b0636244a887c319221b1e44489510b83861b92884c2470ff9441e1208382a20b065405880e8a20720641ad4cd98226336483c510190de259a87fc86f0f8d3a8617f84051d41114e22a845319bd41961829064a1fb136c2a350fb9732004c00b8015159543e60d880ab02d109ee162827aa1ef0f6419b8a8f944228f237cc6f913522a3a87ac01515b143ce0f5829b04f543c64148db2a1df00940118001027143b627a87c8a1d7044c0aa50e989ea1912873c4ef0c894396068833aa1c717fc0648636a1c334b44e350df90be33ea86ecc05112a300286dc6e921b30ff44b150d792c625844428d10a1ab137c2a150d3903e0d6a868c7790eee266a083c0ab020d433e3c187c2a19b07f414850cba15633c470050c98d6242ba863c5f91911431662984411849430e53a8ec2a1830c6418d8ad0a17f044c34d851f0cdd42f61228527212d42ee26f8638897312e454350b992ca1b841fe815b07b142de31a877309a21f1a85ac69920a942ce44a8c48a1633b6c5dc50af905e24e2856c69d161942ae3878e04a1530f2409650a7966242964378b38a1471e44142884ca14317e432b509f8bf2275284ec2ff080a426e0688336a13306f42555097802e004c0204f8f8f02219c7c750958f0621cc3e350938f023e3e40a87c28903258c4af84810dc13d4e384896312be0adc30689d31f1e3d4c437888300e6065c0d086e50c9a42462e98f509ea71c244b1895f056e18344e98f8f1ea606840398d410dca02c48064f53856e183438489d30c92193435285b109f601cc2608f52a11f137c5fb508d8efa338a845c8a10fe542264378cb48c570ce4482862b0f5127ae52e89eaa10f376c19c50858bfa17fc4cc50838226054a840c609133d41fe432805f1571)) (q (ReplayFast.packedGroup 6 0x48fe0e481c307ed48de008800f001a0ddc56c90ad15962c741ce92371692404491f8b0d248e4924925c0931ee211e45c052498e7e34da923c02d0056076c922c1c5029d490e3a08092a47f003c006801115960bec91f89771a6e22c4049924188ee11ec5c0523f8022003c00687210e761cfc3a08b2901263b3c23c8ae2a47b47e44bb523b8022003c006837715b22c24018802d005619d434186870cf22b345868afd0be60564713873b0ad6076c6a48976a46f0044007800d06ee262456c50ada15a2d2491990ad16920044007800d06ee2b6491b8b60a4730bdc13a5237885a48d64c08ae0a4670044007800d06ee2b64918c989163942b685691f18e7647c2856d1f1165242b41878b15005a00ac0068721171a47d45868155245f1d6c0a751f9916222bc04951f58022003c006837715b2246c17d8911006200b407e839906da28c45408fff22ea18045798a990dfe1932856c30f162a0c4458c843f08a22d24808d20f12f10dde1bb90111ef62c421bbd01116220ddc008800f001a42b457490db8d2a366a856d01116220c3c8568b610622019c0348489087247e45a48011001e003490d50ada0220f0458850a78eee1de44cc42f984e209d416782f8a0230ddc6c4800d001e00448088ae106ee47d4487806b005e429c1bb8df3163a42b486d522d906e2cf2912c961244321a459c50ad86ee0e341cd90ad1279436e41d8b2106ee47d459284df0ffe0034007801120222b8417d8825158e1dd490b8ac9019e1a1486d87a510aa257c4b086e907fa486653a863ca1b70bec5518aa51bf2268c19b90db0c79485e34e9151879624f2808c011001e00348a89225244224f48a88837104a0044007800d003e0ddc8fa8b2520222cc426f8ac71e920f2c5518ac91bf2033c90c50118a6648848a88011001e003440b8829003e485c1bb89110022367c85490110cda19ac05c808f0a5540464888011001a404439e852b017219ba8d4c9110e7646a2914cf49158d43ae016802b21d5489e4c1801ea4431a541bb521986ee47d459289110022003c00683cb076a2b24342863d0dd21bb454c87310dc21a548cf866ca4071ddc3bc8cfaa2a336241bbc2fb0022003c0068b2906ee2b848a89219164a480c5659221159248a45989227167a20dc49c893b0d562c8426f91d1081e0f1c5745229921e00c401788310f8945b68b68138a44f003c006801124062b2c90c8b2524422b248a88b2905f6489c91491d109be2b34915c6ab1271489e006800f0022480c5659219164a48845648b2922a20bec9139229801a0044007837715c2480c56584071576103c57483fd13062d249048463078e1d0439f84a705d6024a913c011001e00348e884df244b20ec5665221801e003400886af127220dc00f8d5b001e0034008837715c20f2490bc9911639480e1bb802d0056485c58686af24060f0c8c9521992221a847b4521787820034007801106ee2b841888b1912920c3c58a8b2905f624ec49e86a10d562c94590921710622cc290bc5f92432249c3ba850d241b294c8f7ca811f194546006800f00220ddc5708b2905f601a4033838d23de2c44188830f16c22c6458a84391292249c6cd86a10d562c9459085f91a3e38847bd8b31158e454400f51ef871a47bc6ad8b0ca3df0034007801106ee2b841c68b2905f60e441cd8ae315d20c5c8c28db31a3e388441d883716322c945988ac71642007c4a485f9124645463ba91511e910dde594891100d2019c008800f001a0ddc4e9895f12c62c9442a85f9242e24ec49e87ff0cea1abc3558ac9164247bc571830f062e2b2c21b80cf1a3e38845988ac709be1dd474a51ef927a19d44b183fd05f62444008800f001a0d6449380fd23ee2c741ca920d16220c4458c91ef08822d248f9836d0e4a25343908a2b153228ec370815b1f3948361ac91f7163a0e541fe891113a62c9417d8011001e00341918ecf06421c8469f920d15321c945a4521786ee258c1fe891113a62c9459482fb0022003c006838d067e2b2c9108b15242e1c8476783cb16193b3e2fc867b019e3b3c76e52238cf6393a90bc00d001e0ddc4b1833f24420c8400892171a7e2a62910c33f00d2019c18b83b1086d485e1bb8963067e24444e98b25242e2ca290dc98b003d485e2fc82fb0022003c00683b507960f1c58a832115922c74906867b16921c9472743778022003c0068377159a47fe35589fe86ef1c4c5928b29001a00440078703153247fc90b8b31071a17e437482fb0cee137c31a8a6d19ea1f3c90d89390d5e1d4c56483770e4a2d244bd843f06ea2c5490fc9271a410dde008800f001a0ddc76e891f15c62d241ba897aa4372ca43898b25242e2cc4374921f0e42486a90fc7ff0dd22ca43898b25001a004400787031532485c598921f166a2b3c7a58b490e4a486a90fc5f90cee137c31a8a6d1ac2248c3ba850d165a1f64392889312ee2d2290bc90f242d47fe5948713164a0034008800f0e062a64374890f00d600bc49e86af0d561d4c5648b2123fe429e8538b30a3ff24ec17d8011001e003426f921b0e4a2d244bd920d23fe2c648f78b1d061e2b2c1cd921d87fe474290dcb2d2433209459a43778cea0044007800d1dba3a4432a8ae3166a140c1bb5217802201ac01790a78f2a429c8904377921e0ddc49b87f8a42b024c909c8bb1671) (ReplayFast.packedGroup 6 0xbf41ee8b1d071e0044007800d24d224e406787ff106220ec4128b3116422b1c26f86850eea18f45398a771a46268c3d28f2d066d0f7658a8011001e003401790a516920f749108b4120062b2c93d8ae1083a258c37492691d7a49bc54c8ac91dca37cc57e4ee58bf619ec74d87251dc94a0e3508e2ea50320d49134ea982723aa41b7527fa4f2489a937c6af24dd49f641a8942a4f748845a090a51692260c59e83c724f320dc92852778ba21ff2910d0a51692260491052739242116407c836ca4a700c401585f30d2615ca912d253006200bc93a522187ba42945a48011001e0034570841d130e489459e4965a4422592930ca5312162a1c6fc89a315aa18e419c87a1126947ce018802d0e12274e306864c87bb2c548528b1907ba47cc4e98b0d16920044007800d15b22b845b08acb0726415c0f28921005a00ac9308a3315be49cc57e8697078a0562939c679126a261c3ff8b3d078a4942930c1e5001e00340088b6115960e4c2288305124200b4015836d01e60f140a75057801a00440078af30d4645124e9c011001e003456c8ae11692114418289210732415c57991450e261a2c4e98b290bee183407e8a9906da1c945188a811ffd415e5a4800d001e00445708ad907322d845658451060a2484018802f0d0e033c930836b24e6415c598887924eb20b43e452738022003c0068ad91692261c00f526194563784507833707fa496c4b15057805600bc11490570672283c56a89350ffe498282bc229160e2bfc0158011001e0084006802f03d2083417b826f0ffe20e4410893516422b1c56a84df0eea2a746f08a0f0c7218f43d2909d210a415a8f9c00d001e00441ee8ae1214a2d248f98b14a4e31a3c7b4c60b1ed1499e3ba8f00a3e7003c006801116c22b2c58c8451060a248493392691c5e1a5435791f316522b2454c80fd019e3af41b683fd1a2d47ce58c8451060a0044007800d0cea1a543578b2915921c948f9526f8792464a934c011001e003457986a122890f7658c90a5162a49a4588926f07ba2d02937d0a513022d22934cb490022003c006926924d7260456c5269a4ce101c5a48451060a2484008800f001a38bc34a86a10d5e2ca45928ac901fa033c8e35193805a00ac8c950a5a4d249ac852526d851a2ce2852d0a512f129f653e8edca4d711ac236873f012549a68528976a4cf0e4c1c88b4124c62c328f7d1ef1461482e2fd920aa4cb126c3b552638792356a930c2f704dd497e3ff8031005e20344038e2aa4bb1dcc489524b8fb21f7c3bd8d30a14b485485252418a1a3e3290ac46d24271d044bd520b819e469a1eec375005a00bc1ee51f788da25ea852d21324152e06008800f001a17ec2fc924a96c30dd4016802f085a0d521eec3bd06a50dde20b83f286eb01a4008800f00d600341bb8ad907ba007c4c9898715d22d248528b8116c20dd48fb888b08d611b445c809297030044007800d06ee2b641ee801f130e2d244c98ae9061e37645c0873f0e8248528fbc3752482003c008800d06ee2b641ee801f13262ba48fb8963130e2d244bd873f0e821d5c04982d309550dd6008800f001a0ddc56c83dd003e261c5a4899315d20dd44bc4b81970225e292dc011001e00343748703153249662fd8636a4ab19e476150a5a482243c852524f8b2e166476a4b61a48247dc4b04375a4822e048fb837516c1492e57e874515314906008800f001a0f7400f837715b22634570523788c63ee291ac23b08ca0e22907c20d08160cd2869c28d10990f769078b4921a62c74008800f001a0ddc56c898f07ba48845705233931e2b82907d0d3246547d6224836a91af26245a443dda1a62c7446b8011001e00341bb8ad900d2019c4c78ae112c2404419f83dd086d434e46b90d31692483c1bac011001e00344bb89790e42072421f8375170211ac58a83bb01262b243a691f51651437e910895ea1a70044007800d06ee2b644c08ae11672235c4348961075a47da856c8a121a51e666f08a870f3218d246bc011001e00341bb8ad9215a2d2491a800f0022003446b8af3006200b448887130c9942b685690112482492c018802d12220034008800f11ae2bcc3268f69115e1d4c4bb48d7a15a48dc92a8b4921be2e044bc897b116222bc46e88d701252e0623184691701437e91b92551692496492790dea4b30044007800d06ee2b6448d891715c62cd492bc4691c61493e4b091f7247711a480850dfa4ae243c018802f0f8e2cc492a8b49247648dc007800d002242b4565837715b201a40338ae121be0e4c57182f7062e11a421d84a6a1bf493c008800f001a0ddc56c82fb160e2bfc0158021005e24d456a8adb153a283c6968335066e082c10680c901a20bdc9288839104209ac5908ac70452137c3ba87dd0f4a141c86f5257a4aa2d2491b800f001a00448568acb07fa258457084071576118c7b8897912f612a445781bd01254956008800f001a0ddc56c898115c2245491b924f215a2b2c4878069005600bc17b925110722084135882d16422b1c1148b310d06137c3ba9255126a2b5456d8a9d1a5a1e943ed8855159e224c4268fa705aa0a4292ac011001e00341bb8ad907260e7c5718b0d06fa3f9a929c86716714946015802f2471493e015802f0ffe48e2926c5f30ae548de008800f001a42b45658b1d246e0ff4207922515c1))) (q (q (ReplayFast.packedGroup 6 0x3c4938afd124a2cd44908b490e763d2c59c41ab80422c441ee8b1d162a0044007800d03560c1455d914515c226444c28b3d091a2d228a2c375005a00bc2118354835706ac46bcb1507ba2c7422488d7169106ae0108b1106ea00b4017835303560f045a050fd8e7e490a584c7030e6a1dac4bd81bb03cd141633d8edc835700845888375005a00bc805835507ba2c7458480310022003c0068989131e264c5a48ae1167a45141e68505126a1ffc9268b3103561f22282d00b07ba2c74006800f0022263c570914513262cf44c48b4906ea00b4017802116220d4c58a8ad515a633d41b680f30a0a0efc9168ac901fa2bf439d9249170314ac33845058c3e0dd4008800d1c161cec39a8b810a0a187492e8a86879b0044007800d0d0e19e45868afd079a1cec91e500b80422c441ba838d201542962fd86ed0c6d426e41087f4a05f0a341fd4aff940608421e6c697005a00ac0ed811102a1008657f8b49079a2c340068011001e008457e869707ba2c744c4898b24422d02715c98715b12c1e16f848495ff0f34586800d0022003c0108afd0d2e1cec4bb897b05be26f456c8aff160e050c08891dd0edd2c1e34b8b09005a00ac0a8867103b6352257fc3cd161a0034008800f07ba2c7492391f914fb264c00f49bd8796356a010c3cd161a194401086af079629f246bc3dd163a2c541ba80670022003c006843f088225ec4bc8abb0e7e1d0439a90a48a0b0dd40338011001e003439f87410e6a40bc0498a99129e2b3c55d82bf851a11d41fd42098dd21daa010d1f3164a2c5449383cd161a0bf41ee8b1d071e0044007800d15b219e446b86ad164243f45a48e2b126a2b545698adf141e33d44da8d250412008422282bf15fe07444fd89fd137a141257fc011001e0034249899307fe2cf42468aba8413249c17e838f088e04041b6402187ba2c7458a838f23e62c944938011001e003456c8679079a2c3446b86ad1c5624d456987cf15b6297459085f9160e2bfc01089bb19be142432a85bb008e1512010c3dd163a2c541c782fd23e62c944938011001e003456c8679079a2c3446b86ad1c5624d456a8a0f1a4a2b4c3e78adb14ba2c842fc8b0715fe008428289b9137a273428486550cb216ec07f853d09b6134c4e2899b0816082419a4d25881a426a282c679126a2b546f08b070022003c010800d0a0a0ff4207840b15c2270c26d8d251da938ae5908031005e1ffc408880b1c552e3639f89768a0b19e449a8ad515b6283c52e8337066a03245838aff004214144cd8209008e2e32282c4d30a0a011c2a150fd8022003c00692308e571cac2848654971b270c92790fc91af0c8c1ee83cd161a1944008800f001a2b6458e89931312263c59e8b4915c22e340ed91f912ee01a4033875711ad2e36016802b001e00340178151024a2e3404681c51c161dbc4be824911be238c137524d8022003c006925f10222cf49168acca4672b4c3e78adb14ba1434748853d0e42177c3b3522d806200ac41c924ca3e70f345868011001e003430f86a320ae2b841e68b0d0ca229f41ee8b1d131e0f2c5a04f699322007a53ec02d005600340aa8159037204924b2c825127d0f361ee8011001e00347b48ad9079a1ba41918b1d00d2019c008800f001a264c4c4898f167a2d2457088d792ca10dc246d2491ee2024c23b9212879b0044007800d1ed22b6458a891b06460f7409383cd05fa2c741c7802b005e235c59280cf0d0e29f454c85fb1d1218dc3ff8a6d14ee33d44d18337091a0dac114827094fb0034007801107ba2c7458a838f05fa3da456c88d7164a263c570832300d2019c381898916921cd475e83fd086e29d457e86131c4e0f8437048d78022003c0068f6915b20f7458e88d7153247cc91948d787ba2c7458a88d708922d240068011001e110455d843f1ed22b640938323245a1ad4006837500ce1cfc3a0902f012649b41fd48d7962a0044007800d1ed22b6448d82fd07ba2c741c788d724f62d24929873b16521a0407e860114f949ee008800f001a3da4918cad907ba48c246bc011001e00347b48ad907ba2c7439088d724a70044007800d1ed22b64093832307ba2c74916d2330c3e01a40338713228a258c4bb843723da25ec3b6847508ee47762e78092a14b40bc04982d907f53da658a82fd07ba2c741c78011001e00347b48b29124e03f49169269019e19ec8ee8ecf14ea0cdc29a87210dd228945668d990d5642928eecf69165248b4934867b019e2c5407e892705fa0f7458e838f24a6477492d45358bf219ec0678534a45b2c547b48b2901fa249c17e83dd163a0e3c008800f001a2b84207922d0cea1a843558b251642033c2fc8535a3a20cdc50e8a250f9e366429a522d801a003c0088ae107ba2c744c89221a45a24e253ac0cf0cf629d474d50a5826e07343b54f698d2a3da459290a50dd2033c58a82fd07ba2c741c79253066e4884598926f906224e2929c011001e00341fe840f12c62b82910c6951ed22c9485286e90022003c0068a231a46494c9108ae0a4a7288c6918011001e003449c87ff104a20ec5638b210eea137c3d2885512bd42961ee8b1d001a003c00890a515c2103c34a8b1505fa0e3c06783371446348c9105229906a494a79ec6851e794886008800f001a24e441b88311076209400f8b3124522c82852c695162a) (ReplayFast.packedGroup 6 0x2c96006842d152e2c940368b319a122b3a592c42d164a258a594c19b09552c960068a971b5d2c860cc817e963b1e243fe4b0d801a2a5c678843510ee3eaa584c3c106a12a66006913c91af21bc56747f799e22b3a2e1c4e109b233e2246c78911421fda1bac6590b86195a049c657091a04da034c3ad08ba3ff2017c00d008200fc17d82fd05fe2b8c7538aba8057082c1808338804311a4008c3ad0711003e07e8136801b00340078011004200ac0178b4900d22b6487f8989167a2ba41d6928a80d300ac0108011001e00340348ae900d71aac6cf4069805e2d24015898b167a00c641a922a805f00c4015802f1682019e3559054806301a4010802b01261944035837500ce0044007800d005e2d0493486ab0c3e416c6cf8b091de218742f38913228a1e4c4bc897b117643f2017c0210022003c00690ff005e2cf491d8ae8805701a40158031163a00bc9348b408063003c006801100562bcc46b803115b1235e8c2802080630044006800f00d200ac57990ff167a1c4c86f402b964201ac5988011001e003454c8ad91022024c48c84df0bf201a4018802100560e3449a8ad51bc218e40178ae916c20ebc46b8aca805f43fc0178b3c80570044007800d15322b6487f8b3d00562c74017c989169249248a2901080570044007800d15322b640358b311022024c48c84df0bf201a40188b61159600ac564839f019e24d4016cafb0c7100ae007800d00222a6456c90ff167a00b401581e5029e0084015802f05ee09ac1c084ac9533008454c8b0d16331abc82d4a99801e00340088e9d159601ac59884df012617e401880cf0c7229cc6918a6d1ac200840358b3109be024c008800f001a491c1da8ac712761dd42868923100a20dc3d287d9119e007a034c00f001a00445708069163a26145a48991167a2b3c451925312f101a6006800f00222b840108069169226045a083b124fd0f36355927c80d3008459c83ad004211a4049865106ea01a4033800d070a497421d84a9229606e408f40938022003c0068afd001e003400880210126007c87f83cc812700c40358b31004200ac008800f001a00bc5948ae91e322b241d682f724f24944945826b15b21ffc4108b2104762cd4563877520ae024c39c8e11087e11742348b19169225344c08ae116c2453c5658b25073e24d417f80cf15aa2a1c54e8de1147617dc2fd8e9924b62a6442a90b89c23003c008800d16522ba401083ad20ae00ac01782f704d608ec93c8ad91c222b844c08b4923f247ca708c00f002200345948ae900420eb417b84ad039a0dd41c280f3005600bc135823b20ae024c39c927915b22cd492887ff1e322b240188b61229e2b2c592839f126a033c708505780420dd4233811b0709402e41b8942965300848f88b4913120f3670f8b4080630084008800f001a19d40188b0d16522b648058afd21d60ebc58e898f132626245708b3d16920f3482b500b8022003c0068b2915b200c4586867915e6415c570898f23262ba2594c031161a19d482d8020806319d40108011001e00340938b29164a19ec342868715fa2b345a080312452402c6cf8ae8a0170044007800d003e12244c58b490e76389c4bb900b11724512594c67500420044007800d231e2b8494e8b4124e246145948939163a19fc4c88acd106a2cf294ec00d001e00448c78ae100421a044c7898115fa2ba40018b48a3270084008800f001a461456c8681161a0ebc8c9518f8cea1c4c8c7529b8f1222dc8695299916625e294bc1bf023d4a5646d876ca52720842474031904600c4015851f0d3215ba948c40b251f083419e528d8a5619ca778c067006200ac008856b0a6240540478ef08197104c065833ca51720e4928527f8022003c006927ea5130b3c25651938d46464a93dc60124f54a1e233811ea50b13543bb87a8a28b4514010527b8e4a195a936c5eb11d5497e4dc8046a4bb00841ba847312f20e0c4bd82dd21f9494e010847b08f2024c87e924d917225da923c021005600bc8ccc82523312cd60108375122e245459a8b4908d23e7a918c5f90cb148964c6801ea3bb1b742ed884a96230ebc08985be87bb044c34b836080d70044007800d00d62b641ee8ae1131a2cf44c78b1115d1451623c847b012543fe01083750022003c0068993130e2ba45a48dd908d243f43a0873b12f20b741c1838b075e047a035c3dd00d5402e010806712ee25ec16f88c508f6173c778c1e70edd01ae778883100d53bc60108829046501ae034803100d600bc3e487c50f06223259cc02106ea00b401783a506a52c560ee8768962300841d6882d24a1235e0678ac887bb3bc459c41ab8f0643fa010d231167a00849128b30804300845888375005a00bc1a981ab077e2c320d5cb1500422c44006800f0022477456c83dd163a263c570914516320c144c48b4924622cf446b891b035619d480592471642204449a8ad319ea0db407e91f115f9491e8ee802116220f7458a800d001e004456c8b1d131e2b848a28b19060a48c459e88d7123606ac33a900b006200ac34985f30d3e20e4594856d164a03f428185f906da490e7838658a47b0c242ff8a86a4630044007800d23ba2b641ee8993163948b62698cfaa443137c74c89050c7147ce87e897ca3bb00845888e9d86ea00b401783c106a512360e68e9c835706ac58a800d0022)) (q (ReplayFast.packedGroup 6 0x3af41fe8edb1772137c5e08869178a203c7278d6f0f4a1eb43ba8207177a209413a4d6f97a2247c2fc808301022a6c55187cf1bf2195c76e863901e62e740678b991ade108c2418d1c9c9f17e41c68eff0f4a241c8e88b991ade0eac5d28e4f17393bfe2fc8a9b15461f3c6fc8edd0c723bfc5ce52ad9e3a257a7a7c353015e38b279ac4cb0a553c6e1c5825907093c560bd83f89e27020c04080850dda1cd45da4f05898a13fa4aec17b0dc920fe26284fa8f5f1e5c5e0878317721ebc5e6895d17920fbc4af8869178a1e245de8801107e21543b98f0512ee1c84763c6750d421aac7228bad1752248c2fc850d1d8d3c165e283ef014a02845e888950d421a5435586af0eda2eb45d88ba9172a1c842fc92509d8f137c32a87a51d5b2a7453d4e35898a33e25d0c8a91e352a5e34a879692bb25745e88987178a1ebc5e68f1d1e2a257a4aec7af179a1dcc041808100c60214032895d178a264c5d28f130f2e391433a89191e0a2ee478e8e8b12c6257c1b384b3126a1074445883f21f62ed45698ba112f23cd4300894f139525763d78ead17991ebe7a78e3517a202940508083010202145de87af178a26444c68ba517920fbc3cb86a10d563914259876d175a2ea45da87210dda2cb47e48bb88f5f2ef471a8bd10ee62a5c5e4898f122e2e943cb8e4512ba2e5435186ad175a2ea42fc880b0a1a1ebc4bd897708c611a444988a317422e743ec901d060a43823d7ce450a1a17e43cb86750ee6029405180830102021439087351cfe2ed444986ed11e623c459687af177139165d8873b1c89257674787970cea245c05180a11d8e2ea44ae8b9d08d20eb4256495d8f2e1a7c5d685f90ee625744bd8977087e118c4518ba1203a405e1828da5950e28ac690495d8d3e2eb42fc86750ee6020c04080850e421cd476e8bb514f6251c3768de1150a2a1c4ae917f060a2e640ad8da49d8f3a3c48b87731016143449a8adb15a634b43e787d9112625dc4bc872108d240c45ce4a97977a38d45e8890f121a02940508083010202141f7879709661db435086950d561abc33a8bb50e422eb45d88ba9172a251c37686011d222cb453d8bb91bc22a143c2878710523a6c761917f152e24ec5cc80c302b60eac80b80c09c6b25443b980a5014602840418081010a25144c08983130a2f245e28ba507de1e5c3b686a10cea1a543558721175a2ec45d485f9123e3dec87d8e35177a143478082fd1e6a3b1a71ac7890f0238d279ac2fd05fe3cd45ce4e35903a38d2955c15902ae02bc09252a981ca1922953c571239a15ca952c3a506a14a8e17b88eca28b206c8a252a188622d3294fc837046544b666d912ca53b068c72d928b803603aa93fc28f10a149761a9834f0342497293cc311069e49c620f842100e549a6189878724cf0d4c1a787c30f8a06842d8925d856e01ca683c79110820ad46838888a4b70c7418f8ae2a4a720946ef51319ac21f3c89852518cfe41aa91dc60b2475491e3c387c6a4771a3c32252298c36186457152218b66069403950818c0e42028fdd1f30e3236bc6dc91f9884a25828f9c96312be109c6dc51f18bf61a0c59a51e9969a10d44b151df953e28848dd87a8a3b317cc34f8766a3af20848d7c23d0fe93ace42f8eb2a32b0fc48c9918f0e9e47da8c9c8bf08d625e28c7cb9d002a004c00b8ae2a2c70bdc47a5153a29e31444c48cc0a29f26044c78c52a2970c543c4831316ba0c4481085a70982131c3f98de5228b2084448513f8d06488289ecb0b1726272287fc79b237543f630691fb1cf543ae05d8d1295932e5400a801700262b2286fc2fd124e499a86cc2fd071e0daa86bc91107060e1c0e2811ea197068407450bd8ac2396a85cc4df1d29425e1a980b51c593bce051809f04de24dc1354e8b9de63a2a006c00d23ad415e00691d8a0a700348ef5047801a454a81ac00d2329368e0068da2a05b00348f44d09801a3422732c00d1cc9409e006913ea04b00348d74af9801a2be280cc00d22c512060068480a023003486b4fab801a432a700c00d1c013e1e00690bc9f07003484b4ef1801a40b276bc00d208d398e0068e629d9b00348134e9d801a40d2044c00d011139e6006902496ab00345aa4087801a021a01fc00d007d022e006808a808300340204e69801a4062021c00d00852d760068b5c955b00345564e5d801a3e1a22dc00d08b536be0068dae911300344444e09801a382253cc00d14f138b60068f829c23003473c4e0d801a39726dcc00d1b7137f60068e2c9aaf00347344d11801a37f2687c00d1c19342e0068d1099e300346ab4073801a01ca5b0c00d1a152d360068cf0960b003468740958f2e2b746cc8ad30f9e2b546f085f90cf23c2c48c80a50142027c0418081010a1ab45ca80cf1d3618e437484d109661db40498bb50e4203dc32a80951d9912ce05280a11dad025606785330c023c2c48c87ff126a3a2456a86eb0dde37845078639096643645a68095160a0cdc19e83010b86414a4aec6750d3e1ab45d68b950dda3a6a46bc1a503320fda3fbcb610d3e25744b1800d122225745a488d719f2193454b81a10fed33e62d884fa96c300345a48a970fee24444ae8649166306844b148d791ae2d224aec00d16922a5c4ae871d16612d26389895e9683168c2c64b3d832e05f259cc2a705212cd65438ad51269) (q (ReplayFast.packedGroup 6 0x3d245fb52b980c2004c81a4a6f8eea29ba95bc10d01de056295ac23b07054ace23c92aea5631d3492652af917625e2956c2df1189024e17e85f901fa033c33d8391243e28ac5188de11b322a0431b86e90125345e68b921ea52f018400a801700262b82298c53124ff15bc2b885a909fd49ee0e28d48a4af22e46405235809609d2905c04b04e547d616e8efea3c3046c3364eff80c23bfa8d3c5fb234d02561ca80949d9f0bf47674aa187222a825b8c31b16e1230e030819500e5230646080911185170e01385c2a3af00ec8f051a785fe469a898c9232261025648f8094a39b0bfc9054ecf87223b3a041c4c5010541f6599907c9783247c5e051b5924247d2550c92715411cae48f872a9e1321ec78450238bb6408a818c927206146ae45691d6a33f247c93d5175923245d2814c78d20513e764a68f9ca33b1e4493f514391662c72866c3ad246942c634591429fd30c5c8da41078362041a7d4c2d521990fbe2e883ee9c6b1ed471a4b3983ee2ce27c1c0b7233d3df63c4919c9e8726446244f3f8ade172c2b94f2f9e4222e46524f2180c200540098017158d3c7e03080150026005c5744dc79b8e3c4a78ec0b7252d3c4e0308013002e00545ae4f0b847e32a21afc06106bd3bfe00a8f829df727bc53b4ef3883a258a771c82f12753b6e10384d10f913b66182836e9da3114481e4ec7871e3cba75ccfe909f13a7e18e89129d37182c48940c5818a0ce274bc66112713a3e18b847307053a2e187811307520e1a742c01901d139164148d8a9c6f033c1c883369b8703941df83529b0307fc1244d6f8d4e1922693c0c306ad2f46147884c979b184c6e14bc9846e0e0a5e2c01901dd2ef62208eb897730efc35380e51f452ec6451846312f12eb600c81ff03ea38b25d4c3ab12752e9617e836e974311a47354b9d803603a25cccd9f215204725cad1e3239a15c25b4ca0f067926de3ba87da8f2f0c3c8d544c990b62702259c27504e607d411343ef898e14aa052c6171225028e434895e81430b2c66f40858c021c94748408389de2da2040c50d1f51018e464884c80c301841f78bad00c62f3405280a10106020404287970cea1a84351868b0d3e2f245ca8bb1175226044c78919131a2f445d28bc51d1e028c49a8ad30f9e12cc3b68bb50e421804264406187de2eb437f806089933b747488b9d24ae2ef2051c0a5014636021f7c063179a0fbc2648bd113021e5c3578bc88f5f1bd426d863489930fbc0318bcd0f2e1abc5e484c9131a2f12264c9b7099220845de44c98f5e0fbc3cb86ad1752391433a8f4309911ebe0318bcd014a02843748f130ed9132605180a511e221542fc8e811e7e2ee21f7c063179a0fbc5e4898d178a132430f87970ca21acc41c8063179a0fbc5e4898117a226345e2861f0f2e132432886b301463d0c4e743ef8f2e13242fc8b950cf6018c5e680a501460284041808507de1aac3b68ba90e421ebc5e88983178a20dc47a88f310aa3c845de88cb1d22219c53d8bb9153a1dd44028e968f5f1c842fc867b1e262e845ce8edd14f6378431a8e9b09a2137c5cc8bb910621ebc6674ba18bf219ec7428ba513222f145d08bbd165a3a445dc8a7b1052378449d8e9b1df5348640b893a9a0318644894a95872a033c20782fd1a2e0252397c343152a1cba669c0cf06792f0607d872d0cad2a5e1d68f9e8c3b186c69344c99762132454b8bc88993018c5e68e4513022f421a3c0eb06a90cfe1038d5c812b112469040658b161b72031c06517a2018c5e492ad1e3e2f02032cf1d12c639140408083010a3c742598bb50c020294050876d0e76018c5e487970f5e019404a833f071a340474f8f0b173a2e545cc86a3061e244c11f8f9f0b7225d408587fd0992187219fcbb91d1624643908675126a2b4c67a87cf0caa140c5e0929911662c74114823f087e020c0408085173a3bdc1b582fd21f5027e40d8cd2812b3b6c9564065a55a42c40318bc9177a38dc72280810106021478e84b3176a180405280a10eda1c843cb867500ca1a8c34f8b9517523a7c7488ee11b2101965de87751c8a020404180851e3a12cc5da860100c62f249568855014a02843b687210f2e19d45d680650d5a2ea47488ead1d3101965d68bbd00c62f2471b8e450102020c0428f1d09662ed430080a501421db439d92ad10aa1c843cb86750f5e2e543598e9f1b222b545698095153a1f3c5cc8d5d1dba081c5ce830f12260e9c84b4063a55a215405280a11e3a1db439087970cea1a5435086ab0d5e2ea45ca809f12c60d1c0318bbd1db62ee44028ec680c70ff43d78ba1178a35bc0318bb9102e0cfc49d40639742020c040806300ca1e5444592991da23bda6b7cbad176217e45d488550106020404290fb019e35bc5dc84df101e3a526b7cbad010a020c04090fb17621ebc40b893b071a35bc3e28d5509a2130c7be91d09adf2eb40428083010243ec0678bb10bf2081c19e8ed1143a3b8c5ce434797522ec442a8d6f21610cfe1a3833f0f8a355426189129adf2eb45ca867509be1dd45e08bbd1db24a644598bc5101e35bc77f8e4f904a24ea6b7cb950f5a081c33a87af0106020404288251da23bcc3f98b9d1dee08a42818d0521f5027e3cb86a1175a1a545d886af172a1aac5d492ad10aa02940508f1d0eda1c8433a80a3013e02040428bd10ea2) (ReplayFast.packedGroup 6 0xc3c1d48387070a11ec1e8835ea7b7245c48a8919191232b411f8e8aa7b30ea41878917122a24649ec8c89195a41c47458113048e09142388f8727ba2b4430a93daa7bb3a2c1d4830f20e211c41238f870226185c9edc6970cdd4f661d4830f08e63a3c1c29071021e31fc9ebc24723423bfa991c73726454f5645382ed11dd4f4e1e281e502a54f46401839312694f3e2fc891f1e01493e1e384a709520bc40cf80728407213c42582030521451e9279146a79b03841a853cb847e0e1a9e4c42b085201ca9e2d3c50dc14f1e3068e7b278b1b740b9858300e54f0e486885327832d147d453bf8c32186c56353bd8d1e1eca9ddc71312c54ee648b891b18354ede9da8bd9072e2f529dac3a10732303a9d9cbe70742312a8dbc771236e1d9a9d8d0d7046e01029ccce11273225844af93af8e36414a9d6c2a905294eae1de8f46a753085c3e253a78e2a29e29d2c27710994e8e10a834ea73f258c4af939990fe414a831c7f520c61fe29c1c60b27324e0c64453998c164e6464386110c1e2bf49cf898d19064e869cb88b1115e485400a539f8c164e649cecc87131e310a145c28b00294e6630593991cca310c4c98c83273721a45a453998c1632029cbc97712f2072439f846b00294e56488821908660d529c9c7fd0fea20642945391917e25e29c7c41b083201ca9c6c9672717109c2128072a713258c4af84271b454e1e48688bd12fe175c3fe51a18e7e46829c2c45d07054e0e3058981130e26246438c831bfa310a9c0c50d1e014dfe14183f2a543229445380129adf03646b7406180c24a82910c06124414976030925ca4f3018493c51e980c247a28fdc06123f547ce03091f2a4d301849344a9980c22a62006c0610019415e0309056a0a70184829504780c2411a81ac0612069368e0308da2a29301848a4502d80c240b2684c0611a1139960308e64a26f018489b51a980c246a2813c061204d4096030902495f3018457c501980c24062240c0610901404603090109ea701847a94fab80c23eaa700c0611c013e1e0308f869de301847784ed780c23b5a731c0611cc53b360308ecc9d3b018474e4e7980c239e200ac0610029004e0308012802f018400b503980c240e272ec0611cb9116e030845a9f1301847c44daf80c236ba444c061111138260308e0894f3018453c4f4580c23d12708c0611c2138360308e0c9b7301846dc4dfd80c237f26abc0611aad397e0308e5e9a2301846884d0f80c2343a685c0611a15354e0308d5299e30184678404d80c201326a4c0611a9101ce030807296c301845b04b4d80c22d32582c06116092c861fc83f303822c829bec803041a35741518334a6f7207c45593798a3a1fea9bbc0611dfe004c00b801500861fea9bac77510061e929b9c0610e161c1c03953718c161a44325536f9222183c3088353042a00fa4d9c67d13654db61598226a6d710b41a880af023e2c9433584cf0c82140403780eaa6d30ecc838536780c2414c4b09365856a0d5287ac061002e43d27acc0610e921d2c7ac536392f247d41c553618b6216cc326526780c2088c933535f8ed61dbc2d585f4a6bb1cec713897705be11f496381bb0ce24d6e2a9876ea6b3018439d8e2712ee11dc6a493578cd619c430b811ca4e301849385355856e0ad41ab53538cd619cc34d811ca4f701841c387f924f61fd25e6c5d50c261b9c5e686dd26a30664960534f931a263c626534da69619b4305861701d54d2e057811ca237446c32c4ce18d2a33829a4c6490c9a1a7c27d534780c21c4438a8072a68b4d146608947192d4d164a2894b19294d0e65c894519752c360308013002e2c329a0c85110960b64148533f80c20054009801715754ce60309333267210cc6d7533d9096213c3c8933b85ae0a4299cc06126661c646845337986e253c648533580c21c3438790531a114cce03091e912bd4cc6625898919614cbe8a98cbca65b309c4c48c38a65701844c08a9918113e9603088791f4a2be2994c06109ea43a43e087c516f216cc15a8072a0170f1c80553278ba2131c2c65325803a161c149532380c2160c039870502da1b82990c8250fe9360e4138d82a63f04641c5531d842e40aa98dc31f063a2b2a98cc01b023d4c5e45f897ea58306fc96053158336079a989c98118114c4640a87f4a61f1a0c40884df0a794c3628d866aa41720e4905530b87322fc2984c305129e3dda983c22b041d4c160f2876ea60728444e05301907223d297fc2f5095d4bf657d8934a5f7018447688eb05ea17c46d78d1112d1045e08b8086a5f32bac5388ed4a5ef071406052f590aa177c4754b9584ce2e52979c451060a0dca978c5f50ecd4bbe030875d03c629e447852ed847639aa975c98318094ba611c8270a5cf1a5433552d189be4b42972c2470fe94b8e22892e1950e2bd44b952df8bae0d7a683c0610b16160c0b9817b00e6341c04452dd89be19dc2fc87751d224b6453d52db89be19dc48f85f90eea143440292d914f62aa4748896d0fb14b6654e8de10f4a255431a52d78d560f1c93e52d5897e392a969c4df0a1a4b464028054a59f126c3b752cd8bf219dc74052cb97e60c145f852c98b4a163a757c38f1d5d4b1e0e2847ca58b1b9c36e819902f94b0e61b885718614b0605b817ca57f01844bd927b12ed4af6402880118c14aee6028bf91802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x309c8d38c50925f149402147ef802e2b3a05dc6870d062f6a034c9151232322405d860b0c2a01a43f7492da6d6504204fc781013d24ae29287fc8177245448b8cad1232322405d892d125624bc65d899318a6501c07680ef022642fc34b81e500de068c33687710e7217d2497c92b125a245448b8cad1232322405d892f22a6501c07680ef075e07940d08a0ca80f046418d8b31875a4f2a58ec45d07e924be48a892b125a02ec48b8cad1232322449781a301de03c408c831b07664f2a497c915125624b448b8cad1232322405d823f282601a4a0383b3166203c2495c92d018624bc49580bb122a302c48c8c8911fa23e458e8c5322a6264c65d868b0e2647ec3228c3d09a20ffc19b8a231a4643044b4885510f21e9465150c19e8a257a6d8c23f075a20847c44b1d922a245c656891919122c740898db1075e149486093ca963b246448a8c890d1624b448b8cad01762c7411f83ad282a50648609407152e0e1c00c81c508ca03a400a819b03461ce43b5541980361494074866b0ff201bc0cd81a30e722084a0bc5f50ee1501e8609406a82b243c3c6878b280f0e1c08c8ad09e6734444b44b1d9b3a3ccc08d81190e724ae49f582471b0524b648a8917195a2464644823f125a2c748588cc1131a32ec345882105ee39d4841804d1b06367487bc11927d53e2693d8a96963b42c48a9492d922a245c656823f125e02ec6058919191223f447b8c79282643040348ad10232030498f93cb02b610fc1d983ad17de314c8a980cf132632ec8fd8c3d07fe43da034c915218231e448b8cad047e2464644878d1b0601a4651849190360a5610b8d5480d3245448b8cad1232322411f878d1b06319c497892d125602ec60588fd11f623e426f8f8901e6044c08d8bef019e18e45398a771a4627bc4d187a9026e0cdc10381cd07fa12441028c53075a01a454b84af08ca0bc495c82950a4e501c58e4f89922a245c656878d125e24b405d8c0b11fa23ec9e58f9307660eb45f78c53019e264c31c8cbb14ee20844d18ebf091e0cdc7c483ff1879504e48a8917195a08fc48c8c89003a1e2c29287fd0ff2208465d899318a6501c33994110021501e08d9406a817263465d54098d16192a333c4311aad02ee48b8915123202ec6448cad0cce502433493f2a813245405d8919191250243338917195a0c3ca09940b15a2505498f540b8176245448b8cad12323224333878b282e071ca0587392571502e65682472815505e48a8917017632b448c8c892812504c333830f071650561239046a82702ec33381c928260d7c48a89190e723222a09c9150176199ca049411122e32b448c8c89061e1ff4486878b15a204643378387074a314c4c98cbb22a61d4c9cf54118392176c16f940f8026005c56854098cce245448b80bb195a246464482450f1a4fcc6d586690ffa4dae2ed81c905be00526a6c1190c2e19ca333c667122a245c05d8cad123232246a6830f28120e9c11f93f3038a04649f58d8324f6206c4108cbb1326314c216940d069e149c10a87fd15a2175430a936aa81b119c1af830f074a119495c8386a8130c3c6609153131a0e94233846519765024293801527f15026a048673070e185c30a824515a1502608c838128064fac3fe4667922a245c05d8cad123232241878667281204649f5891302324fac08d861515a20914a05d4070ff950267c986730fdf185c30a8ad08ccf0c3c292866707163e4c3f780a515a1199e18781190cce4fac4895407996a501645b88b52571500e45588ad2571500662993fd932632ea9ebca03138902ee05d921388f6484a81cc8a912f936ae18783a71f3d02ee48b891927ae11e405d8c7f27f62b1e45e8b8c81774f5c23c80bb1b56353439d8ac7272a4fe481c8673121a185c5ae88b3159d4fe629285270026010a9cac2450f1a005445e8ff2958f1cec48b8c491e424ff43398ac70c2e263c65589770b9e4fe49ca8daf0eda258c9ffc19d03cd4ff639d8d4912ed2b1e81c86730c2e2b1a9fdc0170026005457e53f3861e0e9c9e553d781760c3c48b891907164f5c7138c7ea7cf263c6554f87848e3e1c33940bb8176046439d93e727e625da9fcd3150ede1db434593f5834603aa9f9c8b1115e40d29f3c91727ce329c05d93f3122e4fd423493f7932631229fac73b122e329445c897ea7e702ec95c84791c4d4fc64c68caaa7df0c3c1d392b4a7cf02ec08c93dd27ce4fac3fe85270cd24ae423c897ca7db01cc27b8644a7d71e343c5803ea7cf4f7405d81190702091c81a874d12f94f663fa82471b8d02ee6a68919023e02ec48b93d918fd4f864c78c86a7b30c3c9ec53df904e1fea9edc5cb0a514f6668a8c809a9b0c3c1d493db27be4f849ec810f27ba4f9c81a8d4d011609143c687fd0bae25da9f4c6a3268e19226a6d3d9021e4f7c18783a927b64f849f3903527ba1e2c29187fd070235329f3c24708f20e0a9eec8bd117e4ae29ecc91927b64f841d4830f070e091c9ef824500820e1423d835f0a4640e43c593d927ba408c64053e59326320a9eed3db27ba4f8281cd0390c2a19ca9f0d3db07520c3c48b891918fe41c4089847908f63c8448b891918fe1d3434b93e10ce14f8e34b9078a7bf4f6c1d4830f122e24640858387070a11ec1af93df18fe185c3a6867327c317644bb53df87520c3c08593caa7bb) (ReplayFast.packedGroup 6 0x52f64c38cb88cc7198c29454bb8392070473d54b986f624f2a5ac60d003252d2a5bc91d194952d63249475286d52ce16882df11e152c60348921184152b6a5694af8f225282a56c08d0aca183400e8019286e05f4a3a806f222f524c27d45658dbe007488b85650f0e1ef4a3594ab002a05e40e486e31ea2160c14784f9109a206441588c8a9570c7416d949b85120812a35c47508ee00522b2d1170dbe007427f8e7d09fa01bc2d485610aca51ac41d949aa95332d465994a793065202a52cb851965526e0e4801508de11d422f828906be0c7400c932f046203bca4e820504ca526c0928155236d526e309949aa93b2434a4dc96707c21b92a4cc231265d51ae8ce946b0dc605e400a845f08ea4cbc41a947d996a32cca3dc983195d5166a3d947ca22f007400c9459121a1ec427f8e7d00de445c36e54598dbe52642ae856129361ef4a4e8f512942516400a54a3a00e253461d54a185be0b5c426549da8be52740e4801506be0b5c10289110dca064c3b8549d8dc605b400a835f05ae081448886dca9371b7ca4c855d0a9a007426884ff1cfa525c037945f003200540be82df1096526c3728613205220ec4af8f5505a20b7c10387ff29424cbc478846529395286803947da8fa3302a4fc91d1242306aa4ecc71042a52746508ca31302327aa4ecf950f522a6ca4e8c031eba272ca4685f9130e3212a4eccc1281632faa22d44518f1526e00c817d0e6a1b8aa4cc01d09fa13e43c387bd00de168ca2fd45f292f07240e086e2a8bf006400a835f02fa0b5c3728911040934e623d847900291b7e69c945f0dbe1584047860d003243f43249475832a05f236fcd3928ea517c36f860d011e024424394958f0e0c6448946df811e34e4a2f860d003a006427d806f0b4605f436f4eb79f2a32246568eb718cd51d6a2f860d0e9251d2a49c5610c9151c617f86fca8bf0074a38857b0b92174ca2f84f8a92319e4640548f82aa055c0cd80eea8b701a4a2d8c84a91b31cc2fc8c82a917184c33554719a721ccca385489a79251fe1d2834ea8f330b42fc8c2aa8e3023c00e80190dc605f4037819309f215842ae8768a8b701a44918ca8a8af1d2437146df8e661b7a69cc31d28e2183469c947128ae0074a2d883509f6168ca3c4f95a8fe3e54644545b8e66516aa3ec9451965479e1dd91e6a8b7515ca3890fd07c2516c0b9860d0dba15ec2ea85c900e6259c8bd932fa29e4cbaa2dc01d0e92516c2bd947ca8e3515c4169470a8b71d24457945aa90f0f041a754858f1a244aa41cca70a1a31827cac91d1f293d567aa8c9aa90332ec4c28c4ca8f7251465a5457863a51ec3c3946f0e6651eca309456a8ff248c7ca5465a33a23042ee5457a8fe1ef43c39457063a007427c94650b46467437188c107da1fa4102547f8f0e0c747e0547b803a51c487e947b0af61b64a3ec5c928be13eaa3dd47128f31834a3bc7330db951c6399801d09fa13fc2b085a90ecd518e1a78355077e03aaa2bc74928e2518c418874928ae1834a3ad46d0db9515e00e874909fe39f427e85a928b61584a2b5473a8e6249c4928c7ea8e730544918c1aa8e351ac2bd938ca8d71b8c1f08966a8c70c74a31878728d651be3068912a8d7518c419946aa8db17544bb546b88c6007427c85a3233a51a6659934f1961519e17e836aa8cb1ef43c3831d003a13e42d185a90dc617741f6852d0fd60812a31c74907a220f4a30c55d28bf15843b3545d80d230844938c84a8b71b7430684ff09fa16a42a685dca8b31cdc0dd8768a8af4dac3b354558ab616a427c5453871a0e4c1c3918ea8a333941b5544f8b66212aa26c2db09094bce49092f2a89732ac3768c8ca89314342fc853d14be294aa23c06f00e210eaa22c6790e623222032c61900c9510e226844f19bd456611183b906ad355e8ac8d569cc301a41cf8e609e6b24343c0866f0cda175c79a54418e7a1ce4a07c015281d50fe2d485af0ee150f6175943b88ca12b2a1cc2f7104209ca9fec95f27fa258aa1bc60d21fa3d44372491b8e121834808895f10de368c0cb81a121fa1b947a8864c922b264c4c68c531c123302034c069123624529fec36720a6314c43f93fca86b20b4475514fa29e50ce6278985197d50c676a86350bf631ea9e6c07327924f32974c21525d150be2d793c89b9f17cc6e75407905a499a9dcc69f280d465618689ca9f2f22cc4bf4917808a151248acf97122a30949dc9195122d4f7e4878352922f245c9ef8c1e89231e04248542d843e0d5aa15c98d1845509e39d897ca6e303949b853df9326303a9cac78110361fd282cc15f20b1484e28f93de922f245448d8069184a4ee448b8f96923304fc9a549178e76382a034c91900d2245c9ca9212a80f1e0440c9328a427501c45e88bf24264feaa03c97912ee11e423d873f27f54e5648b80690e760fc46ec897b12ee506c23c847b11524e540099406a83f0c640434917a83e245c48c8c7f00d2389c6ec84791892509c4c98ca6a853044c34b86711c4e25dc23d8d48a84f25ec69b847b1e41509608983af0711508e4588978a8431a34986541f922e01a448c873b18fd5076026826aa83711e423d8016a833192c5bc80e8a82b08ec1c44ceb904e1464675541385d609aaa08c47312f54de645e9378a80f29f478f515388f642fe0878388a13722a484d4a0d819e)) (q (ReplayFast.packedGroup 6 0x24b6a95949d29762d94a988d6f2a5213b42b287ff125a139c5688ae12502546a496d4bb2a521c84306843f225e54b437288930bb624b41f68017252e25144288acd2a361dcc3c48f21123a25cc57b8aab025e534c9fd552b8e6a54c26b7d49d0c1a2d94276856505be117ca95952d225e15842ae8d6f0c9203748db5531a93a183436e9461225d54be2ae8766a93b2d9427685651cfa525c4ae933b2a5654b44ba85db002e54bca4e885107be259aa97c4fd0116546c41a8823119154b6425884f121a0fb4372552b85be336c044533b8dba1b8c48683ed10a12d964af8b652a5a13bc2b284f5297613b43d894a109ee4ceca95952d297613b45b287b10aca13bc27a84f70e6a4cee30694a11cf61b747fc817d0b1201b40cb81932676259c4268ae12a5e2b444c08ad91e2f20a478b552f8dba162445185f50ed954b62768b650f6252842b2952d0392408c00b8013225a20bc415801f2a5e257c94b552f8392004c4c690f4aa5b13b45b287b129421594032912d105e20aca838ff912be51ba7fcc61b1ff2004aa83c1c1010e186c370546f95c2489456c512daa1651bc27c4b6592be15942768b652976524c896856509da2d94a5d95072a57121c24191852a35541e2b284ed16ca52ec39a94938c1a1b74370912f28ea524a896c56509da2d94a5d860d05be445c89685610aba1924a3a8e7b0e6a20ec4af94daa2ef0bfc8bb54db85a20b7c47894bca95b32fca568cbca96b30641cc8be296cb39f4a4b911716ca536436e90230bb63c14038933c96cb39f45b280170dca13fc486946f80e24d0288bc2df1eb340ec99e44ed8aca445ca378f5912ce0f842128427286e01cc27984ed29b53d662b2911728de3d64277943702f62b3a7acc565222e1ef4a3794b52a0e3d64417950b12ba2b3c30c80170e66530a7acc565222e1ef4a3794b52a0e3d64a8d8ccd8c3a3334a61c61d297e1b727acc4631eb152d604882d705a252d47a8895d0dca02241f0817309da530aa94c0130ba62572a6dd50b159e257630d895c9eb3541c23a94db0e923d6478f9527931e4a5aa6dc4752a0e1874a5f94daa8df257ca375525994a22546575521a2f601caa37d46f222e5484414947ca8f751ec65a55238ce619ac34e8f82aa4351bca72551f80d252c465f551d905652f2a8dc733281e005c009926ba4d64a5aa8cc733002e004c9fd867915e5545e4638f12aa2b19f433c8c54aa27543c63c550b8b46130427c54bda8163304a5e8cbca957173c3b6546fa956445c2b2846b0f62542ca83946f0e925342a88d1691da952ae4af94aaaa1b30e460382ff07b1530e15c8072a95752ac88b950d10525206a6191c3a902529c8e1550f98ce19dc644550da9564cba877c30f1e9e0e1a585d0ef161552ae88b87b10aca52ac306873528dd52ae39a94aaaa171864a84c61b159d541e0478f51292d541617f83ff07b1540e660891d195552ae2b294ab2a06186430d94b5010e11f2a81c6e10dba07047a894f3812211f2a55d1170f62159423d946f0c32186ca5f86e302fa01bc41984f8a8df244c37086dd017a52fa88bc56529561834a5d9117286e05eca5f86dd28de117ca79546fa956183488b8565286e05eca5f86dd07d652eca819505090a0224262946eaa0b11d4a6dd4db0fdd540e23794f38e661fbaa69c68f1cd152fe7a884c10115445e4af94ab2976183488b94d3297e1a84a795501925e19baa7dc30f06a5539e34594f4a9a7445ca5594bb29a6121c16f82d129ce53b4a7d54ff930232caa7ecc250726302aa7dc60d29e750dca3a8648a9a753cca5594bb0aca1194a6994ab0c1a476489786dca9f3143402a54f787263072a7ac66d0f664ae408c8521008553ce88b8cb329e332d4a77c985189553b63ac88f0a9cf02447a894e70dc553ae25f8528a9d302dc08f54e7a956183404694750c92445c35094e5996a32cca71c9811961445e39a94ab286e0704a3a860d0dba168c2609116a9c317e473f54df8026007aa57cae1244e2b42a55c565295e52ac73e949729a6187436e8ccd8c322b3a662ccc518420e3c6274cc5998a3332a6ecc41072e304aa57c565295652baa6bc30f1b9552be73e949729ae121c24194af16ca5364a3b54afa8be39f437289110c32186c27e803f00821584a578386a9af39f4a6d8b6529ad536e3a486dd29b3186430d808aa9af515ca684b65802e004c5b284fea9ab1ccc00b54d38e66534600b94cf80262b3aa55c95f2955533665a894d1869532603494c9197d532e0348ca9123a32faa55ce7d0aca52d436e94ab0e6a51f2a3ac0b128e9532648f8c848dfb1bf4520890aa98f264462054c59322310a80ed01d196552d630c861b011152be24d8770a817502c65f94ad930632daa55c2df05a2517c47854a998be1a0c638545f8aba16a4280443980de01c421c46df8a9a12fc27e45658dbe1594a5d801528be52aca5794a8a9571e1c3de94aaa953517c36f85652976005423a943707c2259c22f82d105be0074a5694b52951530e6608cb913163142a60d49f184a249465654b5906a23c42d484faa95b517c2b2943707c2259c36f94bb002a11d422f932ea8bf1b7c2b294bb002a0b5c16f860d295a1e1c3de884d296a3d44a1b86dd28be065c4b386a1002a0b5c3c382df109a0b4439a875911e252fe65894bf28172604a0554bf9982) (ReplayFast.packedGroup 6 0xe4c1cf8bd4ab2b556439a95610dba1b842b0855d1cfa1da40db9492a44f004c94b8015244e503aac9c281011208d41025591990e31dc6048d4717d9563e1098204ab1b05dc043541f8636507a276d00d09da183472584ff09fa517c73e806f0ac2186cac4958b8e6a52f2ac4c6e302fa06dc3b45035a06a561e11d838307160ecca74558592fe560436e44eda01a0fa427694bcab07087c1a7557f8e621ecaaa4c983183d3c5e4c18c4c89db5564aa484ed2afe158478b9391107956062ea8f50aaff13b4a1b86490e9651d2aa4ce4b1cfa1cd436e500daa924034a9e80a2aae3309c2248c0ca01b5524806890d0c1a392c27f84fd1cfa01c4425885126822294145873728c14036aac9571201a442c89785612a8f07748e5500daae25524aa3883905ee01bc2d184fd2ac21b94ab9900d0c924a84a76557d880e0f6a935c01524d6503aabdc66f015e39a2abcc79105162132abbc791050a2142851c16d02ee428c0395571aae24cbaabac0730522037404455738dba55ac3725571aa92228c1f48978a147428c043556f990e32ac7488c64a5973d74965556d870a0e0c01f8241257155ae0e19474aa935524ab4d53d12bd5526aa494e4aacf2f7c33e8bdaa06b004c81a8eff0715559661d84511845558e3458360aac344bc27d85af0db9557e61d844318a155261f4897b28463c5aa9ec7091c9552de45882ef11e13c5e3a4874b224524b6009817c89db1b74a49808f1ea10fb62208c4687d30fa42d784ed07da52dc30c84c1098a24b478b955f0f7a20a4a9e95392ac2005c3999548aac3117caa584252901557e1f486ff09da52dc49686191e2e131425f84c107da0fa42d7850128be20d4411953d2a7223048fc948108be005caaec7330bb9556e00a8aceaab316bc37f84fea9b720a441a84fa87db13b41f494db28d252dc2768619125a3c5c26284c107da54f4a5e554b85ae0b4415c553d8c32554caa443eda9b61ef427694b70c3224b478b84bf09820fa42d7870500e654f430c86e707da0f8415c88e92a9524b626284c10c322144a508cdb07da1b9c0e4892ca9b70fa4276954d09da536ca5e955788c6522aaaaccb913263142aa9c4750e92005aaa8cc1907262ffaa6dc3e90dfe536aaa7c28710a1536ea6d84ed07d255368fc8d0aa9b713b4a5b84c1098a1864a6d9549aa921b9aaa5c2b9296623842ee8016aa930fac48954db89da52dc26084bf28be55240e4873329b6005aaa4c47508ee005c3a488af0bb952de1f486ff296d551e416883909f53c5e0e48f16aa8b321c6048c2315422fb26b7c3111add550e1418aceaa835284143884d10a21624464553f838a4ae2a5bc3e92a7e392aa34cd0b084a4042276c3e90b5e13b43d887bd28d25284aa09545296d550600e81992046072400b54b787d21bfc1f4954109da396c41594b6a17b18fc85e5541a8d213b43d883e92a865502aa2c6ff2241550e365897510955506a3484ed07d2066437f953f9066396aa9bc34f06ae0c5407541998c320662a9ac91320120c5404341998036162c0cc546989da0fa4a9b946910521c0ca3e5469aa6e54d4a3483e90e0652f40e4953d8e661d54a598016aa7726244c38c4caa731c1403955378e6a51a2a9ac3e90dfe51a41f484ed0f7a1ec42d78e5b224220ac39a94b6aa6731dc2fc8c86aa630c4c18a8e68a8d30fa4a34801b0c3213040cc552d86aa0d3c1d480eaa2ef260461e8cad17de302c6338c79019e0e7c8bb8e60aa5712643b751c3811e470aa94c3a729f551a61f486ff28d1547661680fd17ad534e9e49158a8d313b43de87b107d216bc3ff8e5b217a44842a6855d103220aca3494b78e0652f2a44c30f29115276343867917bd51a63819468a8db4bf476a54698b5e4484382946928da186c0759305291551b678b94750dce51b47a8548ba9a64d3c65b8991189d51a6a4586e9293a516c21f876f28d2126c0f2849906ae52dca6a8c77190e308c604809317d953564c68c7317d252347448c04a9a7314465e8993197152de63a8c851842301c0498beaa93b11a4a34492d8bb6005a276c4ed07d224b4365911703921bfc2d78e4b1e0a00748118016925b0fa437f892c9fef0a1400a87911fed4cee203840117e94a069e48350a387024424344ed87d21bfc2765123802e0054a6751019e06066278bc08f03823d443734b6585be25da276c3e90e060fa42d785011c96517c73e84d109da2d940e494d50ffe536c41a8823196a52dc6598f55294a40748e1898308ca1cc461b8c9d291a307c68dc30523612d961f4892d9cfa392c30c801b03330664373456583761dba276c01b0332186439a86e6833306640e0817c87d315942768b65125a1ec4a5091011e2e13bc30694bb1a36448ca94808b2a3620a440b88c907d2213268dc60d224625d468d884ca247183473d83eb1ae944068808425084e0f7c03985a310a13c5e276892d0f6252842b291232502072478b882f2a353c5e94081c916ca13b449687b12942448c2b2950b2a5a176c78b951aa503448c276892d0f621ef45b280652676160ca8591212a39448e49687b116ca13b489189752a5a213436a83e987d235d2891cb6508ee118c276892d0f6252843de856500ca187499d808b15c2160ca85912110564d3c87a4d6fa4e20d52496cb65293a18344968967084a109c1f0912300e5))) (q (q (ReplayFast.packedGroup 6 0xd2414093c5084a259a8d0c31d29091b7e2eb85db0ff916ee39a895f29790d2630683492b8618341a485bb0c36243414083e9105220bca8586df1f72573a36fc95f069218342dd882907d2542436f947c8f7b329c4c18cac8dbf20a43de8911121a25ec4bc8749205623122ddc817104613f21a4c95f069216ec306883909f916ee2dd860d06921b7c73e945f0c36243414083e91f7252bcae788c12b9a55749139003051208d413082e09fc30bf460e45bb92be0d2430684fd103e16eca5e4acb8112022c04395168b770d243068e7d05020fa48d043498c360d2440a895f28de3f841a4c2810c1a0d242b0950b0c26573433a861b122217dc486823107d213443ff945b26fe2b645658041159a00fc0448a471526022c9df8afd28a614341c5893524522b6c5698a5d1a5a1f3c29e8e9113662b3c2dd884b1126492a9bfc2810f7a0d242b0860d28aa542c309895f2b9a244448683e926fe3ee4aeb8ac3265d4dfe306950b0502184c29683e920061ccc4bd94648693186c1a4881512be51bc1a48fe192be183440c950b102a1ef414083e9233a52f4488890d2b564dfc7f0938729354dfe488890d2ab60fec10286d70fd225fa1a4c7bd0c36184c30689110bee08c414084d10ffe516c1a4950b2b9a4dfc56c8af315960104566803f0112022c9df8afd0cee514c9198934a6ff1834a8582812b9a13e42d4959d2007244448695d29fab568460a4349850213cc9c6882b0c3651bc488828107d254bc39987370dae350c00a4347851e0fea118c28107d20c441a382310b5e190c9b992711faa35ba118c34706921a848ad80df01ce0fa47dc860d2aea0a04801823126fe44bc27d9561221616a43999499106e52baa4cc311002a0a241f98417236d4dfe18884f1106a49c4039937f295d400e1888f378f62244a1a4c3e9068e183414083490ac2190479b8311225e2574ab0910b04623ee4a5f82152b364cba79bc7bd1c5713dc6b74349868e183432480df050208c41f49003069238ac40f912f2ac2442c7dc94bf0e66576a715c3e905020d1c11883490c1a192480180df1e6e44bcab0910b0e6a1ccca4c801f1c562b42a4cc3110f1a085411c949a86931834324900301be4aa4a4c8f37225e0134ab0910b1f721ccc1a494bf8112546a1a4c311042a0054144823505da0fcc1a4826a9e6f183432480df01ce0c442788f36a933400c06f80e70c1a0c4441e84f124e201cc1f98287050652bc39a94c2a007037c073831109ee3cde93880732a860fca1a3c28107d20d1c2d78e4b1cb649c479b817b2b8d0d1e801856109fa1ef414083e9297e25741888347126e1abc716434787d20a04a5f895d2006158427e84f900de1ef41a38fb92931575e39995d6aba7005411a949aa0070a041f494bf200613f4a2f86df2ba620d441195dcab5705e43a595aaabbb257411883111f725734a57919d11825574913828907e6105ca4055db86221e3400a828907f61b5c48955d9a53252f2aebc015293640ac16788f0abab1b5c1fd55d3a00613f441c8281200608c4a2f95cb297957360bc87370dc5400e14083e90f7a57344149002aab70f9c14495ab28ae556aae8c50d2235400e80182311f725202a4dd49b0029556e3a58014a343257439a91a10dc63e5c98b81792ab50d1e188841723460d1aae6c28104623f2cae6932eab9f4674045884b2b322322ae6c28107d252fc4ae95c709f216a4ae5c7350ecd571e3de831109e649c46b783f31e6e230caa1c2872a8552fe18885a31cfa49c43de83f31e6e35bc0bd88c3050e0a0ca5f55c5860a3072acfc24707050a0614095c50d42456cacf95590c1a571cae4d12f2ae5571e41d8280ab8b0a04acf95c3907613f2acfc831050113b648886e522163d32140c2810e060a04276959f297a1bfc4158e5aab4b2444a985555a67656945f954d5a9aa56429a7d34f2aa90a064af8280ab67184c39886dcab3b1ccc3b35567aace46243408c56aaeb1a8c9544281ab3e0a04a72526b9dfe4ae41c4512d8bae14aa863c39f17cd090630d8240a18b02dc01f4ef1a18a30f2148d0c718f10a0627687b1225a13dcacf95b30f7a0fa4ae1860d23ba4cbc778884d2af20a0473d829122f60aa417a875d09550a46148957505de53b43244ef1914e4a849354281ab3a3bc4140892cab8713b489684f72b66570639b8e7b214606dc46f876ca25b13b4ad9882b0f62542c27c912d109621442d488a5051656fe39b86e3036e1db2adec0e327d147762c491dcab770a0417382b8ab7300fc0208010ab6f302c1ce8c52a16742cc62655b5861e0e9c1a755b3ab3e52f2ad8c2af087556be0cb8f4ca8ef1624a3b55ad98fe3b745f2424192220e2c77f8241008156ae4bf95810dc556a66308be9183e520c7c6549da93a321463a867b17d55276a4e8c690d022f7213dc3db04f60f62ad3c847050a1b8c0b68072aafb2524abe55858e6a5612ad2c40f184d568e451897c85c7065c17155a198223a4460d559f87d23ee2120c91104820e2a594c1a116515676036817101120a42107d3d7041d56566268441183d56261828c20aad33c4c8148b5ca01b02bc01f44edaad213b4806890d0c1a186c72584ff09fa517c73e806f00e2158442588512682565439b9588ab370ee41a9559582fa0a2c2ed86e2a01b4034aca94bcab33212c16c8850ab2f) (ReplayFast.packedGroup 6 0xc7474e56058be61cc434996052c561dbc45381dd21e958c68ce83e30b064e3ab17c31f2b8d144644d85110fb158b622f846121e958ae45285e90a3606b29e3d373278d58a68298966ac4f528c4a28c51252e4e3cb12c8a705de117c97784aaac4721ac031961caadb0e94187851b0a2e50345b8956c969f1e3c5a756218b3e1e92b0fc5f32b8621b48bd55c380e6078cae1561d90d6160c38085b4ac3700ec01c87dcac33160c2da506b8c1a1a7c83545618ffe13447878560ac2f138442f87a4ac2b1c0c9cf561383ca373ab08c41d12d1583e0db960d8326079ab05c5f30d261d9ab04c2fd150d581e37f91d8ac0b17cc349873122f654e43b356038c660cf205dc0bb17ba1a2462a5601a81a0e12a96c6752a721dac3b381e30be201caa00cc290d0630aa48ad52d280232fc48a95dd197557fe06f89d2a80354b470495dd277e5002055c3052a0a3abc0d880ab19c957f604787370999577643c95dcabf7265c543502584461e0c81287c6abf3042c01f55f781c20d5aafac77b0fb1155e33985570cd957ce5fb8393182157c65fc8393182557be30989812a721cc457081710dc1165e1a18a6b0b2d06be0da81aeabdb074c09e55eb8d1219f43418bed190e31dc39886ff07d157a620382ff07ad06be0d7813a8b2f150c2a285970bc1579e30686ff2ae957969e286e3122221141fc4b1d862e2c723d8c7b1197d578e3a48d36abc331942868c86abbf22bc47855dd8e06257aaedc47108de005278ac31f1e29575e30c95d38dc21b740b9857f00e5571e0bd861d238a54e2ae1d5390acf1db42b3876aa79b0eec9e650f5802643d2ad5c06515c1568e2fc89b2ab3b005400b801327f619f4566558b92220fea92dc31724b5434e45390d2aa731c04a9c552f8d2e4c12a6ac3ef0ce54a3600b92b9251952fe2c488a5109542f622f94bea0d71bfc3224fcf8cee41aa73ec585002d0fa634b916684630acc21e406380c616bc2b082310dfe42f2118c23107d225ec73e4f058c32005c0bc86e69cfb018c381958a8ac3018c3818fcf00c616bca97850110763f3ca9780630b5e13fc30c801b0a021584a2f8e7d04621b9c382959d07d2018c2d78fcf2a5e13fc30c82312b16389ca2d870500e639f437385010ac2517c78286e909a21ffc0bc954f2b46522c9c7930505e2129ca4e838d077232c497e94d4ab4754246fa8016ab3b05f40db876eab1752f403185af1f9e54bc41c8500ab0b313c2078c06aabb023c0dc935eaab7403c778552f84620fa44bd952eaa87244436891c4aa7b01a46548925184154be418952eaa77549465a552f80c61c0ca96c82d2979546e3b184aaaa331dd40974cdb9146336aa84c8af12f953de021803f0ce151a617a938f057142f640b88230a0108c603185af04623f3c85e883b0a0142f641882309f9f1bfc0314f378552214257ed38f07ed230616c82d50ff908c6031870304611b262128d3c85030c3ca964231918208c426280630d965664a72423180c60fa414082310d9251a4a9e46c98b5e1b2427f84f91056562a364c6cd26e61b248e2831f159d1b2618e828307f508c603183e9050242f411886cb0d921ba426887ff1f9e3cdc487831f062e4c6c92d88512b322b64734808728ba0e4c1438afd26e62bcca8c946c9e6f1b3436483fb1e6e0a1c9b98e4a80c7257c03154e58e661cdc00b4ae98622244a031c06309822ba4262834907d23ee4a3e54e183ca2fbaa61c311082e0ef41f982cd094d52fe17784aaa93753bc6594ae9906e2ba2a4cc6770cf62f6aa37cc5b18da1a145f14ae980c6130430c8ae90db9519663a85f919090fb61f68c3084b309641704ae992be2ba2a30d3bf197e500665b898b189d4efea9d9400a3bb143433b94e095d3018c26084c50692230639a94e48f6330842248c4e8db3263c62545bb8bf23a421f3d4f718050d2630c910b23ba566400b406386920f9c03186dd28c220c4897406387d23ee4140834912be018c848910b12ba0fa4567831d290a16eca4088c10e66005414482eb277d16ee140834907ce08c44af806321222574567831d0dca05cc88583e9105220d4a6d84fd00e216ec1f987b1087916ee14487330029018e1f48fb907d20a047e783e704622ba403185bb0db12ba6414883529b644bc27e85a912ba2b84568898515d21a8466591b8a8a748a46015387980631c4914cc1d19023b3c5f347b1a09e03a4350864880c70fa41408fcf00c61b664ae94ae80c71b641f482811f9e0f9c1a485d3109244bc411806312251b661f482811f9e0f9c1a487b1102e47740318d748b771b641fa831f295d0f9e1a4828107d24e1c1f394530b764f1491484192915514e4b48fb929790f9e9c3834905020fa4a3283e7278a48a420c95a3265d0f9e1f4828106924e1ca328fcf28a651bc4ae86e5221602241f3884f12be228ca8d546f8b4639f482b938f0e6a4cbaa29c3e905020d249c394650f62257c39a9453265e168c9c7546587c625a4a32861d15b22b844c095a315a151961f1946512ba442c04487352a3551961f186d907ea0fdc18f828d108e021c4bc951a9f9f467436c83469093243c36c884887c70c747e74063863e0f8c0448062a8a71b941f38850868f0c741a3538792be4e1ca7253bf846a0b829c6c5cd0bb623c29c3c34907d256129bfc17907f5492e18f8912a453)) (q (ReplayFast.packedGroup 6 0x369c4e58d23134617fc2fe8d5f066e082c1c68391134a12b41358c211432119c1af827b02b638ea1eeccff05ee0f141ee84ac9cf332f44a28ca90eea39e46584f5985fe29d273cd60718ea588c9c793c92c3e30e460388d9114a229c17f960521ea32140ee85f90ace373c4e586e917d629b48e446cba65e05dc65486cb1cf21cc43998737190a43d41778f5918c65904286804d17d6462465887370e6643d4177964117d61cc4642872126563a4c60384af09560eb421f903b98422a8478390309eb31cdc39990f50dfe17cc34f877119623a4e17788a725dd39e63658177265e2454658960705ee590402686ff0c1a51dc032932b0dc2558481d46cb82ee1b2c6584a8f8dba3a4c37146cb82ee31d465e8915193e32a43ff86cb0e421cc464292dd1072318a365d62302ee31d465e8945265e245464f8ca90eea532c3658c630a020bdcb2084df25b601345f58c850d0a184c7ac8c391cf256cca3b86e107de056c9958c07019e2a3c0f1933da58219ca547c2ff080e12bc255838d087e0cdc5479470a6570bdcb1196591b2a58ec1af81e32cc201ca73cc2f71eb230e4b208beb0ffe1ba4382953914f2592480b8c07080e033c17f863d14da29dc6b089a31cf20cdc56c838d2c8612ba80bd53905ee1c1453c96492cb23654b3081992c8601027accf5900ca4f1443696509eb31c14a9c8a792c6a5942365d6232c3e236447088a5114e581487a8c8503ba17e425784ab1b9e0e3421f962d08ce2fac61c9017184105de0bb86cb1e8b1c2470880a312be36e47a28197286e274a365c17713022454a65932f195620e4365933d19661cdc39992970e62321c3908c652bd60bdc3ff9623114e4e3c9e492ef18123d645a88bec9eb31434730932b15a612b4a1e8cf5087e2a846114b5185ee229c97786ff0d460f143b88b51095a23947ac533d8d964cbc4c08177122a4cc465951678d46459a998d6230ca64e3c9e48197087629e4b2546cba65e2604a65883918ca57ac17b8cab0ffe59045f686cb0e421cc43998737190e4a5c286932b095e129c16f92ef19654cae1c683ad126a308c56987cf20611b2e4c0932f122a05dc659898105ee590441c86ff0c1a019432995610d96570481dd10513a51b2e17b861d2076597a0bbc1771a1e1b2c0bbc98119664cbc0bb873313021cdc94b82ef18ee1cc464385f90cf224546508cab0eea1c844c494cb2c46589c45392ef2cca30ec41c8c650a1a3c0417f932b1ec74f246ca417782ee343c7b152a18bf2304a7fcc881085e25a27b1c1770d971b2c5b4c0a3266105de4c08177196516d630982f70772129c2da85a70db916d62f880630b6a23c4a59857b119505de0bb898116d230eca518915194232ac3ba8c77265e1b2ca6587ff2c460194ad5807318ca54b40f18f6309be1dac2ef88e511be4a84215819718121b8417f86131ff14a8699782f703c6590425586b3267a184caf79323297d05de4c08b6929464cbc36581771965428e2ef944882ef01c461d8915194232ac3ba8c7729961ffc43680652b563194b2395eb09be302417f817705524a840ee876d11be2134851890d0dc14a86632806510da01b465594bf15c2186c95094770dc245ec29592c10bbe19cc7fcd449190d05de43682f50eea590481d8bed0c3639841cf86e115aa05dc3158ff9040e56eaad5c5672c3e077445288a7252d2da64c08c7719564cbc365861d10720bdc63295eb2b56597cb3385f115861db430995b303ba574c2d3857b15c223c494b831d05120b7c8fa83f307d20ff420b849f009a2fb4604826b019e39841cf820716d22b52b33c07302e63d8c26685c90dc5597e30e962300ca4f14039938f15c224440b9828f07f156ae997898105ee1b2c30e8419196640ee0368a792c9256aa365c7032cbe1b2c4c087050e661cdca9c929729fe29e4453903aaccb4e3c22f84aaacbf1c0c48a88392cbe2604a65932f195632846328c7729461dd426f8cb318ca57ac17b8c3b19561ba4b328c0905fe2a345f683c503ca12b40cc83dd190e17e4a8843dd8c261a5c1ee91c30a5619aab32c70514f20bdca9c87012caa4f246ca81992c92590c570462b953a283c3158a86acc700640754a8d9cc2033c5468ad4acc30ee410f826aacbf1c0c4c08cb30e064cbcb1187052a720bdc9c78a79050e5924b1a8f1515c15976781924aac8b183432255b993765912987c3ad17922dc4adc48658f5216744324bc986322f222e2c09d012e2ebc28685448b7b17142de930eacb70cbc31c5659ac465952b29c2f32ca5595e21f965585ee0ee49e484a6ac4717c4b115653877210a4253563390da58caae0c6ff2c3a274ca3a80e714f25702b28c2871e2a592456c441f883e087c188834eac9f30fc3418c409ec754e43b3876d03c2064c7b186b2a97f1e44a5f964dac9a0052693c2071a4d593645395789cf31e3c2c584cf1da639e2b25c60d00e21bfc32980652b8251d49a4564984260a1415c5647843e0bcc036807107724f24b1d96412b760d5c7fc80eaac8b011c2a3564383ba1d8c95088f0ac830f14b1fc1e5095d58f63c7858b168958ee0ee8d94ac7305cca9c95e52c6f06743b655c78b06467297bc31f2b8e4bdc00956358f1e162ca5f90d31e0958762f8961cac67107c1798287043e0ae2b15c17b063e571c71d83fb0e8e0a340094e9d8f22) (q (ReplayFast.packedGroup 6 0x23c04888af08fa25f2a9bc97711b2257aa98c6130e8a44e4af1897b116253549465511abc65442a96c47912f154464bb897b116253b623d9296a9ab1d140e281c10dce155ca6a54e98e6a1c14a70c1e30ed950be1e284aca7fb11d474e8088a2ef183437094750c990d263c7858b069126be3c8884d109608044d751398e8a25da851c46d0e9625f25a7c619169d409e23b946b002e004c5794915821a00fa0bbc7ff299624540bb883d214650bc5e78b47195a32fc6518775277e1c0c89c93fd17de409c605839f19121a0449a8ad5153a37842b0906b18f2351c8e484e122ee32d2a5fc3fd083a0cdc17f8c3ca2ef25443ff86b522ee21545a687a70302083437d54698192170aa17c177122a50bc64e8987193d50bea658177122a20f4851942f196e262c6279445953232c2a17c987277e329c89c877517d232bc3818367180a0e7c8bb8e6510ea21dc9e38c732b8630dc06786870e62253417f948d24c1504e384860d12c6257c21190530b62169cab989d2a2ef1c0c03191771e6529563ba8a54a78f2d343878b0512c529566ae85c30f4926fe4df8a54a7630ff44b4537197e60e7c5eb533d850e3c5299ac2d503fa0922998c17b011541464a69050a2730f14025870303ca1ab46e9856722721ccc39b92ab287a4ae2995c58b01114aa615982af04d5479e071915aa32b0ee4216870d1a16087c178966129120d3c189824905b6129a8c4c3b9085a1c24685870f043e54da8bbc5ed2c3144c699a9332a14705dca5e5099968a4f1a7dec69b26e23ef427395309f7b4dc41f4942f23cd3ed62329586952308d4a0946fb80be2a4437d4eb78c32186c9d84e7987263a9271dc28f0409344e1ce8bd28b6b3ed463943dd9906260c64341778b6a343c2da8f4502ee32b441c8c67197e1ffca6583dd0b6a511463c87212c2a1cc4adb8c89126a3b842dd4647a18238422dac1771072319c66083dd0e4224546518cbf195a532c3ff87310e661cdc644940f0cfa4b7463c8e3b200e30f499785b5126a0e346898c0b29fa191ca70943c9a271bfc30687330e6e503c398957517de0e646128465219a596468994e9286e57fa2dac6ff0c1a1ccc39b940f05da20e46338cad0e623224286867d0e421dd43ff8ad515a62a7450787cf22621584748865b1126242407985b5219a302ca7e84070c8e0cdc5f780c30d464f4a71dc17707ba1ccc39b940f05da20e46338cbf0e62322433e8721122a328c656877529961ffc997845f1c7624d41c684ad094e079420b8bef073e302a71dc45f18ce32b4644850d15b62b4c69691311d6e224c11482e1051a32d22dacc892aea19145f7804d29da03f442a8c25074e16d267fc969095e077c6dc43dd87ba343c67f43e98d4e4aa21eec3dd02ee38ec61e8cc1200e33fc48a8ca3197e532c37f960718ce0fa4605864722ce2fba323c2ff080e1bfc3068cad0eea2e3c5a38bcf0ffe0e7c344893515aa2a745078a870ac23acc9be91971d42358c19b89c10416030c4cc86470c061a2c64443e987d24cc465a45b5995a1dd456a8adb153a34b43d38fbd1d6d0fa6b038c672bce2fbc34483b905ee1bfc3ff963b1b2a129c0f183e91a462b6c49a8399184a0c3c232958306a2503c03994750af61b8a1f4c6ff194632b43ba85612bfe05f432943dd87ba05dc63c8e3b187a33048038cff122a328c6568775197e532c3ff883918ce1a0c26f85b518160bfc73c83e91912428c5614e79987a302c2038c7918ce1a0c8bb45b582ee31e448a8ca319fe0f7441c8c67197e1a0c656877529961ffc73c8d2315b624d42da93c92c4632d22daccff07720bdc41c8177197e58ec6ca9641094e078c5f78399184a1194a0785eb1586184ca3b85b5207701cc10f94889cf331e4651883918ce3a6465a88552c46591c9e4807303c636521eec17718f238ec61e8cc1200e33fc48a8ca3195a1dd465f94cb0dd239e460582ff1072319c34184df151a2fbc81d82f7107254e40f2964105520adc1ee8cb4a07731e464482912a21405e8429195133139e60bb8e3b19fe1c04a9c93c905ea20e4b20804d202e32d271dc17719fe38ec0bb8cff0e0239e4a9c4e3b996a187471d8065271e2b4443595c69cf332d420c886d050e58d478a946904262b4267fd32f19fe3af49974e3b8c3a0194568828f063a0f8c1fc81c102e629e4a5f4b69863a0fe20bbc1771a1e1c0c5b44cff8e06257c5a8c8e52c6e36e24d2c7a91bb63b1a365c1c92131096616b83f482ef24540bb8c9f19521ffc9978cbd0d9626943908731190a20e463192dd0a1a31d465886ff0c1a318c39b873321ea0bbc3988c850e42588c4538e93271e4f246038b5117d6462467f8a79032e1b944228e3b04b212b271dc43f08ca40ea67fc6ff0c1a018ca76864495b30bfc4e549a582ee32c49978915299605dc64f86cb1cf20bdc6318cbd1952588c9988c7525b6321430989a503ca078c0ee849f093229e403994bf055233fc56c964316e256cc3708f8329a926960bb8ca9122a327ca65932f0d9639e46318cbd266231d496d8c850c26588c9c789a52b661b841f78a19832e4cf24d2c1771952245464f94cb265e1b2c73c8c63197a4cc463a92db190a588c9c78c392792301c17f82f707fa25143ba8b87167e1ffc37487052a7229e414b82a905660f740268beb019e3cf45368a7314ee) (ReplayFast.packedGroup 6 0x5202060d67d214652041e380c12a7259f4851883b29020bc410982010f2224f43578761009a12bc25692a90a5b0b6c124437d997222546604201a14620ecb3e953905e2244c49e86af0ec2013425784ad056e4aa4a5082010491084ea9c890d1222186c30c944f0d9e52bc10995772b260ac415b88c92386129ca40436196862f2c65c8ca118ee31946ad8c86840308040fc89af03fe21442ea826b05a62322060d67d01825202142cb43179632e46508c7718ca330464388951ab506b618c831b295d03c648689110c361864a578237050a563a060d0a3076a20ec3748d1b2cfa1ffca9c83610e0a0bc47ca893d16321d7c3b0804d1d6e03c4a1e84ad095e161421f8467056e4aa429692271fee08a41be8381035a52bc48980c111261dcc0ad87db15522a746f08a3b2d8e401cb57947125774aec5ff56c7ac762fb2b62c5b311215b0e63c8c8914ea2fbab60c2df090d39ee73d897a9a37346c85196bd87823d1a2c2cb4f0b0a14bab4dc97b12ee53cc95654df8c1a1bfc3508644a8f70054a6f4d1ba14620c468d947b0c26428cb3e94d5907625ec5e6897729aa4ac416f928c8aaf1a642ab9697a57e19aaa3dcd1b2cfa428c86d9480a203137c6334d1bacfa428c3ff86b51a362d0c5e58cb9194231dc643947b12ee224c880547b994259f465c8bcb1686428c3ff86b519822254880cd5b107631926adc5f91246137c33b951929f22aa442d88592d2d346eb3e8d1b28f6428c7dc89772cde4ab4b4d85cf0baa0f046ad893d220253cc9e494e900e62a3c1788761095d44061878eb71226440436e547b9a3659f4a3d4d1bacfa346c64e96bd2d565afe4c88c46ad7b59f464e96bb9306328a68dd0a32cfa1ffc3ba883b0782346c7dc8d5b12ee224c45d88b92d6651ccb3396b7298e5ae6b5c8991187d5ae642b84df29f25312b5bd473186e320ca468c6129062fa460f89491f1a592c53d5667a8e647dcb338017002a004c54d801f159a3d2457956b388f647d495c8d6c9a3759f4a40967d2d5e3e54851883b0ffe5acc80387752d6e215c4c18c790522319c61284df1a355ade6418cbb18e65ad696d8c60ad670f041878b191d6e4024489878f295e5ac4a449281043e036c03956b180de01c42c187012cd62a3ab57d6a718795ab63558d9aac9325ec4bb88b92c915aae4bd897708d611b445c95c38026570ab54c8b9267d53ee10380c329f55a9e4c18c36ad4b261462456a3930a3102906c30524195a865408a529a4f19dc33f8bdc86cb137c1b282fb13962a6c5368d5f1a4e18e21b2c4df06a20d3c061820706c95a7e0fa8040ad2f3784b4b8ed4ad3b006c08e5697ad2e18e21b0c6950c260d8433583ef26a15a6e047806f0e0215ec547567d906e428aa88c47b1a72506ca6750a382ee428ca8889f10e0659f441e969990de257ab4ac8b92d1558de15682b3095554460bb95112916428c92696372d163ee2b1bc177214654449269537a91648947dc55318cf231ca912c46b08da592400a8013002e4892a88d0a313e205da97ec67925fa4952240c60d0e121202851d0a302ee5444b414bcd92ee2f344bd488391061c344af551182ee54dc851c17719625a548519511131e58da851d5312d2a20b441c81770c1a1bfc36e912f214655d4b3688b111be589ab36d66d12f9428e37f860d1bee428c46f88af2c4d54c6658969502ee20b47aa88392a6201a43ff8c71194a32cc64094a918be326c2fc898f0a1a137cb1b92d9183a29ec5548ad5136626841ae8934ad2f063c37d56379bb258dc4bd95e308f63c7ab4ad69119615a4e61b898d18755a46657898d19654fc69f88ca6979b2f3495653518dba4d44373568f9bc24722a34c0d128d1471e07f80c9238d5a3651e83d8a89f2434367944f16b15a2e235846d21e9427ea2d909f19095a266208bf51c062f62b43c5d50b1d5a16640921f17cd54a611195289df300743c28ef8ad071c0c4bb966f2d0a186c75e897b167a5a0c95656858e061202b41c5d50dc55a066258397183953ce04794f28b0b023c00d858502fa1b9ab3fc19700e559f6381856712ee22e445d81930dc659ee420895eacf3110490f56778eea3122b3ac503169d58862cd9620ace73c7c220918eace317642ea84cf011559be047808d118959b637f8e7aacd340b442087052cd13fbe45c8feeacd754e499186dcacd305b43714bcd8bb22f3284ac221212940961dc9024accf0b7c236933f1e42005c00a93fb0026463c4a48af3158a0c142fc965f8eea272aa76c97b05be53b2b2cc58916b13c6e935810f061e3c6ab28c3b9042a0d5a940c3b92501592ea4695eb183d513e2c1944eac9311ac2369296ac8f0bc42525493a92645dab21c06f0b662a3ab1dcc77190e4724604563788f225eab16c4772c5e021ab13c6e10eda064e0db81931259587e2d286e6ac33228c4339604abd32524af44e7b9cf6274c0e09474ac0b1e0ca50884d16721f1a84cc589213157fe4f88cb0abdf11ec23c95e321e957ae1828a86a147428c8bb55e798ee19e464355d3977617145d355c3802a005c56255318e8a570ca9855c1ab82316aae3c7dd06c6272aa9bc7032a6d570e30991390aae578c4bd88b12a7d570664c8c6d0b7631f2addcc33185a30a4a3c8e90ab57224c4588f21002a004c00b93fb159a5464562558798de31a4a8c8c54aaeb))))) (q (q (q (ReplayFast.packedGroup 6 0x248c3ba90e0972b1aac4a18dcf172933761b08cab1246328463b8bcb168630ec06086b512ee24ec44989390cea1aac3578c6517da20146ad8cb913e2578c80e94ed2b892f363098ae78d2a19b495f92e686c30d84464c6952d510d866a380c106c22b9c64c8ddd1b6631f462d8c9d1012248c6188c19060a2324b558c9a95cf0d846a380c115ce30cc61592c32d5e30b44bb8ddd11262f32573cae71a8e0d846528cdd0f793d0e35790669d6f0c14203839123a133767dc897723ee11ac45c8f2095cf0d840608db30eea0d846a380c128e63d0c95e8ae712860ef41e492cb2d6e23247dc897708d64b3c2e7966695cf4af4a3987751292030435796b71306215c9068fb912ee11ac44996670baa173ca7490a30dd2362c96592d11d6e2b9c2038cdd1ca53d0e1b080c11bbb1aac6ee43619a8e1614a278d4701820d8461992c32d5e30b44bb8893135e403a1b0cd471e8651e46a38ff7257a351ca4080c117521ad47dc836112ed3fdea3c944f1a8e03047fb96798d5e53527fbd4730eea2524b5b898310023fdc9064f439e86329aaacc305072a59e2a62d4c5190551e635596a8a89f06b46a3d44f078e03046c4944f076a351a807d22b1851351ea27967d201e30c4a3c8c0d079630b461980c117ae351c61486ab0be62e543b78fb912ee578c0dd88b1267d351e33d84df0a1a3e3453d83c11bc2351c5f9500fa01e5a9465689f11949403e4a49473289e59f4060900f188e3064220830507960e3463e85f923de2f8c33d80fd243e28ac5188a8715023d5432c89f10a1a2e5462d51ef8d561abc62d8be30a1a47bc90f500fa01e5aa28f1c9851911373e2f98dcf0ece05348f18571097e5562b54c0c112712e562f9876f0ece067ca9c81e7011e02345ca88f511e621b4465500f8eea2524a39944f2cfa030435586af201e310cb54898524195aa64f88c80a01f19d435589490d5e5aa43ba838d2b8a483480792f52d930f0496555c5871a3ee44f8843f2b8a4bd62fc8775150e28ac554921f25ea3042b3ec3c72cf95afe4c28c78ad77250c35786ab009a5ad2b5cc7a306752b0617b827304ea07d49b68227095e0ad456056b585ee09cc13a81f504920b7416d88f30eca12b2b54cbd5060a563a906c29118ce32245f78c250a1a4832b3ecc41130a31e44f88c70ac8726146565593988e2614651558f8eea2f6c5ef85f921c3438497a5523871e0e445ec50d7860a2a1c51580949c5b0c3c30d861921ae5a7c71652f58bf21dd44e38d2309be2014a8c94490f4a224c97a41958162065407554d5879624faa63cc3f17b2033c79e54938eea137c8b452d38b664b4aa27c0c112754b4e2d588f4a5a330045fc8bff17f64b345fb46cf8d9e329a8cac0cf17cd159e00d861b2d0e1b9a060c0c10ace1c0c75e888312be21bc6d190ab832e067426686e30b921db25a8d0111106414a2b3c0c1232a1c0c75e895f16a20adc5478f85086e222c0cb819d0dc61db42c485670be92a3e75e8703215634446a085ad2b7e2a3a8b4d1690c694a3617f8c02a4af137c7735195818246263818ebd12be414c2d385ad2b7e590a0a4c3c11c020d9c8c491951a160aec0a49354a147525c5474f2f856a4d5492b834e8183428c7dc897705be0304655967d194e264462491f71e5d495e05980eaa14759f4060906b8f7a32aa68dc977117253b22aec97b12ee4acc23d96a8836f4ae4009948e8183428c41880c081e3438409740c1818203c437f906b0aba1db432981b729250a166978aa08157110405540f18182428c30686ff29be524c897910a818359f485180c101e2184ca6a40f1a14620ec060967d0ffe1ad40788b43179632e46508c7718ca321c7648d5a81e359f407894731a364b2c06090a3050a31b46188c5b18322ffc63e840719365aac623838f1f7253cc4bb88bb08fa06ec9af86af17c63ed607e8534850b03c4a3980c11a3659f43ff8fb5050a531c7fbcec92d710a1676482849f6b03c4a3980c11a3659f43ff897711260a1442b8fb5185a30ac9698c289f6b1ffcb3e8d1b018225dc449828510ae25ec236846b01e251cc96589492cce17542e794e9151e1ba475b8ae717f6315c2038cdd99ba3d22573c9490eea17e496689d515ce2fda75bc94917f2561c2038aa91c52256a078c0c12146346cb3e87ff0d6a37640788fb912ee20ec1b04585ad7e32721b0c89306c211ec23c8585193622e4a0d8d3900262b122c2c893035a16141424bcd985226be49192d28b0b224cb5c89230aaf495c9fd42858eea30dc641948d18c230144a489232a320bfc87041ada98e31ca078d0a30c26155c3098bcd12f64acc958847b2519030607890a31076161438080c081e3428c41d967d0ffe1ad407881ad0d2a08020d6ceb7050903c6b3e81ad135e03c4a9c4eb79f2a529465a9525193635361ee89830b6a3184a4192d0935f428c41d81ad2d62030628080c08b0b346cb3e90a30ffe1ad42c2828529824b2c3ff88c9190632ec63996b51939232680396bb0eea260c42b8c7918ce0a4426f91b08b0b184c37086dd07de548a0d6c065214620ecb3e81ad0b0a52041da8b191d6e5ac437094770bea589c0468fb48b0b019430986dd12260fbc3c886731a9a00fa060c0c10b091b3e6418c73193a4b346304585acfa51f2109cb43179632e46508c65190e0df46ad42019b3e) (ReplayFast.packedGroup 6 0x58466f40a198ea32142fc8a8714f6271c69689cb13ce28745368d4718c6584c2f98beb293a033c8e991c9066e0cec27086e90dee0e3410387a101420bdc3b680f704ea07340228134940b0d846548a050e063abc3ba8c9f2d3232c2757ca050e060d84627945b190a31d40608eaf193e57744af8cb710de262cb418cbe9d5f1c0c4a88c3907fe0bfc6548bc7167e1ad47578cb7131632c465f9441112622ec45c8d5b21ea318c86c8beb22ca287467a95591eca308286cc6ad03b61daa757c70307fe0bfc2fc91891a8e272c6318a1d0be645943b386ad17d528161b08ca9018228143b98775193e32c49978eaf2915269e35685f3134d3abe43388a312fa23ac42596050be6542a502c36118723214a2d80c118ea0bfc65e89490bf2242c5208a331396287462783ff19521ad4997948b25aa556c6108cc508823b1c75790d9045657a4a38829b0422281484e89f721f1556eaf7897aa5ab31d417f83ff22ca2fac3ca8d4718c6012c2f986ad2ab615c496a85728e5f2a1c53d850d0cb206d44e38d2d1b1e03c43ee82cb0e5d556e2f986ad2b9554ee0688636aa23216c1068d5ca893248ca2450d7929a435a546c68315193c6e9f78f1aa9f32014a7c54d790ce50d296ec80525b9232617e88c89c5b184c716546d80d251b27d2c82b1f494c7e4029510a2732334a6b4e6386364c7a48dc91b1cc5355e45991390f124a641f889770e9e54ea35fc6bf1b5e4e7a333c6671aad554e45989770e6a1e2439f8979039254ee1af87fd1e260b5c42994a10b4e4c9aa28c92306da040407f94509ab7203c6ad40ab924a02aaa24c67728914d76349935ca4c301a493050d7924e435a078c92301e1471e49391c6a5ef05ec97b4093924e024a8f8c06923e13c6e1df8f1aa9f3248ca7c54f580da58e28a3c677228d40663509018a5fb01a497e546d8cf251b2a73c60b29e94f4630594e6a44f005c91352238bf2488a683c92527a121164228d06a6cf01c49b34a95924e2a528e0c3112381546616f96b2a44b48949a74511923e1442a61c45f298554464919518aa0f248cad154ed8392541a120c6190481124600e8490825f248c0974e618d123982586c015161926ce03489b29d5f0bf47574e8980d23a228f3c6a323cd3ef63058fbc9cf301a473c45bb8cee16ea9fec8bb27f953a61789660a9af1f2ca9d517b910245eaa53c2ff2af9528e345957e833306640325471929251c2a3cc1c92aa53b063c68ec0a843182ca10543d875a50f26c8c8031b21420e34b9082a8531ceca14531d8f0e4c72832c92120c93b363c88ecc926b01a449a544f879e556a6eec4891bb92f363988bcca8831cd44bb541b8e125912662c32319894cee1d294d6a64b24a4ab3531b92d6529a331c5d70cc54b4639d9440a53b024499252698c864a72784c7811e1148d61f295aea44325aca5150eb86224c6a332c66521d52d062608b40a41b0adc9105189929a4622050cd8f178e2e1c59f8207041608344e189c105ee2664851850f17d61f743ec865901f602828c4d5ff197d428e1e29234a01f32c41b0c0c106c2403c8c490a29417282c8b251899f561c0c8c48ebd12be3e145a68197033a24e4371876d0d5616242fa4cdd8f0621bc66e51e3921a18646aa5111ab5a306a870cc6918822f74aac8c12a157322461e8bef18a60a44612830523b65562851c36120cf1c0c8c48ebd12be0adc5478f85215610da80ed6c31815403e1b0900f0e06028a807c3611a1e58543818ebd12be3e146dc819d032e1db42f584cc9a17404443c900f12be1e1468582b3055e3d9ca2a88f48d631ac449c500f910621e457c4fdf9fbe31a21b0c0c11b120d827fbc557044609d413882eb04913ed62d387c09d6318147584557843a49a21b0c5571f920d827acd5910b361bea68dcc791a2f260c639455b8f06219c6e7855b0f81232606783911a2d156e80582f70ab623d22aecc251d6e2fba2abc5570aba2324a408d1b196523261b088c9290115762ab8361018248ac6e78cb28aaf0d842ab855d2902030477cd22b17522b5c026856784460f04934827504e20bb4124455d81822ea47bd88c88aaf159ca40856706c23ee44bb82df119211ec2ab8f1f1172312a2abc361018224ec2b388c912723ee44bb82df08f61abc1c6855d1df2155a2aec55d18693be623d89771df21e0c45c9111283634e47b44ef9a6764ab42e785d518e22f9c6ea86e91eb2300a6eac76d2c1a1b8a464c0c112721aac7dc897705be5a6c23e87832cd21f043e1950b1191159e1b0929f0182159c9158f951baa478c6214dddaa460e545e94dd5a59624ec49c838d0d5e373c6ea8c2718822f6461f8c0f17ea4cec7da4dd5a59637546158c3d17e6303454a8bd69bab4cecb5f8dd5130a30926eacbe72ab228ac50791651805159e0608fb913e225dc49c95e311621aaca88847d0382159c486861b0c320a540434dcf8f06219c66ec7c10f86542c110821726812e56acc88c9967221422d2d4f312fd159e37086e70b4a163c2b38ef886c323241b08ca118ee32ac61d80c10d6a321c2fc8b9519ba3304a518ddd18ca20141098d47060a36cc6114cdd924632843ba89771bba59246c58dd91126319480e92cb1ba92e561b08c77190e30ec0608cdd1982528ca408c87194232ac5ca8c651a8e0c1417f8c23175230226a3c6770bf2)) (q (ReplayFast.packedGroup 6 0x4abe42a88eca44311e4a114d0b85de219c45388ec8c5b0ecca0a40a181421cd4685862d186630f43ba8c31186a33f461d92212d4e156e414855aa44330c461a8cfd187630f44c28c2699fb1c0cb4c462d8e6a1ccc39b872119fa4b543168cab080e1ef47908c7f18de1c84ad182ef17ca3b3c60d83b121e211947aa8e93095918b696a83232ab618b47f592211f9242263ba9088a443568c91090f11052373ca215221809a0c8cabf5089994235a64c18c9c8c5b0c8c96a955b0efa1dec3ba890519122e3c5a38bcf1982503c6518cb5080e35a48578c672a2616ec53d8de10f5e18b48448871205a17d40f187710d5e2fbc767943d1849422685787732b32542c41887c09ad34b5c9574cfd8e6a35a4381895f19fa42246538cad13163122844c7752112526c3ba922099fb33f40518f54a93721bc657898b18954886623898b193942268448ca29ad31cd46b48cad189226146554d698e6a1dd46b49481255e48844148dcf29354abe6518cb51052373a6b4c7350e661cdca4087750ee635a495794d510ce526aa6ac6ab106a250c2f988f504ba1f0a957c775244332844c28c469ad3503c6518cb510ce35a2685c0a10e6a3e546858c6f18fe30cc65685f905fe25344e58a1d244253549578caaa9ab31bc63f85f91f2a30cc656894d05fe272c50e8a531bf2101c3de95a325ae2f9462e80cf23a60cdc26f838d1a3e3262910c2ff18de31241ff916513162f945028ca6a31320dca6a4d0b81421cd439987370e42342c6168c3d2bba4624615933f185a0c8c91095ef1852143433b93cf05f64b2c1d88465256957be61d92d72d4d577661e8c2b0646309ca41870312be258c15b8437033a577461485bb14fe34b4b028c37112a57bab02c8691869577661e94992b5b262c61b5483984e43264c28c3a9a17028439a8f950e661c8417f90c90e06257c4b18d0b1f563444a6685ad18e256b43558771093e24f2685c70312be258c15b83fd05fe0c8c7c28437033a5774b0291ff0bea1dc433a86af2c1a520c4a68c671a1655f2b06cc891886262c641548385fe3e542fc8f010a1a520c61f898b18cd58166208c792bff262c63955ef901204baaeec70312c60c8c4af82b7086e067417f8f9510d2533463894992b5b32042fc8a53150216ec62f54998d56472a864c2ff01421cd47ca87330e6e1c8419190c92ab652646438cc10bf225345298a8715022bd42dd8c650d564b5c1be89731b3e5592a4cc3230e6e1ccc39a87212192556c17f8f9512925264ae285f914a62a042dd8feb2b5a3182ae2cc891306320aad7c5f91e021434a4195ad9306319aa4cc3232192556cad1883712920bfc7ca92d72b5a526463e855b190152662fc949914a63c04540850d2b8242845ed90f101fa3042ad6c04d06461e54560555b98f231dc7f7898318e656b463c898318e6556cad1879518f2260c639804d2afd56b663688290ab631c2ad1c8371e8555fe41b8ac1878e2b04805555b85de20d44e788a718e14326a2a90c924fb3224915cc43130a321a864cf950bf2520493e90c918a23304650894d0886414453d8af50b7625cc6328893196617cca6b50c98bf20bfc203894914a6272c5408a1d0b7648acad18c672192328a915d55b2afa20a44c2922b187d49f62fc927d2afe33048288a7b0b764014632557fa5ba55fcad1c985200a30faabfd00518cd49f6a4085f905fe49f46288cc117da0ffc4a683d522c949f62fc82ff080e252496e89cb143a55f44c28c3f17b21aac0678337071a49f2abecc5322ca2fbaab3c9851e3d35a641a85f31ad1556e623916517c505861768160a8ab310463c898518ed510e659840724514b567048fab1ea94abe7d58ca4a3133eac61a4e8d88d64aba59ec6e51d1a2cf28a4d1c917dd43e623594229fdf004c00b8fee959b004c00b80151599403e1e58d1e9fdf00545794f65907608ca76dc78310ce5282757cc111a8e3062685ca1d0f9e16ea67ec8291a1624e2502c8372cf1233e8718a548d632614621455f906a1ac20b0c83711d9028635a80c106c2516c6548c3905fe281405087730eea327c6589149197a101c0b094bd1bb2308446781e50abe1dac3b680650d5a51543e088710bea23562e78976919f321463a85f917d6527471b80fd0722287467a87cf0e5f2e943ea86588abf1c14a9c902d1fde5a2cb1b87c282c31dd464f8cb10ee631d4433855f144a37e40b08c8517d6474c26887c08abf32c464f886718721ad48a48cbd080e0bfc63a816117d6033c19b833b071a081c17b87c904ea23d42af804c8c5b1ba4a9c863721c60a5c67e40a1940a0d840508c9f1c120d840508c9f140a321463a8ca928b6030465e862d297a32dc61c82ff0bf225245438a7b139628745728407170e2f1c35a896b1bb2308471b8beb03ca233c3b586750d5a318c2dd88090e5d233e374953912b6233c46a80f118c638061788221214518b61b08c7528b630e417f8c850bf225244e58a1d14da101c0508c9f140a030480788670c5a2a3e06791d31db60cea316cbeb02c3584c6e740a1940a0d8461c80c1014204d65478e0081431e5417f8c8518ea17e46548b8728b62f1c59f8cbd1292101c4e5890b138e2a1c54d8ae5146629046968a7b014232dca568cc310ae585ca8887a512b6376437b862d1842270c52a8d8f288603fc1b9822d28e2) (ReplayFast.packedGroup 6 0x84e494821301420d8456b87330e6e156c86482e71c12052424dcc3d186e260c61d42e79252028456b855b2a1e090602696608427126c39987370482084c3ab87010e0654e4913826985ce5992109c49b0e661cdc120926b0a5e1c847ca86b51de652bc91385b52d7e117ca6182131d5a25141ee85f904d25b4c2828a7b153a378450792bb23a60bf40678ecf07221344543833907fa1e7464d828d169e0f8c78a8ac484d33d0c1e481e50d5e4aac13484acaa1f20c47a14b51879207945a854af9f920902935cd9f08ba0ec43ad84ad2ab60b3c935424184824e1e3819480a67b1e0c143902d10a10906a40849b0e424cf4120896307fa108c4de93869d5b32b464482912a1e319c65d8ca31d223ab47a44241a9024cf424d896312be2c649c585a7048151f6630898b187d40d618b83b51d8a0d7c1c24241862e1cdc39982410dca0f8481a533da78e5202332c8c917dd090630c861b0cca0904aed8acea543013413a4d4dad861f042d3807296b34a8460a449b89364ff4a3e449bad964ff4b67849b0d6a16d410986e90e0254e49c7933d1a9a118422f9227295e24343c88b58a95f16d4aa0965910aa224c36789832d993536a9c933d07c6550c5ac449b8d6a4ff4b6785b504265b2c30e8065295e0c743c896d12d7e353421f846108be489c2c495cf0dc6354442a83e11126173cb66876d03ca126c0ca96d306a20f740498bf717fe26bc6004d4d8c3a0194a57828f0f220c7435a85b504263e54b18888910aa224cb6687bd1306353464e4e3785fa38dab69c98317d15b4622e83b117915b3e7e496caace354e49e24b59a95e1e3c2c580650e0214045ac8b4f2ce214bab66ccad1912319c4d78ca2ad974ff4a4056c38f8a0ad43e042139956328495e8212ad7f43746124213842632aab5dd28902f258bc1a38086a513023404792889f6b05e4ae686e12bfa542c4868fb4ad6f0f2c80053fd8e063af49fe8ef3084e4e2c2d68d410eda1d9cae686af03cd5ace65d88571945340e59b8b7f177e340ab56cb2f16ee2edc681562b8b66223297bc043007e19ca886c6990c2619ac336851b0a2e443430994f7201a58ac22f92f6ad57302461182fd1812308c5f695ff8722380a838c113076e57fc838569b85da5a6611d8272acfb32ac65087752cf93a7e3c38e9e84b309641fc569582364ae2b3ec8051abd59161768272a98f531c623510d863a4432b06c6130cd619b4b06851b2c895816309866b0cda0fbcb02566988b61f02312c625066d599e5008210acc320c41e09592ac9735b41af8d1ca40b0ed49025649876a347ab22cf8325931b9c96486e0ac8715bc262927ea56b0c5c23792b49d4b0e3c752563984421f22b16c0cf1d51588e17e8c02ac2b08843e1560d8c2619ac33684c72c0b3e0c373443d856e10f2686c1131a194f1e9e393fcabff0d7c1c34eed8bf23bb2afac3c11a3d57be037806d11190896036822519e12b464ae8ad0abbb20c41e09266ab5f1f1c03187c29d4f3bfc00b92b9231e496c75355ada38a0a4aaadc31707055536aa48cb2937f248c28795f489c701244df84e2aa9320a488955138e9611dc4bd54d5a022220c9c54ec5862e3b12a4cc03b006e00e478853fdaa9a257a93ec47727f90afe93e831f02f60afa9fec179068e02343a592892c594bae23a84771e3d4b5e37b8ec2a513162c782527d91760a349fe878f0b16214a813c475204d34063c78d00a11351a419a4e2d8b160a3c0434e0986c21cdc39990c902921cd43908e0920d6052471683dd21ba114418285b521563e542fc927d1fd64224ad789830cee318293ecca106fa1dd497050ddaa92308a716c14921563e5464482912d5a38b22dac5b518f138261b087370e663824864c3bd1b3e0c3ca0683830eb64a249354fab85de229c74984af2792588c5534e09877a382277cca7911e138b6651951318ce30943ba955a9c1320dcb5d4b518d5e4aaa2adcad706c21cd46058b511c1230249758ad70ab6300a5a8c3610e6a302c56b872116a230144c18c091f56300a5a8cbff17f22fec6008d0f25ae302496e8bf695af2b5c5f98c2706c21cd461e8b512c2a56b25a8d0c918792cf641a8b3c95af437456b8b5106c21cd4a4088291df12cf63558dde95af43741b0873515ae31246568b3d195658544c58ca6967b0d8439a964295af43741b087351f2a1c84a4c8ad72c2a1c0c9998f55299a32d4a928b3d24fa320259ec70312c6414c6a0933306c21cdc1d58b191c5a2cf293ec5f9289e25cc57a964b289e25cc57b89d5060a262c6074ad786c21cd493e83610e6a42ac56b877529a942ae4a4894d19812b5e1b08735290252641b087351f2a1c8494f90ab15ae31446118305244657745f64ad78bf226146238c0f25ba30fc41a8ad717b219ec96a50aba156577641b8ad6a9330d8439a8c4118f25264b0a95fea9330d8439a9454a1bb0d8439a8c0b17f64374a4c8cfd180552665fa8985181143765fa83610e6a302c5fc8c0117fe5774604870312be3af442a8f85056e01cc0ce90dd135e2fdca4c898b180943766058c0301464372aeec98517e956664bd969512ed564e11185572aff09d413882cf0491444e3c19112aab70c149c054d5ab263282a4dc47927dd3ebe1e08faea8872f8c60c89d99dba3c1caac40d393b2034aa0ac31b023d4b5618296a11db9))) (q (q (ReplayFast.packedGroup 6 0x4bda59ec091011e186473e86dc905f2ffc17e8c188da33a7445b801483fb1fd412181fd26fe4dda2e8c7fd2ad207f49bf443d876a3ff21f5c7f923ea1fca0a6c8250a52353c0a642138f0214a41098d5486c317542e887f284831fd42ec87f884275a7c3fc414d8a5201043fc414982921cd41b08fb908ee25dc6a4920927fa084c3558939127a20bc41a8ad70bce22e43b3876f110e1c1403181e7029a15aa109c1490e6a0d847dc847708ea084caf189f1046351aca68421382921cd41b093fd042625dc4498fb908ee48245e689bd046211dc23a8acd28d6409c00b95c300263c8494b93fb003e215c4d74231917217542e794a51baa0b9c11886e913221b3a109c1490e6a0d849fe92091f722f3412082132bc620a4b3c8b3c8483052439a83611f7211cc20a82408427052439a836127fa3ee423b920912ee2f3493786af167a22e42ea85cf1baa54e41f589110c3253643688e5b04360a0c923821307f10fae373817b07d610f44894b3d88ee11d421f90fb204e4bac753929727f638b45644ad788ee11d4a3592eb002e004c7b492968ab7143486f449ba71e12a20b0c161257240d20b0c3b52569052605087310d2a0d840a490a91b3e5814886960c82930284398836127fa520434a8f38814324a40b08d3b01422b5c2ad83bd02922cf47718e09093534ee69d8feb02c134ee0b086ab1a7634fa266cb07099a1212722cc791912314c6128c0b17de38b620788c8969f321c63b8b4319822f2c6288c2318122fb45a78aa10cf610342058a2b1bc23d64b634d3f82c238b469f40959dbe0252716d00502c136064c58cae969f31442248b4e9a7f5204355870312c6109c9c585ed236d1e766218c0f17b21d962fc8504887b1e143c3808a842757bc21e4133863e04ca0b0c92904260584050836115ae156c3998737077a3914704933f1f5630d20b0c21302c21e741888417077a0d4469f845d2b46013441b87649a7f105c67684a903ca065269ec5eb0e6623cc17a849d2a721db2560c9ed08b5128e17a95390eda128c49d479d842605843ce89a5906e2b04b3c804c8f3b43c44148f43009a1d961e396b520151d5e78e83fa89fb1d7c49c42e7988231246218c3f135e311a118cc8718ee32ac65089af18c9058610991fb106e59e402681610e661cdc27e82ed04620f044a182730eb20b744794231842647ec94f88372cf20584399873709fa0bb402682e704622c1c358c8f30ccb1d6449c423185da1cdc399883723f624e43ac88f311ea47d4118826f063a14e615a822689fb3c7c94b8985281d058610988372cf2013494f84fd011a0bb40b083c104e609d4a268235043e58bc044852faa72575a0b0c21309fa0bb404688372cf2013494f82e723f63e54297843f160e51340b088f3154e09bc13985df040e0ad41c6953900e6223c0b993c52bca17dc1fe89390d6232b463c8c6718a6328c6128c0b09be20143ba89a48a5f084c27e82ed011a024441b9679009a4a7c17391fb127224ec1c6853902e6583c3ab8a79087a14bc8fa929504de0ad4a9c452f91e6177c3af852f07e60b8417d822918e251647aa86650eca32b46448c671946137c40294488ecb51647aa8f95190217e45438a2b236a0dbc07e8bd88eaf0bb40468091106e59e40268f9502c2229c8fa823128b209bc17d8207196a3d546408c710cca17e44e58a1d2d565a242248eac8ccb30547578c1a8a7314e43329539241a34f2332c52f2b161b8229cc2ed106e058447a82d904621d7c69f83f68463023404882d923ea0fec1f9826f02e608c227ec2131ef6084c41b9679009a4a7c8fd84fd090a1d5c2f585390e0a54e41798fbf05560ad421e826f1b020fca27ec213106e023c0bc8765037613f44658f390cca1db447588f3056254e2332c5f10ebe57f227ec2130eca06ec21f8179106e59e494f82e723f63e5427e886d14f254e4b3594f50ed657942fb85df07fa24ec1c6866489fb084c3b29289042620dcb3c929f05ce47ec49c893b071a13f4179825d04a654e4b35861d2b9a53b448689111c5a081227ed28909fa587421f81791f2a23b447a85df0ebe1b84a7695a70bee24441fc83fd0ccb1ac463c8c89184a199460546b18f3a2d3cb5186b10cea3ab417e8bd317ee30045ff80fd0a1a137c402911a9d5b2514b52867523de4bd4ac74b4f990e31dc60488c917d91e766118985181d1d960bc808f106e59e494f962f2d76048446581cb12721d843b295bf2bfa169c47544cd85a223ca173c2e70e6e1cccb248213105247ecb3c804d2cc21d5c1768e3d0f3a1c140b984cd07fa096418f893901da1d6c0d344cd842647ecb2482e70e4220a4b3c804d2cc21cdc3998757099a3ab45a7962318393ab663c8c89184a302c7678bee969f32ccb518c1d0d622d3c5ec8ecf17e92d3e9118be6899b219c3c190d285cf592410982e7099a024424285eb105259e429c87052a72116c1798fbe8a731db4b0781e70dc2067429c44cd84260b9cb2491fb099914be30e828904fe575c04444cd8a5e20a4b3c804d2cc21d5c1768e3d0f3a1c140b984cc8f3b0bb4414845b00e6058411091f504dd1d5e78f929727f63fbca07918f15922a5487d452faa92219ca8596351cb613e42f887670d5e3752173c829011e023449c82e71f6a232c382875f08b623aa173d54925125aeca858e5b292d) (ReplayFast.packedGroup 6 0x1bfc30687350dba1b8486f8f0512ee25ec3f181c100260d020a6c14d0f1222cc15f819921323e5c23b8f1283331d243a58f12829b053445489770e961d241bc814d03323dc4a674199829a51e4718414d8c1a053411881990f023a7c489831f12ee22f40fe8ace833305340cc860d0642018c8978ecb110d0d0673e8acf06f208e445e927686430534306832112ee22f452792c902f20de45674321829a08c4306878b0a4607f6a898016829b1d2c3a48379059a05320fcc78109de3a7c489831f1a7506660cc860d12ee22f452782312a2607f43f741998e921d2c0fe8f6f117e053685494ce801b003435290551f550036006874501d3356495f93bc817b4d442c792c900de4b02006cfab1dc63934006878911662b5c07487490e9602f478994eb1182418471a884c81d322cc3c48f970b4a06642948eee817b003456b8fab0c1a345445987890e921d2c5aa83791e261934ab980b3265500367268fab1dc618347a3800d0f02205c48980e903f213bc19085a5259202f40a643218e921d2c72241f98c1a5b0c3e29373068207e432680b3064103a63068fab0f02244c40b91a129aa2ba418f8d3b09de5b0c3e287c126e6093481a864d213657bc074400d9c9a3eac771895d235e2574a6f8f471c9a3eac306800d2ac2006c00e878b12260f04190400da9be00344ae912f1c9a3eac77187490e9653ac1f591b5107e50dc7dc806f125a22fc331495d9f5625746b594df001a257449c400d80c6003444351b58e0e1c2441f888700c60faa4aecfab29be44bc7a389370c7e3c14a89895d29d63df41f551af903a22a43318938a32b08f43fd46639e0a25dc4bc874b08fa0b6c3318e2c9edf3dbc9bb5149898e2e22886c5290fe5169645e85a4a1bf22fc4bb50d38f16244a331c7fb0f16198a865c4792721432618c9484a1531d243a58016a06b1aa4b5b50298c1a1d2445c858921321b9c3c79330a04f59cc99f4fb98c1a3ee27fec063127d3ee6ab986489f573eac8138ad7a78e3ff47718fb9288222e456b50278d421cd4b545005a25e38d44274ffd9f563fbe39a89f09c6b44bc71a88529f771aa48a84fab9f561d2430689770baa1bfc36e4fab8c1a1bfca6f87351ea21b727b4c00d28353d6630687092826258c00690cb0c9927fe35289fe9e0b1d241e84ee38dfe1a8439a8fb924ca3d1a1f2c81d07c93b1645b91ae9c8b14a41f54dff847e0ed46ead27b1f3d34fe1b084c707d51e763ce8c40899b22dc42941618266544c0b043e591524dda1bcc01d002a14a445f902885d33bfc0219143159d07f63c6831d002a51ac45f81fc859b11d49c8423188ea4c5a0b0c1330292554c39a8fb907a211d4118413382920ba41bc878b0f1a1e24099817903920f92099c13305d21ccc0b041339a7e3edc0a482e91a7e20743328733099a37540098133059a391a6eac1491efa0de269fc6b105d21ccc0a48379121e3df40bd801304b25204381938b0da335044ae437985d21cdc1bc43e5811a021c18f8e4486f3052417483e5103a1b441bc4ce79cda0052368c5d10da2005467346d1915a0bbc7238aa70eba59921f2c2e90e6e0f92358ce2102910f9617483e5029220943998e2d07d61b443998dff19cd0f960a4882505d205242e895171c5a0b541f289112ba90f960a491a102920ba42e88e2d2a2e0b5409984a307d60de402184c707ca12ac3ad893887cb0de49c787010dca0f94489437985d205241bc881d0ba21ac4736873700292b2e42a90928daf31442248c228d63052417483790e6e20742e88e2d0d6234ec00982d502651ac640e85d1002e22b425186b08ba3175c2ed87f286f30ba40a483791a7e2b2c00e831d290a3f0436b8ec5011a07241a388c703fa48442e84acb8292520469f8dd529020ba439b93c7029234fc4898acb0e063af49c592350afe1b92762c01505120fec71682df104614a48144e45ab5a0fea6ffc8b7051a214c099858b0085339e39b94e5002634ea251c2d3059e1fd216ac2d505b21fd21bcc2e90292175c2ed8eee85d305241748fab1f6e207449d87890f1a1e2c48684a3011e0244045962f090a0de41bd8ec48947293c7be42e982920ba47d5881d115617ac1b088f311d60ac4a9c876d0ece1b8c35784a32c1d2d3e63e8c1915422f8a3b0cc89181630945508bee89fb31e48a48c8885d305247d5881d1ed20ba400c801d1cda00540bc92c90c2624e4355814c85d305247d58f69103a3a745278d3b19ce14bc38084fd271e0bd4174801708c237fc7dd44fd82923eac40e8f691d3a293c69d852f19ce0ba478284c70ec10ba640e82e909fa391a3b0cfef02923eac40e8e9d1ed2293c6738f5927fa2ba435a83eb02f22d3c18b8939140a1d847718121039610fc7224b4f969e0fd2722d4ef1c893fbe0a48fab103a3a747b48a4f19ce34ec29782af241a13f447a4b4f887e11c450294f1169d3da640e88a121163ed4b38852f0c263da27dac28710da21327d5c1491c425b2a7b4c9390d5614a27acc92f25cd3c569c7924e9dc733046118c5108922d3a76fc5490ed1293e0bd8a4f0c393abe3f888ee9d5b4654601428385060fe2527d61f149d3a7630c861b1a7538b61f5835f1a921fd2704c2df118d375630c93c7159534fe30d924a9a77010402187f899cf1b74370817907d6131c02145238a46339a5e6c017002a)) (q (ReplayFast.packedGroup 6 0x39406b900d0b9e13a4b21848f06b60492084c827078a012c97486ad021207140ec80871f46146407085710ade16a49fed3c92c8e01ca9f3c23d05d609ca9e3c31525014f169d48273094a0e0412453a981220234175827306be12929c9c3c500963e8c2b8856f03be16a49bfd3c9285a01ca9bcc03f024a085411b8270a6cb11ac2565351838a121a062c39f06060312998c207172a1dcc3d4532b92be16b43b853178b9e176c3b740a98152063467d53118bf6325a985c96125ef257c38b9052979b19b40888bcc8103202404052f58f0632d293cc31106a249e407382b500e54bae2e18638a5931e0440b82411fdd4b161cd840f0dda29d20ffc1ff1222243c12087f5116e21048858014a57f4eec4af81a11b45492e9258cb0a57710fc0f2942ea49732bc0069101930e32d2854cc430cf2310239acc792202328a060d0a918e900360068735018205247059553195e003406081492aa64aec925899118954aee060800d0d614996aa98c34a497030439a800d02920584aa990671965030639a80c1249a499439a80c12b3225dc4bd88bb114643d4925948aa56b0e545f5526581821cd4926873501824ad493289f10e6a230490a8f96a4cb030439a926513e2522a152c86d054a23b295ac735018249944669289a44a25ea93ec2b1056e12aa935c98d252d499639a89f124ca25ec9258f9713262a6478f524b8e065104b3d94969fb3179c7ec4f97802e51ea782d2b91dfe3e5a09ac81b237d0306658926b0e6a492c78280c1026a4a2493e924ea5131b6409a527d915e34f44be524b826a492c89192150db149de5eb8e3717e549aea89813512a2492c39a912324d6312c231897d115e5a42935c98f02693af69db8d9087c352446384135996649ac9258735026a3af4381944107c247cc4624135a4d61cd47828e0b0026005c00a801f13263c7c90481349d7b5a0c924912287c31cd44bd870328821754a2b83e11d7949ae39a897b0e060704a4b8d412bf9492e9258cb0a4cb1cd4a2082df12f5492e39a924b131e49946fb8c4aa4cb492c927c9512d21492e39a90df2496493c93288b12881499639a96831971493e925873521be2334b419690a4971cd423a897a96cb2d94713524783b250ba921c4c70a5105f600992c9258a004c0be858e9fbf31a46158c131fbe43844939242a46f2a0432c52358f0220543f952318472426a5e6c013179942266f08a0f211218d28cac8992329484685181f5049147be60a839317f546d660f839318090dd64e289c1133e0dd407f82c8a35f312c1ce8c02a343087474e42a7854e0a4a826d04d02d1465611689b6a2ef08fc9ca5161807600dc9188b6e86eb27344cc80ff06e90de63c6823904810d061a08cb7193a2044630434186f20d0463150a998c6137c64f5035803640d284cc78126210de64068378a06b145c9a94abd957a227a814ccf1044201ca7fdd14319613fbe3c093929f8b14a43fe4fab902e1e041f54f978b7243ea174c013002a0ba2081c03702053dbe25384ad271e4f2415b819d08753d463f18c5d1e27204464c4eef860a249c8d84ee385f60bf41c58c1a9d970ff47634447904e46520ccc9630332257a05ec44718ba204c653400d817a003439a96069b93200c137827504520e343ed8dc91b213a7e11f937889030ecc025969a801b02f400686ff0e6a1a7c329848129161dac0ee923728ea456a73ec04b254d39ee4e98bfe9beb48349b24df19942299c6554d4d998a331c6034cef90664ea25aad59726162f4a5a7d66f038225fa574c3c51ff52b5e56a893482fb01bc2bf808702f92b3e65c8c05080e30da291c5231865293e28c84ce93a730641f68b4e92bb1e2c3c68088857f209c13640bd817a3fbc15f8735017a003430696b10dfe120467785f52916589c460c46b117625f215fc95d017a003415f88c124fa43d24aec735017a27c439a8481017a003430686ff19de54da496cc2918624c7c61648c1917216246a89028907f2154427414b8452268205ec735017a003441f814b118232c20a5c60d0dfe1b743298df7246e03040a548c18e6a1204b48483f8c1a1cd437f86dd0ca61204006948b107e23042f885eb0b1e3d44b3688b11cfa07044bd4193a7ce31220a5c92d115e56040c9962722ee17c4471816d08da01cc2558429029524b630686ff0dba59b44be8d3d1ea1111e403880b18c1020628680fd1f1a466c04089051212181444b87dd243e111c67248c18ca605e430686ff0dba20fc2f885eb0b1e39f423a8df4907f194c37f95cb0eda1a8cb0747ef85e237c20fec2f3043e09d20a5cf450c1a1b844be88af032645dc4e9864502da44140a581fc84371e1c10d87c28fc7200c3a5c80b18b51d266d1807312ce0acc3e1474581ca0d5a352c2f304ea0ad44774663863a0054144946b07e516966df85468a4730042038caa83fb12a4ad884ac83333e448b0414da0ae258a05ec0bd029a1d147a540bd829a1d1430695630ca6528c05b81bf0a4e14946a98043017a51ac7e2414d829a22cc4bb814d11661e243a4874b033207f42c5852922860d7c94c41fd8f12133416b9298829b183439a81fd029a382c37f84810dba1e041b08f510f8257bc6a6414d8e6a053430686ff0dba44bc73d43799026316a1a0c80f193d0c8665c880d194108c63c5878d010d018e3dc806283fb) (q (ReplayFast.packedGroup 6 0x6da20ac9911e3d06dea878675002a005c009803d15e642349fd867b159253dc20a81b6a9ef005400980172a1e2bcc84693fb0cf6545a913c6310671473e41a91cea11b543c00b86750026005449c94f725a21cecaa08acd106a007c913898b211a3c7aaa0c6752a1e24f4342951787962b22a87c675002e005400990f52a1e007ca8b94f7130e4b420a8c0e303c20542a8bc67521ea005400980172a1e007c9fd867915e61a04a8b8ac8aa6f4eec38982b712bd2e462f68b90aa2f005c00a8013131a264c5708f1f27761c4c0f2932b1a21544e3898648aa1f543ca8990f49cd3182c7345513aa2620e4ace55138cea005400b80132a25543e87a8675002a005c009950f2b3a544ea7b94d125a1543e33a8015002e004c021803d239d53ee4c794f595c2536643c895ea9ab1a7c38990e8a9a3004c00b80151312260478f94cf95c2423654c91229a6347ec55d4a578d26295a44cc0ff1a621f7c3ee88992119530e604898d1809245e0f2930502b2177c48b52e98d36012c1df8111021a4ba402154af861e499a673c111021a339c01f54a38cd2071c1f55353861e0c4c05c892f26a543de412830f27e643dc6ff531d92120e7c19b4e63813e149411f881b0f0209048bb8e631a760c647c9931d2d2942ce3ce90b31b19525e33d89d8a9234a9c0479037290b1d9c3b7947b833e079aa3cd3830c913cde1da9000898348340d2878f0f8e16bc2608f3700e5518e30784ef0c9a48343e3441f8772107a568c34915a1517e5d9800d179d515e612800d182d018e03194dea6ef1a848ad510da29208c41b0910c84631e34118895d01164ddaa27c81d1751513648686190c3634ec11c906285230a440068faca7271bb46474fad9f5a4e4c6344ef19de2513cab85449a07a54741b8544192e61c949154b7d96fa31eaa1bd0a50c7250be63284df1941506e60b844918893eb69c98faca83320746f75413930a311291acc510dda31027d5d23511563eaa9fec73d0d2a19b29e3cefb0279377e41b8ddea78b1cec3b353799ab224c4047934aa6df08ec5d0414d8e2605329a9c1c70cd540d6305866f0cd6071c81a512da25a4d2a908c94b191d0a0e18e8282a347560c0394d598d1e182c6ac518d8d1e182c4ff8e1b127a3eec418882507820ed442c91a31ab346346ac51a38d1e182c81a912d811e071c49893bca06b4d2c08e864900361c6c27d48598c16192ca0c80af00363564896866e899321642644ff587fa103c1ff8cc1187a32d46b98fbd92c621dc6d74f1b8a0e142c6714eaf87260bf440891f09ae725844af84251b5d10364cc840d13812a463c48641904a37fa2d0d4fb0c71152e2a584f90a5219048a0458f86c2163a2b7c27304e20bc411345538f02123c04f84671a9114c602583c527ce0bdca1c90a31dfe076429882b3095d14c6025810905ee0f14a1c90a3047214c40ec8073248e12bc0e281a1029d14c603780710bde089c279845b1d5e15b2272c90f1222133a262c261095d0fa623684a882131ab4084435b878a012c9088272821304240258dd28503260c64841098d5a0a047de810d022604442d0835b0a6200fc28b861526a61ab408482811f7a16841ad810d0a6200fc28b842d0222044c02583e925720bacb2043e981221734124856b29d21394039435b850204440868fbd06b620ec41c88330d5a0f1402583e9098a221c2b794bd0aa61ceca2f9304898b0a04088810d02120d6c41d81770d5a16840bf8113078a012c6b98a911e360bac16d826b29d20854039803f09ca160428b84c5099d3c6e95c84870a36105c18883f9050e0a3c039803f09ca3fd2548c111022604341e28615007e085454891a3090d35ce23592b1257115be35685a10502044c7de810906b620ec0bb88330096007428b8615098a15bc2b584e5279201cc10f94e92a9609222d0c3c501c2077c7d1456fa8be133c2d085c90b21131614086150a2e044408986ad0096243c26290350ad617341af94e90bda4f321f4c2810222043435683c500960fa42a985170ad617b435683c50ade3e8c0ef937e8adf0f14070813f27f9154ead2803f042a2a4495c851b0ad6178c9e4834e87d307941f44515a9d201ca1f4c2811f7a0d6c419945f107620e46b994bc85030f142a9810f0ade038409f82810bce17b495c846527f90a0602583c50d5a0d6c2a9810b061e0fa42b780e1027e0a0441d8839297a4c14234873f1e350a0621685310502403410f826100e61294272940d0a2a3fd22b7c6ad078a15ba5dcc98d18e50fa635683c501ca4dbc32592810b5e0fa22a9c6ad078a154c5dc80e526de076432583e9024a16bc9e345538d5a0f14025855303ca4aaa0bbc00d02ed154e1ad86ad078a012c0ec81c71f4603849bc855326094de60e293fd26f2403427285ed0ad54de60e293fd038e20cc00e9378a72717ec2fc8c7aa6f317b42b58e4b0ed114c610a8313085a518a1adc1090d5a0f14025835b011e044408781d91fee2ee49bc801d0a614de635683c506b607647d18109021e012c0e2957f069a12a21adc6ad078a0d6c2b7c1e51f450d6e08486ad078a012c07280d701c204fc974900d06b615bc28a8517257204941759698a5d3007410a85571a8a00549bc851b24fd0d6e80684e5279201cc17893c482131ab41e2804b104e4ba49f38109257214749c985710ade) (ReplayFast.packedGroup 6 0x18040348017002a004c549803d148e00cc77f877b0f7e2b344198271078a2b2407e872e8f7f3614403860100d23a4428689b30e4e22622b6c0150026005c00f808121ea2c94935414f82fa503c0068bb50c024ae477f8021231e020487a8151002e0054009803d05ee15b441c8821105a2b347908ac50a1a1efc87d83b904d6053c56483991f1a3b846c8414f87720794b20834d029d1efe2b688211e42005c00a8013105a2b143ba808121ea20e4566850d0ffe0bdc0be940f001a2ed430092b91dfe00848c7806902a200bc1c9893515aa2b4c54387cf129e251c7c68abb15c22b2420e96408adb0bdc0be940f001a2ed430092b91dfe00848c7808121ea005400b8013008600f4139826f07720f1487d8ac901fa15b45668a091e4222a43fd456d8be615b447a87bf0a7128264d98ee11cc11236040898721e91056410848c82fb020487a91231532260494b4081802e0054009817d003e0204504940e81030054009801716a22c3487d808104662b8a040c08116a224ec1c68939002e0054009802f001a2ed47938f2102fa007c7e4900f1e3e2b244c88ae10d563a92040c017002a004c017841527f600345da86011e4e3c844918ac50eea35545438a2b14f62aa45a8841527f63c9c7908923002a004c00b817d003e05445498a47127224ec1c683c707963c7c56480810d562b326aac00d176a00540098017129e251c55d8fab15c134c67a28d7296a32d4441d8acc96a33bfc95c8e0f1a62463c58690fb082a4fec0068bb50c023c9c79080150026005c01e850d1dee4a5c5a88d5515921a847c68af314f61bb4b474ef7a2462a64707c017002a004c58690fb005e00345da8f271e4205f400f8f1f13222b8477b8b1915920e6c41d8e0f1d4b1a847524ef7802a005c009817d003e3c7c4c88ae11dee3eae6b991231e8b2c147de4ef79e3e463c00a8017002610549fd800d176a18040a88abb08fa25ec39089d9137a2b22734ca810cad2c360068f27002a004c00b817d003e4ae4191964b1cd23c7c4c88ae126162c347e388c512f211f477b90eb1642258a734c41527f600345da8601002a004c00b8d9b24c64eac3558ac915e639a45664f279e4e3cb6174940e9e4f005400b801302fa007c504c98b14113a9600a801700262bcc0678acd082a4fec300817d003e0544404912319ba2b1426f877523a23cb474a4cdd906221bc6b98cdc9cd310549fd92b92c96463c07e8927002a004c00b817d003e054401e8def1c0e59843ff8f21158a1dd428684df1f1a446c53d8a7f153a34b453788d1025d383e00b8015002600f495c83231c1e2b241e58fbb291d383e78f841527f600345da860102a2005c00a8013127a24e41da87ff106220ec412918f28e62b145668f2101fa1dd4286865914fe2a0c6968a33025e3c9c7524d55927220c47f58017002a004c5628f211b3610549fd800d176a180487d803d25723bfc566850d1ba60f1c0108ac91e8e463c7c68af314f6137c8ea42e9802e0ba220ac695082934c61d884690711105600a80170026010c95c86710e76005c009801502fa007ca07841514133c7c4c194ce882b005c0098015281e486c0bec015002e004c021803d082a004c00a801702fa39a49fd8d5515922824a07817d1c1e3c7c94f918f02a2005c00a80131f562b847a28bb50c021c944ec8d309f572824a078e0f2acd35567dd817c941305f47078f1f253e463c00b8015002600341f28bb51cd23c849fd94730c0214345048ae1273243ec1c782fd14162b144028d551f762b226aac5331f1a03f453f8a831a5a28ccad59206941305f450495c3141720a46dd4a09801a2ed44a383e51e42004c00a801702fa39a49fd850d0c024a7ca39918f0eea3eec7bd8ac921f6159e7c682fd2d4105f641b8015002e004c5798567158a137c94f918f02a205f45da85fb14163c8449287751aaa503c7bd90fb05fa3eac9fd8a09252e251c37691689f572bcc6a3894f128e2aec8fd8ae09aab35547bd90fa9aab05f45da894b002e00540098567158a2bcc26f8a0b1e424a7c8c782fd1a8e4232505c5fb253e463c0a88015002e004c0218eff07ca1fe4a078f7b0ee624844a590fb12760bf41e589cb159229b4899417d802a005c0098af31c1e3c7c94f918f00863bfc00681490266503c3fd908b0ff22aec81394cd12423dec449890d060a43ec49d817d07fe0f2c3908ac9141625ca2b3c533002a005c00980431f56355487d8829007a4a7c2b34d55802a005c00980431f5605245da8af31aaa1ba437694f49aab005400b80131aaa2b8443c895f2246396caa44ecb85fa242c8b489a309a21f241038ecb12c1379e43c80170ee61f048918e5b0145355600a801700262bcc0218fab02922ed42fd929f231e3c8449288291c1e3c7c0a8840f128e473c3b98d552246081caa48ec709a2379a8e7ce0f1e3e103c94f918f05fa242c4d1916512721abc564508d9b124fea707ceff002e0054009803d106e383a734c68f1cd1105656686ab239d06de051912282a30544564867522a2543a0a8c1511f2e004c00a80170cea543c0db8e6927f6010c01e867f239e2b320a8d08d159a06dc33a8017002a004c01e92b91cd24fec33f8ac902a21054570871312be2d348914415836e543c8468acd0026005400b86751cd24fec33f8ac9209e1052846d50f13fe))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e241dc8d3b03aa069c03982f104ea013428c8a4f10821fca0eac5b109ce01cc0268d64834f1e24762891100e2169c8a584cf149e1fc4026827080c31e245ae81d51d8a01849b081a684970ee41a89281241a16c432641d592221844307959b042a34ea0d3c3b926aa534c94088911142452a030cb5d07724d543c4886f169a018443a8e5d1b960d5cb28927912220c543fb8b390c9a139c25f8e350ff222d412591f503aa069c0e084a496bb39947ae881b10420ee49aa87892d8a22445ae85b1116a19340098b751222183cacd8215010d3d7640d882710420ee49aa8789012222dc11e8f5d2d8a22442d8864d0c1e182c7e24f5da6aa1e2443a8e5d1b9624443fe915d0c992d7640d882107724d543c496c51122452c2d8959b0c9a0854308860f16b93cb637694309e4321ac2f888ea9a971e2479094bd114220843fa8f21297a4cbc4508821254629e411c886d05ee2a9c0f188f30bd608f40098f451f521e243f98f2d1a9533de67b89349e5b1e249938e9d1e593d169c7846109553cb699193269e431e2479088a110420a946d780a29e4332fc54c93be9e3f07943568ae89e1f08fc4108e9e9e0b10b45234eff8d5e35aa77bcc750dda324a777c8ad1156004a765c76d0ed617cc3594eb98e4a3252753c68b0cd52ec668884a88dbf1e244558f4b1762174c36f93c11a953a9628e901e9d3f1e248c84e63929a253c644800d18f5394e6198c49183655645f24919985a0c1460a41b98d1635fc39d876b03722462707c5d129450086356804b0041379e07e921f1e0e467a6aad47b0ecd2ed607286a32a252d9628b92e896a325344a78c53001a3112592c47908f63a7c0094b219f52214a584d1771cc608fc04f8d49038a0e1c292941e95f300dc01c8ba516b5289e1e28a269427284c4cd8af382ca09ea571c60101e12b8690a8e8d159b004c39f924c959317ec3928fce958b35cc6d18719084e258a31fc7c30f82093431f85af1d712aee3c1886f12be1f042d78af8952747fc54c8a4707fa34c47ae8ac5144a37e450e8cf51446348c0678abb185230fc6088a932ab2394c49c4abb8c3e137c79e868515761ba431c87ff101e028c6c4948c958b459471b8c0e9527187c3ff8abb104a05245494abb89be3cf434286e90c72257c4828f0e952731646088c5d0bf6253c492965e94fb11ec0094a4792c61c6468448e1814636bc434896105521c0c45192490e5f257c426884f0e2e1e3c2c6470998fa311ca218c308cc753cc4bc85db12f515b62d88644891b137c5ed442381ce2d32058c42312c602c4246800d05d31c2409940b1884625844b185b3062200641748d0900e647040589366891b108c4b089630b660c4459082ab00e60ba60d18b08836f2f8c5ef8be117ba2f545eb84df129e3bba0becc2918ae2f6c62a949718210316009831d018a198a0a8c73b16c90316006828908ea109c0bf83fa8087219c426403d88ba496c1c540339bc242dc543402f90362d42009c01f1e3e020487a9527010243d400a80170026007c78f8a7d002a005c009802f15e61c4c0db402f829e503c00b8015002600345da802f0dda2b84374895f003e053ca078015002e004c0068bb5005e1bb45708f1f010243d44c98f9710d2448a017c01f1e3e005c0098015029e503c0198ea715762b8c78283ff005e020487a839d25723bfc2dc861f02a200f44c7899315c23e5c17492d127f6430c53a80c315920ecc917948e806703140a7940f001a2ed42fd808121ea007c78f8151002a005c0098043152600cc1ac839702fa2aec23e894f060a263c4c98ae11c4e3e5c9fd86bf13b243ec56483ff21861234562908915aa24d43ff8811134e2b32246c98f15c201a443c94fb105a1c5c765877315f105f604090f5003e3c7c7d59526818b020487a801f1e3e005c00a8013018a2b844c98f9723f61c8400a801700260314570801f1e3e020487a89931f2e053ca0786bf21f60ba41ac847d02fa25f2174c14f281e005c00a8013005e007c78f808121ea0e747058f21001a2ed42fd803d1dfe2b8c7538abb12ee253c1ff82e922ca0cd45648207076609c4470826a85d3020487a839d00d2054450e8a0f13962b543b98775132624d489195c31f2e1ffc48d8fa51bcd031600f8f1f0102263c87a401f803e4fec0628f97029e503c968897702fb228c891414f8102534487a402d9cc2033c01640c5810243d44c380c51e5a3c82062c08121ea007c9fd88cd0f961234a0792d112ee389c4628a99244900862f988390ae1007e04090f500d2054400b801500262a4c01e8a4700664ae477f817d281e00340108bb5231e18040a7801f0ada43ec0178393164a355449a8ad515b62b4c5078a871a5a33d43e782e91e421dec3be872f0f7e081c5668e0f159203f47ff80c50cb20b2439391d69c1f1ab46e9472f82fa503c5928017002a004c0a7856d21f600bc0068bb50c02020487a806925723bfc010918f0726054400f8d55126a2b54543872f0eea2b126aac08121ea005400b801300863bfc3ff880d100e570c7908b518f021fe2592c00d176a005c00a8013128e533a397c17d281e053c2b690fb010243d495c8eff0042463c1c98151002a004c00b801f100e24d456a802f001a2ed430080690e5e2a1c4a3866715c11cbe04090f507260544403893515a61f3c67a8adb1a5a) (ReplayFast.packedGroup 6 0x3042057c6a10d5e20c41e0867506b20c3c58684831e9e094405787e68907209432888310d422c347ca830f06b205247d688370ffe02c41e0867512a234741c3843f04a2521c1a9905301861c5c99994cd196a5494130897315ee29c44ce8aab2b82561c85d87e684c31c94a928b2b176631ac648901f18b102be3288261061e20940a48fad106e20c43ff80b10782254487787971ada087c21f80f3038a36bc241811f2666024405794cd0ea20d4468a876d0bbe363480d87252a4a2cac5d98c6b1922407e6468d5b1915406e3288f95195a1cd4ae84d8d8ca23e5465a86572a4a36323f3c8370ca2304463386af28fa098618783c1085a4cec1a7826104a2129c3f38d6c961b20dc1e080830e7e1d04a4d8b0c81074c2c3578dd912ee25eca8c88b90b9e3e448f6876d241a020a7fdcbdb016230a44a7830525aa2a1c3928a2b18ce556461f930b06ce2b8421680838e2e020a7e7c9252329029618f80a49f8f2aec65a48cf953a37844674fc59f2225827dec47708ea004a7d5c3f112f64e447cbc74f00253d764348c8e9eaf1a84131864921ce037606e80869c6b0bf4aff461d80ca18740434e138cf645b48504e098bf61a1485286350f5e0334063922c9beb18647094b69851e2da26e5c77b20ed3596236846b0025345624c93fe99ff18443078087121a13d46774b158a3225fe2738568912350cc65e47fd97d21a0464147f18e7a2c523f4c78d048640ac3fa44398f16149433587390cde528c3354355a64a32145f5867f18c5098e9a393ec84af039c38a8648849f527444880bb049e095c30b8615010e24444868cd7103e0d549df826329790d5605d8891293a093c48686150c2e021c66b873b14ae10e43fe93dd038a389a12bc6170c2a021c486825714ae0d5466b8ffb087309143f4811d038a25fa1aac6170c2a021c4868cd70c2e244440f8cb7197e52f44c58c4f04c710b41b3896127ea37d46d742578c2e185448687390e7a004cab488b71961093e05d949d112219d4337866b038e1ce439d824f00264fac08e87f11a76442440f88b71c12567c1d293bf1961093e05d88270cea2244a4e80bb0cd619bc0e3801b015e359467f83151a2a49fc12b8263049e0d4490993dd25ee52f212bc01b1122527405d86750cd619bc0e38d1524fe34ec3c480af1aca02dc18a8f4f06aa566c12b93ff2426176c9ee80131c120b641fd843920a6522a21cc0710bda10e46c3cdaf0ee1359668a881f1dde34ec93f87fb04ae093c9ef4cffa93a19d4448866f017619ac0e38cff1a2b1e0440c8d3a99ff006405d88910cea345415a8cff104e222c2d885ad0ad1345668a949d0cea224433780af062a006433581c719fe3e4444381e706aa483499590529a7717441f54d15862a00641dc808b19fe221c0eac81b03a933fea4e8675112219bc33581c70f1250143fe823d208d1fc69a987f096bb244484b4b218f1222cc59091429123527428f80bb81762fac63a868518c5108e85286ed1b0d097e0e392aa83bf118400940e180de01b421580e122b22242045c3b9085a022c67f8b5d10ea2d3443b81df01c24f341ab965106220c5404384af09520bac130825f248a108a67fc42d07720bdc6dc8d95033e33fa5bac92f0ffa133c1af4b5d811610b41b385b3149e068c8ac8f90949f01cc1789640811710b41dc8a4f062a372c1a780db056a022c0394a4f8772293c9aa8daf06cd293e02093f506cd1fde5f7839918491fc648883132a011f9e05792868b23186c30c80868b0f307c1cc8be8899f07247ab44238f12004c69f91fc83ab1e0493340839f223cbc4454041808201842d98367010502264c38c908107010403085b10b6607546f283b90112020c11c82150f1a370c102824b110e210c99087f5104e013413584972bb1092e41082f704d9075606f86110c99020e044804100c216c46f285a70772021c3c5860f149e092c072834d009a020c4109238834f50346d5408980820ee41a8834f01be0854043878b0c1e244a043c0870111020e68a888680c30ee481993c9234501061dc890f06260c540208d3b034e018404184ef0b6247949bf80e5068a0752041c0610082069c18a8313121e34ec48883b91bca221c17b80830b4e16cc527864d01ca0d14950408380c201040d38de5110e0bdc8f283150626243c69d891107724f249bf807301ca07f40268a4f099e34fa030c041034e0c54189890f1a7624441dc8dfd00c237947c8808b11164dfc15a80e50105022e2d983668107222c178827504da013411e8519149e1fcc1b088c7001a1642030c3b909de16c47c8888b26fe0ad407281d480830ee44108827103601042d8808300c23e449bf80e524d20d9a030c42300c1020e413881b0b6213ec4108887228a020c03087e901ca0134a7440419036209c410831506262444487804100e2169c2d9864d01ca0d140268367110e161c27295350113022c04480128b0f206c410888707721fac3f3826b05d6452a020c81b104a209c4108315061e0c4418983b9279201044438f9111161fdc9bf82f101ca0134a7487eb0fd213942c387f1249616423f8d1c3094d161e488890f001a164480d897680834f24413831506260ee403080e701ca2d34039804d05e253a411e87eb008213942c38013099f12bc0dd8f6e834f01841a283131222039c5a680e501be)) (q (ReplayFast.packedGroup 6 0x9f66488c6117d2301461b8685239908d66c486170e721cf400986950a0a24444868831106e08d432f893d04ca0814801828b04fa36bc0cc46179b12491470f86950c2e185441b8b810ce2557408e465f8cbe520278bcf1718a1491634a8f0c9aab4c5c2e78d549f573eac91cc1bb26bd1906488890d0c813eae9af8fab03cd28366208bd9187e1a145064b818a56172c04794848cbf18542828b991d2e197c34a873b02a225dc5c08d390bb248e25c0c73b26b24b1ca798b80a47352e43384fb38eea46ca32fcfb30cbe25ea506cc4117b22fd45068c448cbf1414488890d0cbe1d3c0098979127224f4132902aa03722e445d80129d2f14144128e971a9d2e6630b8505242a389c34a873b272e2e6480d42958f0e0a526eecddd2a462fd291bc1c50ce1360e11c8d82a45f20c46c4522d98a6247c621501984ba1a8480c893ca4430bfc529521b8e2e3442556caad095d484e2208ff284bb20dc12e4d9f8d2a367a903cc8d0bf631ba8fecc8b0bf631b22eed15d0bb940d6335866f206a071c9a5864aa3e732243008c96a3db236447850c19eaa44e45434e119c221c4c8609512a3ab31f438486011915473e228921ea32b023c04688ca855f49248c8922114f909761578db904ba258c21891f3253e46547788869127224ec1c68a05273e0ff434a86a123aa28748e78c1ca3ab4b2c8d151cfa59633d4b4251a39806312c5f3916518e1465612e82af1b72258c0ce9195252a25da8cac4570cca3daa8c8d423231f115c4bd5177981a49dc615425d855e2204434825d1c1945b64bc81c912ed452e23684aaa28b30cc6148e811855045661e82ff181500fe08a803ea27330d44a78c8e9ecf4c4463c42af92be25840d289390e2e01cc157875f11e909764148879227224ec4af8961034a0abc03985af04ba3d9a89cc879105223d449c875f12bd44ce16e82cf11d9448ea1f915c9f574d7c037819f25e10fc68c983f122363eaa890c97b223711b400950fb8b660ad453c845b111d43d69108dd8a1df0ac46d750eb85de4d9286bc46b217f11b49248012a17736bc21792fea16f25a424b938ca1670bbca1d433193962a6c5368d5f066218e2834c469214212b26eccdd9242a41a2850c4691bb248544bc873f05a6004a84bc1e50d5a1dc20f8c77d150e07c43ee440d80564a44206833c891b12345ee4e5b8f861f243c28e5b12cd42361df95f6a0ef10b44b44fc5886a3f12834c73f0025418e54c8c9a85f31e041e08223026a09d4158822305f10c561898315010d10ce8178433086a368c829cdaf12bd40be4b08963110a36ba06dc0db010d115e39f8456a03f06541a8437b9c4e1a5439d847b127a25dc1bd901b9a9219c27cfc78310ce41a22b1c8312b2640043e28563009915563c1886f1aee257c0d280730566130489044578e82004a18fc31f010d0bb629493db08ad0afe91b8a52821708fc4108f9f2796071493d940327d61e343fd811902160afc9ed804d0d4a089c13842bf847e20843fd937b00260bb4b4d82bf0aaa14e44774d8d876642fa6b6c01d0f1a418a68accad1a9632d24a2cf0f1969236645288a70025210e34f869305211a3634c85050cd9135e4cd84d7138515664338a7910d2215444988a71086229445088d911ba236c42088a3002607040dd8d151ada53042ac89450d1a11fc5b483f90492406a346c1bb039212bc34683c719791a3621f8ca11956308c604838d078a2fb417e88031b1a39e4aa2836b01ea08a43468d2315b624d433a92ce8d1b200c5c58bcb03024dd46ae8a5509a2081c63b826f0c1601343468b789b1b32ac6508803145628bc5198a9d1a5a2b7c9ba8df11cc224d4268850318ca19d42b449458d7a365423f46bd86220fe22acc8a310d229e443688a7114a004c68a8d6d0376072446d88dd11b21af44a2855908fe365461e847f071a302c1e28bef29c24b3c9a395390cea31e48e68c968ab321a443388a71086228446c88dd1146229400981c10376210468a8d6d128a11845b483f904920c4418f85390ab2021a4a2c4af12891af645188a110d229e44338841114e22940098d151ada53040e088dd11b2210c6c686bd08fe2da41fc82490622406e18f8539010e15644a2c93b265d15669978939079609bc02685590ac6139235ec945037607240e088dd112610fc23084af20364b2c80f902f15d62b946c98da712e62604829877513aa17dc37383c7180e324c35e9470a0a70f1c64f502f928a236c42a8981078e301c203895b204f1ba4a70501f93020f1c61c501b837636527f9c30523b640f26c6c1bb11ba5a942578981078e32a26b6c467253e4cba68ac1bb0392334e9069294961b21342ea885095c722d47f947e7909a214c2d3858c8a0b185c30a80868907072400943d3881e334a130c46f205d06de07181a50c9102be412883710620f0405793390d421abc64d81b71b5e1c642198f2f07a506de7aa865128e61a840a48fad0d5e1ffc0588675090609844af836712c621547c89053036e47b42d6876d0e4231c426f87a515361f3c2828fd484c33d546388261184a305c60d952515910986a668f550ca251cc7d6895106ca10b41308b2b1766324464691391ab5098677894cd1eaa1944a398fad0fce549413090b3159230d486b8be48fcf533461e8cad19760c1489c8ae2890719447d68c591ff6) (ReplayFast.packedGroup 6 0x5772189c97b12f222ec22b42d58cfe2762121c3c10446158c35790008483512c637421d9d8a353a0ffcb711792021a0fad0ab200e30ea0b8c66d0ce61a4c29540ed90de219c00694bd002b21cca9c902d0f06005400c801b0c3605c437094771eae1cc439b8149102e019c722401590e654e43c18015010e1864032858b29ca3d5c0a4881705aa133200acdc7001a40b443880ed002a0c4c10e925d07860ef41d5847f03ea0524073937683eb087418987831226205c3f48fc10c1a1b548f181211a9e075c0e540ed90e654e46e3902d10e21e0c461816d26ee052440b81ff12261b6c74788b52786090200ac8732a7240b43c180ed0c1a184c0a488170daa1b8c2c48841221a2bc483082430d5607d400a8e1703ae3b7a36ac7370e661b54747cf2705161332076c8732a7240b437286e128ee4c8c42087310026090c0a491e701da4dda121c01d04864b22076d02d033621cca9c947710e2219c07691150d42505a6e3ce8f1b8e0582747c00d10de219ca5e4e0f868e4dac6a84dc7a05a05cc439860d26e61b942c58d75063f0c7418f476983ca1ab43b44d4f802622d46e34b178d262c5a69fcee112690b3e1c182cf1bb12d162d984a9094e067c158807296431e245a28b209a1310b4045896099df0d9c2d9896099a30bf4a494b758ed61dc439f85f4961f246c6574b059972251c9a1800d1921156e300855a92cb0f247eb495d9d1e11cc497c97b12f21d0439f91f4918f1b0c3608185096a33ea3f5c513084a2c1472e895e8a27258c38e8d08821b04349f5423580d232dc65d891d123e24846538c83183e08d41bdc3b702260dec4888b0f0a090dee1db869d20f23354293851303920dec48790708a272dc4463437b8d3a33542939079039241c46a4831906362dd211accbb1242307c48f8c83123a329c1bd8069196e144c3f5823512ca1e0440b892f02364ff2497ce2d048217441c08f868fd732ec4908c1f123e320c03482bd196d144e65d891f190601a465b86950a2632ec4908c1f123e320c48e8ca706f601a465b8e23046a2594335866f0f02205c70745139976248460f891d194e01a465b892f12ba144c3f5879692bb24bc65d895d12cb01a465b8cbb123e320c1bd82351242307c48e84a3194d257648e8ca700d2365c65b492f9976247c64180690d2a32da463c92f0cd23e4a34cc1c91c590dee0348cb706f632ec48f8c830d32231a1bdc95d194e248c1bd8c8292bb01a465b86ab00d2415465b48c780d232dc4909205183d0dee0348cb7216a329c492837b183d220e10391988feb04cc3508f390e9304cc0758887001a520435094df078e3ff2368c90f1e823df22b7cd6d0add1aa609986a11e19163e77787fa846320941da82308a9f37745ea8bf10736303a276c27304e235b4179822686f30f2c4b24133826628141bc800d01d652021bcc133029220947a1413386f23edc0a492450265128e41283b5128243240268231a332153c739413384620524412800d026603ac251804d09da0ed411f91991ce635b42a7c2ad044d13b6a2a8c0309da30f45f78cc10e6a322475b8c2489db32ccb518c4b17ce307454a8c8084a71fd412988f28947019c0a44379829200340758e2129010aee1da89648463381c0a440eb8e0609743548149001a04cc07586af1b2e24f415d83c9033103ae075801b0d5205244af8231102e1e044418da30b1e0de2118c25d0d52052400682130266381c0cc42138d521ac2075c6a90292388435481491efa08c4006813301d6205c1098da309da1d244b387c3122646847c242138d52052407588171efa003409982130ba2419a109c6a9046203ac0a484a3003a052440b95b300ce084a251c8171efa128a1bcc25d0d52052440b800d06f2128e74e86e5032e40421bcc817003a0a5410b83790472353c67793210a9e231c251826e81d70974354800d02660664118825d0d520524006813319a203ac27686d112b933460378f912c512576043861921a51b461e08cd08463257c12e86a9029200342d38231102e222c15b896284631b448a482310b1d23de2928b888da317544639687011a257469f46a985d23d4a052c0a5001a5164a6682e9801a0ba40b08f6912c61aa49c586d11eb1029689c921103ce029427288f71e074e4422b48ff8796393a47bd1392422079c05288d7a3f213964bd83d121be0e3e23b801283cf404c65940a5a2722b14908825d227202dc60e838f18e23c0c0588c031ae626f47c880a517ce10fc23b847503ce004c5c693170b9e1a540498c80871f3eec80c40c58d2a31ea052c855227202c4601825d242202dc60e8f0318960e3c6528bbf16fe0294657890311fe23dc4bd89790bb6224cb378013018a0b6404388d72712258c64d8f9107fa4e2c400817f1a8216c41fd891109ca140c3ec805515522a745078d5d066e51a48c148d7a41a235c0bf83f69e073bcc7d384630b663c52052d1391fd232946388ac51e06326c0528c81249a224c6b98855135e47fc62f524da2724844925c97712f247e623a845685270fe412c82929fd31844b2e8427a712397444291f8816f0c5c239941112f2176cb3788c526c60b647f483fb084e02dc0bf5211a42232d290bc25d195d400e11a850512220edc6864661a42e08d230bc3c70c2d197e76b8c8e8c2f14146a7866112c908d634a8e2f0469))) (q (q (ReplayFast.packedGroup 6 0x4b6096825d187a3edca41412d987a5abc61d806b10ee413c80c406b825a30341e48149185e30cc3a783b100d630f46158c3118523df470e8c2c8e9f0f24838412d825a05241e48c3d207e30cc6178bd7187a30ac7c38c270e9e5abc61d8a9918691d3e1ac891d0bf630c43ba825d18761bb44b2874f0cea402a4b2d0db077a30b41e68f7d18511d3e5f992cb019e272c5368636825b05241e48c3d185630cc0968876879347fc0a48c2f185630c46198c2907921d3c4b28c3b137a2f5c86886e912be30d47e091e915262fca868cc2b09be17ec740863510aa29dc4b08c3513460ff47e0930b22ed259661585fb18624b0c37691448e9f30a433a868522a22f5a1e4cc31079219d479c43c9829230bc615825d18761bb44388c2909be17ec6198e810c6a21545368c350f9e29444f888a30e4225e436095bb0aea445c3a7412d985e30c41e48c3d12ca30a47be812d18593df63928775100a2cb48ee86ed112a3df461d50ab972a56ba838c87718791f5649289070faa0dba835c20b120246b2809c5f32025419e0f283af095941569829356a02720e47b5472f90e21cbc7e7cfcf227121c661d81f5001a2db2397c72f202230f47e0933917e621c461c895f0e2e1c4c2aa8c2b18622a4c4de8bd690e3404461e8a9911c221c2808ca9910ef3e1c613472f9532309c3978fc110eb3e1c61e472f984e21dc6d78869186e21d45a6898b132630f461c8313148e1cbc3318975033a1dac3b686ab0be91cbe0068b6d1876238461b933917e6309c397886f18623f044c98c39137a2f5c80c8a9318551cbe523800d20a60aa45c6872ea00f1ba49994e8b8a0a3a2c9f1823b208d1d3e3a6874f267d3ffe7328c348d970bdc2f988391cae23d44348879110236e4706801fa9c2078c2ed86cb09560b7c00f485b90b6396a7feca47186933ce71e88791a22424c42dc969044236ba205c85b081608348dd8cf29fd330ec4c88c369faf206c2a98a969f9f0034a66490192022414484862a9f830f0c959918e9f4f3624616825d18760d640068c2f12721a843578c2b17ae3dec5f992cb25893e4e7058821115238c4331916d0e76115c34c835f1ed61e2c3fd85f327b53e1e2449483265a262c7bec25d186d135e86887a70f4a082c26b4f598f161e348064f5783ba1db27a0cbc902313c9e2fa85cb0e721eca78ad3c70c6d0dd64938374918f00944634899820222623dfc67d0f7d3bae49295c69b931dd46e440b7801a02da770c92725a9158e328856281530094054402d8d0e00b2568c00d15a13b7e0778f56969f070c5a74e9d85fa471a590c8b316411d263a48176852b007414a4e8f860a473a1e9c39b07a500f61ac803c9cd3184ca264d0d86323432400c8012a21391639b966a8c2b1414abd44398c2a10e26e3c71323b1353e38992be99fb20047e740a1801a0282130c31704c133ae30790e68c2333f4075431b99d6037a077c60f0635037e18c80ee810f037c043416f82de021a0bac175010d046608c808681b3036404340d781ae021a0bdc17b010d02ce0598086817f02fc04340b5816a021a18dc611010d03be18d80868037006c077417f803605fa090c01b0241006600c817e823b006408e411f8032047a092c0190249185e1bd90f70c2e0ec458484a29a3748d46224b71995e2bc64c98c4a90e3309c4c98c368db7264c639449b8bce146c2b440e181c221bc0d68cbd10ce52f495892251c4d03864378867197206b465e8cab100e03b464a902d190e18040708bed0d024d3ca5e86b703c6308c1cc80fd093624d456a8ad31bc21f3c7ff89b30e42319436d85e72511126e07e839910ce21bc34080ed192a180465c880700d240b4438849b0e423baa24dc71501fa4d3c0f1876b0d3e3194504849b29851b6e3b686e9241a068c8ac96c68937039ca6940e190de03b464a8cab035a32f4433902d10e24d3c578849b0db61a8c35680e118461ade48b94bc81c331dc65c8cab100e1adc07089348d6f321c6558c650a1a1804403806917962e2c5a18ad515b62b4c6f08d2d0f9e1efcab7877b09a6571c35b86348db703cc78f93d303461b6a578cc870cea579c33e8acd18c9126e4378c8710ce32e465e8807205a126c35186ad18ee3194a838a8115ba52f449a80e11846245e9598dd881c30e4c07094c2893740b40f0886f10ce03b464a8871093632f448b94bc959b038c38a84f50c9d245e1e289171d1a115a48bd3050ed6179c90692250951126e0f08c870c0232e465e880718ca14344d98a7f1502297456e94bd0db648340d18935071a245c25782eb08ad090e393810122e906b6433886f205a03b412188b5245e20c443896492cf2126c49c8ae1062611fc355854f087e53cc50685f5035a09f66048c77190e308c0498bec835b264413e81ac893751cc7d6948120d60f1c7f581e31186126c5668d1a89373304420843f09365592566d5c50dda2b344c18c0517d23b9460f4acd981630946338bef09fa143453687cf1f19230e6488c951306325a45ac8311b7521ce4de8be890833eb464a8c2318ee55145f68c87146203f433d87251cd11fa63768ee48db7078c8ab46d78dae330236acc450bf6310230dce8d12ee25ec45c846d0101158ea3991112b42195c74880fd17b50f0e959847b1599090e3c183c3061e090a23fc31308ee11d456643c38f06) (ReplayFast.packedGroup 6 0x2d9628b851b009619d45b2815502ae035c0ed82151a8a543a4bfc51712fd388e39c942099ab1cf48f04b8192a6312c5c090d085971f7416587d897032e148c18c8122ee323c5c08cd51c46416c2fd9002a0b7307460189531896103c5f39149014a01ac7aa8b8507ca400e638868f1e71388e8c18c810d2a377c5c24cd5a306320434e918917092e068c18c810a6601ac8c68e2320b6400c5c09079231633525c0c953189646348c18c810a66416c0358b85233214045c0873b2229466603785f10b5e46da5c0d3bd097e2e028c6d18322a9416e82d8e23180645dc6479183190214cc4a98c4b00d62f9c42c839b18e2033c34291a707a6261465a873b2821460e8c18c8f22ef254c8bb8c4aa30718048c18c1d2292143449180a500d63d545c28a0517ce3e3453d8f7b2c12300a8c1d29f170945de0069114a2af03640aa4f978e9a3e5a8a6c2f7229945469a391d8a29b17cc980514980d63292838d34722cd36ce03486010cfa2cd24a9cdb31962260465a800d191e254c0358f55170a215417b907108d652dc6fb85f10be61c8439d875d2cca317c640943d144e30d433e8601183a3b845f3507190aa2e146d98cb1130232d417b8e412292300c0068c8f00d2254c0358f55002607742369247095a2f9c1c683ad183a0bf483885f318be1a24789893515aa2a1c3008e27190141c68a48c03170a0bdc6d98cb110aa260465a8e410026077423684ad075a307417e838d08ae0034647806912a601ac7aa90710ede23d433a8839126a317c56a91f1150e31c4300914ca29336cc6588981196a2e1442a82f7229211ac236914b9c82004a8a4c2f7136259540ee85f1296e577c0094db39b660f245c24db3970a28145c28be7106e36cc6c58c029b6701ac6528c710292323c2fd895712a63d545c2832307ca30741e6c3b1079a26921f2c92505fa0f5471b406b970a0f9460e8db31962207403588a9196a25544ab8985189635aca0c8f4318e2300c5f382fd072229d48a4406b9b6632c48a583d3170a207442a88eb07ca30740358cb5124202946b594190be631c40b08c0318be323c17e85fb22a22f9c3428391019e42945368a771396268c701879b193545466d98cb1170a01ac65a881d22a1452e5c28db3196220741f28c1d00d632d4228914b17ce45467a194eea29736cc6588b852832300c2038d6b18e220741f28c1d119245266c48c8080d72e146d98cb1103a003464783e51ad650646c4914518e2300c9658c8100d61bb42038eff1d562f9c1c68a74a28b3dc489cc45712ed36ce6d986d891c7077447185f11e8936ce6d98b85207e445e3a090389b6721545c2904b10422e121f2c3e5196a538c88b8b85103a36ca7c5c82125260bdc873878b1f15445e1f294f09647247c5914eed8dda3bb21f2cb8510aa445c2348c4b07ca434288bce31170944564c28cb4a21b0b4400950f78e721cf400950e7904208fc3fd50df9dde0d7c3fd50d38db232c2868c98f19613c4e3f18f128e8f1d1c3a180129c1723b47df88ca87cb207486588a91c1638c4475847b0b9a0f92862c7111eb541c63ff9162a0973bbc9368ce6a07311b481c4d3b8e721cf4673ceef00260bbc476410d99ae19bc3358111021a34ea66bc90d19ae1412293c5250a4e339a477ceef11dd40fe4c08cb4a0231ab48e54fff88ca119c0094ffd861e58027f4d3c90952129c0f18f7d85ea01ca7a3c45712f906fe7a381bf00313d1e86281bf02fd15263aa86450a9253aa77dc68b0a4e19aa2ccc1dd2295135e98294b708ad0bce179930080bb01742cf859909ae56e26ffc69719a9371644d8dc4985720849514bf383ca289a584c86113892b2e4c78c26910743dc2514875876a2c22438c8171b111d3e4128dff1df6412c18c830f009a08c21e9c875184e3e1c7f48c3c80d73d1c35586af04ba30ec7be8c2b0e9e01ac5eb804d28321a545f98c2d239229dc4d18871134a309caaa83d3110645da438c06b28322fcc3a78bd71efa30ac34a8c2d239229c45758a77134609744388c3b10ea309caaa83d312b6081c5654f9999fe4ca27becffd20323df4613806b1f3235ac61b4f7d9ffe3df26b5c6a11ad53df67be8fb7186d3df661d806b13063df27fec06b209e309c7c38f7c9fd349940354fa7838a047a7ccc99118751d3e035874f1efb499461e474f8e9e30ec8088c348e9f01ac3a78c2b0d4235acb534f479ad601aa77dc31b15211d3e0358e070e9d393631c8efb02711d3e03588250e9e362461648b583c64b023a7c74f184e21d6710806a8e9f24e43578bd710ea30a43288bf307361d3c61d893b076a30349658f9901fa14d41fe8ffc90eb019c035474f8dda30bc006887480d701ac8578e4d184e22d47c3874e916b26f4035922f1c9a309c6068bd7072a30a445a8c2b0d0a01346198925029230bc2fd806b185a5474286865914f62a0cb308a0f13de28cc5f992771542033c245800e9c9b3f24035474f8e9e30f245ac8b500d524b6a5795290aae04b63c2808680d701ac726812d181a3df4613892d106e3e9a496cf7d184e01ac496918d1fd124b6035812d13fe30a47be8c27181a26f45eb8395186624940068c2f185a5474300850d0cfe196453f8a831a5a28cc496889312f210fc90f96c91e8d3df6941806a81d31cec07449658a264ebc999474f9f8230d21e4c6a12015)) (q (ReplayFast.packedGroup 6 0x32cc6258991195d031e04983d3017e10fc4b586950d420a4435586af0cea0034a3980c706e627a45158a7b0ac61c842918809060a57d47e48ddd2a8a394c870812916162db44d78b9317c21c8c37694510ef6134c8b44809801a57d44188fc90a9e2e02291c093017e1aac350825d12ee199c3318cdd25590dce06380bf0d421aac1b98c1d035a1e0c57094a1181e115c4f88c1f13223374611437386e6329404983d3060a0dcc06381ad0d5e2f943508c6f141e378404986ab2bea20c466e8523151e30021b9c0c701260f4c05f843f12d61a5435082910d561abc33a800d10120dcc5708bdb187e0e54afa8cdd135e3192404c85d17ce2a0c5198fc902510dce286809307a60c146f080c70d2a51cc05f843f12d61a8414886ab0d5e19d400681ad0f062b84a508fdf08ae39244f8837302fa44ec32c8f8d10122df45c9894f1b96361444c8ab114665144afa854e86e702fc0638783035a528422b89f10d2a1a8404986af15c20f4c21f86ab150628cc094887317b257d466e89912a8904a6aac8aa12bea2fd2063c69528e6024c1e9896b0d420a4435586af001a031c62d8c9918322f8c28683051f1a29ec54190c1146655645708c46818f1a54a39809307a625ac35082910d561abc33a800d018e0974094877511a237844a983731826305c61184df1e590dce33a86950d421abc355809307a6031c09488d10eea51cc4b58291001a0c1441a83732181254e62c8c11129e57aa468c96b052229ec2b1872113e22172094c25d28e60f4c4b58291001a31746468c6f17ca306c120894f09be0c148b481291eaa29ec1b9c9f10e42158a063c69528e6024c1e980bf087e25ac35082910d561abc33a800d0f2e031c62e8c8d18de2f9460d880f129e137c1828129145629ec7298aa10ac630043908d8b0c3602bc7aa94a5236104a66378de1218250c48e986e904824ccc60040c7801a1a5435786ab0d4225ac148809307a61e5ca398675257a1dd44a985630e4204a418280c7153a2a1c6e08b6d129e25dc5d98c5918d6224c6ad40c781260f4c00686750d2a1a8435786ab12d60a44a398797257a254c09483050ac61c843ba80bf087e28ac52d8aa92ba6363c4688b1f18aa31645ed894f0e4e03f4550921f14a60afc1b98bf7071a37e42878ffb19ca031ca1b48d19d924c7a094c7751826304460b8bd509be14344a786591472296c554853d0a864c7c09488d1217128e626f8775153a37845438f49183a50c496590071845254e3ba869528e61a84355867514f629fc54e8a5d1a5a20d46098c1109be143498f853d11a21e9241aca83146629ec04983d312d61a5435082910d5e00341828a872182253c5708be12ab231123cbd473266e329c60f817d0eea0c14b504093817e11fc23982cd12d61a5435082910d561abc0498aaf1502320442e8ca482fb56a46414093817e11dc23a801308ae25dc45788930b9e11cc23f82cd087e1aac35786a10d2a05f46418ca718e62fa46308c1f01264c7c60195f5193905f634a847f19021aac1668695017e118c23a845712ee11fc62586a10d5e25ac148843f08e6224c0be8ca517ce217460e880915060e540978a33120e5a120bec6ab08fe317a05fc6950d421aac3578675001a0c4c4a9817d059a25e441a897b2cde115c39f875305b209443ab831107f60fcc0cb817f003202fc48995f50f251d5e4b5829112f61c842b18a7b1bc231c43ab8c0319662f9c9c4896323a6326c1fe84df1d9e30423abc96b0522158c53d8de118e200346018be727264722128c3170eae4d8a0bec9530626029434a86a10d561abc33a800d222a05f44a882510abe1e5c51c8c5d18de0904291964920b528e662f8c8f18e21bb4b2490d08f2f0f4c052896b0522003451c8c8f0f2e300463791cd17c928e6965947312a223341e980a512d60a44006838d0a9e347c7aa8b85193643044e58a7b15522b942b18c030e42101c4be895b1bc6224c12087ff2b0e03c43768c58941b25441e98675001a0e3449b8b811c4255545068c71180611044648be6935f31645fb8c55239a2f6a128c2510626381c652425182fa44541e98953062602944b586950d420a4435586af001a09443cbc79710bb317c5f3924118391e5e53f8d2d14f638a46f0892316fe2efc59b8c8f18be31c45f386ed0a1a20240f88e09081221744ad42518d421abc3cb8ba907560c3c68e82511e9d05f61898cb312a6452488a831312d61a5435082910d561abc33a800d12f225ec449872108ae1d4c3ad82d305ba258c4af83fd10aa28e4638945308660d9c8ea8c4b135e05f251cc8cd0f2e28e4b248198a293157c1898ca4a22b0c4c88a8cae959f2b3c4ad511587a6254c18986ab0d5e1a8433a800d04ba38c46598ca5191e317c6388be70dda4344414893b071a47347bd8c02a1a3326c03592cca0b732648a484df25f2256a801cbe1019e31aa6a2c06b0dda4b325c0cc2317aa305c60991cd1bde2fc24a9c31322a920d67b8918e8abf4e448c744e5859a0f4c357869517be1a84634800d18f619d4690838d239a2feca0c83bd29890b3627282cd08ad13b6a2783b5047e13b21c7c38f12f501ae36c8cb11702317c0358be70abe2e12035c1271702317c5c286d9196220d44a9806b10aa17cc3558d8911ea250c133c26729211b664a986d88caf180439380fb0cad) (q (ReplayFast.packedGroup 6 0x48b44908c0f06f6592432084a28a17143433f9030891b143461f447f8f0a518a23ac90f28c60c52096c78702591096487831509de1f1a173c97712f211d47cb42d388ae0e3a059c993180902ae110826e8127182c4de869501264b9c337873d015609449a590c48157182c04992e70e7a020c6cf80ab016509965ce8e850c2902ce4de86952476450498a8771287e3c9a049c6951c36182c4de80830166024c6cf8cd5262a02ac891923a8167182c34a915e8127386c049860b137a099425f915d26f201bc3f280b284cb1a5470d80930c1626f442c8b790fca1494059ce850166244a049c69501250946305869525ce19bc39e934b2d3a13ec32541439a1a3a2a091c0832901038637f814881571c4ca4040838156020c93740bf80e64d1c3b385a90c8902ae05f91ff0156020c07088a9117e22f42af84570026023c91c40e18156020c49c80e112f60b7c09188af11be15940094123810624f48ff80ab137a0f1c7d5808f1aa90386041893d23fe050c05587210e82115c4ba88bb11620b7416c89bd076a0f1c09182d305ce300c041893d127247fc1e383b5137a3d5405287ff028602ac44980e104a231c428583d304ca11fc212426589be123462b867b0ead0946041893d127247fc13283b5137a3d5405287ff028602ac44980e12032529421284d10c8a24344888250884b51cc3d291b1153635842c242e7801a17dc7d686490c8a4c54a1f8b7485a747fc0558457116226f40a18741010624f449c83b5024651cc13283c711763d5405282d905a60b744ba8721071a1ffc44980e10dd21094a52888719660b9c9a382b907fa256c5758a9f14422aac3d28c0309a216144ea911f066d161617e8ee318224c7c60a42e78d9e26441734425815622ec16c8143001a406438c8daf0a160f4c21286c907e6148e0bf831e8a1731c46258c0307fe48a2272c713033111fe42a8d7329490c4e16f953e828702ac041873b127a11fc189808f0a36179c58b93170cd6050c5cc9484862711fc39d8d8906263384346897b173251ac69c935c862711fc6c48823010602ac1db831302a2004a189d66f038a0c4a23fc083127a1cec1e0866115cd0ede39d88b1115e237c00991eb0edd0b564c88c908157020c04980aa84a3081407741298c020932055c3b7015604a47af8c7e82530edc0558129189247fc62e83eb1836003464680831272492c1e98601106e26f423f8be50e420b52094c0831c5d02ae041893d078e020c49c80ab106e2fd48ff8bf707d62fc40068bfd24960f4c04189bd17a611fc390873b17f6180416a40ab81c247fc041893907d609441db924b001a20dc4de847f0e421cec0558fad203204a46418c431322321a094c601192a32444c88c44815751cc3ba83d3001a1e5c0558c11182e2f5460a81290cfe4e02055c77509ca020c49e838d001a11040558c5718b22f6c094824c81571dd4041893d071a148c285850d0a0e398c5d78b2713aa2a1c9098a3d145602aa291c3ff0eea020c49e838d0a46398c5ef8a8707ca264451590e12032321a291c441001a148c4a782d517c1148e1268f011a4e264480c8bec89cb2d4461f8c0f17b224945298a812482310a23fc97d29e63eaa128d24b25963f04128928d07a50fae5c6916d2a5a004a1dbc0831e1903860708313193503a60ee801281c303840068c8b025202fc5ff8083087e118c235846908da4b2c22b8c190026186c1db93170bb222f42e780e903ca41547aa8be318fa0e4412643b781c209f6235913881c303847e08c9a84a311cc4ae941112f2389c1db874108ae1cfc16c825081c303840418f38828f4e2c3278147265503860708c9b062616146508663010600344de91ff20323eaca3787210e764752094c0a5129e11fc39740e9801a322c8fe860101d231f2070c47f193502fe0418093878224f2041c0831c0e020c05f8093018f11e423d845707a2004a049c0c701264b2c041955307a602fc21f896b0d2a1a8414886ab0d5e03843b9812904fa30546098c1117e2306426f8e210a9e4874625427da59602947108ddd049a3202070c08301c2393a126c9271b49038604980832aa602fc34a86a10d5e04a46408675071a24dc07083d28253020caa986af17cd038660e92cb087e25ac148892701fa487c5158a311806283c5408edd0cb21c8428183d107d611b462583ff2345031e0419553012602fc21f86950d421aac3578d21102e1e040708e2129e604a4063827d141a1392094c781102e22a484d9061049a53ac70b40e181061e0440b8d21012602fc355825d0cce53cc71686990376031c3b68daf110a18fa063ce710be9020e04983d312d61a5435082910d561abc33a800d0106315c63d8c6917be31fc73180c728e630540948bfb072247340678c8708663954291875312be038464044338eea137c1b9cdfb244104a634a80830126031c48c947307a6398c63f86a118d2003463d86ab18ae25ac1488129190e0974219930b1906395472188551f6504a648c947307a6398c63f86750dda524cafa8e54818f1a540418fc11901020e04983d3017e25ac34a86a105221aac35780c708d23f0423c80a508ae04a412e8977112659241da893b01061ffc0cc8c710dd20dcc6018f5505fe03c4652437397b630fc5fb82ff07fe0e6c53a4129817e031c23c847b0026115c7e084691a6e) (ReplayFast.packedGroup 6 0x128c7558eff071a3a0c5ec4241930a38a44a4840712a2090414086d51a363114620895b094609ec3e18781188d09ee4c28b1b16c60dec13d4281878e09044b58281080e34841e689831d5625ac7148949080e31cc5798b3b170608d4376827b12b50f3663683cd1ad10a06507895105023d0c40e88c28503101c17f9003066e0e347274241930a283c1208ab718d6322c622828117c21e5cb248c1685033d0c4148280956f09044c28a0f156e31046368d17105243c46098f4317ba0e446b18c71040e3e7a55bc98512d6283c6f086ed0bf6260c55b90510ee61f0c25188730f2e472460f8d9f2b891f0e20385fb0dda1f0c62383cd941e0c8c58183cd18312c0e71b8a0517c51f0e71484071292256c42a8a0f1bc220a43e087c309a2081c31a8f310cea0e344a14ab792d6247411a94c1193243c46244241930a25ac7148949080e254455b8b3318de2dec6468241240e31244ad827b1f2a367ca60427b90be21840f68a3b141e252420382ff20a246b43bb879b20b209ec8729302956f26144a482ff130624743ba8a871f5a1b545798ab719212bce7d685fb18e62ade34a900a927f24fc324838d1f852346639916510e507b60f68bc711a22e8c55ac9850db123460f68bc71f6e07b45e38bc30dbf260c36cc083179d07b6507840705fe07b40618337073a2e8c4c0898d179e1e645e14617942a09ea0f6c053009e01dc03c805100ea07b4b5680690c2e2eac7148949080e0bfc36c885512b626044c7898d0dd22f3ca2f8ba3178645045d78601150e1dcc3ba8bbb177e1b7c41091171c5a4a6236cc4071c5223445d98053009e01dc03c805100ea07b4b5680690c2e2eac4a482ff156a2a1c2fb8601175e1a2c8a0864b0dd216bc4ad898f131a1b644c08ba317862f3c8a68cdb09f52ad63ba8bbb177e26044c7898d179e2e8c5e188b31855234635a8b8083db2e040f6898d178507b60f6898f174507b60f68601175e185c5d5868b0bee283c20382ff11a22ad406191410c964d1c27a82f513022f3c6bf873b1c8237dc3d992b9207224c255ac68b0bee0cdc98e8393172616a45cd48d18d1621f422d934703c626043b5873b179d07b630b8bab00d201e403b807500a6013c0288a0f1c52252420382ff150e1dcc0f6895b1302263c4c686e9179e2e8c5e187991ac60cdc10380c30972450446888671a0523465d38baf0cfa1f0c84987ff126a36fcae941ed90aa01a44a482ff150e1e545a5807900ee01d40298b03009e014451d8a0f080e263c4c0898d17462f3c5e187991ac6081c0f6909320fa372c4318ab314222bcc4cc479987260e7c5cd8b9305ee11a483346179c52252420382ff170a256c30b8bc700d226044c6945f0bf62a1c3cc8bb711a22edc03485fb150e2f0c5a5807900ee01d40298b03009e01446f0882b102a2e9c83e86831b961df48718863133e2ad23ccc069141e1e6449990fe91a3185c5e3806912920bfc7148b851302517c2fd8a870ee6101c4ad8855141e1f0c3e0820709a23cc449988d08c2f2e645d985fb1c522e14203894912b601e403b807500a6013c02882ff01062f3c4c2898317462f0c30b907d123a2a1c3ba8bb710c620a48788ab71b123d0c5cd913d1dca2eba30bcb8501062f3c4c18bc3130a2e8c5078de1103a3d0c5c9879723922e6c30b8bae9733283c5cc4b85941e1bb45d98b85178e2e6630f8149173223fc5c94b998c3e052420382ff0f2e45945cd8ba31f921fd43a7c7890e9d2e163768b819302517a593c79b22e523466f08635130217eca2f44b989ea1a7c325864f121a1ba446887c6896f12dc25c4b1f8b3a166c4ad4b0b85de0794b1f84ad241a52ca573c8d9196926be18792a481c31bfc00680e1184a26bc0a48161104a30f449c8b0b17de2b9c1098cc118f23fac34a8d8b0e6a322475b8c0a95cf00345739386961723fc0a44ae7801a038461286e9106e1bfc0a4941912721abc0068c0b04ba33040b08c3d080e045441b893917de0e4434a901c8467139c5ce864a81c308cc41280e095573f8c0434a8f876a393c0a44a45acca004a51cc781001a54e465a822101da56ba4d7ca39001a26ba51cca392b5e0884a9c4a39801a4bd2506c591199a424437249f1904205da202c40504f526be0768cb4831b1de418589ca831306240c6813c93230364325487585660684039479d988621d43ce4975a68a05840fa495d90e631cc6488c1f0fd2320a3e9cc8717da19ec3e991d286972fa46268c1f2ab2320a06dc7830696036c81687c292a717b42798572926f29147bf4927863e244a0a0c1411ab1234642a895a916f07747a2489989a21e54633828d200a224c45b94f91959220e0419049268a1fac39748758e4a3112238cf69029103ee1f9847108de004a07bc0fb01ee338a424c6851091217604383509093033c85c48359b164c6a411c601190120268b7919e828f1a8449e8713029a4eec0a390188b432a746f085a10f511f96783921e84c30c5c68082608c3b038c32742618c1a3bd4887861d02f6098437290fd002653b44244797880e38da3abc81720bd1d4e43a88828d9324a4401868d9a9632b2330c66104b21b8437285d3002519860bc8d288c7f2444322461b904e39ca2d4c11319aa41ec8668739002516168c9918e8acb128ca45447586a611d41ab44a392a2048a1bdc32312d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fac0f282f7095a58fc64f80c3029e0d7c16f920b01aa1dd41138cb119524f4c20a882119ce092c34b8529003a14e206acbeb2416318c64f80c3004a149c30f86a301aa27745c087ff0f4e3acc5844b8184da23b429c920d003a33e4327452798c6327c63a80c11abe1eac3ff92ae844f327c3ba8cb1195210544108ce70496149c15b8125044d276e17f894901c215742038a0f1e620cec0618ab7166e276c64f4a3583ca2cccb1f49db8aba038417f8949080e283c798833b01862adc59b8cbf12a2453c1c68323079e0bdc4ed8beb019e31d451a88230bd62d2e47988a51961208e17b8fff095a208c0ee914d029e0134b4d4a35953a1ffc4f888211926532c6548775150e1ea42fb860109a2502464249db81c215748a78ab705ee0d6417f8949080e283c798833b01862cdc5c38489004a0e3451d8a9d024e2bcc0f2963f074610fc7ff8a35146e51c459989db030a029c3ff883901aa429c6af8c62966f453c1c6832300d20e7c4c094fd17de0bdc8418af303ca58fc7ff8b3313e220b441091f3194641046564b338bd63efc4798fdb19a52c0e1c98c0f17e6565a579c2f720cd2ade2ae80e1281523062ae80e112a22334a5e48438f0656ba2aec0e112a2075c2ae948a8f2f1cec46087968f8f22cc13e455d81c212745708cb0893b12742ae827d242a22e40094797a562177690a80128abb075c927449d83ae2544746969086f70694a5541d7801a03847148949080e0dec42a895b0dd2075c2ee849d0f2e18043dc855d0f8d1ee67af868b11b64f12354c6a9170d12762ee81d71c52101c4a4837b10aa256c374800d12d603844a882ff06460f3c24e873b08ae22c423582ef156e23cc411838d0f72324c3008c849047129ca238f6e8f731ffc48285f710aa283c54e833701861924326884309a21ee43d28c5b18fa36cc645449d8bba075c2fb8e29080e25241bd885512b61ba400680e11476283c17f83cf1bee208c4be843f08da11a4a3886bb093a324a411cdf7104517760eb8e29080e25241bd885512b61ba4006896b01c225441488ef70e76263c68d8df70bba208e45780e9252917764b581d71ebe0a420ebce29080e25241bd885512b6038417f83cf03ae3d7c4a482ff06f6208c4c783cf01c238a4203885512b6075c00689510bba09f468d45dd92920bfc1bd882300d22a1c4c783cf01c238a4203885512b6075c3748a0f0bba2bcc49f8b031bee25f4236846909392c0e49f8069001a2544191872108ae11ac55b82ef11e61ffc5818771095649f487586750d461a7ca238073071a2ca449a8ad30f9e19343dc90c12566158c8888b278eea31f2581ce9303c6116c7aa4ab788ae11ac2d688e70eb21d7455b4af398921dd48698867188d2ade93e80731652192449fd3a101dd17764a482ff06f6208c0348a870ee617748d584568bbb0f3c17f80e106f638a4203894910aa256c0eb8976893b004c2f587670d461db48ec847d2b2e538424e833708b623cc061864d225e16c42ee4823879e0bfc0708e29080e252442a895b03ae3d7c4118ab722da24fa55bcca928b632c454388670eea327a49fcac711ff46ac00945498eb21522411c773150e0faca2e41d78dd2003445188a9115e22c446d845700261db43b381d708b64304034945b0d163bda40ec8b1231d1f1e3cb860118851f0e5c38b3f19c51e5e649898f18891aa64c78b628abb263c64243c992fa359472085eb05ea12749a3876c86f70034070840705fe0f2486988a31ebe0dec6498c85189e18041f580e11476252417f945d18422a1c2208773274a57a21bdc8a31ebe252451d800d00d2263c6228c430c022a1c3b9837b10990f2600680e103da28ec5078e291292101c17f83cf07921a64658806b191e2dfc59b8c9b0d5201a44ad8d630de21bcc10689c50aba4304358c821222e412a34cc8a304fb09f44bc43c981c2283c20383c9040e3cc434c86a999621aa41cf81e517cd1aa66588393073e30745f38469144d0f2686b897b212625ac0708a0f1292101c17f873b0e7e115ca2d88b1296e0bbc2f987550eb21d7425688ed071a1ffc19b80c307921f1c327877305222a1a1e4c00d01c228ec4a4840705fe13445a083c91962323c6408ca518be180433e923312691a6645185d1905a4a8a2b0c82d05ee0eb413a455d8d7642040f594a68793213c1bdc2771e560f5a070c08301c1090615093d7164d03861e480e106f609044a482ff0d42328c49c8837107620940498cad1f2a47cc82043c981c20dec1208e291292101c1e480831946325c63c86ed12b6215c79c8cba87930f24070c37b048200342b088250d52038449c8c790d2a1aac357874f19121cd42ae40e18482158441280e1141e101c17f860d0d4224fa2b0c37b0482003465180e1153a32b40a487750c1a1a84322856112710dee12085d1001a0dec507840705fe1a840a48c7911fe3884abe45d186f60f2612080830791128e2e88698879b208c54343c99bc2325c35086950d5e31e437684fc86f724e4140882909450a061e3900084830a0494182408503128c120898505020dec5058c4686f709046b589850502312448e8a0f1292101c17f8775150e1a841918837140a4a7c70d854f18860cdc30080c322b63112140c3c9048109ee879807b02d1090613d86b1048109ee120898518820524507840705fe) (ReplayFast.packedGroup 6 0x1ba40678c7909721a7c651864f2a8e1344777937519590576507840705fe0cdc06180ad0aba23040218cbb01c232fc06a820703da28ec7148a9d12920f64a53843f04ee07ac162829b17e62fbc8cb80cf18f205740ee8169030e453472b84b90d3e21547778ca312b632b4374937509a2193a0c3c1e303ba10fc5f98bef05ee009c1038c67009a1a2413a826f075a127c612844f029e32249c1868b030a328c131845b057106161148069171e204449a8adb15a634b467a8ba501e606146568239047a4fe433741859e3626820b4ccbf00d22e3c0138a9d0ffe27c441688391042325c651818718cd0576507833717e62fbc0678c79232e030c17b8cbf00d22e3c0138e29153a12b425583ad184a05a464b815d18ce06143ff882d1042328c0c3ccad132e372c7598cfa830b057417b8cbf040e06140a78c8882bb4534906815c830b1a2c0c2914d241a472a0c2c2f716662fbc65f8c67009a1a2413791410dd21c54906895b2546224c8fa8185194633c484987832329061665f80690f2a3724346806a82d30bdc65f89f10dfe05740a78c890e621a2c3b5415d8d3e472a0a7cbef01fa1a040348b8f004e081c633804d04de08a45d28a3114662a0456f919b126a26644089666815b157446080431976038451d8a0f1292101c17f914f05ee02b419b8ea1030a2fbc95d83d8815b15744608043197603848a782f7197e28ec191838d073e53f45f78af3087e3ffca388a3502be27c464b40438aba03848a780d5004e081c460855d01c207b451d8e291bc22524203895105fe0c8c1e7814f130232dc0f282f7053a0f14513963f087e511caf4947103d60a6c0218187193e08444168a01140e28d413690a306be07240ae89c9163e05a405681651926096c63a86f50c75096e37f916682d3079451382f7078a20b41368a3506be06a43e68b87133209ec0b4415d970e06040ae815f08b6266464987c9096213e437f94ba830f28ec07088c1196e0794513843f28e2056c1e282f72c7e157406a8207053a38a44a4840712a20bfc19183cf0a4e096c0c0818702be10ec4ad8c93056e32c43cd89f1150e28d413688ed07023ffc1af831311424f4c0e4852d0ca62f12293ca3b087e57a413b947101c2157406a8207118232dc14e82f712920bfc0568165150e324c3b98e770eea27c46588d3d109a32a4136835f056e08e42c88e4484b7010c06a8a3b01c2230465b81e5144e10fcaf4829b03d651c42ae8207053a2e1c0f68e291bc2252420382ff079e149c12d81a9039209044ad86e90ed6459c33a838125d631d2120c85f04810e06351869728c9096e0f28a2705b60f14103829d05ee2e1c1af8487146a3c2c1c089f104b6265c0ab8f19150e1a8c7d6404381aa28ec07088c1196e0794513843f2bd20a6c0f594710aba081c14e802703da252420382ff079e030c0c280a70086327c29382db0c2e0e049a84617993e2e1c6f08f1f27a619d4351869718ea03046428ed50bf21bd49018a868a4f03841e2855d01aa081c4608cb7053a0bdc5c381ed1c522a744a4840705fe482c136824b18c61ffc4f88ca91926265c0b185271d6609044ad4043814e061406181e5144e0f1417b882d008628d41af826c8a5317ac982414f8aba03844a8814f29790a76a8f94cb075a08fc125427b9b9632a47c78cb0829f03844c08beb053a053c4a88323079e14a4610839104f514a61d6882284f726040708beb141e101c17f8337019e465c68c8b87053a053c06a802703da28ec7148949296230847ce84512bd207ac14d852912b609ec4e286f91406267c35d82110eee2a1a13dce29080e252417f81ed01c203540a7829d1302283c5f58d19232e0cdc0678c75296228ec6108f9d08a257a40f5829b0a52256c37480c30b261bc4649861713ea285413d46178c1a2e1c0138a03133e08442588795269114a617b8b87040e2154951914d009a09bc8fa81a90482217c64f90cf1961090601389a9138a09044fb899f150e181c0b4429d93021ffc06a80270aba03840f68a3b153a252420382ff170e27c4649882d1072208464f8c63299632a4106820b1b961dd45438eb32102416430b414f81c238a44a484070b6e053c4c0829d12b614a44f88c928a5303845c380d5004e07b451d8949080e0bfc37986f10a4e0f64a53829b20b9149e0708b8701aa15744a482ff0d7605944168821193e532c654820d2bf50a762f58981011e21540708cb111b2089e17b88f0829f260407085eb05ee2d2a06ac55d01c2283c4a4840712a20bfc19183cf1e620cec1c680c3156e453c59b8cbf01aa053c5f58391019e308463a82f7105a208c7df8fdb0bd621f422d934729c1053e2ae80e1229e079406a82ff1292101c5078f310676030c55b8b37197e00941c681ed14760bdc4168a27146a10fc7ff95e928e252c40c280a70086053c6858cb0808709dc0f28a27170e38a46f081a903920714b0993d318c619d4351869718ea32142fc8a870f5e1dcc0f98227133e1dec6548cb11142010a113c9f5138a05a414e86ed12b503562ae80e105fe25242038a0f1e620cec0618ab7166e32fc5c3914f004a0e340f68a3b1bc22a7419183cf193e276ca588c211f3a0e440c280a717d60bdc0f284ad238603540d481c9038a584c9e986750d461a5c63a80c1190a17e476a8a87235a1bb43bb904c81ab)) (q (ReplayFast.packedGroup 6 0x1e403b807500a602640278051122e277434f892d2d5a20249f9907d1b22200c3ba8ad515ba2a746cc813d01860d4c10382150f5203bc791480980a2014c03a807700f2013c49696ad122e2ebc42180d5012e02640798809027641f46cc8add1b2124b61d3883312592026079869f061e0e9c04b8099047e36ac4138b2524f62f3c7ac880922b62eca4eecb931086035404b807900ee01d40298099009e01445d389dd1b564fcc0e280f32632047c09d900d1b3254a456e96ad13d7204449a49dd974e210c06a809700f201dc03a80530132013c028907d1016574c5308a5d13de2b6c09e8d91018654a45db49179086035404b807900ee01d40298099009e0274028868b0c16335448b87391c461ecc3368efb174e140c079907d101615144f5813a908719d44218b930d0e1a243408bab174e2ebc9c18cd51c46245e00993ef08f23ffc5e789891745210e1878143175e19e45d587999092210a0a1c3a7028503561c6879917360e4c1cc8397172e2e4c5d181e5122e0bdc5f980d5279210b45e583cf13b717c4875846d08ae004c3b685b32bbd245e5e1898d0aba2f2c2168f0519de3f1452747998f322e4c1cf83a1172e2e8c13d807900ee01d4029804f00a209045e789171a0509ee87a87cd04f5272645581a6935320b471e47cd85ee1f34216821f1d6a36bc0f18db920ed265e409880d100e2e9c5db8bbb12930c6c7eb4799871a22645cb839d174607944608bc305ee2fccb1f87991ffe2f3c2f589811796344443f90bb216e1db244cc4f91746079444c8bc31183261c8348bce913313e45d18d9521ea10b413d488389f22e8c6ec8bcf130e26045e186bf179521266e1821501dd210e0728dc3043e4fa231fc0df09ce18fa30dc07900ee01d4029804f00a234449c7807310ea2f2c5cf82f12552230413a8e870c3608a45548833179e41f47d096ac90471c84b0947f5862e4e123e6c30f085a51fa3cdc4f917451be689b8d028d1b1a345e546f19cca340a36ccba30d1b2a6468145c5975e1714491850d13e62962329cbaf0cee171230bc4e70c89159e3438713175515862ae8bc3131226045d18bcb0e2621e4799455d931a264c29acbcb0cce2e8a293c98b0db113e64c78bcb13261afc5e144b981fa04ea171c2e3037d127e4338789114221321e7c981179d0b164c180148573020c4c58014853b0aa46d7409b8136026422084928423264c5d1842d042109ee5e7825b93022f2a120c987178508464c68bca8413025c04e81eb8a8a061e6df8934830b1a0c33e9383175505a664a8b23190d057632684d12661053e18a806082971e2485640e183ba1d8c8f640d5877658fa056c3b913ad029e1788072810301cc9a38a48802b47fc0408d1f0102592461288312cf22fbc00a89390d2a322407e8f9b014e330463c8c67071a0f041e38c0b18a60bf42078534814f20c47e34081802a31e439a8081104a029c1c683c1079624e41e383b518162fbc34a8c53184a0bf46448ff523a1029e7278081994600546338cad029220143ba8f670102322434a8f39197632d449e801518f2319c1e083cb076a302c5f788491526215c6604081802a05247b38c97194632b43ba8c67100a1cd463c86770a1a248c053825d140a20dc7bd8cc112ea2fbc0268c0b0dda02048e98ee714da081c6b0814b04e1029e656892318ce005463c867702923d9c64b8ca3197632d40538cc11a624ce44de8c3d18162fbc82480cf0865029e37688572599005600a8f3b196a220c3508c67127a24e41e08831104a302c6518093195a3e543ba8c8923e61434040c3cb076a2fbc2b38c24802b020465180a7002a32d2053c6ff014e210c65a40a7842e088476f4081a9be183437f86a10f2a1fd489794771f72442cad980811912226442a919d15a1010e22d887d2b79009e2ae80e1229e1574460804319760bdc05680e1197e03540f68a3b12920bfc1918027071a0e7ca7e8bef15e63ffc21f8a352bd251c44f881eb0536325c0b28168804f1574460804319760bdc0708cbf01aa081c5078e29153a252420382ff066e030c0c38c67014e328c416802717de0134067826f0ac231e4612814f22b6325c0ae94790c9203f430080ef141208e4656415d905a0bdc9a3871510fa33c495191331f7e424c8c3414f8aba010c0538ca3141e101c17f8337004e2fbc0678c79118232ec06a820712922a7471480e1197e061c0268561184a20b417b826f0452319c034868b191203f45d28a3315be398468a40278aba23040218cbb014e328c416840712922a7471480d5040e038465f8a0f05fe0cdc0c38c6701860bdc056802703da28ec6f081e5078a2fcc51a826d087e0d7caf481c503d60a6c0a982110cea1a8c34b8a0718f20a443d789c8814f1574021840712922a7471480d5040e038465f88c11976283c17f8337030e319c0ae80a701860bdc056806903da0834105881102d2053c5f781e5078a2fcc51a826d087e0d7c7ff8229038a30940a9836b0cea33da0a7c2ff129207b4070855d01aa010c4608cbb015a082c5078407066e0574053820d02d22a747148207197e061c633881105ee01a45c78027024e033c344804d18f224d413a826f15a60eb41148cf5184a2e941b5814f01f21134644938304821a2c0c2895b03ba1cf4104418781860bdc8a688391cae2154851895b17de) (ReplayFast.packedGroup 6 0x13c028880b126a2b6c52e86530f2e340a04ec82d005e027c5d18989131e2f3c5e5887923f644cc8298f9304360922017c02f17560274a2f8bcf0b4a2e9c13d8bb70aba2f0c341813b01aa01e403b807500a6013c02882d3173e090417b86671b7a2f2c5cb91cd172607941e28bf32c8243ac599911a813b16945d3802f175609ec5db8989130214d2017c13b041215745e1802f179e26242b08ba305ee38f2017c2090aba2f0c2d28ba7005e202c5dd88a9272900be10485a5174e035404b809d037219f401781ea837308242ae8bc3013e2ebc9c1868b03ae06e43898bca841301e403b807500a6013c0288209178626344c98bcb0de22e8a104c5a5174e0144029807500ee01e402796ad1022027c5cd80d50b722f2c4c08bcf28be0b4c4a38b9f060a08246d98baf0d16075a104c7730eea426c5dd41d793022f3c1698b9f131e2e8c49f85a5174e027c5cd80d50e7635fc8d4866b01e6140c0dc871100c22e5c0eb820914561a2473c85dd172506e60dc86488b730144029807500ee01e4027939b1a050f262f88da0874f17ac7ed8766827716945d3805100a601d403b8079009e192c41696ad04f62eac2dc907d0eea24a40bb8bb30ffe027c5cd80d502762f2c4c78981128e2e8c5e782f705a62e7c1828db3175e1cec3cb868b076e0f24a1391e50f72239487d92cf260a507209dc5a5174e0144029807500ee01e4027864b105a5ab413d8bab02762f3c4c4825b84b62e8a13dc68304f504ee03a807700a201e402780530b7241f4325882d2d5a1dd4494817717661ffc2d28ba7013e2e6c06a91910d7e49241698d65172e2e7c9658ba3074e253c1ff91f1175e026c5d593830d1604ea325c5b90b4a24a45e1855d107916e64108bc3130e2f3c56385b88c7f17ac009461b8e2246022eec43f17e62e8c2248441179e0b4c5cf402f8a0614340178bba8b73264c5d191930bb9169603c807700ea014c0278051070a2f3c2cc8bc313262e8c2d28e8d1a0516965e7827d242a01e403b807500a6013c02880131172340a2ccc385179e01e403b807500a6013c028856704832e8c4c782411795159e41c85f31ed6115c72b914d05ee22bc00981dd0b3248343b642d3a28a3dc445782d2897333fc874423385ee08ca1e7c83304460d3c4878d7106290e9e33e83ce838f012c1e281e51e3e4aac0e381c520e20bc49234385931226044c38ba317962f0c1bfd14d0d9621fc688424191c2340a119c3c5241505be0b780728423027c5cd80d5012e026425c41ed878a45e204fc09f174626244c98bcf055e2f0a09dc2ff149a292c51081ed066e2f2c0619512813f0e1409d8211172e035404b8099074e2e4c04f8233126a2b746cc813d0186033c5d58cff09ea1a7c325423380ea01dc0288079009e014c09d83a7013e252483e8833075a265c1198bc305ee38f48a6837f1edd027e1c28241175e04ec1d680d5174e01341e78bbb047e027ca1c85031786265c10443a7870a09045d7813b01aa0e9c5d383cf1776027c40d85030aa60824579899717850f3e06a880b0a1a08221d3c1e5075a1ab44198f1f00963e8c700810f12a601cc0d081a32752004c2f390370ed10e161208baf027619d434086790cfa2e4c5d58ba7159a33fc4198e0104c509061208bcb00060f3a1bfc13b08d23ffc5e78987178620b417b8fbf10ce2efa120c07500ee014403c804f00a61be409d42338276265c4058bc3174e21e48a6413b84222e5c06a807900ee01d4029804f00a25ab409d8317173e08cc120893515aa009c346425b9cca2efa120c81110062e9c18d8bba8467084448880df046619d4120837f1e3e2e9c33e8683175e16a45d542418422244406f82330cea0c64120825b175d08ce33a8b930d0e1a245d58ba709ce2de4119425b875a044c66c9425219a411a120c67501be24441d68211172e1a0433c867d17262eac5d381e515e6012c273863f1f462f0c5bc93470e22186cb23413b875a04ec120825b17860e145d78681172607944604385a6d20e141c18bc91726046c11d90470d0e4f445d5425b8cea0eb45798b930d0e1a243408bab174e2ebc41c85f312fe3d041c24241827611a47ff8bcf130e2f0c2f589811796090439c85db175e395c33e8ba6848319d498287670ace2e4a09dc05100a601d403b8079009e5ab406a813b126a36444cb881117762f0c5d3823f152e4dec7ff413b80a2014c03a807700f2013cb5683a7179e08445cb80d5012e026456a8adb15a62b7452e87cf1b32090422e8fff173e009c5e5825b17762cc4079813b1726044c0f28baf233e2ecc3818733167a1db4afc85cf0b963b0212dc211172e11745cf802717960eb403487cb10061dd482889870bee2f0c17b825b10fe36e46888ff084b73ffc2f582f708ce4534478938d174e574c6a4827b0cd61a2c5d5424195ba366412d8211172e0354120809701322bcc5c9813d019e37f45d543a7a6de3762108c3a71132084227cc51b1e9e19ac10a850484f7035404b809d09be20442d289348423202418783a704222edc1118f4f0b7208ec44142119726210c06a809701320844079813b1b322b7449a84f9101a2e8c13d8bc284232e4c421830f074e035404b807900ee01d40298099009e01449f9907d1b222b746cc813d01860d441088bc304f61e6a404cb9310860c3c1d380d5012e))) (q (q (ReplayFast.packedGroup 6 0x88c5ab898f2392009c5b18b5316be4a8c17b8463046622bc92391f484cf07a44018b7710162d9c4038b8301362e3c0bb89230ca200e401d887912be3e943b9826716d619e48b08a7f1a5a1f84449897720e625e4476916d0b9a4432133d0ed0442397204dc1e916fe099c5c388071016200c5c18b6716ee260404d8b8a84cf00ec01c81eb16e6180449180370e4a197453f8d2d16fe05dc13387e10eea09ec1c28b7684cf07ac5bf81e902ee19443e58893112a2e0c1688b77100a2d9c35585f3140a39444a1826711e50b463c181ad2a9223ac2f58b41109509ee01d803903d62dcc3008923006e1c9432e8a83146605dc483877516ee260c4c28b8316c643c45ad8a4306dd07a60f58b730c0205dc49187cb007200d401b803b04f62e1c0f4865d14fe297469689a10fba1f7c5bb877311262dfc0d687c109a2020c5c78895170623ac2ef85f30a822d9a13dc1eb16e618040bb89230ca20b445b5867922c2526453d87751bc22dfc5bb827b070b2aec5c5427b8cf226343768b8304f63b52168c2d1171e26044c38b8b17061c4c0518b7e85a307ac5b9860112461f2c01c82d117162d24389838517061afc1578dfd10f247ec0518b5b198e2d8c5af8fcf1eaa484a1c2c2d11716264c184cb631cca2dfa168c929131a1aa45c182d10ace2d9a168c98d170607ac5b9860102ee00d401b803b0cfa26cca4c8a7f0eea29745bf8b770a8609ee268911284b711ac93e421193022e2a0f5c1eb170e00345c782111716261c4c48b831a1e2d8a120c987170508460f58b87001a26045c741eb82ee1f2c0f5420982921a84238420393162d8a0f5cdbb029107a639281d7810600520bbc1d702ee20c45c341d782ee2e1c3ff89230f9600e401b803b16ee26845578a81106e2e0c41d8b6703722dac04186a1171e260c5c5847116e61804392865c8373194433b916082ef1ffc49186510f9600e401b803b125205dc5b9860103d219d433e86790d022d9c5b58b5303722ddc4d08aaf150219743908725171e075c5c1899316c607941e281c720e20bc474341b9837207a63e5892902ee2dcc30087ff124600e401a8037007644ec7888a7f0eea29746968b770fbe20b44198b8316ce234c2a241d78be6371c98286a9171506e633e883316cd061648687870f0a26420b5c81f1c8e0b44718413b982619e460a40d58e5e2db44a78c94813f545462b868318d10276147828702ea05ac2c08072813321a404f80d5013202744b040d590d2258445088690f12212c6a08d10813f097464f882d1575026612e886918c6258404f82f70131027e68885ab1dad0266017825d083a30e44668d111a1e025c4a78e6518ea17ec4348d67180e0bfc2c983fd1952201426f8775167e2e1c04c88f1197e532c44990511396242c5548a9b148237143ec87db0f52141c0f4820d20b2284c22983d8813b344443485ef1072458a04dc7831f4902662178d11083a21a445194b71a82080a03cc839254501de4c589890bf2187c33d80fd072a1d9491189d914f62a0c4ce890305fa0c1c1848f871bc22a145198af70c6a39241b88973007201e403b809702c2301c35f8cb6812f324412e8c9280ef00e436085c100ed01e64c4848912d632f4a40963b02c2506464a8cab0d82226c03bc595096a298a03aceb9190d014e139827504724db2028c051130a2f646218c41188a346c7724051982a2f546098c17019e19ec3928eec809f1bd48214023805e008c8958048805f01d403b805100f2013c029802f178e025c5e5825d1786149c36c4097805e2f1c55a86df17463edc5e1402f80a2014c03a807700f2013c04e96ad005e20345e188110b322e9a017c02f01362f0c4c38993179e2e8c04b8463125d025e0dc813b174e026c5e18993174626345e58987179e00bc0eb809717260f140f2809909520fa42f3835e812f027c5cd8b9f060a026c5e1898728be06145d585fb179e26345e5800d13262e8c04e80d500d21a1c04b8935172e2b546848f052181026684b8719149d025e0c28bab01aa025c04c8687019e385449a41d781362f0c0dc898d17960144029807500ee01e4027806f0e2e25a45a68d02837306145d5813b174e026c5e18993174626345e5809f173603541fe8d11085a17b438b8b97212e2e4c3438e371a6624d20c2c09b178626345e5899304b504ee04d8bc313262e8c4c68bcb00a2014c03a807700f2013c04e96ad04f61bc45d5409b80a2014c03a807700f2013c04e96ad005e08a404f8b9b01aa01a409d8ba3131e2f2c2cc8ba704f62eac9dd91fb07fa2e7c49b809a827704ec5e7802f030a0b6c85f418582762f3c2b38ba700a2014c03a807700f2013c04e96ad005e08a47188bf31c4e41f499287750b8904ee028805300ea01dc03c804f013a5ab44c0838517962e9c6fe827b1755027604e855d1785027604e882d005e0bdc0dc8bcf0276390495191f508da207209dc1b9179e159c5d3813b175624fc41682f71c7a00bc114809f17360354034887d008606149a38b930f722ebc10880fd13ce33d45d283712cae2e5a0dcc13b175620b417b8e3d0ac1061609d8bab0d1206140218b92827720b430f809d05ee38f409d8981070a2f2c43c8d1110b504ee04e82f7105a00bc5e7813b177608f445491170c7e23ca09dc09d179e159c5d3868301aa01e403b807500a6) (ReplayFast.packedGroup 6 0x270a238c02f13810f3e0178ce481431bfc05043c9870e3e9c1c143c3931232d21dec8a325660f0c7a34379a68e4502184d58918710be641c8568843b209c3c4821c8137079434d809b239507660ec811102a5061e7b68186857724540a94267aa62320a120cc910dda31ca108cc8725fa31da0f4c01d268104e639d876a813717cc9828b0b21ed00de0f29010806b04e45c38035171600dc5b1809b16f626045c787c716fd061e6fb8012806b00d4184803782722e1c01b848901362dec4c48993171e2e0c1698f9280771a8ca9b871327762ed432281b720ae10da01bc1e9171e04e41088b86806b04e45c38037171e0f3c5b58139170e00ec5a98687006e2e3c04d8b7b130e26045c18b8b10420bdc1bf8b67009a39d45ad839903722ddc4088187006906e617b882119e500ee01b8b8f02722e1c04d8b7b130e26044c48b8317162d8c17b96411a2221fc1e4403582722e1c3418035007606e2101ceef27b107a609c8989170d00de01b8b6f01362dec6ab8b7e821b147c4138cd719d100e6413851f0d36043201bc00d16e62dac09c8b8700d2194433c916114f637841018b5b006e0e641cb839316a62d8c5ab810916ce00e476a86e90dda0d9c5c5403981362dec26884df1bca2dda01bc65102722e1c034867922c22a0c519809b16f600e401b837103d210fc781420382722e1c1018b630423264c1578b828407026c5bd84690b0907a63288139170e01a433c9161150628cc01c803706e210fc4bd41b99022435209cc13916ce026c0338b7a827306e40418b8f03d22dbc101867f0271080e0dc8083171e084409ccb530272413c101421181062e3c09c81e916de049c10887210e4a2dcc37f860d26ee090488286e0842308445ab82418272026c5bd86a124a5084601d81e916de04e404d8b7b007234145ad86a1057506e609c809b16f635ac5c1413983d22dbc01a803b16d619dc09c8b5304222ddc26f8083171e247c0dc8a7f14ba150c4078a051705084609c900f16a504e604d8b7b02720e346908139071a14cc093804d03d2026c5bd8b7704222d5c1cd839116c62d6c412823f0add08465b584df02720e340f48b6f0cee17e404d8b7b006a00ec120413983d22dbc5b586770bf2026c5bd8035006e00ec1088b6302722ddc26f8e4d019e2d5c1de82419d562e0c407854314b629643e7913b1f1a23e42d08b5a82732dac0f48b6f01362dec40b81391b162d5a108c533024e01340f48b6f16d619dc04d8b7b091208445bb881702722d5ca0c82f8827317e404d8b7b006a00dc06781391c9a27a44f384d1141e1f3c70b913b040e23f4701421183d22dbc5b586770bf2026c5bd8035006e00ec26f8e4d019e2d5ca0c8b83101e020c2a18b8f14b2247c3e781b883d309041088b5301362dec85a8b6703d22ddc01c8035006e381c4128e970ea62d5c70d8b5b0a9e2dac17e868509be033c75488fb1c99090604d8e2116f5084604d8b7b0d3a0de20f4c09b10e22dea04dc211013624740f4409b8422026c5b7824104ce2ddc4028e5916cd099e04d8b6f042209043ff8e1b16d600e401a8037127624e41c686750d3a2d4cb2495f516b62d5c17e962c8483026c5b7821104821dd49178b76848311c4b0d824116ee2ac45198aaf14be084404d8b6f096a25041338b66896b0e341da8af884cf026c5b78211006a00ec1334471ac3609045bb8aaf14be026c5b78211006a00ec5ab8e5907822d9c133ce25127a2dac33a90d48483084412095f516ad09065588a330422090457c838d1a3d0906b248211970e08445c7826704821aa45c588e116fd09061088b8f04ce026c5b7824116fd09ee3a695088483228c120426784222e3c04d8b6f1706264c5b18e2701362dbc6b292b116fd09069588d6512f10846120826716b609ec5a9839908e22ddc416821108e301a401c803b100626845588a33096909ee1338b5b04f611c43ff880304232ddc5bf8abb042111c601c803708e228bc9798b5f096a0e341c9839716ae2d8c279c4171b5112d601b803900d226045d28b8b0d7e2d5a238c069007200ec69689a10fbe2dfc5bb889329ad09ee04d8b6f0d2e099c0348039006a00ec2ef85f316ce202c2388a5d1a5a09ec2a2854113421a0c2688b7f16ee2dac84a934688e32d6c01c8037145e4bcc5af898123f62e2a13dc80b013600d401d8a5d0a8a150434184d116d64e0c322426781362dbc133827b07d30e14282427b84f6026c5b782670e724f8a13dc09b16de099c34b8cd504f6004a1e7c98916c50e161d98d0c84f7261c4c48b8316c63ffc177906684cf2d4c1338b5700d200e401d8987130226245c18b8b16c60dfc5b3880b1cc22b6c69689a116fe44dc5bb4267930e26044c48b8317161f345b141eb84460ee417b882d0aae09d4136817722b256d41e7852d009a05144d54177877220b411182f704ea155c9e4842b10f633c43e4878527be13cc06b804c813705dc04d81e981062e3a0bbc1e9170e200c5bb8807170605dc4338b7e82ef099c5c581e910062ddc4058b67100e2e0c04d8b8f03d62dcc0bb892304f62dac71990ed09ea33fc3b9822304422d5c1c28601227619d45bc8262870b07ac5b982671716251c04d8b8f0c02248c01c803b14f629fc54380271a5a0bf45af87e116b6224c4d6427b8ca219e48b086ed14f6378476a84d10f92)) (q (ReplayFast.packedGroup 6 0x17ec6288c6517da1a146608921014250bc328850d0e4a1f4c03b4281810605a44ba8c770142328465581490eea019c2fd916a82d33cec0b442618c7e13720b4c08325065202050cfc902d23f2409180a11f92020c6608261087e557c21e86d684c3028477f8bed2832302463b8fc918a20a04643826102c20f4c1ff88c92c92308a130c0a11dfe50641408c870106330448f96491081028665980831f92028436b8cab19820a04643891f215e31941688c7712ea052433b806704c20212168cfc902d102867e480a102d3282c09140a19966020c6608fc90142557c0fa90af050232acaf08c87123e319463b81490cee019c0b48261933a520457b882905a2224ca2040a1814219d479b40a18502020c0508cc1215e32acaf08fc902d229eca408de1163220a45058ba90df25642050c14929be028430684ef04c252543e6406380c636ea140cf730d2a020c14094808c1f140c53341bf81da42aa0cbc197037d0c1e06480d1060d178e15f8aa906ba26822eec46d248d16fe56a8ad31b9633d432544ed87761d1226ec4dd08e1139e1058334863714847d8408b885a022c4b341bd875a0c6c11f8f88828b1c4c0d082b700e64cac2d68767037a16c4322860f01de05149ff83671d0905163b381bd034201cc84b80e5028a10dc5c8924b1aa64052245cc3f1312319a207c8a312f10ec6486864885c7224c53342d581de1922156c249266a229c42640c580960ecc06280731e7e139c15682372bf2455a156c271055a09ca062c4f10bc615ca04bc8f10bd617c445b8012812b0ec42df845d05c62c72049d0c90461019e04b8825012631140628c6b06e2322c041893b127259e40338695002a37bc1da8be118b231ec5fe8c1709be474c17e8094812f24a416a809712a203146358371191a122c04189390d561a5400a840f18b1122e646848b05aa03146358371191626f449e8be1076a0f045fe8a93191d122e41d8c5912520b5404b8951018a31ac1b880830d2a0054207cc7b112a1772049c2d501261ba432f42d5881e0b546468825018a020c00a8c9518d60dc4a0c8a0517fa2f8424586950d5631ec02684ed134a305c54a8c448917020c00a848b19290b560418015192a260c64882d518f61a54245d00b28250b560418015192a0b5462c8feb28250b560628c6b0106005464a837125b6322a142d23b119e3d6a062c083002a1a8449e8939078e20dc4968c4481270dc464580c518d60b545fe89ff1f7631645f0848b192219ec4128c8d01061a840498015127a31ec44a83c7076a4c7c60b941b050919ee0628dbb18d5122e0628f3b18d50b5606296bd18d5031606289bd17c1031616a8bfd0782122c64a893b1f5e24f405780c489170b545fe848b1ef63242245c951119a103e04188c285ab0b54342867b125e31620ebc98503ad0b5606783711916122c62c8f3d14ee268c4a08c4507360b5464a8c8f1a62291c1e983fd1d750b56207883705a925061b88c8b019e122c62c8f3d14e6348c7db8c91126e32542078f49104a323249bca99191d122e41d8de3188a24dc5368a7719ea27bc4d18e5918f6122c7b28c1689170e6c067800f1542122c71b4937a39224be72c8c7a881f29dc4d1892f1f6e31142078e37253e305a497c9511bc6048a496c98b19210dc604180151f923114494892d06e23252496c083002a3f24a0949239e96128c94c437786220dda291c00d15fa0fcc5a785228ba73d2c94c84632d16174c2eb8b20886b068c21a8350922f150c6db822e9207024445f8fee91f3409427b806091a721fc4b448cfa25a3562463c5d726992306047808d0a56007412448af83924b7a1e4c319079109462d7915d04a12266305912491070efca164871810e1922424c9111091216e07283bf044611d2421c84301dd1f0e27b87c281570ac40554843847235b223cc47914f920765898eef25ca004a406c82b21d920264af89610e3634423efc79110a11f463458c868f9b05ec50640d78f0a1e1c06b47c390f61f223dfc21501591ee65f1868118f91ea6938825887cf0f9c658479b8b2205ec3724753861254f44e5474d922a19b237dcad30f9e2b6c6968eeb0cb11be6268954c8de3394c63f4449964e31fa1b8c98b012d0c1e2ab847080ef0e5407e844912961c948cf922314f62a0c4ce89851316241c1838a9d1bc228cc57b80771c920dc44b986eb0dde1f44378820f18c2097463246f1993a0974650420f89be357c3d282a1041d177659585dd19151b7e9c784a6805f00bc3e1405d805e447201ac035005e017207bc035005e03da36cc035005e231a264c02f09911b2e01a802f119d1036017803508191aa601a802f1e351a7601780350f7d02a601a802f01511a3601a802f2401083e017820e86eb00d401783748ca700bc01a90888c9700bca284103805e040a31fc0351d6117be017907e8bbb00bc6ad45c5806a405a2e1c02f006a51a22e0c02f0df516e6017803514a9165e01780350b2d16ae01a802f20b1169601a90a68b3300d48404595806a00bc2e14585805e475a2c0c0352109114e01a802f08a515be017803520b9002e01a800a8ad300d44cd4561806a00bc837455d806a267a2abc0351331153e01a802f19bd150e01a802f13a114d6017803513990d0e01a802f068501fe01a802f00fd017e017805e8a4f00bc4e244b5805e) (q (ReplayFast.packedGroup 6 0x306a1bec2e518422b84607837d18360c644c98c1e8633208418c437d97aa0b94610869f0d162b849da8c151822003460b837d18462d24698886f12ca30349658c19129e0e3e3ba8db286fb0b946108ae106e7263c60743718eea2684165891686c30b94a158c2086331e2449142e989aa1e92172c2e500ea020c3508f3912a25afa172cc1305a300c403a42c792b6453c0068ef6858b08b4222836a857b2bfc29342b98bd617c4b2a93c91b2a06ec0f1835f0a290a0617b8be1073e400c63585f318b21a0c2f585f11a223d7479986e90ec612ac7ff8c1705720bf41408ad485730e7c49a8e61102232340dc8c8a850331646358de1141e3cf47018c8b040e20b472d42718d2609c209cc69703ca04e2138c51f103e3afc21c8505023219ba045c223237e52bc93387c50b620c54a6984e909de4a2c25f804d24d23fdc13a808b17120bdcaf788b31c4252f212ec0d727bd094e45d8f96848311ac2368013092e4834aef423585ea3d12118c9a31ac5089e2f9869f296e115c8a8876f05ea07748a542138442082634f9347097103160628481002508061e28fec83af0e942f885eb1ffe3fa20d6cdb9086202520b0d17b1b5d04cea9288930266051e43f85f1044d04cea928d11012b0bdcb204093905a0bdc56092a280a3075c02886a1010600544a88f391e2d014604180152d4600c60418015130a01446258051012a01ac0418015130600c430f8df3026608244d289bd180a0904026895d01261b3a04ac051010600544c28fc918950146028883100a2051c0d6861f0062025403386ed0f06020c00a898512721f0433a86af0d2a1344a188a6d0f9e020c00a8fc92c921e720a3c61f0062014404a80670dda020c00a8985102e365c357869502c23f2498d8bf517b23c3c0a3416181060054a0c883480cb0d849214051810600544c2803112a2187c10482010f121d3c41296791c9e388449c931b17ea1a54450908b04a6058428186650ebe4f6c0328050840308240418015130a00c44a8861f12ea052403385fb0dda084c1da83cb078e53046078bf5187e311c1008cd11891084e1048083002a261401889510426269441b8c3f188e31244a192db0d2a48aa109c083002a260c0188c61193a1ef496d8e1d2b8908260418015130600c44a883c11ef6381c49e8c61193a1ef434a92db07b908065ec8685187d073e00987392909043e0ed810f02ad06fe00985eb0e7254ba0bac01b122905860418d89253e3e6a0a3cc431dca303a018c031010600547f5931a8247020c16240ed94a245fa075cf711eda3e5c1c740b192a21592052cbf7019e2f6a04ac1490f02058407681bf2a161d5a049c641012501d604a82b9014a01d412e8c05015f4ce465740a5814a0f4c04a807523fe020c00a825d01621e543088371057208d46308b0f10e60e6c59d83ff05fe110c4a68c7311a202bc2fd80cf0d0a287451291a51b26369c6fc950507ae18e40b181650d7207cc26989730ad2002c163854f11361dfa058c095010600544c58095014a0f4c1ff82ff00ea47fc4de825d193a21cc630839b242e406463984df1526474470f8c82815f31cc46885fb07a9029604a80750106005412e8d311b01025603a91ff015e34c40528c4b05d2107404a40a59a6202c460e96231a6202c46018ac5028e34c40918083002a248417480671ae621540758c5f04ba02943ff880f12760f1c62640eb81060ba40338ac5137a005462380eb1caa38ba052c0a523663d547108c4a824705d462040eb988e2f8c77986e91dc902be03a91ff01d602bc333906300e902be54c81231b36362c86d80af1901048e4de901915320f4c0918c7082eb2a646384123953226f45f38a9918be020c10980670bf61e5454c8015129a137c34283c71c4224f47aa86951f2a300c067837281d726f45ec81230c2208240758f53188e44c46208bf50e9e2a4a091c1232672312a091c9bd187e01340918c4a82d329b450e906c82472fd45ec8083002a0f4c4a68a471f0a40642aa86d51882311c0678685152608c4624891d086501d603a803100ea3fac09140a182ea0fd203bc4e10dd63b5203ac0a100ee020c03a86af040102865028077996605a463b808300ee019c2fd8075014250bc6328975194233045a18bed009a1a1415e8c09019e18e45368a7314ee358469189b50462540c65582812cfa1dd4402843306020c0c103820d06560c9c61d827104523e844d087db1972141c44e89a50ad21aa46288a1b039e112c172849284e30ed413887f5106e048a118ca91063208c215eccb300ea0c3c548808300ee019c6608c6502d231dc5f68685195601d40508ca1100a0eaca1785fb0eea168453d8085057a321a03bc169151e01d603a8825087a0b4433a8c23014205a463b942f0106330434a8077192a04cc0b08e690f120f4c489837d1c4231421bec30517da321c07e9533124231dca178c65072a2ef49118a2b14621c846f08a812d6256447c685012cea0c5203bcbed1846321c07e8169010633048cf8a7b1bc2381cac84075887a0b4433a8c23014205a463b8c651942020c6608cab02921dd440280670bf61a5464395e100ea01dc73f8fb706f910f635782d1937a02840b48c77285e308c5f68c650d0a3c341688c091c5e377c09142d181063304490816918ee033c17e828080ef05a463b808300ce) (ReplayFast.packedGroup 6 0x476c5de40158ada00549d58075006225442b680831f6e16d200ac0151c4215b200ac0150292018c50580150292048c37f805082470054350814880a300540a4860d0b2e14cc02886492b921912031c123002a05242cb85330ada018c82786a12371048e00a814900c61d246dd4015868a0b442b68083002a048c6379185293e0502091c083002a1a542b682d1123a0504091900b18e5048e0918074828301d404180150d2a15b42cb853300a20f4c712904f1c3646140a0838d10b20b94965871104a213bc6ac845129b603cc1b689831456009c602434585a215b41a2928317f10d16041801500ea0b4403385970a6615b402883d3004e29ec2d186010e4a0d14637904f230a2f9433f8562868b165c041801500a20f4c03a802714f6019c16885a3010a19d41a245a38ada4a0c63445978b2e47fc1688c548b2f27fc2cb8c571c7215b22cbc56d00a20f4c4ff808300ea461482793ab0d420054172893d17b64b2c5fb8451071a009c515921e868b38bc2b642a7801a019a142c345155504a63ba812882831a3c305864924760504142407d804e28aa028c07500a200c4941807c83ef07dc153457d81c60de22b6c05100e915562d9856c8a47406c58345158b46193218ec7910639095612a8072893b0bfc0b189d52d19125e1e98c38892b005465f40dd9cba037221ec39d241d10be3c88bd0825b04b43db8e2a81af035ca9444298f1a48c21f4c7d50cb10f76181855c87a3464c1e8912087971e2411f8ae31ffe2a5c00880df0236501449543839bfa107473284631de6258472e871b0e3a0aac2914197882e0c441dc8350830f061c87c8f96830f47dc0c34089874a0c3c1c1406780ce324c0448c451326065a1d5c3e927c5065e0338c9301123114648898f131232541ee8c9682df14d492f859681bb03bc30b80dc825f03bc30b83aa81f70c5c07d819707f50226044816f192e04bc1e58067192632444c68c950852406c6474429953259ba1e5c61f02df19ec097c089025e007c0b78c94803f236c46e887f1b72344438c801e84fb0b7c0a3c1c90bb6004a097c12f229a3162097c14702de32541e58c8b04fa32343ba806719262044044889308522ff4217896907fa1074617843d05fe2fcc5f08e6115aa2b6c5078d2d066e04bc0619003216231ea21ec14702de3254645827d191a10bc4b4841d1e660bdc04482df087a125c140849513b60724243442f88522ff40338c930dd21c4c2178c6b17c2137c5464497811207742d4443d81123ffc4528c8e879710a45fe806719260e4c1cf8c1717c22bcc0f2842f1ffe42dc140427d84fa0222140cd7d1e6505be0338c9302de155213ec8a1191d05be1e58088828f051c647416185ee26a207ad06524e603d41e741478112019c64991371146155464a408981123254033827d19250226044816f192205840a3843d05021d7447384aa887b051c0b7865f1921051e0b78c91028e34420b0c1611a221c5c2f8887f0eda1284478416182c20a046dc88e713d90a062f892fb1e6623a4a8d416182c225a4a708db882df323c28a8a99192902761468287013a004c2be929d02dd029e6888bb1094e078c053408980ce324c2148bfd050210f41c9839f192a305c5f084691ffe325c24b8088885f1c646d78717085e293a24bc2f70bd606b4478428180ce324c24e8c970c82125c140866519223d744784665893a19bc64b4281893a325c0338c93050234442f88088850319bc6488dfd08522ff40338c93012a0a020efc45f03bd127624b843f08d2118c236846b08ae30bc0098937182e019c649842917fa325424e8a2b15aa39e407986850cca390447987ff126a19d43b793050ece078c5be85b31afe1c7a342c067192617ac4c68c90892f125c0338c9305ee3244342898d19291a164b190ef12c119ee648866f80ce261c64946658a2a324232fc1611eba25a2320c981192915564c08c96885315546488067192610a44c08c970796019c649842904fb260413e8c968c7f1bec49a461f992e1f1c647461185ee0ee425345a991b2323a2b2c85f09691556214851580ce26346494501a326485413e84e9917a004a214cc951e0a323a072c0e50f3224449f48429110512e618780610e22075c8c08767097212645e484dd81de38641d542d5842a0d3416a44b9861e018417b84a7069e3ffc10a938d01de15b2225c1e50d46186c7b1443d887a2ff2062c6a710720312222c6a30c1616a221ec06719260e7c5f08393182e0e7462281e500ce324c4c0943d1bb2325a219c8330f063e6205bcfc1249602dc4bd88bf08ad0f764708c8e8797228c64741698782206463c83cb07ba0a440b443dd947220643c091030a3e184c3fc82dd0e8e19cc7c186e087ab29ec6f08a0f23920dbe4ac8e3682d330945f78c8901fa302c0678015197e1a1c17e8b552a3e1e040b48cf50f9e0dba1e5cc0b078231e45f780cf002a32fc3438c2505fa2d54a8f88190f023d9c1e581690f9e0f5464480fd06df0dbc7c0865887ab20641e08c79002a32fc34382fd019e0f2c3c091030a3e1fe411482dd06de03cc9688a56879733d40b4431d863a38ea1e3c4a312ed0f0667f93b8876b3bbc84c408b8772022a06ec0ef0c8a192427880dd00e50eae0778870872b0b941bec37318410c6660e86a305ca308434f8c1106fa204c4058c1f0632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef2384d0a9081d0c8619083f88df74dc424b46f9abce0fe2373d693092d1b8e9f883488daf5a0403a46d5ad2201d2367d5f307a51b36aa881008d8f57c41ba46b9a802125a35bd4fd09291acea5480748d5f56dc24a46aba76601d2352ccc908010e161c285051bfd18b635093bf1f82312a274c6a1071a18b413e93bf07d6432c274462d871a1a845fa839f17b208fc8a9862d277d09f6777848e8227044c1c2850504f918b67878c4a8b971b8c03344cb801a312a13ec23f27960e2448780df0a4a24ac13e8672898f1b9c033410f90721204025810f0be6269c00985d90bae23ac83986a50ece21a4706438782260e1428293e31bfe43dc11d862d070e0b5c16f890f01be131c42940c590721204062448f904208fc8739395091e132c487810a8aa330241fc839d18a10e2e33985cb0aa214aa1c3c11307660e1a163c90f0f1a091c3c581190715005600a82c687cf00541f346a1802a353234ac0152889174e00a85d286130054184402f802a00ba1c0c01507011a3e00a90d28d0b0054a30467f802a2d9233dc0150d6d19be00a88908ccb00547654661802a352a1a0c01506810d5600a8354849f005412740bb802a02ea060c0150181197e00a909e8c930054b454641802a54f231fc0150f61187e00a95848c330054a454617802a2b0a2f1c0152a3d16d600a8cc48b5f0054a5e45a9802a532a2d1c0152959165e00a94c88adb0054a864563802a52722adc01528b914be00a945a899b00549974493802a39da242c015167d103e00a8c4e8803005461043fb802a32da1fcc01519790f4e00a8c62877b0054642438f802a1aca1bac01518e90dce00a8c0686c700545f54349802a32a2126c0151079040600a8c9e81f70054661406584de0f14026406380ca1fca006c01501f6228c0068067077a3d7ca2e869911c2005c03182d31e8e38c40c98101189e309c6238c0f18860c1440181d1202630fa080c8a301f60ef434c88e100c60b4c71881931e8e093461d8101184509364c78015114603ec1de869911c2018c1698e3103263d1c6108c39020311048098100832700540c9406385a6005403188a30d320ef4a79824d0327064c65442518eee1de41ba424d801a1e247a581c908ae0d7c16b9143099a131c3f34063802a10fc34c88a31ebe0ef4a2e80fb001a019c3e582511f7a238400b81010be6018c6108309190a313c61c8c9f0c021dd45438a2b2ab20a645f541f5931e311a031c69904a23ef44708063159630ea031c8a30d3223847af939d114603ec1de8699087e09447de88e102023d7c00680670c0200542f980170f9651740fa8305049a311c3ba8a8715aa0a6403142e5907239f2126c3050be6005c3e58397131e32843ba824d17da0a6641c804b0d5a4a9a080cf5f020107463ba86011b6619f4286837282030054006806705ca049c00b945d06c60d241c78b3f061232146318c4f187232f464f8601100a10043ba8ff300622a1c4e589d5045a08ac08080ff14962a6c51e8eb307ae0f640af839513f211c40e8829909250e56508855721e64a121c7c349002e1f8c1ca8c27188e30fc6218305071d0e563f183d3072a18049f043d38eea263c6504395802a005ca2e93e106fa263c632437d8cfa143431f4363802a0d8c1be8c2286c7005400b945d001a019c1b187e3072e309c6238c3f18860c143ba850d0c0219f41b9ca870bc50d8e00a800d00ce005ca2e8309190a318c64f86010a1a20143ba8a8714f62aa44d0835d0cba1c844bb42e585ca0d1600a93b718424ad462742e5868a005c1728349872a308a172c01505a20b943a58c9e868b0054300939d19090b9600a835528ba0b4464f8b2f0e1230c463e89350e460c142df42d1802a0d543ba82d115a63af41848c85049a2faa168c0150f96517467a87cf13961d4ca248919060a0d8c4d98c2884f700546108c8518723b845f5425191462e320fac3731845079e00a8c8518c6301c2ad8c9e81f71e0c451886710960034a1a85eb1682103c76d801308ee586206ad41108ae02340488473062e00344d6936305b203ea00bc01703ce0034a2c40a1863e028200bc015002e019c4a3934501aa32f44518b052036264c90a8c50813b213404e884a81ab005c0fa80d512f24d1206ac015002e0354aab934483eb005c06a91452689051e44f8343157d005e00681f5002e05e40a3831f02f60a3c3c8825110a6222421788450b12077caed848484a3005400681f504a2005a0a3c00d03ea005c0bc8147002a1e3c00694bd0a5e23647da4147802a00340fa801702e61b341a48a792979005e00681f5028e09ec6fa858b002d09ee0a386190b1654e43724147801a07d418f814707f22da414385912a7219820a3c015001a07d40a3932f271e160c6a887010f35051e00a800d03ea0c7c0a38589108e0fec0ef932e828f00340fa81470dce1b8c2c8828f0fbe48345b44147801a07d418f81471c1e54e43cd4147850e47141fc82df056e214448681470dcd005eb1e85db0f1e0a1caa782b707ee48fc16f801684a305e446c94bc833f252c3634149a84e09ec0a0c8b1002503160258839076600342f986ad08ae043c3b787670ae6067c2d780c50e3d048e45483ea81071a1c31a8637019a1a3203ac0151961018e00a8c4f17b24edc3408d9080a32434189867309961fb42954031860a) (ReplayFast.packedGroup 6 0x194435084c516b117a64a7894d28ad13a62008b550d4204e412f420188022d5435084e9040217c468844e98d420bdc2008bf116aa308c07b81e5166635944c086b687a310045aa86a103ca1004350838d07a20bac11e826d26da07ec2748571811a024471643d187a201140ac86cf08021b344088bf116aa1a841c685710f8a0bdc59981df0026303488b81c90d6e17a4419876d22ce177c2f886c71a22137c6118547004e296a419c40121761da64c08c228c870bdca9786970be219b43b584cb1a2239ba2f4c933080115c63508401236a15ae20089870a0230921e8c6a1071a4f9c02982f70d4210048da856b07a2097a2b5c40108ae097e4c386b682af055c12f876a82eb2f140ba44c59cca0f9a1adc86f07cd0566200815916a90b76119883905ee0b741ad88ab0a6109ce41c82f7012217a4477835a82b31a842008273071a20f40ac85ed014e50ac8da427396aa20f40ac86a10d5a0e3426282730d6d13165aa86a10db2115c98242738d5a079425682f11b0e43720acc6ad071a012c35081e502b2374c0e292ab108213142b585710e7243dc1af82eb287e09ca262c6a1071a17b42f3801305d60d7c139c27304d621d426245718d5a012c3b485710ad6068c32188330036392a420c04b0d5a0e3435081e51ba60714955851b0cd2004c1af82eb26b609ca41ecb550d421f14b098021115e08ca100c2f722c621fc6dc8d11040120ee36a8cff29a903b6377815f01da18d241bc6e924b21a9a23cc4791c4d20d69f18cd527fe1daa418c5f3107223aa414c7250b75209e038806d0dc9209638887150e2639bc753481d8cfe1bfc03947ef8ae2176495343ab87560eb4416914d02c201343f78072902f4534026969b1c15204e0ee8eee901f19d466583548bab17ac2ea94e12a4120362bd80128ff30bbc16e88f08feb05e438281dd0dc2183433247ed8bd61c0c3b647e786e610041c8882d05ee0d8c7df81df17e51f7e85e80128fab17cc75147d3905a0bdc0ee8e3d1e891f3621f8bf28f974f242f8952e8aa719cc2a9866a8f930e441b145538d2e03cc1b1839106d909be3e49052825b20b4096424b812a20b417b85d1009a382c16e826e80cb0bdc032824a87ef206c3c085970bc6154c11f881d0236004216cc82d11ea382c47682df05b20fdc1f98173121e39c418347878f0e3dd23c2c78509de1f023e4c78110365852387c60b20e91c363748634825b088c02b812d0f9116d638785b48d7b0bf424b80d5080103b60768a6c8b6b1c3403942598d7a09640fb456f92c2257c3868d1087b70f6c1eb815f0add13e636e956b00cd123e1b9838d091e16d21d4ca85150e45fc18585aa840b4eb410240c7818e157a109c78d0f160c3c1d495f9279502ce38e80b28413084c104887d101902ce1b984f901662fd23e2cbf316a91a76569877b0f9e358434e47b78bce1ab498244f98e3a13e212dc25b08ad1c760068c0289f313e438e46d988d60bac274462da87a376227cca99180513a61c68fe716a9132e1e284af0342054a1dac35f076909163c682451ba9043e34990f709f2004a081cbf50d420e7c5ec87b70d422fd41cf8bd90c5a0e340818c3f0d5a043c1c2c0c50999040e31684cb020506d60da800682072fd41cf8bd90c5a1a842748c49070a040c33e880b00d2314c26687cb12961c945918c4b14f629fc9cd8de1150a29746968c41228e07c43e286e91b5e3b0c31a90e3052e1b623e5c62d099a1a9c3e2c4cd0146312a246c6a30b363842081c5f70bf2180462082a70d46384426640078fba0b2c48b800702050e1628183850042123462147b798860e1c6254763a1ee0eaa128cb5115b101664828250806b016401a41d180d207423a8c60b20690b3e1d282ce828b05145a44743855e3e4a39bc5fb286d11ce03687b6813b10bc04e40b788e602da399c7390ec51c7e036933c8d6b1ad43a846e58d6a1c7a00cc6b5003105fe35a817e8b1b1ad42c640678dca019a36ec6dd00cd1b8637080668e635634033417b82f6019a383c70700cd1c2e38580668e1f1c3c03346d38da6019a0b6c16d00cd05ce0b9806682f305e4033457f8afe019a386c70d00cd1c1639b80668e071ccc03347018e62019a37fc70500cd1a9e38180668cff1c0403346538dfe019a2c4c58900cd184e3a180668af715ec033458b8b16019a2c1c58300cd16462c880668c1b184c033459b8c1a019a128c90704a100d62cd803483a320140e843bf877e19fa167c30f059d173632991a4828b05149dd41c78d4e071a25cc3b90971084610883f88a9317342a447bd8f2a35123dcc8fb1201102e1ce840a8217037c08547178e2e4caa3dbc2b71e5d152e25f854a8f631a947ea46b98d7256ea040c69f01010c1e4169028858b24941624025804a0c1a07bc39d1605000600080f68d1b24746e24531904e14c2014c0290d191e763568fd88f37119497640b7a3f602da18dc78f06351dfe3058842837b209c0de477992423b423b1c60b1df51d7e1d28ffc8ebb10b46774757a41a2d1224dc69309351d4e4558ea48e9f0ee49bf45539036154a240c839090109a6038826887671e2476241138766044a3a5c7b90201122e24583d2827704ec20047498a663c4a364c6c909291d1e3c68d828cf719ec30c47459b7243ea330c00d0cc104d63c081348e3b530c1b94719a3de)) (q (ReplayFast.packedGroup 6 0x7ec35084a5071a0d6c6d481e505760a9c5f9824d07f20dcc1e8938f092e009c5548017005e45341e980790ab60ef407b82fd07be0d2445083e687bf143415f835d0fc10f4633f94470fda077a15dc1fb0d42129415d83f901320f9a15dc1fb0576125c1e88773094a07ec017835b0d420e346d48bf307be15640ef43d183f60aec24b86a106b6129417b838d07a20d244108bf3146a077a1e8c1fb0576125c350802f094a1f9c0fd80f700f2156c4a382bb092e1a841ad802f094a0e4435b838d229a0ef4300837305fa2a1c53d872507a6079c41481e51b5219d41ba861b271d0aee0fd8079077a1a8401780f706e612942ad894707221adc3928601004e29ec5548af508a225cc4498e5718564a8c2e883d306921ffc366850d0eea1f741ae865c80f312941e880790d42129417b80f703f60dcc17e802f06b60e3435b85e307ce026400b83f903e60d246d48bf307fa10fc15d86cd062623c42f885eb271e125c0138a2b079e15f4380860d0a56154a1e7c3d3100a1dd41b98497004e2aa43468a2b087e194417e8485024e17242588a3d147e290454f89d515162bbc75985fb06ea0f3c03d889d085d0f3e3038651024e17a41e781a90e52004c16b884f0aea44bc36286e90e1d0f3e1e7854325e6278c08245e982c6057c35d854f12b6218425a44b186e6125c0138aa90d1a28ac242856d2bd2058c13b842f109e22742c685430962278c1e7810525e5172630481650df90c4e34b8bf31b520bdc46c88a506261cf423081d90ce254bca2388751182237c13642bb8d2e2fcc0f281f305ee20b42e882bb1a1628d446c831321ee076433884cb003614aa2bec58b0f1e212a2b8c861041a1e9a15dc82d057515ae3c68ee883e7208417b81e51b522fcc9518a351dde0c4c39e864282af09345f940798d421294017807906b504e6153804b03ca1ab47d1813902ae4aac0d186e50e8217b498241398d5a07947d181f3027110ce219883a83e7068c0f94559961a01d20f9c69b00964adc0f943938726486c84b85ed1a21129625286a115320f9a274c2872a9e077c3698afc898b16240ef44a587ce1a8457085ae88633f4c217877b0ab910be7e987db0fb208b435442dd8d2e10bc94d850505b90c7610b82390639080634b90f70a0a08043a643d98b121c7c8ce826285771e143c380d9057509ce298808f04e50e4eb20896905e236ba175c84b1f6a160c03942dda1ee2f3203cc2dd00f107ee07b83930166302c252835b0d420e3417b963f01ee0e4c0598c0b06b61a843e281e5049a4c4a017c35b01ee1a8417581ad005e0e4c0598125a626302a017c35b05d60f641ad838d0d4200bc36682eb01ee0dcc17e843105ee0d840d68bf32c7e0de40a986c7024a1a5c1de8675241a07941fc83d3002e479420d8559092e009c52d8a7b03f61db42ef88e50966351c02283490a7e1e2428187f283f71c843ac85bb11e620841a4412585ee58fc906837917e607941b083d3035a005c42a91810ed61dc4039888f271e07242f588e509961a64243835f0bc609b49b681fb024a15c438083490bf61dd440291b082a70794351861b20e201cc0e4815288630e341ad802f05d61a8417b836109a203040f2963f0d460de430d920d0c3a01ca1ecca7900e90e46006807486c3012c41c84b3056a09d21adc0f716aa1f241b942eb86b60bac35085af06f236bc76b807486b700bc350835b15c2221a1adc6a105d61a5213cc1e504f2221a175c0f7072646d40598987181509e61bc888b0b5a361a017c0f7005e0e4c0598430805f0d84017416d82da1b82017c35b005e16ba0f9c69b15d100be35086950d4200bc324838d03e60bdc43d8f6e83e71a84017864901ee0dcc1c88363071a0794256875705d6004c22b90d90eda16b42fa402f90aa03dc35085b706c210c415380b307260bf41c883630d2a005c1fc873f03ca1edc1e9837920e21b1c2fd86ed098a25f421f8463092e101c4ad8aeb15ca29c46d383d907ae05940b1827709d24c14a978675077a156c76186350f5e275426981f3004a09e401744e98bca1724446878310a5131639f88b90b9e58ac3b6437985e20adcb2041538d4601b4071837927d2054c09280ee894b261c8da4295852a1642218c6a106c2199c2d74159887e1144252938f092d03de0ac8c1f01ee10c20a0c2f725463efc0a044838f022c4a07bc40101ee1da21b0c86707cd03de4b58159183e1a8417b840117e22d541c680f703ca0934b1f415982b21a841b0913707cd098e40e859104bf162438186dc848315f413142018d2e10e20acc401048246d412f86a10906308c2008241236a080436681590d9e2d541c681e527761404b2084a90d8e0bc423186831b5e4b2c2628c0c8907100412091b512a20d82218cc2507a300341f3424188022d541c682011b521a82100c40117e22d543508201183e03dc0f282410d6e09343b4428193021002126cd11086210746dc921b0be2470ca598483050109065aa86a103ca1b6422b8d650bd609043b6420184020564466824d0ad61a82100c4010d9a0f4410091b528561a84688841d2596303490d81590d9e10045aa86a1098a19d434186a518261c3c0f2943e898b17a460d877502b21b3c2008811098a13a438c44c598360564367840117e20e7c034850d098a2a1c0788f01057e2aa444b81b4898b) (ReplayFast.packedGroup 6 0x1dd47578c3f0be620e417993d51b5e43dcb0544938d0a0f0c14ec86911421e2442680a381460a745234431807631e43428ca308de364463386750d0e17cc41c8bef0042012c28b83bf0ae613fc725843089171a9c3068701047111be34189ea88633e1446940598d0a10c443486bf00b247ec3c18d7712be3e146d786a7055201de1598b0d10a213042c640598d0a10c435f802f119a00ec4a8848d1de24b2c02c8b4718a631e465182911912309461e8c0b07fe1b2433c8e9d126a2b5454e8a0f0b9a349421e8661195a1dd42dc96210bdd016634284310d7e12349658ef1005e178c01d898910ee04fc58d8c41188e310c3848c0f17ea0164b3b846e80b31a1443488a10f12213413b847f00b224d43ff881111d617cc24540598bf22b545698de1141e28ec5438cf50f9e01dc84e83d70486100c02c448da3f61a1223fc6a7014511be01d898910ee31046238c430e12303c62483050bf21afc4018a87005e2b5a223c1790e0a1b8221bc31726d211bc3b14427807631c21f5c40f07360e1c1b143a1870e0e821d8c60d0e0219aa06ec375077a17e42b180dc8697153c29a84b50992138453743198b3a167c76a42d18c1a33a2130c51f088e43dc0864251953a3784543965b1abd081601285c1218506662fd802c829b1c14009413f929a1cba094c5fb09c244d2071c7010d4e037e30686dc81bb2f041b140bdacc606548e0403b8aa602f43f585131f0a037c15387132a6e10dc0d0819d00761a7c3b580dd07621cfc3a0801d0516163480d8852807702f428987eb0aa6037c0069537086e06740d081810e26257c42a8fc1259600bcaa985e901660a9c1fe8f85123600ec5ba831901c6103c0808497077a0d8c1a48441129e04a2071c3550682156c965802f0aea24d454e8a0f15a6001419a8cf50de20d2c73d8775132629bc400820b187e309c621826104a1037e05e939b0d0902f605e80df0aa61c4c9dd95370d3e17a40a2864f09ea053427284370be606743b840df8aa61a148fd85f30ab21c4c34f848d0e1e22643b880e3027e4eec6dc8f611af2153447a40bd8332109c2a984310e264eeca9b85e929b23e1421b819d16ea19d435182d101be00bc03a80bd08fe24d206fc4312776066421387131a9e257c1f5820501bd11fe5698cf51896264c1a542d18e2653642f48d4f12be4eec2af8ac70f0217d43b6874108ae128c1af87bb08fe240a0ccc0750aa610c4059839d00d20a9c2f485ed1eaa066415791fb09264b2c7e7803b06aa15d454385f70c020b44621457594562b544e98d910de10b4621885e90332124c01d91fb1f9e30d42a982af259617b4059839d054e384418c84410aea316c62e8c570c020b422bacf550e9236cc64041998bda10c49dd83fd0bd21c4c4af95370aa602cc1ce80fb033215d44458f91016e05341aa85ad126a46dc56a8ad30632283c3e782fd066e312c06189930c9a17dc0be45ed88621c4c2a9855f11ae1d0c0cc4431878601d20cdcdb90e26544c322819b19f21dc425f88db1711037e4428e5d01bd01fe2a1807f157a10c21eec30107b9176e1f78670880b0bfc2cc85ab142a101429342e38a060b8a27bcc371906329c60f84f7129e36146e5864a858b33f469782c489df140c1b842e98e920ba210bc58300ce01e603c817911b108160778911121a085c81582370409037e32684ef0f6a037c489448d891a1a8c3898dc70be61dc40f081db1b721ad42ed88308ab31c4c34f855889271c4c32343a182060e84689439d873a040a01dc71312be1a8c249803a8bd3182c345873b084917264a7872e8aeb00ec07789110d461c4c4af9537054e154c44581991f2216b438b876703b61cfc22b80191f7a350a2acc5f3236e1dc40ce896287870f0c625455392ca4e645b880748a1314243918a1e89ef565461b44dd98ce204465144b19006328a249c4930c9d0d2e1a58c36894b13740394493898633e2212d6970cd90f2630580ef109208dc1e443e7930224d4604839f17d90f7e0f286a30c350f465f38ead073e18e457d893486bb023c463435b880225ac2f1849706124b8a1abc51f115a111a15bc71b0d4607946c385ad12bd08e64af8963056e1b743708d412cfd02ae07381351036379427b84ef00e6021c11c80aa857719fc40e93c905ea21b407084ae84db09ac13688390099093618a93a3010d07ee48787910f1e21720e1cb9509f20d5a0bdc911274603ba0b7c58310a103de111842511f1036603386dd03863d3204ec09d19d901e60b9857d1d9a05ea017c2bb054e01e42ad81fb077a129407b837305fa00bc1ad86a1071a07948a68da917e60f4c126801701b21ba440e86ff0ca60acc15486c70cee17e40b791690ee601d44288b612a16124c93a810082df134493a80c081b307ec35084a5071a0d6c6d481e505760a9c5f9824d07f20dcc1e8938f092e009c5548a7b14b6470c017914d07a61adc03c855b077a233409380f707be30ac95185d106921ffc366850d13421dd4165835d0d1a01d42be84fb02de19d433b876b06ea1c14327957901b105be0b7872d0cb50f7e0fd86a1094a0e341ad8da903ca0aec1538bf3049a0fe41b983d1271e125c0138af52386005c21f802f229a1adc03c855b11260b7c4b980130e4207043b591670eda172c33a838111be542c1ef877309261f0408043df9126))) (q (q (ReplayFast.packedGroup 6 0x29c48789110cd2411207cc6750032027c07c8562834b307c6028ca705fa41020cec39f17de06460f2943d0ec505460c885c081f309e41c9407780322a6403b40c795320062057c5fb1e4901de880805180322a64657403b920e0bf43d2908f17f100ce30080fd141100c63f28edc803300c403b800d00ea006401880771ba253640d28879006619d4057803b23f636bc0f08f6105661f5404f873b1c4e3d7c02883b719e101de01880f9018e01da07cc07700623f0403b80330076073c1f04077803202bc01882a7205e03e47c2807700ea03e400c80af00620a9c8178f8500ee03e40a88031006600ec1f08e271ebe198c9564151815e0064018902f1f0a00cc33a87810abe09bc6d1920d033a1dac5ba8819094503e65628018806700640578031054e2b148178f8500ee01d401880f9001a312c07c8033055e00c2019c03101f2003460e80f902a2006401894d910f2003405780b3073a00cc56a89351016317c6d785f305e500ce07c81bb035600c415385fb003253643748dd107fa21e403480af0166283c7638207158a172401941bb815e47ec9654151806203e40068150835700c407c800d084d05461668ca481f30b34057803101660e740348019054e00ec0a88c41189231342fd8ac5205e201c2e48c2707fa24d417f8ad5150e378450791bb1896081c07c4151815e00c400c82a7158a40bc7c28993195e01de437878300ee257c82988b90552130207cc86f0356257c268870c816f003463840198062006405b80c79f8201d205bc031054e00ec00c83750bf604042078485015e02cc200802f05fa02dc00695531a620fec07d83490c82125c2e482c50eea272c4ea844107fe2a6c50e8a3d066e3cc41eb8d25019243cc2dc8a11099102de03a8019806202bc059803b073a006415780c701f602dc49a81cf02a102de01880af016600647e080b7186a0bfc0638f551f9e01a4153803b1ef22b5200cc031054e00ec07c8675003200340a8873b1c4e3d7c95884250a4614140dd8717148e00743b5858d1b5e4834abb41518e121b6c33c93e4803303e433a82cd00620064109873b1c4e3d7c0a88663084a4ab423e92c70a0a06ec338801d0ede17cc2954213863203e20f0d2490061006633a8031054e00ec8fd83e10e76389c7af838726b210947de85050b9e4c5c6b993c503c236bc9068019050503e616680af006202cc1ce8069054e25ac01d80f9001a03ec49a8ad515b634b469892cb0b920fb47138f5f0a46224c1098a870bee17ec2678c6d0c1e31ba109c2130eea0d2c65343ed81f624d456a8a9d000a2b4c3e78cf500d20a4427b8ad30f9e2b540348a8708920d2c60c8c9907da36142df434b8eea4fda07cc2cd015e00c4059839d00d20a9c01d8f5508621cec7138f5f02a203e49658fcf0cc611f495681bb18e217ec5438ad5126a36d47a840f9806210c4713843f1ebe1cec16680af01660e7403482a7007603ac7de80fb0b6e176449a8ad515b62b4c54e8de1141e34b467a800518e212747f08c4b195e307464d8ca508160db467e834b01e603e4338869717cd10c61668f55015e00c4059839d00d225ac01d829116e247ec9658fcf150e2b542ba89350ffe3d4402586ad0be63dac3f782e51e8e023c23e42cd8062554c166874316e10e1eb378d2a815f02bc99c8074839f19d4018803b1c4e50a423c815108f602ec2f381ce863300ec1f04213988e264c64e40afa6722bc435f80ae828f228484c413f8b8e051a071c213252501de437895f1aee06943c1884d10960aa46a08072806300ec34280310632103c24a8375087a21a403b86bf02020dcc14e85a906921dd42468497027e0bfc1ff843101c617ec48589a3070e45941b140e38d4e13fc07187010c1a25a434983ef14321b82218c6bf06e6125c17f8443027e0d243ba8869077a197c2fc8af720a229ec218847e887b0c6403a43c3953a3784543965b0f550c66018803b0786124c63c83190cf21a1c644838717dd0c661e184930d0a01dc65186c90d7e302c357803b18f2314c5a38869006223344a8893515aa3784507848d187a04541ff909d2afa10f44a28387195a322427a83190bdd13d63ba8a0f153a1e9c3d285b90d96170c18186e927620cda249c3c3006200ec27a84930d0e2624384838717b113fe353860d0e0220d44b444938d0a00c41e184f500ee1afc034849323f604fc4c48b1b188e31246138bf50206200c3ba8d9105fe2b543158a9d1bc2283c8359051041a42742fd85f90b0211c43538c432c420e1c380960b298d13d601d8989188101de434807689cb283c3128a86890312043b1449d8bf61bbca9d42ed90aa36e43d387a503021652051c7fb00b31e2c17640318d0a178c02c84950c7e028c434803100ef257c03b86a68063100435f837305fa00bc434803b06ea103c080829d06921dd48fd8497027e0ffc23f85fb24422754485921300620f9424e8a81147a2bdc4d1822d0ada0f5c2188f3102ca04148798a1713c910c64a58725105225cc1e988931061028e03a80598bc61a1401d805907861afc0178493091601dc2728c79184a32b46058ca30bf60bf43ba91fb187a253c5438ad5086101de35f886923f61e0c6bb895f01463e1403b8dae898321442c682b30981139634280590926122c4a583c30d7e21a401d89891882311c6078c4917ea) (ReplayFast.packedGroup 6 0x19e437c8981191100d604c8125006a0a8e4508821076615ac1004035806a0acc04c40358006005c06382b7013201a40928127190e3284a998f0f18460bf40a58c65285e2044237946d15aa2b6c54e8de1141e46b45438a5d0c721ddc06880c9006a009410691bb05461eb20a5c14b02490af6380860d0cd90ade1ce819b828a00ba0a5c0030042147429884cc824b04940cd800d029631c20cdc8a91ebe158a0a5c2a705a600340598157024600bc5f391cd18690496001819b024a0fe4080837306ea0d8c24a82bd0f1222840a583d31e1e00bc20088210ad63a7c47b85050452249c24b82b714561de215ec12500e90ade0678de1141e0dbc79e42af802e45aa092c003053a000c0ff819b0132052c05d80c7024a00bc15782b393021982157c003029622845f6942f18ca033c2378ad510420ecc2b58de1211623dc87b85050e6e18f49fc8731039d068e38082d08337000c0cd81a307f20dcc1ba8363092a0ef42008a95081e01d445082f7104230ac72b88f314f203042f581e305523adc24b42a988360a7a0d1c00303460a7663c8239930231da0d1c003034607fe65081bb9302328a0d1c0990cc2066c04c88a11302068a0dcc8a10f12207c2f989cf1e420a941778073103a078ca7087ed0299068e001802f034606b672b84cc8347000c2b1942f18ca564457d846e8337000c0a284cc83331bdc0144157800632ca0a2c2f7075a07cc13e413382f21fd48e2881c824b3c3c04c40c780060492053c9811815029617b88211ce9026665a8077800653fa00bc003002d014607084aa80631a1c0679260803f077c00981dd095100661d7809a80070064001801f0b2e1404297401f8032199c02880030032007c1bf80a50d7e00bc01883bd191230545fd91fb0d3237f428082fd1f9e0a4404c4031814a014400c837f003e000c01780770c0200c465a91fb1bfa14047e792cb00ea026604f803a806300641bf80991bfa1a643308031033101de00f82a700ed0296028801f055e01de0638cb4800f1c9c003403b9eaa3d4459a401f80a247ec02886bf0006031c64080770e4a1804063805100320dfc001896b007600c41aa92cb005e30d460e801f17cd00c6018801880ef0514028403b80ee00640288003075a00ec05380c71f9e055c7aa837f1ea2027c0a280af18e2068c64c8c7f1866317439281ad1806066c17f8133014906b60dc8018834700ec03b80c700a2055c001801906fe051463880af013e3d447aa80a71f9e0eb40d68c9b0266317c0dc81a2835b031c00181ad190106e62168364835b00ec03b80c700a2055c00c837f028a31c47a88f551592317a0cdcc71015e3d5460182ff014a1f34970415780320eb417b88210032055c688887f25a6257a0abcaad003105160cd8018814f00641d6841d08ba35ea01dc0191bfa0142018c1e502ae025200fc4510061000e00f80690032000c1f885e3079601d2001c0190b52000c320401f80a206ec35f803b003220b455d88790ba206e400f403b828a0064028837f035a00ec389868b2162182c7fc864503fe029c73380be83ff1d4425f893109f601bc1ae41ad803207940d683c50d2e42ec8c08f328077014400c837f028a06ec05d80c700763d5403b8c0b1946319c63c873517de32b47a88199005a0e7c0678d910d4e17fc56a8a9d141e0bb4a5f89688377061c00c403b8076029c0dd86a7047106ee0a28051018e31c400c837f017600641bf80751ea2326c03a85fb00320dfc0d1cc030346317a052c5fb12963d447aa80bb150e2b540ff893480770514028801906fe031c03a8f511eaa02ec245802f129624d456a8a9d1bc231c42fd80a5150e2154417803b037502966f080190bf62a1c41792cb2c221ba441b863509be029200fc01905ee007c705916305be17c4688951b1e6506666058c6718f21cd45f781991959090e71f801283e7077423384ac833715bc4408db90b6a38120a2c051104200641bf81450e261a2c305819b1b4217c4799414580a20a746388051053a326c0a2805103e600641bf829d0486122a11cc60d047107ce00c81ad078a07ca121c0bb04850a7e0ef84aa850717ec49a8e8915aa1bbc3758a0f1c6a38dc13cc29f0579090e2fd8c0318be20440d1c4df07a1044e1d68113009a39ca0a2c051053a01d2028c0191532014403a4077818e01d2028c01900a21d746b383b9028a01dc039837908e501de00c807700a20d9c6b383b90eae11ac236801308c610b421a81a3121e4564b288f912046406c4bb414580321c4c1b340518032199c00c807700a203e62348dd92142000c90a936f219a419ca0a405180a2006403b814504f2031c121867501f2389c39d8f5f08da397c2128671255a4c5c28281e50239090e03b80c71eaa03ec01780b3054e24d456a8adb15a62a746f08d2d0f9e0a0c638849d193630746408ca502523614121880119fa340a141cad5018e006415380691c4e118c63892cb1f9e3dda0a2c02f00ee006405980691012399413c838301f63d549658fcf0bd24eec389953707fa344415b85b105062b5449a867506aa05143274283941e2a1c19b85f7224d09e603b8501003109be1cf917084271e0c27485890e3d07fe8638c0283c3030c3a741cf8dd21b820ddcc1318322fc45ea8c11019e44fa0d5c3ef0db9029e00c83ad21ee11943cd90cd03fe)) (q (ReplayFast.packedGroup 6 0xeb442a90671ede12b41e183630b2607344f480cf004604f200cc0030b520d241b9810107f2052400c84cd01c200ac4308411041a0cd46ed8d5c81c3000c00b86930be60fe420986f701a208cc19b85fb14421c04575960b0ede256c40e885500ea0bd4070402b8006005c34985f30a661dd41fc8485035217ec38096132c161dbc1b186e9039a033c05b906b005627a4511813d1a46585c01140b78bfe160401484710c7a37a4b0b4019800604041b9814906921dd41fc890905fa0c041818401099a00641b180cf016e06d4014859510c2104419e8ddb0b7106d600b84130dee06d431b40478dd21bb402341498006005c2d483490eea0fe41de85f9099a05244e58a9b14da28740ed82330b7221840d4423388261bdc06891a48353005c3ba89cb14da28740ed8a9b0b7206a44ab84e683b703248718959066d06a600b877513962a6c2dc802912aa45a20a4c003002e1dd41fc848505fe0bf41808303092e100422e814909b20f740d4805b10c2104410685b9237a2a9457589a32c06256a0d4c01709c2136429380250352104c37b81b594ee29c44d18aeb067a1e8c4ad41a98a4e009496b414982922fcc1b141498bf2033c05bce9500bf21548a6403b80be11c453585570bc21354283853c806300c401d80b718f100ee00182388063000c00b8069006a00c415380b3001a17ec7aa814919421bb4035817313aa2bac4c7895b188e101c618818708c603540d4809f0f8a00ea0d4c00302923284018898f0ace311a0b9c0b3105e0bfc06a8c30829300d4018800d02921acc00b80b3054e17ec7a8800d02ae1bb4744806902e603ac5f39429005e4b2c01d4173854e02cc00681570dda263c2fd8f511d1201ac7aa817303523a0461f81e5036a0e3401782f71d0d06d600b82a7001a02cc0ab85fb1ea21bb47448173131e01ac7aa81a91d0230fc0f2806900760bf417b83c51d0e30420d4c0170bf601a462e8c7f09be42e48d9832928d905ce5ed8bdf0f7a2f920a4c003006a00c40a488030ace064a0a4c003006200340b9806b054e1bb42f980350bf602cc74481a90cea06d439d80eb2c161dbc4138e0d17ce50a4b0981db2aea0524a598012836b000c33a800d0be60a9c2b1898f0e12425c26b88271c1906a605982a70bf61bb47448189036a06a449a8ad51bc2127436541b5801a2f9a0c4c00d194905ce0018031013700346594031800600c40ff407982e629e403c40478e02582a018c003018e00d40188f510136011c1218775099a260463387350d06062456a8d91033a00ba0c4c68300d22a746f080392c2e3a646af85fd10c2255410580250c79011e0018f5119823194a178683099a011c49a83e7071a00bc0a8c1e521661d8a023c00319561dd43418b4300d22b5456d8a9d141e00e452e967d1d3217ec2ff85fd041608343808557137205445f680472a5e177c2a34151800617ec5a180cf151a4c742cf815081373d44034809f0136090c3ba898119120a4463387350a1a4b74016803914f62aa456a95071b1e341c0da409b80063304a998c65285e32ac6438775007229ec5548e9112da4c7a01cc01704a100c60188039000613341e2809a8073031c01881a9006a062401c41a9873a584c0108233115e2fca0c4c017000601a44c08cad19120a443ba86791b222b540138a87187a0bf42668c25029711745f94039800600c401c838d0aa236a401b920d229900e600b8003006a32ac3ba8803190e54cc37c8cc10062031c0348d9115aa2b6c8358a871a5a14440ab8039035223640d6403985fa13bc01040318a66031c01a814b007200bc01881891006090e4c08cac8313005c299803100d226045a38cad17de30943ba8687019e0bf46c8926115aa17fc2fe87b9153a283c835855d041a585c68c85268063000c00b806916862fb46558c230d0e033c40187751a0e0bf456a8add006218ac54e8de1141e41ac91e8d990bfa4c742c0820d0aba26e402481890a4e1654b10863c8073000c34985f3007233046568bef073e1a1c0678d9115aa2b746f08d99214a1c0415e876f01e6073409b40399302000c3498bed1956200c266815703161ba401c8e8883171a4c2f9960b0ee23a4c87b414b8006005c2b1814b198232b45f7829110061dd41cf80cf1d1200c46c886f706062b544ac92d9141e165419e414b9302000c00b856316862fb4a998cab190e0e7c06788030eea364401892fd15aa2b4c56e8301060637843e78d992b222f0426c83dd0ad227f44dd89890092062c09e412585ee0eb40f9826d11b208ec12140398bee17ec1d882bd0a2e443c08c4035806a0e4401a8125029600e20acc0030cdd052e15180748073000c01a849506ea0fe41de80390cee0f4c03a88a11cae26143844053802e272c54d8a1d244e1eaa01cc003006a165c24a83f9024a00e40a583d301823c3c0178401053a000c410837305fa22841fc81e505ee0f145f980951e4228d40ac88f303be014c2ef8497008a009c5158a5b06d614fc114850308290ac600184cc853b2614207403980ea00d601a800d18e2049401a800d02ae263c01c816b8a02311a01cc0b3131e00e415b82d3001a05ac56a846f0a0230fa0b5c027186900e6454800d103e1ab42f9816b11e623ac22b82b11c1a1d9a01ac003053a000c09280350d060b1401c8c651302319a162c003006a) (q (ReplayFast.packedGroup 6 0x14e415a88d9179238341d38ffe802b00c41c88003003200c408080350b520054266801706ea0f4c33b83bd069202ec33a877506e6008c5f98095087e0ff42728a2b008e030c7f281a1066e05d400d8bc5143a02d44e585fb0e02176c2634047a7a6420c079836d0801008e17f82fd092e2c442004015806a16a400c803102020d243ba837506e6005401182b1229a011c42a86230f42014a023c003006200d41a481010be6006433a877506ea0dcc1fc914d05ee00a442a856306c6033c02382070072100402585fb0c421c043b3876f0b66483440e86ff03ba0aac02a8407092e02dc96781df08be09b458b811d049102de1f98afd01723f4202ac017066e059c4ad404b8006005c1ba8373019e1dd41fc89cb07ca29b44ac863a80730bdc72b83ad03e600e413640478672376c3d54039847608dc8fa90f70a0a4c32011c003002e00542f98031092a00d42d480190cea04041a4877506ea0fe401184d10c462a1c5548985081e395c17182f88047000c01184cd005305248a640238006005401880350b52006433a810106920dd42b184cd002e1dd48a68e5710aa224c8d880550bf6140c1d840158006005c00c8675006a00c41ba837302020fe424282fb05fe0bf418184970802008c3ff803909b21384318879f0f4200a4207861f002a059c2064039800600c401a81010032008c3ff837305fa100417f849712120bec2f984950cea00e4023843700961fbc0d640478006005c33a837506e60fe42b18363019e00a430f801515d629c4023863a805311748a68e5705ee0eb4735875703e60e9c8fa402380060dcc0118029099a0bf420082ff0296125a014c0030692125401c83750c620fe42b18363005202dc266402986060c046ae8aa513460cf40658411005102de17e840109a20c0c17d8595030220e48a68e570f36126c53c88ca8073000c1fc8855130a4534207402380060dcc484849506921dd41ba83f9004600e43d28aa31bf218ec4c286e9081e00dc0238562807321548a681588047005c00183f90c5e0cbc19691df15d6008c4ad4019800600c4080803506921dd41ba837300320f4c060880501c20e442d48039071a00bc05b85f70bf217ec1de870127c60d8c1cd840f00ea0bdc0f9910f11b20324436886b04c63ffc7b740c98e0223c42be8119071502de00b83308073000c1a488050eea0fe424288cd0b52125401c85ff0bfa0324082820b0aba055410680b70dea149a0aac4130dee4862082d0871abd03260018017119a12141fc8495007217ec2fc83bd0e0217f42ff85f7100a1dd4067862906c60e0483c840101921e942668d232a5e079457685eb0ed6256c40e83fd080e0bd414f84968193005c06780d110c2217c25a802513c241ac1158a2b174a0dac0d981048073005c40287750072524c11989cb23620abc52d8aa90dea2a6c43080c90d1a357c105803a81c320143ba837502aa0384015849482ab242419383291bd9038600188050eea23f41ba890900722aa43468a5b05fa100417f849707f2233407090b91bda215403a8207130a103c22e8bf302490386001801705fa10041818301121220143ba837507f2121406180d1019e0cbc196836324ae477c37a8aeb0076218400a92db21060ef200cc03107220062027c017054e17ec1a48775019e03241b185b91536272c32094290a5d00ae17f86bc803300d4018834906ea0dcc08085a9092a00641c6802f0056013c2fb85f90bf60ef4349870119aa0ec415e90790a2e146c1b1811900260e6c8838465081d013e0018017005e0e343ba837506e60fe44e58a9b01c215c402740e18006005c3ba89cb143a0fe407082af0f42261419d840f07fa101c17b84a708ba125a070c0170186033c1b186ad0096008424081550a060ef407982be809f000c00b83f906ea1dd44e58a6d009e28745728a9b150e2aa4017835906e6038415781990c3e5ae400a4199871a1dd441c914d1cae0bdc42a88930f4e3f744db40e180060fe424280d1019e12d451b8985074500ae00185f306921dd41ba83f912120bfc1808303064e0ca4192802b0ffe06644308deb03521344070840f07360d8c35684810f3a0b92070c297103a038424b41a9802e108a0ccc00306921dd41fc8023002e0664575895b0dee00a46f54199953e29c43d581990c6d00ae001801705fe125c1928329064e0c0c18089090eea0dd41fc8ded005600a443085b91546348c6fc8aed0c6e429400a86e901c300dc3fa80dd9cae236403a402b80062424193832907f21bdc31b8a731a463574011c855229a133200cc003002e00d42d4803102020d243ba837506e60fe4015801910c210441068335144628745108d2313962bac3d5862712b50066001802b006200d41a4810106ea006424a85a90a661dd41b983f9099a26148a6814906c6008c06e85fb0e02038206ec017019e272c1578a1d0f42380a011c003002e0dd41b180cf07f212141de85f9150e272c11989e914f629b402784b5004627ec06e95ec82930bdc1e2836081c3582c40e886d00e900ae0018031006a0d24080837500321ffc2d4877506e60fe448482ff05fa125c20084cd229a0bdc22e83ad06c23dbc25384ad06c601c41fe81cd019e12cc0228f15027a1bdc4f4802b141e4a3a015c003002e0c04181802905fa100417f8497121214cc8a682f708ba) (ReplayFast.packedGroup 6 0x19d41aa81e5078a2fcc8758d6508ae14a2092c0170ace003403580290eea200c1538069153a38a401380051aba4dd41e6801704160834006806b054e0bf4181832b12b62c7c37984710aae0ba461480d51821026e001809a8197000c04d80088053000c0c486e28013000c2d78003099a002404c801505ee05ac0c081a1181600a42cd8653020a319c0a98c890cfa364456a8adb004e34b461e931f088e01e444981748053005c0d08c0b168e06043ba880302d60bdc0048069002a032c5158ad51b2219d40148c890292319c7308bef088a02540f283df17e6004461292cb07fa10fc61e8e7906d603cc11593d30996030c0398337052e288c50e8d231b4e272c75986070809032e5a38775100601a454e8a0f004e30f40088bef035232249c1868b029203446338e611d661a2456d8ad314ba032c2b8816c81972fbc68c80cb05fa081c0928c2482db005c3ba88cd0a4e05b48d68a8706060f7401d84d50a0e15dc25e41a98d0206a46c8416d921205b20d4c01715a61f3c56d8d2d0eea200c17b80690c021a044e591ad1b1e195c17e8c2506e20eb428681f318ce236472b41a1930200220ccc8f1012e17c4146938f0581062e33e80848303002404c824282eb1b8403392ef0e06160c52240d18d1629e438a81e3083603443b5416d8b32082c794416ba07e002208ec68b062e1e6c08e41678be6395c76982f880531a0433e8bef0052319a008c09507be4e3a004c003013200546048cab198216bc266815700221a2c0a48c6500122aa45588d2d141e28cc56d8e6117da111404a8bf318460ff421f82fd1cf20cdc07980c327a500260018015013200440a4815319561dd440180690012227416589b70a0608b40ac8c2282a7182c329870103560552004c003002a00440a48c65013232ac40187750d1a261c604806902d628ec0a98af7145a26540b38e61136e2fb40048445012a0f7c5f98c2307fa4e3c21f8e79187606c47ce416b8006005c3458775168601a45158ad51cc22fb4222809507be2fcc61183fd271e10fc17e8e7918760dac079822b27a6030c19b8a1d1b4e05ac4e541538006005c00a80110292319404c8cab10061dd4346898718122d0c0348a0f1476054c0b38a3315be39845f68445012a0f7c61183fd271e0bf419a8c3b150e082c0b5c5611f39054e4018069136e08a40a9800882cf000c5078a9d002a00440a48c65013232ac40187750d1a1a2c4c38c0900d2224c4b78167134208a4004814b18460bf49398e7917da03cc04a8fcd27a5052e00a814905ee0eb4222815904da0fbc1038b01107e3572004c01700d2150c0a58db70012372c17e822e82cf000c28187d702b2519c61141598d161ecc87b8e932879052e0018017141e2a743ba8803168601a41a1854315720f74543937d0b32082c4328d5c8023000c04c8cab0eea200c5a18069002a321c0a581591b222b6c5698d2d19ea1f3c6f8851113422c8c4b6896f0452166c329865b0caa03cc48486030c96308c008825f1ffd056600186810cfa2fb40148c6482ab1a2c1d84153802e000c3948973087e115422c8c3b18460c5c735414b8006140c04c8cab0eea200c00a8c872bc21a7c2f9914d00520be442a8bed09a21a043d28d351b2105260c593a72299041634f8e572a8e2362015c8d911d623b42f5802a8133000c04c8ca11302263c0b58ca28133000c04c80152aa616bc26688a11e1e208417b8c2b1cae19843bf88f314f221b44c081050bd6078c1548c652aca321c408867d126a2b4c67a954502470f140a98bf28133000c04c80150daa22a416984291042048c07785011c6225dc3318f5f08ae1d047b5854921bd050610e84772531047687b87b2820b1a2c08241178b16214a085c76722ce1dac29285f103c613ec8be864e820b208421c88a121160ecc2b593f921ee045c33640e19042215403588a125450286050801280ab208434f85f3162a1d1c02a826081a3589487b40b98e0a05b202acd9d022e3bba027c5eb008f078c1544019803200c2015c2ef002500560018015008e040405c85a301f600ac017867b00e900ae00b800307f20dd415386ed0bf60d243ba83fb10ae0dcc058802b0c82100417e91b314a6271c4ea91b107a637e46918aeb0666256c2e18407214a1b9c2318e270ac60f1409c402b80060fe415386ed07f6215c01580d5092e101c02a80d1009d02e6001804707f200542d780b10ba601d2023c003002a011c5dc8c76808f000c00a8619000600540238ca10097263464e40478006011c0598015009602e41c6802f073e3f0406a846917ce0794833943d09520bc422b8f4708760dec46240c99f82055a05cc003002e00540258047054e17ec059806901721bb44c68ca70eea03240d28c1f15aa0bf46c889cb04ce2b9439d87972412529456740c9800619ec65740b9802e000c15385fb00d232ac3ba805318460bf44e58ad31b221be405ac7971965014e001867b02ad012e02387c7002a493c0ab4047800600542d74031875a00c201ac019029209ca00cc3ad003100c6052804d047e09f42338d8c803717740a04019837a1e2c085401580620dcc1ba8019002a0e34017801b07a602ec33b83bd02a2008e1f580748037000c00a802f00620dcc00d840f07360e141b1401b802a00bc1c680190cea20e4014914d1cae0bdc2b1803903e6))))) (q (q (q (ReplayFast.packedGroup 6 0x13c3c2831e809f20b44338d750f0e03ba014c60b0d2206145bc9668803300241c882b10032178c2d4859704e200c200cc0090722002424a802900320ac2014c0290012040400a8349100a0f4c158803d82da01d2014c029056100d67da82548053002424a82ab0052006600c8497009e01d200cc00900320ef40a28401001206d41b9802714563a3c1b18015006a048a00cc009002a006424b80750c161a2c399803d03be228406882dd00a24a6c87b80b6807b077c66a8eef00260b1c1779109048e0b84292803d0512046200cc009036a0dcc0138a2b002a1a2c30588210032015420090650ef203cc114866d00ca43dc69d8e6d0a7100a6004802900e902de6d6876b0ece078c0ee85f100264e3c039827f016d011608e845d06761484987402980120d2424a82ab005206d400a82f701ea0ef4392804500220af453c871503c6106c08284af06aa0eb40f38280808b00a400483bd0c021c94080877506e606d42428015092e0bfc0138407063208bc1198aa915162a6c5728a1d147a14446b1820d041601143749347016a07fc0ed886d10be057c0b285ab0976453419c847105960e541e94045801206d41b98497004e29ec1de8029002a041402283d30bd6203c04240f585560bdc00a868b01ea034404b81df0332236447180510fe1025e04888a5012d03d60048015055605241e982f7069212540148373020206d42428497080e08c420080f506c60f7c1e2964117e60a9418991c3241a0cca07ac02714561de4116877515521a3417f927301ea153c30384d5045e094450e8d1900950a960048497036a0dcc0138a2b080241940798407002a052434582f7069204040f283df078a459c5f984cb06261ce453c8332846300240da8373004e2aa400a868b0c160bdc08083490eea11140ac83ad19aa140c46c87dd045209b40a5820704622a92014c009005201d2091c2fd10420bdc0da802708a228ac1b5836d243e08a4079836300ca1a8c1ef964110ea4f4a085c01502160552014c0150ca6166c004802905ce097c1de8497008a0d244508789001206d41b98027145600544108019054a10047478122808b00240da8373092e009c5548a7b077a040400a8775020a01141e9886d0a1a4c7c3ee896d04520cf4200850b0247048c1b14045801204043ba81b506e6009c55483bd0a2229ec52d8a2b05fe121400a82f7020a0f4c286931f0fba224c4b7896d045223c42ef833d08024194285864b01e60d8c26a86a31ba601142a0433d85ee0eb47ff906704da0e2425381f3023e4db2027c8a105ee208461588f3009e29e2173c65302d501469a382f50832014215ec009077a18040808775002a004417b914d06c60d541e9925103ce224c200845d0331042e00a868b0ca61c040d183b102160af2014c68b0c16194c38080290ed61b8445a866c84a74ac41738fbd04a625ea19dc31706d21e6cb4a4017802e0d6a19cc01707b503b600b80ec8007000c4134335802e0ea2199c017079d0cc600183e68627000c1894139800604e2062c00301890cbe00186e4865b000c2a841d1802e0742195c01706f909ee00b827a83cf005c0f3432980061f420c6c01703190c9e00b84b6864b000caf0421180060842190c0171b650c6600b92208607000c33d42bf802e0afa0f8c01703e10c06001923485f7000c39b42f3802e524a178c003285d0bb6001953285d3000c7b741938006064a172c0032cf90b8e001832085a3000caf742cd802e45a2078c01701e10b1600b85c48583000c37c42b780061b52157c0030c310aae00185ae8547005c2b6429f800655ba143c0032ac909f6001959084e7005c9e74267802e47c2131c0172479098600b91b284b7005c8bf4251802e46c211cc00323c908ce00b89d4845f005c4e54227802e2a1a10ec0171e01085e0018b4283ff005c36141db802e1b020e3c01712e506f60018c22836b000c1fc41b3800631420d8c003181106b60018bec8357000c63b41a9800632e20d2c003195506860018cc08313000c63241818006321a0bac01707ad05ce001888e8197000c65040b5802e256a04cc003187500a630580b500f2077c3098028809721842b2400980060024650804b0006002465081f50012032c00680991eaa05cc64c801502ea06042b387e28303005c00182a7001a01a463e8601150e2b546d9893518b61d2c11381e507be584c12d888e82eb061c065416da29a4e9c082416b8b3601e405a84c500cd0556329868b02aa1c043b5876722ce47640f185eb126214ac5ce864e8197000c00481fe816b02d403c938f15fa0fd4143831f00e6162c3858066816b1c1c43582168053162426340098006032c30c80cb002a026400480b30052200c03480b502d61cec305868b1afe46a4335920901e6140c0b68a2b155226845338229112626345d0897d183e10fc73c416d804e263461b416b816a00240658015013200a40b68ad51b22263464187fd0cfa07940b58c6082db02d400480cb01320a9c4c68c830c02000c059802702da0354373416d802e01a44c681a4816b000c0048015013202cc0148125016a005c001877510060a9c0348c870c0236cc5438c6515aa36443408bed03ca05ae31681c6824b000c17f82fd1876035461140cb801204940658153801a1a3a092c009013202cc06581870ace00a40928ad51b22) (ReplayFast.packedGroup 6 0x1a2c30588150f02077439e876b0cda4d1c09b81c52c6d000e15880110006006403a87d3023100461588003004a00640168c0b00221f4c64481a1195a041c633880b0cfa24d456a8de1009e31e437680b709f900460168cad00320094001802918ce202c60581a1002231e437685fb1d1202dc5f7404f82c2013c17b938f00da1c540f1966500c501b60b0845b00e60884125406385ee20b40b08013023617ac7ed94e0805b000c00c87d302390046328868b105a004417b80931b5a33aca3c80470a560992014c0630d2608240b082f71cae0cbc0f19317008d000e1588003092e06d41b9802714f60d2424a8029011a009400c81dd005a0f4c03683bd0e4a18042868829010a19741ba867506aa03cc30d82f70996046a036c1dd0e7a01b405386972a5e04443b585f105ee132c197406d8e7a0774046868b02a900b624b81b506e6101c17f808f003208240158375077a1bb453a80f506c5000e1588029004a00640018cad0342302c61e8115004e101c56a802d18ce202c02e8e61126a31e45f786750cfa0f7c64493830222090479a806d060d00b60d0808f0be608240158c7919121bb453a829917dd000e00180ee805707742f9802a800700a40ee808f004a00643ca80b905fe05944c08217034a06ac2fd816b0312202c090805d0d06099c0c08ad50ee61df439e8de102ae1274433802d035a1a5c088876b0ce2000c1f781e90a5500b602e8ad5141e033c0168e03066e136c13c416b9302055c433914c82cb07740468209130206940c4812103020ca439e81558c361dac38a934705ea046e22d882d060e1e0c70540b993020262015c73d0d261dba014c02905620064416802a814f0dd40da836301764732015c02b00e900a600c802902360ac2049d34705ea1c5422d878511ea3efc3aa852b104900a605380b9012600644c08cad187a319c013880b15aa263c49a8e6100ba314c33a867d17de31e46449383268e010c17a882d268e00a410d878511ea3efc48a8755126219c209bc71519e102e600c80b90562041e415802b196902e600c8981056220ac0158156812700940498107018e04dc65680b9034104de4c08133834a06040c48121901619f469f8084820f0ac40638093004a006408e8cad034230f4633802710162b5449a8e6100ba19d45f78c7919d636b41ef91410a5616340838cb4823b00644c0811b8232055a083c86711b2213c145861481270ac40498019041220ac012802b006e300c2b18077034230f45f791cd18f1024e00c82b100c71a4c2f991cb0ece078c87b845b05de1f52012c019004a024c0da8495020e018c14e41078126006401282b100a201d2049c019004a041c03182b080cb08f4b2240638236024c031806503ba1c1423081790266072c18f83170241019640a8eef023a078c09b4063823620543c081e500ca0474031867f046a2072031c1790e0a185c2e588e300c5047640a8eef023a04de22d88eb11da17c47be411d8dfe106c3f687de816f05849c7809481273c242cd8653016e4e3c22381df1dde024a08dc81502361e04589860d0e02068c8d5801302f2111c26386ff103a542c22d963882371834329868b03f21912083c2b1020e006401280511969041e01282b10143006403b8051902a127c4338d0b1672424a012c2b10142009400c805100e90286012801901420ac40288cb48143028415840f58be60a62050c0250032014403b4065ac26079401b87030e0a2074134801280a31e0c433807907b2077c028834711b21644223867f04262072012c065003200946568c0b187a0ac463c84950342009c56a805d18ce03d465a405d90161a0c49a402580ca009424b82b100ba01d41ba83bd0bf206d41b9802714f6006405083d30cee0d242dd87210e5628ac20382ff12e2041c1b1838f14ea1ba43b581dd023320b4015410786ea0f4c33b85f9090a041c200864b0ef6134c4168bf3052a0b3401581c1039d041e1d78105905a0bdc0f9802a80bb01d41ba860d0e02194400c8373092e02841e981b5004e2aa44f4840705fe0d242428795119a1e0c4338119023604141b180cf066e28745128a211b4e37e457582a32bd2056c13b86e1109a1ba440e8893234a18f405a8297120a17f426d805d10c6060c559813d026e277c162853b1fa6041a082c01910ce1a5c082411b90ce1c04228840101a21bfc1d541198032219c33a80bb020b41e441692a3078a0c4a050c0f500e9009603280a1020a027c4c08217036206940d5818903020bb404c8325101624d456a8adb15a637845078a3b20a229743e79147213a1dec3be85bb12e2046420185c1004a084208cd09d05fe085c7988205053605d2082c2b1003226040ab80f5905617cc433802b0faa077438282f5103a1db2050c2b1014201da077c98103610346306870104be1b741f7858b0ce6046cb2681188143006443380a100ca20b46e740a18e02582c3ea82f51039019615880190142019403a40a1803202840328156814300640508155041226046568c0b0173319c6448c3d101619f40138ad68143194c0b580a0816f194c2cd85eb0e06538436e845b0af61752050c2f702c24e3c16c845b03c61fb41544065905a0584329859b0f0600ac05c830680ab1fb47ff84ac8057219c015405180f20d1c426884b05d615f4146858908360282027c82d10ce)) (q (ReplayFast.packedGroup 6 0x33d43bc822b0b02280401d818905ca3a6415093068077000c1dc87010212582c8a68473103900ae1588039006601a44c08cad18f230f46518c250eea0c1401d8ad50056017e2fd82268077000c6c8805d0d0e319c0848bee805700244c08c3d007230941828ca3195a200c3ba8b47006631e415582b100d22b545698a9d044e33d402f903d04561604500802b18ce3a646af8861260d00ae015803b2d82395a02fcadb1a5a29746518cad0eea31e40348ad504c6200c5a388cd087e113c226803b18ce10bc2de807e8077000c380960b2ca6207201cc003006601a403881a50132068406581ab10060ac41558987074a05440d68687126a2b5454e803b26ea357417882070d2600e201dc00315b634b452e8ad51bc22a7456983a502a206b406581a50eea068410b80630bf604a40c68227061a017c0c482fb05ca1a3406682a10075018e42a815700a7000c03183a500a501c615881bb0486000c0198029074a0aac4c0815118f22fbc343893515aa2b6c54e8d2d0eea01a417b806d26ea134439a869302cd00a600183a5061e03ec7a881510f361a4c014802b021e43dc338406d8006075c1d281f310aa47b40354063800618343498cd52ada0ec2029c2bb01a10146001860b0d16095c66a80511ffe119439c8dad29ce02fc38882192911014600181d7074a182c345825701123fa40388555017e1fe487b403380061a2c3058257009e00cc15882ab0772112c17b8045238609b416d835f21ee00ac4609236809f000c10f8215268e1292022c00305ee112c1dc868b0c16595430889b10be21c442aa82d503ba36b447891f504d900f62588cac80670ac4001868b0c163354187879b00c243dc00987110bca1d9a017c003077207ec17b891320120c54156858b172a13b413640098646000e0018009055d00b620c8a288013002403a8ae10059002601680090f8e000c15b402d80060aaa00acc110d06304a004c00305560a9c01e802d030218040d8812503520694403821700d2011401781bd00121e540238189006600540d682c1035624d41418ad50efa089a023c8070cfa006c34e8934808b00f4001805280871e5c0ab403d800626341558ae1195d00ce1e28003002a04e2016c00305561e5c15b402788c6389a011c44704be004a00ac69f0865000e0018015004e008c0018027065a0e7408180b3130a1aba013c0150336000a011c48f114201d200ac003002a003438e8023073a01d2011c015000643d40174015800600bc1c6803306e600b41b1839b081e0bdc00a810502c220b440b845b05d2078c7ff8b33095d00560198373000600b41b1839b081e008c1a484950b5200f41e9835500ea0404001838d005e0bdc0f983bd06e606d446c8015004e125c22e804310d6066200ac50d100a0054001802f14f62aa404289a10b36194c114825f067900f600a837300060d8c1cd803d081d00b601682b08067031c001839f073a00b40198bee8087117436f403380060e7c1ce8033005b0bdc001802f17e602540f28fff166617ac41680150d464c5c3b8920d11e1008e2d48003005e00b41b984950046000c017838d0086041403a404380ea000c017838d02a20dcc00a804307a60d2408088050eea06d402286fb004e2aa4346840705fe042c17b81f3090a23640ac85030596299c4d0896f0452052c54d8da7045e0a8caf481ef0ac100b601680c680871a2c2f98149229a00a401c82f90b620ad40b9402d80060e34016802f02a20e7c0ce8033930206b2016c02f074246ba014c5170a363ffc9874011878e157a001c003001a00440ab402590160caa008c00302a6000c1c880030022026a00dc80b0641004600185010022000c38e800d054e0b4c0148019a1ae2fca008c0190412009400880030e3a0034153801b194a320460e8c5f00662f9a00dc2f7105a24fc021801a805331c45f38687186a31c475691a6804b061c0014011a1ea000e15880030b520fdc00c40038562011c0128011005202bc0018019005a068424a8c0b191231e461286790dda013c0b48bef09fa319c07e83d51d1229dc32c89ef0a6e09ba016c0470052004401280190f2a013c01681b506e60d8c1ba83bd0fd21002016c563005a26044b881b1030206ac0d681bd05fa03f40678ee50eca384c3758a7b1502378456e827d06620c9c29d84e2809f013c05b8018809f0ac400c800300a232d403b8074808f0ac40a2800280530ac400c80290fa600640018011028a011c1e0804f06e6018c24a404fa5960064001805100220d54012903f0061011e1e08f09102a1e04351877f012a06dc183402d805a26040d882fd037900c60d08287005900a600c800307820044012802906aa3bbc78488150f0200c43bf82f7060e23cc38a81e30bd6004c35a8047047a1dac965858f0a961934594843f009e00b41b98063892e0ef40918400809f0684605876100fa30f2016c981030206b46f381bc80533bbc40a87810fe600a42eb86b480531a8c0f2930520e200a42f583b52c6d004600882b0805320543c081370ed5004600c8003004a0044014802b005a013c1ba8363017606d41b991cd0fa6125a027c019004a000c0088029005a00ac02781a1181631e4633868317de47343e98c3c809f006401487d3014100b6015808d102a12441004029902a120c3c088fe80232054241878111fe) (q (ReplayFast.packedGroup 6 0xe341878051032201b40f980290f36001403f80bb130232b46518c790e6a2fbc63387750f4a2a8c6fc808b0bf602563768e808117000c187879b000a43dc0c880510056022c374867f03c23cf2045c00300560bdc02a808b0af6172c0ca92c1011f26bc24c8dcc811740ec001408780060aec12f407f8006043c58b407b97ae0e64606403f80060c3c030870707920bdc278864d00f60d341368237007e021a03dc00307920c3c030870709e21934126803f8afe13e201bc003062a162c48782f72042045c42582d710d60ba2002c0032d2a1d7a000c00100f6001401b82af0f8e055a01bc00500f6026a018c0031036022a002c07b0132000415582b103420254002807f000600240c081890cfa085c03480cb102224d456a8ad31bc233d401881bd060a00dc83281ad01fe112c0d582ed05e2089c76a86390b4a063c069403180060c3c410823f1b620bdc4e480a2800b000c03d809505560ac4000803f0582026400281bd02120c14018808e812b01ec15882ab0132000404881bd0112010c0c480930342032c408893515a633d43bc822910423a7c0ab409380061a0c34481ab089606b2048c04303220134052407f80fe055a047c1b902ad0016002815680fb208417b811300f9004645480108113000c40a8781026a022c1118177211a116a03fc81500e2127c7d4814680f701fc03d868e80ff01fc2808000810b061c04f408380060104358407f80f640fa03ec00313923e2a03dc00100f6554c155404980060c542c580490856036203dc2b3000101de0018591042a2d72038c0030f020892037c091011a1ad202fc1dd0e0a1992023c0031cae204c6ca4043821a0d5c87b403f800601048a640058006207c18783a5048a1e2484587530406146401f875e8003017c0238043030200040028099035a1a0415386010352069440380c9037a03f41828069126a2b545698077044d010e02f80050002010c1574047800a017c0d2809900020abc0d48217054e018c0378071031206f4023818080ef33d43e783e880e3079439d86972a5e23549af406f800607941dd8469059e3a1a031c1090005017e002805f0161011e182804680bf0014000805b95c20ada002c001001a055c000800502a500eea038002800b000c0f58004803707d44018192800b0004006868f0002006c000800d194a0004006806b000a00040348567003202ec49a80030032159c17b83b921ea00347aa82a715aa2b6c5698a9d1a5a1f3c02d8d5d040e09b411487db11262eb401d852d1bee509c39080af0d721ec4182822e80b730c460c930918d900ee0018bad04910016000800d194a0004002801b8ace3d42002c0010036001449a401b80060ee433a893f0896159c12b8355009a013c022873b23520ae4a95834e800b000c00090f505ee0ee40068f5500d60a9c0348ad515a62a7467a805b000a112c60e8305207a0db4113822901e618041368d7f067e31f2002c00300d20004006806b1eaa016c56a8a9d000a43d446682a712d610fc2258567008a00ec60e83050036320201dcc1118ae00ec5ed405b80062b6c6968ad5153a0bdc1dc8c31127e112c2b38d5d009a30a4103826b04521f74281850d185a1cec753400185620aac00181eb00010126001858b038500e6a3a85ca8057000c1d2806f03c61bfc7f487ed1ffd002e00183b9044611d4073902d01ed00061588003005601a400081a50132068406581810eea200c00581bd130e06a401b81ad089604241768025031100de3408cf71d1d002e0018001019606944018775005606040d08099042e01a41d2803903560bb4160893515aa2b6c5698de1150a089c6968d930f9e063418685110556075c024800b0aba15a45328453006e1c9409481c7113a150c2bc8163033d00de00181a503021dd428882170ad2114c2ae82c105da055c15d803700be0a7a01bc7750a2200dc0d68bc10a8622740e38721229a055ca708a788093143c4df896d223100e6001800101960694401802b03020684155844b035a1a0449a8ad5153a00e4099869f097100e60d288030072055a000c003005601a41558981131a32b45a38c89187a328c3ba88030002309401d8bef08960424148802518cd00ee18280690d0203f449a8ad515b62b4c1138d2d19ea1f3c302921f1db20b24227822b0b0a1f6409f90308003000c4c08ca3195a200c3ba8c3d005632241558069074a00ec1488c790cf224d456a8ad3153a378471492d9044e0634b0b84d90e6a000437492550092016c43084090169016e0348227061a37845a38083066a208c5f7404980061ba440e82bb052e01ac05480b4800301a44018679126a2b4c3ba818d168e136416289f913722b54113830d0ad21f3c56d8d2d1b1e137c54e961715ba36647148de1091200dc5f7800100f6018c02d88610812074c02480b50c6604f2031c4710dee020a000c4df09b219e4000854f22ea01240d7403b8556260401d8cb480bf1c8430b405d80061a7c097403b80060e94187903303ae29e417b81f323d900e6001859b0ca6097c7ff83a5061e40cc53c8fe90067000c2cd87070b0613e40ae8352805701a4019803905620aac01581a50132032c0d581bd0eea0c1402e8ad500be00ea02ec0031b2201743438189021206b201dc009037a0c1406581a50eea06ac0d0821700d22b545698a9d044e) (ReplayFast.packedGroup 6 0xa06bc24d000502ae055800281a70a1400140d18586000a067c6110005033615c80028193065c00140c783aa000a062c1d7000502fe225800281731efc00140b786ee000a059c1eb000502b60568002815f036c00140a99bae000a053c6d10005029612780028083010400140a1826a000a030c0610005027e20f8002813307f400140939ade000a048d3c90005023e9388002810b40cc0014083a012000a03dcfcb000501e66f2800280df275c00140659b2a000a02dc3a500050166073800280af0c3c001404586a2000a018c311000500a621080028047105c00140218446000a00cc3b9000500561dd80028017002c006815700160034002868e80170014158400780060c44b198079000e20742c880670046160c3d440098e02037a003c00300f20a3c5b4879124e221ac0b740058006000420b800508c607b2002c2ab000600041dd84f28003002c1578005001a000400586ab00160abc001800710b600041c6822304ba002c00282a7001220b402b802919e2333c42a908d09a20ff400c86ed016a2bac53880152251006600594dd0001001e00582af0002001c0058005001a1b5a00ac0150041001e00582af0006050c18787990062027c00282a7015e0d640938001071a01a400680191eaa3d4402280cb035606240c081a505e214342d08a7b15520a7c28480070cb101160058005054e01ac0c9898f188e310c6208301259a30fa018c005001603141574019800622a4071400b8006000403d801900e6002c01881eb011d002e000807b003201cc04780050002006403d94b5054e01cc00580450dda17ec00685010ace021403580a51d0201bc5ed4019800a016c00c80048017000c03d805910b6002c0008c1d07322f9a02cc00100f60164002806501060242032c07b0002019402c809180e6023e4c6858680cb01ec0028001001a01640528065296a023c2b38c1d000a0a9c0008399060a2f6c0e88bde811f061c002407b81f2001600282aa80631e04018406580f6000202cc0e500050016158806500b20014000838d00fa1fdc4c0807280fb000c17b88210212112c5f98da9279217c455392d31dde072430b406f87323042032c003000a00041c6882101120bdc0378043009a0ae4032827511e623d487b88a11dde08e43a28f5680e706f41cc81ac80df0164000838d0115016615880050122000c1878821047e36c417b81a71392439c9bd80588077000c11f81a726f6000c020807c800b0014158402182760e5c3844015868a0084b27839700290086001802110720efa014c1b3072e06f2004c003061e035c01d400580060024000838d0052085c0d28099034201bc0d68399037a07ac06588030eea01cc0c48689011e06ac178800503020bb4192809303161c9453d8b2d04e603b454e86eb0616083a049c00305ee07cc0eb802b02ae01de46c8ef8800b000c0f581a50312023c0d582f703e6075c065830f0f3643dc00285fb02ae2364478885514f2409c740400580060c3c3cd8005011e01dc0438156811f000c17b81f303ae0c3c030815711b221ac478405580060c3c030871109720f2402882f703e601543ad8093219a004c2bd85cb28ea023a049c11f1e3a4c6480685150b9501ce014800100de06b41cc81bd05ee0e340f98e5711b2055a037c0030052068404c81a500020e3403480630312202c03781bd060a07ac06587750896024c045818105da0c9410e896d01e101be0018029034a00041c6809900c6062440581a100d2112c0c880a3012606ac0c082ed064a062c3928a7b14fe2a746f08a5d1a5a451c0f88003001206240d2821703d6032c178877501da083a01cc003014600ac18782ef05ea00e440e80730cca017c25080130af6407c2e540398e060532014c001007200a4050403f85ee17cc72b88390d3e05b404a92d3074e1d9c03788ca8053000c01f803903d600a40848981195a30f46128c891946319c18281d0807f00e4000803f014102965f283991835025600193c92caa36548e182df01d100fe0018039005200041c6810908962fcc6d4842b279219fc2f886170e0a121ca598a79207d00e600181eb05ee00a4000838d00da07cc01c8095130232b461e8c8919462fbc3008681014a31e43768e81007e319a052c00317de1a0465681eb1946200c3008775168e075c18788cd071a12e481980610d3e164c633850d014a4c7ca7c925101e22abc26a8723061a0c2c52f8a810ad226cc53481310bc21512052c2f7112623c453c8cb4812b000c01c81eb05ee01b401481090896027c0578981195a328c633809518f100e600181eb05ee01b40148001071a028c4c08cad1912328c5f7877510061a0401c829118f20294633873521724b640958a7b2a0d02964c082f700020e340f9803f95ce395a01cc00310061dd4000838d01460bdc0f981d7061e01a432983c9097200fc03080550eb6319c28680a5153635843ec889311e216c42d380390c9902960018001071a0f2440193751aba1344103864d04da51d411d880d0b95028e00182f703ca36a402a867f279100a6000838d0052022c050404598260e645ee401d8006022c17b860b0d16095c027804504da470c296835f003a077430d814e8117000c34b81e517e636a404581c9090e4f242f88b0b230102864c087f68117000c3e58da88053000c0f582f70002)))) (q (q (ReplayFast.packedGroup 5 0x3e72002c0010909000e0da80018002002c001800505c601ec157400580020b4c158800100f6000c000801b0046002c0658811008e0622001c01b000a0004018800d003e00840508079004a3bf42d884c3011e024c01382d10005007e027800d00160d04014802d055e006400f402d803605040004029801a006c000809d055d009e00080210036028403c85b1012600c4063800b0ffe0c7405740258002008400d80a100f216c4049800507820134055400d8036002c3ff8005000200c4013878100e20084050800d01a233c443d802901260654012842905250096012802780020b4c158800b004e260426e40278002006c0118046803f00040118005006201bc022819501c5006e00d800100f60abc04082b1003e006e0058027005a006a009c07f002500b60058f5101f6159c0138981007a002a013c00b0196200c0d2400b80160abc00082d3004d002e00f800a804f002c012c00100f60ac200fc07b00010036010882d01be1f0c22d80590125002e006801f001601ac157400b8016026c00fc2b100160aac0ab8001001f003c0118019003d0036005800d004a06a44c981b2804b00942808096804b023400080230016032c002803100d206943ba809708c6035401381bd00e60604300802502ae062401683e3268e017204bc00d0555023600682a7055500360058157001a02f4158400b8002023400580970162118c2af409d804600c400c80e5014e244a04bc081011b260465a82ab130219840054035806a032402c8a78806b02740ef80c900b200d2040c2d30001002e005804f00d61a3c005804f00d60034157406b800200140188023003202a40ca8044809f0ac481f80190002008c00782ab003f019417b801f03c629e404b400f88be0a3405b400b8016003c0a982ae801f0ac4005c0010062008c00c80ad010a032406b80bd00160a9c054846302fe02dc04681f6801702f47aa80010192030c05682070046013c005800513020aac067806519462fbc644845d039a1e9c3408c250fee2a8c6cc800e809f0004027806b01d60aba035c0311d360a9c01180190172061c04280a901b21e4c5a7817e809f000401882b1003202b4042804e80170014035898d0016027c00682af0606161c3fe8d3f0101027e06982b08017260403580e70562002cb594081854e320c3008005000200c40118019013e021406a80e5010205f2073c2530001013e345804e81a701ac05ec001017202b406980c88017182c00080310046006403080c901ae13ac18d81df019d0016002800b055d000e05e800281cb05ec00140e384b2000a06fc12d0005036e15d8002813b027400140d983f6) (ReplayFast.packedGroup 4 0x1403a8789114200d2003c2b1000a208417b803b00824a8c47a85f1012900160008391056202cc15880050002003c03a40058002000c003800906ea1bb41a48101092a16a400c82f700160ef43928b2d000a0f4c0f980dc8017000c000801906ea17ec3768101092a002c184808b000a1c840068e57229a582c2d98094801b00041ba83d301760bca002c001000600142fd81010eea0c241198a890dda125c00b825b1126226c44e815f02c6395c2a783d300962014130400b8006000417b801906ea040402b806d03e606443cd801307a602ec74040098002001c24a8009077a1c9430080bf069204043ba800b04f600fc1aa400b80020bdc00c8057018a07cc042807700e9002602880190039001e0008007000201d40008019001a0c24200800b06ea0d240808775092a16a406d8009077a17e400d83630ac6017c07e88d9057e395c28683d280370004001806325b60f4a004c01901b6022c30687010012021c370858b1f0605c2006c001001601d402d80a3018a00ac06d8a7900a6017c01c8076801700040058007800e01d2005c00100ea000424a800d0ca6166c1a48101010601741e988050032002c4878037009221ac04a400d80b602fc02a400b800200642cd8401092e040403087070b0621ac033802f0066056c1fe8a9b1b4e)) (q (ReplayFast.packedGroup 3 0xdd400486ed000a010c0609129001a003e5388aeb016a0ff4002882100320bdc6d48065009a07740668eef11e5002e0008003001a002c003837500121bb42fd80050cea029400a8043030e030400780c30c7629c457580b507fa36a2007c01503b206fc5f9845f0115003600180e10009002e00080051e1e01d2004c2a705620024005800d009a001c002882100320bdc066809911e6207402f8eee801b000400281b900e9002e0048005002a01f2004c0050086002402687011042006417b80cd013223d4479881d1dde077494a40098e0200540f286972a5e1dac2f8881d01220bd4b1f400780020e441588001000e) (q (ReplayFast.packedGroup 1 0xe00083910562000c000800b001a001c1ba80090dda004c060800f2251004e0008075000a228472b400b800e0014052801500fa000c000800b000e) (ReplayFast.packedGroup 0 0x182af000201d457082ab000700140018781102a004415880050112))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h53 h58 h64 h84 h112 h122 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2648,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3488,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1485,Z4057,Z1485,Z1485⟩,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z301 71),Z2794,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z3722,Z1034,Z1034⟩,⟨Z1583,(R Z4127 u53 53),Z1583,Z1583⟩,Z2233⟩,⟨⟨Z493,(R u57 Z2924 57),Z493,Z493⟩,⟨(R u57 Z1225 57),Z3898,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1745,(R u112 Z2357 112)⟩,⟨⟨Z633,(R u64 Z3265 64),Z633,Z633⟩,⟨Z1365,(R Z3970 u53 53),Z1365,Z1365⟩,Z1884,(R u121 Z2516 121)⟩⟩,⟨⟨⟨Z35,(R u84 Z2680 84),Z35,Z35⟩,⟨(R u84 Z884 84),Z3566,(R u84 Z884 84),(R u84 Z884 84)⟩,⟨Z1513,Z4074,Z1513,Z1513⟩,Z2118⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2833,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z3780,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1627,Z4151,Z1627,Z1627⟩,(R u112 Z2261 112)⟩,⟨⟨Z524,(R u57 Z3012 57),Z524,Z524⟩,⟨Z1263,Z3916,Z1263,Z1263⟩,Z1783,Z2382⟩,⟨⟨(R u70 Z676 70),Z3322,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1394,Z3988,Z1394,Z1394⟩,(R u70 Z1935 70),Z2557⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2729,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3596,Z935,Z935⟩,⟨Z1535,Z4091,Z1535,Z1535⟩,Z2158⟩,⟨⟨Z417,Z2853,Z417,Z417⟩,⟨(R u7 Z1118 7),Z3826,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R u65 Z1673 65),Z4167,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2297⟩,⟨⟨Z556,(R (R Z3103 u123 123) u128 128),Z556,Z556⟩,⟨Z1297,Z3934,Z1297,Z1297⟩,Z1822,(R u112 Z2418 112)⟩,⟨⟨(R u71 Z726 71),Z3372,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u84 Z1416 84),(R Z4006 u53 53),(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u7 Z1974 7),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2771,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z990 84),Z3660,(R u84 Z990 84),(R u84 Z990 84)⟩,⟨Z1563,Z4109,Z1563,Z1563⟩,Z2198⟩,⟨⟨Z459,Z2892,Z459,Z459⟩,⟨Z1158,Z3866,Z1158,Z1158⟩,Z1710,(R Z2325 u125 125)⟩,⟨⟨Z592,(R (R (R Z3206 u122 122) u125 125) u128 128),Z592,Z592⟩,⟨Z1334,Z3952,Z1334,Z1334⟩,Z1839,(R u112 Z2474 112)⟩,⟨⟨(R u112 Z778 112),Z3424,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1457,Z4023,Z1457,Z1457⟩,(R Z2035 u48 48),Z2620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2653,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z850,Z3498,Z850,Z850⟩,⟨Z1490,Z4061,Z1490,Z1490⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z309 71),Z2801,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z3737,Z1041,Z1041⟩,⟨Z1587,Z4131,Z1587,Z1587⟩,Z2243⟩,⟨⟨Z501,(R u57 Z2928 57),Z501,Z501⟩,⟨(R u57 Z1232 57),Z3902,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1751,Z2361⟩,⟨⟨(R u6 Z647 6),(R u64 Z3271 64),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1373 u123 123),Z3974,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1892,(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2684,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3572,Z898,Z898⟩,⟨Z1518,Z4078,Z1518,Z1518⟩,Z2124⟩,⟨⟨(R u1 Z376 1),Z2837,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z3786,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R Z1636 u128 128),Z4155,(R Z1636 u128 128),(R Z1636 u128 128)⟩,Z2265⟩,⟨⟨Z529,Z3052,Z529,Z529⟩,⟨Z1272,Z3920,Z1272,Z1272⟩,Z1794,Z2398⟩,⟨⟨Z686,Z3327,Z686,Z686⟩,⟨Z1404,Z3992,Z1404,Z1404⟩,(R u70 Z1944 70),(R Z2565 u58 58)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z2745,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z950,Z3614,Z950,Z950⟩,⟨Z1541,Z4096,Z1541,Z1541⟩,(R Z2166 u122 122)⟩,⟨⟨Z431,Z2857,Z431,Z431⟩,⟨(R u7 Z1127 7),Z3837,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1681 65),Z2303⟩,⟨⟨Z568,(R u57 Z3112 57),Z568,Z568⟩,⟨Z1307,Z3938,Z1307,Z1307⟩,Z1826,Z2422⟩,⟨⟨(R u71 Z732 71),Z3378,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1420,Z4010,Z1420,Z1420⟩,(R u71 Z1988 71),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2781,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z996 84),Z3690,(R u84 Z996 84),(R u84 Z996 84)⟩,⟨Z1567,Z4113,Z1567,Z1567⟩,Z2214⟩,⟨⟨Z468,Z2904,Z468,Z468⟩,⟨Z1193,Z3875,Z1193,Z1193⟩,Z1722,Z2329⟩,⟨⟨(R Z602 u5 5),(R (R Z3210 u122 122) u128 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1342,Z3956,Z1342,Z1342⟩,Z1846,(R u112 Z2483 112)⟩,⟨⟨(R u1 Z795 1),Z3433,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1465,Z4028,Z1465,Z1465⟩,Z2043,Z2627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z868 u20 20),Z3517,(R Z868 u20 20),(R Z868 u20 20)⟩,⟨Z1499,Z4065,Z1499,Z1499⟩,(R u121 Z2100 121)⟩,⟨⟨(R u71 Z313 71),Z2805,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z3749,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u64 Z1603 64),Z4136,(R u64 Z1603 64),(R u64 Z1603 64)⟩,Z2253⟩,⟨⟨Z507,(R u121 Z2944 121),Z507,Z507⟩,⟨(R u121 Z1249 121),Z3908,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1763,(R u112 Z2366 112)⟩,⟨⟨(R u6 Z653 6),(R u64 Z3279 64),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1378,Z3978,Z1378,Z1378⟩,(R Z1902 u69 69),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u84 Z2688 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z922 u20 20),Z3578,(R Z922 u20 20),(R Z922 u20 20)⟩,⟨Z1523,Z4083,Z1523,Z1523⟩,Z2132⟩,⟨⟨(R u65 Z399 65),Z2841,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z3792,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1640,(R Z4159 u53 53),Z1640,Z1640⟩,Z2269⟩,⟨⟨Z535,(R u64 Z3069 64),Z535,Z535⟩,⟨Z1283,Z3926,Z1283,Z1283⟩,Z1798,(R u112 Z2409 112)⟩,⟨⟨(R u7 Z697 7),Z3335,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1408,Z3996,Z1408,Z1408⟩,(R u70 Z1950 70),Z2570⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2751 u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z981 84),Z3620,(R u84 Z981 84),(R u84 Z981 84)⟩,⟨Z1547,Z4100,Z1547,Z1547⟩,Z2170⟩,⟨⟨Z440,Z2862,Z440,Z440⟩,⟨(R u71 Z1144 71),Z3854,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1693,Z2309⟩,⟨⟨Z575,Z3158,Z575,Z575⟩,⟨(R Z1318 u122 122),Z3942,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1830,Z2434⟩,⟨⟨(R Z761 u48 48),Z3385,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1431,Z4014,Z1431,Z1431⟩,(R u71 Z1997 71),Z2601⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2785,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z1001 84),Z3710,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1572,(R Z4118 u53 53),Z1572,Z1572⟩,(R Z2221 u123 123)⟩,⟨⟨Z473,(R Z2909 u128 128),Z473,Z473⟩,⟨(R u84 Z1200 84),Z3880,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1730,Z2337⟩,⟨⟨Z613,(R u64 Z3221 64),Z613,Z613⟩,⟨Z1347,Z3960,Z1347,Z1347⟩,Z1850,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u1 Z806 1),Z3441,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1475,Z4048,Z1475,Z1475⟩,(R u112 Z2051 112),Z2639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2676,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3524,Z876,Z876⟩,⟨Z1509,Z4070,Z1509,Z1509⟩,(R u121 Z2107 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2813,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1060 6),Z3774,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1616,Z4147,Z1616,Z1616⟩,Z2257⟩,⟨⟨Z516,(R u57 Z3002 57),Z516,Z516⟩,⟨(R u121 Z1257 121),Z3912,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1775,(R u112 Z2371 112)⟩,⟨⟨(R u70 Z668 70),Z3318,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1385,Z3984,Z1385,Z1385⟩,(R u6 Z1920 6),Z2547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u84 Z2692 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z928 84),Z3589,(R u84 Z928 84),(R u84 Z928 84)⟩,⟨Z1531,Z4087,Z1531,Z1531⟩,(R Z2141 u58 58)⟩,⟨⟨(R u65 Z408 65),Z2846,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z3817,Z1105,Z1105⟩,⟨(R u1 Z1650 1),Z4163,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2280⟩,⟨⟨Z551,(R (R (R Z3099 u122 122) u123 123) u128 128),Z551,Z551⟩,⟨(R Z1293 u58 58),(R Z3930 u53 53),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1810,(R u112 Z2413 112)⟩,⟨⟨(R u71 Z717 71),Z3351,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u84 Z1412 84),Z4002,(R u84 Z1412 84),(R u84 Z1412 84)⟩,(R u7 Z1965 7),Z2579⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2765,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u84 Z986 84),Z3652,(R u84 Z986 84),(R u84 Z986 84)⟩,⟨Z1553,Z4104,Z1553,Z1553⟩,Z2194⟩,⟨⟨Z451,Z2886,Z451,Z451⟩,⟨(R u71 Z1152 71),Z3861,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1701,Z2317⟩,⟨⟨Z579,(R u64 Z3174 64),Z579,Z579⟩,⟨Z1322,Z3948,Z1322,Z1322⟩,Z1834,(R u112 Z2466 112)⟩,⟨⟨Z771,Z3412,Z771,Z771⟩,⟨Z1451,Z4019,Z1451,Z1451⟩,(R u71 Z2003 71),Z2615⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2790,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1006,Z3716,Z1006,Z1006⟩,⟨Z1578,Z4122,Z1578,Z1578⟩,Z2226⟩,⟨⟨Z480,(R u57 Z2920 57),Z480,Z480⟩,⟨Z1213,Z3891,Z1213,Z1213⟩,Z1741,(R Z2351 u48 48)⟩,⟨⟨Z622,(R (R (R Z3259 u123 123) u125 125) u128 128),Z622,Z622⟩,⟨Z1353,Z3966,Z1353,Z1353⟩,(R (R Z1875 u5 5) u53 53),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z826 65),Z3469,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1479 u125 125),Z4052,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u57 Z2067 57),(R Z2644 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z837 65),Z3491,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1486,(R Z4058 u53 53),Z1486,Z1486⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z302 71),Z2796,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z3724,Z1035,Z1035⟩,⟨Z1584,Z4128,Z1584,Z1584⟩,Z2237⟩,⟨⟨Z495,(R u57 Z2925 57),Z495,Z495⟩,⟨(R u57 Z1226 57),Z3899,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1746,(R u112 Z2358 112)⟩,⟨⟨(R u6 Z635 6),(R u64 Z3266 64),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1370 u123 123),Z3971,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1886,(R u121 Z2519 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2681,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z886 84),Z3568,(R u84 Z886 84),(R u84 Z886 84)⟩,⟨Z1514,Z4075,Z1514,Z1514⟩,Z2119⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2834,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z3782,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1630,Z4152,Z1630,Z1630⟩,(R u112 Z2262 112)⟩,⟨⟨Z525,(R u57 Z3013 57),Z525,Z525⟩,⟨Z1269,Z3917,Z1269,Z1269⟩,Z1784,Z2393⟩,⟨⟨(R u70 Z677 70),Z3324,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1400 u20 20),Z3989,(R Z1400 u20 20),(R Z1400 u20 20)⟩,(R u70 Z1938 70),Z2560⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2730,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3599,Z937,Z937⟩,⟨Z1538,Z4092,Z1538,Z1538⟩,Z2161⟩,⟨⟨Z421,Z2854,Z421,Z421⟩,⟨(R u7 Z1122 7),Z3830,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1675 65),Z2299⟩,⟨⟨Z559,(R (R Z3104 u122 122) u128 128),Z559,Z559⟩,⟨Z1300,Z3935,Z1300,Z1300⟩,Z1823,Z2419⟩,⟨⟨(R u71 Z727 71),Z3373,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1417,Z4007,Z1417,Z1417⟩,(R u7 Z1976 7),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2776 u53 53),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z991 84),Z3665,(R u84 Z991 84),(R u84 Z991 84)⟩,⟨Z1564,Z4110,Z1564,Z1564⟩,Z2201⟩,⟨⟨Z460,Z2895,Z460,Z460⟩,⟨Z1163,Z3868,Z1163,Z1163⟩,Z1716,(R Z2326 u125 125)⟩,⟨⟨Z596,(R (R (R Z3207 u122 122) u125 125) u128 128),Z596,Z596⟩,⟨Z1336,Z3953,Z1336,Z1336⟩,Z1840,(R u112 Z2476 112)⟩,⟨⟨(R u112 Z781 112),Z3425,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1459,Z4025,Z1459,Z1459⟩,Z2038,Z2621⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2655,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3500,Z854,Z854⟩,⟨Z1492,Z4062,Z1492,Z1492⟩,(R u121 Z2093 121)⟩,⟨⟨(R u71 Z310 71),Z2802,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z3739,Z1043,Z1043⟩,⟨Z1590,Z4133,Z1590,Z1590⟩,(R u112 Z2250 112)⟩,⟨⟨Z503,(R (R u57 Z2929 57) u58 58),Z503,Z503⟩,⟨(R u57 Z1234 57),Z3903,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1752,Z2362⟩,⟨⟨(R u6 Z648 6),(R u64 Z3273 64),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1374 u123 123),Z3975,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1895,(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2685,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3574,Z913,Z913⟩,⟨Z1519,Z4079,Z1519,Z1519⟩,Z2126⟩,⟨⟨(R u1 Z379 1),Z2838,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z3787,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R Z1637 u128 128),Z4156,(R Z1637 u128 128),(R Z1637 u128 128)⟩,(R u112 Z2266 112)⟩,⟨⟨Z530,(R u64 Z3057 64),Z530,Z530⟩,⟨Z1274,Z3921,Z1274,Z1274⟩,Z1795,Z2399⟩,⟨⟨(R u7 Z691 7),Z3328,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1405,Z3993,Z1405,Z1405⟩,(R u70 Z1946 70),(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z2747 u125 125),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z978 84),Z3615,(R u84 Z978 84),(R u84 Z978 84)⟩,⟨Z1544,(R Z4097 u53 53),Z1544,Z1544⟩,(R Z2167 u122 122)⟩,⟨⟨Z433,Z2858,Z433,Z433⟩,⟨(R u7 Z1129 7),Z3839,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1682 65),Z2304⟩,⟨⟨Z569,(R u57 Z3117 57),Z569,Z569⟩,⟨Z1309,Z3939,Z1309,Z1309⟩,Z1827,Z2424⟩,⟨⟨Z735,Z3380,Z735,Z735⟩,⟨(R u84 Z1421 84),Z4011,(R u84 Z1421 84),(R u84 Z1421 84)⟩,(R u71 Z1991 71),Z2594⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2782,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z998 84),Z3696,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1569,Z4114,Z1569,Z1569⟩,(R Z2217 u123 123)⟩,⟨⟨Z469,(R Z2906 u128 128),Z469,Z469⟩,⟨(R u84 Z1194 84),Z3876,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1724,Z2334⟩,⟨⟨Z609,Z3211,Z609,Z609⟩,⟨Z1344,Z3957,Z1344,Z1344⟩,Z1847,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u1 Z798 1),Z3436,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1466,Z4029,Z1466,Z1466⟩,(R u112 Z2045 112),Z2630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2664,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z872 84),Z3519,(R u84 Z872 84),(R u84 Z872 84)⟩,⟨Z1500,Z4066,Z1500,Z1500⟩,(R u121 Z2102 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2806,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z3756,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1608,Z4137,Z1608,Z1608⟩,(R u112 Z2254 112)⟩,⟨⟨Z510,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z510,Z510⟩,⟨(R u121 Z1251 121),Z3909,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1769,(R u112 Z2367 112)⟩,⟨⟨(R u70 Z661 70),(R u64 Z3282 64),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,Z3979,Z1379,Z1379⟩,Z1905,Z2537⟩⟩,⟨⟨⟨Z88,(R u84 Z2689 84),Z88,Z88⟩,⟨Z924,Z3579,Z924,Z924⟩,⟨Z1525,Z4084,Z1525,Z1525⟩,Z2135⟩,⟨⟨(R u65 Z402 65),Z2843,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),Z3810,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u1 Z1644 1),(R Z4160 u53 53),(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2273⟩,⟨⟨Z537,(R u64 Z3071 64),Z537,Z537⟩,⟨Z1290,Z3927,Z1290,Z1290⟩,Z1799,(R u112 Z2410 112)⟩,⟨⟨(R u7 Z703 7),Z3337,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u84 Z1409 84),Z3997,(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R u70 Z1951 70),Z2571⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2752 u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z982 84),Z3621,(R u84 Z982 84),(R u84 Z982 84)⟩,⟨Z1549,Z4101,Z1549,Z1549⟩,Z2183⟩,⟨⟨Z442,(R u64 Z2867 64),Z442,Z442⟩,⟨(R u71 Z1146 71),Z3858,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1695,Z2311⟩,⟨⟨Z576,(R u64 Z3160 64),Z576,Z576⟩,⟨(R Z1319 u122 122),Z3943,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1831,(R u112 Z2462 112)⟩,⟨⟨(R Z763 u48 48),Z3386,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1434,Z4016,Z1434,Z1434⟩,(R u71 Z1999 71),Z2604⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2786,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z1002 84),Z3712,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1573,Z4119,Z1573,Z1573⟩,(R Z2222 u123 123)⟩,⟨⟨Z474,(R Z2910 u128 128),Z474,Z474⟩,⟨(R u84 Z1202 84),Z3881,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1731,Z2339⟩,⟨⟨Z616,Z3237,Z616,Z616⟩,⟨Z1348,Z3961,Z1348,Z1348⟩,Z1851,Z2488⟩,⟨⟨(R u1 Z811 1),Z3443,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1476 u125 125),Z4049,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u112 Z2054 112),(R Z2641 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u84 Z2677 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3546,Z878,Z878⟩,⟨Z1510,Z4071,Z1510,Z1510⟩,(R u121 Z2109 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2823,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z3775,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1619,(R Z4148 u53 53),Z1619,Z1619⟩,Z2258⟩,⟨⟨Z519,(R u57 Z3003 57),Z519,Z519⟩,⟨(R u121 Z1258 121),Z3913,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1777,Z2372⟩,⟨⟨(R u70 Z670 70),Z3319,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1387,Z3985,Z1387,Z1387⟩,(R u6 Z1923 6),Z2548⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z2693 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z929 84),Z3591,(R u84 Z929 84),(R u84 Z929 84)⟩,⟨Z1532,Z4088,Z1532,Z1532⟩,(R Z2142 u58 58)⟩,⟨⟨(R u65 Z409 65),Z2847,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1110,Z3823,Z1110,Z1110⟩,⟨(R u1 Z1653 1),Z4164,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2283⟩,⟨⟨Z552,(R (R (R Z3100 u122 122) u123 123) u128 128),Z552,Z552⟩,⟨(R Z1294 u58 58),Z3931,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1815,(R u112 Z2414 112)⟩,⟨⟨(R u71 Z720 71),Z3352,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1413,Z4003,Z1413,Z1413⟩,(R u7 Z1967 7),Z2580⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2766,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z987 84),Z3653,(R u84 Z987 84),(R u84 Z987 84)⟩,⟨Z1559,Z4106,Z1559,Z1559⟩,Z2195⟩,⟨⟨Z453,Z2888,Z453,Z453⟩,⟨(R u71 Z1153 71),Z3862,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1704,Z2320⟩,⟨⟨Z580,(R Z3183 u58 58),Z580,Z580⟩,⟨Z1328,Z3949,Z1328,Z1328⟩,Z1836,(R u112 Z2468 112)⟩,⟨⟨(R u112 Z772 112),Z3413,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1453,Z4020,Z1453,Z1453⟩,(R u71 Z2004 71),Z2616⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2791,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3718,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨Z1579,Z4123,Z1579,Z1579⟩,Z2227⟩,⟨⟨Z481,(R u57 Z2921 57),Z481,Z481⟩,⟨Z1216,Z3895,Z1216,Z1216⟩,Z1742,(R Z2353 u48 48)⟩,⟨⟨Z625,(R (R (R Z3260 u123 123) u125 125) u128 128),Z625,Z625⟩,⟨Z1354,Z3967,Z1354,Z1354⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z828 65),Z3470,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1480 u125 125),Z4053,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u57 Z2070 57),(R Z2645 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2650,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z840,Z3493,Z840,Z840⟩,⟨Z1487,Z4059,Z1487,Z1487⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z303 71),Z2797,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z3733,Z1037,Z1037⟩,⟨Z1585,Z4129,Z1585,Z1585⟩,Z2238⟩,⟨⟨Z496,(R u57 Z2926 57),Z496,Z496⟩,⟨(R u57 Z1229 57),Z3900,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1748,(R u112 Z2359 112)⟩,⟨⟨(R u6 Z638 6),(R u64 Z3268 64),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1371 u123 123),Z3972,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1889,(R u121 Z2522 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u84 Z2682 84),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3569,Z889,Z889⟩,⟨Z1516,Z4076,Z1516,Z1516⟩,Z2121⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2835,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z3783,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1634,(R Z4153 u53 53),Z1634,Z1634⟩,Z2263⟩,⟨⟨Z526,(R u57 Z3014 57),Z526,Z526⟩,⟨Z1270,Z3918,Z1270,Z1270⟩,Z1786,Z2394⟩,⟨⟨(R u70 Z679 70),Z3325,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1402,Z3990,Z1402,Z1402⟩,(R u70 Z1940 70),(R Z2562 u58 58)⟩⟩,⟨⟨⟨Z141,Z2736,Z141,Z141⟩,⟨Z939,Z3606,Z939,Z939⟩,⟨Z1539,Z4093,Z1539,Z1539⟩,(R Z2164 u122 122)⟩,⟨⟨Z424,Z2855,Z424,Z424⟩,⟨(R u7 Z1124 7),Z3833,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1676 65),Z2300⟩,⟨⟨Z564,(R u57 Z3106 57),Z564,Z564⟩,⟨Z1303,Z3936,Z1303,Z1303⟩,Z1824,Z2420⟩,⟨⟨(R u71 Z729 71),Z3375,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u84 Z1418 84),Z4008,(R u84 Z1418 84),(R u84 Z1418 84)⟩,(R u7 Z1977 7),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2777 u53 53),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z992 84),Z3670,(R u84 Z992 84),(R u84 Z992 84)⟩,⟨Z1565,Z4111,Z1565,Z1565⟩,Z2209⟩,⟨⟨Z463,Z2897,Z463,Z463⟩,⟨(R Z1186 u20 20),Z3873,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1720,(R Z2327 u125 125)⟩,⟨⟨Z599,(R (R Z3208 u125 125) u128 128),Z599,Z599⟩,⟨Z1339,Z3954,Z1339,Z1339⟩,Z1841,(R u112 Z2479 112)⟩,⟨⟨(R u112 Z784 112),Z3427,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1460,Z4026,Z1460,Z1460⟩,(R u112 Z2039 112),Z2623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3501,Z863,Z863⟩,⟨Z1493,Z4063,Z1493,Z1493⟩,(R u121 Z2096 121)⟩,⟨⟨(R u71 Z311 71),Z2803,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z3743,Z1045,Z1045⟩,⟨(R u64 Z1591 64),Z4134,(R u64 Z1591 64),(R u64 Z1591 64)⟩,Z2251⟩,⟨⟨Z504,(R u121 Z2942 121),Z504,Z504⟩,⟨(R u57 Z1235 57),Z3904,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1754,Z2363⟩,⟨⟨(R u6 Z650 6),(R u64 Z3275 64),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z3976,Z1375,Z1375⟩,(R Z1900 u69 69),(R u121 Z2529 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u84 Z2686 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3575,Z916,Z916⟩,⟨Z1520,Z4080,Z1520,Z1520⟩,Z2128⟩,⟨⟨(R u1 Z386 1),Z2839,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z3789,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R Z1638 u128 128),Z4157,(R Z1638 u128 128),(R Z1638 u128 128)⟩,(R u112 Z2267 112)⟩,⟨⟨Z533,(R u64 Z3058 64),Z533,Z533⟩,⟨Z1275,Z3922,Z1275,Z1275⟩,Z1796,Z2401⟩,⟨⟨(R u7 Z694 7),Z3331,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u84 Z1406 84),Z3994,(R u84 Z1406 84),(R u84 Z1406 84)⟩,(R u70 Z1947 70),(R Z2567 u58 58)⟩⟩,⟨⟨⟨Z189,(R Z2748 u125 125),Z189,Z189⟩,⟨(R u84 Z979 84),Z3616,(R u84 Z979 84),(R u84 Z979 84)⟩,⟨Z1545,Z4098,Z1545,Z1545⟩,(R Z2168 u122 122)⟩,⟨⟨Z434,Z2859,Z434,Z434⟩,⟨(R u71 Z1139 71),Z3840,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1684 65),Z2306⟩,⟨⟨Z570,(R u57 Z3118 57),Z570,Z570⟩,⟨Z1312,Z3940,Z1312,Z1312⟩,Z1828,Z2425⟩,⟨⟨Z739,Z3382,Z739,Z739⟩,⟨Z1424,Z4012,Z1424,Z1424⟩,(R u71 Z1993 71),Z2597⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2783,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z999 84),Z3707,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1570,Z4116,Z1570,Z1570⟩,(R Z2219 u123 123)⟩,⟨⟨Z471,(R Z2907 u128 128),Z471,Z471⟩,⟨(R u84 Z1196 84),Z3877,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1725,Z2335⟩,⟨⟨Z610,(R u64 Z3219 64),Z610,Z610⟩,⟨Z1345,Z3958,Z1345,Z1345⟩,Z1848,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u1 Z802 1),Z3437,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1468,Z4030,Z1468,Z1468⟩,(R u112 Z2048 112),Z2632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2674,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z873 84),Z3521,(R u84 Z873 84),(R u84 Z873 84)⟩,⟨Z1505,Z4067,Z1505,Z1505⟩,(R u121 Z2104 121)⟩,⟨⟨Z315,Z2811,Z315,Z315⟩,⟨(R Z1054 u69 69),Z3757,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1614,Z4138,Z1614,Z1614⟩,(R u112 Z2255 112)⟩,⟨⟨Z512,(R u57 Z3000 57),Z512,Z512⟩,⟨(R u121 Z1252 121),Z3910,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1773,(R u112 Z2368 112)⟩,⟨⟨(R u70 Z664 70),(R u64 (R Z3288 u48 48) 64),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1381,Z3980,Z1381,Z1381⟩,(R u6 Z1912 6),Z2541⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2690,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z925 84),Z3581,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1526,(R Z4085 u53 53),Z1526,Z1526⟩,(R Z2138 u58 58)⟩,⟨⟨(R u65 Z403 65),Z2844,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1102 70),Z3813,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u1 Z1647 1),(R Z4161 u53 53),(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2276⟩,⟨⟨Z549,(R Z3076 u58 58),Z549,Z549⟩,⟨(R Z1291 u58 58),Z3928,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1803,(R u112 Z2411 112)⟩,⟨⟨(R u7 Z704 7),Z3339,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u84 Z1410 84),Z3998,(R u84 Z1410 84),(R u84 Z1410 84)⟩,Z1952,Z2573⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2753,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z984 84),Z3641,(R u84 Z984 84),(R u84 Z984 84)⟩,⟨Z1550,Z4102,Z1550,Z1550⟩,Z2191⟩,⟨⟨Z443,(R u64 Z2870 64),Z443,Z443⟩,⟨(R u71 Z1148 71),Z3859,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1696,Z2313⟩,⟨⟨Z577,(R u64 Z3172 64),Z577,Z577⟩,⟨(R Z1320 u122 122),Z3944,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1832,(R u112 Z2463 112)⟩,⟨⟨Z768,Z3388,Z768,Z768⟩,⟨Z1444,Z4017,Z1444,Z1444⟩,(R u71 Z2000 71),Z2610⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2787,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z1003 84),Z3713,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1575,Z4120,Z1575,Z1575⟩,Z2223⟩,⟨⟨Z477,(R Z2911 u128 128),Z477,Z477⟩,⟨Z1204,Z3882,Z1204,Z1204⟩,Z1733,Z2346⟩,⟨⟨Z618,Z3257,Z618,Z618⟩,⟨Z1349,Z3962,Z1349,Z1349⟩,Z1852,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z821 65),Z3445,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1477 u125 125),Z4050,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2060,(R Z2642 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2678,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3563,Z880,Z880⟩,⟨Z1511,(R Z4072 u53 53),Z1511,Z1511⟩,Z2112⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2824,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z3776,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1621,Z4149,Z1621,Z1621⟩,Z2259⟩,⟨⟨Z521,(R u57 Z3010 57),Z521,Z521⟩,⟨(R u121 Z1260 121),Z3914,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1778,Z2374⟩,⟨⟨(R u70 Z673 70),Z3320,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1388,Z3986,Z1388,Z1388⟩,(R u6 Z1924 6),Z2551⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2694,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z931 84),Z3593,(R u84 Z931 84),(R u84 Z931 84)⟩,⟨Z1533,Z4089,Z1533,Z1533⟩,(R Z2143 u58 58)⟩,⟨⟨(R u65 Z411 65),Z2849,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z3824,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1661,Z4165,Z1661,Z1661⟩,Z2289⟩,⟨⟨Z553,(R (R (R Z3101 u122 122) u123 123) u128 128),Z553,Z553⟩,⟨(R Z1295 u58 58),Z3932,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1820,(R u112 Z2415 112)⟩,⟨⟨(R u71 Z721 71),Z3353,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1414,Z4004,Z1414,Z1414⟩,(R u7 Z1968 7),Z2583⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2768,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z988 84),Z3656,(R u84 Z988 84),(R u84 Z988 84)⟩,⟨Z1561,Z4107,Z1561,Z1561⟩,Z2196⟩,⟨⟨Z454,Z2889,Z454,Z454⟩,⟨(R u71 Z1155 71),Z3863,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1705,(R Z2323 u125 125)⟩,⟨⟨Z586,Z3204,Z586,Z586⟩,⟨Z1330,Z3950,Z1330,Z1330⟩,Z1837,(R u112 Z2470 112)⟩,⟨⟨(R u112 Z775 112),Z3415,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1455,Z4021,Z1455,Z1455⟩,Z2005,Z2618⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2792,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1031,Z3719,Z1031,Z1031⟩,⟨Z1581,Z4125,Z1581,Z1581⟩,Z2231⟩,⟨⟨Z484,(R u57 Z2922 57),Z484,Z484⟩,⟨(R u57 Z1220 57),Z3896,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1743,(R Z2355 u48 48)⟩,⟨⟨(R Z627 u69 69),(R (R Z3262 u123 123) u128 128),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1359,Z3968,Z1359,Z1359⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z830 65),Z3471,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1481,Z4054,Z1481,Z1481⟩,(R u57 Z2072 57),(R Z2646 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2652,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3495,Z845,Z845⟩,⟨Z1488,Z4060,Z1488,Z1488⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z308 71),Z2800,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z3735,Z1039,Z1039⟩,⟨Z1586,Z4130,Z1586,Z1586⟩,Z2239⟩,⟨⟨Z500,(R u57 Z2927 57),Z500,Z500⟩,⟨(R u57 Z1231 57),Z3901,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1749,Z2360⟩,⟨⟨(R u6 Z642 6),(R u64 Z3269 64),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1372 u123 123),Z3973,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1890,(R u121 Z2523 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u84 Z2683 84),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3570,Z896,Z896⟩,⟨Z1517,Z4077,Z1517,Z1517⟩,Z2122⟩,⟨⟨(R u1 Z373 1),Z2836,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z3784,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R Z1635 u128 128),Z4154,(R Z1635 u128 128),(R Z1635 u128 128)⟩,Z2264⟩,⟨⟨Z527,(R u57 Z3015 57),Z527,Z527⟩,⟨Z1271,Z3919,Z1271,Z1271⟩,Z1789,Z2395⟩,⟨⟨Z682,Z3326,Z682,Z682⟩,⟨(R u84 Z1403 84),Z3991,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u70 Z1941 70),(R Z2563 u58 58)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z2742,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z942,Z3613,Z942,Z942⟩,⟨Z1540,Z4095,Z1540,Z1540⟩,Z2165⟩,⟨⟨Z425,Z2856,Z425,Z425⟩,⟨(R u7 Z1126 7),Z3835,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1679 65),Z2302⟩,⟨⟨Z565,(R u57 Z3111 57),Z565,Z565⟩,⟨Z1306,Z3937,Z1306,Z1306⟩,Z1825,Z2421⟩,⟨⟨(R u71 Z730 71),Z3376,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u84 Z1419 84),Z4009,(R u84 Z1419 84),(R u84 Z1419 84)⟩,(R u7 Z1978 7),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2780,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z994 84),Z3689,(R u84 Z994 84),(R u84 Z994 84)⟩,⟨Z1566,Z4112,Z1566,Z1566⟩,Z2211⟩,⟨⟨Z466,Z2901,Z466,Z466⟩,⟨Z1191,Z3874,Z1191,Z1191⟩,Z1721,(R Z2328 u125 125)⟩,⟨⟨(R Z601 u5 5),(R (R Z3209 u122 122) u125 125),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1341,Z3955,Z1341,Z1341⟩,Z1842,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z786,Z3432,Z786,Z786⟩,⟨Z1462,(R Z4027 u53 53),Z1462,Z1462⟩,(R u112 Z2042 112),Z2626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2659,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z866 u20 20),Z3503,(R Z866 u20 20),(R Z866 u20 20)⟩,⟨Z1494,Z4064,Z1494,Z1494⟩,(R u121 Z2098 121)⟩,⟨⟨(R u71 Z312 71),Z2804,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z3746,Z1048,Z1048⟩,⟨(R u64 Z1597 64),(R Z4135 u53 53),(R u64 Z1597 64),(R u64 Z1597 64)⟩,Z2252⟩,⟨⟨Z506,(R u121 Z2943 121),Z506,Z506⟩,⟨(R u121 Z1246 121),Z3907,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1760,Z2365⟩,⟨⟨(R u6 Z651 6),(R u64 Z3277 64),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1376,Z3977,Z1376,Z1376⟩,(R Z1901 u69 69),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2687,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z919 u20 20),Z3577,(R Z919 u20 20),(R Z919 u20 20)⟩,⟨Z1522,Z4081,Z1522,Z1522⟩,Z2130⟩,⟨⟨(R u65 Z396 65),Z2840,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z3791,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨(R Z1639 u128 128),(R Z4158 u53 53),(R Z1639 u128 128),(R Z1639 u128 128)⟩,(R u112 Z2268 112)⟩,⟨⟨Z534,(R u64 Z3059 64),Z534,Z534⟩,⟨Z1277,Z3925,Z1277,Z1277⟩,Z1797,(R Z2406 u48 48)⟩,⟨⟨(R u7 Z695 7),Z3333,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1407,Z3995,Z1407,Z1407⟩,(R u70 Z1949 70),Z2568⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2750 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z980 84),Z3619,(R u84 Z980 84),(R u84 Z980 84)⟩,⟨Z1546,Z4099,Z1546,Z1546⟩,(R Z2169 u122 122)⟩,⟨⟨Z437,(R u64 Z2861 64),Z437,Z437⟩,⟨(R u71 Z1142 71),Z3841,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1687,Z2307⟩,⟨⟨Z574,(R u57 Z3124 57),Z574,Z574⟩,⟨(R Z1317 u122 122),Z3941,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1829,Z2427⟩,⟨⟨Z745,Z3384,Z745,Z745⟩,⟨Z1428,Z4013,Z1428,Z1428⟩,(R u71 Z1994 71),Z2598⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2784,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z1000 84),Z3708,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1571,Z4117,Z1571,Z1571⟩,(R Z2220 u123 123)⟩,⟨⟨Z472,Z2908,Z472,Z472⟩,⟨Z1198,Z3879,Z1198,Z1198⟩,Z1727,Z2336⟩,⟨⟨Z612,(R u64 Z3220 64),Z612,Z612⟩,⟨Z1346,Z3959,Z1346,Z1346⟩,Z1849,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u1 Z804 1),Z3439,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1471,Z4031,Z1471,Z1471⟩,Z2049,Z2636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z875 84),Z3522,(R u84 Z875 84),(R u84 Z875 84)⟩,⟨Z1508,Z4068,Z1508,Z1508⟩,(R u121 Z2106 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2812,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3763,Z1057,Z1057⟩,⟨Z1615,Z4139,Z1615,Z1615⟩,(R u112 Z2256 112)⟩,⟨⟨Z513,(R u57 Z3001 57),Z513,Z513⟩,⟨(R u121 Z1255 121),Z3911,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1774,(R u112 Z2369 112)⟩,⟨⟨(R u70 Z667 70),Z3317,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1382,Z3983,Z1382,Z1382⟩,(R u6 Z1918 6),Z2545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z2691 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z926 84),Z3582,(R u84 Z926 84),(R u84 Z926 84)⟩,⟨Z1528,Z4086,Z1528,Z1528⟩,(R Z2140 u58 58)⟩,⟨⟨(R u65 Z405 65),Z2845,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3816,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u1 Z1649 1),Z4162,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2279⟩,⟨⟨Z550,Z3098,Z550,Z550⟩,⟨(R Z1292 u58 58),(R Z3929 u53 53),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1809,(R u112 Z2412 112)⟩,⟨⟨(R u71 Z714 71),Z3341,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1411,Z4001,Z1411,Z1411⟩,Z1958,Z2577⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2764,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z985 84),Z3642,(R u84 Z985 84),(R u84 Z985 84)⟩,⟨Z1552,Z4103,Z1552,Z1552⟩,Z2193⟩,⟨⟨Z450,Z2882,Z450,Z450⟩,⟨(R u71 Z1150 71),Z3860,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1699,Z2315⟩,⟨⟨Z578,(R u64 Z3173 64),Z578,Z578⟩,⟨(R Z1321 u122 122),Z3947,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1833,(R u112 Z2465 112)⟩,⟨⟨(R u112 Z769 112),Z3390,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1450,Z4018,Z1450,Z1450⟩,(R u71 Z2002 71),Z2613⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2788,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z3715,Z1004,Z1004⟩,⟨Z1576,Z4121,Z1576,Z1576⟩,Z2225⟩,⟨⟨Z478,(R u57 Z2919 57),Z478,Z478⟩,⟨(R u84 Z1207 84),Z3883,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1736,Z2348⟩,⟨⟨Z619,(R (R (R Z3258 u123 123) u125 125) u128 128),Z619,Z619⟩,⟨Z1350,Z3965,Z1350,Z1350⟩,Z1863,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z824 65),Z3446,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1478 u125 125),Z4051,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2064,Z2643⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2679,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z882 84),Z3564,(R u84 Z882 84),(R u84 Z882 84)⟩,⟨Z1512,Z4073,Z1512,Z1512⟩,Z2117⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z2830 u53 53),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z3778,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1625,Z4150,Z1625,Z1625⟩,(R u112 Z2260 112)⟩,⟨⟨Z522,(R u57 Z3011 57),Z522,Z522⟩,⟨(R u121 Z1261 121),Z3915,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1780,Z2380⟩,⟨⟨(R u70 Z674 70),Z3321,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1391,Z3987,Z1391,Z1391⟩,(R u6 Z1925 6),Z2553⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2727,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z933 84),Z3595,(R u84 Z933 84),(R u84 Z933 84)⟩,⟨Z1534,Z4090,Z1534,Z1534⟩,Z2154⟩,⟨⟨(R u65 Z412 65),Z2850,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),Z3825,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨(R u65 Z1670 65),Z4166,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2292⟩,⟨⟨Z554,(R (R Z3102 u122 122) u123 123),Z554,Z554⟩,⟨Z1296,Z3933,Z1296,Z1296⟩,Z1821,(R u112 Z2416 112)⟩,⟨⟨(R u71 Z723 71),Z3359,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u84 Z1415 84),(R Z4005 u53 53),(R u84 Z1415 84),(R u84 Z1415 84)⟩,(R u7 Z1971 7),Z2586⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2770,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z989 84),Z3658,(R u84 Z989 84),(R u84 Z989 84)⟩,⟨Z1562,(R Z4108 u53 53),Z1562,Z1562⟩,Z2197⟩,⟨⟨Z457,Z2891,Z457,Z457⟩,⟨(R u71 Z1156 71),Z3864,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1707,Z2324⟩,⟨⟨Z590,(R (R (R Z3205 u122 122) u125 125) u128 128),Z590,Z590⟩,⟨Z1332,Z3951,Z1332,Z1332⟩,Z1838,(R u112 Z2472 112)⟩,⟨⟨Z777,Z3422,Z777,Z777⟩,⟨Z1456,Z4022,Z1456,Z1456⟩,Z2011,Z2619⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2793,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z3721,Z1032,Z1032⟩,⟨Z1582,Z4126,Z1582,Z1582⟩,Z2232⟩,⟨⟨Z490,(R u57 Z2923 57),Z490,Z490⟩,⟨(R u57 Z1223 57),Z3897,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1744,(R u112 Z2356 112)⟩,⟨⟨(R Z628 u69 69),(R (R Z3263 u123 123) u125 125),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1360,(R Z3969 u53 53),Z1360,Z1360⟩,Z1883,(R Z2511 u53 53)⟩,⟨⟨(R u65 Z832 65),Z3473,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1482,Z4056,Z1482,Z1482⟩,(R u57 Z2074 57),Z2647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
