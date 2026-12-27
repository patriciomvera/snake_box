import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3260675) (lf 548883) (lf 548883)) (node (lf 11879686309) (lf 105564391079976) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 1843297)) (node (node (lf 116560313417877) (lf 3359031) (lf 116560313417877) (lf 116560313417877)) (node (lf 103916265447573) (lf 136352327729216) (lf 103916265447573) (lf 103916265447573)) (lf 14027448519) (lf 7584129065)) (node (node (lf 12684894365) (lf 3359083) (lf 12684894365) (lf 12684894365)) (node (lf 7084382990303170461848) (lf 138554572243056) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 122609976631495) (lf 69826438324327)) (node (node (lf 15369347237) (lf 15033171975) (lf 15369347237) (lf 15369347237)) (lf 69823216672815) (lf 68725987057693) (lf 16712130777))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (lf 110514274869385) (lf 15101304993)) (node (node (lf 117659959230615) (lf 3457347) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (lf 101553901283135817486237712) (lf 131407411962059)) (node (node (lf 14966595743) (lf 3473785) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 136904298930391) (lf 131407411994831)) (node (node (lf 100617059377319) (lf 12482723857) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 139103322218701) (lf 1711436585126035516))) (node (node (node (lf 1302673) (lf 3211543) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 117659958689846) (lf 35737416605737) (lf 35737416605737)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 119309428007063) (lf 3342673) (lf 119309428007063) (lf 119309428007063)) (node (lf 66524816023607) (lf 139652339056726) (lf 66524816023607) (lf 66524816023607)) (lf 119861130461395) (lf 68726792429613)) (node (node (lf 87045020344130017658339344) (lf 3506559) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187757) (lf 8265118743802991411352) (lf 7584194641)) (node (node (lf 6789194545579406164104) (lf 15435874321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953575609) (lf 69825498701911) (lf 1148553160883421374))) (node (node (node (lf 1543675923) (lf 3227941) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 125356808634426) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906480331) (lf 1071983720075411622)) (node (node (lf 120409073901723) (lf 3342685) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297269) (lf 126459138850916) (lf 136901614297269) (lf 136901614297269)) (lf 990910679573217428) (lf 139104127590605)) (node (node (lf 1859749) (lf 15704342533) (lf 1859749) (lf 1859749)) (lf 9298023808194401697964) (lf 999920078253867162) (lf 1859763)) (node (node (lf 129205167055019) (lf 105563317338136) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 123710025162911) (lf 16980385985)))) (node (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 15906218149) (lf 119858042454056) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 53332555735073)) (node (node (lf 47830836387863) (lf 3506487) (lf 47830836387863) (lf 47830836387863)) (node (lf 828761849185206420) (lf 117661166649416) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972619) (lf 8121098313)) (node (node (lf 14832607389) (lf 3285391) (lf 14832607389) (lf 14832607389)) (node (lf 9150449853405299277976) (lf 139654889193596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 135804116066455) (lf 110620845065368920025317422)) (node (node (lf 125906229469349) (lf 16107044871) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405471) (lf 123709890978005) (lf 1040509))) (node (node (node (lf 9887797121271134814212) (lf 3162383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819243183) (lf 123157382692916) (lf 12819243183) (lf 12819243183)) (lf 114912455598217) (lf 8302034753247350751392)) (node (node (lf 18143619768341) (lf 3342661) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 131955623329876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 132506252353743) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 3195259) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 136903762043033) (lf 140203773452495)) (node (node (lf 15503581351) (lf 13422362641) (lf 15503581351) (lf 15503581351)) (lf 9371810785588751548574) (lf 9298167940976811344076) (lf 139104127525053))) (node (node (node (lf 1695903) (lf 3408153) (lf 1695903) (lf 1695903)) (node (lf 97318524526761) (lf 126456051843126) (lf 97318524526761) (lf 97318524526761)) (lf 128656686547147) (lf 1062975421309026468)) (node (node (lf 119309428007061) (lf 3473749) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542169) (lf 128657491050586) (lf 35737953542169) (lf 35737953542169)) (lf 186922681532436) (lf 132507057873101)) (node (node (lf 123705863954585) (lf 11274616837) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 1794139) (lf 16175194349)) (node (node (lf 828759099802173576) (lf 16107044881) (lf 828759099802173576) (lf 828759099802173576)) (lf 12953559217) (lf 52232909938767) (lf 17114833089))) (node (node (node (lf 29139004497941) (lf 3227943) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (lf 14832738501) (lf 7584145509)) (node (node (lf 119859250970779) (lf 3408225) (lf 119859250970779) (lf 119859250970779)) (node (lf 136901614297257) (lf 138553766936676) (lf 136901614297257) (lf 136901614297257)) (lf 1761367) (lf 8855504637150434525356)) (node (node (lf 1466539) (lf 17046683653) (lf 1466539) (lf 1466539)) (lf 9298023808193998979228) (lf 1810525) (lf 16712130791)) (node (node (lf 3288703019) (lf 119856968712216) (lf 3288703019) (lf 3288703019)) (lf 125907840344261) (lf 140202699612375) (lf 16175079617)))) (node (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 128654135607336) (lf 3288719403) (lf 3288719403)) (lf 126457663258823) (lf 1585320401323032608)) (node (node (lf 84022336846697872777953286) (lf 3350935) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 126457259802696) (lf 34638307581975) (lf 34638307581975)) (lf 16040845519) (lf 13282196221107966115880)) (node (node (lf 6375612447) (lf 3482023) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 9076770979996205891734) (lf 132507192090831)) (node (node (lf 30239724216359) (lf 10200743953) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117047) (lf 121510733455565) (lf 1040491))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 16040452267) (lf 131953475846196) (lf 16040452267) (lf 16040452267)) (lf 936859236700815496) (lf 15772475619)) (node (node (lf 10330428900450345582600) (lf 3375433) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9076653868811560468630) (lf 119861129461846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 132506252353737) (lf 62129722712165)) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 136903762026697) (lf 8855513644349823500462)) (node (node (lf 1384489) (lf 14362001425) (lf 1384489) (lf 1384489)) (lf 35738356260897) (lf 9298154428528259072156) (lf 1720444884026638398))) (node (node (node (lf 139273) (lf 3162395) (lf 139273) (lf 139273)) (node (lf 132503030849705) (lf 138550679928886) (lf 132503030849705) (lf 132503030849705)) (lf 5436448837) (lf 6912794663)) (node (node (lf 7969822186296669536392) (lf 3408215) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279119897) (lf 139652607492186) (lf 66524279119897) (lf 66524279119897)) (lf 119311307530389) (lf 130307900350637)) (node (node (lf 7084274890716363292816) (lf 12885426181) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 121510733439179) (lf 16175177937)) (node (node (lf 11745468587) (lf 16912449553) (lf 11745468587) (lf 11745468587)) (lf 4765294659) (lf 69825364418591) (lf 17114734817))) (node (node (node (lf 83417800140907063963435012) (lf 3195179) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 116561118134336) (lf 1532083) (lf 1532083)) (lf 1695823) (lf 8121098343)) (node (node (lf 4093878293) (lf 3514795) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184565) (lf 136354877866086) (lf 136902151184565) (lf 136902151184565)) (lf 188022797295638) (lf 1957999)) (node (node (lf 29140078370853) (lf 12080021511) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 53332555816989) (lf 17114783959)) (node (node (lf 7315267629) (lf 128653061865496) (lf 7315267629) (lf 7315267629)) (lf 125358017413317) (lf 140202699579599) (lf 1144052859925168320)))) (node (node (node (node (lf 110512261243017) (lf 3293449) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154468903) (lf 139649252048936) (lf 3154468903) (lf 3154468903)) (lf 5436416069) (lf 15101321433)) (node (node (lf 118209782161559) (lf 3473729) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579666835849238) (lf 138551887888456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 62128917192783) (lf 13355938164705535279146)) (node (node (lf 6375858207) (lf 3375481) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 119311441764553) (lf 132507192058031)) (node (node (lf 10847144907794660253702) (lf 12080021521) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 105015911309471) (lf 139103053766813) (lf 876603))) (node (node (node (lf 253969) (lf 3227925) (lf 253969) (lf 253969)) (node (lf 8781505959783715651750) (lf 102266795671606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1663051) (lf 6778560549)) (node (node (lf 119307280507029) (lf 3195211) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772813337) (lf 128657222615126) (lf 31339772813337) (lf 31339772813337)) (lf 8855446076609906933904) (lf 68727060930661)) (node (node (lf 35736342732825) (lf 3359103) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311901) (lf 123709622395033) (lf 1974385)) (node (node (lf 97318121824421) (lf 15033171985) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779502624) (lf 53332690034767) (lf 17114718431))) (node (node (node (lf 1187977) (lf 3211553) (lf 1187977) (lf 1187977)) (node (lf 132504104607917) (lf 116560715481146) (lf 132504104607917) (lf 132504104607917)) (lf 100344827939109294114947140) (lf 131407143526567)) (node (node (lf 10404368998033204142098) (lf 3539287) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279021593) (lf 131956428636256) (lf 66524279021593) (lf 66524279021593)) (lf 121510599237781) (lf 132507057823949)) (node (node (lf 8265006124671490523280) (lf 14630469637) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472861) (lf 122610245066907) (lf 2023651)) (node (node (lf 15772000427) (lf 92369177608216) (lf 15772000427) (lf 15772000427)) (lf 1613893) (lf 140202833862875) (lf 16980582625))) (node (node (node (lf 117110136348821) (lf 3391797) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387141674337476628) (lf 125357211287616) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6375989319) (lf 8121016361)) (node (node (lf 10537361557) (lf 3424615) (lf 10537361557) (lf 10537361557)) (node (lf 106115288604825) (lf 136355146301546) (lf 106115288604825) (lf 106115288604825)) (lf 119311441748167) (lf 69826572574823)) (node (node (lf 11611218085) (lf 13422362631) (lf 11611218085) (lf 11611218085)) (lf 69823350956087) (lf 53332555767885) (lf 16577650871)) (node (node (lf 11879686315) (lf 139648178307096) (lf 11879686315) (lf 11879686315)) (lf 47833655337027) (lf 9371954918371161194654) (lf 3187075))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3326211) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 12685025453) (lf 109962437656616) (lf 12685025453) (lf 12685025453)) (lf 56630687948871) (lf 53332690051153)) (node (node (lf 1237015) (lf 3408183) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 138551351017536) (lf 103915996881045) (lf 103915996881045)) (lf 14966989007) (lf 8121000009)) (node (node (lf 14832378013) (lf 3391851) (lf 14832378013) (lf 14832378013)) (node (lf 9150449853405433594024) (lf 139654083887216) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 122609976631447) (lf 61030076833839)) (node (node (lf 15369412773) (lf 15301640199) (lf 15369412773) (lf 15369412773)) (lf 69823216672799) (lf 68725718556749) (lf 16712130745))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 91277957943850287122169894) (lf 116560312827956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 114912455614601) (lf 15101272273)) (node (node (lf 963870386419859607) (lf 3178821) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015642841255) (lf 125358553464916) (lf 105015642841255) (lf 105015642841255)) (lf 114912858317001) (lf 131407411765419)) (node (node (lf 10671579287) (lf 3506553) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 123709622509721) (lf 131407411994799)) (node (node (lf 127005338443943) (lf 12483436602) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833759) (lf 139103322218653) (lf 16980484317))) (node (node (node (lf 1433745) (lf 3227927) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 119858981978166) (lf 62126769446957) (lf 62126769446957)) (lf 129207314784459) (lf 129757741859012)) (node (node (lf 88520954912905) (lf 3375445) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279136297) (lf 123159932829786) (lf 66524279136297) (lf 66524279136297)) (lf 1744981) (lf 110016382146554406048989228)) (node (node (lf 87046200935750735069642768) (lf 3539327) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187741) (lf 9150593986187843240088) (lf 7584194609)) (node (node (lf 828759099802173604) (lf 15436226662) (lf 828759099802173604) (lf 828759099802173604)) (lf 12953575601) (lf 53332690001951) (lf 17114833145))) (node (node (node (lf 1812127763) (lf 3309861) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497287824) (lf 126456320278586) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027432133) (lf 1108012517094375590)) (node (node (lf 102265185861787) (lf 3318163) (lf 102265185861787) (lf 102265185861787)) (node (lf 106115288719529) (lf 128658162139236) (lf 106115288719529) (lf 106115288719529)) (lf 972894631594852500) (lf 139104127590573)) (node (node (lf 1400999) (lf 16107044869) (lf 1400999) (lf 1400999)) (lf 9298023808194401697948) (lf 999920078253801626) (lf 1728691)) (node (node (lf 15772115115) (lf 109961363914776) (lf 15772115115) (lf 15772115115)) (lf 55531042086981) (lf 140202833862863) (lf 16712081633)))) (node (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 15906349229) (lf 123156577386536) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 1585320401457348688)) (node (node (lf 47832447000599) (lf 3522871) (lf 47832447000599) (lf 47832447000599)) (node (lf 846776247694688404) (lf 119860189937736) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714443) (lf 8121098281)) (node (node (lf 8117414157133615939732) (lf 3309935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 9076798002144061571270) (lf 110621361578709332567638062)) (node (node (lf 125906229502117) (lf 16643981319) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117051) (lf 123709890977997) (lf 1024107))) (node (node (node (lf 1286289) (lf 3211535) (lf 1286289) (lf 1286289)) (node (lf 16040468655) (lf 125356405981236) (lf 16040468655) (lf 16040468655)) (lf 119311039013001) (lf 15504023779)) (node (node (lf 10330428900450345598996) (lf 3162439) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361651925142) (lf 136353669906516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709085556937) (lf 1062978719843958954)) (node (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 123709622493385) (lf 140203773452463)) (node (node (lf 15503646887) (lf 13422960712) (lf 15503646887) (lf 15503646887)) (lf 9371810785588751483038) (lf 8265136760400524181660) (lf 139104060407996))) (node (node (node (lf 1695919) (lf 3424537) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 128655075131446) (lf 106114751783085) (lf 106114751783085)) (lf 128657491869899) (lf 129757741613220)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023605) (lf 131956025983066) (lf 66524816023605) (lf 66524816023605)) (lf 1531274456545656852) (lf 132507057873069)) (node (node (lf 106113677893785) (lf 12080021509) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021045) (lf 12765570287955624935450) (lf 132507192107217)) (node (node (lf 828759099802157192) (lf 16107315312) (lf 828759099802157192) (lf 828759099802157192)) (lf 12953559201) (lf 69825364451415) (lf 17114800369))) (node (node (node (lf 46731190542357) (lf 3309863) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 138550948364346) (lf 1482931) (lf 1482931)) (lf 15906480325) (lf 8121016421)) (node (node (lf 1286173) (lf 3440993) (lf 1286173) (lf 1286173)) (node (lf 136901614297241) (lf 139653278580836) (lf 136901614297241) (lf 136901614297241)) (lf 52232641372183) (lf 9298240007368015970476)) (node (node (lf 1859755) (lf 1187847) (lf 1859755) (lf 1859755)) (lf 1564735) (lf 53332555817045) (lf 16712130775)) (node (node (lf 4094009387) (lf 123155503644696) (lf 4094009387) (lf 4094009387)) (lf 125908377215173) (lf 122610245099679) (lf 1144052860462170336)))) (node (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 131952670539816) (lf 3288719399) (lf 3288719399)) (lf 126458200178887) (lf 123710025212121)) (node (node (lf 84023517438318590189256710) (lf 3375425) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1396149973103861798) (lf 128656283091016) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8781650092566125297862) (lf 13282196226605524254760)) (node (node (lf 2080595991) (lf 3506545) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 9076798002144061472918) (lf 132507192090799)) (node (node (lf 56628540153895) (lf 10201735192) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117039) (lf 139103053766869) (lf 1040475))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 12819226791) (lf 136351522422836) (lf 12819226791) (lf 12819226791)) (lf 972888033719779464) (lf 1892579)) (node (node (lf 88520954929301) (lf 3408201) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (lf 8265082710607389065360) (lf 68727060930667)) (node (node (lf 35736342749209) (lf 3441021) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977629) (lf 119311307448473) (lf 9372026984762365821102)) (node (node (lf 2751782921) (lf 14362484822) (lf 2751782921) (lf 2751782921)) (lf 35738356162593) (lf 9298167940976408625308) (lf 17114783983))) (node (node (node (lf 270353) (lf 3195163) (lf 270353) (lf 270353)) (node (lf 132504104607919) (lf 139650191573046) (lf 132504104607919) (lf 132504104607919)) (lf 6241787981) (lf 61029808136231)) (node (node (lf 7969822190145161576584) (lf 3424599) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953443865) (lf 125359358771296) (lf 35737953443865) (lf 35737953443865)) (lf 121510330785989) (lf 139104127639757)) (node (node (lf 8264866511433774596240) (lf 13422362629) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138589) (lf 121510733439131) (lf 16175177905)) (node (node (lf 102816082665643) (lf 16912621692) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 105785658228184424664121374) (lf 17114734785))) (node (node (node (lf 99516339658901) (lf 3457327) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 117660629778496) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 7584145481)) (node (node (lf 6241361941) (lf 3539297) (lf 6241361941) (lf 6241361941)) (node (lf 101716973658265) (lf 138553901154406) (lf 101716973658265) (lf 101716973658265)) (lf 188022327394326) (lf 62129856929895)) (node (node (lf 55528894308389) (lf 12214255623) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 51133398294605) (lf 17114783927)) (node (node (lf 4094009381) (lf 131951596797976) (lf 4094009381) (lf 4094009381)) (lf 125358554284229) (lf 140202699579551) (lf 1144050660901912768)))) (node (node (node (node (lf 92369178460297) (lf 3326217) (lf 92369178460297) (lf 92369178460297)) (node (lf 7449468971) (lf 100067638165556) (lf 7449468971) (lf 7449468971)) (lf 12101424440460528091144) (lf 15101321425)) (node (node (lf 118209782210711) (lf 3522881) (lf 118209782210711) (lf 118209782210711)) (node (lf 1396149973036613654) (lf 139651399532616) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 53331750395977) (lf 131407546245323)) (node (node (lf 10805829787) (lf 3408249) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 136903762043093) (lf 140203907735759)) (node (node (lf 11745435815) (lf 12080783412) (lf 11745435815) (lf 11745435815)) (lf 140200551866551) (lf 123709890928845) (lf 745531))) (node (node (node (lf 385041) (lf 3277077) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (lf 58829040083011) (lf 1603340847750348836)) (node (node (lf 88520954929289) (lf 3440973) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524279136309) (lf 131955757547606) (lf 66524279136309) (lf 66524279136309)) (lf 14430150867) (lf 68727060930637)) (node (node (lf 53328528777241) (lf 3383707) (lf 53328528777241) (lf 53328528777241)) (lf 95509714830349899919622172) (lf 136904298930329) (lf 7584211053)) (node (node (lf 101716168335497) (lf 15033573472) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238511067168) (lf 69825498701915) (lf 17114718399))) (node (node (node (lf 1319057) (lf 3244321) (lf 1319057) (lf 1319057)) (node (lf 132504104607913) (lf 117660227125306) (lf 132504104607913) (lf 132504104607913)) (lf 14027432139) (lf 135805726941383)) (node (node (lf 102815008792731) (lf 3359067) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288719541) (lf 136354475212896) (lf 106115288719541) (lf 106115288719541)) (lf 119311307415701) (lf 132507057823917)) (node (node (lf 1368229) (lf 15033171973) (lf 1368229) (lf 1368229)) (lf 139100905971885) (lf 122610245001371) (lf 2023635)) (node (node (lf 129205167038635) (lf 98966247473176) (lf 129205167038635) (lf 129205167038635)) (lf 46734143692867) (lf 123710025195679) (lf 16980582593))) (node (node (node (lf 98966516727957) (lf 3424565) (lf 98966516727957) (lf 98966516727957)) (node (lf 1387139475112755220) (lf 126456722931776) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7449731143) (lf 6912811049)) (node (node (lf 12684861595) (lf 3457383) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184553) (lf 138554169589866) (lf 136902151184553) (lf 136902151184553)) (lf 122610110881991) (lf 62129856897103)) (node (node (lf 12148088997) (lf 14227767303) (lf 12148088997) (lf 12148088997)) (lf 69823350956079) (lf 68725987057749) (lf 9372063017957162926262)) (node (node (lf 11611234469) (lf 98967321215016) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 9371954918371161129118) (lf 3195139))))) (node (node (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 15906250925) (lf 116559507521576) (lf 15906250925) (lf 15906250925)) (lf 98531217785703672605851654) (lf 53332690051105)) (node (node (lf 47830433718291) (lf 3424567) (lf 47830433718291) (lf 47830433718291)) (node (lf 846777897163571364) (lf 139650862661696) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040730831) (lf 8120999977)) (node (node (lf 12684861589) (lf 3441003) (lf 12684861589) (lf 12684861589)) (node (lf 9150449853405433594008) (lf 138555109113976) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 118211661586583) (lf 69826438291535)) (node (node (lf 99517413531813) (lf 15435874311) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405495) (lf 105181121531399715726917660) (lf 16711884985))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 11879702699) (lf 117659824472116) (lf 11879702699) (lf 11879702699)) (lf 119310502125705) (lf 15101272225)) (node (node (lf 117659959279767) (lf 3227973) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015642742935) (lf 126458065109076) (lf 105015642742935) (lf 105015642742935)) (lf 123709085573321) (lf 1071986469458690250)) (node (node (lf 12819095707) (lf 3539321) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 136903762043081) (lf 140203773485263)) (node (node (lf 127005875314855) (lf 12885426193) (lf 127005875314855) (lf 127005875314855)) (lf 7084410014100092207262) (lf 139103053717709) (lf 16980484285))) (node (node (node (lf 1695889) (lf 3277079) (lf 1695889) (lf 1695889)) (node (lf 62126769446953) (lf 123157516910646) (lf 62126769446953) (lf 62126769446953)) (lf 129207314800843) (lf 129757741858980)) (node (node (lf 101715094446217) (lf 3391829) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279136281) (lf 125358956118106) (lf 66524279136281) (lf 66524279136281)) (lf 186923151433796) (lf 132507057873125)) (node (node (lf 123705863954589) (lf 1187845) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472891) (lf 9150593986187843141784) (lf 7583965233)) (node (node (lf 792726454291169416) (lf 15704342545) (lf 792726454291169416) (lf 792726454291169416)) (lf 12953575585) (lf 69825498701903) (lf 17114833137))) (node (node (node (lf 1220629) (lf 3162407) (lf 1220629) (lf 1220629)) (node (lf 8855301943827363070096) (lf 128655343566906) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14832771277) (lf 1108016365720617126)) (node (node (lf 119857371906203) (lf 3342687) (lf 119857371906203) (lf 119857371906203)) (node (lf 106115288719513) (lf 131956697071716) (lf 106115288719513) (lf 106115288719513)) (lf 990909030104334484) (lf 9298240007368016167116)) (node (node (lf 1466535) (lf 16643981317) (lf 1466535) (lf 1466535)) (lf 9298023808194401632412) (lf 990912328639266970) (lf 135255098540210)) (node (node (lf 1053944579064430763) (lf 116558433779736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681079912863791333380) (lf 140202833862815) (lf 16712081601)))) (node (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 125355600674856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023109831) (lf 1585320401457348640)) (node (node (lf 47832446984211) (lf 3391803) (lf 47832446984211) (lf 47832446984211)) (node (lf 846777897163456660) (lf 123158724870216) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972615) (lf 7583899689)) (node (node (lf 1302559) (lf 3342703) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 8191327264458147414166) (lf 132507192090855)) (node (node (lf 1026919682631073957) (lf 16912449543) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691372719) (lf 139103322218715) (lf 1024091))) (node (node (node (lf 1417361) (lf 3244303) (lf 1417361) (lf 1417361)) (node (lf 11745452199) (lf 126455917625396) (lf 11745452199) (lf 11745452199)) (lf 972891882211819716) (lf 15772459235)) (node (node (lf 10330428896601853558792) (lf 3227975) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076626847213796245654) (lf 138552693194836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 132505178579145) (lf 1071985919098699946)) (node (node (lf 14966841503) (lf 3375485) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 136904298930389) (lf 9372026984762366017742)) (node (node (lf 127005875364007) (lf 14227767313) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588483047582) (lf 9298167940976811344028) (lf 2089087))) (node (node (node (lf 113261375897744) (lf 3490073) (lf 113261375897744) (lf 113261375897744)) (node (lf 132503030849709) (lf 131953610063926) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 1892455)) (node (node (lf 7969714099905612644488) (lf 3539285) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638497305) (lf 136354072559706) (lf 31339638497305) (lf 31339638497305)) (lf 1531274456545656852) (lf 139104127639781)) (node (node (lf 123705863938201) (lf 12214255621) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 122610379350219) (lf 16175194321)) (node (node (lf 1400875) (lf 16643981329) (lf 1400875) (lf 1400875)) (lf 12953526433) (lf 52232909938719) (lf 17114800353))) (node (node (node (lf 46732801155093) (lf 3408169) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 139650460008506) (lf 12550856883) (lf 12550856883)) (lf 15906611405) (lf 6913040457)) (node (node (lf 2214830101) (lf 3473761) (lf 2214830101) (lf 2214830101)) (node (lf 106115288703145) (lf 128658296356966) (lf 106115288703145) (lf 106115288703145)) (lf 188022797295686) (lf 9298226494919463764140)) (node (node (lf 1017911383730471076) (lf 10200743943) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 35738356244535) (lf 53332555817037) (lf 16712130743)) (node (node (lf 3288703013) (lf 125354526933016) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 140202699612367) (lf 1144052860462170304)))) (node (node (node (node (lf 1122313) (lf 3211529) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 136350717116456) (lf 4228259887) (lf 4228259887)) (lf 1646665) (lf 15101321437)) (node (node (lf 100615985504407) (lf 3408193) (lf 100615985504407) (lf 100615985504407)) (node (lf 1396149973103861782) (lf 131954818023496) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1712209) (lf 1925227)) (node (node (lf 4228112407) (lf 3539313) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 9076798001593970114710) (lf 140203907735783)) (node (node (lf 56628540203047) (lf 11274616849) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117023) (lf 121510733455517) (lf 1040443))) (node (node (node (lf 1679533) (lf 3178773) (lf 1679533) (lf 1679533)) (node (lf 16040452263) (lf 138550545711156) (lf 16040452263) (lf 16040452263)) (lf 972891882211819656) (lf 1925347)) (node (node (lf 84122774184073) (lf 3457353) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558581) (lf 125358687682646) (lf 35737953558581) (lf 35737953558581)) (lf 8855378520966094717072) (lf 62129722712141)) (node (node (lf 53328528793625) (lf 3506557) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311925) (lf 136903762026649) (lf 9372026984762097385646)) (node (node (lf 2751766537) (lf 14630469649) (lf 2751766537) (lf 2751766537)) (lf 11806208975238779568176) (lf 1826911) (lf 17114783967))) (node (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (node (lf 106114751766697) (lf 105565599039546) (lf 106114751766697) (lf 106114751766697)) (lf 6241755205) (lf 1612349146650951718)) (node (node (lf 7969822190145161560200) (lf 3473751) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524816023593) (lf 126458870415456) (lf 66524816023593) (lf 66524816023593)) (lf 121510330785941) (lf 139104127639725)) (node (node (lf 8265006124671624773776) (lf 14227767301) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 121510733373595) (lf 16174948529)) (node (node (lf 129204361732267) (lf 17046683665) (lf 129204361732267) (lf 129204361732267)) (lf 5033746499) (lf 123710025195735) (lf 17114603713))) (node (node (node (lf 117108525703317) (lf 3309873) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538661720085) (lf 119859653066816) (lf 33538661720085) (lf 33538661720085)) (lf 6376005711) (lf 7584145449)) (node (node (lf 6241624093) (lf 3391845) (lf 6241624093) (lf 6241624093)) (node (lf 136901614280873) (lf 139653412798566) (lf 136901614280873) (lf 136901614280873)) (lf 1540282755446259734) (lf 69826572574827)) (node (node (lf 55528894341157) (lf 12482723847) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211759) (lf 68725718605909) (lf 16577781975)) (node (node (lf 7315234853) (lf 136349643374616) (lf 7315234853) (lf 7315234853)) (lf 125358554316997) (lf 9371954918371161194702) (lf 1135043461647171776)))) (node (node (node (node (lf 109961364504713) (lf 3178765) (lf 109961364504713) (lf 109961364504713)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 114912455614661) (lf 15101305049)) (node (node (lf 100066162573463) (lf 3547567) (lf 100066162573463) (lf 100066162573463)) (node (lf 101717107957911) (lf 117661971955796) (lf 101717107957911) (lf 101717107957911)) (lf 62128917192781) (lf 131407546245291)) (node (node (lf 10805829783) (lf 3424633) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 119311441764505) (lf 140203907735727)) (node (node (lf 12282306727) (lf 12214255633) (lf 12282306727) (lf 12282306727)) (lf 140200551866543) (lf 139103322218709) (lf 13946306041454304903226))) (node (node (node (lf 647185) (lf 3326229) (lf 647185) (lf 647185)) (node (lf 35737416622121) (lf 109963377180726) (lf 35737416622121) (lf 35737416622121)) (lf 12175256455500821782594) (lf 130307497681093)) (node (node (lf 101715094462601) (lf 3178833) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558569) (lf 136353804124246) (lf 35737953558569) (lf 35737953558569)) (lf 14698586323) (lf 68727060930605)) (node (node (lf 53330676293661) (lf 3441023) (lf 53330676293661) (lf 53330676293661)) (lf 95509714816837451367415836) (lf 136903761928345) (lf 62129856946225)) (node (node (lf 101716705222821) (lf 15301640209) (lf 101716705222821) (lf 101716705222821)) (lf 11806208974138999439392) (lf 53332690034719) (lf 17114587327))) (node (node (node (lf 1450129) (lf 3277089) (lf 1450129) (lf 1450129)) (node (lf 7084346957107568115856) (lf 119859250413626) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13758980293) (lf 1108016365720846534)) (node (node (lf 120407194837147) (lf 3178845) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107974313) (lf 138553498501216) (lf 101717107974313) (lf 101717107974313)) (lf 121510330671253) (lf 139104396091597)) (node (node (lf 1400997) (lf 15301640197) (lf 1400997) (lf 1400997)) (lf 139100905971869) (lf 120410684874907) (lf 2023603)) (node (node (lf 12550791339) (lf 100065759117336) (lf 12550791339) (lf 12550791339)) (lf 46734412128323) (lf 123710025162959) (lf 16980517089))) (node (node (node (lf 116558702772373) (lf 3506485) (lf 116558702772373) (lf 116558702772373)) (node (lf 1387141674136010772) (lf 128655746220096) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7449862223) (lf 8121098341)) (node (node (lf 14832345243) (lf 3211625) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184537) (lf 139653681234026) (lf 136902151184537) (lf 136902151184537)) (lf 135804653084887) (lf 62129856897071)) (node (node (lf 15369314469) (lf 14362001415) (lf 15369314469) (lf 15369314469)) (lf 69823350956063) (lf 53332555767837) (lf 2039929)) (node (node (lf 12684992683) (lf 100066832859176) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 9371954918370892693662) (lf 3219847))))) (node (node (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 12684992677) (lf 117659019165736) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 30238650343447) (lf 3473719) (lf 30238650343447) (lf 30238650343447)) (node (lf 846777897163571348) (lf 116561655005256) (lf 846777897163571348) (lf 846777897163571348)) (lf 13893198023) (lf 6778593321)) (node (node (lf 14832345237) (lf 3342701) (lf 14832345237) (lf 14832345237)) (node (lf 9150449853405433495704) (lf 139654620758136) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 122609976533143) (lf 69826438291503)) (node (node (lf 125905692598437) (lf 15704342535) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405487) (lf 105181121517887267174711324) (lf 136905708208312))) (node (node (node (lf 630829) (lf 3326221) (lf 630829) (lf 630829)) (node (lf 11879702695) (lf 119858847760436) (lf 11879702695) (lf 11879702695)) (lf 119311039013061) (lf 15101206689)) (node (node (lf 1253401) (lf 3293509) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 128657088397396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 132505178595529) (lf 1071986469458690218)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 119311441666201) (lf 140203773485231)) (node (node (lf 12282355879) (lf 12886089792) (lf 12282355879) (lf 12282355879)) (lf 9371810785588751548590) (lf 139103053717661) (lf 16980353213))) (node (node (node (lf 1433759) (lf 3375385) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 125356540198966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119860593524939) (lf 125909249589412)) (node (node (lf 119307280490633) (lf 3424597) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542185) (lf 126458467762266) (lf 35737953542185) (lf 35737953542185)) (lf 186923151433748) (lf 139104396091627)) (node (node (lf 106113677910169) (lf 10200743941) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 9150593986187708924056) (lf 13577312605488510795824)) (node (node (lf 828755251310133384) (lf 15704662122) (lf 828755251310133384) (lf 828755251310133384)) (lf 12953559225) (lf 69825498701855) (lf 17114833121))) (node (node (node (lf 46732801122323) (lf 3211559) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 131953878499386) (lf 12282405043) (lf 12282405043)) (lf 15906513101) (lf 9076870067985174806694)) (node (node (lf 119859250954395) (lf 3375457) (lf 119859250954395) (lf 119859250954395)) (node (lf 101717107875993) (lf 136354743648356) (lf 101717107875993) (lf 101717107875993)) (lf 990910679573102740) (lf 9298240007368016167084)) (node (node (lf 1859751) (lf 16912449541) (lf 1859751) (lf 1859751)) (lf 9298010295745849426076) (lf 999919527894007962) (lf 17114800375)) (node (node (lf 1417261) (lf 117657945423896) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 122610245099727) (lf 16711950529)))) (node (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 126455112319016) (lf 1433647) (lf 1433647)) (lf 117661570236615) (lf 1585320401457250336)) (node (node (lf 47832447049751) (lf 3277117) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 125357748158536) (lf 1499191) (lf 1499191)) (lf 16040714439) (lf 8120770601)) (node (node (lf 2214846487) (lf 3457393) (lf 2214846487) (lf 2214846487)) (lf 105016045559979) (lf 9076798002144061571222) (lf 140203907735787)) (node (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 123709890977949) (lf 1024059))) (node (node (node (lf 1679505) (lf 3260687) (lf 1679505) (lf 1679505)) (node (lf 12819226795) (lf 128654940913716) (lf 12819226795) (lf 12819226795)) (lf 7969930299079227113608) (lf 1876195)) (node (node (lf 10330428900450345598984) (lf 3342663) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9076653869361651826838) (lf 139652204838996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 132506252353741) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 3391869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 123709622493337) (lf 9372026984762366017710)) (node (node (lf 1035927981531660455) (lf 14228267092) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1581121) (lf 9298167940976811278492) (lf 8523604031))) (node (node (node (lf 1187857) (lf 3522841) (lf 1187857) (lf 1187857)) (node (lf 106114751783081) (lf 136351656640566) (lf 106114751783081) (lf 106114751783081)) (lf 5167996997) (lf 7449927719)) (node (node (lf 7969822190145161576596) (lf 3359063) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279119913) (lf 138553095848026) (lf 66524279119913) (lf 66524279119913)) (lf 119311307530437) (lf 130307900350669)) (node (node (lf 123708011454617) (lf 12482723845) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 122610379350171) (lf 16175194289)) (node (node (lf 1342104577880981547) (lf 16644186232) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 7121298999747529801888) (lf 69825364418639) (lf 17114800321))) (node (node (node (lf 46732801187861) (lf 3457321) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499315) (lf 109964048269376) (lf 1499315) (lf 1499315)) (lf 8707854109071898132676) (lf 6913040425)) (node (node (lf 6241394717) (lf 3490145) (lf 6241394717) (lf 6241394717)) (node (lf 106115288703129) (lf 131956831289446) (lf 106115288703129) (lf 106115288703129)) (lf 1540282755446259734) (lf 9298240007367613317292)) (node (node (lf 1351717) (lf 11274616839) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 68725987057755) (lf 17114783975)) (node (node (lf 4094042157) (lf 126454038577176) (lf 4094042157) (lf 4094042157)) (lf 116561924391109) (lf 140202699612319) (lf 1144052860462039232)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3227913) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 138549740404776) (lf 7449485359) (lf 7449485359)) (lf 4899528713) (lf 123710025212065)) (node (node (lf 118208171548823) (lf 3440961) (lf 118208171548823) (lf 118208171548823)) (node (lf 1396146674501730326) (lf 136352864600136) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 53331750412361) (lf 7315742763)) (node (node (lf 6375596055) (lf 3252619) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 123709622509781) (lf 132507192058063)) (node (node (lf 10846928735012546469894) (lf 11275477032) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 105015911309487) (lf 139103053766861) (lf 876635))) (node (node (node (lf 112161730035856) (lf 3195157) (lf 112161730035856) (lf 112161730035856)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (lf 972891882211803272) (lf 1876069)) (node (node (lf 101715094462613) (lf 3162443) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772813353) (lf 126458199326806) (lf 31339772813353) (lf 31339772813353)) (lf 8855446076609906966672) (lf 68726792478821)) (node (node (lf 53330676293663) (lf 3539325) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311917) (lf 136904298930377) (lf 9372022478413690945710)) (node (node (lf 89462576903014139050622984) (lf 14630920282) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238779568160) (lf 53332690034775) (lf 17114783935))) (node (node (node (lf 663569) (lf 3178785) (lf 663569) (lf 663569)) (node (lf 132503030833321) (lf 109963645616186) (lf 132503030833321) (lf 132503030833321)) (lf 7315497029) (lf 131407143526599)) (node (node (lf 10404224882845128286226) (lf 3490135) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524816023577) (lf 128657893703776) (lf 66524816023577) (lf 66524816023577)) (lf 117112149942421) (lf 139104396091621)) (node (node (lf 8265006124671624741008) (lf 14362001413) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472877) (lf 122610245066955) (lf 1085498367919390896)) (node (node (lf 12550774955) (lf 17046839422) (lf 12550774955) (lf 12550774955)) (lf 1450199766641705027) (lf 123710025195727) (lf 16980582641))) (node (node (node (lf 117110136316053) (lf 3375413) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387141674337476644) (lf 123158187999296) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7449747535) (lf 8121016393)) (node (node (lf 10805813403) (lf 3359079) (lf 10805813403) (lf 10805813403)) (node (lf 136901614280857) (lf 131957099724906) (lf 136901614280857) (lf 136901614280857)) (lf 1540282755446259734) (lf 62129856929839)) (node (node (lf 10773348923201055662084) (lf 12885426183) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 35738356211743) (lf 51133398294557) (lf 16577781943)) (node (node (lf 7315365933) (lf 138548666662936) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 8265145767599913156766) (lf 3162371)))) (node (node (node (node (lf 109962438246537) (lf 3195149) (lf 109962438246537) (lf 109962438246537)) (node (lf 7449468967) (lf 105565196386356) (lf 7449468967) (lf 7449468967)) (lf 119310502125765) (lf 15101305041)) (node (node (lf 117658348617879) (lf 3391811) (lf 117658348617879) (lf 117658348617879)) (node (lf 105015777091751) (lf 119860995244116) (lf 105015777091751) (lf 105015777091751)) (lf 62128917192777) (lf 130307900137643)) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 123709622509769) (lf 140203773485287)) (node (node (lf 15503532199) (lf 12215001142) (lf 15503532199) (lf 15503532199)) (lf 140200551866527) (lf 123709890928797) (lf 2072701))) (node (node (node (lf 9961593105864873607174) (lf 3162391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62126769446959) (lf 116560447045686) (lf 62126769446959) (lf 62126769446959)) (lf 120410416455883) (lf 125909316706469)) (node (node (lf 119307280507017) (lf 3211601) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558553) (lf 138552827412566) (lf 35737953558553) (lf 35737953558553)) (lf 14698602707) (lf 68726792429645)) (node (node (lf 53330676293657) (lf 3473791) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187765) (lf 9150593986187843240136) (lf 62129856716849)) (node (node (lf 101716705222793) (lf 15302008932) (lf 101716705222793) (lf 101716705222793)) (lf 12953575613) (lf 53332690001999) (lf 140203773386943))) (node (node (node (lf 1712273) (lf 3293473) (lf 1712273) (lf 1712273)) (node (lf 8855234388183685070992) (lf 123157785346106) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832738507) (lf 1108016365720846502)) (node (node (lf 120409073885339) (lf 3277149) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107974297) (lf 139653010145376) (lf 101717107974297) (lf 101717107974297)) (lf 990910679573217476) (lf 139104396091565)) (node (node (lf 1466533) (lf 15435874309) (lf 1466533) (lf 1466533)) (lf 7084401006900703232156) (lf 999920078253867210) (lf 1859795)) (node (node (lf 15772016811) (lf 102264782405656) (lf 15772016811) (lf 15772016811)) (lf 55531042021443) (lf 140202833862871) (lf 16980517057))) (node (node (node (lf 116560313385109) (lf 3522869) (lf 116560313385109) (lf 116560313385109)) (node (lf 11363464596172608667668) (lf 131954281152576) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448523) (lf 7584129097)) (node (node (lf 10805813397) (lf 3309929) (lf 10805813397) (lf 10805813397)) (node (lf 136901614182553) (lf 136355548954736) (lf 136901614182553) (lf 136901614182553)) (lf 135804250415303) (lf 69826572574799)) (node (node (lf 12148121765) (lf 14630469639) (lf 12148121765) (lf 12148121765)) (lf 69823216705591) (lf 68725987057741) (lf 25233924152)) (node (node (lf 15906218155) (lf 102265856147496) (lf 15906218155) (lf 15906218155)) (lf 47834057990211) (lf 9371950412022486253726) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102c33148ad922e22b25d1c4bb0a3214425d0c7d312c52e165c28878973f099c3b682e105592e763e4896697371dd420585250cc61d7c2884b99865e09da47bc93b11ed2e3e3ae875b09c2138c143810908d200da108c4bb0a36143a0e7c211039d22de1e9844f087a0f9445b892711452e26323864508d61b6c01b4b4f8c8e191423583ee9203123c4804b4b8e56123c0264b4983c61ab2594c70d0d592c863b48764920308dc026482b81be03840eb81dd006e10fc026431988c207fc01b431390562b5c3cb878b15862b745c48b9912022d244158ad70f2e2b0c48080df0f162b743c88adf06262d2c5c48b990f8a2b643e18adb0f9229dc590875b0ebe1eac3e0836b07360c645948a4512320b04408888105262d3c0c7816c920320ac56b878b15ba1e4456f831316962e245cc87c515b21f0c56d87c914ee2c843cb8ac3137615842b1831d06421d6c3af8439171e07340b187ab090e1abc594866712322b5440886f312012e661898b4b171220ac56b879115be1e2c56e8797158626ec1a7834d006e2e642b085630eb610fc5c787c0973320ac56b878b15ba0c4c5a5879115be0c443e087670ede1f1456d8b9195aa19c456c4b2186262e244158ad70f2e2b0c5cb8b9086272e64590831317352c864158ad70f162b743cb8ac3173215643c88adf0f861f143da8b20973720ac56b879715862e642ac8b890f162b745a4cb490f552e664158ad70f222b7c4dd879715862d8c1ce8271172b07741914b9388c215925a5c82b15ae1e4456f87b910562b5c3c88adf0f7620ac56b879115be1e2c56e8b930e521c6c5a54b93971220ac56b879715862e4c5ca8b978ec60c4c2b04b9590562b5c3c88adf0f162b743e48a770f862b6c5c9834b14520b2c3d287c515b22e544dd834f006e1bc45c4879715862e5c2b083230ac61d7c0e6843908ba05743bf864912322b4c40886b11203240434c4b9790562b5c3c88adf0f2e2b0c4dd80e1009a1cac3388ad4972720ac56b8797158626ec5c8831b063a08c45c94b9590562b5c3c58add0f2e2b0c4dd834d17220c6c18e81d3172703840264b91971220ac56b878b15ba1e5c56187630f562d242b04b8f873e0e740264b8984e22e225c6c3d909892e264158ad70f162b743cb8ac30b2e26ec2cc8037069a2e245c5c1d706352e264158ad70f162b743cb8ac30b2e26ec2cc8037069a1e4456f81d70642154c3db8b8915aa18cc3b24b898f162b745c38ad30f222b7c3e2866915b12e1e3178764970b24c448d4b83811e023459c48fb922223ea5c0c1d706412dfe03284c696fb1dc41cf85f30f812dee032827a96f30c74096856096ef0e2418e482b83c620aa5bac08b05292dce1f084c496e3064c1494b6f89e2131c5accb59119d2db623686a496c717bc2f6804c96bb1dbc318876496b320444614b55800605d45aa482b93762d645b1875f0ec20c845ae882b15be1e243c98add15860d3c1a6856516cf165c01b482b96ba2d645b1876106420c8c3af89bb073e0e74415804d0d522dac56e878d158617b42b34b5d96b22d8c3b08321064626ec5ae8adf073e0e740268441088a2d9a5b1cb5916ca26ec5b18adf16de20ac35686a716b22dac56e878d15861114026839d16d92dbe5b18adf16b20e7c5b6c27106452dae1a78b4096cf2b0c3c68add069e0d3401b4b6396b226ec3c4879315ba2b0c5b18b5d16cb09c41904b5d8f122b741a78b5c96c71aac5a0834f0b320c843b1856496b326ec5b180fb16b2038431a8b6110562b7c3c48b5d15ba2d045ad4b618d4e1ab41058461006d2d665b180fb13762b0c5b0878d16b12d8e4dd863516ce038406f827106362d8c35386ad1682111456e804d0f122d925b3cb6715b618d4561878d15ba09c418d8b630d4e1b1c3668b4d15b12d9e138863513760c6c0928b630d4e1ab42308b6701be111401b804d04122da6119816c96cf2b0c3c9878d15be1f0c56e4b65873a2b7a5b1c125137608dc026872509162b7c5ad87890f262b7456180df16812d86561878d15ba1e4c56f86350d4e1c3c38f8b4b95b22b543388b4a96bf063c0b7816c96bb26ec3c4879315ba2b0c1a68443006d2d6e31a86aa90571c9c392804c903f20ac3fec0290ffa207a5accb4115b91fde3fb800296af000c5aac0290fee249c40e4b53852624645a8c93b11012d3e4dd8209006e1b845a6c67d15a52d263c88adf01be03844dd8b49009a17b42af843f006e1b8c36f8ad315b219f45a54b47968e20a25a4c79116922b7a5a5c7c315b52d261ce81dd16892d1e49388bc968b09c418d4b4387ee13b2590c76515b22c8456d4b418daa1b4c01b4b3f888a17b42af4b3d8ec21d745954b3b8816142a59cc195166f000c01f87fb125620aa59ac82b007d2cce404893296631dfc33882c114fd2cbe0cf8662965b02642884b2b834a198a594c77f05660b0416a82d70596291450589eb145219c433e868915aa2b4c54681a5031200640e34b278ec601dc592c17b05112c8e03b84e2964319c433e8ad50c562b4a58fc2c10efd2c76516867114612c4e5898b10962b0b2c51d4b1396262c540c48b1b94762c6616a89fc962f2a943388aa8962b2c4c16182c103122802589c2b3050a2c465878a3b0596286a587c2bb0582287a586cb0b15ce2bc43348afe96172c2c570867115c92c2e335867d15dd) (q (ReplayFast.packedGroup 6 0x1704408894f119e09b42768c11055923d643682b311e921b64b2884d128e002c004800717aa25445da895b10da1db43b587690ece1e043c1894d12ae257c4b4878906f217044b387d712c61be43d88939102221dc461827b12962e3c6054bfb98e625a2436c965109a251c0058009000e21b447a894b04f621f440688cb0f0e14d460548f592ca2f544a8884d128e020c00580070f0e14d429e853b0a5225544a9895b12ae13244618811119e24e4459896911ea1e442e0896109da1ec41fb83fd0de2257c5cec6310cb922ce0058007109a251c4b2853512aa13244628807116614a44ab853b12b614f44a980050f861f2c4b38963173a127c275841a90db25945ea8951109a251c004800705ee0bac17f894b129a252413d887710f22044403893910da225460d89690f121e441bc896712c22fec3eb87d9031e064c4b1895b12be18c4331865f0de21a343d889530b82102c4ab4c79979a133263bc811119e13b263ac84d128e31b6294878698ab14d462a4c238d5e1d1a60dc009000a1f2c4b18245036e0a443e18c6d0769301e5d384ec978f247c4694bb98b822d642764bb79276233a5cec5350a7a25544a98bff0af6127c4638c450c152e3e3ae894500ee2e3c1438207051123d61b5837910de2532426c083128a029c5db8965173a022c4a6884d05660b4416b894b12a2099c62b896918461e543c487930f22253c4b3895912c20d2c06f8287168231bc03e484d973a022c4a68bb712ca020c004800717ce1dfc31d89690ee6029c00380051236248c5e38807101a2544462884d17fe02c44aa813f12b62ee460d8c068c77002400387950f121e4c3c8894f12ce25644b08be7001600241a5877f1236201c46288f517fe25542c987ab0d5e1b3431d895c981316943d54bdd831219125e3c39117ee252c004800717b92ee6133894505560b744a4801b0d161a3c342896312a6257429584b117552ea63168764973b2edc4b2808312ae2e7415982d1058a0b5c4a5894d12a21de45d0cc5317ee253c6048bc8973b255c0418bb712ca2f1c4a88b9d0016001c3ba877112be25a433587950f121e4c3c8895d129e259c4ac89610efe1b341a2891b0f56201c2c98ba8973b1dfc4ab8bc712a2002c00480071236201c43c88c504f613244a58955097631cc4b48b9d12be2ee45d04b9d8cf219ac4a4895d05da06244728b9c98e71e543c8894f12c209a4638c6350ec92f1e0058009000e2f1c3ba877112be25a433587950f121e4c3c8895d129e259c4ac89610efe1b3448d880710f2231413d84c9129625541a58c6f8b261eaa5e3c77f0016001c002891b1246201c40688c5109a13240588955027e2f1c4ad4c6d866a259a5f2c009000e2f92635c18918d318b45f9c6c50c892ebe33c868f175d2ee63448bb917e52ebe5d7895e9773102c344895291cb09a419f828490672394402c03f100a20ca5dbc083176e022c4a68009000e00145ea895118d2252c164827b10f2201c4248bb9016131a64378b9f04ce0b8460d89670f8625a43ca894f0696056c142473f8f620eec39f860e98c7127c3074bd78ec21a9a5dbc08312ae2edc5eb894d17aa254416482d318c530f625f8c3c976f2f544a88bb70ed6002c0048007000a04fc0588849100e21e4462827b0992252c4aa84bb0a3609ac3b286330c5e257c4ae8bcb0cde2522623cc470999319e4628c65926223a2631c94b129206745cf4c6185c21e1a62fc6d9006d3176362875697af0afc5eb4c5b8b8a1ec262cc3eb0c851b7e36e86de98af1dcc1c88bf696672ccc43d4c5597fe2552629c385182931460d2865e989f09b41cd831c989b102c32e4c4b987e2122624c2330099311e4638611188b20244754c43987e2252620c84d101a248c3bf4c3f926221e261ec5d50a1d1b7e36f803698771dfc0588923187323c44264c378ed6084261ac3eb0c8d30ce38086549863166c617c3e709bd30b64408c2b9276224a614c809123921464938850984f247448f8896984b04b41d648539256214a611cc2307220e144b48795129d308e61189670f1e1e244a78c1d12d1308e60f894f18431e543e48968983f09b41a2831c983b09b43b982ab078e0c7260dc78f0f12253c1cd896898330d2c18e4c1785d2305613682aa98270a0c3244c1187fa303e0d2895e981b0fb401b4c0b89922552437c76d04ce0b84155480b901621ba604c38b173b253c3c78b9c980f1f1c4b34c058dc600da5fac77117e9300e498892e9803146c3c34bff8016001c2644bfd897614425fdc009000e09ec1498bf996a221da5fbc26705b60aaa5fac4bb0a2e177c2874bf39746254a5f8c29317db2fb44404be9897a2fa25f7cbe304ed2fb64088beb92321dfa5f4c5890ac121fe407887e97c32f844624be792962f9613d8be390f22f86403891b0efd2f7e1ab8036978b2f143bf4bdd923624c443c827a97b7099c16e82ac97b320344654bd792a22f563e787db17652f4e13d8bd191962f3e478887c979b24c44624bcb85ea1e1a5e4c79512d12f1e25d85170a1e177c2ea89690f2625625e2c919178724ec49c4bc183122efe1358284977b23dc48c4bbb8bd214525dcc13f176f256c5dac7cd0fb22ece4b4878912cd21a648b886897630024003827a975f254c5d6c40b17452eae1f584369753255446284c8974f234c48f893c974b) (ReplayFast.packedGroup 6 0x235c478888899c318545b785b50ad21f246858ce09a1f0ff41f084ed16b21312685c9a7135e26cc02e80590efa14fc687880d0efe266c15982d50582265c4cf81cb039206240d28d0a9a1f017c02c89191236204440388cf118a13b426283f707b210c2686c05b00b20acc16b80d31325342e4e18d098cd626fa5b7c9af1a12273c5b785b50ad2016c02c8045008200bc0158615137617f42d987c9134e31144c980d3019a0acc0328c7d98fa1dfa622c2d7027e1dfc3068c45123934260228041005e00ac30a85fd0f8616ca5b7c9af0b6a15a40228041005e00ac30a85fd0b6633844d9808300be016c02c8b6f09e201944678d071022266c461891900da1314406899307b2269c06a82f9132e1a3c21b89aa9a0f016c02c8041013e029416f80d49a0b13c4681cbb71231340632189be99ff022c2784cfd8082027a67dc8110106233c2784cf399e609e267cc1610ec933de02e805905d2308267ac7cb139533ce5db887699e31f0c4e94cef938e323c646c7c3191933b617482ac99d70c943d54ce599ca3232674c1350c1d339e3c589c6990f017402c82b3058a321a672ccdb0f86273c671c7c518fd33863e189ce99bf06ac3334cdd8356198a66dcc8f138d336609f8c6299af1f7437487aa99ab11242b34cd38f8a275a5ddc7711775226e5f1827e901f203c44d4cd18f9e275a667c2e104ce0a12666c05d00b20ba40e54ccb811633261b68294998f016c02c804100ee0a2406582670149331603e828a9983147c6604cc38d0a265a660c683135532fe03284c8997b09ac1444cbb805601f41464cb9815e2206440893b108d32de3eb89ca996b1f7c4e94069827201a40554cb3866609e2658c07b09c91fee49587fa995f04fc1de481f903e00fa656c1f303da0ef2655c08b052d32a61bb808f0529329e09b83770775329617a81ca994701a413c4ca19326327e03684c8993b0c9c1db4c9b85960c9c13b4c998f22271a64bc7c5139532562b584c4903b20740144c938f92275a648c7c9191f1e444eb4c8d938e1e2c4e94c8b80ba016c15982bb079e0e144cf4c898fa6275a643c1c9034a267a642c53d1326320e03684c68ff30b443bf47f78ff21fda640c3fd09d931f663e892298ff19f44e54c7d97b2131a63dc06d04f131d621889aa86c711741fa436186c600c41b04c73897a158262ac2e3184306940e44bdf86b22f7a60dc46708c6190a608c719181f06a432f4bfd85c60aa25fdcae70e7219fc586840b152d2fde23483f497672ecc5fb8a030d022a3a5fbc68d0cfe28325f3c71513852f6e3438aea97672ecc5724bd58c56191a5e4cac10a362aba5d9ca950d0e284a5d0cba115221a1c5074ba18cda19bc5014b678b322d9a593c2f9029e034a4a9c355050d2546204865c916714745fe480d85961dfa30bc19b038d09f643680830c2e0acc13e894905860b3c16a894d12962e844a8463b833a0ab213ec86d0c762554459894b0c2e0b2c4a882bb129a020c1598c53129e00240038bff1196203443e827d065e30844b348b390da18ec4a9886d0c2e0acc459894d05822544426894700322c9c0e5818912ba19f44b187d30fbe2eca593c3c904b62f044b1867d12b922ce04188b292a7254c33b895f12a61a0c4ae89578c5606245a748b3833a2f6a31dc617056621b44268947010618ec30b82b310da21344a38083116614cc4a9895712960b2c15d867712a225344af8c53034a2f244a74957909a251c459853312a621b40418957129a2f6c33b8c0e92af21b430b82c112a20acc4268947164e22cc29989530d12258c3e98bfa916b244445a48b390da185c159808312ae252c16582bb12a22534629894f1166254c33b895f034a2f261578391179122ce30b886d12ae22cc4a5495b84de0aaa4abc2b310da21344a38083128a01dc59380cf09c613840818469006e061414682890796099c4a882c1129922ce15d894d05962544159884d128e020c00c80d304de0f14155463b92920b0c16782d5129a252c4a8826717ee01dc1df82868c2f21b4004800717ce21b442689470016001c30b877f1236201c46284c912aa14cc4a9863b0d1219dc4b488b312c5185e436884d128e020c4a2800b000e1dfc48d891d100e202446288eb0992255403b861712ae18ec4b48c1101a2033c0988bd51836254c00f8677164e257c270856908d21884081895b006e1a24308818512c61254146871504ae082c3ab4c1b90da21344a383eb0032257434289489823002c003886d0efe246c40388c509922554426894705e630444a489630cf222ce3e2895f12ce1e343c7878b12b2253c4b084bd04d22d7230bc00b000e21b43bf891b100e23142648955123a2024475884d128e185c17988b312913046436884d128e0bcc34589489817063c3334bd58262138c27384bd0ad218844ac895b176b16dc3064baf87ee199a5c7c18f052523d65e6891a8c2f21344a3808300ee12ec06784e10a1e04c42b486170b6a18344ad48b390da020c0058007175e302a436c86d056625944268947128a2f544a888b30eba1db43b3894d12d20ad415e87950f121e4c3c8894b1292253c4b3895912c20d2c143828500e606145a080370b2e1eaa459c08312ca21b41598bd512a223d44a582b5129a0b1c4a48bb512b621344a38c7512ae1e1c29e88b318aa254c4b488c30f2a))) (q (q (ReplayFast.packedGroup 6 0x32a64bc7c3190d23be47789aa990f1e4c4eb4b6f85b2321c4cb48ef8d12325a403cbed05291bb647888ee8b63274c2d888068c2712ec59d45b193a616c43dd87b70c261bb2585c635138d1bb64e98d250aa22d2467346138c6a339a2d8c2e5005e00ac2d886ed0f861f2c3b387cd0f8216bc2d98b0b0ec2184c18e4b0b897a3492376c5b105ca1bb43e289d319ce1c3c3e0892f8eba21be0f1831a8ddb273c4e5886f0dd924b63c689d28ddb16c4172804100561f04138831d01ca184e2a986128cb3020c14a45b184e21e9c172802f005a00ac2d883690fa61f3c3ea89cb139e16cc2d784bd10de1bb22d8c7a70cb21f343e889cf139616c4437c76f1a55204626283d90c8516c617287c11022184c017802b0b62274c2a9832303c6339a408c9d30b12201e3c689b68cb31e9c172802f005616cc2d784bd0cb21f2c3b386ed8f82184e3b28045008618cc30946598cb2267c3d3833f134e274c19289cf0fea0b0417285690dda1f043ac877f1236201c49787a10f161abc4e3880983c61a9a32cc02b005e1e9c2d985af097a0cfc4e982e50ee61f043b286590fea1bb63878ce68cb31dcc02280430f960b8415486590c2718d439842e580822dbc5858d4105ca273c376899f0c2633843de809f10dd184e376899f0c2635046ab802f005a00ac1b488091346313c2a786150b5d20266ab878f13a51bb63098b6f05ca273c37689cb1aae350458589b30b6a15a402280410c2a1ef43dc89bb0bee15342a789a7101224b44738811119e338467f899299c3016c02c82f70a6a352a496c05b00b2182c306849f027e26ac4c9853105ee352a404c9a713a6017c02d8059005a00ac4cd8369066a0ad46ad892d125e24cc40888071012233c474887b0c16183413c849f027e01944d589930a6210d406683f7010613d262bc13f19fe30766ac860c8c27350417283678f9e273a172cd411616010430989a705ca0d9c60e899f013e315a60ecb0b13661bb44e58613134e0d9c4c98c1d1232204446785b519fd307602e80590efe0b1416c8d0c90f3341c4cb436785ca184c4d386ed13962dbc02d805900ee0bbc06a85331aa90b9630a8613134e35042b48d571336358c48d8807183a247440488eb10f2246440888cf161626cc37689cb0b6a011402089bb0bee1a24306854f13560b944cf8b0b13662dbc2da805f00b6016427884ed19fe020c1fb89930a66338406642e593a6266c3c789a306ce0b944c98c4f064a13c46b2c0a904f10d9e1c8805d00b600b40158367079d30764cd8d63123220444678613134e355c58589b31a8216d402e805b008a0104016802b05660aec4cf86150f7a17dc1e7854f06cf0d9c6638c1c9ac7184c4d386ed1396017402c877f05760b3c686c99f132e19c4683cc551385184e6b1892f100e246c309880d1335184e6b1892f100e246c58586ed139635045b785b50ad2184c2ec89bb0d1231143bf89ab132614cc68346139ac624bc403891b1aae2c2c5b7802f005616bc309877f1a0f0b5c686899300ee341a6b1cd410ad2355c4e9878f13461bb44e58b6f0b6a1e2c3c689c7136e17642a6854f137631144c98d630f420c9419a899b00ee09a4145815d0641358e35786b9137e18b46afc1e30d551bb66ab89d31a822c2c5b78569008a010430a87b50f7a1ee43e587d30bee273c4d384bd0a9a153c376899f05821dfc48d8807125e357c3c789a304d20c8c6b0c16b0ec9357e4e989a7005a00ac4cd8369066a356e3d0878b0f1e1abc4e389a30d4a1d8418e46ed8b6a355c6a087cb139e1f4c4d385690c2a26ec5858c451326010402285f70a9e2dbc25e87b90f7a1ed437689d3005a00ac16f8d5e8ddb274c4d389b3188a264c016802b0dda246440888cf1ab6357e1b48c4f1abb1e3c4d14d5b84ce0aac663c08309e11bb602f805d005e00b43bf880d0eae0b544cd899704ce331c3b281890c6a1bb26accbb711cd355e5858b6f008a01042c9859d0bed355634489aa9aa71cd43524d5184d20c726a7c9d31a9b1e244eb4d4b80ee0352585cb0b1a83275c6a08d498f12274a6a3c77f139d351660188e89a87016c02c809905d6034a6a0cb6f008a01042c9859d0bf5338626e842e9617177c67089cb005600bc2f485af0f86273c34489ab0bbe33845b7802b005e17a42d787c3139e017c02c8519086e10d41f5840b161534f61b582929a5318d45a44ce1805600bc2ef85e90f8a16ba459c09911652dbe017802b16de33842ef85e90b55338667085b5005e00ac4eb86150b56153c69489cb1a7a336a69fc6350d4934f602e80591a6e1bc438689c30f4e1f5c3ef89cf134e34e449c881112321dfc335867905660b2c4df8997133634ee0c481ca9a731ec43ca836b06f2268c4cf826d063934de02f805d0f461d5a694cb6f0c2a00bc01585ab097e34a269ac795134534ce3168d3184de1d92694c9d71a52273c4eb879513461e444e3876b1a5f09c46384d2d8816270a694c79513461e444e38d291a5719c44e14d298eea349e3188d2584e21d92691c05f00b2348620585250869347e29287869a3b04fc3064d1b80da09ea68cc49f0c15221648f888491f3247c47c4d1797b2131268ac6310d49344e16b877e99c32dbc017802b0b6617542d84b6f808a010467085fd0c262dba670c02f005633842d985d90b6134461fb8c769a17) (ReplayFast.packedGroup 6 0x37a625f8d249bcf17a43e04de58c6a378e25f87649bb71e3454f4dd58fb637126e9c9af04da0b8c6ed87590eee1db45528aab162e19ac33b8dd515462a1c6e987e9135e054c1e5831c82a7046c07b81529ba7096c00c814b03961b9c0c38dd29bc31e2c5534ddf8f262a7a6eeca9f0f262aba6edc2e304da37660ce82a89baf17042784dd5954a26bc58b866b0cf219dc5518a05150e096c1e7834306821b9c6e9c0371ba30fa43214dcf8fbe37363c48aac9b970c8c18d80fb16c1317e36686a68dcf1b6c62f46e58dca00d43734dc983c60c8a455c9271155371e3ed87cf1b8b2ab46e1c789155d37060d282a8985706ac15848cf806600c437443a98c5610243314211825204b410843a78752011c1d342af9856233a153c2af0eba0a9a628c77718a13376319877719b936fe2078481091e1d5a6dec399120136ee2d385a5006d36e62d085a3006d36de2df860f08e613b26dac3c7077e0aa26d7c033006a0d7a6d3c12d075536961448285020a01f26bec2bd1af70db41494d6b82fa191269cc20306bd34de25d851b09c134263b387711579340622485629053249c4144cef959a14c45454cd18f8232161c587f491a732144eb88d31af532166a488d38152273c4df88d3138619f44e587c51a6e275c3868c98918b0fdc462417182e231d6198827692731a942a88da691a702a468489ce918f00fc048882f12122112462c08309e516c63e189d6815302a464280c111de31d42c689bb0b62270c274805f00b201142b48d7f13560ff446289d71a0217046b548c58f8631d2054cc750f8615a406085b118ea23bc2c689bb0b2626bc6428c8f1396010c022802f13ae1cd42e087a70f461f6c4d38cd1127a24e4462891f12760f641f788c711a6239c266853d09e21834054899299a316c44e18c8513961be44778c750b1a26ec06085c11a72155469f4c858fae31d2585c789161531d64e98c658f1235f2585ccd1134d1ea613682b08b6336bc3e18cef11de18c46d785b10ec615442a987a91616268a462c05f00b224f449c891f1276234c47384ed1a320fdc63a47a983c61aac3d483208b6323bc6d785930b6236944dd8cef0c621da406085690eca26fc4d786310ed213a4022802f07ea09bc4cf826b133632144d5840f07c21974262870d0e3e23146328d00990b017c02c8437086214f464283f71326230c045893b119e13ca6d7cda519de18c44778769005600bc4e985b3097a36843b245b199de36944dd863111de1da406085690b62274c2c986cd135e190c32283d9098a230c49d88cf1b5e1c7c4eb85c109da36ce1fb8db182b6198a6d7c63102b6197a2d8ccef1b4a18c4477876905ca010c020802b005e1e7c2d984bd0eca1e244eb871f0f8216c43e7826f0749317602f805d0e1a31726d6c53117553696477858d1b3a274a6cac91f118d34064e589d70b823462647c9c70f86323a585c79513ad030606089cf1b2a1f0c585484b923e212a585c8ef136603044e78d950b261e8c3eb89cb13ae1dac25f8043008a2c2c68087351b4e3262680cb0b005e348c4d583ef0cfe34026cac9d31b2a36861388d5c9b2b23bc06089cf13a626cc3b584bf1b2936763e68d4c8e6f1f3c6a640c19366030439b46138a32184a39bcda11a9d19661b58658818326cc6d089d71b12272c021804101821d743bc87df075a1e444e387a70f2a21bc4d140c1936636946c489cb1b42275c477899f097e0b9439b850b0a2a020c06087df134e0b04403488b913a222a39bcda11b12272c6ce89c311de164c4d78043008a15a469b87370d8e1f7c4d382c10efe246c49888c5098a19ac1ec89bf1b5718b43214da79b521d926cec8ef097e0b94022802f1b4e1d941388d9d0ace1124363870d1b5305a43534da78cae34da6d2c9b31b42336c47784bf1b4718d46984da19b12272c3e28d7a9b3f09bc5c34d7b9af6274a6ccc77d0fd536266cc87751a552c2e3c88b0a81830dac4cf805d00b60dfc1bc89a3134e0d141e780c11b1136666cf82e511de12fc28a8d99192e010404e85271aa9367e695840b1aa93676020802b01c536666cc8d2a9b3701b42664d998ef223bc25f86331a61365e13387649b2b1e2c63889c69b2709b43b24d9187c213326c7c26b0ec9363617c83ce9b17274c3b88d4c9b13010404e4d878c6634926adc161051534b624f813f0c21325e3448d2d135523be47789bf192e273c6ad8c7e8c271dd43094d8591f623526bfc4130869356e6bf8d5b136d325e6bf8c97136d360e06689929b03067c32f4d7f925a26da6b3c6771acd35f64eb8d7b8b623572477c9b711de24b26bbc6891acf2eac4d54d5b8f8a321a696c05f00b219c469684349757017c02c8baa91df23bc4db8d671ab5243e488890e9acf011401786cd0c5a358e22386a491df358c6bb88ef139e1e8c6bd8d670c8935ee02180450f861cca477cd631aee1e8c4774d7981aa264a6bbc043008a18b4315873091df26dc4778c869aeb23d426248ef8c8600bc01587c70b560fac4774d7382be19126b8c5b71adf0ff46b6cd191ad735642764d698ee2142a6b3c045005e057422386aa9ac726dc6b1870f190d358e4db8d5b8f2e271a6abc4bb0a152f3e31581890c8d232e4658bcf04f1350604582bf19fe0de468582949a1b0a545c18292905b20b401f4d0781160ff42794ce18106)) (q (ReplayFast.packedGroup 6 0x1a9a738ce350d4939be3c7878b14c939b624684129cd71e34734c78b1591399e1b9837f1475399609380e29cc7011402085fc9cc333944df4e399c722bdc35b8ae49cbf124439a8e5d808e17f22fcc6351b1d17d62fc80490be9396e3c78e598f1229b272bc12b013d395609580a49ca71a043458ae69ca309ac3b281610509393e1358286803f016400f4e479c8e27f415f89d89c8f0b4c15e89dc9c731acc35c8ae29257291c4958a1a9ac727a40458a42985705a422386ac9253138c08384de85cb0b942c88928983f1e345ccc78f14b924ee35288e30ddd24c60ae8648925705cc5cc49298a9a16544718036924f12f4221854d07e2137a48bc2c7122305cc13b490986da0af41da48f18a621e1a471c6a503fe1ab246dc13f05a60ef246bc36d057a064c14988bb985a0ed245cc62d07da358a450c7771855227e1c28c1e913b1da47234891844a38e200bc051001a005a014c8910051000e44880029037224440d483d912220f201fc8e3007d217e471885e9033238c40c48239212208a401c9091005200648488008fff245c3ff4861922e2182421c917108520e648b8838902f245c40b479d92561e72446c92b117121c64958870906f24ac41b4865924e219241fc927107d209e498882690e724c4446484f9276236a418c89d109d20be47888d687af24441eb42239222088a3cec9290f39116645d845887af22841eb4827913e0f5a111c873044500fe418803e904720bc01f4029904e00a2410c8210051200e41180288007200c00148019002000a3ffc7ff0005201e16288069707003c5c14b3980222ce271fc62d1c7d01a61648068985709bc6154e0b85fe382a714c7771c5137063bb8dc0983309a460c4c118c6630425f2c2bb17c9024e0078092965318c4594424780aa091a0a0c0530281050e029814282ef00240bb4091801e02420ccc0110331065e0088196880b004c20243e580160f9245bc00b116d391e3198b2e8943015c2504017800a005a038c00700e108463b582109c7b0bc44724e3980ba38e26f7c2ed1bdd350e2948d42975b1dd45d644b980be12e2259c05f096512de02f84b6896b017c25a425f80ba097a12ec05d04b9098e02e826284cb0174132415180b605420abc05b02ad056602d8158839f07a40e7426180ba09820aac05b02a938ee22e8448900f022c4034e3983f20982714c26d1b81387609f82c9076d378608485b31b8b00d41b4415382a637143ef8aac97af0064069415382a60e2c55789af070e0e240268de117ae2c5c5554e13888a1aaa701c40d0ccd37863c88793154e2a7c5a4c6310e4211145a44ddb888a1a925f8c18f17e1375622286310e421a926e3c019086937160a9838b1b852f5e0a9838b1ba9054e6e28e131b8e2aac554867d15462f5c3158153155e1fac6b586cd1c01054e5eb81530f921c7c6e9cde11559373e23085629a0b006406a4c4d87ee198a5ebcdc71556371458b492f830e072a48fc7751899054e0a9825b07922aa4723891f150e1a2433f8aab154618ac71e491f923e2aac0a9825b155219f45518e470c560f2471c825517ae1f844978e3b02fa0fa45ea492f8c5624ba5ebcaaf0fd638a4700491f9c8e054c1e487690c6638aa43dc69f0ac9054e6e38aab02a62a1c3448e1c82a7376c5578e0302a520ae48f887a82a7376c5578dcf1b8e2aac0a982f913ca0acc7238aa90cfa2a8c31582711bb62abc6e98a3f135e0c6c41587e11c922f5c715875b0eea2a740458e3b0efe341401983e90b6a172c3218a9f08da0c642af4e3b8dd635aa5ebc271063607fc726482b95522abc5eb8e008c431dd43b241539b8e2aac554867d15460f3c7238271135e0c7418d80f702a61f8431286210c4e392441581ff0dd60fa421681dd1c7520ae138831b063a393401b83e908de10b4243882b089539363158e4b830e1912724c27110dd054e4d7819f02a5391e6ed8aaf1b8e2aac6e78b16920724c44814ddb8fa61f245548ddb155939163258e4382de2fba48ec91f123a1dfa0a9c1c90032054c3b0875d0cbd24be4978e2a9c531b347144e4187d2192a71fc6cf0d4a11743214ddb8e7226bc3e78aab162e19f43b78aa30f8218ac32f81a31bb52f5e3188e390e7226bc71e8aab0fd619f455186cd0f562f5c352845f03b600dc13880fd063938f63b48e2a9c771024026827102360c7271cc739135e1f3c5558b170d1219f43b78a8715461f04315865f0cba068c204804d04e238de093831c9c6b1b2436580369c67076c18d4829905200fa718c653052538be110821f052538b62e08cfe9c57383c32f4e2983c62f5a412c02911c62092713c5cb09d938962b78a9e9c47022c15c82971a1613d2710c083052d1fee3fd8002914f238c4534e1f84e22ea270ecaa91b8b1f4c3ef8dc497af2f5c18d48a5922e229270dc21504260a4a70cc1e10635384e3ea8e129c2f00640654e1583c6372a709c7e11b8938461fb84349c1f05940b1831a9c1b0fdc32e4e0b803214f40694ddb96c6376a5d3cba719fd382629e87869c0f1dd43af8b2e9c0b10d4219846307e9380e1a28dcc9c031e445534dff895618a25a3cb47007d37f63ad850c82a70c740a983ce9bf7056c0e54df984d20c6a6fbc3251beb05bc13b4d1f8ed6347a6f9c76b0f0d37c6138831c9bdf06244724ded8396056c0e44deb8c6a) (ReplayFast.packedGroup 6 0x1ec2229c45108a61312812d025076e03bc07684c6a04b03d407884c6a047149c28750218de21ec280fc5b71a3140760ba8c74a0370784353501986f20a4a80bc70d123d405609f83b7112e30a46895013838e072c113826099e701b46798cfea0230354068900f823a0552806c6c70d49402e1f08ec51a3140262198f6b086d401e09f8c83200b319c3065003827e400619a86111a8a1e827ffc06f16af0f8c5ab4ffd891215927fdc12507493fe609081549fef0b643bf46c18d823fd619b87a09f57145c7d54ff38da21b3c01b4ff185ee3fbe03b82869fdb12042094feb8802100c59b4fe986b60d7401b4fe781fa0c827f2c1ff06410ce618e81fd064504e619c813907793f8e14a8fcb06ee20a27f0c39b06353f7e189879b14bd3f760c486d10d9e0a141448105006d3f6e3c78fd98626297a770c6311dc13f5e17082a89fab0cbc2ba8f029fa70bbc4724fd18ee217c439487c09f9f048c04e4fcd82322cd27e5c295043a0a5a606c4e109c604246064fc9803210ca7e3c70d0cbd3f16288848d08213f0e24784109f830fb43214fbf8fba27427dec7dd159d3eee03687f9170a09e27dcc67d14193ede2788f1d9a061dfa436c06d01590016003800510da2ec478e89469f6b20c446c4f9f80ce3e7a7d9c23f076931ee1648c7a9f6312f42c484e09f5f121c207485f82ee050c42f8862997f0f6465f4c058dc230127d6c59d1f5712ec2704fa98026003c2794fa78c56247a25ac44309693e962958589097a3c6a59dc51f16753e8e3b487869e8709bc7a1490992123e863ca8a369f3f02442784f9d8ad233aa7cdc2d3027e0eea7ccc6311f2f1b347cacf590d4d3e4e26f8f2d88ba0fc2758c3731e5924261858e5b0f2a2b7c58489091d613e4609180e2921328643eb8b0312123b563408aea921328643ed8a850fae2c0c12283271f2230fc44a890911b63b5452989f90eda38247bf4f9194321f6c54282c7064e09dc0b7879915fa3e3e3668f0c9f1b203c4794f7f8d1a2a6a5abc3df16ad3ac63ca8a19160e0b3c5848f7f0d0a2bac3bf891b0fbe2a1461f8c9b02de3e243168eb087f30fe42764f8b827a03cc3064f898f322bf27c3c3eb1f053e1603284e49f0712ec28c84de9f0331cc2b2848908913dfe3ca8b071d5f3abc50c406180c2024a7bec16f16f53dee28e84e09ef312f42c984e096672ccc13c4f77897612f47474f7580ae3a227b9c7690eda2922783c2c91e0d3dc635287a30abd3dbe2928b3a9edb1da44784ebb864e3aea7b5c481096d3da619282789ecf14c478d4f659a6e3cfc6394f63890e11227a3cf470abd3d863ed8a509ebf1b143214f5d8c923d6e0ae86aa9eb305743224f578afa3d5603784c69ea7127430548b38ef222ca7a8c62b0dae1912750c60d0c16043c0a0849d1d413d3e1b98f4d864e38727a5c18f175d3d2679f85649e8f049c2b2485d8282208c42e4f458c1e114c3064f43834e0aa27a0c7df15953cfe07c807a9e6f3cdc3bf4f3d8a32143a79dc7df14993ce60368c7c9e6f248c3768ea89e6b1b343d54ca38d9a1922196c32d19453cce2998f1a9e63116c2594f2f86563cb609f83b69e57266c0264e258af63892794c62b18b13c9e25d84e28227040c06a40d981321de415540638226018c06c4f2597c609e25f2cbe512993c8e24b860e9e43001c002884d01593c7e1f5864a9da71de47694f1d90fa30e40564f1b87d6137a78cc1411b6d3b463b684bf0a523b4278bc067098d3c5623d84ec9e2720a459a881d1df61fea788cedf19053c3e1ec86469e1b18b43224f0b8c562d3a784c829166a20b43ff881d1dbe3bea783c3271de13c16542836d14a53c0e46584c69e031ddc04c8eff8a4e102c2884efd8efe246c5e68829105a2cd440e8edf1df61ffc0338c7c9df70f742624ef98ef23b4277bc3d90c91350e4cf89931a8626ca77acae50dea2b8a779c525086d3bc60368e1d1ddf310c13c4eed8c6a07643534eeb864e04dc1db4ee980de09e2485c90b0e721c22773c15b0c8d2fce3158bf29dcb18b436886489dc718ac3224e9d891238ea2b9c5731d393b86386865c9dbf15f42bc87fc9dbb01b45e98c82965b1de45964edb9382261440f4ed98d1e2a3a76bc13f015d3b5646d890913f20bac5294ed389761474768c0990a1d3b3e167877e9d9b09141da4ecb81320aaa764c8ab11453b1e12288da9d8b319c2624ec39d861dfa63bcc7712313b0e68889189d83132413d83d902de2f5275fc15b169d3af624b881e9d77091416383b49d730dfc14a4eb7891e103a75accff14993ace31587690cb93ac632286d71d5f1a2c5814ead8c56190a400c80110753aae04182aa9d53015c029860e936f26dc02648d7848a235a001c3e5000622a2753c7951d4b1e6c5684ea3908620b2750c80310b93a7e2bc8e9d87c6131274dca270b6e289274cce9905aa0b2c4fd4e9994020b3c50f4e979d2e0b0c1678a1a9d2f27ec15d89fc922f0c9c48b4e958f2a3a4e3c98a5c9d1f3a3c7488ac30b962aca748c5bb0b822ac2747cadf158216dc5684e8d83aa1aa2745c483091a10d2744c49d0932207a743c78b1571109e21387569d0b01e41a982869d07022c27a4e819d0227f416c89dc9d030b1416189d89cff2bac73ec685143139ee37380371cf30fb43244e77846208d40b64e758352199a739c1e31c6a)))) (q (q (ReplayFast.packedGroup 6 0x264a6b2c5d511a626ca64bcc971366234c6aac5391aa9325e2918c968e7b1f844d3805f00b6010c020804505ae35944d980c10e7a3eec3144d658fc2269c16b804300820114469861d1a26246c48c8925187e2edc4078791138e1e5479a84f113460c941a583b71aca3caa6c4cb5116e91cf66c480430082011428b89af0f22271c3ca8f3513460c9439e4cfd99fa228287bc62911a626cc7ddc5d521ed1cf61a58fbb1e550ee639e83b8a23319ac4e7511782ce0ab20f8c1f1076944561bc89d6a22719ac4e14e618c5e3982888c59311dd443e02f805907d610c2632c79f18c92ef65de877e865f0cbc13c510d866a09e245fc8bf0941442e0218041008a15ec2ba89bb0bb226da881c32504fd398631a8e6099271f5c6a446398c72269c4698c928c7318e44cb88d313ae440c884c7c5220d440e3be84e9051e43ec31c83af0606440c31c899711a6275c3e891078d16272a882c78d136d440e274910313a626ec4d784e921f60acc02d8059008215ec838cc7d00ca41c2881c05b00b2010403b9071814a03326bbc56918f9338e5c7865e8c730114021804109d20a3c87d82f31e560be44d382b311a6275c02d805920e2020c06680650c7226bc67189d3066a09e461f891b163d338e3e28ce3139635dc4df46398efe246c5e68c3f1b0609ec1ec863902de2f544df50fb80b601640209100a0e3234c4eb805f00b20acc83889cb0d1226ac21a83f7207941c63b787c513a61e2c81e89c707ee3b825b7c05d00b2069417381c891a743ec4e188d30c623262469c8d313562dbc34189be96df35245b78b7b8d9a32625b7d0fb13862dbc04190710efe246c61f8bcd0086010402286430c8a0f640b790ff1e56360c4d78b7b008601040228f7921ed360e02d8059099201940368d82a1ff060c322507180b6016487f4b6f91a626ac87d89c309d2017402d8059008241c43bf868f05662dbc4cb89930392034c0d280a4a0e3010c020804520e1440605280d28ccb1d6433250f998ba3262838c919176e13c48388dd7220626dc87c89ba9af31ddc3b248d3a1f635e44699103138613a402f8059005e10d421b83f707ea440463bcc770efd440e02f805b0b6a170431489baa203017402d80590086010402282b316de264c06980d5014a01dc0d58f2b03920b3c4cb4d79a1f6270c02f805b00b22eac21a8437135e0fdc1ec910111a220bc5e6892309921dfc03282b316de35e2880d0fb1386017c02d805909da13cc2da85c1010626ec3148569098a2f3448d877f21ff0acc0698b6f132543ee27490faa1fb2edc64050fb8c9a017c02c80450cee35fc4d550f98b1a352287bc793136d43d603b84e0a1e7067c0e250f186b22d02877c34b1bf1174e3d785d283eb1e2c6018bcd0af6131478b806f03ea1e82873c289050a041487350ed84d20a14875c347069200da874c26b0c5e0a2414286450c8e041423590e7841600da872c80512192da631a869b04122da46e550e38eba0c74191810903fa00da870c2f505ee006a86fc34301be042a86ec541003610c286cc4bb21b1436e3178648a1b3146c26f50d78f12294a86ac46d021200da869c2691fdd434627286410515433e0d1865ea19b184c5d690cb82560272483ca8314d635ec52846c38eee06ac32f41f583ea0f8c22b8029120e1b0a605c2930de2302a864c07901c93ff625e8ffd18e5431e03790bf218b319c26350c3856a0a4a860c49d0af2424285fc13d0afa183285ec7630eb642ee15482ad217304a404f4fed886e3fb421950b7820a01ea85ac9fb145a286c5188a1f11ae2872859c243103d42c61e884eca15f010c0208045097a13b42db89b6a0ff013c4a28f1180da04fc83f80b11e22205400b50ad821203f418f50ab88d60fc2854c53300f5429e29980cca14b117422350a38406098280ac2d72029428648e8896a13f03ec071509d927a426e160891c9f9b03f4072447588ea3f3284cc6310ede199a84bc5c11a81425631887750ccd424e2e8837d0f6142462e0860a96ab0cd43d043e387c60f7c5aa508f8c621c34330447989e611e4278508d811213c408880aaa1170b447dd508985c60e147145087811602aa842c6310e46406a841c123013d420609180e4a0ff0cc40ba827ea0fb0ff483dc5b709d941e619a8beea0ef02242e684f0a0eb026c1585073892a10c2838c5cb09e141be09f80aaa0db16dc278506b8af61312834c4450e221a92833c55f09221a92832c7250bda1f02831c22904c1418604c8c52a0bf0e6c3e04ce19806225210ecce109e5084e10e82130769328e3168ca2a0bb184423a84a0a0b70d2c1455059873a0c6a0f6c33104ee07b41da5057866604f461350558e1e1fd2793c51d1e4d414e1988278a0a30784191486190c205da827c237075932a615a8ca89dd30ccc7744c278efe309c1db45cf8b9e0fec2764c9d856a0db464e504d866a3eea825c7f912362f3464150498b6e33fa823c33500da15ec78150458b7e3c8a465c06d1196320a821c0ad11020a5a820c19307fa388a81fcb5111cd0e0e1c18087052940f63bf8d0309e540ee2c99039897a139281bc803111d40d65e684c897f30a5421ecbf904f10f4e1e9843ca067023c278503192322d4414b502f868a0c6a816c51d013940ae115825ea0530dac2da87c09dd70dc47754c5b8dfe316a813c6ff0b9e) (q (ReplayFast.packedGroup 6 0x1f2c3e186ef191a1c7c353912f82c6197a646c383191a275a6b2cd6518e533d61c189d70d0619fc67a89cea15f04444dd84bb215e26ca2e7ce610706275c89489cb0b9e39841c189d72252272c67b911aa25b0afc162836786ce269a895c18f225a44ac4e7512d9cc20e0c4eb876f0cbe1c7c646512b9cc20e0c4eb8c7f22531dbc38a865e968b05745a24bad8106022c5d689b2a24b017402d82e3070a0f3a1c1cd49224a273c1c189a70fbe31fa893c3f109cd44961c189a722471e24890c7db13a5447e1fa8436a23b1e14155511b8d02265a791c5351f4533960f78246933717147914383870639844cd89cf0d0a19ac33e89971386272c628870d19c9266e1c1911b19ee265c340899aa237270c334899a9d473a8c4d950478592411a889c2eb013d43ee7308043008201143c98765097a26da83fc2671fad3a8e7308043008201143ca8793134626dc744c26d198712fc3bc8764996f1be465b4383998635241c189970fae1a044e54cc3939e0e0c6614d8980ba01646f64d65808200ac0f180e29927063c80c43838706272c64989cf1cc21e243c8879513a6271c4d186c703c61a9c386911299270e0c4cdcc9313950e0e1c1899b139e1da4660c6691385266e39c8111075e1eb43be87f28b9f19f44e743838e7204441d787ad0fe618dc2e78cc10706264c17f8529179635521c1ccc10c6e173c4d7899f06f204444dd896b009e251409f82bf070617142e38d65112e23ac1db83bb03de08fc59a8edf0c22127c74489ab0666266a6b2c99f057e19fc415884b1b2a04444dd81b1135641fc4cdc5251796266a1c1c2bf022226ec09f83791aca24f44a08943110a1bb440790bf0c1e0eec24e8499070641326b2c3791cc21ec437886f91b02270a39fc37911b22f1c40788eb127a1cfa660c99f022226ec4d985c1198235044c94cc185fe43ec2e9c53d0cfe26aa2e7c99f022226ec2e789ab093e174c4d98cc1132614d417f90fa998317041bc813f057e3624473860e8ba702a401783f121b1173e054899f06f204444dd805f00b2010c020802b008a14c45e58f2b086a1e1c15a83f705fe264c2e789b300f634da2e7c5c116ea342c74141118222274c6608ea300be174c4d785cf135614ac02c84370fa2272c2e989af0b9e26ac1f58d648b9f173c4eb87d10f9a442c4e551058086010402284bd2209364e3bc8d92a2171a244e750fd80ba01640218041008a1dfc33b86830d1e0acc4e189bf132e31540e5899f03120aec79545d38222274c2e98d4ca1ef07b440f50b387b2132a6aac05b00b200ac04080d496df0bac3c345d38ba604444e9805f00b61f443e689cb139e2dbc2b4910b1aaa18a2838c2c1053141364b5804f128a34ae11f90b2982b0e6c60a4b6f8ba641343e689cf0faa269c3e889cb21ee34ac838899f0d162dbc4cb507189d2016c02c8041051e0b0483850f78ba61f344e787d11aaa272a826c9b30a46017c02d89b30182177c3144fbb875a3eae0b183229e2b398437886f51f2a271a6cec0890ba213c2496c2e31b8121e602e80590ce21a2c43c447d88fa3c52477c07d1067060c14545d391de264c08889d30c0225ac02780430082011449689b70f121e3c3c589d71346271c3e885d90faa1f344d389cf05ae344c48c8b51176e36747d5899f011633fc7e58b7508f2046441985d29f57273c4e587730f821c7c6954d9d86d60e6c5ba899e925b044449648ef8222274c4778cc19b3a273a477c8ef198226fa751c5cf13ad34d62ba84c4998303044d9811113a6017c02d8043008201143c689b70baa330431448ef9366264c261811113a639840218041008a34d4477878d0f1226dc4eb84bf0ee21f544d38d8f209a3caa69ac0c1136604444e98e6100860104022878d0f121e3c4db89d71346175425f8b97198b1dc43b24b7b8ec63312477c99305660b4416c899b132e062465d45cf9a92044602f805b11de1f643ee87c7139e173c4eb85b50c5204444d985230a2e264c4d78ea3137e2dec69a87aa9d471f743ec89cf0f8e016c477805f0b9e16d43148111198226ca69ac3252116266c1a58d3482231f644e787c70fba173c4eb89cb0086010402285cb136e04446b2c67d137d33f6135828a90bf09141de411180b623bc02f85cf0b6a18a43f089a713ae04444d7852f18e6145c4c98d1312322d4464c86cd1e6a264c16b89b313ae39840218041008a1e544d18311062a027c35387351142267c39ec37916e904462e787e113ae272c64c88ef134e275c3008f35064a1cf44cf82c106f21dfc48d8925187e203c1da83b70486091408882c1064a18dc0218041008a1e544d1834b1e56422c5f78ee910bd1cf64d389d71a6a23bc79a83250d9a010c020804506963cac165877f123630fc7dd45cf8fc2269c4eb88ef008601040228c7f137e1cf41b5837b06f20dcc1be899f13461e444e38f35064a0d2c79582cb0efe246c48c8c3f176e33f47d589af014e25ac0278043008201143c98279136e35942918539136626ac7cf85cf1d45359602f805b1aca18a27d5c05f00b6010c02080450a5e43da67ec043008201144c9908b135e1e4c13c89b700ca12f42708fab136633f44e1852b21fa26aa7ddce610ce21a243458645138626ac4cb816f1e522dbc13f89af192f01b44c948ef8b1a23ba39ec9d718fe26fc4e5873d192e) (ReplayFast.packedGroup 6 0x36a689984151cc20114017871f0d4a1a9c1f78447097a450a6b2c9cb1aca274c3e1910a991f272c647910a993344cc017841507dd22e66448c9888eb00b401784751172351c64487db0dd522e623a87e508ea272c45c89c722423596359821c9173451c7308043008a452439a8da9226611d48a3802f082a0fbc022804322921cd445c90fb13ad22e60548383137e044473080450ed61a9c45c8e631ac94526899802f082a0fbc1c189bf08ea39843228769070626fc054802b030643f428d8d371be60bf403d51478f9e11d26a6c77109761d9265ac383137e0d5479a8c9888eb273c23a8cb51a9945164e1876f0cb9353634489ca88eb273c6a6868908e9450e0b48b5c96172c2c4e55079859641e2899ce61070626fc3218d47139644cc8854c8f805a00bc6475133805a00bc7308383137e190c6a38c8f9912323c375510582be1d9287ece61008a40c62078db09e17103c32e4da18706060c4df4c89870626fc35786cd191135763b9826d07360aa26a7c2670ef2026416f82ac9a8f0e0c4df86af0dae32226a1c7db0f9e353a67bc2671b49336e04080cc991308744e94b7f8e721fd22e7c7c919b5090610e89d30b9e272c120886f8d16265a39bc1650cbd173e48d8bcd098a0f641c189bf1cc21b5c321424192362f3426283d9070626fc7309030843b173c4d78111137615ec6d0821d04821cdc4e78b7f1396322449987a10f161e3c19289c7134621bc6a64c89870626fc6ca84c50ce20f6434589c3179e265a5bfc24116171e2464448ef971a10c239bc737048111d63e989ca84832c2c47789331852351c4778937101e24d437689331b2a2c2c08889bb043a36842e789af0af60e0c4df818318ca265c4d389af022226ec4b5804f128a33dc1928b7f05120bdc4c9813f11b6131c26286110c1a0edc11e824100d611443fe847496ff2dfc4d74cf78056322e142828b05ee01f2477cb0b022226ec10e8da10b9e26bc2bd802b070626fc3d08325191633dc4e782f711dd33de1928111137615ec1c189bf18fa01944194c8b870631744df4b0b822226ec10e8da10b9e26bc2bd8383137e0acc58587a1064a31760c18284961724cc6ca82b3070626fc2638065118b060c144421d8b9e26bc08889bb0af6016c02c8043008201147958b0b0566231462e89a7058e0ad45aa82c9132e267c49989931a8633dc6ca8bc71aaa14f426389c3135601941fe821c98bb1cdc462c2b3008a010c0208f2b0b9e26bc08889bb0af6017c02d8059139e0b441658993134e355462e89331b2a2f1c61490fd1356149c4d984c7098a01941ec80cb118a10c262ec2cb134e04444dd85cf135e15ec3c787a113460c946454b0b9aba273c62e80450086010479585cf135e04444dd857b1b2a2c2a62ecd5d139e011402180411e56173c4d78111137615ec62e8b0b92662d545854c5d8f1e268c6ae89cf008a010c0208f2b1b42173c4d78111137615ec730882b178e3c2c64184c7098a264c03283d918ba1d94879c7671a9931764d9804500860104795879f022226ec02d8059005a00ac3ad90f318ba032c0418dd713ae1f3c1cd83691c1e0aa2879c383137e398417e89a7066a09dc0b786469e17011402180411e56173c4d78111137615ec64184e9110a20ac6ae89cf008a010c0208f2b0b9e0e0c4df805b00b2264c6a185291aaa0bfc17e8997134e0cd413b827902de01940668083052e064c4e18d231e1535766ae8045008601047958111137636842e789af0af61e243c5877f13ae271c48d8c0316aa1e844d3832510df0e2c4374d6780da0ae413c4c5d8056020402d80590082355489980ca8b9f0e0c4df8043008201142e789cf0f121e2c3c6878f13ae271c4db89a30ece3172673c383137e017402c817d02ca0712632c383137e017402c8ca48b9f339c2e78c65005601ea2e7c5cf070626fc0be90f31386173c02e805918ca072c1c189bf0192359a632d10521e6270c1c189bf18ca13941f586771355339e2e78383137e06241358ce7228301dc179828899cf0e0c4df90f31386359c0888383137e1df4730914107d6133c2a2878919ce363a8a0c383137e173c0c48e610c8d44fe3b885f8a1e7173c1c189bf00ba01640be90f2994b0624652513d831244ee1768284a2370fac818c17d0c8d387e3b787648b9f0e0c4df89971c3e270c81889cf0d16173a818c9971c3e270c1c189bf1b5a26ac34685ce9c3f0e0c4df86790cf6273c6d689aa99cf1dc44eb4c5d897a387a2e9c1650ec9173e4e58c5d19cd0e0e1c189d720621f2c4e5911b20620e0c4eb87cb1396174c3b385cf132644e617f8786a26f0bdc3c3513582ba1a9a2e9d0310b9e174c4c951338a520292896c1630d4d44ae0ae8284a06f0d2c3d5433da06e0cf288fc53309c1446603b84e49a7b063c69e8e0ea063273c1c189d71cc219ac33e86851386272c4cb8cf5833e44a25ddc4bf177533065e684c4991b0bcc29980771a0908561db83bd042a091a2e7cc8d13960e0c4eb87cb0b9e44644e14c8d8b9e330263fc04508252eb60ad8da48b9f32344e785cf19ea26ac1c189d7014e18dc5d6871518fd2eb60888e6100be0164017891f0a86447a2e7cbad0356173a5d6cc8d139e33d44d5912b0706275c4cf912d175a40c41c189d7225a1dfa898cbed052d323631b838313ae1dbc730802d005e))) (q (q (ReplayFast.packedGroup 6 0x4fc68d8c9d10fa268c61c80ab011626cc45cc76b1bd10d9e0178879127a04444dd8383137e1f5c4e58475135636b4060853d1aaa0bfc4cb83671386348c4d987c313ae0de42e087910f62271c6448f1490f30114021804101823cac1c189bf08ea26ac6d689af005e0ad402d80591056221413d8d1b00ca264c29e80cd01061f0c88a82948cb300bc1c189bf008a010c02080c11e5611d44d58dad135e0ad432c8edd132519660608383137e11d44d58dad135e08744e981111376017c02c853d1aaa10dc21a82ff07b20fdc4cb83671386348c4d987c3098a2ee44eb43678fae19d44e5421d805e0114021804101823cac1c189bf022226ec730821d066a1abc39f86450c8626bc0b783d90af60d9c4cf8be71a2e21f21b3c21d0d5e1cfc4d78e61070626fc322816f06ce264c022804300820304795802f0b9e41e44e745cf88ea26ac27fc76d05d638221b3c02f008a010c02080c11e56044482389ba805f00bc4e789a706ce448c4eb436786ce00be4d3802d005e13fc4d788d30e7d13fe27f8997134e0114021804101823cac45c89d30fbe272c2e782bb10f1173e4d38383137e13fc4cb88b913a60114021804101823cac730805d00b219642b4877f12362f3461f85cf02de072c32382f907b232822e7c045008601040608f2b070626fc13b83251e6a173a32cc8b913a61f7c4e5865910f321e44cf4659870626fc0228043008203047958e6100ba01643bf891b12322f345a8865902de072c32382f907b2366c4c94659987e0114021804101823cac23a89ab00ba016c5e2827b04ee264c032832505f2385c32c83ce917304444dd847513560114021804101823cac02e805b00b208742bd86af1172246c48c8bcd187e2d444778c65133e321c4c982f9039607240b7818f04f601947108e16990f0114021804101823cac1c189bf00da346c63fc4cd02de0f643254c65808a010c02080c11e561e3c4d1805d00b20b8c89281cb16170c9472148ef822226ec2bd8045008601040608f2b1172246c5e684c308ea26ac02f805d00b20acc15d82d10392267c4c981a51aaa149c63f88ee91730114021804101823cac02e80590efe0acc15d81c9133e06944e18671161513fe27f88b913a52f1661f8045008601040608d1b1e5522e608889bb043a1abc39f89af0af60e0c4df8e610c860f646ba8045008601040608ecf1e551cfe23a89ab070626fc7308c5889ff269c3ef91068183030427f89cf0e7e265c45c82d5134d22e61c189bf030622e2469cd471912271c64886ea917313fc4e780c10e7e265c161899f04ce0acc1c189bf1cc200b401782850c8a0d546a38c890dd51cfe06082b3070626fc02e80591a7513fe1c189bf1cc213fc4d387db21f113fe63289970182359415e899e81831cfc4d38d43139e1cfc4d3847513560e0c4df8111018226cc27f89d711a622e41f589af0a8609ac177877f030623d465f48b9870626fc73088b90c8513fe4e7873f134e1f2465b40c18e7e269c730826b09fe1d943b889d709d2030465a8d8a89ff13fc1ec8bc5135e04444dd80430082011425f89b70ad62f865f084c489ff11d44d58e6100be016427f4bc589d2030423a89ab07063e1c4df4b7b86fe0a4a408c065050d1cfe1c189bf08ea26ac730802d005600bc5e289cf1b5a09ac39f876b1a3e1d9417b81830c8a334c5bd473f978a273c65d8d6508ea26ac643893d1b2a017c02c89b318fe204421a89d30a7a1cfa65dcd65190e24f46ca84751356348c3b489b321f6204470489d30e7f1cfc4c94bc5978a321a27fc437086213fc27c8d8e996f32dc4e94c87990e3bdc4d74c87870626fc7308da9190e273c6d0899f0efe24645a8891b179a32ec4e98383137e3984021802d07b213241358065030619141458c890696268c0f2836d171e05b265dcc87139e32de3bf891b179a204610e86af08ea26ac1c189bf1cc2190c40883eb135d321e6d0899f070626fc23a89ab1b5a321c4d990fb196e38240c18cba996f04444dd876721e61da44eb89d3138617041bc8cb70f6143ee4d982f713260e0c4df8e6121f21cfe4cf811113761f5c4e585b18b62022c09f85c10e7e375a643ce6100860104022876b04d643ec6f187c3190e26da87dc383137e398487cc9d3043a1abc87f4da19b423bde1c189bf08ea26ac1f58e611b51368687c89d3043a1abc4d78111137615ec6b289cf070626fc730877f12362f342628da11ded43e66b289cf135e04444dd8267070626fc73080430082011487c89b30ef2378c4db856b0efe246c5e684c507b2191c32181891a8e441c4cb50f99aca273c08884e904ce43e416f82dd0a86265c469910913ad43e64d789cf0efe246c5e68383137e060c65fc383137e39843238cbf051136a60c186469acb099c1c189bf08ea26ac6d6876d05c235267048c9890230e0c4df81111376398410e857b0d5e204265dc383137e3984016802f0c8a32ec669cd4719121e943754c9983063692647c33517cf0ad413b447588ea273c64787cb13ae32646a44475993211d4088877d0fde323c6a3805f00ba19dc5f387569933323c64c8cd299d733ac13b4c99870626fc64787d7139e19dc87c89c2991f0e0c4df8c991aca323c23a8415022239843f98da90ed2191488284bb21f936a687d89ca9acb323c4e58d65138e36a487dc6731385) (ReplayFast.packedGroup 6 0x2b0a4d1c99f0ace157c07e84650b65267e23f845b096d265e1b185670abe03f423485b29327320c32c894492d70684154494580da0b2483748ef82aa055c07f801901a1234e1ca839f15060c9c535486f856a022c036813f16ea2204055443d887a2dd2430c4131c09217678389f68e7f08a40e4473d82522402397c01903951cb600c81c88ccb08d402146618136143a026c02b0be6013231ec9ef208e29ea0fac27503e918e615f873c8b9f0ae45ba45b1805603e401b45ad8cca19822d4c72d00961cba284c5a9006616b20fac00703e90f8e7548ea0801300241f1450580263faa23ac2b919e50ece029885c87071d84615436792be3b6a0b8c2c702e1090636c8fc0843b1dd477f41118ed23822060c6331ce902a631a8d5e81471c7c84c405f8a2e3eb202ec4870821016e31e90aa80b31e3c52c404f8f962a52022c951008700ac0264041942a0694578402f80563122016cb091bae2afa015c02f008a010c02080c11e56016c01582cb0592273c2e789928057016c02789d71d46013c4eb8475135604444dd805f00b200b45db85c100563844276404f80ba273c10e8cf0805b0e0c4df8475135601744e78dad135e0114021804101823cac02d85cf1326013c43b8d1a805713a408889bb005e0e0c4df821d13a601744e78045008601040608f2b08ea26ac6d689af00b6173c4c9876d01520ebc730802d00562edc3e1878513ae398c2e087911bae401c4e380830ad6322479a89b70c8a0d7c5cb815b05590176027805b005e0114021804101823cac23a89ab070626fc730805d135e443c39f83f7191220344e3891b123230fc5db8c9b0f2242bc4d189d704da1dcc3b2405d80ba08744e98383137e398405189cb1a8e190c1ec877f12362f3461f85b10ad21312051c05d070626fc0be886e80bb04440178045008601040608f2b0efa013c02d83af070626fc730805d00b219140518d471936272c13789a304ee0c943f98fe102c60714437404f82de013c051c045008601040608f2b070626fc23a89ab1cc2191c1f589af00b60f6443e8c3f17b2246c3bf89cf0b9e3282027c05b070626fc23a89ab1cc205bc32383eb135e0f640178045008601040608f2b1dd2028c02789ce81470114021804101823cac0178111137605bc2e78ccd1326265c09f806d206a21240da80b0809f0e0c4df8475135639840b7864707d626bc1ec877f12362f342628045008601040608f2b070626fc23a89ab1cc205bc32383eb135e04444dd877f12362f3402d826f07b215ac4db8cc31366132413a8e61070626fc0b78647008a010c02080c11e5611d44d583eb135e04444dd802f0c8a351c4e5877f211615e448c8925101e2edc02d804f128a028c65683bd1042091443040a3808a010c02080c11e56019c147802f022226ec4b58945026e18142768f9f07ee210466e87fb0802270a02dc21d13a600bc1d78045008601040608f2b08ea26ac1c189bf022226ec730805d00b601644cf82b506ce273c051877f1236248448c8923124a2f3461f890f16a22edc376880f0a1226bc77485050a4e26cc654824107b2107c26484c500ca15a42bc85b10c8a1abc6a38c891396271c3c889d70c7209d446986050c1213c404180cb060607140c790c307661d1c33886f12289234e0178111137636dc82683bc8c730114021804101823cac01782b5022226ec3bf891916a232a448d8c3f12461bb45db896b00ba0164027894504ee0cc43458edf132e07140c790c306ea0ec46db8b348b630114021804101823cac1c189bf02de19046754241808a010c02080c11e56267c01782b506ce273c08889bb01461dfc48c8b5108ea26ac28489af0a0a149c4d98ca9123630fc7748925101e2edc1c189bf1cc225ac02f8059009e25143238643086205bc3578d4707ee09dc12089cb09da0cc42bc8edf0b7e18148268b3506ea0eea284c02f008a010c02080c11e56267c15a8367139e1dfc48c8bb7123630fc10e89d308ea26ac1c189bf1cc20fac88791110c8e0fdc0b790af1f0a09ea282c02f01820d9c4c9804500860104795899f056a273c3bf891b187e0e0c4df8e6100da346c0b7864707b240d2051c02f06ce273c022804300820304795899f056a08744e9847513560e0c4df805f00b210dc21a8bab07b226bc3bf891b179a141420589b30c72028c6c1450586ce0e0c4df847513562eac02f8059086e0f642d8802f008a030421a83af00b600ac2098d89060a336c73085050a12339c3b245b1805e0114021804101823cac4cf82b5139e26bc3bf891b075e0c0c81a8d55192d0d9e10e89d3018211d44d58383137e36b43eb89cb0b62264c29e8d5505fe265c1b3867513850d9e2d8899301820e0c4df8475135636b429e8d5505fe39844cf836702de19146448111005e08744e987d7008a010c02083af0ed21f0c3d283ad12121ccc71589a290f302ac32cc831119916c64cf821d13a61f5c4e5802f008a010c02080c11e560ad408889bb0cb216c44d94659814e39841c189bf133e0d9c0b78645022226ec017821d13a60114021804101823cac23a89ab1b5a26bc1d7805d00b2347c18087c30f4a0714673816313ae0eb418d83791e0e268a1b3c111137600bc1c189bf043a274c0228043008203047958475135636b44d782b51cc221e444b86590ad626dc1b3899300da)) (q (ReplayFast.packedGroup 6 0x43ae39490eaa347102c66e51a18746467e04a82a69fab01b452a8fd51505467604d9174a0eb0e8c83a519b866a0eda8ccc3970732010a8cbc13f15bd2cae3158b2aa32b1244096823700850e361c7838d0085464e3198666a3231c8c39080428e331c5c38c8042a31f026c1d188a0a31b1f1455d518b84ce0b746e05189835618cc02187291c05461e13382dd1bf946164098016a3071c748c0c71b008545fe0e481c7040209828bec7250f8125ae13382dd12d545ee01b83ed09bd45e63c58a929b7f1204207425d84ba36fa8bbc52f1c5613828bac7290e56010a8b9c4070a25189600f80d10196189429f4d838bb6360a8b8c71304a21d5a8b7c16502be07128b6c073050d45ae1a59037050e01cc36f4dfd834a1ddc15645139bfa144a8b4c35306a200da8b3c56b18f9459603a8036a2c345842b05163897a31cc8b0c55f01be110c01b51458ebe45128afc3b522bb310c13b515b85d60ba400d51598ed6146c6ab4e33869a38ca8abc53122ab0ba43c35153a2a6278416089dca2a70b5c1628a3aa2a31e643cb8a5ca29f067485e514d8ad60f847628c48a28f05241d18095025d45160b186aca28709147cd513382f60a1275bc65f1d6e198a888c1df0085443e3b1817f06b60a2a0fbc4bb097a2ac40fb879b14b5442e885835b06ba4442885c7630516452c26a9107980a1eaa0fbc4bb097a2ac40fb910e95130c8409280e483ef12ec25e8ab10ec645140fb9107063507de25d910b156a2a248a38763097a4514899803703ee246c61f891906d60e6c1c58a4114e6450c0b78183144a1f145f38335157d450e5a884bb097a2ac43b1875f220e450a8a5c76300f20a2a8a1c32102da03e40c79142a28b12ec8858ab51512451c25e8ab10ebe452c1a79144a2971b9c01b9149830219128a3c75f048145163c68abea2870a2c8618a24a26700c40eb831b06420e7c072512586860d0401b4a8989762aec8858ab5151205f43458a06a2471d7c32483ed09a644863d59115869e0d3401b4a8989761d7c3448a88a2231d7c01b8e79980a39e2885c4bb097a2ac4885910f8f262b025b5c75f1a521a9c5b5820b08c21bba885c4bb22162afc3e284bb0cfa2aea5afcb5f0525442e25d84bd22131e34558510783c61e5c55c4c35873635743e082b105ce395a544cc35151107de3bf84bb220e290415d81f71449441e15984bb0ec61d6c8838a25059e0b2c5038a73033a0e141545107856612ec3b1875b220e0aa485e838500ee29cc59282d5140d441e159815b033a239450382d514e507de15982c1058a29cc4f3833f21a507c60fb81f0a1fb039401b8125069a2e2a6aacd55145d43ee2a48c1ea1f343e4506867915c143e63358685141d43c65748685142d00ae01590f096d300ac5b450d580564352870c02b21c1438e01590e2a1cf00ac87350ed805643b286ec02b21b943a601590e89fd300ac7f44c05805630127f9c02b1fe53f760158fdc981b00ac6064e7b805639ea739c02b1ce538560158e149ce300ac7384dbb805636ea373c02b0dcd36f60158dbc9b7300ac6dc4dcb8056372a71ac02b1c691b7e01586de97bf00ac5ef4b6780562d9a5a5c02b16950c660158318971300ac5c4401b8056006a00ec02b003924060158900806f00ac01b4b6180562d825a0c02b16812dae0158b6a9f9b0c8418d81251f9943ce38b90eb881216b2857c6c70d51086e11f821b0e8d426601585950b2200da592c763164941be03b810102063fbc3b184e097eb12ec136877117ea177c28b809b0f82142c24780431cc208c419180fb01c93b2e1738ecaa09b08241454b6380562d8a81ac02b1b761baa7f5c02b03122f74323846b21cd3f86581837914fd3eb63ac875b1b353e7e01590ea9c9f01cc1778e4e9f0b00ac218842d0a7a006a78ac02b16821a9a77fc50b0a2a149c04e4ef780560d3c1a68311006e2d9c22185628e7b00ac3bb82ad0cc61cf432f4edb8f162bb2751c48b1d4312fc2b38bbb0abe39d607e8f909cc729245278671149939861ce831b04621f0271bc12d1c6d390e27084e50a560fc2715c02b0b36167c01b4e2586f21ec2710cdad1c232c246f4c78d15a136b63c48793159d36a65808789160536861b68d0d858234326cdc02b07d63c6c3218647125211b410480369b171f3c51b87db192d362624384469b0700ac22180370b1e03742b04d758ed2197a6b2c17d1ced357e39587c09aab1e4451b4d478b8e2cd269dc12d1a75350e3c98a369a7704942b04d2381be0c8268bc4070a1533ce1628a1a900320040384cf18f1e28d2675c33704860ed22a1c0190a85339e3c58a2e837f00ac0df801a99b70bfc6824cd388fe3cc2666c79514390a6e1bf829a96872d0c32e4cc38bde3caa65fc52500b932ee0cf81c6996f28d43c48a368a4314842854cb5835a197a650c02b0886037c5b48036992f1e2451a4c91946e32263e58a30990f117c2244c658f1a289a624c5b70c1530ae15a8cc897b3299c5e2ca610cd2298a5dcca6102e627fa495c92b13f92eae15a82c713f90cae50f8a1d065642d24ebc1290749274e2b3855f01fa038a4e7c0310b65272e3c78a670d7229824e3c13f057e02ba4e1c78f14a926fe50f8a1b13b628744ddc2bf06da3cba4d9c78d159526be3368669152918f6516863d15a926ae33786691425269e7128aa10aea) (ReplayFast.packedGroup 6 0x296a9c5ca3d0cee29229bbc7b926ed032e18180caa71328f46408a48a70f03dc07153858ec61d6c0d382b0a7071d8c73b53819d5226e29bfc72700854df6559857b15394dee3da8764a6f329fc1b68a4ca6df4dbc51f53778182010a9bac19526e70234282537194a633fc4fc52a3a54628e29b7c36d14e14db63c88a4aa6d71cac06053698af62b529b3c6a504621aaa9b2c2bb05a227729b1c79514c14d869ae86f926bf1e54533535d8f2a298a9adc17903814d665238a2b057609e29abc72726854d565568a35193e27da9a9c17902d94d4685380d105f205529a7c0470e694d363c78a62a3b71dbc8ed534b8f824d1c2af5349830a0a126abc5d51aad4d1e2458e3aa68b29541bc8a38a68718d488886a6a5e318d4978534181ba3bb401b533f8ef231c299ec55f265e159299dd26705154ce652b8a5b1902298a99bcabf266b2bcc6408a98a6671d8c3ad82b105520b7c72b53318552069c021437f86fe28fa997c12724cd4cb628b8c3ca6573cb41f884690abd4ca6535837315054c9e0b98a34a64b16245fb5323809238ea990c7c524ad4c7e1b68a78a63b29ac56e8a83146a3d344fb49bf937e28a2380c7010df21bd4576470195de1c0457b531b9a3229ba98cc5d709254c5e136876d0ec94c563c58ae2a6271dd4285531196024c3e3c58af6a61b291c15d8a2aa61709b46bc530983b61aaa983cab90b822b5a964c12d25914c163ba8d24a60718c4939530182fe4b1a97fcabf146a29442e789f6a48f17a492352c784d24b1a97ed26f03b64bee35386ab088a1cd297ccb67069a2e0297bc12900854bd60f183209e433c8456052f3985a450a195c32b14694bc60ec86aaa5df1edc2fc52ed872a010a975c7731b2d4ba656f8aaf146e2a1480389f8a5cf163c01b52e58f222aba971c28b050a0b7c03e52e1820e042414552df85ba4a72930d26114614b7652c92db8f2a2aba96cc2df05094b5e16f929ca5ab39645354e1383b2010c31a8e12a5a70c9c46b52d18f1e29a2967c78f14c14b368b4828691af29ac5288a8315e62c0446b8a16a597164c92b52c98092049471d8566861f3cd41a6834f061e00dc22e86aaa58f3e7c14552c58f1248c69188b02a56b2c1c3c48b04a4e349c495a52c3948e0b144f652c1846e34fa95fca69257b1e3c58252bb95364ae633b8af4a56f145428585291f9d4ad653692b38f1e2c22958d21916114abe22e83eea55b29a4955c795160d4aa68b4828aa54f29ac952c79516113c863ca8a5a90bb217451a49479e42251a951ca5b19fe277a950c90914d94a7e02583a4a53b099c144529b9772287294cca53057628da94bc78f14cd4a563ca8aeaa5272bec3808af2a5232984534928f8cfa299a946c2f3050d490e5db8791162b2a4c9218aec961f2c3c52782b515012c3e5878b149f133e24945c79525131e445324f899f1229b28c9c77523254a1e5358a351506245c50b5285806600d41b2528394f20cd4515504195de284c54a8a4d13e6410455d44fb89f6103a940ca990cee2bca93dc12d024a31ca71cce3924f62ba293fc1dd02d949f61ce839f008549ee57d86b1160149e657592778cfa2c0a93ac79115ed49ce90d920ca4e3396c3ca8a6aa4df08dc11786a6a4db04b40928562a4d70e8c1d08042a4d305fc01b526781f2038a932c90914d5498e1378d78a4c328b43398a20a4bf1dbc2e98666a4bb1d940b68773035d496e25f87790a1549663e392579cde29ac3cc8afaa4ab29a4929c79915f1494606880d301fe0202927ca6714fe28c456c8f0713e549365828a170cf22bca925caa91462327c4f9524987221fd2923c4bf1ad149165ef87aa85b70b6c142524399022ae2905c789241549061778feea47f486c905523d924a203c3c8831314fa28bc70e89f0a4771e24579523985ea44ca91bca99244e2c0291acae915e619bc50b523396122afc2e08adca41f483c55a523195d648be3348af4a45b2c0c55d85c115b148ae3198b20a4531e4457652278ce62bca912caef07fa2a52911ca9b160648863398af4a43f06bc0b6521d8f222b8a90dc78924331e2c57e521795be41ac5575215957a170456d521395f21e4458352118f560d143f9520f8b822b4a906cb0924171e4457d52098f162be2903caf9240b1e2c5825203869e00da900c46307dd47fe0fb8f1aa3fb09a479f51fb8eea14428fcc0df020a0c828fbcb39052539c601b84431ce147d613486a70d9238d4691cf9f1a4547ce0948123064547c611983aca3df048c05251ed83120bb414651eb8bc2177402151e984b6072282dc26920b5479e25e8ffd1c761592792c4e500ca3c928f2c71123c71c4c02151e1806e45a48b651df82f632ea8eec46922d146ee29591baa3b71c7c3e051d98c562cba8ebc62b23ab05f45a751d387b22f3a8e8c4bf239f18cc6c751cd8a3a471c03b84e108d236ec7f491cb830a0a328e4cd690a1e103404b8042a38f01dc79351c58c56197a8e1c40b0b5947061b18430a37f17cc2f88042a37b18ac02251bb8c56366a8c4d189009b17c43de87b9009a46e613781ad0562141c0605189a3121f048dbd19d114146261d083a3231146d60708042a36715ac64151b180ca09e462580aa9a2f146468b51af8f8a2bba8d6c4e3125201ea8d4c619235146ae17391a0a353185426f51a7849e07028d2c56b200d))))) (q (q (q (ReplayFast.packedGroup 6 0x54743c59404aa3b24645db8b14aa3705fc84c505f8ee6417aa8cd5130f16545e5418add14a22afca8889f6aa27544c55c551595c2320455a4cd581c63352a89ca7d15ae27c45259511827e421aa87c39d294554369339038aa171e3c51c49398c6a24e2a28c03128a154265a88298aa0f1d7414355058eba01cc94655038f4254063c793b4a71b4e3455f54ffa95a2a62a7ec075223d0f8e1f184f08013019c004481b903622a2a7dca1d1906277aa7cca1d05a2277aa7bc53309bd53d61bd8f74a23f12f488f54f3840e080c0e054f18b823892a77c0751f6153b65a087aa912329ec1658a2c84931b5444882491e2a1aac2458734a9d70bb40bd94eaa29f12fc8a754eb86aa2efa43dc0df10f6348aa74c2552785539e21f8412a9cb061401b51dd91c6458a8e3c26b238e53648ee9240a34f066c8d34585805223842c254e385760a52a70c1e302d9537e3ca89dea9bb277c3c789f6a9b71e2455f54d98a6643d2a6bc3851c9153560b0815d29554fae13893eaa9a738d4a5954d1845e0c72a67c0e30ac553360e9831a9d1b38d43898e8c98f331e448d54cb85963c92a64c4bd09bd531e3c88a92a98b110c69454c3864e0b2c1da54c180ae014c30854bf84ae4f0a6ecc26f1bb141863bc9060a97b4264a5dc6cb1dd952e61368385296f4494a4652cfa59e2ba2a5ac347030a09a414254b38c6a41a4a58c0430e264d0aa57c78f14bd4f0e0bc93c2a95b1e3c52b54ab9a46110c3554d2384d2348c01b54a98ebe154498454a78ebe2022a52c0e10672517aa51c63504e23852674c0290ffa230459a84a119d152861c383890085458e84c9162a93f09a47cf948ca93b1b2422184ad07ce1644237549b80a601541dd549992122982a4bc4ad08dd480ea468e33240552567f487aaa9271b24a2c5491917a1282a47c78913a1523618e831b01be521aa45c79513fd3f663ca8fd8a9131fa44d2548783b600daa42c3251c91520e5b39160a903110c2375443897a14aca21547f823603dc0a8547da07214cc79f547b810602baa3cc2d505ae2762a3bc78f150551d65c28c9aa8e7062ca38cb670f5551be02485db1a01143625f85d50a3e1432a36c0850a092c8e2998b229fbb06243168fdd0c9151ae039828c964712f459152fb82c6069c97d546994420aec51e54678f1e29b2a28c4bd00f251426cbc4bf0ef218bc6cb5465a2c2158c3b1869f0641518e6d4878915e6294454186f91c4951861a081ff0635517e84c8c72a8b7516c54c545d81be0da2a2dca870af62a32a2cc44301515086316820725fa508479a53078f222ae2921d2430f224c1aa2bc271064608e48da5455a06e062c5b354538152078c0b684450d4e08d439a5451a1321392a27c4bd2132139485484dea89b0d0470793eaa3c30bbc8f0544b8f124cdaa24d2e722c1511e3b18322a0371c4c80d5445a4de3862973c58b25cd510e2c484dea883137c27280770a8950fe19c9098a87b081c84c49cf806a273aa1dc20706d150e630e850aa86f46d42b35435a43a2baaa19c76b0a2950c607e85669ccf399c782542f94ca1e4453640cb803e032a9f0cfe927c150b63b18553067150ae7cf8269191514863b58520a8530384a0a5427940a064c51f5403a58e09a40fd9402a84b50743fa542383364d4aa10d3090aaa5052a0fd29716015076892831ea837295c52f8d6f14c550663c58a7ca82f153c84c941584e20ce2a09c2eb275541fe3b6907ea8231244399540f84d21d92a06ca99142e1a1c574540b95522aec526847513e550263c49234a677427c99d54078f8a3e22655ca3f1956279298fd31f14c1501648c8bb7266d500e7cf831a96372c6c16082c31401500698b921ea7ff0c543554dc984e237229fec19b04714fee0ee819b04a208e29fcc55f0ac2117406f8036a7ef292c1bc8a7ca7eb09c40f193f38086038419153f1891a124433353ef84e218cc93f81a900854fb61a687aaa7d7075c0b653e995ea4f9e50c867b15354c9e9938a169fc33f8452653e594f60de45244879811621e29efc7630ebe4f7a5c5c03706822e2a9f1c2690c6605ec0cf927ea7c30a2c0648284a7bf010c0cd927ea7bb057464553dba62a2ba29ecc0e10bb6158a93fd27f00854f5e35293670e694e2e9c58a4ea7ab24249af93d394c24f4634089fea7574eac04f4e5d809639729e7c4bd279b4cf427041ad835a0aa275dca4d13fa3aec51d53cb897a4cf48f38e3b253b01249334d53a6ce419c6a94cf984ce0b8467c929ca08341045185369a6d22a929bed37d157d4b4e9698a82a7932c042bd8ad8a6d34da457952e386b64b8a9e3c799154d35f60c98d7c9f871dc49238fc31bcd4f1604a8042a787076410652e384ce4b8a9e0c9ff0cf2298a9dfc4bf0baa157a9dec79514bd02de15480b705614eee52b837314dd44ee8b4913aa77309bc15853b79212297a782cf0514d94ed65358a5f0af629629d9ca6306e629ea9d5c12b27554ec61bc8a54a42b485458353af8f2a29629d6d2bb160d4eae0918562a7531e543c48a6aa74f01d42705067888a419a9d2ca5f0b82296a9d1ca3705962a129d0c26705ba0a129cfca590f1e2ab29cece5f0abd4e6e22285d70abd4e665388a8320d629da9cbca670f322bda9cad09f0ac94e4e55b8cff13dd4e463cc8a5aa70b4e14021538f94be1e6456b538d8f1e) (q (ReplayFast.packedGroup 6 0x277c84b8a38a4cb1f0c14e4c999e9a30b42e7429d853a1f34938429dabf60a7417882fb0f9e56c43f295a11212579a14ed5fb193212fc3b595c7053a0b8487087850a1e142c93287f12bc655ec73a8ef304d6101c5d48e3aa4cb1f2c95395c719321dac6b987cb0f1e50ba85ec67b142d0a76afd8c990ed60a743c2957a90bf2ab442f8a34853b57ec1598c99097e1dacae385250a1e142c20390bd0fe239d4932862d0eca0a740af81650c8e191421086d10d361f041b59063038a0cac969832b269a1e3c52a8a67147227fc19a8193048a22ea932ce3b089218bcafc50bdabf61f2c72d8a6b155a2b745418a351612499499490bc9ae712fc31686c51ae61d92affd5ff0cf619cc50955ff952a19d45014d7d94a235f450b53bda77a2b7aafdd25719321dacae38d1f097e57eaafec665039157ee316876502be2d3aafcc4610c8557de0c493a0a1d3060c87455f184d63faaac4c4550b0910f603682b90879326664c958914d61f3c9525589ab12396a66dc53d19b556263e78c99abe2562464c55f1abe2396a787c06d1b2a20ac64f8f0f04fd57ce3b6853b16dd57c63e68c98abd3190caf486449a93572c15f89da9933326495395c7193257c43e595f516021d9c56e8abf150629ac6a48a512be632961b6813f01160afc6658889110a30e444b80af22860eec00a8a1704763292afac62f2bd557ceaf089f6abe332649538c99150629ac51a8aad157e2bcc56e89d1131a259c3b387cb1602217c3c395f110fb0c9c09f806d05923c1c63d8f0306e20dbc43b887d187e2edc37688951b6e0ef459a82431dbd57c64fb853d2bdf19cc54c4c99a69a326472d55ed87b241aa64ccc990f1e295c3e5867314cd57ae0c18b4eabd34abc7ad4c999cb61d9c3e595e91932578617b8e089933571c3b38d492bc657ac3b195e1193157ae3b395992b8d57863c290e12bc157a63c78a55143a297c52c87cb14ce1d9c82389df1c120bfcaf3c67513fd35263b382e104ce3522af2cf750c213c3e0b78f0eabc7268c3af8c1b096e1214aef55e1886a104c24795dfa53e1f02aeec7c12bb70494aecc561190e159aaebc2ff1c114dbe9b78a3f14e2279415f8aa1153a29c451f89e51e5f3cbcaeacc2d1995574e3b68786a64b187c992843699970afc66555d186c610b42438412ab970ad415c89e0ab0f561c8a1485f96022a0c56e8a6b064e217c4fb82ff05d6235a42fc327056604fc783806d06da09e45288c3f05d2225442f8a16ab8f571cae595cf95d2573657986691601572eae395a4ab931e3c4ef55c78f9649c2ae2cadd2b871e2456f50bd9e0e0bfc4fb4bad84ce2eb485e55c181f201f2adfc50509d956f682389f89b2301b46c855bba00e27daadcc5c1200d56de33d8a0ca66f48cc99b524fa49e2aa2adacaa91fc2493aad9ca7914c228ac5758aa315a627b41b98f06ab63242453155af8f2a2bd2a40d481292956b655c8dd715ad560e569866f14153f5e3ed87d704ce560c3af8fd70da62d043d290e7050e056c03990bcab5709148af48bb9176430aad4d04713bd569e1d18042a5a74b4c53555a58f1e2f627a1c3a11e85568e4998b54a56f1dac25f85610abe017495b4de58eda3792ad0d35f1605567e58086f91611567657286f915d54d3e024934eaa5754ac4fb559b88da1bba465caaf119627e2accc62f1b1d53ce1358e510eca059ca7955978e021bcc57e5595897a162429684deab2712f42fc50db8306436aac8c4bf1b1d563e1358c98ab1b1e54581558b87c22a6aac4c7cd254d3f5e133876d25f62e7c7eb812924de0eaaac3cc2d1af956163b5851b2af5560e3b685f8ab03163c040557b897e55ec287557f8f1e2bcaabec13f01610dfe1bf8a58aaf7142c02e8e74856f0adc5194e758abe39d42b355799dbe3c5aabbc36d1e0d55d63cc8a68801301bc0044bf9811a019c5fc55738ebe15445b6893aaadf1b8cab7557196ce1e8c0c58648aadf0604324556d8f3229f2ab5ca71143e346c4f0556994be296450e8a55128a277aab3c48b0891304e81c9451180a304c3d5556595de558e53f8a4d1afa284aab0caed14fa292c6be8a10aabf30143d58649040e0d7aaaec7731b3d556e56b813f13e155660c492deaaaf164ca86554986b65522aaaca7f0cfa29e2947d28f14c1554e53e82c11495544ea8987992a21405680a89f2aa23297c52a8a3914b654444ef529f80924a7aaa8c77307421f02aa7cf350ac2081c07d8036aa9b2d9c2a886d525e151f6a3e94c8aa9728fc50d8c8313b934eea4a84430d49238e3af8b670aa2238a49cc9391a7555260c293a0aa8f2cfc0215545847e3bf249cc7a31271550e57b95418d162842a9fc049008e1cc2a9ec523013954ee531867714ad54de7f9869b0b1e54da6edc7251bb554e69738d830abd54de06e85629d47123c7515535830e3b92a99c44511c549263b992490f8154c6222893a86cb2d840fe836481a7047c09480d2a59b0bb49664b6d88862db2a97c39325d9345e3b88d16aa5b4d3457954cf806611b4a67552b955a320c51a55298c5a2022a93c6db0dce037ca2f55258c5a41a29c3c11b270d509ea138293147d548e6399039024a499aa86d50d18e554865b1871d2a1d50c6222951f28622cfa8eec44523b9547e71a90689bcf1dc46f3551d8f162afaa8ad515151d50fe2a7943ea80b) (ReplayFast.packedGroup 6 0x217cad7ca632b5e298c3c787c315e5217e42f93758f9e4dd4b11ca6d0fb64ea29bac7cf0fb64a963c792a492b7320c4fc485f853a16d4b12962710be296c5358a6714aa256c96d8a6d26ea1db417596231c1257eea4c8f88a6eb1be44d0894f14720de415a8e25127a4ca64428bc719520a4c14a937509d94b6e3e18a6a92b7299cb128a6b0f864ca4af3876d1cba0ba44ad83ab1bb1256e096812b12b5217e14e962725b609cc42f89092bf604843ca9222824314f400c8e8b0bfa04ac0908e0aabf709cc3ca95fa90bf0a74b13962510be58b2b17cf430085217e3b387c304e62c0442f8e092bdd58b614e96252c4e4b6c3e18add1506259c4e88abf1602263443e89f6a5b74b6cb12962b8f862ab2b13c29d2c4a589c3eb8a6aac5318b4362926eac4f0a74b1287cb0fae4a92b12d6010f1e296c72d8a590f3e4ed452f85b514aa299ca0d900713be1d9c70482ff2bce299ab11ca670cd22982b10c467096d587e7ba860eac031f2c72d55e984aa061c397429d853a57a40df8a690f8e4aaaaf4c1bf257d0a760df8a69053a1e3c58287c925550a760df8a6904e60a72acbcb0529322b9aa00c27128014f563d693d4a6a300649a85503861643ea8c4c77523110c3e366830e99f31db467c4bad897e2eb2609d571182546e61d091b89c9f0d4c7274b6984e22da28e6c2f32399532639c94c899bf1ddc66f51f7852a023c04691f69e230b247884ce99d5233a2303c0530c0d50069159400a5c700c497151d18eea474243dc87b006d4d462999350986b1dcc61a4ef185923bc245dc2b511754c963cf9502a1fb43f4073461d8c3a4c92a3ec59328f95136138944ca3731cac8dc525f8c66497a8e4c77523912dae0f18b6aa2d709a48b54ca18d3e32825b4c1e316d1431e2be90c6aa6f176ca9b54318bda50c2a01c03528054f2e26e93caa4ff09c493f51cd89764732624c56b18913a862f48ea097eb0e6c5fa50578596415aa77c52f29dd53f62ca94fc9d1b00c474651c78976471aab7c7272a1d53263269596835b1ddc0d64d578a2e355a91cc26b2471451e2f2914696771dd459d4cdf8c66337a83ac77120e940d623690349acb18bc6b24ecb8ef23b2a6afc76f1abd2e963ba8ba49ce718d47394e678616399a6a4c3af1a91501e317956ea707164ca644b0f84e62c3a8abc75f270513ee24684fa96571ddc59548c584d62312227c76d22ad0f4e22783d2848318ac12045038a06395a86ac20b21a91cbe17c872e86e30dc409b8c26a49f1264305507980a601541de429d853a493c0df940720f1578e037857d1e05181e09b86072b7d57462e195b1826e1832a03caff15e22c3431686cd0c8a05f433a8a14a49f06fc3fa429d837e0a7492786c7280e298c5348a5914aa287440682cb12362f3461f866b14c218b4786864302de0f6413b95259f3a1312383c37b0e0e1ec2a03c1bf053a493c3e286c72556501ca17c7951509501e7d082cb0efe246c61f8c9b02de3c343ca926595ea19ac575524fa80e0a728adc791150941e60df9252853b1ce40df9079053a495a83cc9a114d22964535897514be4ed452a8a1d059631f4406891b1faf07d483c429d837e0a74a3b4cf18d8a549214eccf1257a0b2c3bf878f12362bcc61f8c9b02de19ac6348ae8837f0a74af187d91fae1dac25f85f9053a50bcaf187d91fae1dac93287db037e55eca4c85292b66456c92795b10cfe295a6a3cedf1a8d4eee9dd8a8d14de288478389e2ab631e548add265053a50bcaf187d91fae06fc3ed876b2af614a45578a6d15be571c7828de584de37920dfc4bf0ed61f643ed85250a1e1e1c73a899f2b620d8c779915b017a0c047e781bf0ac22d9c3d387a3278556c63b593638c5a1b34322815f1bc53f5ea17829d2bc658047eb949926ba26bc9b154998c5a440e36695e89faf578ca17829d2206585cae8829d220658043ed942f26be3f5c3ca8a6314be296c52a89df14721be42e08ba71c493f5e14e95e324ca3f5a881d60124ca0a74af1942f2932440c12495a1ab4224244ff86752b61440e31686cd0c8619140b783d90fb61e5452c8a5f14b629544ef8a1d0b8201b41648c9f200e23342b4887f22063cd2b0ec32717cd5266932829d2bc650bcb0e82492932568433495b0ac3b5804932829d0fb650bc927961d14c6257c4c289c1154a2b5453d8ab7145a21f44f7561da49e19a4ad9524fa49e299ab00d2652bc650bc14e8af516065804b0b961b8cd22baaae8c2f70a7a57443c38b670f4e58663ae817f0509585e31686cd21fd3f5e1708fd6ac2b18b43668d6aac034994a178b03053a578c3ed92a12c0209249108a9a84930bfc29e87870eb21d6c12486cd0c8619141f4818716ce553a124c2ff0a7a1e1c3ac87db2ba216645b387a70f4609249e1561395c25846577960f8cfe2a42b06c17d2c171d7c5a755d18a7a1e1c3ad855f133e5742b04caf5286719d450c4cbf8ed6143c65f9432a0e70fdc8394e418f4a39047f45607ab821582716ca2913b638b450d4eb5957627cc9168eb4a7274e4c5245605ac061eac07d835eac0711843745601955e57ec536524f94fe0dcc92755fb958225a44c789d513f228dc5428adf10fa2c0a5d5ca7114462eaca134c6d8ed631b2af1d2651f11571e4fc8a371e0e2a12465c8cb146d50be3eb829ca653297c52d8a5514da))) (q (q (ReplayFast.packedGroup 6 0x2794a8a82c9027e387451f83bd06ee34aa655ca710d7e32ac33a8a049b3b1f0c6ce4cab9542288cac68aaf0ece1f0c55683350f162a9cab78673150e575c4f28e1d06d6194e83293f48c071df414e863d154a1afc5118a71110a2f1c30186f30df22a9c557862d0ece19d43398a05150e575c3b386f113ca0b24a8a8a3f0ca640a45ba465393ca28fc74186531955180e3be829d0c7a2a9435f8a710c06370c5508aa5155e19d4502958d1286203c4a086ed0ce62a1c2e08739144625ec4aa874513ca09247004745859204fc3078745077a0eec198833329eb0df4a7a558d8b8259026e1c7390fe1180e5388aa10d7e288c4bd89ad12aa1d9c3e18aad1b3a370c2df85c30cea19cc5028a872bae2794164813f0c061d1480085810afe34aa301c335077a225444c8c03121e2d5430187469b871f0c5388aad0ece19d43398a05150e575c4f282c90cea28143c58aa70c5a370ca8ad31705d2453a6e1ca3f178e22144f28cab0ca23a0a6a2c49d0afe182c6a28b549b3b2ab435786b3154e18b4ab78ddb26511afe55487d7155a1f2c6e1463d8d7e18f45168a2b0cd228c231ec6bf2c7a1df414e96470c7a2bac5708a7915a6483cace8ae51b3a19d45064ce984da33a26cecd9d127a38943d8958d148d367655a90c7137a260c4ae8ae1110a2f1ca8a8dd709da020c20184012c86291c3b6826d05d21e1c155853d06d627b43d882c9027e401c6ce89430af234ac40783ba8c7b1afc31e8a7b0cd229fa09dc57d0276183231ec6bf0c7a2adc3348aba99d35164901463dac8e1afcb1e863d19d2592cb268681141d593e09b860eac9b19fc56a8af50b821df414e8a910f222bb412489ef2ba6022c04196491491592e3348ce88f3b1e7459a5649833a33b2ae9c9451f6a13c2676c76d04da33b29d5c9d526d227e2674c6bf15de33a43378a129fc30dac7f0826d24061b4ca2c4ce98d7e58f4b238ad9245a431c5778b032ba6225c475893d0f222bdc4d786bf2c7a48b45778b030e0e26244b18ad90c7a1df414e841527561ec4382824913e604fc70e8f45066233a2124c12104914eae1b58fe10eda09b417487871c66480c155853d16ce110c9d555d3836227244b18885178e32042768a9526d2100c20089f32c860bfc29e95d31499591e35f9645954a2a8c3348aa8ac870de415a91f6ac8338943d88a3f2b1b0dacac6563d8f8618f243cc13f2ba23dd40358879098d4da66ca884b10563c4231ec77d053a18f451a8789146e339cab78fab0d723caa31ec6bf0fe21afc31e95cea653010c35cc39f19b518f63be829d0c7a478c98a463d8d7e4ca43b3877d053a58f44c289c115aa29ec9b48aef066a1ae43d089331b2a20ac835863d098e0f840048a9117ce14f45b78a48ac7b19a4b1e563fa4fa3922b1ec78b23c62bdaadfd56f00854ca63be829d0f162a9c8f1cfab21ef49f4ab793f49f5711143928d2899b703846e44cb7939e566a35fc7d70f9632dc35f87cb0efa0a748f18b09241611143888d288d7f1f2c65b877d053a1f2c66d85fd024e04b435f8b091b92482a687c76d04da3eac1584cdb8f9632dc3e5877d053a478c55f8b0915ba2bcc5568a8315d248cc9058d0f14a24664a518cdb1b91343e86389d1131a259c39c8379056a343c2b485790c6a078c9948897127a1c1c3d886f10e0a39cc353803101be51941928bf9076e56fc09b887721ed4ca615a93289a1f0ad41bc8d0f2c7a23ac49e860b2ba21c1c3d88705105222f4250845311862d44adf800123ed58f66ca8885178e3c5c65490c309da065428251e38f961afe3c486be99b703848f146bf8e722bd45578adf150a2bac82389f90d7e294c3b682eb1c1219b454d46bf955e2b7c82389f9066a15ec4ea898f12d22b0415a8f032bc658d447589332ba21e843608cdb0d7e20742df8829032a0dd48618883187e07d413b4cdb80ca343c54d860d0262336cb1bc66f143158d65578adf0af63c0c4ea898f1b2a20ac90b962f801209dab13c0e10ac2159c22f8de10642078c22453758f1229427a1cf43037e1764b1852ab8a6e1e1a7a1c7d91e85494ea6d8ac09e87589c0df429d9e8629a49558f43053a28cc5349375160a58bcb0b9252ac5f3d0c9ba9634ab5f04fc15f8ccb1102421a9bacf4325a13d7e3168f5e9e874dd47a1541b8cea285a952c7c314693d0ead7829d1e862874a0d960114ce58bc536866927524a94530562f85c21db40df85ed0bde58baa0dca5b14aa06fc2da8a392c02299ca0d8a6d0df20de43d8893d178e33fc99c89df0242579aa0dd60114ce28e452a8a5b037e16d43b3941b0f864ed2a0dca5f2836315caf089deac031f5cb008a6aab1b1db494ac2e91bb13d0e14e8f431f4258dc94a92a5ac2e3e2294ac29d254a3d0c94a86692b1958de95287f11e871f0c7a1496b874225aab15ccff1a16332a7a1c1bf0bde17b43b392a52c561e3c51a804305c23d0ab15c78f150628d45808a510cea285caf78add157e2c045e5853d13ee3294ae752a58f961f5c952485f8f1e58aa14ec85f14d20a74955878f0bda17bc5b18b052c6e1e6457c963b8e4e58e63669342ab7f2d445db8ca92b7d58de42f8a6925561e3cb1acb052c671f14586562d95d61b3457e485f853a217c2ec962d2c6329b43ec93a8ac5b217c3ec829d10be589e2ec92a4ac4b2a1463d89f890bf) (ReplayFast.packedGroup 6 0xcd42bd878916aa2c0c357921b0c5a3d7c322829187b205bc8358bd117cd06d620a829119022d640da42918b8248cc529876d04da58345d4921a836b10540da857b20d6106430541b596122944905876d04da58345d441978fae2c0c91687910f623f8457b40058c06048449988eb112e18f43be829d032e23bc3e1877d036a0ad41eb800512da264435f89f7066a15ec5aa95e32ba21d043a186bd0d76182c1da87fd0b7e0dd459a41b5836a1f0c3b3904714a20e6c94a41b58f861d9c4fb89dd0f1609b4174914f175227c20cbc121127a23ac44b86030c7a1df414e8291036a0f5c09f82c900da06c431b877d032e230c4668bb710623ea46db8945211a02c40418051002e204c40c882911fe1a4c11f83bb06d60dec529876d182d0f5e09f82c900da022c84395d3108e2d445db84eb09e5065e0d88637032e170460a8a52832f320c2bc8c9f1eae2ffc09f82c900da3aa41eb80b11036065c6c290b087af21244238c3f176e42c41f288a920a600a20cbc0171036204c40a840110ca1ff432a83310426065a148c6030c7a048449e8933266e0ad464b88cd10fe0a4447c83350af62d5413b86af02de3c3490d42918c7a048449e9337056a180c64b88cd10fe3ba45d888c3176e3ea45a88ca911ee232447588970fae3f242df85c115362754aeb853d04921d6457e895507b213ac32a84f3032a0a445c18b3503da0f5c21d87fc89d7194427582969f933aa427684f107ee100c20080832c863f2454d53378efa0a748c287890f2233b43eb9337147a092452553378eda09b427f9336a4971f5c9394e2d8eda09b41544ced94a213fc54c4c97851e53c454d95d70a7a1d646768b090fae325a676c79f20d60f64ac648f9961248cc71248ef8ece1f0caeb8a9928b62d543c586af15260f6e3168d6a836b27e42e08e2524950486301863d0efa0a746ca8bc7036a0484500867514fe1f5c541939907b23d7ca0c412194ee04843398c8114fe17043e58a84824329dc50f8a6f07b6575c29e82ff0eb61d743b38a85024217046eb84ed0f22020c1fb8a7d1f92382c67887d72c4e23ba1edca7713c2320c2bd8a830f862a142e08cff14761db413682e9229e1e445d48a7c836b2f1c31e877d053a06d439c83db11f228a451b85c11bae3204276808314420fdc33a89fb1f92592471648f98efa0a7418981b50ce619d430183db178e22144258d950c7a18dc5ff88f9143226542e084ed08061004b2188a71b3a01b4164813f1906327c0588579103523e63018bc7036a19cc39c83db0c7a1df414e88f919da46142e08dd709da020c1fb8fc9147a1db41369337ac1a2ea4a634fc985fe006429e8e0b1f9210d447783e9009212da8c2ca9b09fe294a676cd95051e0ad48c28a9b2bae14f43ac8c9792aa0f6426284c90ad20194676495580323f2421b8481183612da47cc603036a19cc33a83db11f22f1c4258d950c7a18dc3be829d192e492c03682c9027e320c4a28c9f016215e4041881b080242c432a85c112a9492e60a89dc992f2f1c7d482b5230a275464b89f8a30b2f1c44285c12032194427651798efa0c4c14e4d9d8cea2762676c2ff2bae0064090853d0eb615848f780d09037005c40d83e487b706d431e877d053a1d9c1ed899912e228a433a867313f62884aeb89db192e305450d4c97827e2f1c442884b1a92022c67f84f308f202bc2e18651002e0a64409837510512ce68c280ae87b71df414e87c30ece06d4425860307b619d43398a171532575c56e876713ee01b416489452a2e020c136839b05d20aaa1edc1b50efa0a7431e860306260cd43be829d0e7220ac6ca90470af641ac1ec86750ce60f6caff89d909fe27f45f3816f0c8e18b43c58a1087b71d9c59c95d7192e0f6c51e4c97866a20ac5f3816f0c8e18b48bc4b399b2a2ce4aa58c158c5e545259cc33510562f9c0b786470c5a1e2c4f848a7940613fc4fe43dbac1a18bc98b41b587b6325c1ed86030c7a33b459c8c150c7a180c4538bc7110a36545ff81b5266e1f5c4e48b03245a57fcace84ec836b0b1c415884b1b3a1f5c0da89f29b3b0b1c415884b13ee06d6036813f016206d468d4ced87b6180c31e81b11672229e4538c1595b21f5c56e48a7978e22146ca8bff2c7a2f1c6ca86370efa30543eb89f3249648b44538c82982b2f1c6ca92332a564d54453cc81216215e434983e5114e23fa59cd64b2b852556529818f19d90f6e301877d053a1f0c64483db195636746ca8bff191223e444290470af63c5c35f87cb1392284caff84ff149a32a40c990c306ea141432a43db8ece2f1c6ca895505fe575c3e58ad913922c049e49225152a41ac27983db01062ce460a8a4c96732f1c27685bf09e6045c6ca8f1717fe23e459c8654ac7b58f499bcbc7110a4cdab25cd950f3e41ac1ec921b1ebe36a2b23c0df064559060708d0e992f28c451b87d7192d58f63eb89c9160648b464084ed152a5676201840109fe590c526533793a22c24919933709da13fc20184012c862942ac6d5d70a7a00643ac87f1086e1d443214e0187b23d7c9394955995625546cec7cb15b132ae3e58b0092ab411c35fc7cb13e5180e31e877d053a2a945508a7114461afc3018897126624f465586f30df61be45538aaf0c5a1d9c3e18d9d155a0cd45aa85810afe19d43398a05150e575c4bd89ad12aa)) (q (ReplayFast.packedGroup 6 0xa741a5826905c21db47288285050e2eb40ad8b9f01721e1a43cc5c10e011e7627692250cd2583a3a1d58315a91c0638087b08e271df414e80050e861c46134863503c61c4c8fa87110086038419094931f3d1c4e38981e123e91d0e3be829d23c618d43be829d000a1fc4381c1e304d20d2c877832101be2d0464592fd29a9115e377959b1725013e22b87cb009d18f636c8dd0809f18bc3be829d000a115c31e804f03061c0a37ec0330df91ceeaf78b008e1729443c58a4a8e071914323846b28561bf601886ea8df72bb435fc78b15e518f63b387428c1318b4134818329c1180e2bd8c5688ef00c40c58b8888af001422b877d053a013c9394457800a18b422b86c521fd115e002877d053a013c3f843b985ee0a421bdc2f51fd50a461348f9f21da0a1c0c58073006d013e134834b0f86013c10f82210f461664a2a8c8a844340dc60286e10dc6037c6918c1903ba0eb409680491a01087e17090e8809f18b436694550c8900163be829d000a013c10bc7670f862afc3a18e86809f001456094db000a2b0431e877d053a1f5c983862d0d9a013c3d38b6703b64c2497e81f58aaa0c7a027c6cd1e6a516488a40058c7a1df414e8603000a28b402787670f862bcc3a18eda809f29ec3be829d15ea07d491d86f10fae1c0431686cd0d4a1a9c22181db009d07d657a8ad524762bd43eb8aef042e29247b981f504da16a43668ba9015215442219120842f170486389c1130a257ca788379056a24f449f8941128636544158885178e243c376880f19520a5427690c103da02344108217047e1ffc09083d10989085e4e0895f104213b44c2836707fe1ffa0fac813245104862b483b507760c943048c230f5500163be829d06261df414e863d000a04840fa8a83042e1d9c3e5874314fe1bcc53e42178f122a120fac77d053a18f400281210de2180c1bd87ad0d7e0a44644833508ae085c0fa85bf0b861f2c4e48989100a24343c5870a842f085c110821f117507d619a857b056a3c0c3d68477105622145e38be719523ea43c583b90f9623a44e481f488ef1eb447595d10f1611dc1dc445788ae17b42f780430f9655bc98744778f96262222bc7cb20be29321dccea90c1611dc872870a85231d9c3be829d0de218dc37983b908ae28bcab782910bda330a148d56f0f820e7c1488f2a88af1bec37e857b0de20cd415a879d1b2a22145e3845700ae014c83c8f8d0c21115e7d48ca920d60cd42bd82b51e06019c00395e3105a229422b85b50f820dac78986bd19d633845aa44578af635bc85883e508ae35121dcc6f30efa0a7437883b9145e1c0c50d43b98af61e746ca8bff208e3c5c1dc805700a61cec80043b98f3a2f1c7d486fb0dfa0ee427884f30b8614121dcc335118e04dcae8811511d223cc601880f07722d523cec9330e762d5235fccab131a274451a87ad0de20c2c2a486f30dfa1bec57d870314a21afc4428ca90f39219604684f28d7f2bec38186bf14a11d061988f748d7f1d9c51a874113ee1afc499867311dd1d06045886f2052574a381c39b29450dee301877d053a18f400281211b8621943c48a3716061c0c1bd89331b2a3804835437b8af62d54357837b24351c0e4ea898f0af61d0449989351b2a2f1c376906b208e3c5c23e95d107b227e47af918515fa0ff438188c709e521963be829d0c7a001409086f12b3e2c2494988198c5a20563628f9482431bc43eb87c302422c0c38088138c5a1b3440441218f861bc431b86f30df25324b169528800b18f43be829d000a04845418789150a1d9ca0c8743836a3eac93e4291888a34a20dad56f0ca504863eb87c314fe2a143c88a7d0242065e3398a6e82431b3431687c31f1e190c1f49421009f4454a384005a2f2065c002804f13f619d4644404f832e001402784150f9657fa027c63d032e1f0c00281211266180c02786bf0af62d543c586af036a0a4433a862d0f962bda0dac37b1421013e0cb87c3000a180c35f9047036a19d402746bfa83632aa027c6bf009e13fc3e58a4c836b229c4ec4197824224f431e877d053a065c51b85c10f121e443d894f1146a28bc1b58a1b0d9a33a20cbc005032e06d43a1867b14311d0e3c490bc8e832c24529857b16aa1db4136878b0d5e2bf45d480a9088a1574349d1991b9106d620a87d72bfd065e3018005024224f4499863d0efa0a740cb81b511f253c42bd8b550f161abc57e837b8c5a0a420dac93d036a1a4c3c4941b06f51a4eade8b0886f717043c487b124162c0452889f706d618b43628cf12036574c02180832c8106d68c2878919d9065e0028121127a1df414e8197036a53c4a1941b591d6225c33a8a19114e25244b789d90b821d12002c121127a1df414e8005036a28841bd867319110dee5108a370f1228d43398196836b00144a589710c06048449988eb112e18f43be829d036a1d9c3e18c892bae28d44ed857b19ce04fc31686112a2a286c6a4824910f21af47fa424986ea08fc1dd41b5800a048449e863d0efa0a7451b85c10f121e443d88a35145e0de43eb862d0492545450d40058c7a048449e893311d6180c3be829d000a105433981b50f860dec3e593c916021e2c57b862d05221abc5aa4291866a1914148864286f71f0c3b387cb16022934136960d0f162ea457b41b58ce6065c1bd81b489d74dd4529437b91f2) (ReplayFast.packedGroup 6 0x32fe3a28bd10ec618b44cb87d90ac611143498dc923e20eb40f0816d02fa32fa4cbc7450fb203844cb87590eb61d742b0858b25ce438c9398f8da5fa076c86a83209da3191c1048642932f1d143ec899724e523de07088f727b1265e4cb8049008e1cd43a287d91da23bce070856103c61d8c5b583209da355cc69744b5823e012493684b50c5126be57989af15d1265e3a287d924e61d143ec8997197f4fa43c489ab95e642f454c49978c5a475247bc62908b651ba477c0e104da0e641918339063a4b9c0f1816328de41fc01983688e8b001425f876b11ee17a40df87450a4a491c28784070f861f2c4d18f8d008655bc1388bd1132e23bc04e8ce711f34f6c4d586fa91df14943b588ef22aa006c779474591ee1f3c3e5800511ee17a40df88f90f863e3476892b7139e012c13085a90bd21dac25f8ce70e8a007404e8bbb197e123c2b38de7062e1e143b2816703913b4600288f70bd206fc3e18f8d1da2010cab793db135e584a7c6cb7d073e336ca9f48f9800a23dc2f481bf0f863b4425f826d1f1a23e4a068f951f923eac6e1d3db0f16370a7e4c5e920be19942088d5d0f0a491a7cac0492c4d3e3600288f70bd206fc1cd876b25293b4600288f70bd23b440df4f73897e2f4247bc2650fb623dc938481f92c2261c4e2881e92bb25744c189bd103d3cae23686ea9da312fc3b58bd09d530ae468d48f784ca1f6c47b927291df1dac04c82eb11de0362743c251034207226bec7d724e10dfe5358d7d1505099613287d706fe49c267bd4d106412f463178d2491f312fc3b582690eca23e4170816119ed0dfe47b837e9757026c02149e5918212824afc06d0161250e0b781c4854312fc285850f080e0a823a2c4bf0a16143c02e8bd08e871e244fb437fa4960996132895f13ca2eac1bf87430e8a29b47828af5150a2c0c5298a192b0e27e23a2c9e512be0dfc5d58265037e16d46f5893d128622144078ea91d0e1d121bfc9e519d227945d5895f000a09940df85b51bd624f44a18885101e0dfc75487450fe2585caf387912ac1321e21a843308c612da3a2cad514f64ecc507914313dd0dfe64393b706fe0c043a28d1f2bfd3aa6ab28a669d0f1e546f2c9ff0cde29825d5c26517562794002876b2bc25682674d609160531b617b8c6c975727942d4437f954a0dfc5d549e592be09940df85b5000a1dac67485251796339cada8eb11bd624f44a1882b101e3aa46f289e52b653796132895f000a33a4292876b1796339c75881bf0b6a347c1598e870fe127964f286691bc93ae614a8eb927613ac65368f05155e571c56f4e879bd624f44158e871d53297c5508a7713d628a41938c7a9d0f37ac7438f8893cb0dfc53889e514463d3452c4e878c5a3e3c60a816f1e6a0c947434deba6c237aa743c93d128620ac407956b04ee287475889da9bd71e549a287b099d31fc413293bd1f1209944af8ce92bf600143b584bf0bf237aa725d3bb14ad37ae6f58a6d1e0a571c5574deba75e56cc4d78de58e8a29ea4afc26512be3e22643c90914a9257e6f28004928309bc15648b98f2a29523a2d3b313de28b47838a6284cb09943f845a9abfe2bbc507868d15210a867e795d884cb23dc00288b904ca149465580050a4a1d1490e426591ee22e4002876b1bd6099415085b5114a48c40d88c23127a25044a18d95109620ac376880f179659142d48745082a257c3348a7f15b227244b18a311e2227ca4afc95f13822b5453d89ef1e2228b23a2c9af2c2116a64ae898314f22b4c5728a2b0e8a27b2150c4bf0a1e3f3c04e85670ac2012464342659bd622e447b85a9000a1dac25f826d1b26392c1328e01072e3a1c2839231003638141504e8782ce0ac2150d21d0f222a4c3438a1084cb12fc6c9826d24b6059c0b582a1080e4664a2b831b04060992150c76b097e143c13689550f0e1e9c150831a9c9700143b591549c03179c2f580429bd723dc45c8ce9114b50d445294350f22370e576866f1421361615a82bd13f535165268ced8d0227f2674c00519cf0bfc6364ce18f5611bc88a4cc3856a0a52655caeb160619fc54d4c97830e192a45cc62f1171322603690429897312c4a24c238e021e449fb4c17890e159a45cc8b9000930562cc8b67180a392a5e8cfcf0acd2e4e103818c970708240c64955897e142c02e855e929308ac0e4493584160da231dc0990c7523fe103944491f309b476882eb01b2179c8cc48f791920012477c02f055923263b58dea918f18b46a988a70ac91c4e0fa9308800b00143f280050f9e1c4c00287db258a573c389c0050fca00143e7871291531f6c9394713800a1f6c93980050f9e1c4a001c4510005229e06f8ff28e271df414e800504e21c4a3cec2fd1c111c4e31681e3042e4494a46832101be3fcc97e8036842f1b3ca2c404f8ace037c2d940058efa0a74027821700091c0ea8e8ab8800b013c5609307009e2b04002877d053a536c3eb86350e05013e02787d70e2602e63e59272809f1c4c02780b90f864f6c98886690df502e63f8804f0e261df414e800504d20d2ca1a879d0172229657a88798cd22c0a3cec59916ce05fc64540b9809e00143be829d069648e405c87430b821c4ca1a8269206e233c645817f02ba348cb0190ef08d6119c1b5926d075a21e4025893d08262f1c3ce842d0a7a437205cc0050efa)))) (q (q (q (ReplayFast.packedGroup 6 0x19fc5494ef38cc6199432e4d51881e22720fac1490ed23dcc0fa87f09a4718ac2078db1169d07d60a4862b0ed207d4024804b0d263d0c6918409237a12140cf8f8507d23542691cef31a453d0e24584870cb93bce2cb8d51a22a383a691c55f02b6582a349c65f091e198a0fac1490c561a4c0fa862b0ed223bc5d3cb67285a3492477c62701be301432188c90f5507d63668f8f11de1e9c0ae81f50d5523be3668f350c8623261f491148d27052431587691192440c34948c9829218ac2cb8b6707de3b42349c62b0c4e037c60290310c89189e2b18d0108ba57e20a4c1490f9a1d122c7c567062e2e1a117c2ff0e59085e243842c837f09c4a2b831b0646080ca2e41498e8a1f64939874501a6175446481be81a71d147a187450fce1d143f1874501a608bc0a48fc90e8a1f6410b858f0c4e1bbc01890dc8c4f162c22193d9209e34a22c7c6350b1d085e31682170b1e1b449738d2303c21a7c9ec83ac8b1f4bf40f194aa8293052406986271aa20d2c2c7462781a61d143ec9273042e527a117c0d30eda1d14349853718c1052606982690e8a1a4c29b8bcb11ee0bd43ac875b06f61f640a4927304d2189c4778237045208cc11781c30d5a061422186ee91df0eb402485db01c21cd47798f8d2a71189e93792fd075a4b9c14fc5db22c1052606987450d2614dc47b874504d214dc5e5875906f64b143ec92730a6e1f6455f8b09179613ac3ad949f19b600d42c59161273616d43139463174e27da069c7450d26052414f8f9501a623bc3ec858e9f2b0a7c0a4836b0e8a18042a487d9118f231c5a2c789168923be14f814906d61d143ec88ef1c5a1e2457a8b03150a294c51b8a19066a09140c988ba9c5b2bcca0d8b0091df1d143ec88ef24e52d165578ac1150a294c51b89f9066a10f2477c5490e8a18040a4836b053e1f6434980d3118e18b4477926f0da23fcc97380df168a15842da8d0f064a1e248144d0f84e233da5a2c047009605f49ef48ef842e18b42a487450c0205241b5829f0fb21a4c06988c7075a01242ed80e10e6a23bc36892e728ca0c943c4904291df176c97e92e72181231e55f8967161227445418a51146a27dc47785cf06660cc44418bcd2a5656249aa40d38a6e006417f80d3075a012c313429f8e8a1a4c29b88f70fb2163c3a28693118e1f6429b88f7003605241cb83990eda4aac14f927304da3fb43168043088a078c0b686410151231e27f8692914f2bd42a9d63715d505260a487450fb248c4905814924621d1445387d90aa65214275878911dd229e45380470096154c0a486930e8a231c2c786278a6e006417f8d7f0c4e4402453c7450fb2229c93948ef95060de482948a78e8a1f6466d8043088a39246e490e50151163e96292348aa71d1434985530fb249cc023804b04da1db40f083231f2a34ba2a9c53711ee09b43b685530fb223bc02185d7094a027c68782b101be51fc707815b02c60da43148167285a50022a9c26d0eda0bac3ec82a911de383c716816701be24d497d927282931d143ec88a7229e05243a287d90d26163c2a981af1689154e3ec88ef0eda14dc5e8809f1a1e4e14a3f85530ab21294314458f8b1e1d128a7c7450fb2453c93982711aca528a8a7c6930e8a1f642c7862f1ad605f437e914f0c8e383c1f493eb006d453e37e89348b1f336c02185d70b1d23de3b6915482931d143ec8693229e0524453c62f04e2077418d832311ee037c49a8644829313fc0d785370fb2052402185d7168a163e22288a70b1e26bc9734b458c5e46148fa8b4507d219048bc4b45968a191a8facb450c8946168c286470c861bf4a1d518587d209c447b864522f34fac37548f782ba591ca1d41498bb6038466d814911ee5054973514f89fe1d1429b801905fe453c02380a524a1453e8bf817d1c1e428c0e546938e8a1f8c3494ba19742453c5474dcf9f3e0c4486a8dce9aa309a46a8831b01be4f728a7d5b715c1444e15890830645439606f8934a1bb0824a1550c181c251bca538560a17b0774a238560a11b1d6c8718560a0872abc5608a53208628da829cabf155a28d421e89f6a0532abc5608a53146e11d44fc49978d8a18b480d46938e8a3d0c3a287e70e8a1a4c30a8996935f18b40ed8ff30d551a4e34987450fb226ba7fac6731605231e3ec87448d271d143ec92730d261db43ae875b0eb21d143ec89970bb616d410b88c70ab637241b583ad045e49bc67b8ff3064a3e7c8fc81011fea2abc5608a53146e40a4821c43d13f140a63b6853b0f06400605280ce9feb518c49e8bc728951a4e3a287d924e61d144cb85db0c5a1a4c69785590aae34a48278dc88d271d144cb85d7262e156434949978e8a1f9c4cb4cbf9da2190c5b4c461006d229e05488a70ac5265e3a287d9132e32fc3b68ff524e61d743ad875916d2162c97381db2002413c1d692fd1f1a328449d50018eba1d64a4690e321aa15543554b698abe4e6c8b0804316d2511410394529feb1d143ec8997197e1d643ad875d0eda49cc3a28ff5075a49bc36894489feb085ca46949f1b92037c7f9943b0c8938b6136832302c6343c8898e2c997f1d143ec8cbf135f26bc3c48fe195ea2a6c3368aea9f931f649394cbf8e8a1f6465f92729f2b1d8c998938505d6420a65fc745197e163c9738ff329522f4265fcbd1197e037c2ae8ff30151) (ReplayFast.packedGroup 6 0x26eeaea89baa1831e3c4ff4e83827e0ff424f8e8320a735643074c9994d62a0c56e8a5113ee28d464c8abea0533cb481486a8a0631e3c5aa8a1ca0533cb402d86ac9f930bd4a5a4197832e29fa7ddc295185a466a7cacad313da291c53095af1569065e0cb8a7a9f1b1c8c8674f858e4254c27b7c7691edd3bde0d282e90e7a370277aca5714ce3b8634689fe9c171c8c356458f82921da423a858f009217bc1cf80e10f9e476c3e687c30c6609c4915831d064612fc6858163069241fc76a8dcf081e198a2c7c4750f96163a704c043081e4daa2c7c4750b1e17b40a487691195373e17b8110972f0bd481848cb8c6609c4021927d0e56232a2c7c4750292163c5a4c39d1abd163e0a4863308ea1da402187290d263d0c3e0804502b62d24b05858e9693010c0a487690c6611d439480450d26067c5d94475829218cc23a48a9a1aa1d5a05ec62b0ebe1da420585251c0a14443c380bd003511d60fa88a901c204b46e48474915308ac0fa814908ea22a425f87e7169217f2454c47503ea052445487690ba64c142fe48a982921da42eb8717172d11d6454822b83ea05243b484750fae174c608822b00853716541837914a1174e24684910cb911d60fa81490ed211d4138922b0ab2174c023812d1b921ccc46545d38ed2010c0ee8717064508ae070812d1b9249ca113c22b044e197a118c22d0462197a23ac1f502921da49f885d3009601243b1855903563eea0fac1f50fb2052498184749aa328ac691cab5148e173c4f64b6b958228dc52985cf13f12d16a1692e688eb07d43ec81491dee11d24adc95b155d11d60fa87e308e9231e0ed86cb0d4d11d623a8fc903e91c4e54a86f5152512d677a8aea88eb05240fa87d90e26078c13887691b8a12fc38b839907120384190832516d6348c23a8dcf28b23e7a23ac1490ed21c5c08f812906d618042a484b50a6e1e1c15988c708ea2c0450b8a3515d22a0c99395aa918f382c46344b5823e04a41b581491aa2007c5a2853b096a56040664b45968a5032691c1490ed21c4c38b811f097e348ca9b853701521914321855102b618a420e866296d7078c13887690e261c5c0708321023e12fc694865d0cbe2dac2a8840f02b62f5429b8de1883a18a26e2c2712456052223ac7891c5107d60a4863308ea1f5c0fa92729a1737846808b83806637120fac27108ea1f5c0a481f506d61da4388870d1dc2078c7398b490cbe0fdc35380df0e2e46640c7819f0d5e1b14190838917060c9425f8d0b155e2b7c5428a3714a62c245758d850af658d4ad14d0b8f122afc9198a51146a2a0c2768d0b218511d60a4863308ea38240a48ef7969249ca704c7db03ea05243b48475009601241d681ab0d252fde5fb85629a8b122c2438cde97ef09c497c44759a8a11d25c1c27102922fdc704804327de2e0c842447583ea11d40a487690e2e0e243f84ecd950a3b3450c4e0982922fdcb1347179de600bc480865e88eb052431981f5029209c4915847519c21da432f802f0712038438b4ce1846e1cca38bc14903ea09c4915847523320dac0c7819f02c60c84192834b0e2e2c0c5428a3714a62e9c50c47178f223384525447584e23bdcaa681e30f560c8406f8b4083eb052423a81f50fae05243198e090e2e528c9394e098fca1f5c0a4876904e2304446580430e1a038419c831d064605740b18663081e382401981091a0138261b4907f1c120bdc76ac0a102b204ba704ce091b4936fe57b8f8d15c52fde1348b2083eb07d40a487db1b7e2fda6a2c63302912fde5fb88a903e92fde0a4871399b62e5a1a0c3411c9107d60a481f508eb12fc117c6330e2507d60a48633045e012c02481f502921da423a8409008a12146a2889d17ee3e126a2c22f02921da4025804908ea011424287210d26063c20481f504e240a4707889d064a3e141fa846b1a8a40dc3f84d459a8a38a676a8b029a8b48746a2879119c328bc53e8af727ee28445d3c245117511d611781f50292338423a927302921da45d344759baa11d465b4ce199c205241178dbf9c5249ca670c149045e07d41f98f951b7e121c67087690d261e947074bdb95362f6c50c50298ed206ac66f88a10552122ca094f95829208bc0fa83f30ed21a4c7a1865d1c1e12143d28ce09dab3b5450c4e298e42528a117c22f0fe13506331865d046a1cca5cbd4a30e46010a117c1490c6605243b48ba7045e07d40a48769172e34943b188cb0e6607748ab831b069a43bc0c648cb8cbe06a40b193f28e271da4692422f829218cc0a48769174e08ba23ac597222a2d9c2cc8b4103b61c4a117c1491c523e5420a81b103ea1da45cb8d250ec622740cf83f70cbe1bc43998047217a07748ab822b27c6037c18d935302de08bc01b8325089a40c415990c108ea43748298d412086232c6038a251dba279a23aca7114e629dc5428a1f147627842e084749a83350481490dd953a2a845578c07147d40a68149052a18348b4a058a30a0a72b7c5598a29148a27ac1bc843ca053410c8148ac1144a279c1bc8ef0a05315f46038969131e27548148a370b8616fc30293ab1a56225c1de4c078b82301a821d36d14a5350655a8aeb241e291c6a089eca0631e1c21281c8972f2e5c3b192030da6110c3d593ff0ac52e5e3b29483172e1b543d54e2985d238a27cacd510291301e60394f09f1b)) (q (ReplayFast.packedGroup 6 0xc9ca6542a38e7e2c34051c76f01460a8c6ab8d7301460a8c6ab84bd0bd2305c38f932b297a361a776ce351dd940b656e8a6b15063d3451a4d87aa46476a6abc0a3054617a46ab85892495355e8ed86310ede12f459f8561024a1c5a60bc71f0c6217a45a491dd16fa010a151c0a30546305c6ab876f0bd24b2c31584bd0eca157c9a3936c9aaf1dbc9624c178ede0a8c31584bd0eca028c2f48d871aae16542c88c169c13067c8e24d579bce12f42f4855f0ac24d8409292b700850a8e15187c524ae0a8c05187150bd21dbc25e8b4925f22df4021840d0a2a40b428542a385464b2c15192570ede028c2f482a30c66378c13593308547028c15185e9097a355c39486331c12426492c839f28514966394876f16963bca704c76f2555355e2f48b490ede1cfc25e8b7d19a2010c2c992fa854717a43b784bd265a2fa46ab8123081a2d2c73a927d1bcd028e25e82a31c1216242ec8be9167e476c092840f005e028a704c2a30e3e18c43b78e0924b21654925951f1e154966151871f0c621dbc25e8b3f1e15492e38f91db0c621cfc84c85932a664d5497687f48547361c3b784bd1c12496431587650546492c2c487c72766157a151c76f0e2a1f049db865f0fa60a8c98a524ba6d61dbc92c862b097a1d947048d872766157c2b3859501c6012492553b38c563d0c71d86430dfa32fa9b5d2590c5638246c3876f0e7e12f42c987c90abe4dac7a18e3aa4b3361c92c93b2a77b454c3bf53b3a766164c6c39256a7771a2454753158ede1f041d2922d04664c529dbc76f009257729d7d3af0efd4ece6c38e090e7e12f42af8f2d28824cc492b53b18cfe2b9a9d7d4690d064c329accb010cfa2ba2998c4bd0abe3cb42b087c50f924cc4aab4c178ede12f43e0935902ca33540718c170b594eae2c987f4a7332afc5418ccb14a14db60af956708c219229b5c4bd0ac25104a8680dd2abd4d8625e855f0096011c71d950ca6b30124aed53559abe4cde1c987f4a6635814024803508913af67378b048937248c37694ff1cde4e044b3898d15ba2afc541860d0c16574409e849b1d794a1e61f8e6f250e2ba2993c78f14c21a144ff5315881e16b2981c27125fb18cc70f4e098ede38220e9d0990b22164c2a781d32849361e3b78d86a5f74adc2af4d87897a361a97ccb4920be0e6c1368729294a010a95bc76f256d4b1625e8bd0a56f18cc7a152ab8ac20384465529581c257626c6c1471b194a4e39f87f4a50712cc3ab46b795f22b9c35b8b04a4b72ba49419358a44b1a0c3428a02915342642c8854f03a6093425988a9063d272e0d191c48e7f1d9c39f84bd244a18c438f87378e6e2d7249bcfdb126e272a8cdca511b0a466a73ace75089257640198f909c1317b42f78e08a497103c0b28662a48f068c2d6523b966628a291bc13d076d489691290e4a4632b745288abf142e29ac4fb836d2baa450a916c7292bbd433e58090cf14fd489639f822f897a08ba907c39f1dab038476a4b33866a2cca64ccc992201482e25e8dc29f8712f48d64dc384de48aa47cc1a522fd1cfe3b384bd0f861f2c39f8dc3089e367c6d188f89b87370c2f4851b0e7e56141cd8fc2a3372a0c50b8ae914d628d41228173064e457a889c413190d370e3b3873f097a368c39f87c3097a370c17592570ece0e6c98b826d02d6059c889514fa1060ac26e1cdc30a621d9c3c34dc38f86453c39f8767097a368c6e187c32336495a8fac2c713b1466e25e876717a1370e39f87671b862dbe29a8b6e9b871f2c39f87c30ece370c174918521ca417c1cd826d2a7e027c15551858bda17bc3de80430342395c1535179abde2bca39fc7c30e7e1f2c25e91850a6245e4ae751858f861cfc8a7c7cb246d329625e8d2e8e7f12f43b3873f17a23292881c5352271329639f87cb0ece12f46978edb261e19a498a4c9982aa03fc08184e096672ccc5aa4927aade2d8a39fc73f0ece14d43c382ff0f9e1f2c3e1913706564b4cad291850b511cfe49387cb0f861d9c25e873f0a3656141508bc52b4a573a5e2c62d1b35272e4e590308e7f249c3e587c30f9a1f3c3b384bd178a29ac5808a8315ba29444fb8abf06da04fc15f8ccb011632644448ca518722ba40578681002a285c39f9102978b1f3c4e1914f178a461629884bd22f318bc6cd4bc58f9a1f2c5e2514f8f9e270c3e687cb219e1e3c531867314ad440e3b387c105ea440c2fc953ea2071f044a4848b13a525260218665129124de49b880f137e0cd470e95c89d07022c09f8fba8e7f12f417a873f024a53cca2f473fa53e0e94017873e924f1f2c3e187cd0f9e1d9c2f485ed0bde1ee47418927226e14d451a913925a5249e7ed892722065692493c535097a495c493862d05ca138403a8ff32685249e29a85b5097a249c3c78a5b14c6299c52b83fd229d44de29a9136a29f35b42b493cc9d071f0c3e79157097a1f3c3e687c30f9616d42f487b921ca453c31682e51ece3a0c5358b0115ba29444fb8abf153204fc665849f207e183a741c7cd295e1f343e585e9219e12f43e787c30b6a1ee4872914f0c5a0b947b38e82a29f453c8abd47714a9453e5e28a6b14a227dcb158abe978b433c3c78bc49d071e3c52d8a631472295c74189dea20712f42988f6707d6164420984b7085943963e19256a1bb14c45e550cf93e6293456c8abb14ce) (ReplayFast.packedGroup 6 0x20c3d4538ba92a233c0714135826a3dd2642c269287d074e2f785ed008632142c981d324ad4db63b78633181d074e39f839d03a5321625e873f190a1ed48e78b0ca6d7248c61c9512a6c31154228860a9a47291c98f8d22a6ab28c433e8a2aa68336bc3d54c85990a17bc9a091e71cca427c46787ab24ad4d062f680a32502321425e903908924cf2995c01b08614a0601983e7215132162f785ed00864a0464252f99f3e4b12940c73f23c712f413492fd1619321664292810bda17bc8f1528181460f9c01a8033289d49661e383cb2201321639f8c850fe942a625e84df215240e28f1d1252589321664280a3206e1eac88a834d069e0f9ca274c85873a1b9464281dd21dd361e52289dd2afa28ea642c5ef0bda028c64291152589321625e83e708c251f42b240a38e7e028c92c87c5160a321496840a381461f446c34d07960220663388af286d31cfc5864197976e341a051c19701461c3c40c8369097a478c02492f90f821d6499485952132164471a84b325021a9a994c55f0ac2110c06e8e3526814be60cb80a30e1e20648f18369024a4be28f1c0a323c6065c1b4870f297a12f4995950ca5f352eca2f51e3832e0da438791631f56231c3ac927d0f8144fe0c58ee4990b478c0cb43419f564ca2051c197097a0d0489f80a2868f379c1ca87f48147028c1b483470682065c39f8c8525f14cc63b98da2a62b18b47684c85897a164cb0b932b28810d1e1a08369032e1cfc8b18269006a0d1c9558c8529194a0e25e85611e7e40e21a0c3412506028c97ccb532a594a0e0518369032e12f42c985610f92157c941844301ba00dc5a086350f564d0418883250406081c3d98f2d0eca368c81c84df02ca2c4403d80c71e4a071485a434186d2065c8b192f907160d0297cc19706d2458c94992ab8b261b549f65283897a164caab932b07da553c7c743698e7e065c92c83692a421f1495f4927915219dc33c862d0d8a2f745014369a556065c92c87c525060da449394aca55719dc941d2590f8a028c5798197124e4d32940c1f90ead496639f80a31b0e49628c1c2df0555460679a81050629361e0518ba1974232943388a94994b19dc5d0ca910d122bba5c9c7b519492d4e33886771529065e0cb87c70e7e2d4c9034b8b95da2e0e3388af696a7028c5a98aed0cee2a4a5a9c78b032e1f1c0519280832f1cfc0cb8af9240a065c051873f0f8a4962497c255125d0da633b8a9885470e6c1b4425184ae06140e54197832e164c92b873f0146065c84c82510fa60e2c586862f03025132128c1970b26426415180a304a20c5ca938310951f4aac76d878b0cd62b8a4aac62f1da10da6136905f06721c7438d91b4862f0c5c76d878b152619b4571431791522bca151c73f2756065e12880a3097a157c2b0805d032e1f14151877112aa145428e81231f9e460c82f92568547065c3e29257032e12f412885610abe037c15184bd1e5a4fe437383118c5e4522151c4bd04a2157c2b080df25f21cfc0cb84bd288209442af82a30ac2038406f80a323020c4418b8043087e00dc5d0825702f21edc1b448a98cd619dc5474369897a40e426f87651e7e059c06381c4862312f4128855f0ac2038406f80a30f821d643ae903909be3cfc06480c7008610fc23f803703ae4bec18d8b9324b9065e15180a3097a09442af805d0ac21cfc0cb877112aa145428e812300863f3c245826f2492417c5c38f2d2aad065e12884bd0abe158415181970f92495c1c580df01c209c4021843f1715065e39f87f50e7e0a8c25e82510ac2157c0518311161a4c549e593471c763de402481970f82367c1d241978a8a11743ac875d0ee647bc18a803101ee07940cb836903064f821b4cb11019605f40b6818f271654ec3bf836d16a50c5660280370f56081c322431184a21cfc15184bd0ac2157c05180df01c209c418a836906221eac6028b0c86d30c6c88a843f00850c5618a83190f550a8e1b487c924ae12f4128855f009638ec2b080df25f20da43e982a286d3028c25e82510abe01742b088a90e3a0da43b889550a2a14746f383a11f9d0da6454873f0f8a12f4128855f009638ec2b0944124ae1c74025839d01be07743e0875d063624d41b48b83049a4a0a454c73f0fea012c25e82510abe38ec2b080a30e7e40ec07c8b0d180a126e317864284a3361c3e2873f240e361c3e98d87014617642f682510b2212cc84c81e70b2a15a43e285e90b6a2d8c107871d049a22a43ab87bd21aa1b9c0ff82090472126c3bf90f9056606849d793bd265b01dc14648a98bb217b438e839d11514c5625e903909be4cf42a2807525f318bc65f425184a24c846c342519b0e1f1439f92070f6a361c3e984bd262a2f446c380a3097a4be4134876516c60fc402d871d08c61d5c1288ba0a5f3361c3e285ef0bda4be41f85315897a2f442ec85e90e7e12f4a208d8701461f142f785ed2072137c2a280750192031c97c84b3006e43e412b95fd25f7095c0e582090ead4be65c192c584e2010c0ee927d06354aae57992618cd62ba28eec2f31fd5361e6c392570e7e028c8ee9259952e2bfc3398af0a3bb0a8c3da84bd2b321cfc1518d870f921ed43dc87bd0bde17b405184bd00862e1c6cf816502d22c440cb8239047654ec9c5877f06da249440794c324c1361e1518d73897a355e3da8bd0982f))) (q (q (ReplayFast.packedGroup 6 0x1f1464283052132165425e8043094e2ccc21291ac9667006c2188409126b43e40ea4425894e095c97d8757084a24d40ff84930aaa2d922a7c42b037e028c0e984bd0a662ccc2c8854f01c232142b393e10e9a10b22a7c1bf03a6028c39f842b0a662ccc84c82a30b2a15a43e284bd0a9d3216070839f21c61f022a7c53302aa010c2538437085a0064204854f1a2e0c0c03290008a9f43e42a74b33897a157c2b080e10086085e25382168857074c3e2842b24ad0a8605187710a320a8235bc1550a664a02217d3bd12322d44a6e8e6f209910ae0e98429213209342ca8569037e1f4c38e873f01461f1425e8b49073a417c3e087590eba3b449ee90d528761d5c24a842f060a3f0c21581cb21f22b6c5198b050d6e2a0480189f4885f14cc2718065085e153e5198b050d6e2a045878b32885f2c443bf891b187e478c92d4429837e10ba11cc019038907565738af10cde28520e8ce990efd06fe5b180a303aa0f9c0df85ef0bda17a42da81d30f8a1cfc38e826b25f24f2c2a785690b2a4264126817f03a22e4c95482390eae3fe472a8429214e32122a7c5ed0bde028c1f392f9279609ac2f481d30e7e12f48f394d91cae4b1484f933b050e05ec3e9830683ab17bc2f68043037e028c591873f0b6a074c3e281d50ad2153c3e98c859d7a537473793ab15b9153e1ce8c8483ab074c3e981bf2072028c59185e91cae1cfc0e987c524ae01941ce826903aa1dcc15582b1050208b418d41d5a40e4ef48a981d4837f2d8c0518e6d07d61cfc0e987c50bd21c740df85952132153c26e824d03a208e49ed87d31ff24d44182819b250e220c48d93bd14d22af454090a9149d066e126819b02f2070a9edc39d282908e61d081a7047106fe0e987d31cda074c3e281bf24ad4b163b983a1034e4ee20dfd1e70e7e074c38e80a307d617bc2f687c5073a4b1406f81dd287606fc9f7819b246b48d487c9208a6a314cc72a80cf214e00641814e6d8bde17b402181d30f8a39b492b529385ce00647435281a6a20c0c0674e6da52639b28f1c66b0df542a666589f49f4b4c840e94f958386057411c4e6d8bda028c25e90a9250240e407c84490ac9305e60b866b1f292fa690393bd03ab248c61c951883a7074c0ea85d917d2028c7d287c7097a162459f8e6d008649ec8ed81d501461cfc7d28b0c9cdb011c39391e31cd94b3e9c592cea73305ec183536b8f6a17e2925c685142532be52f89df195e29520eac73f014607541f5936b24962c32691cd231455492e0e984bd0ede492c8ed8631167e49ec38b536b8e7e028c0e981d5266e0fac58653378e3e4db45b1504da73229aa5c9d0d5209907560e98b9321324c545c981d303aa1cfc9258b0ca4bb012422289d2a2774cdc3e04ee5860a070a5c9c1d503a6028c39f84bd167e157c2b08443133e2e4ca6c94511f0640e401b80651cda46d4a9191db0c6a17e4135817f03b2104c3b98ee524ba05b489d84310376439ca4a8f9526d64e2e335952c9cdb011cab780e297270754217c9550145075621781d48e6f2c3c5888a32885f074c172cb630e4e18d417241d5972617a40e980a3097a1cdc21794d928a240e499e8443133e39b401b85ef0bda074c051932b0086075431a826b2845478e01980310dde4d0a217cb630f6a074c25e842f0c5a1d940af8646885f074c39380a3085e17bc2f691e299e74d9467989daa3c712f426f853320723cfc9c590a8865f2c448f19511065e545a9c5c03108ae4d0a39bc1d30e3e18c43b784bd0e6d2e4e2f785ed2b7e074a217c5ef0bda074c39f84bd0b2640ec5c9933d088610bc9c59451168252529c5c7c9161a18b4aaf81051e694dae56d8a691502293c55e9323ab5e27d28f1ca2913b6286c5128d73143d10be38f936d0085074e05184bd03a616242ec852b17d2157c2178e3b009212942438629086a1f5407b815101863ec2217c0a32886074a1b4c4a5090e18a4061842e83a71cfc1b4925501464dac1f581d306d2478c1f39257097a164c2b0855f26464e2a9b5d3db23c60da40e9873f097a164c2b0955726d64a0c3ac8c1316194dae25e8593207601940518f830f922c8c3b786330eca099c8a9936b0efd3e567ca8a78a3c74f6c05191e307d60da40e984bd0b2615843e4855f1c765814024803101c54f8e3158ed0a3c70da496591e2a7c3121caec53db86d2495a941d53f024a1f028f1c0a306d212f40e9856128fa495a5ebc2f917ad255625e94f725050da68f193db03a6478c1b480a307d612f42af8561207225542d8846121b54f7e2c98c05206d4f761ce94cca0b3077482c51e38e7e478c1b453d984da2e1a1b4c0a303a60da41f593d927b742644aac0a307d625529ecc4bd0ac2037c85453cd873e038419c53c98f164ebe57b937b8cfa2b8a1b4c1d326f60da42c9873f097a1dbc6688729252a2d24021537b897a074c2b080df0abe028c39f90a91c764d1c243925f1619421e134937a9ae704fc15f908683a735cc96581d2a75731145415293873a505a0e9c1d327564ebc92b93ab0bde17b4949833f25894dee317937aa527074c9d593af25254ede3158e1ea75f028c1f5862f18254eae0e984bd01460fac81c8f1b0a663cfc2b285ed01464a042244c17945a29ec60b8a629ae735cc0e947a995b22aec51889f314fe1fe4168813f124630e484380ab149a) (ReplayFast.packedGroup 6 0x1ed492b80e30f8a481c07187c50bd21c0c07187c50e9a156c26c8a8f0bde17b4317863d25f11366071874d0bd213640e8877f05662c44949918489b3028c2da80e30e721f146e9874d082a083c48d891912462f345db86ed09da13c47d49381062613642bd906b0c1618349b084730942043c5a344d98ab6038c3e280a30b6a374c48d8bcd17fe24645db84ed12461bb49c084f101062d441078a3515062bcc96284d914a11d3607187c5240e1d3407187c50bd2156c2da885f280a1dfc454c2b321d1217e4548a910d062b823a6c74d24ae1ed63e280e28e9b038c3e2920701c617a438e87b503a21dfc3a68b108f6b038c3e285b50bd2156c48c8bb7162a17a42da878b266a54723a6c26d034230d239fca5926de2ab235bc919176e13b49c6455b8ede304407145598d06295a071c0e301460b962c790e483a7091450b41bf90be2962071c5e90146074c0df82e5053a0e74071908716190b962f481bf05ca2adc3388aba85cb0b942f481bf03a6083c2da855b15de19e450986b715de258c4e48a4d166224645db84f10ab213b22adc6710d1629ec507855b0d6f1dcc4b5455b94920b043bf8919176e4e4c197c2f321d10b9658681bf83a606fc92a81d305ca06fe1ce8269037d074e0e9832f161a17a4051829d073a038c2f480a31aae0a722acc08f26e50cbe2f481d30b6a2c341978abb15ee29fc5188aef101a24645a88bb70f3213b42788a67073a038c2f48abb12c6272410787b527b2293426ccca926e5114e229860a885f4e4455c432f83a60cbc214c67115da109e3cc8a62865f074c586839d01c6355a0e9c1d324aa074c172c72b0ede0b940d491c485cb4e5c150c67d15c61e64530422d8f32299a10bc4ed07ee03020e9c39d04e206fe97e80e38ec615645ca40a383a61f44051909903a6038c38785951dd9028e25e80e3037e074c38793292a8e074c071804701461654a6940a3837e074c071870f2aa21f4cab780470146527439f84bd0ac2499c11694d92a1a138410b80fb0bf209aca839399051508b6071956f008e12f40df856124ce028c150822d0a321382150c0e303a655bc3e2873f257d08b6051822d03a61f140df80e30e1e554412687d32ade0a82151c66b14c10a861f5804705464ef448c8b512716348a126c04700961dbc8ed86310e2d08b6071956f008e12f40df856124ce13920dfc1d30fa612f40df936b01c5085e71a8037049a109a0dfc0e303a62d8c0df909903ab153474641bf8f7a074c05182a107d617bc2f680e30e1e1cfc10b81bf266e44449fe81d4837f17bc05181d301c60a8415181570f8a06fc10b87bd07d617a439f870f097a0b9499b8635266208b2172c1d301c617bca6942a3a9fa534a150c0e305ca17bc2f680430bde038c0e982170f7a0a82116c30506c210a448d8923187e30e419780650216156c356822d1f2a4c9c92642a181c60a840df85ef0bda17a439f81d30e1e12f47af84e500ca4444998936d27fa305c0ea42a1814612f4a7b42178ea652ca0dfc1d32a42038a0cdc0af1321038e0e987d303361adc84c859101c6137498092ca81c70a8c051819b16461adc2c890990b2a06fc0e984bd05421dcc07187150e3633543a682171666104a10bc42f0859038e3b985910b2a074c05184bd0f820e8c66a8595097a129c591909913a6038c9f08217085f05fc21884d925be006a150c73f03a61f1415180a303362c8c0df82a1085e3af2151c0a303362c8c35b8591213206fc39f81d30f8a09a415193cd05424be438d82691f3e4be42538935258e2e4c1008756926b019426c8be9086d1ade0cd81bf014612f42af856129b21adc71d8049009624d49e58c8526960e9484f82671ab64baa642d3cb1c76012439f875d0ee63214183909f2a0d321671d804902f64cea49ac73f097a066c05194d9037e157c35b8e3b1a2e074c3e2934707ce09a49fc905f1f3e05fc145828500ca24d235bc4bd037e15840e987c50d6e1c7438d91b524ad1ade0e987c524ae06fc82f819b04d240e403284bd01463e0ca2894d90abe1cfc0e987c50d6e129c21f8487086200dc7cf8be980364d2449ac2b317d11ade25e856101c21adc1ce80428d6f12f42b080e104d2028c7c194d90abe074c3e0876f008641649fd8f9f003612b4a7384308337074c3e9819a884b0064853419b9f4a10940df81d3097a066c9a3871d0e3650da0cdc0a3084a0f9c1f5873f03a61f140df905f1caa165426e8c851cae1adc150819b06d60e7449a8d51240d24d6051876f092718cc022419ba0be1cfc18280a307ce321484c83eb03a650543e085550ede066c02184a70926108497d893483370c140cd89349caf417c05184bd1cae0e740218d170149395e82f8de7014939560df905f014610941f5873f03a61f1425e855f0ac238ec24392b7094e345c72a8f3f1cae0dac6a88adb14662c1455e8a8113ea293c5878e829aa34ef448c8b511aa24bfc3358eda9caf12f49fc81d704e2074c051831b0416080c21384e09cab14cc21a801924692cce28c866088531dfc44884290cd628aa2a7c1a521d510ae9f08566885319ac3fc89ec884b074c99081bf03a610a43e984248853074c051952712aa192c0c09098884b10ac0df81d30a9e10a42ca909905460a84212871b241e010a212c73f0146074c0df842921320a8c2a785910856)) (q (ReplayFast.packedGroup 6 0x1f149cb80ff05424952172c5bf09d90a8607f82a0849b4c7c52340ff81821f143b780a3009e03fc82f839b04da1bc4394804301c230646278323222a1e940e6815d02c618cc4508bf708ba357404180950c920acc184824d15522bfc51889f300da1ea2126c1b1087206fc20a832907ee09344b289cd15b62aac57c8a8115ce28cc4fa86b126d2241434c424d8efe246c48c8923179a30fc5db8c3909e6251c4d88a9d156629cc55a8a251e22279a07fc7c50ede013c051824d06d60e7c2f7862b0f7646f48eb8855060603fc172871d15522b6455d8a7f149a28c443789f285cb2b6c1728aaa81ff007c29f910102aa03fc052862490ab028caf5471d8d121a2c50145ef8f8a09341cf871d0bde09341cf85430e3b1dbc02780430df718cc0cf8692873b2aa433e8aa285cb2af45408a4f146621bc4fa424d8ede03043e0872905ca1d7c1ce824d11de50b45b3424d873a0b943b1876f01821f043e2804f049a03849e68323063a09840ae8163069e3b5411c86b78a8617be57f924b15c9150e7298fb914290e763b780c10f821ca4172840f0ec61d7c027804301c20c8c186c1630cc50b963b780c10f821ca40279295049b1ca4021420f837e2bfc0f4cae50d062a520dfc5ef27622a5a027c0c10146013c0a4824d01460b94027c0c1009e083c68481bf03d20e4c3e08727240d07a610781bf160a03040278d0903d20e7496841e98f821c743fa41bf809e083c55e81e90e4e379c0df862d0d9a49ba0f4c20f24aa083c0278d09157a12fc3e281e8841f150c35b8727009e083c186938d1bce58a4060820f061a150c126952d0df61e3c93046fb81820934151952c8d6f03042a18727061a083c027913b0ee24e322a1c20f24ae0c363e2830d0d6e2ccc586432986c6267c194854308591ade06087c5049a0c361079397061a24d4107830d084f19c4213430d861a1dc425f820f009603046af872b046639d45dd840b238a4e5c2f7c67d277510be52b867f14c10c36107804f085d083e027956f073a083c186871d1bce1c0a186d56f041e4c4433880c1041e2d24ab786fa842f0aec58e420f8f8a17ba0f4cbd101822d24586404f814613a41868b47009e0a74ab79206809f2d1c051830d018215240278963273e232c38e87d32aa254b40f48fdb0f1e1f4c38e95511472295458f891b179a41ac1ec878b1ebe29920f4c4e9041e27444b3898d15ba29ac5288a8305820db43bf891b123224945e6887316a22edc407829516c6409404685050d6e16fc4148823042e215440e806380c607a2465c30d168e013c4654be98ce22c025cad1dd13ed258e5a3804f061a4b3a027cb4701460c3402580c12ade0e744b1871d0f821d643ad8b9517d2303c3218e3b08d2013a607c6e70db2037c8464be9809642f42af80df1c7632fa5cad56f151d258e186956f168e258a5c9c0a31ba52d8e2e19032968f0c340608b49049a495a58cc2c116312c8eab68a54837f06fcb19430d8f8a0c322f4c67114fd0c3618685e916662c8c9cb4b33808e012cb1d4b23814613a40df830d08520a72186c1bf00960304ab785ef15e22bfc586862f0ce619d454b830d142917beab781bf009603042f4862f0bdb17b45a986710cf20c3450945ed95de1a243458a91061a283a2f4c1bf1619156e3e087590eb63dc2194c99f23810c3660a88ee83d30ca41da81e90619085e3bf891b179a009c2bc8f12837f03046af876f008e012c071c6330e2d03062f685ef0086038c10b80c1014605243b386310e4e32d2060c0c1014616d42f485ed0bde083c071956f042e05243b386310f961f3c3e181bf0f1e297c4ba89a114ce295452d93b51de60fdc27688d1178e2f3460188eb249e156a060c0e3042e028c0a4876713ca1f0c3e786310e4e55bc2f485b5157e2a0c5358a51142e0db415e80c107ee13b446c888b19c52c560c7865e81831d9c05181490e4e03020dfc0a3042e038cab781be93cb18c47c6474d8fa6341a10bc0e32ade17a40518217053a1d343e489d38fa6232e683878f0f6b299c118c67114c5085e071874d0f92085c582956f25a1085e3a680e30f9217a4ab7938d01c618c43b78727196a038c318876f0e4e085c3bf8f8d04623a5c35685571b1d1d36071956f162a455c2f48b1501c655bc9c680a30bd2232c58a80e32ade0a743fa952d0e9a1dfc33b867905961ed44938a208e9b028c2da85e901c655bc465829d162a1fd44e9939f271a455c39c820f13ca54b435b8013080610043a6877f0cf22c443da89268e9b246c48c8923179a2d443768bff27022c8a35bc6b70efe344c33b8679058253fc3c7874c93cb297c4ba89a114c629ac9da8a39163e246c49186b7179a1bb420183fd20d65744305880526c22792591cda10d7b1e3c528455b97fe297c5338a6b276a42fc83595d10c164d847ba855b0d7a4c9258ac7c501c6232c39385ef0bda58e458649d392322edc2788083258925ae051939e9197038c318876f0e4e303a10bc0e312322edc3b787270b6a085a26cc2c10525038e07187cf01c613643e4920689b3038c3e984d91196258e98886bf8d7e24d63388aec8d7f19c435f48cb8f92038a26cc0e30f92495c3b785ef0bda232a071c0e30f9613623dac77f1a260b043a6878f13fe277c9498a388e9b285c4fb929314a1156e2bd90bf2ba220a419b881c89b3) (ReplayFast.packedGroup 6 0xa6451a808b1729073e160877f12322edc43789d115ba10a433c8a1716c60b9448d8bcd17fe2494407892318722d444818b35045a21c44468edf2a2e13241e981f1039e477434c8a350c9e430a214c2c10efe24645a88c7d045a0654149422d85821dfc48d8bcd124a203c8128919176e2d8c1728bff16a230fc59a88371a1a2dd4000807103da3c220f5c71b0f8218bc11641cf839e07ac1da43dd809e030402180e1073e09c43178323063a189c0ae810917110f5ea0c8a82847f40941eb422d981e35aa07fc00324ae000c381876f018203fc38a87c1073e0dac0518003009e2e4c1ee91bd238a08fc0c78b110efe24645a8822d0f160a4c525422d845a2a0a1eec04f0e2a1dbc06087c1073e010c1b583dd0f162b5c53e8a4b15c62c7c40386850d06246c4f88a1115262f3400c8409094e57b421843dd8ede1bec87843d798062f3474f86c1100620ec14a8b75011a01c211fc62b10a908b60c7862b14a2430caf58a348433000c5bf40ff8fea000e3e480ff009e030405180030ee60864578829d0f8a417c13681e515fe122c33a8b0d142a2e1c477875f1829086610c87c5272e086400180ff0f8a46bc1cd86790bda284a111d05f0f8a1cc210cc0ff0852000c07f86710e72013c060905f0e620e6c39c868b161a280c50740038432000c3e28afe800703fc0518219053a293c540800305662c3c15e8a33142a086e134834b2265000e060804f01fe0864051829d0e72079455e8af1149e2a0457c8adb00062124441889511a219d450a821b146609a41a5822284372be45788675142a2b6c0518aab16c60304027873903ca11c454089cd1316259410d88cd1b2a21fc7748b0d14060dac86191f703da06547ba8b351dbe1ff435a83dd0876116210dcb6308e21ce40608f57161a280c1b590c3198606540468f0904860cc41da40038e72028c14e8af115022af456d8003146609a41a5821b11b220c433a8a1504472c340c4905b050a01941798d7313e9086e519834b04d21ce40518af115022b6c33a8b0d142a062482d828500ca0bcc4fa95c1011635cc60c84f3108e0dac3289508824306241798284800711c439c80a3053a2bc45408abd15562b6c4e6898b12ca013c06086750ce62c341eb8a15152e27d4501801906d6000c46c888b1952150a001c6730cd22f347ab8c3f0e722d8c2a18887110a225c0f68003032a19444328f08800730fc0f688fb121e2f343798655080208b411f822302421a5c10d8f1700061312116cbcd0459150e5e68f57187e430c8fb818f032a000478481e7066209844a18276845b1414abc8b348433086411687c515ed08b610c918d0432150c3e2822c8a8708642a187c51499150e10c85430582232a2a1c0c101fe08648d785430dee1dfc48c8b51176e21bc33c87c514fe284c2f688b706d61eec0ca82990116279a45bc04f235e19dc33c877f12322edc1728b6312362f345ff8925101e2d4461f89c9152a284c2f6836b204a0a4c0c7865109e6022c4f9801922fe0bcc45b8a308bdb2c3402780c114061cc42f649e794262c344f985ed06d6430c1978a308bdb2c3450187c10eb217b2465c7c514fd22de0f68efc8def1f1456c454381461f14554421981fe086449a42e588060b92213c19506ea0a4a10cc0ff084e03fc10c8671156d086639c80ff043209a41a58b0d0ce21a2c5c88b1314f62924507877f0312248c82d8285187201941798d7313dd086607f82190ce229ea10cc0ff162203043bf892112322d442a188cb06262edc437891b179a2ffc31b8925101e243c4818c3f0e72013c2a486710d121a2c58e8a49141e3d5c5b181e508e2279c37b8a0306d6430c0f68ab3047e084c10c8121064a13141ec88b70d321abc3d5864b030e2d9a559c9c11df9280e4f387c1091623bc5b3942d17a123be2b1862f11dd1bde23889c101821bc437b87c1105a0dac43481992185279e3ad8759182a1584477cd6b01be3012465c73901462c5a2a1c73901fe2c320f2c731008603841cf87c10eb642342cb856081ff1f243e280ff272e03fc0f292548543099c47741e581fe2c8c2a188cb054203fc02782670c56028c0d5818302da4b8c0f248cb8a860a8407f87c50146232c5538961130e271456b8ab914ca28bc43e89f12a86258e3b78b2b034a17bc8d58b4a9197150c15080ff0182013c4b1804906521a2c46549638ede010c3948905a37a17bc38e48cb8f3227fa2f7c1a52389150e150804f0bde0b2c3e2854326a917be05182a101fe013c3bf891b123230fc5db85ef00860e8c3d493c710de1e6456b8ab915c6232c517918b2a8123be04a9182919727144b0891710fa28444f881a5235521be009800f09e625f23d4c67d14c117be05182a101fe03043e2876f009e1ca43e0836b25224f1c3d485438a861f14051817b0bdd1ea63bf8925101e526c238891b187e2f349c7879912c2261c51790251dd607b4aa294c28bdf099c8c381a525be4e8416e8da5016a428c0e042a181fe1f149cb82a115f203fcaba430390521fdc0468478854303fc15080c1009e1f143b7922d008617bc43783030f5121be19487a98f32550a2f7c04f01fe03043b7922d008617bc15046258ede47122f7c5ef0a7e0c0e3158c1517ba0c0c31345ef865214fe34589fe865318ac60a862701ba30149a083148607037460242a181fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe56004822d0c5a0654060804f000612fc3b8804301021ae411f836b025204945dd85610822363c2b480ff12d64ef448d8925179a203ca6e902d190626fa116c195087608b21a3c7710146151cabd43298ee212fc04b80ff08222eea14ec70f161908b6040804f0086002435c81952a5a0a8c0018771018212fc02780430012020411f81290d7206545dd841101fe4ef4a6e8925101e0dac25f85f90f1e40b20cac0090182013c00184bf0ee2010c04086b923b61c7c318842906d60e541a385f9032908665b98a60832b156c0c791288103000c004877126c60204b1940ff812e408a040c0c1009e000c00484bf0ee2010c8ed871f1271002600480c10006013c02180ff0102495a07fc4bf025204942158bba8103013c0018de70f8a1cc48db804f0006379c06087710f8a1cc43e48009097e010c0518e752bb22eec287938701ba102c32b85472b220204065832901fe1e646df40ff885e299a031d29500850026060804f0006010c07084bf2bb1000e051800301fe018c14e8a690ede1c7c3188009088a19443568aff02c6199c2048a97257a19fc26c4009800603fc06080a300c60a745348adb009e4af43188195150210a452791db0086049408f836b0e3e1dbc5348abd01462aac11684390886136410c8009146508662fc8fe911c634ec5a0810b00ca01cc9914009949e2a043188abd161e0c9caf1821917f2002226ccf9715cd00261938c3f04ee09e45e68631139a262c4b28e9f122e28540ba8009103a1fdc0cf8baf104d08664418218842f2f3461f962f0989018e07f80030182085c03187250d2e419426c83910fea33c49678651888a18c48978b2889b3030400180ff042e018c26c87250d2e1f4c83283c3078219441b584450146341c35a862d0d5a05740b181c321d23a5c3bf952d0c8e246c48c83d9179a2d44a57906b284d1ad600180ff042e018c26c865108751a5e3ad925c8ca3000c03184450e4a1dbc32844d9a53e41943ac875b28621fd2031c21701fe000c02780c100c610a44e980c100061364031c00301fe085c03186970182013c3c787d3032a1ed234bc0c1009e06543e98be92a59065697691da80c7000c0ca80a3042e03fc2a4938d273e1a5ca9686b515ba2a0c5358a510582018a35ac78f2a5a297c52a8a39163e246c5e6906b07b23d7c3388a668d2f000c10b81950c5a1c7c40a87f4832b000c02780c1032a10a421d80c10006065426cc773042e49ac11fd0550f81065611f80a3042e152407f819508771f4c5864195a71a54b421d9157273e0a8c03182c10d79018e3bf891b123224945e6887316a22edc4078bff0d7a21bc1728b6306da35eca4d9025052a065459a808d10a6018c784443b8cd62b4a11fc0a3042e03fc001804f01821dbc8ed871f0c62010c1b58395273e4e3432f9157031e156c139823f09b210ec3bf44d992322d4426c86bc847f297c4a789a114d64ed451c8a61163e0b0448d8919124a31f45e68b51101e08fa2adcb110efe24645a889070526542a10bc003042e156c31686cd1bb5156e3e2855b1619194e0ae828a8ab7000c10b8725018203fc3e484450ab64a7c3b986518c6244bc35645ed82de587210bc00301821f1407f804f042e1f2421485ed2c2e3e3c0b786510ce219e40be8a128ca329ec5318891145a193ea3a877e8bdb000c06087c5009e085c5868429ab4e476a10bc0030f8a03fc05182170e3e10a43e4862d0d9a585c7c78643162205bc1ec877f12362f3461f8b17098a15a479a832504ee05f485a442980061f1410b871f1619085e00182172c6618b47cb4217800618c47cb8003042e0dac3e284290a87293422cc67d148d10ee0cf8b1888531f243e295550c621dbc16083dd8efe24645a88ce2845b49b4471856684332c546bd4217800603043e291db0f821d647cb8b0c836b1dcc1cd865281ff000c7d580ff073e085a07fc003036a1d643ad875d01fe1c946ed8b3f21aa2db4a4640ff81fe000a10bc04f008506d60da800281ff013c9fa4003800603fc90341f18f162e0a0e7c15b0e5d03fe00180ff039e1d340f887d3261d07c600181cf0d7d07ae3bf82171cc5073e07f8003009e03043e981cf0006495c10c81eb018203fc3e9876f0006013c668872903e20cfc134822c83e303041c587d3009e028c9e4862b06261e2c5258a2f00860aec070877f0c4e246c4e78f2b179a07c483543d7949a0aec5184219818203fc3e98003009e08640e7d2490e52010c0e7925687a72a6433f8ae8839f1dbc13681cf035636d210cc1eb000603fc10c83d324ad0c0e410881d0ffe0c0c0468fca87a703043e9876f009e334419f82690e5208b60e780428433495c52880a3146a0aec3bf891b179a03043e9876f009e0e2c66887290086038431993590c4e15a44e78f2b098a07c61ec827112620c8a0f5c003172503fe00192070006495c07f80a30006013c060905f073609b43fa87150e36010c07081cf0646342c1a4815d02c605ac5c48d5d05ba43e207fc00324ae000c07f8702839f03841cf831c81ff000c3858003043203fc5c983d7151e4c44160877f123624644918bcd176e1bb443781cf062615ec8358c7d07b20194a60878b15da19e45088fd7145e062432586d9258d073e160877f12322d4418580c10a922bec57983dd0cf2285c0f5836b0c5e09c40e781952186) (q (ReplayFast.packedGroup 6 0x22060c18b0c89028e00480030fa21f1c0518fab283e19c400480a31f56000c3e887d50f8e03049a6804b1f56012400185d90e4a1a5c83283a5120a0c7a060c0030f8e1f443ea804b1f5601242ec869720ca0e9440c8fab0e4a012c00185d9039a0c7a051c0030f8e1f4400480a30182507c00185d90012028c06081f10f1e000c2ec87c7036a20620f8c231036b476c1d08428818355bc0da40a380061f1c3e8800921ee028ca0f80030f8e43dc40c878f0461028e00480030faa1f1c87b80a32a16000c00487d50f8e43dc05189c30582000c2ec91db06d618c438f876f07b9028e318871f0ede294454182c10efe24645a88b15120d00260048af900061f1c902406393be359c50e404f830e2e22004c0c10f3e0024051822d24ae000c3e88af700c60384021804f126907963398a92809f10347e8839b009d028e060879f0146495a0a1ca0105b22782051c0030fa2028c1168b8a8147079439480030bb2417c3ea87d1014603041168aa712c2261c4e28af714962ae453e9553163e246c5e68729000617643b787c106d62494407902512322d4460184710c0218cc0f8808b011a050c35d85831df631f45aa880082872c7c492880f19d624645a887fd10b2050a116c78b0181050ea4d81f1011e022c6958143077507c681e8f4b0531079600187d1001217640f2873100860e7c07081f10f81088e57b8ae30d0228420f2c0c10012010c1cf80e10c661e2c0f280030fa24eba0f8d08d0eb6162c2b040c180061f443e38d0700061f1c0609256839b1dbc2f781958d16285a060c0090182000c3e38afb0faa2a0c3e885d90736417c13686f10e52010c07093cd0c66451c19192e713ee073431385631a2638e421c81951235030600187c70fa2002406087bb0e52010c31980e126b2079600185d90ede1f1c3e8862727662d142b340c180061f1c3ea8a8314a20b043bf891916a21dbc3e88b01001217643e0836b073e010c149818f21d647141e940638ee212fc00185d90ac210aca1c404f8ee212fc00185d9177654f4285400980061f1c90380030fa2002402781f11db501663ac8644809f000c3e887c71a0e002600187c70bb22d2492b40038146030402780030292163c3b3800900c6476c38f863106d61f3c1118eb3045a10a44eb81e5097e363c287852922ae0a7402c878f14be56a450e429d955a2b7442e8a6a845b028c0a484090539079605180030f9e00242c791570006088c3b380a30292018c38f8eb30b1e03048ed822d081e18c432f832902b62f5420f878705660f643e7836b0f9600240f295e1219e48c4a80873f098a230c5a8938d0f1e53745ba8a3883cb000c111876701460524031871f0b1e03048ed86310cbe013c194815b17aa0f640b186a71fe605945ae91450aa21f3c1d2811f1ff6063c1b587cb00120d84085806506820794a8084cb00b10d061b58b0114a2285c51a824511a622ea194c0a30006052403183178e3e1d9c3188d8083cb230c5a8878f03c9088e00187670182028c0a480630e3e1f3c31891db0f9600242c7804f063e3fec11184bf0ac20ca432f42238146000c2c7804f0182052403191db0ece1c7c3e780090f960c7c1d28ffb06d618c418b865f031e0ca4936856108861d8c0cf816302b61a9c35786ef0062082c645858f0292507c8ab919b2a02466c49b81110566088c4999030844720ac44281e5044624aa194ccb722590c7e31891db08520e8c2228dd5299e3e1218bc0a300061d9c060814900c61c7c318822d1e150a7605181490c561d9c75f8692845b1d9c051858f02921f3c91642239b0a0a4a0f2ca3921862872040d2e11915018e00480030146163c92b40098f86000e004806314d24af400480630146000c3cf81e50f8a2bfc04084451d42101cacb867f152d07960048af92aea018e0048adb0006013c060806303ca2c140da920883cb0e6c82f80a3155612fc1a087c915020794245848f0abe159c5dd856916ce020c04c89f52b82500c4c98a3283cb010c8c7822280c7013c1a0800915f20024902800915b6000c3b884bf009e03043e28bd106822be45738771097e2bfc35880631776079433f8eff152d079604187c91502028c55584bf073e2df407080970de2159c2b08c1913ea10e43d38a33063e25140e68849032b240c34c406395fe0d0403181e50cfe101c54b4063897e1034031400981820024001822d097e4974116819524ad08b605181950012000c25f804f018208b40da839b20be3f4438d848b091e157c5dd856901322c346cb8dd3053a27cc8258a30853b013c0da86be845b000c116829c854b18ac32e429d80123eac00180c1097e1dc4152800900920a7477f8195062d0a9614e81950012000c2038316853b000c25f8009081a1ca492f41958006065414e84bf2ab90a763e480090006030414e8ea3253e379a14ec195000608b63b88f72832b1f140ca8b0c83d709a414341958012000c7e8840d0e522eec0ca82a52325065600180c10ee200243e4922d097e4c0a004c0030ee212fc02780c10086002404086b9032a07ac1d1809b047e2eec287822d06520d1c20f826f05560ac41e6812f02b603747f9864a845b0e8c14e8de683d7000c060804f097e1dc402180090102028c35c8195045a0e543e9832912d618b46c781eb12362f3421d941f0ce255fa21dd3b529f5) (ReplayFast.packedGroup 6 0x35629a80d501a2139c081900e900f02649284801831600da3ffd62b14a51ed6298876504d628dc1378a6d0fb21e1c3ed87d715be0acc5428f0516060c9c3a68897105609e40328f791d4d1d3654283271e9a3b34aeb89f88e7f20ac63d8aae84ff0cc41648cad04fe01b4557844f17ce294a38dc4650ebe3d9a385c7ab06aa1fca381cfdf15851bde4d38acf15ba15ac55646f394562b148d28ad28ddf173c4408d728d7f1e3458046bd87ce139a35dc6311ded1ae61f08c948d6b1324557438f8c563144595838f1201194601b8c051ba117f600c82f9033e47a2251c2f90032477c127c2f921d21af412782f900322f5c0a386510bfa093c8b984a30d711ac600c82f90d69128e3588019081210d42518037030a095439746b9849e2f5c0a380190d7223dc92c92388d730be435d90e9161917f600c8e8b049e2f5c0a3801905f219422fbc5f7000617f2358c2f900e6052c6824651808605ec8d34617a2122afa231c6b9098d093e32886bf05f200641278049012e051c8748c8d10c1093e35f82f90032185c231824f0086101c358424f849e05ec39746178d7e0be400c807702f643a430b80430d62101c70246d98346093c0e446c1867e4ea235fc65105f243a435ec53d161a1aee17c81cf84b6073c39646b9934e15ac567446385f2006468284350866052c2319169239600da35ac1cf03911ac6052869982f61a5e0ce81c68caf0f2ca83465185f2189e00c91de8c431c84939423d847a0dbc7cd4615923624644918bcd176e1bb4262907b0c160f6483945d98a623eb22e1c07905ee14d483780d48acf18045608e8f1add132e21e8fa3029110f617482fb099611d47828a8505ea28dc5298aaf05fe27e45368327087a159c56044cb85ea0ba452982ff05f60acc56884cb15be160e3ec8e208acf28dc5298a8513f22abc3b5847514da0c9c63d887716a230ac0418c3d1d61132e51b8a8513f22abc4c789690c0204fc823856b23662c249748edd119a2f343eb85bd10fe203c4748b031dd2092465695e4800b2c0c30087f30c0213a457a80050b2612f47b3961a882f105c0418a3714da1f6c542832713f218040a48aaf2c4a30fc44a87d71d622a14164813f16063bc41de836b048a0a9c0d28a18882f28dc53687db150a0c9c20b8aaf0b2612f43eb8b0309963d9c54d84db01561db413787650c564882265ca3714da1f6c5428327082e132c26dcac1179237ca265ca3714da2a1419389f9059204fc8d88a85146e29b41938417155e12f42c984cb1ef240ec2988f2d1e8e4e52265ca3714da2a1419380ab0eda105c5578593097a3de481d87ab0a62016c6984417950a27e462596248157294c5368a3709d20c9c1b68428802f294c54289f9057e04fc04589d5131e1f5c58184db015629b4665962b111222142df85c3187220bc44b80af09e609248a1882d102e105c00b40ab8fae2c0c4fc813f069611d42c987ab0996156c17a878514323de48a18065112e212c055455b84d20a1c8768079041200da265c4750696164c3d584bd0fae27e423584df09ca14c4265922289b71f5c1b58f0504d243bc60c834b08ea037c2c984bd27be1eac5a081ff0dd2057423582850f0a137a26cc60109d22b44747856f18ad132e03284cb01563ed483644cb95a208bc23a443b8e921eaa21cc19910ce21ac3fd803f0b7e0ffc276442b8ed24712214ca3716d627e444288971c390e0e0b4876107061a9c23086ac879b43ec72d8395800629720b2c1650eba1d8c3b086930cbe1c8c34d8f4700850d1e3dc87bb025d0c7e6b485f10be6010c3938382853b1c9438f84108533136c07c8f3f16825202118c62b0c41088600192728147088414e80a3000608c43f0920c8463000c906831f0462028c00190430d121a2c3388347072a0f3414c8a0f07bb0bb4874429986aa22a43bf891916a22edc945879105310f361aa86890ce21c745488bcf1bde06248f6862b1d3a582c60a933c872b19c43458689068e48a4a638791145e0aec3bf891916a22edc945834505310d1e0018af5143218ac1a382ed2be10d1e0018a9b25321dfc48c8b51176e0d1a14cc5b5000618ac14c8e5d1572504427683f71a7a16b21a3c00315fa16d431582991cba2b04a0884ed07ee16b40c7829306d61e6453683451c1d0a66001829886832d8c560431f80064834118831f0006164c25e928b2422301437080df1f010c7e18f8003065319c457a431f800608c4051862b06524a6451b868915362f8c18f43298b2612f41aa8c130f563a748f38c050c8233f406f933c863f18ac1f586471efa40ea14ecaf700061e4458140a38146088600192128147028c2da800304422c0c5778a4d184624f46148b308443028c2da80030ce2292457a8a7b213a308a051c0030146000c939800304423e2214cc5e70eea102c6a042218462000c3f986190c3618542ea85d70bb6088490985b516221a2c3448299053a24f43c88a4b14fa2ae40218a111c4a1dfc37889191a22491a14ecb1112390a662da80031582286454d877f12322edc276937107ee371a118c0030146000c1189434845b000c116928b00061e6453642318cfa484a116d28b15f90736557958b15d5028e93a8b0280130c94792400380061f340018009014607347d587c7257d073605180030f8e2c140e692d083e30afc4fa41cda1ee))) (q (q (ReplayFast.packedGroup 6 0x2a262978bae92834264a6c490185ba52d46dd90368ff71e543cd8a85000629d22a7c7fb07a213221d0c3a10746153c02148a58eea17bc55981a516562404094894089ab003c008829712e5098e3e18ff10c9a01f4131875b1eee437454482f1114a30b46dd84d5221d30b6178875b21ba006c25e807d0f562d0403c91130092055e074815702152a267bb807d050e1f6c03c84d529da22963268ce9189650d2131c2630c9a2a2403c8c2d006a12dc7f892390826006c21a4263951201e4616804b247205fc14282f104c6229410687831ac1229632686d51149312e6f5893d1bca22143349562985b36ec01b87ab165311ac26f4a89851613840bf8dba88cf012c1d64081827e2ca203ec7d7185a09a41a58081206e119c6258a89050e323403e4c8b8f26290a544cc4b08ce163c04090370fae1f0c3ed8c2d04d20d2c1708a890516322c646d5c125ea233a63dc7b10f261be45654a8984d20d2c0ae90ef064222045448161024a00cc46783ad0d5a012c2234c4b810240dc36684670b1e1f0c615c85d15a22ece3cb8afc88cf020481b834b08ce301437080790ab6416c3c2864109cd119e6258081206e1f5c63d8c8d1766119c0f186e888cf30b4235846718562c525d9c7d718562eca646c26906961e148954c7b9896020481b87d70f861f6c3ec8269069643bc190812518f60a1c2ad90c908d612f49c187811ca132164f78aef15aa33645484c7b84d20c8409282e121c21e143c18881075a47c4025962118c21d7c25d84bd0cbe35fc86490ab09cd318626f84e108d616c2625c081206e1f5c3e18269069600d401886d503fe1b8c7e4855b15121e0c25e87650c662292040c7c304d20d2c61a8fcd0102075c6dd408182ba020261ec003186b164c23a4c2d84d20d2c17b8287050a434c2c7807302ba2a26134834b151243ba615c34b2471305e28d840b0c26304e7458c8696f715ac80541938586064c5bd4c118d9a18b47ae4c0f8c56198a5ffc20504c110e6046843897f307e40e24bf78ad63b725f4c4bd0b264aac8b04be391d636548d94bd98ad62f5e2db8c56974f0de419a8ba6977717644784baf8b3a13825d5c52b0b3a3c6a5d1c03103b63c523a0cca704921d041de499b93360de41db83bb03de092424f860f1a8e18425cac8a90fe12e4e25d8d2e970f14d400c913905fe1d6c64c80491afe1d546fd872c970738849399099118f18c438688c691a7234c55f4b818ee645525bfc51f0816144a2cdc59b1bfd2dd62058e0496db321c2428434968f2abc2bd8b08968b099c7f54b3f8eea141c0958ef296672a6c5108a6f098618044f18e4b08ea2a2c2b58b318b76401a594c49f07c23b143084b238312190458ac01b086d2aee10e891f012e1c62559c1a50eea18ac34985ef04de22846b28baa951f1d743ad807921a1283e234828b25c213742d54a0394a62b044fc8a852c5629b24f3c76d18c1275e0328077098e2aba4e9c00314ea273e3e98aca938726d400189d4937f17042db8a530006290a4d3c79314a5264e3b5913692d714b47d8494391d62f1c67f4939aab629f249bcd890d49232e3eb88cb0f9624dc5848795123a29aa49bc7d711961f2c495c78928ce24762c78e20922f43cc02148d391a627da465c7d70f96232c71048d39506234c528490790e62b7c5428a5316122b044fc8a6d1c8e3cba482c6331e863c2a481c4bd164123be3af81ab1d6d238e72e8da7035641fa469d0971611232e25e826b245522de7ec8ade915335f42c7888d8fae3882440c3210636049482748739e0a399c9a2487194860de453a40b983063b8c36286d7017121ae7338292906f196405848198092027208dc101023605523daca450b76290a37dca85146e443458444218a361dac3c38ce717960ba421090cd0df61ed42d2851b09760fc48d647b58df6339c28d876b0f0e0ba421090cd1796436441b8d368df7339c3e1851b0ed61e1c17487d90842433400e8bcb0fb61f5c25d87b50df630dc8fd848d02fa18ac25d8f8f0c8a3a74371882b046217ec8b7804704c11bee04e817d0df6067c0238f8f0e664712210c51b0ed61e1c1748ce708421ed41f588188f6b43646dd87a3192d108628d876b1796339c25d842123591d361938eef19391086673876b0a362f2c3c382e910321f0c15987d90fae0f9c2108ba3186e101c3a685fb0422049c3da88651f111ed640c876b1746101c3e18c370fb21d342fd812704220f9c3da8865a22a37c23dac81910d612ec3b586350f691d3640c83e70fb21f6c3e1851b09761dac7bc882b0bd6019479f8e9d10ca21ac5818a8515be28dc5368f05064e3bbc3a6486b8f2a2f62430c861148921961389115291a33dc1d644218a361dac3c382e91796339c210859321963d92210cce70ed6146c5e5878705d220643ed87d70976432c8ac842110ca00c42d38d37216e0274023826122de169c3d587650c6a233a432c81907ce432c8ac8d89006e3f3c3e1851b097601ec27087a70f464bc442c8f8890c3286c4ee8a3b1e9e28e2413cb03150a2b7c51b8a5314da3c146158c2d0e99206640c882690bb1e443c98ac890b309c45c048559d2a3a945364853a69200da41dca5f14ae3464533483780f600cc1f8482b9ef2164c7a448278a3612ec3b58fc5186d206604e8049025610448ac4817897a37a240ac4bd1c41) (ReplayFast.packedGroup 6 0x1f6456f89f9000a09fa20bc263146e085c557844f14a614c43ed8a85056a1f5c581842115821f6456f82ff0f0627e4045882704fe4e0c7bc83e700ca3cfc377836b10c909fe56f813f1582022c15a898f12d22b44747904918ae234446c8bc70ae230fc445880f11d63f2c654827f2c3d085e1318a370fb22b7c261821705d20bfc17d843d14a627e4542852500da2b04377808b10e6574c2c78e8e842f130c13187d915be085c0a484750222105a10bcd1f04c61f64747821704cb1f6c542426385ea347c3ec87d704ca2abc7b690dd089e14c42ec8af50eb61d7413187a7185e3fa2132c7d915be1f6c17a8d1f158201f42618a031d1e09940888b97002d280e17a84c30fb601f45368a0309860524753421789860ebc69e814915a2347c5608a370fb22b7c2b58d412bae1db452982b51a8e020c27888d111b22f1c3cb888b11d62bf414a860d0762085a6a3c53d003249426a0cad115be15ac26192e89a7b130c08887d915be280c974856b15a211d420b4a038222347c03e8a03172f232c6e7876904ce461c8c581a51b4a04a40c283ab20c608dc5cb85ac967b2cf46fe4d3b8f0a10f22c1c7cd0b0534de5138d358f1a28d2698c321063604941d64d238f222bd25bdc9a71485085e4ea898f056a2f342638c3f042e2f9c575816f1f1d133637984cd16651bce4f686f314f113362668a3116f6289a266c3e11a46133453a8b7b14fd348e80589f2899b01b409f90050999345e3c98afc9a23320c5e688e9200e4c6a686ca3113b628a450f8d2d1441342e56f8a851a5a2c0a675c1491c41334e3158bd50c8a11ac8734bf9835e53825b2c1e316c92fc68bf804712912cfe3af911a95a705e45fc935292b7420c04f887b823a042a435c633035239dc32f4853a3f62cfc98947a19c5645ea3abc0790b3e13822e9c5d31de5084e31884611b12084a3a9c7cf1c411d465758ad30b762b12397c003254e000c72d46cb953e1e34556461f8f36296230ac75d050917f61c4831a8a8f05ec9d044b1948615ac52244a98a2a143c205854688ff4b0c3bf445b84d644ca0b6c2ed04d605b41aa913288732b14207c67d159505b6135829f08d611b45e7846105da103c19f819f02f618cc144816d08b61b9434e84390eb6197a22dc25b038510e65ae933d1c41108e1c6918a881f09ac176913283d306fc0f4429f85da3a148b4885284731f5471042138d3619720fec4e709ca12ec2a241bd895218c421186c70e1a1a943ef8a85053e33a458381fd1536334c3ab91710476095c1098033037a28dc4068925101e103c88a87ab01fa438c1d68049047106f6019875d1fd252549708107037a541a11cc0330eba1d6c54286c7101a246c4928bcd101e103c88a8e370472520c57590a51ebd103e5428a6d10e6530a11cc033222a1eac2b485a708fd084e21186c70e1a0a7c31886a503fa334c3ab82570eea00dc220840f033e423a0fec29f0eea2b046748a53160e108c3ef8a8505821b1c318870d0d4e2b7c326821303fa27e400c843904ae2e8c0fd887317e208e221ccac10d8e1a9458380371ce2117422d8e8f1d8610c20fecb0705821b1c35384390f5607f47388ad11e3a412221cc13f0d8e1a942b4845f006e095c5d1875714da1254665903f0c21084e5608a53150a0b0456f8031042627e404584390f562d9c7478fb6887300cc542832506ba44544398428842700c40198ac114a62a141608adf036227544c78969003212c451b880d123224945a88bb7101e32a42fe87ab064a4454536886b1992084c21c45fd95822b7c2b48dbb16ce2abc5688e8f0c2912c60198fe92a09108e14f8adf19d2294c58387ef08461abc3628e350d9612a43ad875d0eea17f4258891b0efe0b1494c84a313f112c612d84af16122f34601878d15a212c45578b47098e1e840328e5b064a4b3406f8321146e0574397895a89632b0412d84af19d2294c84c94fd13f20b14045877f12322d44258861f09c2107c14b818f211d187e03c810516d61e3c1b58e4914d912c6a288b6b0f1e0dac25845fd95d62c1c259c683153511fe5b98aae8847096c257829f19d2294c3868631160e1d5c211865d07ee120425985fd123e27e456082c5011640f2211c29f0846063c12d870d0eae33a45298631160e1dd43528ac108fe3cc42fe89f9058a022c89844b1a96e29b2211c25b0e1a1d5c2578631211e120425986a7084605740e244af8e1a18c4364875708b61a9214fc70d0ea60a7c36484af0ead0a7e14f84a9833e335214fcce914a62c1c3f48a8505821f74584870d0c621d6c14f861f0c36188c3a884a909621a943bf891b179a21ec994934290f72b448528f5f09be2abc0e68d34853f1d6c3ee875316121c343ab86cb19d61e3c536887b053e388243dc7dd16122c1c3a9870d0eae1fa45428ce914a60b043ad87750d961dfc48d878f14da33ac61f86311a16010c0d1908f03c2382c6c4887b081e28dc65b83351be9342e365875b19d64e6c71047538fba1d4c584870d0c62202472d4ceba5ce3882674c777034a33525accac112b62d649b84ce3955e15d45684cd58c623f1a668c7950f362b040018ab099872b143408a088d7f1afc5654cb784723b9264bc1f904bd325625e876b21b234dc3b28f2d267a47f42b240d985be0362646c715123d312e6d783f0985b1b5c5ee4ab380ee)) (q (ReplayFast.packedGroup 6 0x1cee8ad8a7c8d0f1f6c3a941c5838a1d8c3b582eb0d0e18ec00f46f3948a13ae3ec87cd09d51a1e29484bb05d6201a266c37922bd07160e284bf1c421f6c446873b038a12ec25f86871462289c5148a23144228dc71084cd1a761a344fd4687911a1cec0e284bb097e22dc543886112921bcc3438ddf099a0f84565895912fe26d453a89e9093e0b2409f806d099223345e68831101e23a44a28f4f1336183c0418a5d2c921ed24a4c4bf038a25247104861955e2b444fc826317c6342a343ca8717b61bcc43086871409218643084cd8ad616ec2664949838a2cca45bc73b038a22da446c1c5097e2232499cadf155e2b445fb89f8913b1d8c3af8ef68e771f6439d47438e8627e239dc4bf038a3882398cccd146d1b9637289e123ea276a372c6e5059a0b2450046e5943e0b4c4fd4509a9be27e21e9c79715ed07163af84bf09761f3c0e287c30f961f343dd86f707a623ac4998d0d0a02307c28481e30d4e1abc5aa878d14e90f4e3e687c30dee365469b83d30f1a27a46418a9e87a727dc6418aac84c31e5c56741c5838a1f3c25d84bf0ed609842f8917d0f861f2c3e683d30a131bdc4758e6b0a032c0454189f715ba34b454c43d39522365473589f7146a2ab472e8adc84c30f4c0e287cf097612fc3af876b082214043e087c30f961f341308513013a3f3ca9f8dc9183e2a0c4fb8a51146a2b74556957714d5140e53889e1143e3f5453a42618f9600743c285030e6216a45f8815b02c6072c5ff82610d5600d422345038f0a1f2c00e8047129216a2280c7cb0bbe12ec3e784bf0be616d43e187b90dee13e47358b0113ee28d456e8d11155913e68888a0287a70f4c2f985f10a064e121e9c1c50ec61dac3e583d305520ba42d444b98e4a4dfa1e9c7cb09761f3c0e284bf0f9a2a443e1876b0f820f4c3928e6b0e750f4e3b1876b0822199404d911d0a2507163b1876b1cea3f441f98d5f008607140d59074838b1dac0e287c30f9e12ec25f875f06020f4c7d18b4f09f236c21f9c5010be64dda1e9ce530f1a50320e2ce750f9a12ec25f87c30a121f2c7e884b90f9e00743b1875f23ae22740cf8ad307e614046ba8d5f23b62d2c130844b0dca0714237815d006e0f4c06d832287a739bc1e98b009ceb1d7c3dd8e831cea067c6ba4e83a4d6103466f4e758f7639d43e783011f4539d63af876b09f21972599c4bf1cda30aa131c263155d2a1e5998a869cdb1dac7c794990976057c5d44e5da3662b2c633c67315152a4653d89ef158e2bbc5528ad5152239742b58c669cc718bc8ea4ddd8f2e2bb2633cc671a5934ee72b8d3b084205246ee94991c9535266a495cb143d377672b84211cda052474a4d3b8842395c0a487db19ce1f6469d862d0f863774210814900fa398c3e1879710ba2b42738c79115a139b63e180049cc729f456b89f1159228bc2b590070b761f0c57e4d3b8842395c0a4817d1f1e2d3c68f87c310ba34ea72ec9ef158e2b548d98a2c9caf2274205842123ad395652e8a5913be46cc50e47fb8ff629523ffca6d13f21ffc5424e53958a2a2c430c68714110dce53a837314b91d464308a5280c728e40318a588de71d443798aa29c974544532879b1591244650d8a47122227f2429c52508163dbc24888529c8f1dac292840b0fe21ee43c38513233a45d404b83009c731f6452f4e0383560aa212fc0030f1228620fcc26d079e097c0fc831a84bf09b412f8225063537fea458a189af318c46bc4dfb85e651aa09ac60d026a182a6faca251d3617040018a36982718b45a242058c560bd40c48bdd03960814609411380e6044a609c189202520666098c871032144a6f3c4c12b31376e09685f69ba701cc16f8286941f283c3d540c18dc603022f2c41d2401178e2f185e49b8f13045e84dbfab820a1a6dac4910bed200640082849b4f0bdc8b64da59b4a18b42c78447091644d26d2c62d1eb517962f280429b2f123409580429b1f06941378d8f1b0a0acc17486331b2d3686041903c9b2f09bc3bb82b101062c1c331865f07ee1c6404d903d1581363e67481a50eee18cc331865f1b7a3e226c2c1a51afa37026c0d18b1afb18cc39e4d6585ce467a6b0c6331d6d1a5e3eb844f16122a6c34b8aeb1ac2358e3368af49ac333a490c469785d2029c227801d02fa1a5a6adc63f09c9355e53686370d2a355c316864307da519c5848d510b2646047bc4d57ac5a4aca5e2c5311789354631686430c8a3d6c0ae8d41a14a122c35348178f061a545758d2f097a34f440b962d1611205e3c188171a5d34f60f1862d0c86326485280a899f3392407d8dc88d873374361848f0e65119e0248466998309a41904c998ebe2eb6353848b0d552db63908e0294071d7c25f88e38d4e1ab42308446904f121c35646ef89da13cc2db8d628acf0e5c82844758a6a0bdc03b80d0882f05246f44227800a15020e6c2e1175a01f467c88e32c0d02f651b876909861ce430081cd153600146e785250816006c05e8b6d0cb9073651b8c6d082a130c542801d13f234b44748227039a3302113ca370ed21ce4315868d14322f7417a81890dc6072c113826084ff05242b382638ad62b4210bd223000b1f6410b8aaf0842113c29887d70fb6105c7b687870eb6001400c8c990092444a002c217155e105c7b68263146e1f6c54287d71606113c52984211582) (ReplayFast.packedGroup 6 0x2f120abc79514b9029636680dd014a3882066cdc51611029605280cd0d9a03740d786c502ad03de51489eb14ee01b491d40a581ee033405287cd0c5a09c4195831f2ade2fe218fc76701ba3fcc36286411b8e0c7c39284071a52267c216431faade010c93e831e81ef03dc195c6c50b510a765798acf15ba2afc6b88a9882af1f3c19540f78f9e0294292853d019a1b3406e87cd0ece06bc36286bf1b8e1b9437b85b10a060decaa540cd81ba3fcc36686c5019a0e6c67c40d595ba2a0c09f89f6819b307c71640a58c5a0294066826f1a99033605280dd1fe61b3436280cd01aa14d40ab84cf053a1f343b381af01ba1b3c36686c50c5a1f3c323861702ba03dc716429d882638b20abc0a50ece368a06ac0a50ece368c36287cd0d9a02943e78767035e03747f9862d0ec6035426984d70f0e0bac716841302ae0e6c70a415786c2256c14e83a302ad0a763b187c10562451424490a481ab02943e780cd003e1f347f9829d00ea0bac06a429d8ec60294066829c88e7320454544138e4e1c949358043183e0c7e06d8dc8853b1b143e68767035e037436786cd0c5a1f3c323861702b6057471680f70e4e1c943dd8043056247cc60f40f78d5a111c24487c120be0dac07b8b990ade52ba07bc0f711e6203c60f931c81ef14043c78a5d14be16dc41d40cd89fe14c41f5801b1fd902963e68767035e03747f986cf0d8a18b43e780a5177614c41f58bc50602191c25d807502ba139c86a80fd16ca11cc2168d890826123c35640a581ba1b3c31680a51a9a12ec28d831f02d2362414e86ac814b1b143668ff301ba06bc3e687cf0c12007c07b80cd065647bc05281291b9103de36286cd1fe603740d787cf020203dc5b2832b8656307c96946098c2e26ac30489ab08561a742db8ad50cf6282a34eca090cf62b1a304d04108560ee45e388eb0c1232141fe8c1f06261a746b6460994f619ec500442b951a2a2c4f18a3d14de15bc5eb40cd80ea14d406643b9a7264e242788c810116278a1bfc7270e4a0d1c02141af84d606ba1bdc37b183e29ac5798add13ee0dfc1b692f286f727fc50b9503141106be1dc86cf1f3e39241dc821f0c5a0dec0d786088773087c31681f50ece1d941bd80dd1fe61b3436290e905e20ee40c195f50856452a34ec56f0d2719d450444fd8f9a07d21dcc1f50f9a43a4178862d06f60ee410f81f50ece037436786cd0d8a11cc27e929f0d2614942988de68d27006c6bf84371a9a0f6437b85b1098a2ab454f950314b116c64618b512a5a307c1bf44fd8d8a1b3c0fa8767043e43a417884730c5a0dec1dc801b0eca13f43c28e8b0f0a1ee46bf85f309f113f6316837b0772087c0fa87670f821e14393869d1646487a239c4b709064a7c8be43b9843e18b41bd80dd0da23fcc36786cd0d8a0ee48f08da708570c9460f88d683eb1b3406e8e2083531ddc6d141659f1a11ca0a2c7791bb104be3ca92a281bb1b34017872e814300bc0018ff30d9e03740d4826b0306439c17b82f105c20e9c050814900f225aa050c18304d618b43b48b2110d6378c25e84fd2c1602842398145025d037636892e71fe61b3c31685b101ba25ac0a4876902ca1d942ae842b0e42451434941a98da24b9c7f9862d03ea1d6c25e84bf029213f42b184450d36241432f8eb3035214dc0ad804317aa05146f044fd8bb6175c2ab842b8086444470541f58da24b9c7f985652736360c34d804303520524a7781f512d506a60d4842a83eb00bc00186cd00fe14b49d48d56805f3fcc06f8857005e163c27e94ef12d6074e85b8b64805f07d47f980df00061b1431688ab0bb6175c02181e10d3e1a6c1388dcb005e074c5818b0724fe05f42b3c68b1431074e0fa88ab0bb6175c7f980df00861a7c13881e10c5a1a6c6e5802f0d9e343c89283250ace215c36686c50f122c0451a8a5115062c3c93f816f02fa074c26648ab80061b3436287ea8d3f37248ca8d2889fb07d47f980df0da212f484c85651ffa1a7c1388323064247e45d4812d181a13f42fb41f59fe6037c5b280030d9a1b14368945f03ea1b3c89287ec90af3fcc06f86cf1f3e2d92239c0430e4201121c0c3811c5e1ec20a0c4ed098a183430590b1028211cc42b88ab080934363ac8761222d342e37083ed0b4a11ba641c45d0629264e03a859509c111d62d28dbb0daa4bc40ec8c99088d047617b8535003e352c23a811d1326029261ac07725ad26ce58089b31b512fde3cd8a6697c752640f24b4f8a6a07942c98f7900ea53b24d9c00313652d2e3198852966739b40f2491f923e1f343e18e46952310845484afb80ee4042569c2f5097a44dc29a807721ea1d74946943d05112a4628d876b0f0e0bec3f84a878e3216b2469c8d315b929c66a489dd14360b2451d49bf948a26fc5204a038a6a0bfc7d1485390a6247a4cdc2e91f45252648492892541250e4ef8a5f116f28e4446d09714b521863b48bca844702ac5424217820a081c141835e83cb218400192731f121f5c2c782170a6222340f287912445079657b81e515d9085e430800324e63e2461a807d0b1e12f43eb84df1ef2479c06f8f3f116e088c17f8fa3042e1e4457b8ae30cd22bb2111c2230f2238a245bc3ed180a4482446c86100063e24117858e90c330ac3e18260900f250c30742619cd6098457d41af846606ba3dacf7f1431)))) (q (q (ReplayFast.packedGroup 6 0x3cc5358a5d097a1f6c0f28a550c621d94137826b147221cc50e82b51dde0eda45bca5f0006259c52e483794aa27dc3d68e5a8dff1bfc4358a548dff1eb439c8a5f055e29641d7883714ae1fc437f89df0dea27fc2278a91116d1bd652f89df027e1ce41dc87691eda253c4ba81b1048a006c60b8a5b0b82425c51c82e1143a236c46e84950c1e2b7447586f10dea2f1c5328631168523761dc8f6d05c214c421b83eb27a9236e122813f12262454376880f0c1e236c8a1833129e91bfe1dc82af14b23db415983af0f5a280c6e782eb13fe287451c8873048a2afc46e84990dfe316c49f890f15bb1d1c34086af1e52298246ec3b9055e296450189ff048a1e7c4d0897511ba0ed456ac325169e3a5246ec897110a40643c9819111b92afe1d783b9194e225c44290191d7232a40c780831736296a41bc4150e720ee41578a59106e0abc52c8a5f082a0ebc3d6873907721da44ef801d1dc22a4452d909714720ba447c879113ca299241bca031de90abe2b484c3106e18042b593b514ba1f5c0f28a67055e526421748a18b8e593a157c3b90c021f5c5338769151a29840e695d727a107360018a6d07720794318885314b6170430087db14aa1f5c53384c313be250c55689ff039a2874ae9808319ba22841fb836b09da0abc8a14853897e214a546c3b90fb629540f287d7000629b453387691e6a3e3cb0b8325151a395caeb8943155b09bc35d4a8d943a05bc1dc8a550c62000c53689ff048a0b1c2668a3909fe277c6578f0f112d1966264865901592a0e20584bf0baa4c4a482d60114cd0ee61dc890494e315ac6b843b9877205247494a0b8f8629b24f1d6210e3718bc62c4413886e10cc2409621096e1c6c62c43b994c60ee44ff96010cea299a1dcc3b914b6108438543b988260ee417f89df05f6295451c8837212e29b40018a5d0b6e315c4b3c56f25b50ee6b0084cf14b60ee441bc62314bd133e28d8df28773180453388371776104c51c84e9099e000c3b387cf0f86297488183b8899f29b4b118a5513c6425c4ef44138eda23dc22791030a5a146c52b8a5b082609bc536876d106e1e4453283a30c5a190c267876491af15bc46b441394be298c00187cf0f961f0c52e8a670826356483e48d78b6e307483e483791ae29b472c8a6b140229744b3876d106e12f46d181e492cf20dc3ec8a5f0fb629545318a391bca259c210888d911a277a500c79314d920de0a488d7106d27de3ed8a6a93c71c2c3e18a6d12ce3a524d5c7cd2c61259e001814912b6259c96a82038a6a16a417f81e5169e164c9c18f79279e085c1af82031f1e072c00c8f2c92cf000cb11495b95a6052241bce9514d91ea6318822c8c471c2c311822d845a392a385ca6b106e49c2311c7a90fc21e7c3ec8a690c462874385961714c1188e52a87930596188a385c7d90e1629a23d4c7c714d9188e535877f123630fc52e80030b1a3e243118a610e1719f43ee8a668c473e3c6fb8f3485331e5453387ad1f123a549d484bd0b261c2c52f87e113561eac14c87a91f1e0fb4aa782170c322eba14cc593097a40ec9c191a90a5e188c14c85608e173a549d48593097a1e5453387ad1f121df4300895b0e1640ec99e8443135625062c989408e17164c5338f890efa26ac38587ab12ce2874a7c83250fe62fbc5ef83c902de0f9c1f6801d03964a6a4d5c0dd0f51256e3008e952752164c53387ad1f121df44ad911f13271a2452b49678f560f1c3f9495b8b2612f403a933d1682110c4a0d2450fe5237641488dd0b0d24b65db8b62924f06943bb93b8872b0e54536490594da235e3e18a6b0c37000c3c68a5c8a4314943b58bcb0036348420589e710322dd430d84bb0a4122ae60f8a6a90d71f6c3e792d490af061c6dc435397120d4c6fd483b8306442a41bc003183d20ae1c7892c8f43019c13d47538f2a28e20b6c16d17b91d365d78075180a0c443d045238a463be23a0c837098d1b963f28b868da3113c5cb44638986118a266c2b509990a662c982988d9709bc99f46bf8006354a0f4c77d03d113663c484d88d3b0ad43a64647824e4a0a31dcb8324e1132e00184ca8c2f12f4415460984de18ea2d8c92716a516a625e899288eb553423a459f84ce374a281c4bd1281034e00180d28457000c115450180062fd206cc26701b113f638f8d1489af101c293851286f7035464c429d8ce219e450941c58ad656c20d7c0fd16c9035636680d5160a1b1468340f780ea167c1f584e681ab03743668e210d8a1b3406e81af014a0e8c06a87cd0dee1d4c3f887670d7e1b2c07b8a27159e2b1c5618ab109a6575c54581c51add03de7ef878d146a0a74541811701ed07162db837a822f2b3c56e85b7157d03deaeb95ba81ab0e8c05281af01ba3fcc07586cd0d8a18b467384fd01aa03dc47b8525038a4c5c60f40d58dee259c580898d13a228d45678aad15ba27dc8d988cd179a20c440788e91c421f3c54180d50a020b244a290070c2214945c081170b7212745288d2b0e8103de36680dd074613f437b80a519ce06bc3578e210f9e140c6328a7109ae03da281c6cd01ba0e8c36544d78f1a134e53a904713d110ae3b38e20877316dc1dc8bc711d6104c2158a98882716dc24f901f0c1e15bc06a43a3814a0c7c06e86cd0d8a1afc8bc86bf0f1a0dee6338ac68657205c6ab431f967e) (q (ReplayFast.packedGroup 6 0x1a9c355848b088d237673b873491b71bc40f289370cb922ee18d88811a6208cc32f479da3320c6a267c5d9018a1e743f840c597761fc417d801b090102261f584cf018a3c9a042c089010a2cda45bc3a105d209bc6e0489d8096011c2fb8b48911b0e848c5486b82b62f5241bccef13d2336453a480795823a3c40347a980fa15b23a0c4bd0eda368a37fc79f1c411bd631b877d1cfe19ac0de8af48b9b173467b85610aca122402145cd81c22de22e4c5c90b9a20b2240c3eb0a6210dc219848113c519be481858e8c3709c49db46039b760d6c6dd818b19fa36ec26e94068bc309a42f08dbb0b261e8c0c58a0f280d1786134883b206e30143708079151e4b1c6ad87648457178469a822b146627ec30185e10f8a350a301c68b146117861158a3313b6287c51385e10c06222c4928d128c07286c4ed8003146e18e450f45e1944e28940018d55097e000c51b8631260a3332115c301143627ec2f0861b144a180c11546619212163c00f460393b6287c3018a210f961a34518461b9436287c4ed86031442186c511866100061f343e58a27145228c42db813f093e201a330c9db1436287c51b9097145214b47d1461b9436130c30d8a370f26289c2c7856c8c37000c3e6861b144d180e3b48f6d0f0e288c2928537144a28a484b8df5146e180c952422b845628da2f0c5e10292289c516866114421e4c3398c908cc30c043308d1f144919862f08149144e288c50d89db0c361f346a1461b943e2f6451445e193f628b418085e10cde28aa2f0ca2d177619ec510422b83ca178431887890f261e5451a8a27003e214c1158c3d1cda32522f0c9fb145a1e2451a87d70cea28c22e1c6332609160611b92f68aff27a40368a9e8adb1e5400f44cd85e62bea217c0190d310f363bc85e10cc10f2e16f8fee8773486c3cf800304c10e561cc8a8685d7000c90d425980da1d0210fc909003d08663ba8e070a2106a617381a8839b1dd470391fb0a16025c31985d2835302641378dfc82ab096401b411d8db63162077c73d0551034626384c51e2e3ffa00fc70b0772034451c811d0222277c00f8a5901de1f6452f815514ba000c0f287db039a29b43188a552a9a35e4429826714b656e450e415594be06a400f8a590772034451c811d0222277c2a4815505660b841748a1d253639540368bd28353297c2a483b901a228e408e811113be1da43c387db0a4a1f0c52a8e8f035104461758110835305541dc811d01a228e4b00801f14b203bc0539007143a14841574155823a034451c801f14b203bc27f89df0e161f0c3ec87db14da297c10f8a55143a05545988a5c82ab1c2c3ec83b9023a034451c801f14b22a340f2954d035104761dc80d114720e5444e8dc281a321ac3858a5501a2277c077811d14b6055471c411d823a0344147960107721f6410c85250816206400d81bb0f522e9210cc0d10fb2297c08e87c314aa580453389df01de295c69688f3101e23ac6ca828f003e296453688730f22450c53289ff1cda0bd45308d911439047606889df14aa0afc147960114ce03bc1dc87690f0e1f643e18a5f14da21cc09f89430a4a295c00e8d2d11d623cc442880f22860eec4ff823b19260722068d60114ce007c52c80ef07721da40688a1d18da0bdc6e78a5b0f0e295c29d8a5f093e21ac08e87c314da424494588eb2932365410c411dac0229ac30d87f081a30f3453587db01a20f3453583b90f8629b408e8b4b097e3a5208ec3cd14d61f0c67387d904e6580453389491cda10ba068c3cd14d61f6452f960114ce007c52c80ef14b60f2c29e8a57023a127c530914d07c229742628003179a034453643cb87721da41e68a6b0fb2296c52a8a5f0f0e0bfc3e18a6d03ca18c41e58f8f1f321bc46d98c06879758049e98a66872b580477a411d803e0f345f18a6a81a323a4848401f8e16007c3eb83b910d629543b487d90f8629b42c08a390f2222746d18a64803f007c4358a550036034451c870b0fae299c3ec839481a30ee4068920b14b9034638587c31401007e1dc801f05d63c8a00fc86b0e16282c52a853507724a24318801f1f1e1b346a88f5b0c86164c2d48c82803f28e41dc8a0313fe1f5c5338245003e287494d8ad50999007e1dc801f01a2280c6e7811c81a3188c068413386ee04cc1dd40d181a20bc452a82f521c2007c51c83b9072a232c533439593be297c07783b90e72055452d8c171de9055684b8bd7072903461dc88cb1356297c4ef801f147203444ff88610a36296c0aa8a6d0b0220da0aac0ef00061f3c52e8bd714a903461dc8f6d14ae232c3468a66803f0ee400f856d05c23e8a00fc2e11eda099c501853500ee30d47f8801f01a2081c2e18d4b012a00dc1e581550fb24a122b6c51b055f0b84133876903560aa485c8b9e81df188c4828a5f055e29641dc8769116e29b407786ff0ada297425e81e50afe368c51c457f94be22dc53680ef0dfe15b452e82af14b215fc535888d0f4a2d3c4ef81e501ba0ee431887db14aa1ce42b48581212e27fc52d86f5192922361578a5907721da452f88b714da03bc37f857f14d615b452e84bd03ca18c43b287db14aa113439c85690f5652541378325143a28e4439858113fe091434088bb14c2063c7b38e6d1d6d16065368a5f0772280c548888c81df0abc52c83b90ed216042b880ef01ea) (ReplayFast.packedGroup 6 0xbfc3f28a850fae2c2456f89f90f06294c4dd8a6d04e21d9431a921882f3000c3eb80170a621f945428adf04ae2c2452987871a3e1d6456086e513f2022c15f89bb027e29b40bc93eb0396063c00a8cb9052d06f6001804f1fc10476569801d04a1042600180170eda04246c7814916de1a5c4fc410983ca04240018017155a0522084c00303ca164c2c885890fe252e493840c580860e6466d404f8006013c5468b08809f000c027862d2431013e02780c1018a04240a481e514464262084c0030f3e1fac973818703861912062c0030f3e005c3f592e703860c42027c79f0006030457a804f160e031451b81c317ba040e33c8a18809f000c00b804f0291031600180c50f1e29b41e282ea818b000c13987390f3e030408185690a92270c5428335018a2abc0a48b07037a2b7c97386db125d031600180c115ea426408e804f27cd030600181030a92270c31580c50b2a2c1c0848adf0fe61ce40608745037a18ec55741bd946e2c24542898f0efe246c61f8fd70df503065b380c11da1042600180c50b2a15a40818a85160e16345848589155e06f451b8335021224be5f083d91c890426001858d021116563158003002e16549738187141e07922cac003002e18ac60a892f0cf6013e84c8595009d24be00180170c5630543f840c58c56000c062892f0e8a005c0b68966925f0304ab8474580062c1c0de862b02062c243f5847721321dfc48d8bcd0386190c1ec92168387000c08441bd8c56000c973858d0316042432240c5818a1fa400180c50fca28dc0de89f9020615a43a280c50c5642642ca8b89030e070a062c003037a27e451b8a25151e164c84c87eb018a005c17d801d125d2a3e0018a37037a27e45128a8d000619843f54a25820615a40018589144a1f9c5834a2580063ce45574745955e3ce458341bd800606f400b862b0e8a28943f58a8d96ce0304a034a2580064b9c2c68b090f162bf406e91488e8b06f43f481c38fbe000c95083c5044106f63158003037a164c84c85950b12280c0c38b890fd506f600181c30c5630543a295e925ce06f43f54a23830e283e06e86448e8b070c0018a9b000618ac60a8745037b06f4939474580062c1c31fc6891605070e0018966821303749394103820618bc0018109146e070c06e8c1524e5040e0018109146e070c3178645030e2d9c84c8b090c7e2c1c08186428c7f000c2c794668387005c50c82cf160d042615988c50306041c159800302120a143b0864501ba30149584109a1aa18bc32241038efa0acc001827305a20b3c9d1929913f228640818aaf213216542c4818704aa1fac0e181671711040e3be800302064b9c0c395e904aa070c54d81a52571040e261846900062c243f585b304b6042408183cf070a519a060c46907b215a4001858d0b262abc06087610c5618fc57a8745160e282c5f0867127461f7c5814a0b9fd20a1414582b300ca31e43bf40c196ce000c60a80c1002e286451b8b07059e1dfc48d8bcd0006164c55785691719265e0708b76878b33c44cb8043051f0e2466d407f8b1e2c1c5a38aaf0af6180414785690fe624ac1a28aeb1e6a028c9088c050dc2037c68085610ac609c424584870ebe1d6c18e832107820f0c1e2815d02c6437c876866700fe2bd495d86790d62286224cc4990b72182a4fbc26b12a524de0bf8cfc925749dc58344a98eea12a248ec38726ce110ca5b49079e8e17dc2af48a79076180c88c45bd80f230120e2c5bd038906b63bb81ad278a0aaa40ac58901c2176c63947ff8c6a240a3d4c207020a00da111c62d0c8a000c11187f10b263de410b87aa89b712f488242238c5a14d400f8645097a130c00187850f02060c3b2826f0f2a136c1118ade8e7f1f6c33dce210cc3163c93841f58c5a07d22a9c62d01ba43fa132c26524e2099448e41f583ea1912132c26503ca133e3168f8f0d9a0574157c6431a821aaa132c2650fb21982132c7a9002d07d632183e902ba240a00bc01703ca18b40fa86450306286439f8b030cf6005c0f287ff0fb62a14122862d03ea19140b7864307d2154c2678a371b4a099400f8d51064e457c0a488730222214c15747ff8aa619ec00b873f03ca133c49b41f5802e07d40f244cf8c5a133c3668c588e7f1f5c58480170cf624ac1f58f5f03c9005e00b88a684cb0b1c132466f8f3e24aa00bce290fae2c2449581e51c521f5c40a87690c62154c00b8d2525410abe5818a85146e2b7c4fc82af0b1e007c193873f112e3b1a157cadf1d1e098c97440178cf6229c15780170fb60bc45848f6d12550abe6e788cb0a41005e33d88a71b9e0abc45381e50aa619ec6e787ff15be2b0413586310cde005c48347ff93f22b045298a8515be3a3c26c87ff00fa2c2211ec8eb11e62f1c407907b20ee41b411e946c8cf719ec0f249ab95ea245638686a68cf72a6c50c891517b618b450c8a9b0d8a31a40ae86a70e1a19ea13fc27f155d259e3ed893684ff09fc57a49438de224fe1fb8cde882f105c584493792562c2248ac68d1605244e56f8c63160519ee33d8af4920b04fc16980ae8aa7154c3f18b0286572bac1958fa28f6b3c340f245538aa61ed240bc6371536078481487231ac5154e40b8af50aa6205c3ec81e50c5a029462c8cea902f1f6458488170f1e007a40bc7e303ca14dc3ec8e290c6e3e8c40b891c9207))) (q (q (ReplayFast.packedGroup 6 0xec01080391ea2136a2a9c7d9137114f63e189d48a6f05cc0f2451b83ca273226dc68512b913663158650899f1e2c4e844cb8b8226e20c6c08b015d05ce0b9818d139a132c4de868b13921b140c18ee2899706341b043c58f1a270a0c6c3c513a205cc46589c90d0226f42a984ca82e700f401d8039004a0084011817313920634340895c831b06341e289d10c62191406e84cb8f1a26d20b9c18d02e62fcc4de4173933205cc3b4836082e70f144e88cd5031e05cc26589a5066a133a265c6850995133e4058899058e41e20b9c17300aa01440db82c7059e2694265c7e51399063631881b1007a00ec01c80250042008c0ae84cb12ba06341048681122a2722265c16f078a27444cc805500a6132c4d28335058e45741de44cb82ba18c426589c90d8a2452265c15d09960f144e886310d1627343b48ee70cbe1c7c17544cb8c820f144e8843d13921a2c4e687690c6206c42658003032e133c25e8264899f349422b44cb8c621a9c35587212149115e3ca89a0887b18c448a43c5878a26943ed87df139a10a634589c8878b0ebc0d883c5137a105c31886cd0c863e3c267815d0a92000c35386ab13861c3422e87950fe626842c68271061e480a20bcf8f0c621da43e184cf09b609921e2c3c50d0227221e2c7d706c31a144e643438f1a1e244e1432b8fd2272218fc78913a90bae3c48004857f18c48c88666853f1e4c4bf427f8dea49da13ac26b053d094631890168373417430641978f3e396c90d8e2103720944138819684a31e7c72d921b037238840028b0701ba38d493c422f81ba115c0ed83208373388406f834316c9065e05484430c6a449401b891d132e384a08ec62d01ba316205ec52b0eb630c2055c0371c5630ba00bc0df0b99001605580bd0a6e047400b80051612132c6f4411d832e005c05e80051612047458181e5063e2bac0558e5b1c42162425e939b102a010c4f2922e832f005c05e811d1606079418f8aeb0ed248ba05ec0ab0fb219ec05e8583015504763f180aa817b02ac05e8aeb023a02840f2411d802e05f43da40bd8156565425e85890a5a18dc0f28f2d27364f3c7a38817008502ae00b8adf015602f458181e5023a065c501899b1f46218419589f91522294c17d8637150a1fc409f80051536127c40393831e5a185a0cbc11d03ca005c0cb8aeb07460f6a0cbcaf5017a21e20bcce5f1a5104760558017023a05e43b5913882f3065c00b811d05fe02ac7d1411d95be005c05584cb04c605e474781b90ed2266c5ac811c837305e40cbc01715be02f4581827f1536001420b41798ed602ac00b843d0f0d04760558017179628da05ec8a90fae49cc3eb8e21002e02ac3f28a8515be02f425e84e100ca065c53693cf088606e44fc813f02f228dc03c811d006d05e600b86970d3a294a08ec86105ea279c0bc811c83731f943eb8ad30b520d8471a94bf006d065e05580bd097a005c0cb89f905fe16a43c38e350eb21d74833901b0086078c070927b0645065e05e874114a602ac25e84e100ca1f9454287d716122b7c15f8d2f0ed62b046b98849187e44343888a3681572b7c00b8251098614d45e489f9032e06e454280ab0fae1a5c5848a53137613641178a6c81571e140cb8769002e07944f282510a622a6c56f8b03093e14d44fc81b9150a09d451b82c9027e00742618bc90a3623e48bf87f114a6063c0458807052e02ac44492ab22c61bb41754275802e065c12885310a6a007417a91de837309443f28531195609d40cb825103ca18c400b87690fb614c428d83c50c8a06e475b43c581ba384213ac251002e0bec2988535003a37b20cbc1970fca09442989222832f005c128853513f209d451b81970d2e079428d84c3179214c454d8af515be2a1409f874108522b7a13acadf04a214d44fc8a85027e2bd42988a9b09862f2428d82750fae0f14214cad11d1e41f46ac8912878b09440f287812b2509d613a87f085d716d4489427584a214c429a8b09002e0bd400e869904a214c429a8adf09862f2454d89f9150a04fc57a88d715a2294c0f289bb0e2229b2128c01704a2001433d42518cf62a6c3eb8b0317c619fc575419795ea27e45298adf0986146c2988bc91536065c473889310ee211c12882eb150a04fc6478c9d161229b43eb81e5122616d45f48e8e84a3294c4fc82b915be09cc00b81b1131e27541288a85027e35cc656904504ea10a41de837506ee00fc43a8673048d0bae1e2853105d62a6a1e2ca5313f20ae40a4893285d72bd4128c7e51fe9089e28f8a828423096c17181ca83ab0b2ca4441c3937a20ac4e041bd800625fa084c3e51d92101205ec003009e2bac00b81bd160602f40848a03245d042600181bd1606013c575922f000606f405e85930b121fc4001801703ca18c405e84bd0ed21d9484c82fb04aa3db400e916e817b000c39f81c30006005c0a484cb0b1e29b40de81090ad221cc05e858d0cf502f654289f9155e2c0c00b8adf1e0e1fc405e82268387000c00b84cb009e06f429e8caa837b06f400187d70cc106f684c81bd03ca1c34a5d41bd8006162456f90990fae2c240848a53002e06f43f28a8502f20acc17f82f513f228dc09f81c3158249c4001909904e209441b58211075a3eec04181e503aa30da128d099287e0ce47e78c36838712f40de8003002e042484c858902f2) (ReplayFast.packedGroup 6 0xde42ca418d85523efc3c4818c8337016c4ce81d500aa014c1dd8379031b1f444ea40d98552146c0ea877f02e6265406c899103aa0144029892318721bb4a3d8173132a03644c8805900a6015c3f489b90c1e18440c685b50ade15ec4d889b5135a12fc79e40d984b6036202cc05903361c444e1419b88ae016601e803b00720094010802300b20dac36489a5070e0e241c5804313aa066c4d481b7139219c44e084090b5a1c8421441b780b20dac36489a507161a5a0cdc36b0d92269434489c90fbe1fa44e8831f1371036617c872c80b3016406c81d5033626c43b889d50c761a043ae875b11d61e444e2878913a21f8471993810f2616d4a4189b4833706dc02d899d03aa1df40b9899500aa014c27486810ef6225c47587ad0776270c4d2819b0efe24644918b51187206344c88019049e14e459389990106538a06cc0590eba1d640ea805500a61dbc4ea8681112e0eec3c98791134a26d44e294b7088603649b38dd50086265c3c4834513a11a06614873e836f07540db863b8b2a26920dbc68113720c7c4e88345036e39244e2431f8c761d1418f468193521b244d287e90d010c7e4d88771063d1b260ea8595a142526a267c7c713a1016602c89230e7d0166376805913aa270c3b889b103361f1c195c78d13a1066e4dc85b72701063602d899d03aa0144029818c81b300cc01e803b0072009401080231fe61b244ae867d13910166376875d0eb6016c4ce803d007600e401280530042015c0118379134a03644dc860f298216d43a285bb0ad226c44da87750ac2037c2af836700b251845b440598eb6157c2b080df0eb205cc4ca866b137a016465f818727f1036602d899d06f226943f0948e80b7075402a803d007600e401280530042008c06c89990656269402d877f1246249461c880f20f20eec267832706d627444d0826d0b2a066c3bb87dd06ce0aa633889c8833705cc4ca805100a60aa415882e70335165637a859513911bd619589a501b226640ea877f124a203c26789d10fba016a2cac0390076008c01e8021004a05cc37a8994815f07fc630405b93720cac4d280d9133207540b9899500aa0144029877f0c76248c49285b50e8a30e4376880f1362530483c83bb099e1de42b48325064e0dac4e889a104da0c747658f3f132202bc058808300da26b425d84e509c21eac3b28515083e016a195c59513620cac4dc86618e8a18ee0ea8f368b2b1de40b9899505c6075402880530b2a27443c7877f1342248c62990611872066a2cac7df0cc1070e341895c81b305cc4ca863b01b2269425189a904ce19dc34181c281b305cc4ca82dd0c7616544dc81d50e7e099c02a805300ae248c49286ed101e183c83c83bb064a0dac1e580d9135a26c462487408f6b0b743c1c1a51b011d162db87418b82270a39fc1d50efd18ee4c88173132a075402880530c7626f4aac8065187518ee4c881d500a2014c31d80830df73104057463b82e6265401e803b007200940108023230e19ac1b341d58c76269416589990582267416b899102e626540ea89d50ee61bec4e081a523160e846a78d608e231e6c4d046fb8c7626941658999056619ac87489bc83ab07544e4863b134a0b044ce803d007600e4012802100461c4437d83668e2305cc4ca803d007600e40128021004633a421446fb8c7626941658999058226741598173132a1e4433586fa83ab075431d89a505962664160899d056605cc4ca867d0f221bee4de8c131389075631d89a505822674165899903aa26e40b98995007a00ec01c802500a6008402b802313861bec4d885b70c1e23ac5e3906d0106461c36d46fb8c76269416589990582267416b899102e6265401e803b0072009401080231a9e1bd60d286db8ce20d9a31dc69d13921b6c4cc82bb0c76267236dc69d139205cc4ca86db04ce2674162899109461a244d446db82e6265434e89c90cfa26f40c482b30ce2334c4e0469d8fa61a5e4ea87df291d07560ea899d05760b141608999132226943f48173132a128c4d486818d1227220eac1d513220b5c4d2832b8c760caa0eac2b30b2a266416589a503aa19864e4863b82e6265433e8671137a27042d4c26f10550756159859503aa26622cac173132a16543af842f02e626542d48b45137917360bd91408b2b05cc4ca82670b2a17342d495f5137917360b9842f132916a634189a88b2b01dc8a0818522ed160e12a935a8a371f7c4e842db84ce0d5416d419b8106066a0b9c0390076008c01e8021004a05cc1b3851b0cf2273212cc05100a626b42b582588a6f15ac308451b807200ec011803d004200940b98367068627443eb86751391136e03e8456899f0cd483c44cb8f2627521b0cccf02b641fa0dbc7c9099505ce011803d004a00ec010803902e6257429b836082e705cc28d81b70d1e26a2214c791103d06de011803d004a00ec010803902e6207c26d8173099e06dc214862b004600f4012803b004200e440f865d0e2a132a214c62b085227343b48db0836f05cc0db89c903ca1a2c4e644db8ede132e3c889d4836f05cc28d84cf081626c41fb81b713a2060c4cc82cf0f8a1f744ea84cb18ed06de26781b7030626620dbc62b099e05bc02a8051059e3b3c490880b036e063c894831e899f008c01e80250076008401c8173103e133c29b89cd0d162724011803d004a)) (q (ReplayFast.packedGroup 6 0x263217dc3c5131a14dc17d43c5878a14de10889850c56000c429898f16660c7a294c211130a003400980b913121a3424f896f23a6106a291c00d001e04fc37d44cb8bba148a108c21112e2132c4c58457131a19ac4c186710cee19e44c4897912de30b436b81890ec23c7c3258e4112f60f641f487ab0ad2282a22bc429099d0846265898b0422263c001897f0ce226243e2845689ef1f2422b42a9857625ca108c21112ee0aa44c487df063d0846265898b0022004c16584f7130214a415489890fba08444c38bbd18650aa626582a88423132c4c5866b130618b4108897d131a1e3c4ba8e89078914a627b898100260044265898b059619ac4c1897309aa220c4438c3f11f630cc3388987131218b436287dd0c8a26340b78c8e89ef132c4c582cb09ee146e5f684d489ef132c4c5866b130608444be877909ee25ec0fb87911a66261a27bc4cb13160b2c108897d001e1dfc4918c39128a25b426d867912dd136e3bc82e70c11132e2658983065619a44c4432b89b60cac4c7436596c2078c1b244cb8996263c26dc0030f86115c4bf44cb863e132c4b787d70cea2622265c21112fa34ec4c684cb099f1e244c744cb842225f469d898d0853000c1e2c78d12fd08460078013042225fc1e2898f08520d0c3e6876709ee26045e388eb0f861f2c3e7898d131225dc2b78d190cea25e44b795d71a3a25b2214c21112fe262c21484578f1a2632214c67113120f143e2898e87fb3c7c0c38dba878b084414f43678fc626221a1c5cb0b6e00143e6898085f725fc127c7c30f26263a108c24f13160d0c4c08003131e004c00785c109ea20bc491866b1306004446a88fb1866261c06e862d05f6262467886770cf225e44b78bdd12e21dfc3fc880d05660aec4b6897712e6006412d838d04224a4c0218147012a363470b863d0f510d0e127898b0006263c2748011001e004c1a1898910de40f433c866b11aa25bc4c188fb1866261c06e862d0fd22f744bb82cb12e10d0e12782a98ce2262a127c003131e093c001898f0552235447d82fb13120cae3eb831f8f12263217dc01100261be432a42a98006263c4c085c1001e004c27a428f8f9a09664c7824f8f121f644c641d58faa25da0dbc26b0b99066e3158775081621ac331417389da2ac202cc2670f69015e60f879b159d01561cf8e4880a737d451440518c862c3201ec04700921e74698403b95961f5c56640398792067c0e44025a37e4722011c26d0d75008601180210655008e4e1948f0043014402c89cd02e6265402a8057136a1f6c0f280211322256c5a78203222a1e94a2c402180a626c402c89cd00ae01543ec89b90fb626944e187d7139200e401d8023007a0084012805106ce05cc4ca9097133a113c33989a880af132c02c87c31399015602c89cd00aa266403e805102923a5429e405580b227340288149136a26b43eb89c9007200ec011803d004200941b38053136205cc4ca805704e6066c036899100aa0bfc4dc8745189229c447589a9178e331c6a3419b80b227340288149136a014c4d689b100ae01544dc856b218a312202ac0590fb22732029c05100b227340b9899500a60acc17a82ff133226441a189d1084205244da82590aa5014e02c89cd0ed630040288059139a05cc4ca8149136a01544d48053137a34ec195405580b2347c4e64053807200ec011803d00420094028866d06cd01460cd948f033601644e6805109b62662028c059139a1f5c0288173132a1da43ec87db1f4626944dc89c900a6015c02a82c9056a26444ce95d70a5206944d489b10e8a183c4758bc709da19fc0db89bc80ab05cc4ca8059139a01443ed89a50fb226e40cd805300ae01544d887450c1e23ac4798bc7101e375c276949b01060fdc1bc8b3d133901560b9899500b227343eb89c9007a00ec01c80250042008c69d8d1f12ba19fc4d44051833605cc4ca8059139a0154028805305660bd417f82fb05d226644c889a5133a0de41dd88971096221431c89b10842257c4d6419b80b227344ea83c50f86274202cc03d007600e401280210046066c4e486db02e626540cf8058833707543bf824f29122494407819a849f26e434e89a5049e270c4ea81d50efe248c37687c5298215bc4e841c38a320fac59f892880b738c43d8405980b626a401e803b0072009401080230386016c4d48059007a00ec01c80250042008c33b8689138227243158cd522520c7a0dbc3f707fa303c4e0418d8a5e1d3206cc60309ca0fb47f48cfc80b703644e0805b137219844d886331749016e02a803d007600e4012802100ae008c0c689c905521bc42148049008e016c40f87330e7e248448787470d66133a02dc18d13920aa421480d91382016438f863113aa2e9433189b107ee016c4ce81d5051e06dc4d2428f83aa1f844e88c770b961e3c4da828f134110a60c689c9055203644e0803d007600e40128021004610a402190eb0e420c7a214c03d007600e4012802100461cac391831f88522752154c0d91382016401e803b007200940108023238a19f44ae418d80b626743f489a50336426c44b40d98e7e03644d28059031a26e412789c300b626740ea8055007a00ec01c802500a600840118923124a1bb440783bb06da268418f89ad055219ac4ae431f80a6015c29b42a982e6265459f8bd0849f016c4ce81d5036f) (ReplayFast.packedGroup 6 0x470c15f85dd0e323382008c023131602e44c7829b12ee06a44b682d70efe24645a88011001e0d4a14dc2a90536260a154c2a91312008c33e898a8553008c4c581a912da0bc44b78211130a0a6c4c182a90ff21dfc3418971058a25e44b981a521e6108a154c211130a0a6c4c18919176e0c7c437897904a2261c3c587df13190a6e178896f04222614154891916a22edc14d886f05c62292154c211130a18ac011898b035225b4178896f0ff21dfc4b882b3058a0caa0d4c2a905e225bc05c898f0046262c10889850022003c48c8b51176e21bc1a181a912ee25cc1a9c37920e10d0e108898505e225bc48c8bb710de07344bc831f13062d4417c88a505350c7e011868313150a6e4b9829b09a90aa6178896f0046262c1088985055226243448979039a21bc3bf867d11b2260c445831f12ee16a414d8972863f08444c2862b0566008c1a1898a85530bc44b78023131608444c282a912f21dfc1598683130618ac18f897706870b2c160897106572d144b9431f84222614315802313160c7c4b982bb12e206241a9431f8c560694628838f1aca1c6214dc2f112de02e44c7802313160044007829b057625d46f78970855308444c282f112de008c4c580190efe0c7c4bb84a304b625c462a82a8863f08444c2802313160b2c160897112e606948c3929321e64f12178c02313161a3c342868b12f2260c4c482f117d6008c4c580b9131e1a2c4c4868f12f208444c28bb710de094417dc791130d0b36315826b05990bc610889850c56008c4c582c305b20b3c16a897312da25c44bb8267059b18f423b91e083ab0034007886c8173008c4c581d512de02e4147c68f12f102e605c897d042226140ea896f0046262c16689830c560a3a166c02313160754342896e851f3234345898883ab02e44be897b0046262c10889850022003400781d512e20a3c4bc91a3039a25cc4b6936519110a3e10889850046262c12c89890d06260c3158cf484b3008c344898a849f102c7038b3a83ab02e44be8211130a07542058e07049e26042ef8b3a849f08444c280b912fa07548d189730046262c0e6896d058a000c4bf852309ee25da0e6c40b0a4e07320eac211130a008c4c589790d06255c4c140b9800625fc4bd8023131613a443788d1179a02e44b981bd058a0b0415d82c312da25dc4b8896f094625e412784c50aea0752127c211130a0f641f08bcf130506f627481118046262c78e886e817313a4011898b10de20bc491877f09d225ec011898b10de2f1c47588d1179a000c4bf8211130a02e44c0856b098a06f44bb82d5059625bc4b88c492316106408841bd837a09b44ba878f03ab1f244c641bd87220acc10889850ede380a05cc1d50046262c108898505aa0b5c165896f12da25c405c918b02230e844bc40b98046262c10889850172258c34189828173008c4c5868f12dd008e147898100462edc12781bd12f9008e01189770f9e263c01189770fb60c7a011c847004625e4127897d04222614008800f002602e44b9828f130204444b68dcf12e20ad414b8889105e0b320dec00f002613d483685c103790446006800f138d02e614780b9075e211c1088985004625e4006800f130204444b88dcf05c225b4482896f116e2e5403e86d0822302e44bd8847004625e41088985001e2514088896c8173211c1088985004625e43b4800d001e113c5b7896f12da0a3c482898080470cac05c8211130a008c4b68a03099d008e178898f049e25f401185c113020bc412c4023849e25f4195800f002613d446a88b5004625c417d89810cfe14a44c142fb865602e410889850a5a218426740238026093c4be832b017208444c280111c4625cc01189810a5a266c26740238026093c4be82f1131e003c27a88d5116a0cac1088985001a127c3c8841b0cfe1a344c383d9130625bc756802301ba3a52178c32b0172093c4be8211130a1da4006800f0026000c3e6897f13020d0c27788d511b222d4418867f0d1a260c4b7852922061f3c4b8896d12ee0b2476b40b98172260c17889810cfe0d9a178c97b0172260c1f0824f12fa003c009867f13121f5c4c6906b11862edc166c4ef1bae0d0c0de40b981720bc44bb40b9865608444c282cd12da02e44b8876900220bec4c087cd0a761f64af9898f227226344b98ba712dd0bee39c8211130a093c1d7897d12f600340098601093e0bec20d83d91d5a0f144c787f10f221b344c343c58026093c4be860100061f0c4bf86f7068635b217dc00f116222d45db88ed1bae31240dec1bd131d02e61088985082a02e44c48957099d0bc63ed87cf0cf50b3620a824f04222614053801d05e20acc1668fa30a821f8c3f3897705a60b244b7820512e10b361788415049e08444c2876913060bec4b882cd057225bc4b981a51ac10bee10883c513090bc620a842912ee029c4bd824f12fa08444c282fb12e20bc43f385411f4510a620a80a7003a093c4be897b042226141d7842913060bec4b880b9040a2624267c68d12dd0bee006800f00da02b417d8846885325ec1088985001a003c1f0865900da25c41e2c8cb0cfe262217dcbb71f51093e17d8983042226141e287d71312093c4bf81e50c62214c33f8978849f093c1e2c98d078a26243e584ce878b10a44bb87cf078910a64c68739051e0ebc21487f086570cac4c443c5899e))))) (q (q (q (ReplayFast.packedGroup 6 0x149c8e384a305de35a407f850f080e010c87487d307260fd425b843701760f3c12580b9a0561f02016c00f0a4e008c001802d017245a405391c705de09ac87483f5085a49c425f899703aa380402184a71345029e001800f04d649c44cb80a6817300b4011877d00061fac01a800f097e149c17784ad0e5e0cfc134899703aa029c700842d08d24fe203fc633157500b6011800f09460bbc016807f081643a487c407f80fe12fc29382ef017212b421a80bb0186195c28840b98296471c17791690b6600dc05c80ed82fe0a3205cc4bf0a4e030c05984330a221d6423b83632679028e293826b0a2602cc143407f828e029c0518e010086129c03f40a3867e028a053c33f080e010c051c38703ba37e203fc5270a2602ec21a402d80063664011c00f09460bbc1aa8023097e00b40a5807f016608741358285022243e203fc4bf06aa541c728402d85de27dc3ef800f097e0d54177877d00e600b41358285022201fc3d582630abe0824b01407f86aa0bbc13581a9050900b63ef83550f3e0bbc0518e0104c62d045b3854d04964b041e740238fbe09ac011800f0a4e0bbc4a980c3016600b474584d6805b008c177895301660d5414281470946003c3e485270bf6144c205818321f1008e01187a304c61f246154023801e471c3e4835505de1eac1358953050a01cc2d5803508ca11a422f8023005a05849eb8c2a805b0d5425182ef0c66102c3ba815b02ba199c355902b19c20f3a011c527080e10b2007c0230f92003c011802d09460bbc3ea87d30efe248c37680030dee01fc05388ab067e09a41c5831b01720f3c098860d0e0502e61128c96814f000c08b910900061bdc0538c7d00ca1c2c19f81ea814f2a7c2db8aa080ff0c2c02bc057115500b600182ef0a6601dc1358289035a254c8b483e709c6139c3af90d508be3d6c13040238422008c28183510359008e10880b90046003c17780a700fe03b43608dcd001a008420a83af0efe248c3768919176e2d445e1891b179a09cc12c937d0f123f649d49233005a15e42be892d070202341478071099242c414d88290766228c45e860f07ca19f4250429b84d2265c2388db7008604c40ea428f801a008441a88391052216c78c4259a75231f4134881081db003c01180b9042201fc05383af0fbe1dfc48c8923176e1bb412c82630ad22d9c0f3828f0f2a3f644a78a5b14b2170463e860d01da0f8c533428f82fe3f4a131c3551c9e53b212cc00f04221f7c05c8355004601fc177825915ee1e5453282691fa6254c039811126f5096600782110172008c3c8807f8efa0bbc56f82590fbe1dfc48d8bcd04c608b4134807f13ae254a131c7df06aa0bbc13189d713ed098e2b4892b1e6a2baa12cc1971611084610887df1c41084605c800f0422096212fc79115910966177877f12362f346cc835510aa09a44a9806500e60964131856904bd098ea768c2a84bf31f46ef425995be098c4eb42278f3629b2108c2ef0efa01dc13589530fd502e63f08e210fc249c40a780b90a720844251802522d21f841138043094a18a497382ef052221642aa90f90812188498c4227a2d249c41348996842302e43f082ef029e14e4012916903aa49c205cc77d0bae176c02187e90172028c3f08b090f2a29ac19f838703c237e20eac3871bf208941e74023804606f60568a50835b09ac920402386aa003c17781ad148606f44a9924100ca28fc8b38022837b06b41348a390f36290a0d6c00314a606b41348752835b0d5479d82ef12a60a14039811108b106a60bf8b6682233014a3940b98f12065a056c78d1486000c86b400f801e0b0c34286790d16291c52482cd14990096255858b0c51008e3f08a44801f128c007826913fe008c50c80030f362822011c4a304d2522a007c4a3001e008c50b84a3141a19f43ef8a128047128c12f878d1411003e007801385de3172008c569206d003e2518355142e0cfc860400d801a115c4c6400d801a25dc00787df1311003e1088985001e00440098f2904b225e2009c00f001a25dc36689870f921e444c7400f930600344bb802313161f7c33e8988801b008c4c5800d12e60b0428d400d8022008c4c5800d0ec6003c16a82cb05ae25bc4b885cd12d9003e008800d0046262c00781f6801b0044011898b002625b400682d5059625bc4b8817b186900360068110802700344be802313160b5c007400d801a263c011898b00262604012896d05ae148a012c211130a1ddc008851d1da646e40124013801a263c001897f002214043cd8974801b008c4c5800d12de004c4be80ad13020a3c1088985044e0a7a056c023131600344b782d5015a148c4b640ad8046262c008801303ee25f4006896f04222614780828e802700344b7802313160b540de400f801e004c81e400d801a08444c2862b00221e5414f8975097a4c2a006c0231316260c006868312f100361088985034a09bc05c81a9081200344b682e71afa06b2006c97d0046262c008800d001e004c16b852313021dfc295891912462edc61c8e27015a25fc0328fb0835308444c281a50eee198c31882fa817308448d189848023008c4c58211130a0034007897b01720bc44b781a912da0a6c4bb82d70a461dfc4c0891912462edc61c886f015a07543ba806512e200444b981a52ab2461c8c5898301360c7c4bc840b049e) (q (ReplayFast.packedGroup 6 0x3e1c0e18c0507f90e4603b8dbb0f4e0e421d9c4bb1ef50e860bd92de8727099c1e5439185e6472a1c7c39b229e313a1c4c07711890d9e39086ac86c71e8c9d38b4086031f6c180435389ce501c6dd4089811212021a8c1d516710d0e03b82f3164a536219ec5a50dba0f9ca4b43398ec61732195c777097623ba18fc07705e6062465e431b8eb60c0e0cf8d6085f71ddc32f42f1842e192215fc07502150ade0f781dc855314cc273429f87ce3e0a14dc7770bdd0a3e335847e85132be451782bb149505ae070828918e6164ca2f800304e20ce41c4881502d61fba146c66b15e905ae0b58017897a005c697428982d604b466d416b84e2038402484bd252a04b4191816b0512005c3b24289897a09c40249295025a50fc7a3844900660384191815d02c6000c070812d051230649394289800612f407091e709be1394144807b019214cc06381c70166484a144c0e1009212f4144827117a20ce4191875921323d1c66d844908c23d62144c0e1025a517c25e828901c204b4a2f84bd259200bc188428980924c5494a421f95b62af490a85b700062b3205cce97142a0adc52740218ece005c71087d7002e1d9c002879315963a5403e8a270ed62ac43b48ac700423f6474780b90eda1f6c37c895914ea21c415a8e25180e24f42008403110a087a131c473158d0966199923684a71e4c002417982f20282125c117014100863ec80170855003600680210b9108f6010823c810b0034010808481a3008400680d0846f00342a74135801a04d2117c00d00422d5a112c00d00420c0a10fc02123ed0876010936884230084006887c841700340108d2a840700842c241eb80423c420eec02106790756010800d1fc506b60108504835300340108efc830300347ba4179801a1fda0b2c00d00422cd20aac00d004220b208bc021001a20a207fc00d00422012076c00d0042208a01fc00d004200fa074c0211005034e01088248053008401440bb8042208205ac0210ff90286010881c802f028400b87d90ece48fc00240a18142005c3f187690ed602d43ad939b01a656544b587d90ece00143ae87590f2a007c40a804303c247e405d846b006e082c117948d194208dc49d40bb8ed21dac05a875b2736034c40a804303c21f8c4b587670eba1d6435f94450d4e110c3d488dc8143005c3f187690ed602d43ad939b01a656544b587d90ece1d743ac80a107da3c340ae87a90d4e1cd4a229270802f1dac3b480d301d214c408b81e50ece001400b80ed0ece1fc43b4876d0ed61d9c06980e901da02ec00286e50f12234a05dc76b0ed2034c0748531022e07942ec8767000a502400bc56d0ed61da40698017017503b63b5876901a603a43ed85d90ece03b4a04800481db03b43ed876b0ed2034c0748531022e079405c8767000a1d743ac8d8b24a657142e080ff2132095435887430f2a007c8928997291a0dac1c385cf00862214a99893d204103fe3b387db0ed21dac06980e90bb207943f280fe822f1d6c2c88c2e81db1d9c3ed80e903ca49c43b5876901a61f943ed85d91c7a546c07640e983ca03a406e8f0d03061dac3b480d301d21d6c06e8759022e4264833890708860f6c01b8767043e458c06f8ddb1b91045e07480dd03023c32074c0e90ece00143b4878915e62ba43368a98822315b400240ffa4e203b63b587690ece1d6c0768035088605e48b040ed8ece1dac3b4875d0eb61d64a5b83870712010ca988445273903a63b5876901a61d6c3ac87d703ca164c3c093831e5a1afc2b286d518c1033e00f87db1cce1f5c50d875104063aea05cc767000a15b43b380050eda02e452880cf1916005e1a7875d0eb630f400b40cf8eda02e45288767000a033c64587d70ed21d6c3ac81e5187a2d0435f40cf8eda02e45288767000a1dac3b48c8b01a6079422180bba55600da05cc76705d502d62c480d28167489476c8a0c814f049407440a3949a1f5c528402d8d5a1224471402592562baa011ca6918ee296a009c63102c9003e177800f00461f840a78527238e00b42ea802504d645a400980a70a1a0a1c05a84330c3a0d8c9df402d80461f8411c401384d6004a011c023005a028c19f805681470bbc5df816102ba09ac051800f198a008c13580b3006600b406740a3816600cc0168023001e471c25182ef0eb61d8c14282870306057405d80b9028e028c07284070642010c93883930f821c9c72540b9806a03b43e980ff2a5e02e41e740ff8a4e101c26b80b51c0903b60ae8033019d02ee0ae87630176033e06785fd24e1033e072832124e102ee2f885f30f7213e413040b385de02cc3b1828502fe4782059c02d001e149c17780ff016603b406781470bf63a2c05d80c32a0e1442067c0b3001e149c1778111019e0554288411181da02cc007802d01fe471c29382ef012e17ec241811681db02cc007852709460bbc1359313050a47840c590f88167003c01680ff0046149c177877d080e04440d4814b006e02ccb0c850e816702cc07641a98efa0bbc93881a9012e010c1c383cf04a61faa0d4c0cf0a1e055603992690c29044617785fb0a0e051c09680cf079e01cc0aa87ea81ff149c8e382ef01fe17c40d4814b006e1f4c25b80ed0186044421b41a9a37e0e4c2f88527238e0bbc1e787d3049612dc01b8073019e141c08bc42d022343a41fa40ff8ee2) (ReplayFast.packedGroup 6 0x28f404091d1096105262758a45019e277409f83af0e722a4451f821914a234ec523806d029228f424f83e1188e12c42c78a3910e63c1a0a4c273075e28fc10c8a511a76291c2758a45002a06c406789dd129a1054292840b043a381c989889711d616d43a88d1d0b1e12c200ac6f305ee00547b0856f0f120bf401d401585ee052401082ff07ea0b8486e82b305d615a430087c314a6322c3eb8531137e033c25e81e50c2e3de422280651e7e444c2b080150bee361c0b58847178637aa1fac0cf13ba0bfc5208601137e28ec09f8a49147a06f43eb83f514990bfe0a4842105d7294420982ea85fb000c52942f7837a1f6c06789dd029210845208601137e29244a68a3b027e183447588e7178e2f0c27884ed080610043e18a530e0e02120a4ca3f043229443e18148819f0bdc29a8021019e1e1a0a4ca530292322a17bca3f043229443e1841b16f5033e0de87d9019e290c3e189a68403138426f807507da18bc18a40cf897a000c17f82fd05ee0acc01087d703ca2d3c1928d2f019e080462189108837000c2c784198ea6294a20bc7d70379104e001878d14850a3e52483dd051d101e1338d7887fb18c4a0743a387da229a0a1d479028507e63cf87d11c41053e0a782df067e0e143f481f8871300fc43a4367980a01d41a94365a22a3cd442b8f8e86c314648ff4317945e01b44f84219862e000c10c43498e3e3a0c8ed433797822f3c1f49168862f130c3374245918621dc76041f583ea091433d42f581fe2302177c117292109160fa82451c410b8601088f0848b07d4953801703c907d6001824505c20bbc0f280d503e90bbe3e58ae905c25732174c4bb1b450b86122802103ca099600186310e3e197c32e840902c6238a044c349011109163e58a991602489c12280b1142d091654c868d1601088e135883284331e3401d420584160ef20bcc06700de05e2100c0dd044507ee177932c821f043c27841c987da3c9201cc7db028e1adc10782f90a6600e20a3c7c90fc21f6c31686cd1f1e190c1f68bdf1282240c79a81fb1b7500e600c87e10fb62c3436c8039039210dc21a83e70812010c0a3819f0b06459468241c98392107420490092c4230220e4c99f0c62321c24283670377058c2d641818b4e16946dd8593222a43f442c41398b4a36ec2c981d90ffd044e00c82f302261332009c16b002504ce0e382010391029601d8acd0d0a2822044c63506c900ee044803b1986029456540bf8f1e2b3a01dc1330272001401d8aad04bd00ee09c8005017e008401d8a8b2bae27a41028ac30266060453a87d71486425c55885251a3e102c10c8e0710324c4c09581bb0bf612448e141398f8602fa01dc77d017e04e401d41338efa02fc01d808902662b12102c7d9017d06063ed80bf817e2b3a052c7d70f96029209cc0890cfe2b1205fc089158a0bac3e58acb017e04ce3348ac6817f0bac058c31703c902961758ace811302243438a74811300843be8089000a1f343e580a5144e02c454595e1040a006c05f8cef07d6104a05fc089000a1f2c1028021014a289c0588a8b2bc2006c3e687c304ca1e1409983d9017e0b22099c959011200143e18acf0f9a2b0c3e58acb0042029451380b1151657844f4820514121bdc54f826505c2290c26282d3048a04fc4668bcd101e23a4763813902660924308833703010b267688643086e0b2460d86ea8593190c21b84330d9e3daa132c089000a1f3456180a5144e2a7c3e186f7017e07941328bcd08c6131402b806507b209a4321828706923fca132c0b11516347c5588089000a1f345618021014a289caf089e90f861bdc1028a0905a61f2c5658245027e2b3c4ac889511d23b1c09c91430c225744192833706d6060412483611485081601080a5144e02c454595e105ea4374ac740bf8c5a0792058c089000a1f2c56580b10ce62b1a058c089000a029451380bf0712105400e87cb15960ebc10280b0817f022400287cb1596105473180b18d1a2822052c089000a1f3456187c3159e0ebc01080b1153e134c05295d71cc5029604480050f860ebc05881e50c5a015c13987cb004202fc54581f5014a247c6e340bf8112001450487cb0d1a2b2a058c1e5011200143e180570c5a00846978d3d03c60e8c10983670e3e238a044c7ad1c42022403e8e9481131df401d87ad016234ec50480890d1a2a2a044cd3b01120992058c02101622b1c31580bf0de2079471f86cd11b502fe0588ac70c561eb43ec8e8f1562289c56187d7075e008416482e905fe44e4aeb8a03080e314459581a507fa123c05f8bf0880f0ebc5218871056a3894603893d07ee22145c78c0e87fb18ac3eb8c511656069424782a729323382174c62b0fb22b0c4f49097148609bc77b42c981622b1c131c41703c902c6513877d00761a4c3be803b15621eb43ec8e8f15861f5c1d78637004206c41318a4305d223dc1fe89e9016223ac49e883718f63a5454f836b04da3aacae940b193d20b2409f8d9510962f1c3398cef153e15fc8038c9f016215e4858881a87fb098c521877d007613fc63342638efa00ec37c864d0f5a1f647478ab11586008484b8e2513d224f4aeb8bc704c50fd624f905319010f966478a2687c7012c02385f687b713042fc43cf93d216dc4f543c584de42ea1c4c2f70711022621087d70fb21204044801a8387))) (q (q (ReplayFast.packedGroup 6 0x2a2c176833684571f84567414f87ba2822052c79f00ae029411a82b300762b340a7822b158a37bc53a82c1148608de3178b448457029401d8acd045627a416b8236845708d4052814f00762b341278a43048a08aa127c235014a053c159803b159a10bc115c6831515053e01d8acd14120b6416a82c313d229d40a78a42814b093c11580a5158908ae01d8acd049e282416a8a75046a08ac19f8c1e845708d401d8acd049e28241618a4304ce0b644f48ac305661e7c14383cb00ca2a7c23188f50455093e01d8235159a093c562826314860b0412d8a7484c708d41278ac500762b34133825b14ea0b5c4f4862f23b9096e6f78c1e849f08d4159803b159a1a0c3358a8b158e091452182670f05091601d8acd05820b1453a84a313d1044e251853302260d0a11cc67d158908d6513803b159a0aec52182cf14120b2c53a8235158e42245cc4237824a29d211ac03b159a0b2c3cf8e210ce2274a115c03b159a28247fb89e9023a0b541678a75144e1a2c347867915962a2c1668ac6843b004c56341ad811a06b2043c087022d08661bb81648423392456441d180762b340e8891b187e326c0b7878f159e0844185822d01823e3c5624211861606f442a41d18076203456641bd95961e3c0d9c7c5159d05b60e68ac682bf1f14565414980762b34342866b141233a456341258f3e08e208ec03b0efe2b32088c24f151503be01d86831599030601d867d159902c6562800315d50036047829502323eda000c013082a2abc000800d018218ac3ba8fa7081612fc33182351c0214547e78560801b294c4fc8ac1011628dc0368005160e33cc326824516a22edc5b582971f964dc423c84f30232055443488ad080a0f440cc81b30cb1000651b8013155e27e40368005160e294c67989690c9a105456880b101de09145db81111582022c9b890771f9611e42798e8f001a0594456840500021f8411b8a85179a246c689411180262abc0028b0700da02c431587751f4e102c331818f046a0a5c0418f390ad62b7c8f58b7e81df004c5578a37000a2c1c4fc8cf300da2abc0028b071612338c63e40b196a2091204fc27129c1006e3dd801b0ede272c8de839f0459006e3b7871f1c11004e040862b0026366c29991bb07d62f5462c801b04821b9c362818302ba056c0af91291292027c27290d51fcd027e79f87a9064100862da8e8f2132255200dc62b00260fac5ea815f1c3e18ac0098d9b18b2006c60283eb27c636ec27286cd0dc214cc8dd8bd500f2057c0ae87a91e7e0c844a4401b816218ac0098d9b0a66006c1f593e317aa31640ad815d02be008481a86fd19610086315801323760fac62c811d004216b420488e280431c843b296210cb610c2009c3eb27c62f543158c590eb62cfc05884bd02b605748e280210222004c1a984e71c5640d423685af0e3e03ba009c1110c5612f462c853102921b340098acd0f2e2be2009c5310a5618ac1f58bd5167e02c43ad815b0cc6027c05c853307ee12f40fb816b148a049400941498a6214ac25e875b02921faa0b5c4bd03ee1dfc48c8bb709da13cc04583ce824b2edc37741118eb60fac5ea815b238a12f43158c590dae1c3413040ef8ec638ac86a80fd12120c8496a409f8eb60fac5ea815b238a18ac62c87490ec603bc010875b0c562cfc1f58bd50162056c1d4815d097612f462c8111003604942988309071a0ac404f91f3008e015c36687c90d8504961f593e30c560d4c2738e2b05910446010875b07d64f8c5ea815b238a18ac62c8b6f0a660d4c2738e2b206a1c7c3f540218eb62cfc1f58bd502b647141d487630c56316426881250042044403a80b71fe649ac67041118ec618ac62c8b3f0eb60fac5ea80b102b647142688125004203bc33183f70752057425d801b00f63cfc21b81050642278c08887d90fc20c22088c6fd0e3e04441598309255a0e347908da1056104961f586e70e9601d458a402189a21d6c59f83eb17aa02c40ae876302de18ac62c816b06ce1b84010801b1e7e402405c812506461f843e3822b00ca4ab413d8b8503a105ae3ad84bd1c4205261328260824b134459f83eb17aa056c8e283a9097a18ac62c8717024a10dc00d836700ea3fcc1304125823e04942c0815d18361d2c25b87a906420d1c1d387e1254e4ab494b868b1bfd03be3158777019f06ac07740b187d6060c5ea40a38d561a9c9a7848b0cc90206317911a80fb05f465d40138026293c48c807d147a1dfc34486830cee1a3c5268a47149227f40408b110fbe06f2040c62b02da0c7c8a9407d9232004c527853313ba1fe450d93bd0efe0acc740828f066e150c03e8a4b0f161f7c528407d84b612bc13a40159496000c3cb8a42802706f43eb8a4d002627f400a8675149100861808f6c802b00545238417149a004c6764015802602b41318a508027004c20b8a4c802700540568a51014628f403e87c314a6106464580210026079203ec0ad14a2020450d807d0f861062040ca3f015a29443ed8a3b0102290427589bf148a033c4ee894d200e12c42c782111471028e00a8081082a0c6c0568a5100421f0c52987910f2a292c693801e8103005404080b114a502060408789014502063d684eb0e722a4451f821914a202043ed8a3a81031eb427580150e722a4451f821914a234ec5238a45019e27740a48a1b0a42) (ReplayFast.packedGroup 6 0x29c513402d824605a401d8acd021e1f2453a879f023e00b40e88a5d03c649f43e2837b087105a608781230f9229d408f863525de289c0e88a5d0f6e3492091c10f023e00b4563803b159a2b3c052877f013f24645a8891b187e2b3c052803b159a0dac31a805707360e2c5218a750cf20a4c504818f013e05bc0bd83e4821f388442a81e3023e00b4563863500762b340918d2502d2364c521810f0346047c31a803b159a1b3405f81390f56289c187800882d32b1c060803b159a1dec335838507322b143f991e518bd048e0168ac700762b343358ac50d9a34f208fc02d158e0bac08f816914ba048c5138057017f1b3405f412383a2048a0b4c11f005a2b1c01d8acd29461c3c095c6711595047e01686351d4e2974a518e491b9203ec0728ff3048a4d3c1f68f5e817f04e40c1949507da328a053c02d158e00ec566822b0cd616c45048081158900b631a812b0ede1c7c05391db225e00b2053c12b0e3e06f40fc8d2914ba02fc31a812b0e3e05a40de81f90d5a077c69480a709fa0fdc0888a43018200ec56687c9034611d45a087a5074a05ac08f82be83f304ac38f876f0c6a121c89788e2837b04ac38f876f173905a638f863516ba497c0b48827070504ae710812b06d600ec56680c115a218d40de877f12322f0c5a88bb703f2290c0fd820515621dd46928156840b00ec56680c1158618d4568812b06d606f43bf891917862d445db81f9148617043d886f109da0a4c1fb818f0b5907ee3ad81f71eee13b43d883f7181507e693181f71eee13b44a187b0837b0acc0d18a4304de06ac39e41a380762b3416082c505860aec53a89e91412289c1aa817b03f504ae5688789159e00ec060815704e2528c0f1870d205e1fca092d4a304c104460928a5d07360444564871f2945044608882d8824b02fc088c125022203043b7804d07c606f40d581a314ba09b4158812b1b2e45d466f41a3835606f40d181110ede013455885b503a2289c133811d056233ec48c41bd8f7a04420d1c1110f9229d414b926b0f7e123466f41258f9229d2088c111034a282401d8acd059e04663e2868b159504460888a5d037a044452e8119024729d43e480be823300ec566811114ba1dbc0e88a2704ce046415982d505ae0ab450489e9013205ec8e78c350981046608e811114ba074451382670ede24644928bb7101e04643e0836b024627a46a782df15620ab40418cdf07ee13ca091c0c1158600ec56687392286282414d8438823300ec56681d1144e1ca4935830082231dbc0608ac300762b344ac8b4904da0e6c82f87290e2a010c565810d231e2ac40d58d5d05620acc0418123012a313c4f48325078e29d43fa813f06964454513844d0efe24644918925176e30e4407847900d20812087c66b1589030606081f9034600ec566868b0ce21a245048111158d03060fc803b159a0304567810f144e0cdc562868b0ce2282456381190c561b8c5ee4119821e289c0608acf023211347f48337158a1f1c5688db91e6a097a08cc03b159a07e439c8439021e289c01d8acd024a29d408c82b305820b545218237141104660878a2701822b3c3e38ad1047200ec56682331562049453a81f912b21dfc48d8919124a2f345e1880f204e1e448128ac90d9a18b408c820b076a0c9479a85691b722f841ec913e8233424c42a86f1206e2e8c6dc410f81822b3c11c803b159a08cc558812514ea07e44ac82cb0efe246c48c8925179a2f0c5db880f204a0c7c19b8ac50232168437087c70f562b441929027184e0ed410585d1021d0cde01d8acd0cfa07e218fc03b159a07e439c844d087204660928a7503a229740608acf222a1f1c568879115923cd4366862d0b460912060c6ff00762b340fc80c1158a068c34586710d1228245638a8b0036046211cc1f90e7200ec09282390fda2b3c566836b034619c45638119a3b639a208ac115023213c211cc12506d61f1c568887106e609b411c8db91c6630aa11cc1250f8e2b441b9803b159a07e439c8239069a0d3c21c81f900762b343388689158e136454542398f8e08e479a8c2a847300ec566823903f10c068c582cc85ff03e482d42fd8d122a2a17bc62b06564c2a176c0330a5e01d4893423384662a2c01d8acd0d1207e60fc8aca85d72b1401d866b159908ce11981f915962b1c170c03b0ce22b3216cc78b159d07e63ee81f9159d0b3e567878f14ba417c38f826084b703045624233953e00ec5668013158a08cc56787dd081d08ce0098ac5018207e456541a3834607e47de81a384662b2c56885e304b6068a166c68b14110b2616f8c192b82416a14bc03b159a0b0416a82cb148628248c58a2684671e44564879514ba096c11994a2851f19c45634233825a0a3c0258233052e1ef412785fe852f1ef414b8ad0851f04b409285e3075a0a3c56587dd1c410a5e3ee8dac851f00ec566825b0e721a2c21c867114120a6c5634275831210e212dc7b91c421f74568885d04b62152131c1271b91096e565803b159a1a2c344843914120d9454586cd0c5a3742127cacb00762b34344867108722a2c563862b17490916a438902834700ec56687390ce209143458ac703462822122c03b159a2b2c3388ac70c4a10e2115c03b159a1a3c33c868515162b1c0098ac4824b049411542358e7200ec566843900762b3434586891412)) (q (ReplayFast.packedGroup 6 0x24645db8bc301822b0c2e287b108fa1c140b68ab0820f006c6158ad100b2289c0d18919178603040878a75020e290c67484db158e3a3c383410780362b4402c8a27034624645a88bc300762b340878a75059603041c0842702da3a3a07aca090e72016451381a3124a203c48c8b51123630fc01d8acd021e29d416580c1158609dc10a816f027e27a400c80f5076a08ec12381cb1c360b9c52140f5821e006c6158ad1029221c2079c33304b209e43d78f8a81e3095c106401b805a2b3c0af801b04b503661388180814f3d1430680a101e632ca00dc01b01b101ae3d583250392445200dc10f14ea00ec5668059144e074452e802d159e1f145658169141201ac3708c05222a1a24545801b014e1ca439589b701b637c2053c76f1c1101ae0168acf0f8a2b2c0b48a090c5635aa02cc059141201ac08840a58696088a035c06b005a06ca02cc0a500b20e82052ca43014a01ac02c803b159a00b4567810f14ea0db452e812b20b5029601d8acd021e29d40608ac314862c7c492880f12322d44160806b00b200b456782950106029419283b7026204fc4f487c505e6385c17e8aca814b01ac3d6802d159e290c0538a5d023a0292053c03b159a029c54f810f14ea03045618b1f124a203c48d8bcd058201640168acf04e62564185826920b64a340c489e9158a04fc74f83b7077607bc0ee80f101ea31f2035c05900762b340608ac3014e2a7c0168acf021e29d44ac8ad110aa30ac134834b20b61fcc14387390d8e0acc81b877f0ad2246c491892518fa2f34376880f020e21c4086928d031227a4562813f00d631145b98e9f0c220edc1dd85c503de07ea086c10f005a2b3c61586c710aa00ec5668a090cf22b1c842815d1a61041e01d8acd01822b0c0538a9f005a2b3c42a8c2b021e2b443f986c7206e15a453a8059069609a414382b30efe246c5e684c5124a203c49186ed18fa3a9c139895905ba0b7c50489e9027e01ac62286110f5e11447cd82b7076d016601d8acd0182029c54f802d159e043c53a8065021a215461582690fe61b1c81b8569020e31f42d582b305820b542348a4314123f7402c8ac4821b019401d8acd014e2a7c0878a75021a290c58f891b179a13241ec802d159e04643e28acb0cfa2b145e7828e82571f1413a411980762b340168acf02322822088c1691595043608880d9958e00ec566802d159e1f1409540a5958a00ec56687c5081d027e27280d907da1904a4a402d813e1d640b98ac7005a289c735803b159a029433c866b03f22822052c79f018200ec08787f4813f1e7c7108e6b007603040879055029e05cc5638c1f005a289c134879f1c4239ac052803b159a0304561810f14ea027c0868b7d073e2ac411f877f0b6a38dc3fa8919124631147cf873916a22edc37689e9089a3204276860b0542100c52184a1084e0bd20a7c79f0182029c37b409f813e053c54f41fb816a22fa04fc1fb013e010a0fdcc1f0f3e3884a878e6a813f130c0168a271cd6027c1ed41f9958a1b145ee409f814a00ec566877f02e62b1c3cf8e211cd617c404f917c82e71e7c7108e6b021e29d4060803b159a04443b7871f1486029c54f86f7163e246c5e681f902e608140fd84f8840b05cc01d8acd0f3e38840888a43021e29d406080a7153e2c7c48d8bcd0dee39ac38f876f183e227402181fb8fea13141ec863112a22a2c5b98f5f158905ce01d8acd0f3e38840888a43021e29d40608b1f12322edc735871f0c621dbc60f8b7d073e08fc2da8e0d02e507e63cf8e211cd61dbc60f802d07fa289a016ce6b01821e7c0fc802d0ded07e60fc803b159a1e7c7108e6b0e3e1c3c0958ac683f339ac60f810f14ea00ec56680a50efe246c6018b550d5e077e31a8808837b18cc6c941a380762b34087880d14e9016601d8acd0cd60164563412185be099c7f4859f100104761358ad10f8a2b2c01d8acd023a27a409082cc823b1f14565803b159a0304561810f14ea0b5c0b48a0903120a2c9d08065148656bc558811d12322d446bd818f049d05a601d868b1599055e134877305be0e6c2cf8c4f21020aaa08ac137022a0eda096c0772519002600487aa824b00ec566866b02d1043e0878acf1cd6043c56781a3158e04943c78a5d025a38820a0c7750cb904b61c591da824b043c5678e6b021e2b3c092878f14ba04b41314125821e38840878acf0f1e068c56381250be21dd40878acf14ba0fcc69383b8824b03040878acf0bea36d43c78a5d07160494087c1bd021d048e1a294d6821f290c3ef803b159a2b2c09184390346043c563412382ae00ec5668123144e068c15d877f12321f2456887911592248c37681df15620304561892d176e246c5e6879514ba0d141d78a9f19fe3d5c33e8ac51e6a15a4344814083bf1f24568879514ba077c12f41bd8182048c3e48ad103f2242452e8385068a06f20fcc1a3158e422474a41578f9230ac3e48ad102ae03045618e9103bf0d140d18ac71c921dd431894a10e42103432e41bd8f2208420d1c1a3159e1f7c01d812b1599068e3cf8e2105c2273a0b4cac50c5a31620a7c02d1cd5048e091823515961f4c7108123046a3d02091c03b159a2b1c3358679029e2b1208fc1e31931029e0168261005a2b240538e70821f00ec566801305f9029e3e2803b159a2b2c34486711516087421c402d805a) (ReplayFast.packedGroup 6 0x5e201ec5fd0079021642680848017002c117429b9cfa001214bc4e906c10a3e25d831a851309b43ce427f85ba1a6207bc53301ed09d63bb8cb484c718c45b642618a56166a12fcbe50365096e2d2829e84b309fc00242578a860602129c39d0255093e9aa80fe84932e440dc4247aaa60652122d46902cd08fe98680cc84774a640024239a7460012026c76f009908de73f800484432c5c09540c5963a03fa04ace9904260acc04a82cb05a227840628a7b044229fc099868914dd04ce00c81328443084c74c80950596031453d82b319d2088438a873a818b025416580c5046719dc537422b8abe00a2111c5630051031674c8213033a0acc74c809505960b444f08019038e05f404a82cb0445025674c82130566287c16b89db045602541198a21003203140998e87122d08d63cb8a2e846708ac50f8e990426025433b8a2d0d061a245158a310e320a6a115ce9904260694448822b0cee2882115ce990426069450f82d713b603160628b1c812b084c16582d713b6025415991a1054e0b2c10983990e61088e3358a78818b00bc06287c5146d03163d68d5504263a649498ccd0f2600a431a86c720d20312099c1a504de308409990631b81088662887611b09087e3c88194843b05cc06a867302cd05063188140802f005c1444213802e1cda05cc0170171084600b86b6841f005c10f41fd802e07f2106c0170951008e00b8022804b005c0124051802e0142105c017041d081600b8cb6837f005c0df40cb802e032a0fcc017288107d600b92ac83e3005c9d641ef802e4842020c0170081079600b8bfa83bb005c18341d1802e0c220e4c017142906e600b8ada8367005c4b241a3802e2a020cbc0170fe5065600b8af8831b005c1824181802e293a0b9c01715fd05b600b87ea82d3005c5824167802e2a5a0afc0170a89052600b8abc8257005c55540ff802e28ca06ec01713e9035600b8af0819b005c57340b1802e2c32056c4e109ca14648554089a37e1ef470c4057802e454c52781f11501013e3e2802e8073313cae08222805f00bc1108260805f005c0178e2100521e3401c871f15e62c143878671136500ee07f890c8073005c01780290f1a015c7108b05294634a40f1863511c6121c0ef80390d8a03544d9876f23b2065201cc017005e3884014878d160a2ba43db82130cd62bca017c00324e200ec070827103c618d401786ad1b96077c6508445294246641d6402f800649c401d80e123ca26cc01c854904e21e2401780890cfa02b2017c0e101be013c01740398076000c938827101c2037c01c80cd005f00bc054855d0161033601d800324e203848f29359015902c631a945920ce00dc02188ff1ced02b600b92b481132ba43c480b08077000c9388b650076000c93880cd0f1204ac044800324e200ec066878902560c941388dc901ba0dac056412b8006065a066c003025600ec9388089019904ae01d800324e2531489240cd8076000c93880cd01bb34a46e4844523310336192800324e209c406680ad800649c431a81e3015900ee001927104e200ec22184450d421a8c34d8323064249bc1b594a1064a3e7c0218399015b005c39b8003015a2c1451a8a5101ba1dfa056c0170e6e1e240568005150a28dc58f80dd92322fbc5a88b5e8077000c938803b0ac6078c5ad90d516c900ee001869f24e100e600b8555000649c40708b0503c634a45ad91e501ba4d6200fc4bb13f2007c5298ed3116602643bc8d93091a09b40b391990561007e584801f16061f7c54289f9000a0b0401c8aeb025628dc0a7891b187e052403280750d0a09ec13c86df143205bc1928c6f0f5636ec01d8c2a829f1dfc002414984e22c244fc8181076504ae01c800504d20d2c0968e7e80731f7401c81078696178201cc0050fbe2a141608a370efe246c61f803900ca3da4095403981b20eca00fc01713f214745848739003e2bac08387f3068a00e457e812b1ef21e5c014412b80ea30143d584dd0935041e25d818c803f19f4002401b8006006a00bc017003e1df409580050f1e041a095c0170ad90496001879b00350476539904913c1043e4ec9049140d005e00b81e4820f1f0c0fa4017802e163c014810f002e041a08cc46d165103c6236845f0d51005e00b802901e21f0c08740f1802e03c2088c4b9209d043e3c681f4821b3e7c2ad41078f86163c078c2530051030610582b5077a0924198824a80b3007c5344005800a2c1a01dc34d03b603c2016c16f194500a600d8c2b021e29d402c8a2703a229740148ac503c600b4567801b18561b3431682ae80530304087803b003600a43f940efa88a1aac3538d3109161e72014c03b159a043c53a8059144e00b456781a3123630fc07a80ef1516006c6158bcd01822b0c0e88a5d0d8e00a42268e9f222a2a7c3d58dbb03b600b4567801b18561b1c21e8125158d03d6165901c80531ce40778a8b01822b0c0878a7500762b3402c8a27059600b40d1891b187e248c3768925101e006c56880f3187224645db8bcd12b2028406980290d0a21d446088e1141203d408889e9020e04341be88710762045c26d8db71561044609f81eb0b0e06e2086c0c11586043c53a803b159a016451382cb0346246c61f89230dda2494407801b15a203cc4ac80a10e722a2c083810d03f6228408b410d80362b4402c8a270346)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc1c98533040e3fa46dd86bc842f02640db8267056655246dd821b000a08a43ad821700f202ac01b8793032e0cf415382aa84530acc0db80992a9236ec1a18267033a085c03c803704b604a210dd5491b76099c3b9819d042e01e401b825b2a9236ec3b983430251085e14384e507ce3fa204cc1270131067625d8339025306741e241278f8a082a04cc1a3036e099c159812702921de425d87650252072468682d301320372094c1b70ef20acc8e6801d042e0d2c1d082670251085e159845a8253085c0ce8dd9055a070409482290755049e0028793000a068c15982d904ca049c03c807701ba0b4c0e4821b05d21e440ca94ed054e3fa2093c26505b213a400281b704ce0acc14384e109ca3fa4796846b005208ac09386191b6a34fc10f41b780ae06dc15ec2bd1636068a1c6c7630eb606745fe43878f2e099218cc26506323cfc014830108ba46a218cc26509c2139430c845d045509567568e4d07da36ec922421986ea0862127c6e9023300dc6dd84e1020a1eaa056c119015a0d1414c40ad8f2604643d680ad0f621e4412a8299049e0abc3808af7002619f425a42af85b21eac13294ed0da6037c1dc848929422192127c0ad053209543c982d90f56093c15794ed0da6037c43242af8f221ec4389868915ed03e6319930a815b1e4c16c87ab04ca16d42e0822b06020abc07c9307015a0e1c60240ad85b20994180822b0232233c796831909be139428e80ad1e7e43bc14c40f985b20994a768f3501f23cb427242af85b2099418082af29da0e1e06f8298855f1e4455c82970c2602c212ac79305b209943d583010f5a1ec43c8829901be3014a7684b50cfa2bda074c58701d2237a127c79302320b6413287ad053207bca5084890772301410541198f5a065a056c7ad05320b6413281ef29420e1c1e080ad02be138408c810d1e7e0c042448028815b0b64132833f04560c0415780df021a301403d80ac84770adc1154213854e1aaa0b4c0291cca08aa015c0df1ce5005e109802b002e1e341c640b9842600ac00b87d302d100ae017802b0426093c5ef87ab04261f2411d8793042602e412782fd006e09545ef802b27860f2a127c017049e084c01587c90fc207bc0fa424f84261f24127823a85eb076c98494a105ea507219dc57d0af20cec074888e863f078439386a6857718c439083ce857316d41154245848a1a92127c79305a109161538036839f1eac062c79305b1005e0e783d70d12091415c80b90032005c15d82b3018a01f412741698fbe05a43c4823a8573005c67982b901fd00ae109831f04260f4411d802f0f221e543c9819500b22d0401583c687a300bc00b82bb046a355400b82bb04262d0401583d107b60f1c50e43db846a3e821e8c2351a850f1e06f8b64877b037c18040178302005c12281cf0d120f5a11fc2a70455073e01787df042505b61ac8650802f005c1e3823b04261e543c48a39068a294200bc181039e0f5c00b86711491005e00b81cf078e060467983bd0172084c11f95e90c5619440b6423f8302073c1eb867d047d005e0e78257078e08ec3c987910f12005c52882fd1e690f3e15b86a487971e4400b41cf842602e40c08cf30566073a1e3c02f0f92084a1dec213078e0ef411d43c78faa084a1dec7e126e90ee606f80288763286433c8af4853b0204155801317160a7469142dfa2420a62152c793000909d681b838284bb1e4c13240458c561ddc38c8c51054a09d4022825c85230b7c14843ad857e40da15cc2b901b90ea60ca87c704950e9e1938058874b006c1cfc79703290e760ca821f000a0e3e3cb801a871b1f7c0b4438b8c5e35aa1c1c79500b10cd619283350f5605a21b9c2fd06e50da6ae0836886ff0e8c090437d84260cbc15e4231853e08c21bdc2651e7e139427083eb02be0dde3178d9286e70b4401b436982ba33021b2c15d00790d861a590ef183257043294353853e1dd48e74349898606e406e820d0106251219fc2cf056a010a174c22b265e00a2164ce9d1c764a7418042ab843e0012150c533185d092e3c8800482b3068c68e81b8826f04f409b824a808f011c025935681cf1e5c571409b8ee60ba43e387c90ee6099c00d833f0e4a12e43dd90750542026c155815b059218d40b186ab060e00cc0ac80e706fd0cfe8df877304ce1f0493593310ebe3264352815d03b2110401b92e1292906d638e8a130d1e2a52026c6310e3e1a9c3b982670eca013419f926b036a058c999433f9a8a13f211ac01b067e0d24510817904690d2607f804f0d1228c2038c40500e220f4457433f809e031219bc11f2c7d0c7e3e4802e86370ca458142bd9632060415e81c8819f1ddc31980ce861f17a453d422f891208ba0abc77302ad027e41d809e84c71dd41314031806226ba185c5490b55039e2a480e681cb152407243098a921302183c549088d0c162a4844a8053159401443018ac200a217ec59900510bd62aa802881bf037c01440e181c200a2175c55700510b862a8802885b3164c01442d18b2e00a2167c5eb00510b362ed80288597175c01442c38baa00a215fc58d00510ade2228028856b179c01442af887e00a2153c44300510a7e25f802884cb12f4014422f8a720da20d6c08f0359055e136838e815714ac055409f8c06027a001c00302ad0136026834882f31dbc1324007800e) (ReplayFast.packedGroup 6 0x2b0456f873906de0dc40ce813f1b6e0bbc30740bd80ee3fa404283e70b4a0d2c13284e505d20a9c11640a3892e16e4307408580ee0d2c08e8267010a08b43bc84bb18e1021602480771fd20d2c192804d0132057c051877f0ff624645db80ab0a121e4c5368a9b15822b7c1b785b720f641b41fc83fb010902ae492880f0a121e4c8cb83b681471694132809b04361382024c11d00ee3fa42d2835d06b6041c12d83e70a5602ac05e804909ce1d7c3ee86d305020f140d581630145047603b8fe90b4a09fc1a58325009a026404f801b0f8a04e40a8825b023a0584126867d0285047651d8a770efe340c08e416182c22d349de8925101e0edc09f879b13bd058680a8ad882a301dc04f80bf8f8a02fa0a1d37914cd04e63e3809f813e01dc7f485a504fe04b404f80771fd20d2c2d2835d04ca0a9c0b4412d8f26044e12c8aea820f01dc3ee80bf9fd2169413f820a80f32a144fc807914a5027e13a80768137099415484e080f329b46658ac080933fa42d2835d06b60f9c05584ab04ca1e942378305091201240a8826080ef01e403b809f04d604b404d87c50421026e03c826b025a026c03b809f0516057402680bf0b3a1e8c0cb843d21f102fe03c826b00ee04b404d809f0f561b1c1084079813604e404d87ab29da3cd4363807902c2077404dc09b017e1f1408387c70286044c108416184ce0a0a0a1c0bf020e050c05f816102ae08b20b0c0bf020e1f1410880bf0f8e013408387c5013202c4135816082d71e5c4f88d73157105863b786331c3e05840cf8c4c82c305ac00a40bf8136058403b826b039e04b405f817f02f60b620bfc161013609ac03b81cf017e04b4a6c826502f71e4c11b416182fe058449b8dba82c3026c0bf81cf02f60b5c05f804d08760614133828b02b6058417d879324c90616135818485af073c0cb417b813605fc0e780bf009a09943d584e109ca065c3a4841f04d60a2c0bd815b0b5a43e2164c0291d3a0c020e7c59d0a560b2427084e7221e0f9c66b417f839e05fa16ac1d710b200f4072417f80f205fc169c1970dbe1eaa164c83b175505fe0bf822c8553099417482c909bd05fe2ce90370fba04a40bf8547042105fe2ce903702521f7404d807902fe02ac132823d8f2600920bfc26b02fe075c01e8d3100964fbc05842298f26089a04dc229013604e66dd86d5027108a60e7809a83f31e4c5d941cf81b208b20e4c5bb24c906762db85bb1581026e04d8f350f561b1c105409b81361f14083820a8137026c3d587dd041604a62de809e813702fc026809b021b12cc575409b817e1eac0cb86df00f20434026809b067202ca04dc09b017e1eac0cb86df03f23cb4094409b8136067425d851709be42ac3d5419d80be01e4883409b817e1eac0cb809b0dba0fc2094c22d0f260ee205fc129032d026e25d84e509be01e428b82a8809b068c05f824b01360c941a58fe90f4e09fc3d28059039e096c1f3814903e208a400d87c50ee61f1c0dc820f009a17e40ce80d501ba04fc0b981b303923b1c11e88970c1e2f1c24a84ed07ee4caa114c34b03e907c603b81f0839f049c0fa409b849608a404d859d0f8e14aca76800504ba1d5a04dc0bf0496073c3b9810705a611d42fc4047808e026a169c2670f8a53b403c8283850e0b7410841cf849600140cb86c7039d08a605f824b050608a42ce87c70f5653b479a80050da601e412e8e42845305cc0b3839304ce065c08382d308ea08a2169c7ab29da42ac03c81fc85071f1436381cf0009092e1d4824a84ff3fa41a5883b0dc20fb431782f109c9055e0ab839b1c1d09d61a5822c833b0b740ce424b874a065c0ca87c50495043685581fc817f04343e38005017e097455940bf873a04343e380050b3a02fc0ee835b06ba097405541dd84d653b403c818585160a1c0bd81dc817f0e7408687c7000a167405f818500f253b41a58fe90f26099410dc2a705d106163e380050b3a1e4c1328baf09ca1864796822a821b061405f810d04360e44108422996ba19cc06a421b84160d0c108410d830a0e740cb81b9034604342b484750302006c06e8bd71a1217e2086c185073a065c08681b7803606263cd8058813b3f3c43d809c821b0d2c81b94ed0da6043403c81dd02f64b1a0c2c7c5000a0e7436380c504e9050e25d87710f8a473c05840bf820e001405f821e820f180c3e3809f0c5e041c03c8c05292a1eac1f682f082531b5c3019495013e18bc3d58033006a0a0c73d4099856606dc04c821b028606243b981290132086c0a181b7030a096c00e827e8313062411442ada3ca42ba0c4c0990436050c0c28189006606dc48082a98dbe065a114c0990436142416b87fa843706dc61a817b030a169403b81f101320e8c0594217950a0b5450c41f187ce0aa20c4c185036e16740c480770a5e2acc273826507ce1f1c19581a18f2607c20c4c7dd030a00d40198099036e0acc0a1819d015606840c4820a834306140198035056606dc04c8143033a02ac10d87dd003a085c0e381a12145086e3ee8099036e099c1598393050a050c0c4955505ae27cc33e89ec830b02640db826705663fa41c98287050a01e401b81850285085e00e81ca813306dc0d18217013106763ad819c842f0dfc06e82d3039255640c495f70c5e01e473c8fe88133068c0db8099042e072416980dd186a)) (q (ReplayFast.packedGroup 6 0x1e4455c8a4b27ee13b465483810f6202b402d847b007e242a03dc03d005201246aa402985b2065c36380290f5501e601e8fd8805300a488a402185b201242da830101be0b4c1a6911507ce008200fc01f04ca01e412e822680f300f400f84bb1eee1d7c0248079146e0014542819715362b04406891901fe2edc0f186c7190226aa03cc25d003f02dc3c98079003e01ec365822c80f7007c1c18049003e0b6405c822d05321cc436387ab1896002200fc079009200f43cf807b017a28dc11c801f032e02fc57e86c7010e1de45c9408795fa001456f8a9b150a04fc3fc89230dda028c48c8b51123630fc0cb8aeb12d2294c07a809f15ea109c0e480a7010e075205fc79700f502f63c9807b80f602de086800480f700f403c804905b201ec167833f017a02dc10f40bd85b207840cb82ad0d8e0a9c89040b78f222a4c3418ae2816718347a280e880f70634180822b0a3a3cfc79681fc80f301e403d82270f2601ee03c822d05b201e4025803d00921b1c3d583251b5e041c1af8d39040e0fc427284df00ca057c06380c90396242494d8059143a025444d4079809600f4024807905b236ec03d80c5146e00145428adf15362b044068919176e41f44638af480f701e416c8bb3018a01e6025803d009201e436387ab222a00a41528029012a1dfc48c8bb700f62b7c54d8ac120fa2bd404fc70d03bd01ee3c98029854e00a4015c02b01c2479203cc2ab021a1e4c024803d012a1dfc48c804d05a601ec27084e502be3cb4164822b0236038427d8db500f2337c42f4079a3de01e4065407b807a0134169911500961b7c024807b1e5a0b2411580e107c6010c6da848d012a1dfc48c8079016501ee02f84df0192031c04a877f123202cc6f687550e9e11bc7d78079a486067c2d6405f82be3cfc16484de809b037c16484e509be01d40af404b832e00f63e387dd007a012c3bc804d0a2e12ec596826f079a132c021805f034e02dc1cb807b00f208b203dc0e30821013602584bb007a1de46cf8049009608f404f404b807a167402480bd0a5609bc025875f0eb601341f584e7280e01ec07b83672abe00dc89184ab02b6342c05b822f233101ee05e852b0b3a01341f584e70102012c3ad803d04de01240e88f3f00f60f1408281631e6a0c84116404d8096099402682a4815f0b9c099404d80960134132404b807a02f4024804b03ea02f401e8bab0092012c14c92788097167429584df07ce2ebc5d5826f222a02fc025807502a2093c05782d5094a0b2c11586291ec6030c21a40bf89be0f9c0b08f3f02a102f605f800504ba012405f8005007a0e0c002859d01f206143c980bc81f3059c06680f9033b19b406a419582fe44520a1c45d222902fe05f8265041600f40a1826505ee068205fc0bf007a082c0ca862d24c60c6a05fc0bf0531065611680bf8416167405f81858a5e080205fc03d041602fc02481a1017902fe315930a817b167405e8f350f5602fc0bec0df180902be3d580af0511050e14c8226820f041407d84e51e5a00a207fc38715f900f63e387dd007901e62ce83b300ea096c01b84bb0a5e012c5a0863503b21aac3538bad060e0b0c3098301269e499a01ec0ff007a001412e8005020e01e4297859d00960e0a07fc2ab007b041c03c803d004a2eac00983eb01ee3014028c75f00a1012e1508363224100f603c8107009600f42ce879304ca2a24150807516820b7a025c25d175500f603c852f0b3a03fc12e8049020e01e429780b90b3a2a2415084df00ea445412787ab041207fc138877f007a34c416a891900962f0c9f78e3b0572308a083c7dd028601e4002821f070614bc2ce81070309050e093859d00f214bc0a1820b05321b34100912302fa06d20c6c2651f2608aa0c2c59d05da53b45a091150f2605fe15380a8828701e4297859d0416041c57e83870401041e12e820081ff1e4c04d40798fba041c02480b900f2068c0c0800501fe050c0a440ff81fe03742958639110630fc3c88793032a09945d7806502c20e9c13c4079820e01242ce8079013e0a5c0264151a22a09c41278fe50f5501e6083815100f205ee00983eb02d318b4366805080f3054408993bd12321e4c03c41619e7e074a03ccb5102a2041c295859d009209945d78f3f00520c0415b82cd008601e405e8d0e82a3041c295804903f2167413284df175e04e679f82c8820f1f7408381390009050e3c9809e827301242ce87930f2206541058f35017a0e0a083c1070f26049e31f8a9a820f012405c859d013e1dfc48c8b51020e049c09c8f34824f012405c809f0efe24645a88127027302f403c4127820e012405c809f0efe24645a8859d29da049c03cc29900f1049e13283b901be3cb48d48300820f012408380bd04590476132810501f60b24272410784160124132801d031a16743d583190dc602fc79f8c6109ca1864320822b0892012c5ff81cb036902fe1328301059246a205ec59d0632445204fc2650b3a017c1618f3f060101de51789f114962bf404593f729c5012603b8fe90b4a09fc02481f1024e027a055cfdf003502663cd8a54809b1e4c93c404980ee047402487c51fd2169413f804d010b084444680b0809b01dc05f804980ee0d2c3fd80bd009201dc7f4808504b61054226834b064a013404c877f1232248c0558bb70dda14243c9819714da) (ReplayFast.packedGroup 6 0x9401e8009155e0afc0658013180a1e9451b800101be053408580651d8101de03b92290ce249d203bc793004a00f430080090f3e0afc00980cb180a1e9407580df0f2235544b08aa715724fdc3bf891b123224945e68c3f16a2203c0f68077029a042c03284c70992115410140cb80a223247564013857e09a41a58013075a306467b86e1184a119c224822281930a7c161850a818f102c84a40c58162102c0a04075877633941db4025804a01d405140359682021c01a949481870a9c237407581861e4c03a80b081870aac93c9275017b19f490e40b7a1de0d840ae92d8814f0bcc313403d807a029c05e80b70009029e05e8167019a067405e8005007a028c3c980758c620afc03a80a7059a0b2c5d1808700860d3c06f8d0e817b02f40934091907e045c1ba8090817f0b046bd40a78e461c8405382cd008502f601e820b016f01ac0514075857e18c403a80a78e461c8402180e104460a9c34d912081471e54311408f8ba2023c7db40879682091203acba31a520a9c88a83c7006d01ae3c9805d8d9a0654028400d801a38bc01dc03b0e11014615f87aa8097037c883403d855600f409340498d122a6a01ed27500531a24a63401f84da0afc60287a501be0c748cc82cb1a8a088a009c17d075900260098009003e1f14014817b074900a6004801f00261f1401481b70d9a087438f81de805300241d28013801200141c1803d00120014009879304ca00a2009c2ab0013007c02580090092004c3e2830e80930024024823314f501260258009003e012438f8813024a2952024c00914fa0e3c02540098096007c00483eb00261f140b480488013012c09280091326012c027800917ee006a024c22d0013012c00f87c500ba0fac00981690011005613691f30561002600f805d00260fac02587c5002a014400a805d01b2007c1f58049009608d404a8008802b01ac00f804b0f8a017404080130092006c01e80950f461e9414b877f1232248c5a88bb71872021c3ad876303ee16dc836907b010609f40518075014e00549c98675021d029e1f5853306cd021e1f5801b1e361394299806502ae05ac00a406b803e012c3e2805d002600f4124405d803e01240258235012a01ac3668813097201748918b0b00a901ae025801b010e01ac02587c5194901ae025876f003e1f1430d84bb060606d202ec62d00ba36ec5d187b31a5d017631686cd0f563f0488a404b80962a1445c804b00d62a12025c01f00961b5c38d80bd045202f405b801f009202543bf891b00ba30fc5368c9b02de3e3c116405d809200f405380bd05b2007c02586d70f5602fc02e82cf056a52c4116405d9b5e0994180822b01f6017401b8f910a2a081c3ac8b88817f02543bf8919176e01a43ca9338817b007c02586d70e36029c95d806b8f2602dc00f804b0dae012404a82d904ca01aa05bc0b700921cc205bc049146e1e4c01e804904ca00a46aa40a78092025400f804b1ea205bc05b80bd014e193c50040bd803e1b5c120911501b21eaa05bc01f0096012451b8793014f1b5c7a882410c56004c16c82650f560c54103811d01f6046421e870d060213ec0dd404186de3eca00fc01f014e01040db40b3809e02c2053c041003e006c05380ad8f362982053c041003e013c00d867d17ed010605380410eb61d7c00f87c5015a02c203acad914fe2bbc526807520d902b638f94a31a523d0c93e40a7803e006c1cf80410eb61d7c00f87c50036012401e809503ee1dfc48c8bb7013641ec1fb80b1165e0842051c01b07360ac40b18e0f06460d3c32380e48137006c3cb8ad6810f1e5c5494075884e06b2020c01f0f8a01040588075074901ee306860b0932127409b4041803e1f14058801f00361e5c020807526f5010600f801b0f8a1e5c57b80750161005e11a801b0566005c16380411ab901d63b78d2e804304f42b88bb4803f007c010807514da2bac03d879b04c901ee0248239146e29b45428327029e246c61f827900ca01ec28c84e10f360b6203dc049047228dc5368a85064e00f40a7891b187e09e4032800501ea249440789230dda065c39c92a103622b7c560879b1dd60c9c4b484c30f3e0b64270853313f204fc7a6832d016608541b785bf071101d601083830f26007c03a851900420b6404d82990f2a094403cca610cd6298a03ac793009200f404a877f124a203c49186ed12322edc48d8c3f0042007c261879f05b208b4034873117620a647ec87950d8e296c52a8a610f5613c407980f5064a020c0598bef04f204c409f8bb900ca10944ef40698f2a4e92010c02104ca01d40348aea80eb0974010c079000a00842e192648043012403c823915d6053c492880f12461bb461c891b187e007c01080698f2e096457e40219582001401e8adf150a25a40248a3709861e7c16c802100ea27e409f806914a609b4051836b20ae029c70e4069827e022c07a8069016501e601e80790f2600a203cc21f0f26007c01e804905b200a403a80790a323e0c09c84e080f300f400f82d900ea00a4024809509861e7c010877f1236248c4928c3f18721bb4407807b00f2251c043826d01460dac3c8923d0e7603cc49c80a7866202ca03ac5330542138488a807505a5028e16c8049014644541a783e7054232c2051c2d905a6037c18e4087809200f404a877f12322edc5a88bc30e76))) (q (q (ReplayFast.packedGroup 6 0x11402d8045002a29e43358a7a802b011400a93e506f2020a00ac00106260034035802b008a005404a86950e72022c0398075010719ac5234075801a01ac363877f124a203c48c8bb716a22f0c34a873900762dc414a8427010600fe2e285c701da00fc422887500ea04fc302806118f901ce3bf8925101e24645db8b511786246c61f8bcd007a2b845248a2d1d3e00ec14982951eae07b405a8ab71082219c342829f00e6023c1c08198811f16d42e3830100c235da045c04500122a8c3358aa481071ec437881de80f344545b240458002005404a877f12322edc5a88bc300d6003402288730d2a1ce47ec87951472298401d868314b6094452b4045801a01ac363809e802b01ac0068045002a016e3ca8078808b1b1c015834b206e330417e82d1290d0056035800d0d8e1c34318900d0d4e0a9ca4a82fd03b2021a006c00d055500462bc8452801b003468b8797001b08b402d800d008a016c000801115ae00245538a7d15fa2584035800d0dae2ae400a85c115da022c04a8a2f0efe31dc863891b1232248c4928403187e2f0c5db86ed101e1c1c0618083016e2842045d0370ad20b44622829113e1016e1168011000201ac39c8afd15ae4fdc525824714fa2c7c48c8bc316a22edc01d8ab9001a016c57680830cf2284202dc271046100ee2e0808f0f6231dc23e8e2f00b600ea00ac6d7002a3d42008c00d002201143c88011014e2bd4035808b0019030eae88f9d022902de0b881a8814f01ac00686d71ea20054116407785a21eaa022c29f0ef2367a00ac62b0eee06ac188815d19ba0bec0228dbd0029004603b800d00d61e440088af50117040c041c6d7071500465428a53163e246c61f8bcd00d6003436b8f511d5a05bc1ec8011146e54945f34011898a0044116407f8efe0df49de407780124b92029c77523890036155806b001a2a14575805305362c7c0414053801a2bf43cb800d15d6014c1464073924630e448d8c3f179a1a0c0f54053801a01cc51b800100122abc5428adf124630e448d8c3f179a2bac4b4806b00a60a7c341868500ed014e0068073146e000404a8009155e2a1456f89230dda014c85f8c3912322edc48d8c3f179a2bac57e896900d62b0474f87991f6e31dc53682370d061a146c78a9b03d6294c1a0808d123630fc07a80a1016a0fdc48c8095124a203c5db8b5100d608941ff827102ca024470d90c3076a063c1928a870b5a0d943a7820480e70034575828d00120034029822d12322edc0358353158201fc9b88073046d020e5298d8f0519014e0068aeb00a60a32039c26906960bcc946916b050a01cc16894e480a7003403580531b1e08da03fc77715d602dc3418399072e2a6c38c849280a700240068aaf00022b7c5758a8500d6014c14f83531aaa1a144918c39123630fc5e689690d0601de54d81eb00fe27e2029c00d150a294c1608009155e000456f8aeb12362f3474f8925101e24645db8b51187e25a456083410b7e01dc0298f5701ea028405a81170432386c1dd860501a101de0068a8514a60b040008adf15d61a0c11b8a9b036201dc05389f880ef248c61c891916a204fc0458350801b1e4c061873b243a01dc00680830efe0acc04a8267019d020e03b800d0f2a020c14f8791037a2992041c077000224645db806b0f222ae411695ad09da020c1fb8685142206941ca8926801b01ac006829f01921a0c58f93bd00fe28f2064c00d12322f0c5a88791048e4fdc52587b10de24064341818f23862a4a006c64d00d61ce4006877f0f22091a006c91917862d445db87911572091c9fb8a4b09da1ec423d800c816f09b41a580b680ef1e4c03b80c3a43a1e443358aec80ef487403b829f0b6a01ac000800906a602543bf891912462d4461c879501861e449fb8a4b052a1a0c0418a9300fe0832061c1bd01863c042ac40c3841a020cab4407780ee028e2e0930680ef00047ec406b8002065a02ec2d1047d015e36686a70d4a05749578ca2807b097c4a54025963e095a00fd0bf014215e47a940018fba0002009c5771ea9000603b80130002009401e801f00ae017405183b080bb0094b0a801e80af18b4366851f1f4e102c3ba819b0e423e3c06483e9060e3d6a00fc22d00270004012803d003e1b34316801301b24d3c02b811124de364c08f873480af01747248051869e03946e4401f804a000400f81f9053e0dda00fc01f063649d402b801f807a0004012819b07d209c488a840b0c561dd418688ba8003000400280a300020014012806b055600060008025007a00240658b03003e0ca40618050803f08b40658b030002009401e801f00260ca200fcbb31606007c19440cb8196028a061c62d0d9a1ddc7568f8f07d23d6c7a1830680a30afc36680c300a218b47568f8f062a3d6c080826f1af20bac66e841f0bca18a2065c02500d6028c3c9803d004a000493a801f00af1e4449a401f803e032a000c025000202e402b832f057900060008077800a01dc05140c389560fa40614077800a009403582aa80030094000807701c22a14529877f123630fc071ca6d2c2e3e3c2f68a3681c3028c03bc001002601dc18d40d98c5a1b345d186a71b7224c44648f3480ef000403580248027009431686cd007a3ab47c783e9222a09c40ae80ee80031cec116807716060ca403b877f123630fc5e68afd0f2e) (ReplayFast.packedGroup 6 0x220c46888e90016068c000801b001204ac2b58499038a001c00182350d9a0cd41988325002618040d98637002e3c5c466887f0f42008c22681af0615005e00581a30002006c004812b0ad6001c3668003046a004c31b8017006715ac24c81c50c0206cc0a4820f18ae41b480f8c49003e01ec048849d084e0a4c05a819111fa1a42016c0070002000c11a800b034600ac366833500360024095803f0ad618045e684c507b2001c31686cd0002006c004893118222eb422f927d215a0c2a015c00b0495008e05a80d3043205944318293032205da005c0010f8a000c0008095007e1dfc48d8bcd0036008c2b584c507b2002c003816907a619c46ee4025800e328c3668001073639240a180a8804700240058220802f1dc419b8bd0801700043e2800a802321040b280931f95002e000801b000602543bf891b179a002c003803f0ad613141ec80170f2e004200bc0070c560004366871f226a328a008c77f12362f3449186ed22ce24645db864d0c6e2bdc18b801115721a2c3448a11039a2a4a005c0090002002c0118015800e18ac00080090e3e3e9c02b400b8002000c0048015154202543bf8919176e001c315876f00362a742db84ed07ee197438f8024800f00043e280b10002006c00381a30006193400580170311002e0008015000e002400182350f8a006c0dc812b0ad6068c0b9800b10922344474802b23120524107901f200e059c01680dc805705cc326801b037204ac2b580cd034606fc108867f005607940e68e0701ba0d242da8158805706e42b58181002612640e281b30292083c67f8c4920da13b406e8495093a02341fb801908620f6426288c3119a213c43f802b017602844568851080a1e6c1ea80d70a95004e03783331e05002e00d81b90ad603340d18bcd002646cc35c8f17098a03740b3800b005b02bc108400b819a30fc0c0802b0015008e012801a800f000c00a80010012008c02780b1012a013c01995550efe246c5e6801b1fbe08d438f864d12461bb448c8bb7009e001c5728011005a2ad2008c56b093213142db907b203e42c40088108800f1dfc7ef891b179a15ac2629167187e15cc1ef80f5000d00b606281be805705d41988be680430f640164003800600040db803b004202cc00040218006000400d8035004200ac0c440358006000400d8035031200ee000834b00421b3401cc0550972077a01ac003000203340278173006a19a406a403580060004010801b006a0622010c0030495003655286791409000e000801b00120034010877304ce000c3668ba9008e0c22001c00d004208b400080090696000c01c4021801a585c010800d007608b4000801b069609a40528b1300ca459a01dc0010f8e026a012c797154d00860048aa7071e0002006c001009e0034000801b008a02b402280150002008c139801b001200ec02980990002006c010879b14710086000801b009e3f7c012891916a2008405880010d06013c38f867d14ce2a5405f818f018d008601289230dda246c48c8bb70cd62f3426283df098e1a0c5fb84990042334452d4021a09241ec8368021011a01c201dc045002a000400d80090076014e30f801a808b0004011804f008a00ac05840458002008c0278035016100fe00a80ab000100d600082690036002401a403b8ad63f7a015c34b04d201543b880891cc2010c5ae802b16820cda01ac30916b900ce027825280570d2c131815b05fe2d92011c0010f8a000400d80e70002006c33e83d2802b1f1c000400d810a07a2000c015054a00ac0008095002a01ac00686c700121dfc48d8bcd00462abc56f856b098a0f646d5811280570054152802b001a01ac0118033042e31ac6749264806700540048023155e000456f856b00d60034363877f12362f3426283d921b600540118227001200040118015155e2b7c8b380650056099c1a5828705ba39fa015c015054a00ac05c800d0066005403580010012008c5578adf0efe15ac48d8bcd098a0f647af402b80560052019c015025a0032015c79b002a0a9400a8a01002a01ac00686c7000200241a5903704d215a40118a85155e294c1608c7d00ca416c0ae8321110203f4078830a80471e4c00ac00d00d6000400a80452c2e00ac484802300b100ae363838a80470024035800d002a00ac02296170002025413780350efe249440789230dda24645db8bc3123630fc5e686c714da295452f8a1d274a296c01180c314c61c1c0194035853e1de45d4403394b23d5c531894f14b6004417281651f1e02d40b78c74805700ac0fa800d002a00acb0b8033285e003400a802b2c2e00cc3ca8a5301c62e1403f403380020254439800d0d2a01ac39c800914da28e44a78a5514b2297c50e8b1f123624644918925179a30fc5e18b51176e1bb440781ed1dd2406414a803b031e296c0198a630cf2109c01a87b129321c1420a8011035207ec4504035963e2494407803e80671c340294015802a00141c1802b80d60034363817f001a01ac0158078802b0034089801500d60034022879505450056035800d002a01140008033012a4d74011c0450e1a016c1378d79053e4e9449f8022806701ac0068015008a4d74363870d0c62101c35282eb05c25254019805d0ebe00d202dc6c70e1a18c467486a512120a9c20382e129290116363802b02fe01e200ac00d0226)) (q (ReplayFast.packedGroup 6 0x1f241554007800600043e480050f2600441c1400380021f240018b030ace001c00480031d5d0026005800900062c0c00085a90651002e0018b030ace000c58183290002003417c80090016006403e400b8016475c004400d80062c0c2b38003146e27e43fc891b187e2f3452980091606002c5578ea902de0ca44fc8a37155e01b45ea83d90d69002e0018009160602040244009a4f2000e000801b0016000c1aa800902421b843c980768013002c0008003001e006c00481b48007006c3c9800324ea004c9af4003801a1e4c00d8003002e007c001800d0f26006c00a80170459005600086cd002a0dcc3d394e8802b000436685a90c5a3cd400a8bdf06ae0d641df82a7010e4f5c9a78db5071a08ea006c00d24ea007400687912a810076006928b0f26002c000801b003a57a41b9801905f2003405c8003068a07bc602877f0296037c48d810b187e01943c88a2f04f605bc0e581c70786383a00ec029001b1e4c00d801326be006c3c98013001a002c001801d003d004e366800100260dcc1688030803b18b400094992bd20072006c00b00361e4c13282d91e661e4c00d800d0006002c94582d904ca07bc1008c050a3a0132006c2d900023cd45ef83ed054e3042005c00d0016006c0018793002e4d7a006c00b00360004006818305b50036001800b003600343c9928b002f000444f826d005a037c60281ef03ae0dca006c003001a002c00d87930056005c00fc9090a7d005e316800105c6005c7c78187003b0dcc01a40178d9a18b400e80171e6a0dcc16883ef2a69005e0008bdf0792084c15381631eb6070200ac00105c63cd41df8144801b006c01b800b0036000c3c9829905b200041bd889e8017003493a800b001a000c52689f3058a1dfc48c8bb71d6a2d4448d8c3f179a2aa400d801514620024509879300460d4c533819315dd00560368d671d520c9401d400b801a49d4005935e801b006c0018033001a00543c9822d00020d5400b826907820c74ae080df280630141b981ee802b0004006835500363cd43c9837303163e3a006c00300660054740877f12461bb448c8b511786246c61f8909004a009c00f80a3004e000c01980151d021dfc48d8c3f12322f0c5a889230dda2424012801f0b6a1e4c00d829f007a4f0401c85690f4600340108e810efe246c61f8bcd2a9600fc0368c7f1d5100fe6ce89ee803f1e4400f8aa6807b1e4c012801b046209c41164025802a00cc00189090002006c36687931d021dfc48d8c3f007a0dcc1688031179a0094338935c806318b417a82b7006100f679a8013064a018a012c909004a018c96e8a1d13be0c9468d806d00773cd40b785692166328a012c01305fa0092019c01b006600de301800106aa04a43d54033803600cc14e80370066000c0af879304ca0b6402f84e0806f005400d879305b20a5c0da40338036051c000401580360054004c26b001100560018033002a00ec7ec80a3006d00ee00a8003006602e400d80810efe2464945924300360204001800104aa0a3c3718c05206a1e4c0264015800600cc05c877f002a246201ac16d1e6900ce0198027006a00dc2da8793003608b414f80390f460e2a01cc001068a012c180403781721dfc49186ed12322d445e1891b187e00e40004035806a006c0e18ba0806b009c01980b9000200d43bf891b1232248c61f8bc316a21bb401b85bb00734a2c3ca801f02a500de01a80b9003600cc1188037030e0dcc01c8271199900e6001801b0efe00dc0b7829f123630fc3ba862b04ee09ec19280650f563014370809d041a0b3c2e9928b1ec60ee201bc29f0c5619145ea86e3180a0dcc16480df251500d63ba801b006612ec5e8928a8067006c019803502de061c05c877f123630fc00d8277064a3cd43c98372806b3e3c00d40338f2a1e4c0088a1c805b00041c2902e8057048c000402780063f62010c02113f500965a080010c6207bc15d82d105ea00da00dc01b0421008e000834504d2004c17e82d1006e076c7198cc1078236fa010c6791459006e00d9275003602f200fc03d017200041d7879f0f22292c4f88a2f0702422c68d813b03e60cec09a401b80361e54947401b8f26004200bc00106aa09a4472836912a500563c9801100d22edc09740118022004e0008345078e53b2008c001068a0bf41688b4129d200da005c001068a1e4c16c8265055e0ef4a76400980020d5489e4007a9d60002001c7e1000300043e2800b0002006c001802b0312000400386cd00720e6c13687731752009400d800900a2056c83a83088007002c0b980010036002409581a30366000c11a8181017200fc2b5802b00220164193836d1e0600847788883112a23a46648eeb00820ed424c8155022e090c421801f0b6e0182008c02b000e18b43668001000608d400d8009001604ac0c081a3017200fc2b5801302e606cc18f80231e0601b403380dd0042220c44a88d111d2071424c8011004e079c12180c1076a04c41b58375002e1dc400a91bf22fa1f040218097068e087406d8650802f006c2b581b30292407c624816702f2181c06a40118016068c000801b001204ac2b58499038a000c11a80130366001c31b803309d2004405a844d222a005a010c0010012002c09581a3000e000c11a8bcd187e13140108be6804700ac01f80030172002c0c08173005a) (ReplayFast.packedGroup 1 0xbc00087c9000e000c000800500161f7c3c98008800f001c00087df0421002e155800380021f7c00140098006004c0fa400780021f7c0018001000e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h81 h122 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3323,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1095 70),Z4035,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,Z2435⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3572,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1307,Z4099,Z1307,Z1307⟩,(R u71 Z1991 71),(R u52 Z2660 52)⟩,⟨⟨(R u70 Z673 70),Z3801,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1422,Z4163,Z1422,Z1422⟩,Z2207,Z2817⟩,⟨⟨(R u81 Z878 81),Z3963,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1552,Z2345,(R u128 Z3084 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1130 7),Z4051,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1829,(R u128 Z2477 128)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3627,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,⟨Z1354,Z4115,Z1354,Z1354⟩,Z2034,Z2738⟩,⟨⟨(R u71 Z721 71),Z3862,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2255,Z2844⟩,⟨⟨Z929,Z3987,Z929,Z929⟩,Z1578,Z2369,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3424,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1174,Z4067,Z1174,Z1174⟩,Z1881,Z2586⟩,⟨⟨Z563,Z3696,Z563,Z563⟩,⟨Z1382,Z4131,Z1382,Z1382⟩,(R (R Z2112 u73 73) u97 97),Z2771⟩,⟨⟨Z760,Z3885,Z760,Z760⟩,Z1509,Z2271,(R u52 Z2871 52)⟩,⟨⟨Z998,Z4003,Z998,Z998⟩,(R u128 Z1620 128),Z2388,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3491,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1213,Z4083,Z1213,Z1213⟩,(R u70 Z1941 70),(R Z2643 u116 116)⟩,⟨⟨Z622,Z3749,Z622,Z622⟩,⟨Z1405,Z4147,Z1405,Z1405⟩,(R Z2166 u122 122),Z2796⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z3929,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1529,(R Z2325 u125 125),(R u121 Z2943 121)⟩,⟨⟨Z1045,Z4019,Z1045,Z1045⟩,Z1707,Z2415,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1102 70),Z4039,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2450⟩,⟨⟨Z481,Z3578,Z481,Z481⟩,⟨(R Z1319 u122 122),Z4103,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1999 71),(R u52 Z2664 52)⟩,⟨⟨(R u70 Z679 70),Z3823,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1427,Z4167,Z1427,Z1427⟩,Z2216,Z2829⟩,⟨⟨Z886,Z3971,Z886,Z886⟩,Z1563,Z2356,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3382,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1144 71),Z4055,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1838,Z2483⟩,⟨⟨Z528,Z3641,Z528,Z528⟩,⟨Z1370,Z4119,Z1370,Z1370⟩,Z2045,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3867,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,Z2259,Z2849⟩,⟨⟨(R u81 Z937 81),Z3991,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1583,Z2376,Z3204⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3433,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1190,Z4071,Z1190,Z1190⟩,(R (R Z1901 u69 69) u97 97),(R Z2592 u122 122)⟩,⟨⟨Z569,Z3712,Z569,Z569⟩,⟨Z1387,Z4135,Z1387,Z1387⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2782⟩,⟨⟨Z772,Z3905,Z772,Z772⟩,Z1513,Z2276,(R u128 Z2887 128)⟩,⟨⟨(R Z1002 u116 116),Z4007,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u128 Z1628 128),Z2393,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z433,Z3501,Z433,Z433⟩,⟨(R u121 Z1249 121),Z4087,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1949 70),(R u52 Z2648 52)⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3759,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,⟨Z1410,Z4151,Z1410,Z1410⟩,Z2170,Z2802⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z3937,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1533,Z2329,(R u121 Z3027 121)⟩,⟨⟨(R u6 Z1060 6),Z4023,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1731,Z2420,(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1113 7),Z4043,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1795 u67 67) u97 97),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z495,Z3613,Z495,Z495⟩,⟨Z1339,Z4107,Z1339,Z1339⟩,(R u71 Z2004 71),(R u52 Z2671 52)⟩,⟨⟨(R u7 Z695 7),Z3830,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,Z2220,Z2835⟩,⟨⟨Z903,Z3979,Z903,Z903⟩,Z1567,Z2360,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1152 71),Z4059,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1848 u116 116),(R u121 Z2525 121)⟩,⟨⟨(R Z553 u44 44),Z3652,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1374,Z4123,Z1374,Z1374⟩,Z2054,Z2754⟩,⟨⟨Z739,Z3875,Z739,Z739⟩,Z1492,Z2263,Z2855⟩,⟨⟨Z951,Z3995,Z951,Z951⟩,Z1590,Z2380,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3441,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1196,Z4075,Z1196,Z1196⟩,(R u6 Z1918 6),(R u52 Z2604 52)⟩,⟨⟨Z577,Z3718,Z577,Z577⟩,⟨Z1391,Z4139,Z1391,Z1391⟩,Z2147,Z2786⟩,⟨⟨Z786,Z3913,Z786,Z786⟩,Z1518,Z2307,(R u128 Z2899 128)⟩,⟨⟨(R u81 Z1031 81),Z4011,(R u81 Z1031 81),(R u81 Z1031 81)⟩,(R u1 Z1644 1),Z2401,(R u128 Z3298 128)⟩⟩,⟨⟨⟨Z442,Z3519,Z442,Z442⟩,⟨(R u121 (R u81 Z1260 81) 121),Z4091,(R u121 (R u81 Z1260 81) 121),(R u121 (R u81 Z1260 81) 121)⟩,Z1958,(R u52 Z2652 52)⟩,⟨⟨(R u6 Z650 6),Z3763,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1414,Z4155,Z1414,Z1414⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2806⟩,⟨⟨Z856,Z3947,Z856,Z856⟩,Z1537,Z2333,(R u121 Z3037 121)⟩,⟨⟨(R u6 Z1073 6),Z4027,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1742 u66 66) u97 97),Z2425,(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3357,Z187,Z187⟩,⟨(R u7 Z1122 7),Z4047,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u52 Z1811 52),(R u128 Z2467 128)⟩,⟨⟨Z510,Z3617,Z510,Z510⟩,⟨(R Z1347 u59 59),Z4111,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2019,(R Z2723 u49 49)⟩,⟨⟨(R u7 Z706 7),Z3858,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2251,Z2839⟩,⟨⟨(R Z921 u17 17),Z3983,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1572,Z2365,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3415,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1158,Z4063,Z1158,Z1158⟩,Z1852,(R u52 Z2557 52)⟩,⟨⟨Z557,Z3663,Z557,Z557⟩,⟨Z1378,Z4127,Z1378,Z1378⟩,Z2062,Z2764⟩,⟨⟨Z751,Z3880,Z751,Z751⟩,Z1497,Z2267,Z2859⟩,⟨⟨Z978,Z3999,Z978,Z978⟩,(R Z1611 u64 64),Z2384,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3470,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1204,Z4079,Z1204,Z1204⟩,Z1926,Z2633⟩,⟨⟨(R Z602 u5 5),Z3724,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1395,Z4143,Z1395,Z1395⟩,Z2156,Z2791⟩,⟨⟨Z791,Z3921,Z791,Z791⟩,Z1523,Z2315,(R u121 Z2936 121)⟩,⟨⟨(R u81 Z1037 81),Z4015,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1693,Z2411,(R u128 Z3302 128)⟩⟩,⟨⟨⟨Z466,Z3564,Z466,Z466⟩,⟨(R (R Z1292 u25 25) u58 58),Z4095,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u7 Z1976 7),(R u52 Z2656 52)⟩,⟨⟨(R u70 Z664 70),Z3787,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1418,Z4159,Z1418,Z1418⟩,Z2198,Z2811⟩,⟨⟨(R u81 Z872 81),Z3955,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1541,Z2340,(R u121 Z3041 121)⟩,⟨⟨(R u70 Z1086 70),Z4031,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1748,Z2431,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3327,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u70 Z1097 70),Z4036,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1763,Z2437⟩,⟨⟨Z474,Z3574,Z474,Z474⟩,⟨Z1312,Z4100,Z1312,Z1312⟩,(R u71 Z1993 71),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z674 70),Z3803,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1423,Z4164,Z1423,Z1423⟩,Z2209,Z2819⟩,⟨⟨(R u81 Z880 81),Z3965,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1553,Z2346,(R u128 Z3085 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1132,Z4052,Z1132,Z1132⟩,Z1832,(R u128 Z2478 128)⟩,⟨⟨(R Z525 u67 67),Z3632,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1359,Z4116,Z1359,Z1359⟩,Z2038,Z2742⟩,⟨⟨(R u71 Z723 71),Z3863,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2256,Z2845⟩,⟨⟨Z931,Z3988,Z931,Z931⟩,Z1579,Z2371,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3425,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1178,Z4068,Z1178,Z1178⟩,Z1886,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z564,Z3707,Z564,Z564⟩,⟨Z1384,Z4132,Z1384,Z1384⟩,Z2117,Z2776⟩,⟨⟨Z761,Z3886,Z761,Z761⟩,Z1510,Z2272,(R u52 Z2872 52)⟩,⟨⟨(R Z999 u116 116),Z4004,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u128 Z1622 128),Z2389,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3495,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1214,Z4084,Z1214,Z1214⟩,(R u70 Z1944 70),(R Z2644 u116 116)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3756,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨Z1406,Z4148,Z1406,Z1406⟩,(R Z2167 u122 122),Z2797⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z3931,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1530,(R Z2326 u125 125),(R u121 Z2944 121)⟩,⟨⟨(R u81 Z1048 81),Z4020,(R u81 Z1048 81),(R u81 Z1048 81)⟩,Z1710,Z2416,(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1103 70),Z4040,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z484,Z3579,Z484,Z484⟩,⟨(R Z1320 u122 122),Z4104,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2000 71),(R u52 Z2665 52)⟩,⟨⟨Z682,Z3824,Z682,Z682⟩,Z1428,Z2217,Z2830⟩,⟨⟨Z889,Z3973,Z889,Z889⟩,Z1564,Z2357,(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3384,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1146 71),Z4056,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1843,(R u121 Z2516 121)⟩,⟨⟨(R Z550 u44 44),Z3642,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1371,Z4120,Z1371,Z1371⟩,Z2048,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3868,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1485,Z2260,Z2850⟩,⟨⟨(R u81 Z939 81),Z3992,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1584,Z2377,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3434,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1191,Z4072,Z1191,Z1191⟩,(R (R Z1904 u69 69) u97 97),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,⟨Z1388,Z4136,Z1388,Z1388⟩,(R (R Z2142 u41 41) u58 58),Z2783⟩,⟨⟨Z777,Z3907,Z777,Z777⟩,Z1514,(R Z2298 u41 41),Z2888⟩,⟨⟨(R Z1003 u116 116),Z4008,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u128 Z1629 128),Z2394,(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z434,Z3505,Z434,Z434⟩,⟨(R u121 (R u81 Z1251 81) 121),Z4088,(R u121 (R u81 Z1251 81) 121),(R u121 (R u81 Z1251 81) 121)⟩,(R u70 Z1950 70),(R u52 Z2649 52)⟩,⟨⟨Z633,Z3760,Z633,Z633⟩,⟨Z1411,Z4152,Z1411,Z1411⟩,Z2188,Z2803⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z3940,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1534,Z2330,(R u121 Z3028 121)⟩,⟨⟨(R u6 Z1065 6),Z4024,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1733,Z2421,(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1116 7),Z4044,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1798 u67 67) u97 97),Z2462⟩,⟨⟨Z496,Z3614,Z496,Z496⟩,⟨(R (R Z1344 u25 25) u59 59),Z4108,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2005,(R u52 Z2673 52)⟩,⟨⟨(R u7 Z697 7),Z3831,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,Z2221,Z2836⟩,⟨⟨Z907,Z3980,Z907,Z907⟩,Z1569,Z2361,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1153 71),Z4060,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1849 u116 116),(R u121 (R u81 Z2529 81) 121)⟩,⟨⟨Z554,Z3653,Z554,Z554⟩,⟨Z1375,Z4124,Z1375,Z1375⟩,Z2059,Z2755⟩,⟨⟨Z745,Z3876,Z745,Z745⟩,Z1493,Z2264,Z2856⟩,⟨⟨(R u52 Z961 52),Z3996,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1595,Z2381,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3443,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1198,Z4076,Z1198,Z1198⟩,(R u6 Z1920 6),Z2613⟩,⟨⟨Z578,Z3719,Z578,Z578⟩,⟨Z1392,Z4140,Z1392,Z1392⟩,Z2148,Z2787⟩,⟨⟨Z787,Z3915,Z787,Z787⟩,Z1519,Z2309,(R u128 Z2900 128)⟩,⟨⟨Z1032,Z4012,Z1032,Z1032⟩,(R u1 Z1647 1),Z2406,(R u128 Z3299 128)⟩⟩,⟨⟨⟨Z459,Z3540,Z459,Z459⟩,⟨Z1269,Z4092,Z1269,Z1269⟩,(R u7 Z1965 7),(R u52 Z2653 52)⟩,⟨⟨(R u6 Z651 6),Z3764,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1415,Z4156,Z1415,Z1415⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2807⟩,⟨⟨Z860,Z3949,Z860,Z860⟩,Z1538,Z2334,(R u121 Z3038 121)⟩,⟨⟨(R u6 Z1074 6),Z4028,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1743 u66 66) u97 97),Z2427,(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3359,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u7 Z1126 7),Z4048,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1821 u44 44),(R u128 Z2469 128)⟩,⟨⟨Z519,Z3619,Z519,Z519⟩,⟨(R (R Z1348 u25 25) u59 59),Z4112,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z2022,Z2729⟩,⟨⟨(R u71 Z714 71),Z3859,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),Z2252,Z2840⟩,⟨⟨(R u81 Z925 81),Z3984,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1573,Z2366,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3417,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1163,Z4064,Z1163,Z1163⟩,Z1858,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z558,Z3674,Z558,Z558⟩,⟨Z1379,Z4128,Z1379,Z1379⟩,(R u121 Z2093 121),Z2767⟩,⟨⟨Z752,Z3881,Z752,Z752⟩,Z1505,Z2268,(R u52 Z2860 52)⟩,⟨⟨Z985,Z4000,Z985,Z985⟩,(R Z1612 u64 64),Z2385,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3471,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1207,Z4080,Z1207,Z1207⟩,(R u70 Z1935 70),Z2637⟩,⟨⟨Z609,Z3733,Z609,Z609⟩,⟨Z1402,Z4144,Z1402,Z1402⟩,Z2158,Z2792⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3923,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1525,Z2317,(R u121 Z2937 121)⟩,⟨⟨Z1039,Z4016,Z1039,Z1039⟩,Z1695,Z2412,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u73 73),Z3566,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4096,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u7 Z1977 7),(R u52 Z2657 52)⟩,⟨⟨(R u70 Z667 70),Z3789,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1419,Z4160,Z1419,Z1419⟩,Z2201,Z2812⟩,⟨⟨(R u81 Z873 81),Z3957,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1543,Z2341,Z3050⟩,⟨⟨(R u70 Z1089 70),Z4032,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,Z2432,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1099 70),Z4037,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1769,Z2439⟩,⟨⟨Z478,Z3575,Z478,Z478⟩,⟨(R Z1317 u122 122),Z4101,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1994 71),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z676 70),Z3805,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1424,Z4165,Z1424,Z1424⟩,Z2211,Z2823⟩,⟨⟨Z882,Z3967,Z882,Z882⟩,Z1561,Z2353,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1139 71),Z4053,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1834,(R u128 Z2480 128)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3635,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨Z1365,Z4117,Z1365,Z1365⟩,Z2042,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3864,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2257,Z2846⟩,⟨⟨Z933,Z3989,Z933,Z933⟩,Z1581,Z2372,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3427,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1181,Z4069,Z1181,Z1181⟩,Z1892,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z567,Z3708,Z567,Z567⟩,⟨Z1385,Z4133,Z1385,Z1385⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2780⟩,⟨⟨Z769,Z3900,Z769,Z769⟩,Z1511,Z2274,(R u52 Z2878 52)⟩,⟨⟨(R Z1000 u116 116),Z4005,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u128 Z1623 128),Z2390,(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z421,Z3498,Z421,Z421⟩,⟨Z1215,Z4085,Z1215,Z1215⟩,(R u70 Z1946 70),(R Z2645 u116 116)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3757,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1407,Z4149,Z1407,Z1407⟩,(R Z2168 u122 122),Z2800⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z3933,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1531,(R Z2327 u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z1054 u69 69),Z4021,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1716,Z2418,(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z4041,Z1105,Z1105⟩,Z1789,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z490,Z3591,Z490,Z490⟩,⟨(R Z1321 u122 122),Z4105,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2002 71),(R u52 Z2666 52)⟩,⟨⟨Z686,Z3825,Z686,Z686⟩,(R Z1449 u25 25),Z2218,Z2833⟩,⟨⟨(R Z897 u66 66),Z3975,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1565,Z2358,(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3385,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1148 71),Z4057,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1846 u116 116),(R u121 Z2519 121)⟩,⟨⟨(R Z551 u44 44),Z3645,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1372,Z4121,Z1372,Z1372⟩,Z2049,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3873,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2261,Z2853⟩,⟨⟨Z942,Z3993,Z942,Z942⟩,Z1585,Z2378,Z3211⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3437,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨Z1193,Z4073,Z1193,Z1193⟩,Z1905,Z2594⟩,⟨⟨Z575,Z3715,Z575,Z575⟩,⟨Z1389,Z4137,Z1389,Z1389⟩,(R (R Z2143 u44 44) u58 58),Z2784⟩,⟨⟨Z778,Z3909,Z778,Z778⟩,Z1516,Z2304,(R u128 Z2893 128)⟩,⟨⟨Z1004,Z4009,Z1004,Z1004⟩,(R u128 Z1632 128),Z2395,(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z437,Z3509,Z437,Z437⟩,⟨(R u121 Z1255 121),Z4089,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1951 70),(R u52 Z2650 52)⟩,⟨⟨(R u6 Z644 6),Z3761,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1412,Z4153,Z1412,Z1412⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2804⟩,⟨⟨(R u81 Z840 81),Z3943,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1535,Z2331,(R u121 Z3029 121)⟩,⟨⟨(R u6 Z1069 6),Z4025,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,Z2422,(R u128 Z3312 128)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3352,Z141,Z141⟩,⟨(R u7 Z1118 7),Z4045,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1799,(R u128 Z2464 128)⟩,⟨⟨Z506,Z3615,Z506,Z506⟩,⟨(R (R Z1345 u25 25) u59 59),Z4109,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2011,Z2700⟩,⟨⟨(R u7 Z703 7),Z3832,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,Z2222,Z2837⟩,⟨⟨Z916,Z3981,Z916,Z916⟩,Z1570,Z2362,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3412,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1155 71),Z4061,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1850 u116 116),(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨Z555,Z3656,Z555,Z555⟩,⟨Z1376,Z4125,Z1376,Z1376⟩,Z2060,Z2756⟩,⟨⟨Z746,Z3878,Z746,Z746⟩,Z1494,Z2265,Z2857⟩,⟨⟨(R u52 Z967 52),Z3997,(R u52 Z967 52),(R u52 Z967 52)⟩,(R Z1609 u64 64),Z2382,(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1200,Z4077,Z1200,Z1200⟩,(R u6 Z1923 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z579,Z3721,Z579,Z579⟩,⟨Z1393,Z4141,Z1393,Z1393⟩,Z2150,Z2788⟩,⟨⟨Z789,Z3917,Z789,Z789⟩,Z1520,Z2311,(R u128 Z2905 128)⟩,⟨⟨Z1034,Z4013,Z1034,Z1034⟩,(R u1 Z1653 1),Z2409,(R u128 Z3300 128)⟩⟩,⟨⟨⟨Z460,Z3550,Z460,Z460⟩,⟨Z1286,Z4093,Z1286,Z1286⟩,(R u7 Z1967 7),(R u52 Z2654 52)⟩,⟨⟨(R u6 Z653 6),Z3776,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1416,Z4157,Z1416,Z1416⟩,(R (R Z2195 u44 44) u59 59),Z2808⟩,⟨⟨Z863,Z3951,Z863,Z863⟩,Z1539,Z2335,(R u121 Z3039 121)⟩,⟨⟨(R u6 Z1076 6),Z4029,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1744 u66 66) u97 97),Z2429,(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3372,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1826,(R u128 Z2473 128)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3620,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1351,Z4113,Z1351,Z1351⟩,Z2025,Z2730⟩,⟨⟨(R u71 Z717 71),Z3860,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),Z2253,Z2841⟩,⟨⟨(R u81 Z926 81),Z3985,(R u81 Z926 81),(R u81 Z926 81)⟩,Z1575,Z2367,(R u61 Z3129 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3420,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1168,Z4065,Z1168,Z1168⟩,(R Z1874 u5 5),Z2573⟩,⟨⟨Z561,Z3689,Z561,Z561⟩,⟨Z1380,Z4129,Z1380,Z1380⟩,(R u121 Z2096 121),Z2768⟩,⟨⟨Z755,Z3883,Z755,Z755⟩,Z1506,Z2269,Z2863⟩,⟨⟨Z988,Z4001,Z988,Z988⟩,(R Z1613 u64 64),Z2386,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3472,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1210,Z4081,Z1210,Z1210⟩,(R u70 Z1938 70),(R Z2641 u116 116)⟩,⟨⟨Z610,Z3742,Z610,Z610⟩,⟨Z1403,Z4145,Z1403,Z1403⟩,Z2161,Z2793⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3925,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1526,Z2320,(R u121 Z2938 121)⟩,⟨⟨(R u81 Z1041 81),Z4017,(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1698,Z2413,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u73 73),Z3569,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4097,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u7 Z1978 7),(R u52 Z2658 52)⟩,⟨⟨(R u70 Z668 70),Z3794,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1420,Z4161,Z1420,Z1420⟩,Z2202,Z2813⟩,⟨⟨(R u81 Z875 81),Z3959,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1544,Z2342,Z3052⟩,⟨⟨(R u70 Z1091 70),Z4033,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2433,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1100 70),Z4038,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,Z2444⟩,⟨⟨Z480,Z3577,Z480,Z480⟩,⟨(R Z1318 u122 122),Z4102,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1997 71),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z677 70),Z3817,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1426,Z4166,Z1426,Z1426⟩,Z2214,Z2824⟩,⟨⟨Z884,Z3969,Z884,Z884⟩,Z1562,Z2354,(R (R Z3102 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3380,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1142 71),Z4054,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1836,(R u128 Z2481 128)⟩,⟨⟨Z527,Z3639,Z527,Z527⟩,⟨Z1369,Z4118,Z1369,Z1369⟩,Z2043,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3866,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,Z2258,Z2847⟩,⟨⟨(R u81 Z935 81),Z3990,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1582,Z2374,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3432,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1186,Z4070,Z1186,Z1186⟩,(R (R Z1900 u69 69) u97 97),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z568,Z3710,Z568,Z568⟩,⟨Z1386,Z4134,Z1386,Z1386⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2781⟩,⟨⟨Z771,Z3903,Z771,Z771⟩,Z1512,Z2275,(R Z2883 u64 64)⟩,⟨⟨(R Z1001 u116 116),Z4006,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u128 Z1626 128),Z2392,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z431,Z3500,Z431,Z431⟩,⟨(R u121 Z1246 121),Z4086,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1947 70),Z2646⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3758,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,⟨Z1409,Z4150,Z1409,Z1409⟩,(R Z2169 u122 122),Z2801⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z3935,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1532,(R Z2328 u125 125),(R u121 Z3026 121)⟩,⟨⟨Z1057,Z4022,Z1057,Z1057⟩,Z1730,Z2419,(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,Z4042,Z1110,Z1110⟩,(R (R Z1794 u67 67) u97 97),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z493,Z3602,Z493,Z493⟩,⟨Z1322,Z4106,Z1322,Z1322⟩,(R u71 Z2003 71),(R u52 Z2667 52)⟩,⟨⟨(R u7 Z691 7),Z3829,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1456,Z2219,Z2834⟩,⟨⟨Z898,Z3977,Z898,Z898⟩,Z1566,Z2359,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3386,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1150 71),Z4058,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1847,(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨(R Z552 u44 44),Z3651,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1373,Z4122,Z1373,Z1373⟩,Z2051,Z2753⟩,⟨⟨Z735,Z3874,Z735,Z735⟩,Z1488,Z2262,Z2854⟩,⟨⟨(R Z949 u67 67),Z3994,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1587,Z2379,(R u61 Z3227 61)⟩⟩,⟨⟨⟨Z315,Z3439,Z315,Z315⟩,⟨Z1194,Z4074,Z1194,Z1194⟩,(R u6 Z1912 6),(R u52 Z2601 52)⟩,⟨⟨Z576,Z3716,Z576,Z576⟩,⟨Z1390,Z4138,Z1390,Z1390⟩,Z2145,Z2785⟩,⟨⟨Z784,Z3911,Z784,Z784⟩,Z1517,Z2306,(R u128 Z2894 128)⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4010,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1634,Z2399,(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z440,Z3512,Z440,Z440⟩,⟨(R u121 (R u81 Z1257 81) 121),Z4090,(R u121 (R u81 Z1257 81) 121),(R u121 (R u81 Z1257 81) 121)⟩,Z1952,(R u52 Z2651 52)⟩,⟨⟨(R u6 Z648 6),Z3762,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1413,Z4154,Z1413,Z1413⟩,(R (R Z2192 u41 41) u44 44),Z2805⟩,⟨⟨Z845,Z3945,Z845,Z845⟩,Z1536,Z2332,(R u121 Z3036 121)⟩,⟨⟨(R u6 Z1071 6),Z4026,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1741 u66 66) u97 97),Z2424,(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨⟨Z164,Z3353,Z164,Z164⟩,⟨(R u7 Z1120 7),Z4046,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u52 Z1809 52),Z2465⟩,⟨⟨Z507,Z3616,Z507,Z507⟩,⟨(R (R Z1346 u25 25) u59 59),Z4110,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2016,(R u61 Z2709 61)⟩,⟨⟨(R u7 Z704 7),Z3854,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,Z2250,Z2838⟩,⟨⟨(R Z919 u17 17),Z3982,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1571,Z2363,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3413,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u71 Z1156 71),Z4062,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1851 u116 116),Z2541⟩,⟨⟨Z556,Z3661,Z556,Z556⟩,⟨Z1377,Z4126,Z1377,Z1377⟩,Z2061,Z2758⟩,⟨⟨Z749,Z3879,Z749,Z749⟩,Z1496,Z2266,Z2858⟩,⟨⟨Z972,Z3998,Z972,Z972⟩,(R Z1610 u64 64),Z2383,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3469,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1202,Z4078,Z1202,Z1202⟩,(R u6 Z1924 6),Z2632⟩,⟨⟨(R Z601 u5 5),Z3722,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1394,Z4142,Z1394,Z1394⟩,Z2152,Z2790⟩,⟨⟨Z790,Z3919,Z790,Z790⟩,Z1522,Z2313,(R Z2908 u116 116)⟩,⟨⟨(R u81 Z1035 81),Z4014,(R u81 Z1035 81),(R u81 Z1035 81)⟩,(R (R Z1661 u41 41) u49 49),Z2410,(R u128 Z3301 128)⟩⟩,⟨⟨⟨Z463,Z3563,Z463,Z463⟩,⟨(R (R Z1291 u25 25) u58 58),Z4094,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u7 Z1968 7),(R u52 Z2655 52)⟩,⟨⟨(R u70 Z661 70),Z3784,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1417,Z4158,Z1417,Z1417⟩,(R (R Z2196 u41 41) u59 59),Z2810⟩,⟨⟨(R Z868 u17 17),Z3953,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1540,Z2336,(R u121 Z3040 121)⟩,⟨⟨(R u6 Z1077 6),Z4030,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,Z2430,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3373,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u7 Z1129 7),Z4050,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1827,(R u128 Z2475 128)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3623,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨Z1353,Z4114,Z1353,Z1353⟩,Z2028,Z2736⟩,⟨⟨(R u71 Z720 71),Z3861,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2254,Z2843⟩,⟨⟨(R u81 Z928 81),Z3986,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1576,Z2368,Z3158⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3422,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1172,Z4066,Z1172,Z1172⟩,Z1880,Z2577⟩,⟨⟨Z562,Z3690,Z562,Z562⟩,⟨Z1381,Z4130,Z1381,Z1381⟩,(R u121 Z2102 121),Z2770⟩,⟨⟨Z758,Z3884,Z758,Z758⟩,Z1508,Z2270,Z2869⟩,⟨⟨Z994,Z4002,Z994,Z994⟩,(R u128 Z1617 128),Z2387,Z3257⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3473,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1212,Z4082,Z1212,Z1212⟩,(R u70 Z1940 70),(R Z2642 u116 116)⟩,⟨⟨Z616,Z3746,Z616,Z616⟩,⟨Z1404,Z4146,Z1404,Z1404⟩,(R Z2164 u122 122),Z2794⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z3927,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1528,(R Z2323 u125 125),(R u121 Z2942 121)⟩,⟨⟨(R u81 Z1043 81),Z4018,(R u81 Z1043 81),(R u81 Z1043 81)⟩,Z1701,Z2414,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u73 73),Z3570,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨(R Z1295 u58 58),Z4098,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1988 71),(R u52 Z2659 52)⟩,⟨⟨(R u70 Z670 70),Z3799,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1421,Z4162,Z1421,Z1421⟩,Z2204,Z2814⟩,⟨⟨(R u81 Z876 81),Z3961,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1547,Z2343,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z1093 70),Z4034,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1757,Z2434,Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
