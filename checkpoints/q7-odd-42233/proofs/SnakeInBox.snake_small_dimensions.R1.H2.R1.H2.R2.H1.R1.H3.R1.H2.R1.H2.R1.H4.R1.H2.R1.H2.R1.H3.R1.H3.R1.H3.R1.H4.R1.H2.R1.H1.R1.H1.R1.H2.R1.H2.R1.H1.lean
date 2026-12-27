import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1876667 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 1712209) (lf 132506789404873)) (node (node (lf 10403094675) (lf 3391851) (lf 10403094675) (lf 10403094675)) (node (lf 991257) (lf 139654620758136) (lf 991257) (lf 991257)) (lf 53332287332377) (lf 9298240007368016167084)) (node (node (lf 6241394717) (lf 15436128358) (lf 6241394717) (lf 6241394717)) (lf 1630403) (lf 139103053717709) (lf 974899)) (node (node (lf 88253503491431971867082756) (lf 116558433779736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8560262142083443769540) (lf 6913040483) (lf 141304359002353))) (node (node (node (lf 1351813) (lf 3342663) (lf 1351813) (lf 1351813)) (node (lf 16040583343) (lf 126458065109076) (lf 16040583343) (lf 16040583343)) (lf 8855378520966094717072) (lf 109411845445267746617638954)) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (lf 8389107771) (lf 136903761928345) (lf 61030076833871)) (node (node (lf 1302559) (lf 442375) (lf 1302559) (lf 1302559)) (lf 125907840344261) (lf 69825364451415) (lf 1693419988264484952)) (node (node (lf 88858040197222780681601030) (lf 14362001448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 129207314784459) (lf 130307766132933) (lf 3195139))) (node (node (node (lf 630813) (lf 3424597) (lf 630813) (lf 630813)) (node (lf 3691405347) (lf 125358956118106) (lf 3691405347) (lf 3691405347)) (lf 12544200349672429617172) (lf 68727060930667)) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (lf 1135011022429847708) (lf 14967070875) (lf 131407411994799)) (node (node (lf 8191210140627843104918) (lf 15704580202) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 98531217821735768159698950) (lf 140202699612367) (lf 8255135803)) (node (node (lf 129204227498147) (lf 123157382692916) (lf 129204227498147) (lf 129204227498147)) (lf 13758980293) (lf 131407277777063) (lf 3293453))) (node (node (node (lf 270353) (lf 3408225) (lf 270353) (lf 270353)) (node (lf 93696104730988573316399126) (lf 136354743648356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 103367511432038939215052822) (lf 139104396091627)) (node (node (lf 10404368998033204142098) (lf 12080021509) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139650796044462) (lf 68725987057693) (lf 13577312604388730732592)) (node (node (lf 2885984291) (lf 13422362641) (lf 2885984291) (lf 2885984291)) (lf 57729796874309) (lf 12986944728738600452128) (lf 69826438225983)) (node (node (lf 7315234853) (lf 15704342582) (lf 7315234853) (lf 7315234853)) (lf 6375989323) (lf 66527500755017) (lf 3244315)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (lf 62128917192781) (lf 136904835899593)) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (lf 94905178124558541550665754) (lf 53332287234073) (lf 9298240007367613317292)) (node (node (lf 85837127663781805736280084) (lf 16107217008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55530236715075) (lf 9298167940976811344028) (lf 1666398940256026674)) (node (node (lf 125906229502117) (lf 125354526933016) (lf 125906229502117) (lf 125906229502117)) (lf 8560262142083443769480) (lf 7181492323) (lf 141304358904033))) (node (node (node (lf 188423) (lf 3457353) (lf 188423) (lf 188423)) (node (lf 7583703087) (lf 138552693194836) (lf 7583703087) (lf 7583703087)) (lf 1761493) (lf 131407546245323)) (node (node (lf 7822230220957683957892) (lf 3424633) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8389107757) (lf 1794139) (lf 110620845065368920025317422)) (node (node (lf 6375596059) (lf 13422362631) (lf 6375596059) (lf 6375596059)) (lf 8412634141899923931268) (lf 69825364418591) (lf 17181909208)) (node (node (lf 126455515504774) (lf 15435874344) (lf 126455515504774) (lf 126455515504774)) (lf 1053955576194228418) (lf 129757943210180) (lf 3350935))) (node (node (node (lf 1679517) (lf 3408215) (lf 1679517) (lf 1679517)) (node (lf 92484965266054652776169490) (lf 138553095848026) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14564368533) (lf 59930565189677)) (node (node (lf 972865490711134356) (lf 3408255) (lf 972865490711134356) (lf 972865490711134356)) (lf 8523341883) (lf 53332555817045) (lf 140203773452463)) (node (node (lf 6509830173) (lf 16912449543) (lf 6509830173) (lf 6509830173)) (lf 127008023060679) (lf 9371954918371161194702) (lf 1711436586065559612)) (node (node (lf 129205167055019) (lf 131953475846196) (lf 129205167055019) (lf 129205167055019)) (lf 14832771277) (lf 130857454854310) (lf 3244303))) (node (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (node (lf 450601) (lf 131956831289446) (lf 450601) (lf 450601)) (lf 1777753) (lf 130307900350669)) (node (node (lf 120409073885339) (lf 12482723845) (lf 120409073885339) (lf 120409073885339)) (lf 4228358193) (lf 123709890978005) (lf 141303419363561)) (node (node (lf 3422904355) (lf 15033573472) (lf 3422904355) (lf 3422904355)) (lf 99135754527527676485861384) (lf 141302345490593) (lf 14093884496544365527102)) (node (node (lf 12684992683) (lf 17046683702) (lf 12684992683) (lf 12684992683)) (lf 7449862223) (lf 62129454227529) (lf 3178789)))) (node (node (node (node (lf 873787397950718084) (lf 3391811) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879702695) (lf 131954818023496) (lf 11879702695) (lf 11879702695)) (lf 101553901350691461298487312) (lf 1117024664621465800)) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (lf 105015911211163) (lf 136903762043081) (lf 62129856929871)) (node (node (lf 14832345243) (lf 17046683653) (lf 14832345243) (lf 14832345243)) (lf 55531042054213) (lf 53332690034767) (lf 8121147447)) (node (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 58829979607107) (lf 7181459491) (lf 141303956250849))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (node (lf 132503030849709) (lf 125358687682646) (lf 132503030849709) (lf 132503030849709)) (lf 1794263) (lf 130857723322570)) (node (node (lf 47832447000599) (lf 3539321) (lf 47832447000599) (lf 47832447000599)) (lf 139100906021045) (lf 12765696388745191309338) (lf 132507192090799)) (node (node (lf 12819112095) (lf 14362402902) (lf 12819112095) (lf 12819112095)) (lf 1630279) (lf 140202833862875) (lf 8389615723)) (node (node (lf 58827026571307) (lf 16912449576) (lf 58827026571307) (lf 58827026571307)) (lf 6241755211) (lf 1892455) (lf 3514795))) (node (node (node (lf 1302663) (lf 3359067) (lf 1302663) (lf 1302663)) (node (lf 103915996881045) (lf 128657893703776) (lf 103915996881045) (lf 103915996881045)) (lf 990910679573102740) (lf 62129722662989)) (node (node (lf 1269787) (lf 3539327) (lf 1269787) (lf 1269787)) (lf 69823216705591) (lf 68725718605909) (lf 9372026984762365821102)) (node (node (lf 123705863954585) (lf 10201735192) (lf 123705863954585) (lf 123705863954585)) (lf 7896134315035445444742) (lf 9371954918370892693662) (lf 141304224653501)) (node (node (lf 1053944579064430763) (lf 12482723894) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15906611405) (lf 1908841) (lf 3522835))) (node (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (node (lf 8120623145) (lf 131957099724906) (lf 8120623145) (lf 8120623145)) (lf 48934106603545) (lf 139104396091621)) (node (node (lf 120409073868947) (lf 14227767301) (lf 120409073868947) (lf 120409073868947)) (lf 4765294659) (lf 121510733455565) (lf 9445818464107210014928)) (node (node (lf 11476983971) (lf 16107044881) (lf 11476983971) (lf 11476983971)) (lf 119311039013063) (lf 123709622460577) (lf 141304358887615)) (node (node (lf 15906250925) (lf 119859250413626) (lf 15906250925) (lf 15906250925)) (lf 16040730831) (lf 66528037642313) (lf 3162411)))) (node (node (node (node (lf 303109) (lf 3227973) (lf 303109) (lf 303109)) (node (lf 12819226795) (lf 117661971955796) (lf 12819226795) (lf 12819226795)) (lf 132505178579145) (lf 59930565173291)) (node (node (lf 99516339626131) (lf 3391859) (lf 99516339626131) (lf 99516339626131)) (lf 103366643761306) (lf 136903762026649) (lf 62129856897071)) (node (node (lf 12684861589) (lf 327687) (lf 12684861589) (lf 12684861589)) (lf 125907571876035) (lf 69825498701911) (lf 7986798679)) (node (node (lf 56628540153895) (lf 442408) (lf 56628540153895) (lf 56628540153895)) (lf 120410416455883) (lf 13134568226422340206660) (lf 1157564758855909600))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691421747) (lf 136353804124246) (lf 3691421747) (lf 3691421747)) (lf 1794195) (lf 129758144315562)) (node (node (lf 118208171548823) (lf 3391869) (lf 118208171548823) (lf 118208171548823)) (lf 139100905971869) (lf 14832853195) (lf 140203907735759)) (node (node (lf 14966579355) (lf 15301927012) (lf 14966579355) (lf 14966579355)) (lf 56630687883331) (lf 140202833862863) (lf 8523833435)) (node (node (lf 10994520702001000833058) (lf 109963242962996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6241755205) (lf 108203214755541699262988326) (lf 3178765))) (node (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (node (lf 103366241058964) (lf 139653010145376) (lf 103366241058964) (lf 103366241058964)) (lf 12618104422856315822150) (lf 68726792429645)) (node (node (lf 50031738724379) (lf 10200743941) (lf 50031738724379) (lf 50031738724379)) (lf 69823216672799) (lf 53332555767885) (lf 62129856913489)) (node (node (lf 1008894837821472912) (lf 12080783412) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1646665) (lf 53332689952801) (lf 140754468831420)) (node (node (lf 7315234859) (lf 14630469686) (lf 7315234859) (lf 7315234859)) (lf 5436465223) (lf 57731273498665) (lf 3277077))) (node (node (node (lf 3422740499) (lf 3424615) (lf 3422740499) (lf 3422740499)) (node (lf 3557105689) (lf 136355548954736) (lf 3557105689) (lf 3557105689)) (lf 66526426882121) (lf 139104396091565)) (node (node (lf 1946378261) (lf 15033475168) (lf 1946378261) (lf 1946378261)) (lf 13356277955) (lf 139103053766813) (lf 9445818464106941382832)) (node (node (lf 55528357404707) (lf 98966247473176) (lf 55528357404707) (lf 55528357404707)) (lf 128107668906181) (lf 9445746397716005191840) (lf 140754603065534)) (node (node (lf 8707709976289488486564) (lf 128655343566906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14966972615) (lf 132506789404901) (lf 3522863))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449485359) (lf 116561655005256) (lf 7449485359) (lf 7449485359)) (lf 62128917192783) (lf 136904835915977)) (node (node (lf 1220755) (lf 3457387) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 139654889193596) (lf 1531963) (lf 1531963)) (lf 66526426865737) (lf 8855504637150434525356)) (node (node (lf 4093878293) (lf 15704342533) (lf 4093878293) (lf 4093878293)) (lf 1663171) (lf 139103053717661) (lf 1007715)) (node (node (lf 99517413499043) (lf 117657945423896) (lf 99517413499043) (lf 99517413499043)) (lf 7969930299079227113608) (lf 7181475939) (lf 141304359002337))) (node (node (node (lf 1613957) (lf 3375433) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715651750) (lf 128657088397396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8855446076609906966672) (lf 109412288176133265261412394)) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860077) (lf 9150593986187843240136) (lf 61030076833839)) (node (node (lf 2214846491) (lf 1105974) (lf 2214846491) (lf 2214846491)) (lf 125908377215173) (lf 69825364451407) (lf 141303956185305)) (node (node (lf 127005338427555) (lf 14630469672) (lf 127005338427555) (lf 127005338427555)) (lf 129207314800843) (lf 130307766132901) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3473749) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3691405331) (lf 126458467762266) (lf 3691405331) (lf 3691405331)) (lf 1531274456747122708) (lf 62129722712109)) (node (node (lf 119307817394325) (lf 3539325) (lf 119307817394325) (lf 119307817394325)) (lf 1135011022027194524) (lf 14698504347) (lf 140203773485263)) (node (node (lf 1318945) (lf 16107044871) (lf 1318945) (lf 1318945)) (lf 127007083520195) (lf 140202699612319) (lf 2072701)) (node (node (lf 129205167038635) (lf 125356405981236) (lf 129205167038635) (lf 129205167038635)) (lf 14832738507) (lf 128108608413863) (lf 3326221))) (node (node (node (lf 401425) (lf 3440993) (lf 401425) (lf 401425)) (node (lf 450613) (lf 138553766936676) (lf 450613) (lf 450613)) (lf 14564384967) (lf 132507057873101)) (node (node (lf 102815008792731) (lf 12080685108) (lf 102815008792731) (lf 102815008792731)) (lf 139650796044446) (lf 68725718556749) (lf 132507192107241)) (node (node (lf 3422855203) (lf 14227767313) (lf 3422855203) (lf 3422855203)) (lf 99135754527527676485877828) (lf 12986944728738332016672) (lf 14093884496544902529118)) (node (node (lf 7315365933) (lf 16107044918) (lf 7315365933) (lf 7315365933)) (lf 7449731147) (lf 66527500754985) (lf 3277083)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (lf 62128917192777) (lf 136905372803273)) (node (node (lf 46730922074131) (lf 3375473) (lf 46730922074131) (lf 46730922074131)) (lf 105016045559979) (lf 136903762043093) (lf 1957999)) (node (node (lf 10805813403) (lf 16644087928) (lf 10805813403) (lf 10805813403)) (lf 55531042021443) (lf 9298167940976408625308) (lf 8523817079)) (node (node (lf 810742502000967812) (lf 126454038577176) (lf 810742502000967812) (lf 810742502000967812)) (lf 1663051) (lf 6913024067) (lf 141304224751857))) (node (node (node (lf 319495) (lf 3490121) (lf 319495) (lf 319495)) (node (lf 62125695672361) (lf 139652204838996) (lf 62125695672361) (lf 62125695672361)) (lf 1794261) (lf 131407546245291)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 8389107741) (lf 52233044189259) (lf 132507192090855)) (node (node (lf 6375858207) (lf 13422878792) (lf 6375858207) (lf 6375858207)) (lf 8412670170696942895236) (lf 105784551419033653416149022) (lf 16712007896)) (node (node (lf 26940786663461) (lf 15704342568) (lf 26940786663461) (lf 26940786663461)) (lf 1679437) (lf 129757943210148) (lf 3416479))) (node (node (node (lf 1679533) (lf 3424599) (lf 1679533) (lf 1679533)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (lf 14832803989) (lf 68726792478797)) (node (node (lf 972861642219094152) (lf 3441023) (lf 972861642219094152) (lf 972861642219094152)) (lf 8523341879) (lf 53332555817037) (lf 9372026984762366017742)) (node (node (lf 6509830169) (lf 16912539772) (lf 6509830169) (lf 6509830169)) (lf 127007486173379) (lf 8265145767599913156766) (lf 14020088513050138345532)) (node (node (lf 129205167022243) (lf 136351522422836) (lf 129205167022243) (lf 129205167022243)) (lf 15906513101) (lf 127558852591782) (lf 3260687))) (node (node (node (lf 1450129) (lf 3375461) (lf 1450129) (lf 1450129)) (node (lf 450585) (lf 136354877866086) (lf 450585) (lf 450585)) (lf 53332287348821) (lf 130307900350637)) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (lf 4228358177) (lf 123709890977997) (lf 132507192074449)) (node (node (lf 6644129827) (lf 15301640209) (lf 6644129827) (lf 6644129827)) (lf 114912455614661) (lf 123709890961617) (lf 14093884494345342271550)) (node (node (lf 15906218155) (lf 109963645616186) (lf 15906218155) (lf 15906218155)) (lf 14027448523) (lf 62129454227497) (lf 3309861)))) (node (node (node (node (lf 1089541) (lf 3490115) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 136352864600136) (lf 12819243183) (lf 12819243183)) (lf 123709085573325) (lf 1925227)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (lf 104466222637226) (lf 136903762043033) (lf 62129856929839)) (node (node (lf 10805813397) (lf 17046741118) (lf 10805813397) (lf 10805813397)) (lf 55531042086981) (lf 69825498701915) (lf 8523800679)) (node (node (lf 56627600613411) (lf 138548666662936) (lf 56627600613411) (lf 56627600613411)) (lf 12175256455500821782594) (lf 1876069) (lf 1157564759124410608))) (node (node (node (lf 1368199) (lf 3260747) (lf 1368199) (lf 1368199)) (node (lf 97318457409680) (lf 126458199326806) (lf 97318457409680) (lf 97318457409680)) (lf 1761475) (lf 130857723322538)) (node (node (lf 47832446984211) (lf 3187075) (lf 47832446984211) (lf 47832446984211)) (lf 139100906021037) (lf 12765696389844702937114) (lf 140203907735783)) (node (node (lf 14966595743) (lf 14630838362) (lf 14966595743) (lf 14966595743)) (lf 47834058006599) (lf 123710025195679) (lf 8389615707)) (node (node (lf 58827831877675) (lf 17046683688) (lf 58827831877675) (lf 58827831877675)) (lf 7315497035) (lf 61029942616135) (lf 3547567))) (node (node (node (lf 1433735) (lf 3391835) (lf 1433735) (lf 1433735)) (node (lf 12617949348) (lf 131956428636256) (lf 12617949348) (lf 12617949348)) (lf 1761367) (lf 62129722662957)) (node (node (lf 50029859676187) (lf 1105925) (lf 50029859676187) (lf 50029859676187)) (lf 69823216705583) (lf 51133398294557) (lf 9372026984762097385646)) (node (node (lf 123705863938201) (lf 327697) (lf 123705863938201) (lf 123705863938201)) (lf 8486430125394151096454) (lf 1843297) (lf 141304224522429)) (node (node (lf 1417261) (lf 13422362678) (lf 1417261) (lf 1417261)) (lf 8707854109071898132676) (lf 62129454243941) (lf 3178773))) (node (node (node (lf 1812111379) (lf 3506533) (lf 1812111379) (lf 1812111379)) (node (lf 434217) (lf 136355146301546) (lf 434217) (lf 434217)) (lf 53332287348809) (lf 132507057823949)) (node (node (lf 837756402579759250) (lf 14228168788) (lf 837756402579759250) (lf 837756402579759250)) (lf 5033730115) (lf 139103053766869) (lf 9445818464107210014896)) (node (node (lf 93469629776035) (lf 16912449553) (lf 93469629776035) (lf 93469629776035)) (lf 128107132035271) (lf 141302345375905) (lf 141304358756543)) (node (node (lf 12684992677) (lf 123157785346106) (lf 12684992677) (lf 12684992677)) (lf 13893198023) (lf 66528037642281) (lf 3195179)))) (node (node (node (node (lf 565253) (lf 3342661) (lf 565253) (lf 565253)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (lf 132506252353741) (lf 61030076801099)) (node (node (lf 117110136283283) (lf 3424627) (lf 117110136283283) (lf 117110136283283)) (lf 104466155389082) (lf 136904298930377) (lf 69826572574799)) (node (node (lf 14832345237) (lf 1105960) (lf 14832345237) (lf 14832345237)) (lf 125907840311491) (lf 53332690001951) (lf 7986798647)) (node (node (lf 56628003266595) (lf 12482723880) (lf 56628003266595) (lf 56628003266595)) (lf 129206509478091) (lf 13134568226422340206628) (lf 1157563659344281824))) (node (node (node (lf 79790579942186610048679940) (lf 3342673) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3959857203) (lf 138552827412566) (lf 3959857203) (lf 3959857203)) (lf 981902380739608722) (lf 130857655943338)) (node (node (lf 711652314142883974) (lf 3416479) (lf 711652314142883974) (lf 711652314142883974)) (lf 851282596235411612) (lf 14832853147) (lf 140203907735727)) (node (node (lf 12819095703) (lf 15435874311) (lf 12819095703) (lf 12819095703)) (lf 56630687948871) (lf 140202833862815) (lf 8523833403)) (node (node (lf 10994736874783114616866) (lf 116560312827956) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7315497029) (lf 108203214782563847118569510) (lf 3195149))) (node (node (node (lf 1695919) (lf 3318163) (lf 1695919) (lf 1695919)) (node (lf 103366241058964) (lf 126459138850916) (lf 103366241058964) (lf 103366241058964)) (lf 12617996333166656798742) (lf 68726792429613)) (node (node (lf 50031738740763) (lf 10201636888) (lf 50031738740763) (lf 50031738740763)) (lf 140200551866543) (lf 68725987057749) (lf 13577312605488510992464)) (node (node (lf 1008894837687255184) (lf 442385) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 44535120453701) (lf 53332287299617) (lf 140754468700348)) (node (node (lf 3288703013) (lf 15033172022) (lf 3288703013) (lf 3288703013)) (lf 6376005711) (lf 66528037642343) (lf 3277079))) (node (node (node (lf 3422773267) (lf 3457383) (lf 3422773267) (lf 3422773267)) (node (lf 8120606761) (lf 138554572243056) (lf 8120606761) (lf 8120606761)) (lf 48934106505241) (lf 139104127590605)) (node (node (lf 4093878299) (lf 15301640197) (lf 4093878299) (lf 4093878299)) (lf 13624713411) (lf 123709890928797) (lf 9445818463007429755056)) (node (node (lf 55528894275619) (lf 10200989720) (lf 55528894275619) (lf 55528894275619)) (lf 128106595131529) (lf 9445746397716005126304) (lf 140754602934462)) (node (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 16040714439) (lf 136904835916005) (lf 3162419))))) (node (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 117661166649416) (lf 3154468903) (lf 3154468903)) (lf 53331750395977) (lf 136905372803301)) (node (node (lf 1237139) (lf 3342701) (lf 1237139) (lf 1237139)) (lf 34638710399019) (lf 48933972287513) (lf 9298240007368015970476)) (node (node (lf 6241361941) (lf 15704563818) (lf 6241361941) (lf 6241361941)) (lf 1613893) (lf 9298167940976811344076) (lf 1007667)) (node (node (lf 125905692565667) (lf 119856968712216) (lf 125905692565667) (lf 125905692565667)) (lf 8560226109437932765320) (lf 6778806339) (lf 141304358969585))) (node (node (node (lf 1105927) (lf 3408201) (lf 1105927) (lf 1105927)) (node (lf 62125695688749) (lf 131955623329876) (lf 62125695688749) (lf 62125695688749)) (lf 8855446076609906933904) (lf 109412288167125515646877738)) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723570860061) (lf 8265118743802991411352) (lf 69826438291535)) (node (node (lf 2080595991) (lf 12482723847) (lf 2080595991) (lf 2080595991)) (lf 125908377247941) (lf 69825364451359) (lf 140754200363224)) (node (node (lf 95668720124038) (lf 15033172008) (lf 95668720124038) (lf 95668720124038)) (lf 129207314768067) (lf 128108474179749) (lf 3227907))) (node (node (node (lf 1679493) (lf 3490133) (lf 1679493) (lf 1679493)) (node (lf 3959840803) (lf 128657491050586) (lf 3959840803) (lf 3959840803)) (lf 1531272257522401300) (lf 68726792478821)) (node (node (lf 720660063086346376) (lf 3359103) (lf 720660063086346376) (lf 720660063086346376)) (lf 1564735) (lf 999920078253801626) (lf 140203773485231)) (node (node (lf 53328528793625) (lf 16107233392) (lf 53328528793625) (lf 53328528793625)) (lf 118211393167559) (lf 140202699579599) (lf 1711436586065690716)) (node (node (lf 102816082649251) (lf 126455917625396) (lf 102816082649251) (lf 102816082649251)) (lf 15906480331) (lf 131407143297191) (lf 3162383))) (node (node (node (lf 663569) (lf 3473761) (lf 663569) (lf 663569)) (node (lf 3691421737) (lf 139653278580836) (lf 3691421737) (lf 3691421737)) (lf 122610110881991) (lf 132507057873069)) (node (node (lf 120407194837147) (lf 442373) (lf 120407194837147) (lf 120407194837147)) (lf 139650795946142) (lf 68725718556701) (lf 141303419363565)) (node (node (lf 2886000675) (lf 14362001425) (lf 2886000675) (lf 2886000675)) (lf 99135754527523827993837576) (lf 12986944727638820388896) (lf 14093884496544902529086)) (node (node (lf 11879686315) (lf 16643981366) (lf 11879686315) (lf 11879686315)) (lf 6375989319) (lf 57731273269289) (lf 3490077)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 126457259802696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 101553310987325458780586000) (lf 1117024664621465828)) (node (node (lf 46731190509587) (lf 3408241) (lf 46731190509587) (lf 46731190509587)) (lf 105016045559963) (lf 136904298930391) (lf 62129856929895)) (node (node (lf 10537361557) (lf 16912449541) (lf 10537361557) (lf 10537361557)) (lf 46734412161093) (lf 1826911) (lf 8121147495)) (node (node (lf 1026915284114751620) (lf 128653061865496) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 58829979623499) (lf 6913024035) (lf 141304224751841))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 7583703085) (lf 119861129461846) (lf 7583703085) (lf 7583703085)) (lf 1745091) (lf 130307900137643)) (node (node (lf 47830433718291) (lf 3473785) (lf 47830433718291) (lf 47830433718291)) (lf 103916399665325) (lf 12765696389844770185290) (lf 140203907735787)) (node (node (lf 10805829787) (lf 14228185172) (lf 10805829787) (lf 10805829787)) (lf 8412670172895966150788) (lf 123710025195735) (lf 140754200363224)) (node (node (lf 2751782949) (lf 16107044904) (lf 2751782949) (lf 2751782949)) (lf 5436448843) (lf 127558718357668) (lf 3449251))) (node (node (node (lf 918828892453732484) (lf 3473751) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 33538661834773) (lf 125359358771296) (lf 33538661834773) (lf 33538661834773)) (lf 121510599237829) (lf 68726792478765)) (node (node (lf 972865490711134344) (lf 3473791) (lf 972865490711134344) (lf 972865490711134344)) (lf 8523341871) (lf 68725987057755) (lf 9372026984762366017710)) (node (node (lf 87046200935750735069642768) (lf 17046683655) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 127008023044291) (lf 9371954918371161194654) (lf 1711436585126035516)) (node (node (lf 837765199746654370) (lf 138550545711156) (lf 837765199746654370) (lf 837765199746654370)) (lf 14832738501) (lf 1071984270166769830) (lf 3293455))) (node (node (node (lf 1712273) (lf 3391845) (lf 1712273) (lf 1712273)) (node (lf 991287) (lf 138553901154406) (lf 991287) (lf 991287)) (lf 48934106603593) (lf 139104127639757)) (node (node (lf 120407194820755) (lf 13422362629) (lf 120407194820755) (lf 120407194820755)) (lf 1441185969645944864) (lf 139103322218715) (lf 141303419347177)) (node (node (lf 11208532131) (lf 15435874321) (lf 11208532131) (lf 11208532131)) (lf 119310502125765) (lf 123709890961569) (lf 115457101795695841518534718)) (node (node (lf 11879686309) (lf 116560715481146) (lf 11879686309) (lf 11879686309)) (lf 14027448519) (lf 66527500738601) (lf 3326245)))) (node (node (node (node (lf 73733) (lf 3178821) (lf 73733) (lf 73733)) (node (lf 16040468655) (lf 138551887888456) (lf 16040468655) (lf 16040468655)) (lf 132506252353743) (lf 61030211084363)) (node (node (lf 83417800140907063963435012) (lf 3506545) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 104466222637210) (lf 136904298930389) (lf 69826572574823)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 97926090784102505085681668) (lf 53332690034719) (lf 8523800663)) (node (node (lf 30239724216359) (lf 139648178307096) (lf 30239724216359) (lf 30239724216359)) (lf 12175328513094859710530) (lf 59930162520133) (lf 1157564759124410592))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (node (lf 131953275027600) (lf 128657222615126) (lf 131953275027600) (lf 131953275027600)) (lf 1761427) (lf 1071986469458493610)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (lf 139100906021021) (lf 122610379350219) (lf 132507192058063)) (node (node (lf 10671579287) (lf 15033491552) (lf 10671579287) (lf 10671579287)) (lf 56630151028807) (lf 140202833862871) (lf 8389615675)) (node (node (lf 58827831894059) (lf 12080037940) (lf 58827831894059) (lf 58827831894059)) (lf 5436448837) (lf 108203214782563847118798918) (lf 3383707))) (node (node (node (lf 1695879) (lf 3440987) (lf 1695879) (lf 1695879)) (node (lf 12617949332) (lf 136354475212896) (lf 12617949332) (lf 12617949332)) (lf 52232775721031) (lf 68727060930637)) (node (node (lf 32437539397651) (lf 1089543) (lf 32437539397651) (lf 32437539397651)) (lf 69823216705567) (lf 68725718605901) (lf 9372022478413690945710)) (node (node (lf 725166411895472272) (lf 1187880) (lf 725166411895472272) (lf 725166411895472272)) (lf 8486466154191170060422) (lf 53332690051153) (lf 139104127525053)) (node (node (lf 3288703019) (lf 14227767350) (lf 3288703019) (lf 3288703019)) (lf 1695823) (lf 66527500755045) (lf 3195157))) (node (node (node (lf 3422724115) (lf 3359079) (lf 3422724115) (lf 3422724115)) (node (lf 434201) (lf 138554169589866) (lf 434201) (lf 434201)) (lf 66526963769431) (lf 132507057823917)) (node (node (lf 981871590655615122) (lf 14362001413) (lf 981871590655615122) (lf 981871590655615122)) (lf 5033746499) (lf 121510733455517) (lf 8892402629997261095088)) (node (node (lf 1351717) (lf 17046683665) (lf 1351717) (lf 1351717)) (lf 119311039013061) (lf 9445746397716005191888) (lf 140203773386943)) (node (node (lf 15906218149) (lf 125356808634426) (lf 15906218149) (lf 15906218149)) (lf 14966972619) (lf 62129453998121) (lf 3244331)))) (node (node (node (node (lf 1122437) (lf 3211591) (lf 1122437) (lf 1122437)) (node (lf 12819226791) (lf 123159530176596) (lf 12819226791) (lf 12819226791)) (lf 132506252353737) (lf 109412288176133265261609034)) (node (node (lf 99516339658901) (lf 3473779) (lf 99516339658901) (lf 99516339658901)) (lf 1548349) (lf 123709622395033) (lf 69826572574767)) (node (node (lf 14832607389) (lf 12080021511) (lf 14832607389) (lf 14832607389)) (lf 125908377182403) (lf 69825498701903) (lf 7986667575)) (node (node (lf 56628540137507) (lf 13422362664) (lf 56628540137507) (lf 56628540137507)) (lf 120410282221763) (lf 13134550210374361710628) (lf 3162371))) (node (node (node (lf 684626317392527492) (lf 3375445) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3557187619) (lf 139652339056726) (lf 3557187619) (lf 3557187619)) (lf 1744981) (lf 1941613)) (node (node (lf 963853893275631750) (lf 3441021) (lf 963853893275631750) (lf 963853893275631750)) (lf 1135011022429913260) (lf 121510733373595) (lf 140203773485287)) (node (node (lf 14966579351) (lf 15436144742) (lf 14966579351) (lf 14966579351)) (lf 98530627489893313900199942) (lf 140202699612375) (lf 8255266907)) (node (node (lf 102816082665643) (lf 117659824472116) (lf 102816082665643) (lf 102816082665643)) (lf 7315628109) (lf 108203214782563297027211302) (lf 3244301))) (node (node (node (lf 927837191354318982) (lf 3342687) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3691307031) (lf 128658162139236) (lf 3691307031) (lf 3691307031)) (lf 12618104422856315822102) (lf 110016382146554406048989228)) (node (node (lf 50031738707987) (lf 327685) (lf 50031738707987) (lf 50031738707987)) (lf 140200551866527) (lf 53332555767837) (lf 13577312605488510992432)) (node (node (lf 1335331) (lf 1187894) (lf 1335331) (lf 1335331)) (lf 48933166964805) (lf 12986944728738600517712) (lf 139104060407996)) (node (node (lf 4094042157) (lf 15301640246) (lf 4094042157) (lf 4094042157)) (lf 7449747535) (lf 62129454243913) (lf 3162395))) (node (node (node (lf 10109040946669330530323) (lf 3506535) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 335897) (lf 139654083887216) (lf 335897) (lf 335897)) (lf 53332287332425) (lf 139104127590573)) (node (node (lf 2214830101) (lf 15301910628) (lf 2214830101) (lf 2214830101)) (lf 1614019) (lf 139103322218701) (lf 1007735)) (node (node (lf 55528357437477) (lf 102264782405656) (lf 55528357437477) (lf 55528357437477)) (lf 128107668971721) (lf 9445746397715736690848) (lf 140203706269886)) (node (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (lf 16040845519) (lf 128108608659657) (lf 3195187))))) (node (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 4228243495) (lf 119860189937736) (lf 4228243495) (lf 4228243495)) (lf 62127843418185) (lf 132506789388489)) (node (node (lf 1269907) (lf 3285391) (lf 1269907) (lf 1269907)) (lf 94905178124558541550665770) (lf 66526963769417) (lf 9298226494919463764140)) (node (node (lf 6241624093) (lf 16107044869) (lf 6241624093) (lf 6241624093)) (lf 46734143692867) (lf 8265136760400524181660) (lf 811059)) (node (node (lf 125906229436579) (lf 123155503644696) (lf 125906229436579) (lf 125906229436579)) (lf 8560262138234951729288) (lf 6778806307) (lf 141304358969569))) (node (node (node (lf 73735) (lf 3424585) (lf 73735) (lf 73735)) (node (lf 62125695688745) (lf 136353669906516) (lf 62125695688745) (lf 62125695688745)) (lf 8855446076609772716176) (lf 109412288176132714901618730)) (node (node (lf 7822230218758660702340) (lf 3408249) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8389107765) (lf 9150562459341049888920) (lf 69826438291503)) (node (node (lf 4228112411) (lf 12483354682) (lf 4228112411) (lf 4228112411)) (lf 7822338331541218279556) (lf 69825364418639) (lf 17181909224)) (node (node (lf 126455045701766) (lf 15301640232) (lf 126455045701766) (lf 126455045701766)) (lf 981897982156300482) (lf 130307497435301) (lf 3326211))) (node (node (node (lf 1417373) (lf 3359063) (lf 1417373) (lf 1417373)) (node (lf 3959840787) (lf 131956025983066) (lf 3959840787) (lf 3959840787)) (lf 1531274456545656852) (lf 59930565189709)) (node (node (lf 7969714099905612644488) (lf 3383707) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228341815) (lf 1810525) (lf 140203773452495)) (node (node (lf 6509830175) (lf 16644104312) (lf 6509830175) (lf 6509830175)) (lf 127007486189767) (lf 140202699579551) (lf 1711436586065690684)) (node (node (lf 129204361715875) (lf 128654940913716) (lf 129204361715875) (lf 129204361715875)) (lf 14027432133) (lf 130857454854342) (lf 3211535))) (node (node (node (lf 1187977) (lf 3490145) (lf 1187977) (lf 1187977)) (node (lf 3691421721) (lf 128658296356966) (lf 3691421721) (lf 3691421721)) (lf 999917878962077846) (lf 139104127639781)) (node (node (lf 102814874558611) (lf 1089590) (lf 102814874558611) (lf 102814874558611)) (lf 1144019321196232862) (lf 105181121531399715726917660) (lf 132507192107217)) (node (node (lf 3422871587) (lf 15033171985) (lf 3422871587) (lf 3422871587)) (lf 99135754527527676485877768) (lf 141302345490649) (lf 14093884496544902398014)) (node (node (lf 11611234469) (lf 16912449590) (lf 11611234469) (lf 11611234469)) (lf 7449731143) (lf 66528037642341) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 128656283091016) (lf 11879702699) (lf 11879702699)) (lf 101553901283135817486237712) (lf 1080992019110461640)) (node (node (lf 46732801122323) (lf 3441009) (lf 46732801122323) (lf 46732801122323)) (lf 103916399583387) (lf 123709622509721) (lf 69826572574827)) (node (node (lf 12684861595) (lf 16912523388) (lf 12684861595) (lf 12684861595)) (lf 55530505183301) (lf 53332690034775) (lf 8121147479)) (node (node (lf 1026919682631049348) (lf 131951596797976) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 58829979639883) (lf 7181459523) (lf 141304224686305))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 7583703081) (lf 123159664394326) (lf 7583703081) (lf 7583703081)) (lf 1745043) (lf 131407411765419)) (node (node (lf 47830836387863) (lf 3506553) (lf 47830836387863) (lf 47830836387863)) (lf 103916399665309) (lf 12765696389844770185242) (lf 132507192090831)) (node (node (lf 10805829783) (lf 14362001415) (lf 10805829783) (lf 10805829783)) (lf 8412670172896167501956) (lf 123710025195727) (lf 8523849851)) (node (node (lf 1400875) (lf 16643981352) (lf 1400875) (lf 1400875)) (lf 5167996997) (lf 129757741613220) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 3490135) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 29140480991253) (lf 126458870415456) (lf 29140480991253) (lf 29140480991253)) (lf 121510330671253) (lf 68727060930661)) (node (node (lf 972865490711117960) (lf 3506559) (lf 972865490711117960) (lf 972865490711117960)) (lf 8523341855) (lf 53332555816989) (lf 8855513644349823500462)) (node (node (lf 123705863954589) (lf 17046757502) (lf 123705863954589) (lf 123705863954589)) (lf 127008023109831) (lf 9371954918371161129118) (lf 141304224653533)) (node (node (lf 1053937981860438178) (lf 139650057355316) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15906480325) (lf 130857387475110) (lf 3326223))) (node (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (node (lf 3691323417) (lf 139653412798566) (lf 3691323417) (lf 3691323417)) (lf 66526426882133) (lf 139104127639725)) (node (node (lf 120409073901723) (lf 13422862408) (lf 120409073901723) (lf 120409073901723)) (lf 1597507) (lf 123709890977949) (lf 132507057856721)) (node (node (lf 11476967587) (lf 15704342545) (lf 11476967587) (lf 11476967587)) (lf 128106595147973) (lf 141302345474209) (lf 141304358887647)) (node (node (lf 12685025453) (lf 117660227125306) (lf 12685025453) (lf 12685025453)) (lf 14966989007) (lf 57731139051561) (lf 3162407)))) (node (node (node (node (lf 172037) (lf 3195205) (lf 172037) (lf 172037)) (node (lf 11745452199) (lf 139651399532616) (lf 11745452199) (lf 11745452199)) (lf 123709085556937) (lf 59930565173323)) (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (lf 855787295844155546) (lf 136903762026697) (lf 62129856897103)) (node (node (lf 14832378013) (lf 10201653272) (lf 14832378013) (lf 14832378013)) (lf 97926681079912863791333380) (lf 53332690001999) (lf 8523800631)) (node (node (lf 56628003282983) (lf 12080021544) (lf 56628003282983) (lf 56628003282983)) (lf 12175328519692063703115) (lf 55531981545509) (lf 1157564759124345056))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 131953275011216) (lf 131955757547606) (lf 131953275011216) (lf 131953275011216)) (lf 1794243) (lf 1071986469458493610)) (node (node (lf 84022336846697872777953286) (lf 3375485) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139100905971885) (lf 122610379350171) (lf 132507192058031)) (node (node (lf 12819095707) (lf 15301640199) (lf 12819095707) (lf 12819095707)) (lf 56630687899719) (lf 123710025162911) (lf 8523833451)) (node (node (lf 58827831861283) (lf 102266661453876) (lf 58827831861283) (lf 58827831861283)) (lf 6241787981) (lf 108203214782563847118798886) (lf 3227913))) (node (node (node (lf 1433759) (lf 3490139) (lf 1433759) (lf 1433759)) (node (lf 12148048020) (lf 138553498501216) (lf 12148048020) (lf 12148048020)) (lf 48934106488855) (lf 68727060930605)) (node (node (lf 50029725442067) (lf 1089553) (lf 50029725442067) (lf 50029725442067)) (lf 69823216672815) (lf 68725718605853) (lf 1974385)) (node (node (lf 1008894837821505680) (lf 12080021521) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8486466157489704943750) (lf 53332690018385) (lf 140754468831452)) (node (node (lf 3020251173) (lf 14362001462) (lf 3020251173) (lf 3020251173)) (lf 5436465227) (lf 57731273498697) (lf 3227925))) (node (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (node (lf 991285) (lf 139653681234026) (lf 991285) (lf 991285)) (lf 53332287348761) (lf 139104396091597)) (node (node (lf 2214830107) (lf 14362386518) (lf 2214830107) (lf 2214830107)) (lf 11880144576919061954627) (lf 139103053766861) (lf 9445818464107209818288)) (node (node (lf 55528088969251) (lf 10200875032) (lf 55528088969251) (lf 55528088969251)) (lf 128107132035269) (lf 8302034753247350751392) (lf 140754603065566)) (node (node (lf 15906349229) (lf 126456320278586) (lf 15906349229) (lf 15906349229)) (lf 16040714443) (lf 66527500509225) (lf 3309867)))) (node (node (node (node (lf 1220741) (lf 3227975) (lf 1220741) (lf 1220741)) (node (lf 16040452263) (lf 125358553464916) (lf 16040452263) (lf 16040452263)) (lf 8265082710607389065360) (lf 109412288176133265261609002)) (node (node (lf 117108525703317) (lf 3506547) (lf 117108525703317) (lf 117108525703317)) (lf 4094124077) (lf 136904298930329) (lf 69826438324327)) (node (node (lf 8117414157133615939732) (lf 12080701492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 117111747322053) (lf 69825498701855) (lf 2039929)) (node (node (lf 56628540203047) (lf 14227767336) (lf 56628540203047) (lf 56628540203047)) (lf 129206375243971) (lf 13134568226422339960868) (lf 3187075))) (node (node (node (lf 900799099506311300) (lf 3391829) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959873587) (lf 123159932829786) (lf 3959873587) (lf 3959873587)) (lf 1531274456747122756) (lf 62129722712165)) (node (node (lf 963857191810515078) (lf 3473789) (lf 963857191810515078) (lf 963857191810515078)) (lf 1135011022429913244) (lf 14967070923) (lf 131407411994831)) (node (node (lf 14966841503) (lf 15704342535) (lf 14966841503) (lf 14966841503)) (lf 98531217785703672605851654) (lf 122610245099679) (lf 8255266875)) (node (node (lf 102815948431523) (lf 119858847760436) (lf 102815948431523) (lf 102815948431523)) (lf 14027432139) (lf 131407277777095) (lf 3260685))) (node (node (node (lf 139273) (lf 3375457) (lf 139273) (lf 139273)) (node (lf 34638307680295) (lf 131956697071716) (lf 34638307680295) (lf 34638307680295)) (lf 12618104419557713690646) (lf 132507057873125)) (node (node (lf 10404224882845128286226) (lf 1089576) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015844126878) (lf 68725987057741) (lf 13577312605488242360368)) (node (node (lf 2617548835) (lf 12482723857) (lf 2617548835) (lf 2617548835)) (lf 48933703852101) (lf 12986944728738600517664) (lf 2089087)) (node (node (lf 4094009381) (lf 15435874358) (lf 4094009381) (lf 4094009381)) (lf 5302214727) (lf 62129454243881) (lf 3195163))) (node (node (node (lf 10134659219) (lf 3359083) (lf 10134659219) (lf 10134659219)) (node (lf 991273) (lf 138555109113976) (lf 991273) (lf 991273)) (lf 66526963769429) (lf 9298240007368016167116)) (node (node (lf 4093911069) (lf 15435874309) (lf 4093911069) (lf 4093911069)) (lf 13624729795) (lf 139103322218653) (lf 974947)) (node (node (lf 55528894308389) (lf 109961363914776) (lf 55528894308389) (lf 55528894308389)) (lf 128107132035209) (lf 9445746396616225063072) (lf 141304359002361)) (node (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 8781650092566125297862) (lf 136905372803303) (lf 3227955))))))
set_option maxRecDepth 524288 in
private def p1876667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c007843a9847160c2cd47c98f92013a54bca970e412c6e2f88c1d16361c82610c5ff0e4d307e599855e90cf21a44334c1d8e6219043a24c1b95aa187a60cc08904a9305e0a58bdf1826157a60ac29d0e912c8639a8b2098272d6c42f4c118d2a1d8a607caf3116d303636d88c5918a302e463888a981302840674c0796da1d22602cb6d0ec5300e58c886098031a345ffc5890b691eb624385f117fe1eb43904bff8816121c2ae47b18f62219a5fec17f15d92fee249872897f311fc3904bd58e6e2f520d5c1ab0db92fde248872a954b11fc5524bf589022fce0a5855e97e306642db4bef88fa2fb6205855c97d706643848b138b6e2c4c44c4801915620025f4c8cb10f322ac43c4be7919e211421f47b197861ec444a4be586621ed25f1c8491176226255bc719066e0c44454c459156e10fa3d6c7ad11512d765ae844297bf1c745ef4be18efe1ca25efc0b108b92f7611786dc97b70c4421f4bd98a6215ea5ebc7850e4d2f56347876297a710e40794bd186620e125bdcb7b0b352f3e276875a96a3052c5a84bcd8f021d62406c7810ead1ece3d9880c97971a7c2da4bc98a321d8a5e3c4db08862d0c3a5495592aa09a44ae4a95952a21ba5e2c40b0db52f0e20586e097830cdc2dc4bbf8d3e16da5dec30f0b312eee32287469773160c32383130b312ede2ff8bb58f161c9a5d9c08904ad2ec639f823f0e112ebe14e8252975b1dfc3ab4aab8b0618fc2f385988f4322d43d047bb8f76013a3f7c04315561fba5d5cb4f06c52aa619b840b0db6222c463871915512ea6313861f07660e4a5d3c7370d3e0b2c56c4ba5812611123dcc7b900852e8e424845e952f2a5c4544ba18126110a587c3110b311e7e58785988f3b1e7c3ce4b9f866e11625cec8c1108a110a5cdc311111316643e6c871087d1aa602786a90f9a216c44441b7836606dc25784ad01b203741c8838d15592e661648768905b22cc41642bf85f60f0419642bd857e011c15e4b978eb61d642818b2a972b068c2e54b938d6e2e460d185c8971f2b241d34b8d879a0c9a5c5c3cd06592e0e5c18b89133a17ac5054b898bea17a44d34b878d6e1be25c2ca170bde29925c1ca5f142217bc4d64b81970228342f789a89703175c2ec899c956713e45594b7f868e171a5bec7390ecd2dee561872096f31ce45b24b778df608543784829912620a25bac63d0b512dce58588a696e307cc026484785961d923dac7b5108e11625b7c74516db2c1c45b4b6b96d623925abc5d10c12180c5ab4b6b84d223725b4c6ad15a12d9e28c8b658e2e2d8e165876696c3146459d8b5f95f21162425c8ab10952d7655b845896b7231c4234b5995e621aa5abc8ff160623ea5aac41307a52d4e38785890bb62cb619b85b490bb0f6c59644418036005c22047cf90ba1ea602787a90f9d2d462058562969f21d44638822907f20fc45d88608883136c2204b4d8e261a943b14b4b81e20a6a5a4c67300992d1e583886a968b2c3c5774b03803600645814b2b8cee2caa5a1ca9510812d0634a8b3f8b0216d259ec5810b712cee28c87150ecd2ce62a28b378d8e1dda1a4c3490b8d2cd63b18b33960e217a588c77916221dea598c21d00b91eb63d68862965f17fc3924b2d87ba1d8a436c8bb10d92cae33c804c9653182c39245bd8d3e16f2593c7ad11511f7645987dc964b1d9c1f487648fbf22d43ef43e788b20f9c3b14b2385620a52590c2a10e912c7e33e804c963b1acc3bc4b1b914e2c6645d88b88f571eac45c8748962f122c3954373891a1e1c29a857d08ce10cc1f6872506e60d4a58ac01b002e1112589c7ab10ed2c462a386bb00b921163d88844961f1114438c8711126210a586c825161722ec41f4b09914a2c1e46388c4960b2bcc4524b038b021672401c7b510052c062fd872490571ec44154aff8cce1d6257ec4970e492bee19d845907d216d257cc84b1156232a40fc8a3103d2bde19d845895eb1e443924af3918e21d2578c3cd00992bbe188859c95db16042cd4aeb8f0e2ba624f872895cf1cf43844ac987862b22572c1fd03712b8e17983af07260c5c41688b310292b862d685ab079e19d40264adf8b5a16ac1e7832695a70fec5694add839618ea56dc5830c7e187a56cc70b0ec92b5e2c186450c392b5645b887f918e21fa569c22100b92b463c28776959f0f140f5804c959b071414d4acb8d1a293a564c3c50ead2b1e16e82db00b92b1635c87810eed2b0e43688bb114d2b0605a80b3158121ee449887a958306740cf8a9b9536000a55fc08908852af655d89da8f5f1ebc4384abb84d2269255bcab7108d2ae64e0826313b52ade3da883c956b062c2d74ab389ee0132558c2b5154d1f1e319863b03ee0f1402647bb8f8e1e8e02187a30f752abe34685b68f3b1e740014aad8006010c3ce8aab91661ee2554c8750b692a9e337866d00992a962ed872095471c5c168876495430a9c3a34a9f8622282254ec7190b692a6e02787a1116a1f1a54cc7c7009d2a5e3a28a958f5a22f2549c2fb0c612a46219843500212a3e1368a8d84fe2662545ca8b145e121c5024a8b88ea11e45044a8993a611e44eb427784da09dc4da45d58baa298453585d314f117562ea8a5b0bb6297a2eac5d50bce29a2543ca3108ea2932542ca85150e286423a8a1c950f11fc2378a2e950b289c51c846b14a9) (ReplayFast.packedGroup 6 0x1b4213423780da107a119c06d0845029e0368420803f007c05340a5803e0292054c01f015101ae0358232846b01ac11a415580d608da034c06902a905660348158807b00bc01e415b80d2056a569c1d515c90c9e01a8ad2817700c405d40bd806202f20d4c0330351069601981a4817f00c405f418f80460c9a010c021031d055e0348156834f00cc0d3432d80460cb2194c02306510cbe011832e831b00840c6418b8042062a650c01f194131761e08c5c857f008c15f4cc7823a142c662c04b0585330e462876499830d6c36d489387461afc31848839126220a65fc5211435220645d8880997b19a431883c10b5132ee09c82948ccb198c332804c9973070c14947c58f8a013a65bc1eb039d2ffe19b8bfe90b7147c3b347c18086216c3e04cb58a421162659c731196319043a34caf899a286a656c6f307961be2448c89111262192655cb19109132a614e8c88994f2db460e4ca58e5e1d1a3d0c7a1000520664518818902f22d440b4ca38c7e288a650c081021a02a264fc1710525327646286dc99371ccc64cc4cd0e89325e0588980992b2be45ef4c9383ce0a4a0cec71b033a16342db4c918d3e1d8a647c1cb052532363208a2299172c143904c0b8db621d6605887499131b743a38c87963222325a4c3210b511a0614d8293021e1f1a33ac675169119fe33f804b0d0132163988ada9903160438986950b6d31f62f58bdc98f708fc168828898f331e438b871d147931e64eb871513d131de4e8871d13dd31c6387871113ad31be537871514650b8e02480470d050b86171805705c103fe45e886309c21d2407f855e85b30b642948766981b30345514c6d816211ec22f4c6b8e0a1c1c620876498c70d441f683fb0de92f3610d81ce8a03140c280804c89fb13f427f804c9737145c2b183d908b12e5e024804b05752c463c2872495bf102c34685dd0c821b6a563c46b087d2b1612b825302320292499c2a113f1222656f80230b591d561e5841e88cb16045cd4045808a248c134891a808b2b144aa8785008a2c42049c47d111101163c2895518fe2b14232809308622b1c02286bb04261ddc29a8c7b162631ac37b86610ba224cc4da88e713a6276c59582b90eb62e5c26389d508fa1d52499c955158a2b1c4998bb184d2266a499c78512aa31fc56284650862011435d82130eee14d463d8b1318d61bdc11f82691265226644c87089267198431e842912652c4e302837393ba0d4e13489a6808b255456284650f0a31fc02e8547027610cc1a98467092601145eb860518cd0116562895500ba151c232813b0f0a31fc219835308ce124c234842902620dcc56380451523260413e899e808b25543c28c7f08ca10c4562805d0a8e1ddc5b48c6318da2e040d48c5f0d162f5c3718bcd023a141c022804b152207440b9817518b20c445068a0f13d626744e9871b03322c4c5d8475598be18f43aa86770a0e046c12c817518b2166c188886b141a283c4f589d3118e1c6c44b8bb098c71e146314c6d8f0a131c6314c67931209f44d34ae784d225ea499cb8118dd024e21884650f0a319c49980931272122e302872681272b144aa8785162211946338933158a1e144aa8ac718ee31f4234848b09261d6c5e684c70ce2296c5208a5d13ea287c4c485890476024c221883d118e225c573871b13b9119656289550f0a1acc3c08b2f0bfe1de42a384650b9a2cc60198b3098cf2b144aa87850cc21ab45e6877918f20a2c563863700122e3a499cac50f0a2554499848b18ce31da499cac50f0a2554499863d179a31f4633cc691902319a499cac50f0a31fc4aa8c71126631a635d82db0ef124ce634893318cd2b162a28ac49267317c49e892b1266250449689230bae31b2638cc7709161e1463f8c7d179a19c4330863d18422e046384c778f0a31fc63e8bcd0ce2198431e8b2f0e4a174437187770a7a31da641c47d17b531fe2488b2898fb10c463e811d0f0a255463c86b90d761acc63f804b190201742a3877b026204ec1b984290a0d3206139891a98ff31f408e824b057531f63c28c6318f131a611d823918d131e63c28c790e4d31ee37986f90cee107a63cc78512aa1de43bb85450a8e14d429e85d10bfe18143058c6b05be084c37b863d0cc231de2148c7198e231d611d823913a131c66388c7384c62772638c27318df266462f89a9133a268c4d5899f18db1c6c1888ae70b321ebc44e4c6b8dde107c1e4875698d327444918c6780ba2b1c2a3877a98cb251c02e4c63901a1b8c3934c61898a0c0c1d44c5f8b02160c5334be38e3a2ec45f18bde8f8b22cc3e24c5d85f60ea262dc5b516b216623edc70917c6116205bc04f016e1f2c44387da98b310fc438859c98771c6461d4c578ba60c441b18b0d087d3156304872698a71dfc3bb4c518e6219143a24bc98e5e2f22627c72f0e89313611786e08e970a743a54c4b8c9e0c44624c745188f2d0c21f484191562102622c6bd0eed310e438859890df22ac4374c4198822332413c8ab104d310643d85b4987f1cdc3b24c3d8b02193c58748b98c9e22ec45c47818f021acc3bb4c3b88b216d461cc87b10992fb62398bec986f2fa43b14c358bf6172245cc8b90e8930ce15387489863224c4484c2f866e30b6205836298571c845b9843e98530b243b24c238c7e308a613c695066e30965af87628877)) (q (ReplayFast.packedGroup 6 0x124467d4d6994be1a3c52e4d678b0628d26b2c6090e49358e2508cfa9ac309d44bb4d5f9862210a6aec2631331356e00480050065356633585ae9aaf00e41b44d558bf216aa6a9c65108121b6a6a8c17f0b3d353e55387589a9b1aac2e34d4b84f226526a4c4dd09b21e8a6a3c311108210fa6a2c4d90809350e20584890ab92e862408ba09a83102c34786da9a7f25b449d87ba86bb0d741ad855c9a7b065c0c98a9a9a7710042ae44cb89961016202855c831716b42d481f503150c76333831d0a021d5a69cc199156d2e3e538840b141d0c7633e875903e607a42d786330c720c741fb8b8e9a6f20b43dc4d358bf6181468e840b14d134ce41f843e9a63219c2ae4807900e21540db8286966b1a5459a8bee9a5f26ac13289e09a5b04742834d2b834a003c0b688889a53304c5f64d279a4e28742368a089a4f11ac2398a029a4b2be43b14d23936609cc4e74d21932e09a44da4d1f866e30ea68ec5fb0c12283268dc337140d34662c4869f102623243b14d178bf61c9a68ac3fb06a1344e5ef89e29a2317ec2e34d0f84ee272a686c22f1785342e4d38273138534264e6827b94fe09ec4d84d0785aa0b4c3dd4d05847e339a681c9cd04e626c2680c273136533fe24c872899fb0b1c4f44cfb8c061c9267cc06500c2158a67bc9a304d2276267ac3170006206a679c23f136933c64cf8273137533be4d08273137933b6407887f036e187a675ca2b0e2a2862674c92719cf204c4644ce5805a0f7c19f80031041338e301872699c31364189843e99bf287450d850f1431337613b89af04e6272a66dca81136609ec4e74cd9953220bc1ca4cd79262335639d873913e1334e39d893099a333446698a3f0a4228ba669c5130a3228b2668ca59147a143c5254931929624c2667c3ef07f20e22666c1cb0d01332e20484030f7533261ba83790de9320644b826d113931c64f0864513b931b619285ae98d7086c10f817298c7068c2e74c5b839619943194c3d8cca18c25e3c05b07ea18ec46a81cc977f1cd439889f8977731c43904b41931e31344bb4ae787f20d5a565c7330e62291255bc5890e262efa552ca51099a29124a7c9311296249c38989de92970b243b3493d927a251e53b864514c9251649389e317aa27824a0c68d0c3924f653b892b14c924e662f89358c8a1662498cb6513a124b6434880b1257160c2cc490b921629c43228a5e924f1c5c168876692470ff4369854d80ae15422a4c54d00b2152248fc05500a21542376c6e90dda18c248dc7350e5e280248bc13d017d019e5658a50807b019c01e4915921e244e4cc826b12ed243e13e8ae6921719043278a5c921329342668a40920b1ccc39a89f091e7002c4794901809203ca47ec0350066173a47cc63111aa1a22469c16f11a523de2e989a891e7026c477c25704aa07cc0c648eb892e238e301872a91b7125c46bc6090e55235631881eb0c75234e0f3818a918f05f457648bb88d62f1a45ac46d156d22ce3868aa49157174c5a048a38e622eea2dec7130b7900464848010914323dc45a489f91e622ca44ec8e71155226e48788a2913323e445048979216227a443c913113921a6482889a90af23bc44c485391c6225a428c8db110d213e4808868901723f442b405d91be214a01fc8eb10a100be46b884e803b0074017402591aa0092009c013101500f600e803e804f007401e401580be009c00a400980120172003c00700b90016002805c8023251400848b592620042459c92d002122ae49180109147252c00848a1926a004244fc947002122764a780109137250400848999256004244bc91f0021221e48b801090d324f4008485792720042429c91b002121464938010909f2454008405380a60042028c051002100d601a8010806700cc008402f805e0042012c0250021202e469801080ab0154008403180620042021c80b0085000e40580028fdb202c3f6404f910e013a3d3c8870f4d20ce44388328f7f228c3df47a591461e923ebc8a30fad1ede45187b6849322d4124482f916a20ba3f9c8b50fe51f5645a87d48f8722cc3e147f191661fc23fcc8ab0ff1204e45d889885ef22ec17b48119176214a402c8bb10091f9646387e4901f231c428420d901e083203ec80f00f9202640788088f9721a43e5410990d204223ffc86910ad1ff6434884e8e13228438447fb913e1c223fcc89b0e111f9644b87088fa3227438442f790220bda3e5c81305ed09263fe82488f871fec12447bf8ffe0922106c7f9041904263f2810880fb1f4403e404f8f96013a021c7c300851ef63de80428f4f1efc02140038f4e000a3d2c7a50005178e2f189ac836f1cfc0db4bfd8b02316a232c5d708c92bee38c8afa958300a45604bc9806a318a5ccc70118d52e362ee8c3c85b31c5c16c4b8b8e3a31b25a9c71517912d063898b4095cb1cec5cc4ae38d1a2d4a2dec5890b792b662e98c8095af17645fe414d80c20532551c73b1545060600c8180834300ac0d0433d805a0cf21a0c02d06810cfe016833e862f006c18b440d80362b8a18ac01b062900ee032840c802b005401d441180ca1042207c065081d025600b80948eab1cbc55044278e5e2b62212c73115ad01b603687548047008c5c6442380462e2a210c06d08490d5e01a835686a300d41a84355806a0d52195c023065500fe017803e883f) (ReplayFast.packedGroup 6 0x2b8646f8ae0956b237c55a404d91be01323e3c8df0f8d2a9e46f8aa69563237c5584e6d902a0c5a6e8cdd1115939ae39c85210ec539a61e083a69ccf043c0794e658c9e2bb2731c1e70399398634887c89cbf044407a4e5d8236095272dc5190ab9231e3c187568f970a9c3a6439795f60ce41cb87ca82ef2bb446381769cb305f40bbc17715592dce5b984449caf1b047094e558d7a1de2373c6e70af5394e28784589ca330c463e4e4f83560042726c52108b91f0e3f2807502c61f0a725c2cf0f75392639c85210ecd391e287845c9c8b136c21f4d798e2a35e2721c6c30a821df2720c77d0dd21dea71fc8750dbd1fbe11782a7191106863f781a09c7b090c4094e3b8e62373271cc47117bd38de26887330e9138d626884429c6708bc20586de8f6f075c55640158f6e0052718c22105c938be0e482db053538b6293833308b138ae3478c3e9c5304bc05f4e2784360a6a712c64f0e9908160cc82049c471a3c6424e21834a173a70fc4e30e8938761f18e1b85e60e4a58dc0b508b920862f58820890f121c58d4e198d1a16245f5485b8e760b5442d43b7876a0edc21f417b82f61e92612c5271849385e298877a9c2b143c5f64209841207843dd4e13839218ca2cacb190e8a2c2c4098595087d38463978c3291cf02ac0a180c491bf237c13488e69c1f172c35b81a49c1b16142c3879c9c171cbc34a8c889c1315ec39185769c0f1fec3fe8b8a953b0cdc2c48a9c9c0b033c065812f02ad380e5cf8c1317dd38062e485cf1bff180c1a84dfd8fca22da6fdc589187537e609b82de9bef055c0624cd38a32334a5cfc719173d2a763468a9c9beb196c154874c9be719ac334804c9be3028412a46878092011c3434def987216e26f6cb4f06cd2a6e19c833b153537ae15b82b900992bc63ac8757056e0ae45784b718eb21d5c2d5811d16e1081643b85b683730a540f4829a82cb08140b281b89bcb0a5414c8219196d374e11785f30dbd33062f585830d1e1664611cc7d12d321b444648218b06374c61147eb95ca231463e4133826601a22aac3af06290c3e6e9859885d325a400380051131097e2c38201847a1fe20eec587047a204a0d5c72f0c9e16042e987130d2a06ac3b281dd0b6a21dc43c8b19111e1d1c17486dc83bb1a54389872f03561d9410087630ba6160432781dd111e2234437887916322bb42cc8b0315b21d143a383b9020e077c18787f904be256a187c02d1bc9077639786950e2606ac3b183e503ba00b43b282010256174c2c0864f00c61b6c3e287a9106e208418785990f5e22fc3a283b70aaa00ea187c3e505e20ed419e8519007506ae34a85d30b021cbc32788cb119223344378879163230c4576859916062b640d587450e8e018c0ef815f0772041c3e087eb0eaa06020eec6950e26174c2c0872f0c9e07743b188cb119a21bc6188cc10b31077619b86951bd61a5438985d30e5e193c18786dd03ba2c0c43587af160e22fc3b282e90e8d0c3e01686950e26174c2c0872f0c9e223c446888b10de2c645838aed0b322c0c3a287470eca077c1878107040237963d18de49bd7174c0318965111e21bc5c6842912c5077601686950e26174c2c0872f0c9e1b6c36e840706b6166443587af160e22fc3b287450e8e08046f2810703ba1e8a100c6950ba6193c103820115b237a643a86dc9bcf1b1c3be4de587ca04ac54c4aaf8b122aba6f1c06500be0da44b04de18a4228c26efc46f08b9309634d83331849377632786da9bb722dc40784ac9bb320244614dd7908a1fea6eac1f705751f3e2f58c228a571f3c2954c2382fe308a142c2850ec9374e3d787d09ba330c436d406380ca018c36f42d38e760b4c34e8764963f19ec58f4dcf805a00a422f4dcd8b12204a6e5c03b1b93010c41d4dc78c7e16626e2c3a1014d370e2398b9e9b8317fc39544df9b7e13843dc84df0caa1d12270c4e1054a1d22115c22b0dc1101643180ff080a1ee26dfc2a30cae1d1a0d5cad90c9e06ac57641bb83760a1a6dec609064616b26ddc33706c51ede3db87bc9b6736cc1b147e788120eec36d4619829204142af414d8fce05320b5c16b0c3136e625088d69b6f102c4ce4c4184d2256a5a6c5ab0b5e18240c746a5885210ac66843358d4a0cd46208b4c9b6b08ac32b86dc999701946654db396b6208a6d8c0cb019a044c0ab43498c060d226d7c81d0679252e25088e289971cec4a541458ac6132c0a287ba98531cec6144dad8cbe16a26d5c5af099f234c31c40d9899e0362080c47308162fb4080856281b303642574da9902212ca6d3c03906c91f9e02787e69b4b199c3ae4d499a922a626d1c6670b5d36860d786329b3f0a8c3a381d9050d32be32d88c6846f0efc11b495992b20014004800710a5049623a8a3c81c3136c6574077824a01dc0704d9d833216ea6cdc12b0a2e2a626ccc5810bb216726cbc00700b9365600388969b272304433855e880b137c2024d91952a1d1a6c7c07108b9363634f8a6a8c3318640dd4d8b80ee11726c4c08f0885361e43d87d087cf149c1f34d858a4e2d7c5a64d839aba34826c0c9c90d2a27126bfc9c70d1e27226bec75b0eb219f45594d7b8b0e16143d04d798a3211726bbc69f14a135d6529868f14a135ce0b881cc9acb12846b24d718fca21ac2cd4d5d84e635726b7c86117dd35b6188859e9ad7))) (q (q (ReplayFast.packedGroup 6 0x3d7e34f89c69ebb1ae43bb4f5b8c7a10043784dc989b6146445a846b0e261cbc46588c9119e21044258b1910ce10fc2218459189e1d2472d831302060cec32d8dc884c30b4411f82609eb311b46254f57814e15d2602c72f189e1c5c60247f38e5e313c5b68b64854b06ac4e441fd8dfe1bf42f48ea0804f0e041c284a1004d075e6148b6d1d7105863988c0518a1042626d8c51117e220c6428425116e203c61888bd10de230432285830e623a845dc859b0db61b74185816103ae100c0fe8ccb15321fcc41787a115a60e4c06e808d01b20a942ac81089eab31f44cb4f5389361cb27a8ceb91e9f2db426546a9960e203c3b38763095a082c1f186a89e9b132c4db49358b0624d27a5c3a506a13d2618883370bae2ff27a3c46d08c933ce67989b69e8b11ac287855c9e8737f43a24f4184ca274279fc9f502fe266a79ec13b05bd3cee4aa80269e73011c2854f3793f6193c4fa4f35936a3cce13589789e6317a4188847d18593cbe2eb85d314213cb64e489bb138a2e344dc4f2b9a5e271a794c9c904ea263a738c9c91ce22712793c9c304ea2622070c0e1143a134451f4c8b8a36322a792cd871801032625080c89e471b0c3bb4f2184d226c278fc46b0ba60cdc188840b1b662e7a78ec2210d9d3c6e4aa80070012001444d4f19843e356a78bc27512f5356e4aa8d5a9e2b03843a24e659cca2712789c71913bd399613989a89c7b1c0471e4e198bbe386226fc73509bd330631f8cc09a331c4c68c49398c2624e25e5c5d31cc91b363898bca8d972554086804c8a131b2c02d86cc8a0b141402485089c7b1c1c71e4ea78bd23a9a70cc71b1c313b9e3278c8898931cc46244e598bd23b9a6e1c0191cb1367e38c8dc2953700b454d4cd38e2a334a69ec7351b3d346639b8d18991700ac69e49458e762512386c68d19150f9e38a83e68bc317843864d3f91fe34fa77cc7151df13a5e2c18e969d831c547604e2d8e2a38b2270c73509c136fe39a8dbe81b31d0406c4d4588fa3512672c2f519c92f1e1fe8bc6979716245e54caf8bb232ba749c5dd15392c3e2c18b0e9c9b1a7c7494e498e2a39226efc7151c991c3e3878dde924f1cec4934c7b8e7631ea2aac6bd0b9d0766179855482d707640b54d73842e35ca731c16f1cc53c464aa8007000a00244274f0d9e1a26d2787c08901913c3613989989e17312c4e94b7f96fe3c264aa80050012001c47e4b3192aa2cc26adc0071ab5306614e8c189e0f136c5634f058016061c5624f0386a206942e54f0185fa10a40c747b58e26146419b87b506c53bfe28984cd0ab93bf63bf87269df70c0c1d34ef98a322f526a4c6991a9135062fa8d409def1cbc5b34ef582da0692779c5fb0e553bc60b7818c9ddf0ac43ae4eed839618ca775cb0b087d3ba600781a49dcf0c4426d8ea082bf161c0af859a8e17179c2c1863f16f5081e38586a7084e081c76f4ee597d21daa771cc070ec93b8626d8c4e99571c5428c84db08b232ac6274edf8b0216da76ec02102e535e62358d789db719142c188a30b360a740ba82529db305b40c64ed78ca61ee276ac68f1987330c63e4ed3899a2de45b68c4e96f3144c5bc4ed18cc21d5a767c84b11962d9a766c521173d0aae15584e50e913b2e271830d087d2bc61148af09d93195c11686dc9d8f0cdc3dac7b510453b16172817105353b0e05282549d8302bc294845c87cf2d6c58383e6952f193c2f38a969d7f0c142d44ebd919623244208b19087e3aee3a28b75860a2dd275cc73505421d1a1f4c3db07d21b6a75bc17515d93a0e0e6863a991717742c48e8295c71c84561859c8e1b1c3423c8c8b15c53ad607882989d6719142cd4eb181fa37266e4840e9d5f20e42074ea18c9e3a842cc4c498c823122756c4db18392c3e2f48b0e9d572b7c26d8ea9911a2c6460e4ea788160c4436d89690b313a965f487649d47136c23e84649d431ebc45f87449d3f21b442442d7847e361a106cce71c91065616b869d044e06541064e9d819a033c03f80be9d370a844e84e9985620a4a74bc63f0c393a564e88a011a7227e2749c713187d3a460e586389d13095c12981191d113a3e1298e8d855a0abc0264e8b84ae094c2d585ad02320f3c744c1f700993a1e3a287490caa0a943dc4e85894a009c1c24e8388f6347a587c63f161d3a0621c8437113939fe1e8811d0099013e4088739095a12bc3b383e3024e01cc07c820b009e1f2454c87e30f4a35ec06f8245102513fe73d84ff09fa2cac73ec2b30eb139ee3ad8757056a2caa73ccaa705721d6a5dec659177933b639e8cec92bb257400380050012227273bc01b0032167a71ece3d04821e924a8c043110a197204dc09b014603d2419c39510661f8a428c951000e002400288509ceb102426c8e5a9ce7052426e855e803f020c00f4e718d1a271a280c9550a0139be1bc802295e308b43dd42f185e2116246fc8df15e137ae46f8dea963f237c58f4df391be37ca6a7c8df1a9d2dc646f8b709afb237c6be4d5b91be356a18ec8df0639316e46f8c5a999b237c666405391be014a48fc8df123d30f646f8c3c80a3237c028403191be00c202ac8df00a900ce46f8032806b237c01a48fd91be23f2280c8df0a0119d646f867489fb237c27e468191be1a02332c8df0cc92b1646f8ac49657237c5954ab391be2aca567c8df159d) (ReplayFast.packedGroup 6 0x1e5437b502f942a40bc53d503d94fa29a453889ad14be278c34f81991ef540ee5418a3b0a32295a804d009146140e65278519146540de53e8a370a32294a81ac33714691c363868a3ca06726a4818c27d131540be5418a3b14ea295c5368f6d1d2540b651b8dfb94fa29a453890250d3e37ea815ca7d14d230dc5385029933a409e13e897ea04b29a419b8a108e1b285c53e8a7714de1c344ca50238516403213dc27b1ec131be3898c6ea043317c52e858914b5407e02c82e4a03b2964515846b1479406680c8a3ca0371cbc3988a76a02f405c53c5013950a404c53d8a8314fe28ec53a8a5714da1c4c3908b091df1404e54290052026405480b8721114e22945858b0720321cbc2138b3b00cd406652c8f071455405e5398a272006295280ac71918dd404e53e8a69144a29e452987132023136c615500f9d2214241ff500d835205ca805ca390a322952092ca59024a2a02804c51914993e2626d8a4c9ca328e45188a37155628d213dc05b001e1504800827b1ca218242d285fb035210ac0b9818f05220f042624e518856003c2a0900104f60afc1958ffd06f21dc43944d999b3239444c08477143939462358471130d36665178a190902260a5eccf8917b210fc62488431356394452e4bd989b62f645268c7d12d236627c4c96d127623fc5278a671f12296a803ca6914be2894529858109b63162802ca2f143228dc51a900389b63122789cf130e3a1c6c5194f139e26275a800cffb07323ea43ae4ffb898a0a343ae427b88563fec2d2854100b609ec59b81a902e60a4426283f70eed343e4e989e313c2277c56f89da890f136c243427b8b4a150402d87710f3610c47ff837906de0ddc2fe83210aee0ffc0d483a302e60a2c0df804d02260964687827b04ee27945358a73135e29e411c87311c313ffe2d2800f031e0f041e384c507fe0a441aa85c302e53fee2a08ffb166e18325ddc8a71776279413389909ff7150400787711ff63ff6215832d06560f1c1b783fe9ff710ac15f4ff9856a01327fbc533026215da1bac375078e063a727ce4f10153fd61e88630987b01341d08c3c9fe718cc33186651ec73a347b142618e2e09827f8c63f0b060c3a7f7ca6d09a2290a7f6c33706c620ac3fd4feb807a033a7f4c1970d4616da7edc0071fb53c962c48f248cf30adc33c87589fcf1af43be40158292052c00a4c47843a0692546c311188d1c463888a8c9fcb1f3c31f8c229bb337641444fdd9fb23f727f1cf190b953f8640f87bc9fbf084c37b4fdd827e0ff41108fdb800a00244434fd987fa04fc11080069faf08bc6444fd58012001400388a09fa7321c36e4fd18d861df27e7c3ed06a13f360c382569f9700f40664fc9934e09c44ee4fc789a212c26b9c63b11aa35ca7e2c4370872213a7e1c7270e5212843074cb9856632e2099c57f026615d27e0c73f0e7a27c27dfc4970c162c427dec4c9062234cc7a24c378d3e30dc55b4fbb81ba35ea7dcc6690bf634442e480d502e218ea7dbc23f13ad3ed63ad87570cef19dc6f54d158b9234542e54fb39e760e0a0e3c1c7000d3ec613e89829f5b173c2e485fd06a131b636487788897112c15b82b918d9112e12c8fad08962c7c3ae4faf853204dc07a4fad814609627d5c5fd16fd3ea615a82b300993e9e3ad8757056a2c7a636c04d163e31b27d2c2cb13ad3e8e56e8633156207dc1e286889f430acc28044ff8f1e13fa7cfc5831146191460d4de78a72379a7cec26d13ad30b61888c2c9cff18c431c821b0d5e365a4aac9551cfd3a264aa8e889d1f25547474e8592aa3a1227fc95509fd39ee4aa8e7a9d17255474548df92aa237a6f5c9551bd52c7e4aa8b1e9be725546f94d4f92aa353a5b8c95516e135f64aa8d7c863b255418e4c5b92aa316a666c955199930f64aa8c3c800f2554003400592aa0012004c955001119d64aa867489fb255427e468192aa1a02332c9550cc92cae4aa8b2a956725545594acf92aa2b3a570c95515c10c9e4aa8326809b255402647c792aa1f1a553c955154d2ac64aa8ab09cbf0a6414981371cbd3e6e4aa8d5b000a002400380350b9918d649f8943126e197c31a44f192aa13d4278804c9f33143c5cf4f97822a37c27cac46f0e413ace2c18eb284b725546f5825b0eb136564aa80091b2931964aa85410a863192232c64508c93e4e1658a7c9f23276c0cc8a4e879315e42be83c9014d02ee21a80ba9d1b25547464f8f83e63e3608e82c084b707d412d4f8b89b631427c4c73109b604243a281470a36364a013c9550c06009a7c3c955154e18ca7c2c955056a0acc146804d15660e8426246e78dca1b9a6cbc9550012365a5ecc4d109b6268c5ec89a49f0709b44ef4f81990e1b6a7bfc429086a029265dc13f19753df610f81a49b6736cc22f47058e0a38f27bdc7130ed62fa476f4ee58e261a547728ad89ef30b2c3b54f779eea10e421b889b0e5e221a7bacf7515061ccc5254f758e5e1ce45244f7394f61cbc53e41cd8c7218c410d81cc9ee325540038005001200fa7b7c95509ee13e46f58d4e9cf3255473c87569edb21f43fe84730a322e7a61cc519184d11ee0cc85e50b71118619b847b0e323a4c61c846081ab0fcc17f83a680fb1e8c3d0808d01aa01f27b5c6c90ef93da62fc85c89ecf13446274f658bfa17227b1c0e905313d8602c805b05c9)) (q (ReplayFast.packedGroup 6 0x41e44d2509f942e11b451e509d94ee285c53e8a3d14de0cdc2c4868d1875369e19b8da6a1372a045398a13147229ac84cce4d066e2fa4366509794ee190453e4bb197622742230ca23143227545018a21130211845125003886e10e444d8869113e2264450801108d6400a84ac4370872226c44f88992022225a849c05918ba416a848c9c9138a26e44e089c71d5626ea847ca830e2629b24c8c277132209d44e54635805a18d4366893aa11b046421b843920e6014416f42e788560b9a845cc5d05f6015279fcf3f136d42265058a5d134e29346a08a5e9ebf3d7c4e24bfd866e2ff21b7c36f20ff0be41a8492d94ea1a7c53642e785ce0afc4968ffb0eae1dcc83f905b05c924b683f81191259421e23e8a2ea10b36544ae82711b2d24b615f905b060a1744841895d0012001478d832b113e21a440584310c8a3f54496871d10d61ebc57988ad1f2a365430586030022365c788907983322aba480ca7714fa41bc51e8a6f142e21ac5798e928f9b09b44ea42e7857e416c08c907f0f9a0b9c15f905b2106240483c84c48f9b0afc82d906b0ba20b9c15f9083060a24043e65083886e10e402a47cda0861314004800516623c6c21887750a62227c45082e910d2202c2e7846b09b61f3449c490180120014480832ca10329945158a77142e2a0c53e8a590b06396283fc11920e541f683e873b0e6e27e283eca010e7e29da83bc71120ee2a0283dc71114d61c4c54050798ee61d5a83bc715147141d65df89ff0e7e29d280bca85202e29fa839c4370872014a6e3ca6314ea371c53d507192161d1a241ca0f0906288a837c93d15050cbe1bb83c7065d41b67ca8a228583012402582c0a0d70dbc17c832aa0c70a9c4e1505da0ca27a438d8a6e823310ac08c505584d226aa81ec64119111186058846088ab242c82e8a6284f71c4438b89e4823309ec007811908aa16943808ff7000e03bc09f84c518ba0e840e5818f0c6617f430386d29fef08743cac1c502e51c0616d82dd000d115608c827b001e0b1418285d1065a0afc195804b078e3a441b78455027e3f640038b31038a0b6c63187950c1641542868ff7168e1434380903c9fef2d1c8108ff720b21d9c465886f0b32242c82eca750c7e29ea3cac13f000e084c16d81c516621e5482aceef1db91e561628e91168e3f643ca817502e5115674882c50ba23fec26280ef052210c40038b3104420b6c0b98c6318de05d422a860b1fee406e81090590b3a406c4358a7520aa29b282cc9a714b629744ee8e4d17d234e280dc59d10d62c1c80d90071351406e0d58e4d14e1401e5348cc114cd3fde4d98a8314de29dc53e89e9127a06644358af3155d36364ea8bd984d2267a22acb470ba211525a3d01b168d1156831902118de401c2ce8ae310d62c1c5798bd90ece3e746c6845514461b345104bd984fe26ca08cc27b20ba0ddc1b7837b06f20c142e88bd90b4a17f419086090c0e416462e9069000e3fdc09f9069000e04ec233811905c12eee48d873b13fd18be3b38765206e1a5481c4119a0d2001c098813b035205cc0e0862f009a1ddc3cd875d1bd6046469080c7150a2eec5858277144e2e944c85069844208643194bd984f641741bb836f001e0c1419682bf20b6012482c8007044218c45ec82e0a0cf419c4d98a8314ca29bc5008a7714fa08bc34682a11dcd419e48d8b47968e2a0a380c70120cb1c4c38b89de8e031c044d98a6f14ee38644f4506395862a023cad0210a1a174430686f70f2a14b463790070b3a21ac583876720bf26cc13f8a80a00f31bc50f8a3114ca36366c6846f15852f6600580f3098a001c10982210ee614c429e86f718c6055c3ab81750ba218347e190211e262f644ff8a6314f629d439f863f20bd2f666cc90211e26242c5df9007200a2f6482f9061933609f44be4bd994ba287c52d868d17b1417e187823f133209f44bd505d801e0cac0c785a50782416682c905b827e04dc2625059800e2cc410c8172a0af060c0264a8b9516284c51c847314a941565838e4c978331bc51e8a6f1782285a56fce9310ea2b7a829c9c5137a271c74989b884f709ec828c05b00b20b7a5b9cb730e41413e06580cd022602a2826c5890b6d411638890451471412e51185891441412653f89b104e2279a7c8cf911349411e51289c9174a263a822c7110e3229aa7c4cf89143d410e2a084c4a08326c44f3826f132540fe4d9902393d209bc4ca4fffa0423ffa80aca5d1462296c50583370d993ffe2ce8939138e05fc4d54c6fa02a31bc51e4b478e5e1cdc53a427b885609ea561ca7314c229ac53f8e4d168e24e2092ca81150604943888721158624f26c6d02120921e245718d8d14e51e2652e869f14b51ba63c4857484f709ec00786e90c16181419546e984f6016c02c86e91ffe0b92806ca81150628ac8088a58a0031c845354fff8c0e150435c84311ffd1ba613d805b001e0cb415f832b00960f1c30090470dd214bc1fe903f07fa016c81190409ffb271c13a898c8dd3003c13d82bf208e1744182832d078e0cac30084311d2240841bc82c5200213147fe82910d161ba42ba8a85201a05d48218c6f208a406c824c765119621bc593859d0e422982821ca810e22410a806c05b2019411e2a086b91ff940fe0108eef207d411653f8ae314c5410e5408ae314c941063ae903f80d6) (q (ReplayFast.packedGroup 6 0x275c2058dbaa023274c5cf89de9b77274c6dd89de9b2b365400382e920223c6a886ca21143228746cf8a02a21731ac839510999f2259a883ca8f0899441651784db1431440e16389d4a2032dcc0828c2aa1ff08bc4d350fd9e12318c47e407f80fe00c287dc53321d943e626d8a4e81e703cc0e383fd098943de318821b0c7143d64fa8aa313b943ce878869513c6249c4fd50f193ee249c4ef4e4f800a3c6c78880071c9e3f6a877c0570da503b607680508edf3f9c4498e550a861dbc2aa8633042e3c22876c4c50aee04b4079447588aa11d2875c7930af604b403450e993ba06ac4f14475950a405c23a8721114e21b46e385991f11439e1fb8c5ca1cb0b2c4e850e38582094a679c1c70c6507060e0863898eb31d46794e29946a29446b38b3a926b4374168893491e7033c4798e29019541be5328a77150641bc54a8c5086ef0de41bb8574a1c327fc5368a7513ce1a7c5514935926a27d286ed0dd13b924d649a89f8a1bb2784638892aa1b30b244fa508d859227fa809c69f1851359e16489f8952f13cc21149fda11a1d246288932823310dc08c479989ea1d945f4879889eb13d434a868f14cd1e663b288cd18621b7c5348a11146e2ffc53844f594d21a7c53844f1a0a6303c86742358a5e0ffa08cc119079a08d427885a521b113c608c83cd08560cb211ac437046907e610c821303f1113e0e18638889b26bc13489e486531cbc54b423582320f344fe8235089e13c4194844d19b913a66b38a30889b3a3485a81e703060a6407780f100a60b92194c9fd0232113411a82dd06520c8c01e84e909ea055c22783cd0b4a404a133c9cd13ce099c4c94329823208d427489fd09ea0b740ab84f1089e11341e6832906f6404c3cc81f304a9404e85a8799819e264211ac11913fa0f342e88423004616942fe8607046a1e64277804d202642e683481c30c6618e41d186d2a0270b1474790b88f33108c1828431087212e43cc90691d2218c402a86d28f330b148098ab305661e646be50b984ee41ec5408a73135e29ac53c90b913c90a064f0864113c508d608c84230046181c2fe837b0b4a11344fe83cd060a17442188281046a13bc02690d7838612e431c423585b608d486b90dd1e262a1425c8e91212943765598f85038607e2140c3cd050213b47479049139709dc53989af14d629e44e587310c821a343f742819e260b6c11a82dd079a131c1828a85087212ec05f90e121ba413c5598281056607e40df8896a1c30f3474690c90532013486fc1bf190143762858991022e3a72737c4b50c620ff4369444d889a39ba4fec9fd05c1436e20587b4950f2d4c4f749fd950e169408c83cd086e27f486cc42b1699435e25a87750c6127f64fe8a8702320f3426383050ba210c421b90d709de13a402680230bfa411421c84b90c72070444f88972182228286bc437085627f454385a502320f340118e6f06f6435c83482df1e7a04c40668990a1af12e486486310c72142c026877103d22bfa6a5c9b31a96273a86acb3317dd434e277804ca1a335744dc50cb9446432c51550cf939230744e350cd88da10fa4fec43713f9432e7268a20a193046c08e8258a0a7414c4e450c794ea285451d8a6d1d2629ea862c2210eed27f62158a870b4a046401185fd0c0e0f345a68a8f13fa29cc4d78a6b13ca29e439f90be850330ac1408980a18728a451d8a7f218311bc61550bf847e386285ec519180942c639a90938b023a82846cb2113e93f7e1108fde9e433c844f3500788aa41d43a288bd10de16641b94a878856401a23ac455211a0a2c4538721150e16643d788bf0e8a295c23a8a3a85171154145508d94c229fc7508a78a00f0464584c43708452a4e50f8c2b14c1109e11f830e85cf26a48038a5a851721b458c87451b8d0466173908d15260a2c21581188517369415982b5051601341e0863882330b9c83490b1023204fc1724119a1620b9c54990690b4a423408c82c50ba210dc21c90931ff6227c02a8031006a221c44d83a121462d341bc85fd0c0e36542338f1120f6004445086951f2a2c2421350b185ce42c43ba84bf0c6142c684682dd05ce2a4c83485a5023210dc21c909300aa22741d08b4d216142d674682589fbb098c4e14bf993c62c9e13189c8952710ac84682e702320b1415f905b0872424c54986310eea3f741fe8009164e18e4145875c964f1a2c28685d10656227c02a889b0e5e42cc6ca8711084e42d4465852d164e2fe417450b38c16180c3694a9384422a4c0295093898a0a4431c4ffb887201426f4d0a3031e012c0e642e78232424c846907305ce1d5c3ae82b3056a01341e08ffb0ee60b92173c11905ce41cc84985d1216618142fd8de8a177417444e888710d2004402e884f217341e485bcbe91c9937a621c908312ba002478d8f111b2e21a4008871b20f208bc34686411bd142ce08c908d20e642ca85ac897110e227c450876716123e52859d0b321260b92808d011113d42ce16d90930872420c84250b184da36526d3ca0f1356299c51a8da7131942be53a89e714da34e44d850ad8e92136c5118cb1144942ae53b8a831456285c53e8a6f1d562962243ca8314ee28ac5408a1714fa121c52c50a993ee3a544cd427b8e2209ec54050a78da23c22852d09f145535fe6bf89cea1470f0417d818ea143294c5278a5113b6) (ReplayFast.packedGroup 6 0x16940c783c7060a17442628431200603bc54290170e42229c4528b0b160e44c41b7879b07fe170c0b9828f04b2022423c8b730d1e28a450e8b5314311e6e2e8868b0b8230fc0b982cb051e09640448b7313a90dbe21885a506de1e6a509c5fd0ba23a4444b889f10ae2264388847d2129123e2d28d550f2610e42478575224214bc1b7911f0f351e563ca80068f3743f488590a68ddb174421882490f3639543bc877b18da400c36386278a86001a124c4390a62379c2628fe70efa3dac077868b000e365c78d88690022073c11787310c8232a4149412b8b4a03cc08c8c591dde0c142e890070c0e063c1d591490dda2a242188b4720f6092c14184a9150a4034509900b20721c8484a88a7115a22940ae8b0b110220a443d8b072262378c55b86cd1c9a2e9c34f8589032200ac1f2812b059a1f940b98a99035e20bc124862700020e4a544c4391d223202376c0f30232316477790070b4a181c0c7804922920f1c02583050dda2a22845c007038a130414d4a89886241ec2e882570112422c82f8c3d210a09b454450858e422dcc4568a21133e275443d8d38987b2794165909a8ddb10e461e86ed21ee1abc8909084a293181c0c783c7086241143748a85222203cc21c8119060a43ee2e890951c8215042608acd1b291ba629886e8a00f03cc08c8439200e184286fce9100aa42a631890f70da511e65088a79144a28dc23c8b72a11729cc511848316e517862f089e4a00f16941908e8d216a0a4c14a90df0d9531661e082bf1d1a16941498295216a03c436581c3037e422a079cd830856401c6f48a97220e1d7415c8deb07820adc3ab878d0f163164182832b0c06452c82e85d1086203cc83e9021229243ec4a288cb10f21fe4854823f1332278466089e2a293436482c50fba06e43b452689a519822942876d0370a3228c44d08cc11469153602d854ca1c3014c02a80511c9d406e0d589f4a00f10ac80340f3a1ee18c40e68639087242cc02c80f2a00f360c8838de90656180c305832d18b217448768305057e012c160825302ea06340b786392042419c870901b200e0b2489550eda20e37a419586030c160de41978c590232108c15f832d00960124160815504a606340b7816d001618e487d90ed0a1214bc1118e4e9bd310ac8a491070c1217ec3028c59060a17440118de90eae1e342188d2718de452c8a989eb13e627dc8548f6d13dd454e27a8c29119645141b1c82710f242841b186cd156e454c8128a36a2a721e44138dbb21c6066419b89a0a2a3303c60e514f9aba3cd28a4c42b2291453682a89e0a29726cc13489e8a293441c2d28b4d0b4a0b041298d8298b3441c8a48c590bf6180c215832aa293441c3bf842b0eae1d641e68423156607cc5a65147952a16628a2c9a904d2277a889c26913b9438e5079079133942c64d6826913c531662158c58a1270b1c4ef4f4193363d044db508793423cfe13489d69b8f0174134889c98b3046488383050ba2421c196832b057e182c2188e171b8e438c84989f51e7e27cc4fb89ed13de160462c5093a126287c5148a2121622892849cab92126298c53689b1147627342c0817f18b1424e39a9133117a21045638a311466424c51b50e39b8e385c02590e302ea06340b7863920ea408414588771e2642848038a63147628a462cc46b18b1371e70b8dc719e22ae426d8d029b8f385c895804b21c605d40c6816f0c7241d48108dc7143e28a450e859d05422a548564dc7a042115487c913b2226136c4d88a751b8e08bc346886d227f223436e511394ae29344d28067054208bc77350878ba20c1408c91071c2e181430485a5169a10c48719113227e421a889cd2713d627fc4f989f713da27ec88989eea10f4514693cd27140a421c50c5145a28a10fc6c651459086210441488bd185e1cd48995143a1f2288289fc119220e385c89f5141a20a28ea89fcf211b1a44f626d8abca27729ec26d8a52a1f343e45364e178f0e385a7a7cf4f1641115e22b843ea2732c845b68c28a26f1a54614513592361d241508a011c2226da899c749054230cc4db4c2f94da28ec53d8a57185e2852896c2a1054e26da615c7490e8a24cc3208b2113f51eae3908c2b114e1eac51450e1a15e2fa48704271935609c44f05013940229dc53789b313d208fc0cc8589225a1f42800ca4f202627ca582c9ab151709f44c64a398d3e2c145964a13951644cc800872114e6284c51c869f0b12347a899c8a7114a2c2c583876322621a7c5368a211c8a293a898ca7514a2391451151238ece359c34f813ca1d7190436e448f8f2614b42628575091e43aa4a2c945224627e267eccfd140144be83d8a8114ee29bc3908589115a44b643d8bc0a25727fc4f984db13d904f616489f6826b04f409a500ba0162a02894ca011506425c75c512796a627ca09ac135098944862999121098944968798762a2472f544fd4a87985227fc54389f29b6b36d43dd5121825a15ea88fd0f72109447628c89ee9bd3428c0c78de90c6218e487b8049001603cc02c86d2a06b3574429436394ce283c5c7903506c5446e4bd911984d225da88bca3317be262a88aca3517be2632873c77d21ce13125d2ca1d13822e944c3511388160cdc7228b0d06c52eae5d585baa223150c08c8e408bc3274c4f189df13c217844eb510f84da25726ddc9d313b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1814079801902320c142e885670c1a14245a3843118de10ac31a8d27215640bc19484f519021f0c31387ab01de0a54262829b053a14340d786ed20591f0e5078a71187229423d5c76f053a10ac2188d27205e320485584f5168e189c3d5850d098240b414d81af0dd91eae637900f0f2a0d8c0c888bd186e32c481b476f852a327c260900f0f2918d624782350f2a0b0c64f460d885610e405486090c0a169421883050ba2385c1038d270c1a1c8c161815705260a547f581af09821df434586350f561dbc84847ab9a4e369c58691308edf181431382a721621bb63988641183632c2374ca21174e29a231acc2f169e431a313d04b0b1229a45d38a6c8c1b1dec3bc85410c0331ac3674567887210c4429885711363f14450801110d20cdc38c87311d02129e11c8f24894717ec301832a890f006466e447580a6015402890a688df3e4c4f143758596277a194d00514750b6689d8a2484e30a9c658424983960a6a0cace8d192642d200cc42b003104ae5078a671d8e369a061c9dd0596416200cc0f300320f342118e8d0b4a094a00cc11901e631642e88eef087200641bc83750656063c2d2804b086204ac2fd85f90946129c2478253053a06541248b470f26030c443805d0022226c434822f0d1e40f2061c0c30af614bc84540c381863f320cac4391126447a095c0f30232316400c8379065610c42d28eef060a04ac251860504a62a2414e90030c4e121a095c01906f20cac2d284390256055624f8ac4825704640798c59086210e400c83790656063c2d283ab0b260dd423483050ba24114308812b02aa065444b8857109e228443482d9110d065621882531dde11a419486d7091e09c40ca4329a08a29fc5418a6d147629d450a82d98e42162451c42718a5e159c5494195853a10c42478469098a0a3c0b9819500b606a20cac173032244bc5a39045000e3c640fd8c3d0e421eac45388ad114a2c64414887b160e2d6c3a38de30c6a09c48428ab70c9a005c0828a0d1466277c3d18e2d05b22a620aac5311c8104ae24784391d22015488f401981e6046462c84391dde0c142e8812b065a0cac197906b00960064305860302aa0ca4218819486533a44237829d2042115414585990f5e21b445f888d065226c45368a7b14ea1a3463e446f85260e5e0b782528653228c3a682e7957a136c511428ba042115452d8a6314be269c52e8f890e621a34117828b227d081e077854321cd065644f884f1016004444d889911421604327846b188639120aac4391dde385c218848f21c231bc7489021168e142411a8e4f038a0a4c14e836f02aa13d41738223032216dc7908877163241c200cc12b065603cc08c8c5908723bbc18280190c02065410383291d2217443e18431168e2a1480b907708ea1c842c188a7161644c21bbc1710b9d0ca644b889f1016004444d8899110e1c4423f84db0651081e095832b003218040798eef065a012c08c8c59060a1bb20cac12b0656006430080f31dde046462c84390ba2123c0ca82070c020c143c9905f06ee14bc845805d10d2202c6608010840f0cb40258248832b03cc08c8c59091e10c41958601065a0eac83584391dde0c142e888930ede3a4472b8fd520ee221c3188639112e227c02e8025002600bc008889b08de1cbc34581af0e42440445688a5116222746188b0707ce065416c8db4803304ac079811918b21744103860d08620062092c939152a228a00cceef060a10e419683ab072e3bbc748830520f61ba40928b4700312a4e003879518d6084437b460d823203cc1828eef0872081c30691110862411454290fa8dd32a145318f8915250e5e44b889f00a6015402888990e2211fc6ca420782560cb41d580f31dde0cbc08c8c590872092c18285d10862123c30686e9072e2d1c3e1905f003340848228ac31b1a421c7ca846f114e22b44528ae3220221b443d8b0716b60f9c85780191272166486e8dcf12de299c32d82d9040e1eea561cac314c30b2c4f247c39f9229821cbd045050612a43098e911cfe225c44f884f10160094009802f1136221c45085810e5e43042378f9515c613945b988a7115a2294457817d0f7a010c3dc881310f62d6c41a87c3072e38f2306c12b0c19123e0778533098904ae079811918b210e477783050b4a04ac30285fb0c122d3402583c704a60a742478ca921be121e2188d27205e401481790ab09ea2d1c2438f9116a62db48564ca99dde0c142188a892006189e3138ca902e5189e14781c521ce410c3134ca9835205c4635829b09821df2640ca691442299c5d3d0f918912a2669384391d2218e444f8857109e004444d889911420a3c26d84c50a1a380a247c4391dde385c86f843106aa385c2848235053a123c29984c10536121c0c88795142741cc0e7448f8ba20a7470b836f086210e4262828f090e06440b990bb05963a02243c5d106de13d45a38c6f229a121c24782cb187d123e46588c910f22c648638ab7196229a2243c9df13c6279c5578c0f196111e613489e086df2d1c5418a6f14fa26cc53b90970d1a3f5a095c5a501e6046462c84391dde0c140958d550bfa063c024804b078e1bb42478a1304f60c1462c85fd031e012c3768b470ba2121c23c836e8f371a3c4f144798a1a10c454290170e42229c4528b0b160e44c45b28bd513c50dbe2fe84870872) (ReplayFast.packedGroup 6 0x6ac52944e780862164273511f839605ca888ca7b226e27fa880c113022a095220bc4eb082e15d287dca25035628a2876ca37035628ea11bc6f7046e18da873c663217543760c6816f214d0bde19c82f6a1831bbc8608b2aa1b7086414a4bd397a61312174c00905d105963f8816499231cdc64850918872227a4b2ca050a322822032c06500c2159202fc06500be259419b83669d8f106c8484cf39d8e001c3588cf2a1a72c844fb50c3964227aa816c0e91e4a40b4860c1150af542ee1d08e90a15f227c26d8898a14f3d8c1d086389ec73d8c026440f9ce615743d183d91072103a725c2cd1c95103e54c840f028e1582657ccaf152a426a84ace8d212942960028d96a13b0f642da4eb1898e2acc221855f0aba074c7584ff9a12a32e47fc49679bd61d724b1c837081d11fe884896308fe259a84ac295052603a484a50918cc603cc848509b8cb60aa46524197832e1a9c76f43bd877a166284ac1c30099424633183a109d60f4a015c02d005616e2845c3a107a53bc60f38ef09c970aac7255089862619642cc4e1b87c2386a69bcd371c3542164368b191db541ee096906d821601a2835c9f70d3e27e282fd05f20d5322e1838c8aa0d706245598da4a0bf07cc33381871bd60e840e6505994e229445c786daa09b27ec55189e2a08f01642998c609faf220c466492f89ca138c3dc483b85423f5a2d1c965125e14aa208d06d14690fa62d186691d11026604c825487cb0fa41f2888f10f21b321b2c7a910760d941b383b5082100662d08018a07b08bc705502d898a18b414c4f73a0563dcc3978a6d13ce1a547bc502b8ece1d8c237869506e929865308a80a02f285480aca0309b6282279ccf3905353d762a08f5ca01f10dc21c900d9d0209a402e500785662aca802c2b104a5400e777818915653f2674881cb02e60e8c319821f0da53e4e5b787649e7303a471e437d8af60df42bc4e138d62384a792c4eb21a53b1e1d186af0c6139fe34f8c3a9c9b012c79c4e41852a0a6410c81ce9c7b07cc1614db583123a3a584c8bd117e21bc6188ae3211103ce2158b09085600642fe80f3079a36d2584cb0901e5006607983cd0856006421b832c9bd30b244f64de7859233f2654c03d018916966f58252823326845198a3513ae06648264019803210dc6f440198b4a10ac07983cd1c7a0464079801913972acc308c4bb0371181e50e840b14050066303842b01e60f3408c83050ba2184418c84310032272c6548de70a1532a62778ca90099272e2639045139538f621b8b4c9c5b26945288e1913b5379e074811d0529272e4e590c28c231844303c42b01e60f343038db5886e063a6d3c99f033227526caca771c22271a6a8c415046933062c08b2c9953113c25e81b8806300d401884669927146451a4c85a0ba26b453489e3033240aa640c99f1446287c7f289ba98b327ac4f989ed1c0627da621c99d04d2274a079c43701e530f63c89120987331f44d84c1ba0ea42b45289075185632c416c4bd5814a23ba429c45510a629ea5d2d02117492eae297853300112e9e4ed84db13a9214e53a8a151452298c4298a56974b21bc43c859920292d3e22a88cb119221bc58c8ae314c62d3c52f4ae395c624ac4e34b4f94ba09c44e14b0d8c824532571c92b1aa226aa561c7910e512a4e236847112fd2a262c19147114529fe26d8b209473448c3b148b1866e11b461d48978c7e214e2c1868f1d4d120e2418a0e8f6b1d9c31a8bd508dd1eae5b289dc8edf079c129448394ce28d42418b9e8ddb0fbc1fe86f68c6b2d944f04627a14a4272306c1f30041159e3c28c68890f0a3c31c437989ea1d8a1b1c2cb13c10cbe077829a86532564131895c857f2f543478c9c85170fe41fe85ce840f1e540d18006832306fc0b940f381e60064215843906520afc0c88e9121ee0cbc4294191865210ac196804b0032121c19580210c160dec1bc8049057e128c21c8431060a1744103828b0eae1e341b18567026a413c0c845678152055c06781919a463cac06184f52066366463790210e6e159c0c88f9102e643b40d7876311962324420888115b6411a2b3c7371b3230dc2db90ed10ee2c2c5d24363887240d2197c05500a20174132895c851710ac243832906560de4394842b090e0ca4195860b040e1e5c1038439065210ac24384a30656182c870832d00960064010804920d60afc19780f30232123c161876e840f121c21583290656182c1bd8379065a012c02484a301e6006408c8305040e2eb470b9021085610e405484310ba21154161828b02ae0a4c14a8599019e06bc260886b10e636643be8d0310fe21143459131190a411a194c42b090e128c21c843101e6046418285d10c0a182485183291d2218c486f889f10ae3f14450801100ba1a2c70b846d066e1c6444c8e81081606645d54329890e10ac2d28b4d078e012421884a30c120d548518605087203cc00c83050ba20ca43ab877f0e461e34693856706c6283c5338a3514ee29445c787b486c7349c63780a9007a18340778135098a413c286914b205a40cc5ea8363119518366938c6f02ae3fac8a584f50e6e40cc1b188cb1c9a1d8c237850d201e1e540c88aaf10fa20ac1658dba8acf10c42158d270872215c7e288a10022221c86d88988653121c21585a5169a0f1c02580490862128c30483552146)) (q (ReplayFast.packedGroup 6 0x16bc0c48187039a0e8c83986d322d930be4fd8a371422278c52982d123210df6218837c97fb28ac12cc311142d07b60f681ef04b10df61be8f20820b1c64188846d19822ff443b86530ca204121bed01b126a0df433f845501e63ecc6378ef9185e29943c481d69f67441c70b87870eee1b3c78e832707e2183c7e1849b1f6524065158a1706222402617c93506fa1744617906686fb0df41b9407d8c9e1cd48d488ed1252258450289d300fa0a841168ee6a353193c5c687af117e3ae28d0c64f13da45846078eb897173c4c4fd8a37142240944c789e30e6a2e2c451884886fb160480d8935220e1744307849b2342385c3c387771e261a2c36282df02620df42be84c7080246a44fd8f37133627445ee887517e146a62c08735040a193c7c0cf810e89469e39a883b133d468649a8d489df33be45004d49a29630be0d590b083c3295c51d846b0e32160453d89731292243450a8311066e102c78f8c2f18ae145c28d8825104621b45798aef0b3233040f08d48a037406c7904ea39d4646848c751a5934a019c41d51a3946e289445d8a52840b26b44f188a3040918960028624a34308fc4e9519f946e28bc5028a190c9e3a8a878ca1105b2294c188917316862b1a80dcbb106e61cd449a860f220e17442c08f131b1a42c432782a11d72463445e88c1118621bc43387b316ae42248438d9b8b0221bc2cc830b10f200ac3fc823f048e09144ad899913b605dc3d0822f08d639cc0a48d9b05d93be680d89fa994f297c52e8a4d1f1228c46538ef8926b441c3058605007a43c44d489350862360c4ef88f3233d24d688390f1135224d43c889df15d2467e137898a926b43c45368935228610c48838b6914de27dc63790391e9d43c6883893516d2452c790910721e210c4302860b007a360c47989149f633ec44d048f38142126447950f1a20e2c4c5d89107126a43c430584311886421c2c0879116d22eec389833715d2243c4cc89771c0f08fc703519d8ffa1fea8cdc4ef01512d16188825504a602240ba8b44a33305b40195197a0123d3a878d1070c1643c42188eeb1a4e160449a8b6917761c4c8c99169224d464e80a89651e9d45a615082c9232245a450c51918e260cdc5b04eeb93de27b44f589f322563baa893c9a5145e276c19b9190a1e32c4c8834a879c521a7c543508d93be3414878506b8e2627bc596887b119a449a775c519116924d621591070c0a182c2e8893513ee296c5338a21141a29b418882a1024904165858105087d24d688386051dd6182c2e88431126a41aa7ffc3111ffd41ae82e8a05147628d450c8a31232e0c4408c8b59127124d6637902120ea4664809906b05ae4234596887710f621b449a8de90622464c3e84105820a11128ccc45318de408483a901320d6466416bc99d141e27ac4e982d71a7146667528b2ca327277411f89f4a0d7114c637919320d61a7c19b89ab232227828cbca3d0d3e28d249ec45318de4084596887710f621b4466876521960c4449e4f5f9ebe273a8c9ca0f0d3e285a3c4c78914c945c6511869f14553bae2158eea8e1321e43844eeba2e2441c3c287770862181430585d11a4e1a2c8c991411dd5464e8c98f131a4e408483a9197233227e44f689ff13d627d48958464a2e310ac88387850eee10c43bd86050dd61aec3458785204241d430585d11e2645c416f84c7026215f42348eeb2326465c5d891999b1a08fc4f389dd13a631c41888bfca3273c4c810907513ee299c8c98a6c9dd73c4c3458a05143228c408c83111dd621da8cbcf13232b1f4443d8709965a310a03ec23f0b021f44384830f10f60c4c18585b50b6e067419d819f158201f454c44e78cf613dc3ab4105820a139a8c9ca5b144228344ef8645084f0c442135191847e361c23d41c1956612e433781c08fdb1fb40c04ff590fe222a47cc4b91fea23e28c7c4db1e85376611f873505423ae41638dd8a31b08a434c8ee6a31727ec5ee899a87530fdc1d4518984d226b28c1cb1f0eba16bc0f982ba9ccf29440a5898c8f071e0c27691830d9e10e45e7877b1cce3c741fb84c4a30f28cc3468a36a30b07cc087804ca3071e0c3bb4ba193b627544da8ba112f546064b383a10c610ef61dc83bca2ff270c2c089c48d9f016402b86cea2fb37cc31484ef01ca13128bdc18700a125062c48940a2f30cec8bbc339158145d6098813b019945ce3a2874905423cda451c8a313c53fd61d08ff4a2b7456c4ff4bd380920f445e951718dd61aec2bd813105bd45be834916d8c66398c2d741df90da2c6444081dea2d7060c12951698e6a136c3a48e1d917a21046414da185421cd458c88051d720a1c31e8da0914708fc409405f92da017c4b04625800e002440541df8e62314449c88a30c8a3acc00d83b9053a041c0ef82930f7206bc416861f1c3a18928b2d1651415459e1738a74a2cb296c5cf8a30a2c727dc4f78b9f13d545865108a191982280a8afc7770dc620328aeceb913e9456e3f29159847e279a8abd07513fa44ac7c482e70c8a3ae28aac2db199a014a861ca15202e430a8a9c74d0e8e1cd489551498a7a1dda8a3ca3b22822c844f7403f913642bc590803ea27f0b743808009000a227a0ffc87b18621a6476f81ff0db944de55384f9225f2ac43ad511d83863ad2800d11d2001448e1cc839d06ad3dbe7b78e7890b3) (ReplayFast.packedGroup 6 0x41ac11d89fb13de27d44db846b1796093c221423b89b60a8411d8245048e27244e188e1123a255c2dd89bd0e56174c250846b1c8a463457d89790616052c3d0855f0a362a62835c4db1bfa44ca13cc27920cf00fc5eb427984f21e5c6ac485994ae2934527885914b1410e87d8a1ea02b09ac4ed4279957a09e45368a6f228604f4869891b116e2c1c59d8431146509e621882789bf7029412a8257058246123c1c1f3009909e6637827913fe298c541903b0b022eec26583a9919645643fc4279807e09e489584db0e5631bc51591410a32132c465884b221a1284548427998de1b5c01f872b075211a425082790f06280213cc91b1bf609e27adc5810fa21ebc18885d719823fb42cc868b1eb50296040810d0149404e13589dea0032afc12a4f479536116278ec03f0e553bae4de837d139937ee8c99169232d356601f87268f072a0c53289e912361e0a5e9c5810622239a1d4c3a911d2257c4f789ed140227fc4fa89d1118f372477b43a9a082246c1d48a6513d21e0e5908581047e37f21d4cfb106fb14647a742799dd627d20c9c5e5134d00fe215803f220e064c13c860506fa1dfc2738d7d0ef6314c3ab84370cce2c7c1d48f1d021e410a1bed10704f218140c9803f0efe35f400c8ab303e635641be4279a20e00fc0c9877f17a609e42768bcf118e07dc86082bb0f06043c8004c57866e102c62b4be1938a26ec4e189bd1e8e26e2586cb0d14d109e65e991071bf6183c5f08d21094209e25f0c03f220e2f840c950018efe314c3ab862909893ece4fa899b136e3f944fc4f7b946226f44d08fe514693db64e1863f138d3d567aa89c29bf72f4c01f91070326314c3bf877b0442182c022803d22be13e416f8f3d026210e46ebc0a91b671ca406284a497a700fc88381930efe3cb47b7837c8f8713dc5598deb03ea1d620c9d107007e064c3e1878d09da2f3c27387570cce2c7c1f5c10f022a318426283eb0af51f0e01f9107032610c43cccd830c12349c6378605003217445e9907d1bf6452c1f283751352293c69a822f0f310f9627a907d18de1f0c2c483e511961ed4614900097a7199c7d9490f9afa139c6f54369921e269201bc841104e212c4338445006e0da2473cdd7087d064e0c98d82806f35e42b18089006e239a0c9c1932289105e3c684ed179e1d5c6f583c5079644845e9425d9eda41747b7878d1a4e09744fa8a0b14ca4024518873b184d0976693905d0b02105c51e8a17145629644f48311066e102c6168db310462bcc12e8bc0882f1a546dd89ef13d6105c4f94dbb8d2a1604693873b1852232c4378827109621e402f91610b6a16dc5818dbb12ca28144e9917908b936ee41383111b7608fc3fc4f6d9e5a27ec52f8a110b023cb44f1823f14fa1cec512905d114628dc424846d1d2a2e7c27a90370f1a3dba7a4c5191e3d3cfe8458966882f3db46604193a20e00fc796860f2162105c2188192882f1e3424d8bcf082e37aa0c9cbb1157a31bc55691130326452c79f8d058d2a14643f54aad9366269c4cc873b0d2a30a42c08d048327444c79f8c6f0ba2194c32882690b0227a44ea88e512b6248439d8695059230a428c846b1ef630ec46588cf03260ce442587f910ce35e403c8e7315593cb63c5867915663ed233bc6770eb500fe01f91449ac309a44d442799ac2099413c897a991b32348d34e959b0e2cb201fc03f1b0538fe002880a9bdb1c647a44cb193f61cd48784c8b86220c3a586ca37144a297c7a38a10920324045324105921a25cc53d8a63142a28ec0828adf94f61a54541493594be1a54532470980b243ba2ddcf2d1385117e1e88688807f10ac01f43e590f21c2408c437d87ca1dea16ad0f514c9081627a868d14ed00fe7908205220e0df449a803f08620b5470b878707cb1ddc8288f1c85ab441c30489350ba20b5216bca2307ca280a01fc205220e0df400c803f1c2e1e1c3bb86c5086e0b7c8be85af087245ea01fc431040a24d41be82d70d16441c00c8f13216218242e88d8d007e27bc4f9899b13a227ac19b8199081608bc71f85ba807f2af462184370e6a349c789840b09b63e0431e85af030e3a0411f803f117a2104413884b10f2017c22f85a384d2268222fc3371c06465428b858b162a117c56085ba807f10e401f42d780321df41f4916e85ab41d401e82d50b4628d438c82d68b471a3432085a313d620ec4ce45a38c820f9475591a513e50f9650e8adf14310b5e6939075141e288c51a893322ce294419b90ad171e22f446088411096219c221845f0aca02240558143018a399a16acd2720ea27ec51b8a71120e25c451289ad14220b648128a530e32162461588bd1082212c43c87f91c8a2e7c57d85b9048e322a102c43104090a166f685b4840b3c84637901520ea441c1be8609126a174425483e5202631bc1028a0f0b120b5a102cc6f09ea081414289f913363a543208879111e462a142c4f5040a154c5868285146a04645f482d4850b0a148a6420593f629c42c4820487cb31bc83a90ab1a4e37ec27a87c30b121904602906b224e0a147558a1885ab1d8c3b282d307ca0b542d142858b123a4c43b887b163222044668cb1050a187a3e1cc6f0f8628d26fdcd27146e40dc6fd501b935a278c137898e9fd7127c04e81531fd540561be893500320fa47d94c0592ca405460289d29f67))) (q (q (ReplayFast.packedGroup 6 0x338422c8245048e158c5cd83390f423aba104cf3718de093c7a98015007e28f45158a6f122225344ba8a59203a29f46c18d5914ca16042e983e518ae285c26e84d9066e3c7c1888c2d0a2e146c412882310da2bcc57785991782082466043e5807e20041f24d598cce417c2d543e59e6e40fa127c03f122a0fac79b8c6f20fa3d4c01f8d83229613d412789f713be30a411f88c907ca39147e243e5a042204a127c915049e36e400a8f371ea635643c6914b1a4e3ccc1f250c1886e2222127c03f002a3d4c79b8d590f1a24548a590b11002349c12750ad84d64462689cd99146e263c81b8d12a0db445c4ef506b814a0952341c3c50d05419e843846b1579093e1f285d3049d41860c485aa9ffb30a44678867119621e442583690a3235e472d8cf90abe11645b5840302963b7e4c5897b1312174c8bb8ede98af28ac62b8a7c87d7124c39542bb89da105c5e7875703ee2e5c1f582ba98af299451e8a6f14b2315c50b4f5b8c7e3a9a338c78b0ce11cb6250872c9ea700547a0cf2d1b053cde00a803f1df919c6273867116e1325e64b8a189e673ccc2f285dd13593cce50885df13393c7613589e8802b10c400a4e8b878a16a2722c1871d151a7e34f8e3b119230fa00ac03f002a245424f872a9a93391448d8d4909ea30a40eb88cb050208fc6584d4993d229dc894823f1a913be65c589149d7f09a44cb4e4594de299c53484f50c82075a721c57b20da1312703c65f0b5216ac543d0a3099d01f678b89b4803f098c79940159e42451400f8d271c0e2a1c00a89ed13e644ac4f78a0113d627ec28c8e02802b2af403e801f1c0e2a1c00a8e42950f360c7038c6f1236007c693807d007e391475f89f313de280428c8a8715f2458a75fc03f00fa007c6c18e0718de39146938e430f6e276c11f8ef89c8b197c2d485ab214606240c381cc8f6f136c48d8b21117a1edc420865f1d7e391277cca5912362a1c5288e3b1191390e48d8d27143a28645158a0322064642703cbb11b1a007c03e9067157a0056693803f210e136c59088bd117e230442088271862219c2208e45060a16a431e8c4321620cdc20585dd1d960d9c62686e10aca017c11680149b2f12943954d498b1237f2658c7f90b12453260dc187111125e685187c1a1ee398c31c401f80fa00fc00f891b18de36343e089f32256280449ac9ef0a3211ac404cebd12611f0601f87c11003128439547c1807e01f400f8c6f1b0636343e087f78f2e1c9a3e0c3a9202a36643e0865f0b5216ac18c818709b6246c21c8ebd110e334c45047c189b6246c59087b7916e1edc583823f150e27a23dbc8bd116e2c1c5438a770b121fe21d4c987130626541bec4db06f9007e03e801f1b72418200fc07d003e235a15ed0510ef9007e03e90671b1a356423484a1003e10e421b8f05201907861348d96803f007c16382751a41007e39a8f1305420ea400f843903c231d415e8287051206bc06887b70efa390c36287c10fc7214413a89588f8331d40f0873505420a2406880bd007e05040ad8117098a18a42d48305157a136c7228b4322651ede3b8863b0c6612e46f9811f026205621d4cc75183622f43fc85891ff90b1e163897a83c31cd440488c32266136c5d3826b130d01f6218807d145228ec536871914c616044ff81e1007e1edc5418bbb0f820ea488847c19476298c53687910f8228548ac846d0e3216044bc47c18f223d4a3dbc1e1007e09e63c38726833f0c44092407d80fa07842468f1c80fb0784703807d1462067c4ee849f04c309ac4c4419f94b61c644fa82a104f2297c39a896b11f607842548f410f0e299449a90d90eca075c89c88cb1192195432b84e5100a1e9c3e087e30fee27740b5c801047e31ec3fc828700ee05ac0cf826080fb381c13c81e1007e01f44fb8f371df227bc3c387770d1637b44f5849b13ee3be43c3872c80fb381c13c87351eb601f447f893b12da29a45198a0d0c9e17a4188846d1eb23ae427284e3117a21bc4208d6d0b32111438385850b0e277c75c88b710060a8439a82c71bb20a1c03987b680fb09e40f08d491eb6381c13c81e1007e01f45c5c49f0e5901f678985810e6a2e2c0d585d31962385c3bb868b044201f409082de9eb745140f082791eb635263c38d489eb7078424d8f41807e1cb2703c27903c200fc4f68a21143e289487d8a190e6a174c2c0864f14561c6415087870eee1d1c34588bd117e468443788791862126c2cc85b50db60c146c3c33108020e02658ca17147a26544f483371c0d25e66c38f5a84f3078401f823b8f221c9a0f0c23b14c628a413c803f0e5641045368a7b0ba6124c25081e084770dcc55e803f0e5611a413c823b092612846c684db12f227dc5348a33141a1cd47ac497989b616048cf87191962315c32789eb0e6a3a8a11dd0331522136c01f872b08d209e411d86fd0e3645cc45e884117b63c4c5fb89d2847708ec830491d84d6274a11dc2791522136c39a9173117a2104437823b007e1cac234891d047e110c044825702ea2f2c4f1491d84f22a4426d873522e622f42c087f8847710c413c803f04761bf43958469123a29a45108a5b228627146258275141a12844c5491d8e3233ba11dcabd1cca08ec39a8f40847708ec2c08c7322fd093e2ee8a0a847709e401f8cf109b644cc4608867117a21e4425884110de) (ReplayFast.packedGroup 6 0x11ac38c895f11d2005428686d71e5a27fc8958c1712fa0ea4500891b129e37244fa860512690ea628685410a861e147b88f530d76084c7608f9913d622d44fa4237a10e2af46ae80151b1a225460a83a9104608dc3cc8d5920fa452c7348c430a9b36e448a42379aba00546c68237112a30541d48823124631bc2a6850d06e631d45568ce71a0a18f46904d059a0a452a690ce6f2301339e8a58479992a11e263acc6f14fa1cec81588a311913056637850d139e31d439d8ce71e99225611b80150a1a0ea43bf8895137a28dc4eb8f6f121e28d4518868d0c7e3ef44d04895912a27044ed8a531ede08fc528873f1c5922567898d211ede243c7e190b1215a256c49089e113ba26642e9863f0d1a1cfc2358c3b17ba0ce4447889510de1fe44338bb90b36091c7398dc297af2b0455743a9802a08dc28683a896ef2c2c58c8c1520012c4e23584db0e6a2c8445e88c11082212c3fc8867162a3c1c2218dcf05e2091c1228e730abe1e740a587d3012929fe0cd8a9a87533c8478983a91a4e29fc5179141140a28dc8a38c0317dd29fe39a8a7f047e276c4f18ba71c06274a53fc7e50fb622dc19b90c2875344f48438abd0e6a3c4c85883a91b720dcc2e9864f22e60a8475088bd1182230c70d801b0626219c3d98d9a875311ac1d4897b1642052c6c943a98e6a08fc58987e5130e22dc53f4237802a08dc7a08c6f0a1a0ea45bb88018c1620025bbc82316ee28ec52b8a83142a1cec7344b778e6a0b445bb823f17ad0ea68208d990e6a0ea41688b1317af27a45d38f4e962708fc8ce8bde88cb273c4e089cd09b63baa11bc2371e5a348211bc0150a86150411b8b1317ad08de3c28ed51e423c4c55e8d270e6a136c23286ad0ef20b7c1098219046e18f47514465a29a11946214ee59b4e3b927dec5d318fa21d45f84e0789da1e3433387569acf3ef47e38ffd0c0a381c6b38a351fda283a7fed0d91462282c7f6c7671fd32be44bc4fc794ca29dc3028e068ad315a474e4fbd8cbe10727dac49b16531e445944b778ff6204c3fe88c912f23ed220ec7910c1610745bb4fb58996285a7d1c703150629ec6138a149f3f199c36290690ef13e663028d6500db1be403686f2904320844d44f95932a2f7c4f44f37800a002479b4f538f0a1aec3bc4f498d1a3d6a7a3c26913393d160028009000e215a62ac72918aa129279bc007113d3c7e3468a229dbf12943944ed58f0a182c39346718c0a19c2760c60b09422c42168c74322823d3c51e420986721f6a0b5c2d102d500b6016820880c31c6403041778bb205da757c7191d813a1e6df8e868c5f1d7c3174d8588d63ef264ac63f1d5d083639c820c99231c646c24c378e6e30da3c7c5d71929065e38981968cf3177c64842058dae081218ec42b0639103e35e91491caa2ce43bb8547081d13f63c7867909fa3ed267cc6bd0f0e1ddc29885390ef204fc207cb310b9e3c2410c863b20d20f1406a416b8e3605aa104ccf9081d013e00b804e80c3018410446a98e721aa2725c72f1c952c265c18b0882ef39dc0bb48078e7a201a760c46d1fd93a1e39a8e869d2b1c6474a47b58ebe1ed2317cc6f0c5d309e38a8c269d5f1cdc76a469f8e261a7a73ac74322a539a6239919090771cd441d41199e260462727c047205930ae5a39080977f2efc61549fd977e27f2106c7150419309638a8c249c0711f47014d858676361219ac7130669303639d8c0c9c37174c8c641ff8ba607fa208c711082109c639882709bcf00247274b738e222dca6ddc1cb1f4530de3898c3684b7012c12d4b7b8e222dea669c46b1ce900de3898036998314cc8be4bff8e322ffa64ac71919812fc638d8bf0832f17640cb419580960652648c71b20f1315e2c48fe8965b1c645964c2f8e623e7a616c7331f8d11ee38d847a978313247a2470b8e221c2a5ddc28319a51eb638887ac97371c4c648497988da2e7a4aac6c522a908162d8820491a311cc7cc48258e223e52390c7110e41208e1418de68b6f0ebc70d45598ebe2eea28bc2fb1cd1105e0fb8954815b1e8c3dc8a99015a1e7212ec7e7062d093e201855c8453199c2d54209828e15647a3419b8a3604f60a3855e815b1a640cd85b6807f1a5c54c4037859a1a9c3b54015807e00547a9824f015a10c401b40ad8f1a13b420b8bcf0eae2e5c553810f022a1c94262857b09360e8c05340379e6e31bc00a824f1ea600fc10482291a4e0f9428b825d13ee28845278a33027a40e45068a5b0e7602b4205862f0bd20c444658037119d09767a98015049e3cdc1048229007e0f946c18517104631bc41285dd04b920965058f2f1b7502b67a98015049e3cdc10482290a2e00fc1f280ac904727b44f989ef13d63d244fa45179a4e27ec534873b185d0f9633385a912f216aa114c03f100200fc00a824f1b0635641ac82091e6e31bc7a98d9907ca02b44fb89f313de25f44e886950a3232547bc40ad9b3231bc39d8de7015a18bc81c89df1196212c88b40ad9b3231bc6f38a911f621a5461488d10f66233c43388cb119a3ff41b4884b1b9e21e434a873b0a3235e473a84dd19f211645b5833b06723b7c0a5826b1d8202b44ee85810ba61fe41228a9b0f4a08a40ff87bd03c60bb21f2cd9918de294c4fd8907128629a45128a37131e40dc52f873b0b02052c26588cb119e210442587f910ce)) (q (ReplayFast.packedGroup 6 0xb5c5144da194ce29b445dc7311175366e1d281a9201e364e0c3911e9acf10dc8064c5589b6305a44fc04703122b8244ccd671b06227c62a86050e3e08dc3a78b471c8a368433985a91b2622646cd4da19d1a3a3c12a8189014a390244cc6731131359e6c1889f0e3e08dc3a78b471ace288450e8a2b144627545b388cb10f236e46d38a03066e16f26cdc31b2121359e38f82371b06227c3a78b471ace29bc52c8a83203a29dc4f484db0b122ddc43b8db91366285c23dc33708f5364e18d8439110d359e62a871f046e360c59186730c0a391444f874f168e22662d4831b064210e4693889d113622648578ebd16cd315644f871f046e360c3a78c549ab308bc15f4d49950629f453b89e91366425c1028d3d8bbe19e443a8bdc98ab34f43cb8c549a7b1e5c5a38d651a4e40bc8558d3d14420b5c5124d3d89ea34f45278a5314a2276c504858905960cdc2ee8b991d2934f627a8d2196a6136c611cb771191227e38f82371b061d3c44f860518ea197c70985ab030e308c84a84371ff60b92611c321063610e444d8899113a221c42b884f0e5e0b2c734489f9b061c7c11b874f121e227a591ce8d1d1e09540c4809d0099227e21b84391d023f147bb889f1132226c44390af002211ac77b8519184e3af43048856921f061c0e58fc90cd619a47b1474f921e0ac46118d0516461d3c801825296470ac47778b1f0cf619f40748f63164637940e282e5027e01646304d058cce400c079c5af01e616aa25ec4bd052d33ce0dc81ce99cf102c6734ce98a323de2673caf10dbd32c6541903b1ef131ee4c785670f0a3d7462c885098eb18146d64c598a860b743bd4c238efe35f4605c4e71f512cb62b387851eba16d479b85430ef52b960a3856295af308c56b4aad8d1a102c74985dd181528e63ab90070eb10e961d280f11c5d26de077824912a9255e16d870105ba002471f4955886e3fea1d2c6c5039225541d2863a927b0e8c3618add210516d616d913e862b174c2c08719165a16d46a98339062923a6726845e918f0e8c357843715ba015244ac68b19990186030855e901b2d1c5158a59150627a44a384db0fc308e47a147dd9432288450f89d522e2280c16585d712791ede78d80051e223cdc004800705d23f544ae880b002600bc4634799874a072c0284735a1da28c220ed0e913cd0bde8218a2a82d705ac5d841bb9c961d9a0b5c1bb02d6107417b9144883b1e3448742f785ee1cb400a841d0a6231bc29885890a5e1cd4790850d0996232458c8eb90c7a12fc85447359a9229d217bc72d002a143420e85310a5e3634843873518de132c465884b12f2232458c867108ca228c40988e512b624844f389d3048e09145908eb9055636fc30484e30c7a1ef42d490a90f4a0c141c582f68e6b31bc26588c9163211944f382811d711cb63c886051df1107600a853122950a7e24d88d682d706ec00a853118de14340b58a6f053e29b4276878d1cf2277c8108464853f288452d80150a6229bc39d85330a5e3c444b688ff127631bc2868f4f1ea2138c272863d0c9e191432d87b914d2299c679843700a601bc706829e82d706ec00a853118de14340b58f2d09da1e343ab8e790c7a408483e914b09ea208c3b688c9083a228a33bc49b0e511076411876d11961fe411f89dd0fd62ab20b5d087002a14c43388d8d18de1434254841d0e0e16045318a6512d623ec1508f4f1ea20b2426584e309ca232c4648b19100a34f43dc87dd0fe205ac4ee46718e6a1cec541441d802a14c4286841d18de31d4338846513ce06ac4ee4671950629944f482a10c9e08fc6fe8746883b363400a853118de14bc299850d1046452c3b38465119625744f3884b1ea225e431e841d13a506ee00a853118de14bc299850d11c2255c4e289bb12b2273c0fd873b059219c438385810b1216348bf89c71c0e359c4e689c91b020a847a78f5115ca195c27184e511921ee440287f1037519c600a8531139e31bc28689b508cb1cec11f8ce88753136c5858b191d763c1a11bc23708990b4633b880c853f42344fb4237846e451203bc5871c1a1e943dc87e1053e01dc63d4237846e1bfc38180150a1a35742c0858905a227bc4db89ed13e627d44fc846b075227ec2328a010d2a309c3b189eb0c1235644ff912b1d7911964fd80150a1a274444a84c722561dfc73c42d1846e16242c087070dfe1c0c00a850d1aba11943db8d8305a20dcc3cc8d5914ee28e465888ca85a3005449186ff0a1a363416886ff0b0219c43cb85890e0e208c3968a5914a2295c2658da111911cb6235807113ce3e8c13586090e5a264a3dbc0150a1a15042a187b711d21dfc7b7890f204123a600a850d210e363455e8f2100e311ac2c6858b0b021bfc38182a109b61d2445e88c11082212c4338f07162a110c4bc8dcf08ba157403883b719e91ede2c488e112ae26f44dd89c122fe271c4ac81fb0f6e27343bf8f9e8f6f11ac2c686ff0e060a8426d8749117a2304420884b10ce110c22e8459033601c454d44658dfe005428688e908ca3cb46c687b705a30b4451d47b78dfe16043388abd0c0a11ac3db8f208ce3298c5328a4d09b63d3a232c6ff13761194338917e91d323a460ac785091524d64ae826b10a123a62c08372846f451411b8bb0912b27cc4f6846b18b2305c6dc897c875327444f789ed13e6) (q (ReplayFast.packedGroup 6 0x9f44d54923a16e1b32483c4f516921f0e3db87048f7f29a44d4863f18f91ede1318ebe8e0b26d44f089e31fca2662374c60f0e551a8e3ae83d31f511a867b689c88cb727744f0863f13c519665568375155a2e6c1b1464993c2278c6ac8998863716a43ae831b1f51191e0fa80208b6f41743a1872f180e3dca2d9c1f70585117e89b8a38889f12f422743939de20a4a16bc2f710b211ac52d8a6914de29b48a1864f08862d0c770415d82ba0b5a1c1c0e91be50b5e33483a1210642a20aec669217500de2b387851eba31647ea402da10e36346c1815d1e5a0b5c22f90210e3e08dc01685670f0a3d747898c59000a001c78d8f110012257431290a505d221a401780130c8a1cc423585d90332136c53f8c50805b0b5c6c1815d1e5a1b5c22f871f046e0a0c2548f21005a296c5378a67006e277a016c02d157901e62358a6513ba298c8048c55131100de8a190390c8a1fca016cb471e2640842358383005a01e426d918f16ee1d144248861119222f445f8dcf10de21044418b1519c23c1c221830b011201d412b81750b3600dc4ba8a7713d2066c12087a5106205a421286a10d461f220b4c3930b6e2bda03cc46b168e3c4c4868a832076252453a89e716ce24b46488d1911962324420884b1102338422c861d06720e4c3828830805b3c4c2358383168e00b403c89470c8a136c28c8c230c6901e62358b47121a2a0c81d8973129229d45b38d190c92191c46588c9119e212c43384591ce60ce438287bc806f32ac2d98b52805b0e0c0168a510c8a295a016cc6f07062d1c810824b00f2251c32286590cb6136c28c890312de2ddc45a8dc91092218401b802d08b101e65a38c6f121a2a0c81d897314ea24b464887631a32192432388cb1192233c425888110ce35e422c8e7300f20ce43de87b90f7e20b40b48ba887072d1c5268a6514c61e24690415d85ae117c810871f046e360c63d87c308aa05745108a1f144a288c4cf868d1f7a27520aec45f05ae1c7c11b8d8318f61f0c22a90211e26241c1c1815d0f6e23fc49d896d149e296c53389df135229b48a1846b0dd21cc47c585eb0616463c45f88c1048630c443387a517ba066c3498e608f6f241c22a90210f6e38b4483845520421edc491846b168a315c14e825304aa05d40448bcb10e2110a62bd0210f6e2d142e98da10e9a022445e825710de3ada483c4552042297c5348a5314f60b644b8890714e2278c4d6846b18a21cc42ec819914ff22f4460918f10f2219c121824118ae29fc2dc4b4594ea384c4f3492389b6386c4f347b7949a27744d38a6314ba19e426d91508707117c16b871f046e360c63d87c308aa408447780891b420a74129817512463bc40c687b70526012c07780a505b6420c4ab800906ae08cc5a2801d065a12841c14da1a04222ec6d08e071c5b019c4ed8fbd1349381e2358e071c36110c41e884115e622f43a68a750cf226c270dd16709b6384e3468fbd136136866d08a4e9b3729ec5388731234522ee5268a63117629725a2cd2704aa02245a28443107a210c4208af30f5e22f48638c1d1796299a5a2d0f9202e174c5a24cb184861e923e1c2b10efe1d6c3e1825298f7117c16b8c6f1b3632c416b845f20421c7c11b8d8305622d2469e8eef18f618f45378a7d13d226cc1028fbc9a7b45ac5594c7b85ae32c46c1871f046e0ac455e851908be36342358b49001e31bc8108eef0c7a094c0ba818302de3d8c3418e99079e0f2c162905b05ca34f402d88cb06ae21bc4258c7b0b3617441c084a11d0932c6637845f05ae32c46cdc45510b20bdc5a38f2109b61d1445b8b071b3635266a48a6e9b3714647b94cb198de117c16b871f046e360c15882531de2063474c81f5058a3bbc2638cb919622af44778089088620f45838af31a7a29bc53e8a7713d219e44d94d3d8a322ab265cca1f144a28ac5118c95133d32c6235901d149a294c5288c95134931ee22c859b204a174c2f48a0c9693296c52f8a65134e177c0614aad89ea1daa3dbce410532012c7788e8e88bf0b5c38f82371b06117c36b8f2d12aa1edc1d28b2d0f0a2da435684371eba1de4286854312ae25740028f1b05d23c44857846b116a305c42b8ec118f525560e5893d1fe61abc00380ef0532439c74648c78ec61cbc46347b788721c7c11b8d8308be3cb416b87b6927b1ac40e48ff2918f32c44f347b78dae10dc463888700a601443db445f8e3e08dc22f83a5127a2ab44aa81e192ba00140f04aad874a001c38089b692473bc40c681f31d69226602882e488bf0b5c38f82371132072c22f81730352087410f868085ef0bdc510445f8e3e08dc6c182d711322ab43cb8859039605d40c190dd1ec618f422f83c515ba1a2c49184c501de38c4647829d0e4e17447908b49194a1d3426d8a2a969322f445b886f160e2d4c5378aed14c92ab60e582b11d320a640748aa704a642e486e48998e3e08dc6c18899086e10e487048998562094c0c681f5217232e216bc899182a0b5a3a7c67316910b5e38f82371b0622646cd874f1a7a061c6fe86090032349c2d7863d155a0b5a6d6c0491b592ab60c38fcd04a6022414e8abd1b422ab426d8b9d0e992ab653d8a15155a29d2703c9e7117627826fec5ab0b5a0f3c7474dad808e1a1269ec439086e00444348e81113601747e2868d0c8234f216bca21144a) (ReplayFast.packedGroup 6 0xbc2b58728805f03bc21c848f208e1e643194025805a006427f8365002619642e88791004a1a2c375846100d2131c6818d230e5e07843578c430fba030c1888fff10d621cc5798845219a0462012c02d003213fc1b286590ba2348c01284b5005d0096077802500d607bc0f28296805f340c016872f005e100420a86251faa3d1479b8f1112ba25642c0831104723aba017c02d00261e4437b802f0d0e16cc0dd829280d301a424f8574837732dc567800f000e0d546a8402f9c9e1992012c365003200b427f801308721e4407789b7004a02f40a087290ae215b461e86f7078a411a012c02d0f222ba2009cc6f0a1a14bc2998bab000a3c6c85280070c4a3f547a28f371e223f6c3978caf0bb2004c012802f0b0222d44bc833509c621244258b19119606ea32cc019047600b22b4ca3b145229b45318ded142912de3978ee2896b01ac0f281ef0525118602c89b70da90f6e11a829a86f3003c0c540698af641ec034811505290d96016872d00310a162758db51e4908d621c81c5086e014a0b5ca3b14da25cc4a48a1514ea24b478d89b113260cdc2c481fb0bca00e43668285187621f41ed852910560d9200cc02d003205466ae816a820b212c2b44019805a0064299852f0a1a154c2548151098e12dc27682351bce0bdc082870d0b6e0a746ca4235805a05442768f25003213bc25a823506df070c6f9863882a300642868c6f06f21ba42308847168e11540a884a70cb20dbc46588c9109615a45d490851691211e00c850d0dd211841bc802d0f1a1d6c15889068e6b127c30787248dd300642868379005a189c254855305ee041438684a7083a31bc7b988cb109638e4209849f0dd11c365378a3d213e285c53e8a65173e3a7c5c646278f1a117a2b4ca2314ce25e4507446194de285c53e85dd0c4d0de60168755003214cc2868c6f0ad21cd45a384610e1a13d41bc88cb109621e45d48c8502322a4c808906d184e438a1b7c3791196232443c8b1906dd1cd60ae8735121e425483982e48ad300b400c8533093e00f42b487288eab1e34605875a8e6b10dc21c84c1097e40d456e8e31049116ee1ce85a9078a0132278c72f1f25129e39a8a328827262c4c781ab13110e0e21b843921be0e0c262423582a22d1c637802d098e13ac7928db5046a13c45378a3d142e29f453b89e90bba0cdc253423582a22d1c63785bb0d3e0dd42378363046a30720a8ca3b14da2a0c53d8a1514ea242c4f3401982a200b451c8c6f00320bdc20e8413168e115448082cb0d3e232c6218ba916920c445d24413883a12a42a982f7020a10dc21c90e10396104c71882e50c7636ec2618d94882710e421b8c6f0492333464784c30d160a7486f863d08261cbc65288b7160e211a209ca6f147a285c6f68a648033054401680191e4a104c1729073030a3fda34fc4f50ec916ee46588c910f22c648638c3320a5104e01680190c223c9211ac8bd1c2621e44eb8e9313a500660168a390b762d1c0a88c6f08720064162823505ca3fdc0c38d231a06104c5fc82810c82142613189c6882713d43b288cb119221e458c90c706df1d548294235886e3f1443488570022228444d8887040a1a7c19b85dd1731006621b8355087216ec2848151005a28e4427889d01d2130c00c8293037e07140268007082608d200cc437053a00641618e3d0b66012c5a64019830e2ea486080190b5e18f41b78b4718de2ab455a8a6913be299c7098cb2956b2ab45d48b4718de2ad47098746956b278c81e8998955b29b453a85891af1227626281b90536428c0e2816f000e16bc1cc8684909f21a442b8011109e2284443889d12170cdc2ee8aac8b7700b42dd84ef1e4a37cc86b45bb887210dc2dd80e9098637cc86f45bb805a057421b818f02a213141d180a70b760b948348d951be604542bb88f9893e24522ddc249212a06e414d862d15690e762d681f50b5105460168a3901de31bc2a984a902a20bdc20e810511f2242c5a39021120213d47099071189e0a742638439091e411c1ce8051052a0a640b782c504a61d94465886f0ff208e42dd4e13916e2c1c703490194de24047978a649c0f13d44234dc581de381c24748f982a2016402b86d3005a28e44db88f9086e03bc21c905b1ff61e646dd8298979f04c402c905b1b8a15da082ca6d14c63cbc082441d93d210744ef4105820a29b20a8c915005a127c0a88bcf007a45d4016849f026b0544077814103723c9409a8e078aee0efc8234bcf80b2015c369815d014e15dc2778f251be6070c3194a398f1a13b45e78a39056a3ea41e58ac90af615d4247849f00d10a964e289cf139a0a944e140478092011c3444dc9a2e228826d0c903127e25bc3dd4d2189b634826cad0db053135e653689b1142a24b453a89e70bca2fc416590b69ab31e2c51c8e7b09f22caa5acc749194a459c3228f88956f298c50a8a750bae2bbc5ac8ab69a43313c7088d950c8a270a5cdcb9b06ea1d9a68ccd19140612044bf4d1988fa12244c04b9b973618d2648c9e7071330cc4da438787120e1c1e3823299031b6c2058abc98f737a47728a1e98af183c1f54c55a1e6132c872876a984729345298a09161e2942603c263137500b6218802c97533ccc53489a90bea28325a2ca5314ae294413889c095ef29d44e68a7b1fca26c2556c2cb124529fe6408a24928f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6c43486451bd9006601680130a62005451c80f10f0e1ddc3458e1705ba10c439a801f02a21b0c1fb83f1204211547218569098e13ac5868e8f02ea00bc0ae886f10f2166c00c415d911e22f45ee8c1d1355054616e82db1e8a1c042da80090c4a00147888f1b1faa00443278dec803f14c43bb82dd02a21b0c1fb83f108aa390c2638be1003e3c5a078c02d002614c400a8e170f0e05740788f5d0c0a054424f8b1082bb004c0168531002a385c16e82db0f0e1ddc57581e107ee0fc41428e4281e300b40098531002a28e470b82dd0f0e1ddc078849f02a21b0c1fb83f11c863c9421b90830976008c0c281bf0b5e04ac14c415185ba0b6c3f140f18a62385c16d87870eee06a407883f10aea3c948418185032103c616e82db0651004e218802d00260542012c4131325004e016801309362ca4637802d004a03c4162815d032606ec5a381051a9210745a484f50d3e233482a8c310f7e07e60d5918883771e3427682b10eb50576016862702ba07e410781bb0d11083e27583a1091e38c417282190c7505760ae81f90cd63c947b181c90c5a123c17241f9a0d242e485382e51e4a10e43cc848e81e30094637819302d60a741588e8d083a3c840788b4720e222dc5838e071a9103c6790841d087203c431e81f914de29f453289b30b023ef43458ccd086e221a0fcc41d0e5e0b2c3a388b7086e2c1c87088950ec903c621c90bb01e106662c4861e824b177c5ee4105968e29b45418a7b1362279c53a8e0717d219e2034ca8314c629ec4d88c9514e90096637802d004a0b140c9812500d2041469140698f1a13b43ad8069056600847fb9072824b00b401281930c4e10746818d23058a31bc0cc812504c636020cccfdd0c9e2c9a0c9c02d053e004a09ac53302623712099c5df0fdd041622a84f5020a049639787651192233458c8c31194a0a9c7aa89c8820b29b45318a7b139a2b5c4d84025824a00946378135083a3c8469182cb0e5e04cc0e48293087210dc029810518d6333209ac025005a1e3422f89071a4504960128c6f005a01a420e81a91e42348c165872f024a04ce810845509ea1a7c46588cd17f21fe461882391ea9049621c80f1191e072c082817281e310dc8704069947214bc2998328804b00b40098609026a009421c8198804b009401681350026182403481a901e224d421c812480d30094034802c825736b42d940f18c12126c29980ef087202f40a087250ade15cc823848f0642448c1c04069936e24d4297812a804b00b409a80130c12126c03481330326066407881b9004a0a6a0ccc1f9038a0a4c14d810501d216cc2d5419380b607240cc821f03262d2c0fc41938326323a0fcc18b0632014a0ccc1c90d01064e0828794826704cc6b2413589da1d52099c1a90c12126c3c68069065214bc21c812502570e8c1c184ef06de3c92092c12b026a04cc18c83210b4e049402a4133826616b209ac5ab0267234c149412b825616b42d48dad1c7904ae18c832100aa04142d5812583221a12082c8d31e7101a629989b70269004e016801302a100be5c08193141500960e28a12803328c45058a5b13ba11ec4d34013803200b427f879106ca004c02b8d83004a1ac410d8221042a40845a38293053a3a34157841b09d601a4286802f0ba20412017cb470f2231bc5c586fb229604cc31e846902560492012c02d00321e441b28d83002607ec27f8025058a084c10c802f0ba224f45a3820f08361bbc7468f6303a607e40ba81992296408463780c318861f74577886b10e61ebc5838b5b108a20ac45f8767210e2c9423685290556373c58a805f1d961eea0ccd021145229b454189e71362066455b420f803200b427f80131b060d943c880250432084c017893d168e17447ef863d024a083c286914b18de030c62187dd06222e944658b9a841f067c6ca825303ea3c942ba857b037b127c83d419f9d1a0a3420b83c509890496541892d0ad100be65686f303763d8a012c02d02d60a74746841b005e143401285d1044640845a38105837a04145158a1714ca067c53b410598de030c62187dd0622421c5cd8125020a232a0deca3b145229b45418a15125a22c2012c02d02d63a3420d8791171600920b5c1ef052500968a5805b00ae00b43c886d718de154c01286f90de214341078231037a1a1c1498f25168e0a74099846902d604ae62187dd02562e040c9c19314b504ae0618311210e049409543358e5e1d9c5b68ca48447072431981bd8cca03a414d402f80ae1e440348f25037a08c437b8223082e327c0d3402580ae1e4437c821304623c94034401386ca006401684ff0f22004c32c8025005e1bac19a82e500d213ac74683931d1d0cd6375805908c21b5409889551d8e10dc7048e8d00a24474792402f805a00641b2802509fe004c32c85d1005e106c20a833505ca001400480071faa3d147888fdb12ba4254165909910d10cd674680ef053207be7788252805f1e4401782e5096a01a437b84eb1e4a06ee0fa8e8e805f1e4401781311c1215f427584ef1e4a127c21c8e8f03062f52017c0ef096a0a540dc829b0dee0abc7928acf091d0096016801909fe0d940098659004a00bc37586e305ca016409886d51c12435c792402f804a00b400c84ff06ca004c3c882e5026200bc47c857c805f00640168659004a0b943c8841b0dde) (ReplayFast.packedGroup 6 0x1d3c5a686e50e4d13be6638c6109db012466244b5891e02a46ac8013002a0b144aa86ab0396316c31980e90c7a0a6414e8431096a348a25eca5708d628ea25acc791a060cd455c851919dd06ee0dd8a4c891f004c05484878bfe0ad2227cc79139e29dc532858310190dbe1d186bf15b9070e6758cb8815300547b080a90026113c2fd8603002a070c007800b058a0dbc5a3846108aa30ac429843118f2349c1a88ca7197243f42e780ef02e20a6414e8b59066a22f481b896510de21041888b0f22610dbe009844f0c0617ec0e1800f001602a400a81cb08620dbc07782991b7617040b981f30042067c853444f81521fda1fdc9e7174e32420e1c013038610dc21c8474838702a421b8439086201440e1436580260ad621b8439006506e60c88b31064e1722054c015002610e40dc800f08620fec230844f0c0600f41a890fd0b9e03bc09d813102e20a6415a82b11f5202a427b84c506ca2b22227c015002606e41fd84610b922cc4077844e88c30884368444f802600540dc8431001e0fec2098351058a05c414c82b11f5213dc00c84c50716348c685894b089d108e39b842288bf1e6c382444f98f23ca4795868f0e6e18fc2c184238c3a3f5c61f43fb9f0a07040e5875d053203a455341b9887210dc8398898802b10c400a8d590872004c2ff81b900b2016c35a803716fe171c1a58055233233340b88c9f053603a414e83310bfe12d45e4863d0cea16cc1fd8a2b14b2285c4d98a8314ca136c1888b8520dd0fee5a38d2707062d6445e88b710822c1c1fd8bb307410fee50c8a1d16ce27521d0cd270566110c2228311202d0e0e63c903b14ae28ec4f38ecf08b10ace45d8a308373356421c80130bfe0acc0078b93065e001c35580ef03720a5414d816f02e2172c1a88383009204746304383865a0b0a1a3c0bd02b60502196c80115890ace21c80130bfe10dc019c033006a172a0c9ca5114e2064c52e423194a228d453a9167217a27820e1c437002641cc01a88fd070642cc2fd836e802b10c4118805b00b2005400981c30c060d1c5bf83f10566420c0078423004d0ace118801300b601640e1860316fe0fc435f868b068e005421b8027065a0f3c1598eef0fed01e650f807914990ace3e18d0a8387349c118801500260acc26381c313962d1c22a8c2b10a6313c65388bf116e220c58384bb053606bc63c87b5206e25946258e231445070e44981c311d10ace118801500260e8421b832b05660fec61588530cfe11545a38b8302d631e414e8e8d16b20e641e988bf116e10046188b070f6a40dc36d83290d1e324a1fdc015002608c41d08c2b10a6329c22a8b47170631e422f83fb1afe08e455088bd161221bc3fc85830b2e288c20dcd6d141d0fee22a8b8308be214c6538c0514fe0c441658b4f0ec90ace0098231074210e400a805506560fec7e783f30d46131420d805905c6055c650844f0b8600f4159875b0e46033c8a7445f93ae276c28c8648889f00dc64f87510e4d0fee00a83fb08370ac40b543fb8462016421c801300aa02fc1fd803d002a106c2e083f7098a03a4650815705660d943ad42b385660a3c76e441b8462016421c801300aa02fc1fd803d0b9e327c7d482b50732055c05483ff07960d943ab43fb802610e41188055007a00541958059006e05442e38c9f098a0fc405f82b1056a1a8c65081570ea236ca1d0c4390d7e10dc6668054846308c421c801500260e8447483fb0c06106c209834308ea0cbc25d8e270da1106e21c89b71cae0024003803507050fee00a8231074223a421c841b07f6004c21b8475063612ec56686d0883710e400a8013136e395c004836e874308c43cb801319c60e82209c5cb0b8e087c36843a187420fee21b8350874310841188015074219fc21c8437046b004c23a832b06361b441ed8235221603a4261829307a61e0a1d0c439002a004c4db843706de180c1c1803507273334360800687073f8c87e436f9a4e0d4487e86c1000e3cdc7a282e91fb63c6c312801109b61cbc6254231939608c21b2c723018e453a1aac68f14450ca66ba8a5884630054009843904620ca4301843708ea0cbc368823522160a4c1598e9900410cbe2e481a302e20cbc7cd4329802608c421c8015084210dc1a8832b08ea0c6c36883db046a442c26186a31d32191a18dc5cf21fa05c419741c389ee3ea455984f9154e070c227428598f20a120ddcc79146229940dd89dc850b286450e8a2b13aa06ee28c81ba84633fe433683a10eba121c26242238cde1d72107c9d513b6274c4f089dd0b063a9a0ddcb5f19d1064e7988a0e8323172c78c85c6802b10c400985fb002a1fda0c2c5fb1bfa061c23a40f19a2e004a00fc351003e222200ac0130bf6005402c805b006e03c41a38fab07e2009c19090831f52327a0a8c3f707e6171a078c439086e466486040378b920fec2e54015802617ec00a80371a0a03c201bc5fb139600640748b1f0b5200dc3ae40f188be199c11480f10ea6234c25e863881e3199c6d285a9006f0c847d44015802617ec4e580371a0a005201bc439003203a458f85ab0b520c6c83f801fa332172a00cc4c518c20f0474540158cce08a454385a88027004c01687870cee00b40098531002a28e43c387770d16385c16e82db086203c400c8b2d1eba2da401b8f450e02002431280051e22)) (q (ReplayFast.packedGroup 6 0xba47848f370c4a3d14008868b0d7a21a410bc5831eb5085616d8f6a8327004c10a805d000e1b1c01b8b7f02da43041088215000e004c02e86c70b8e0d3c5bf83310efa00dc0b8816d18a60dbc0a88455042e086c2628299098e0a7412b808903260acc50f419388aa366c5c18193133e181c5148e25190e31320c9c4551b360e8442188410f5e20a445e81930e9a2c3c50a42358e62312c814421b851a094a10bc215000e004c02e86c70b8e0d3c05f803716fe00f40b88c5302a208446cb821701d232846fb4217898a331c14c421580ba004c019821503723dac00442158d8e0d2c2e3421180ba004c67c87870a62385c3bb8b3714720b6c34587010b6a3c6c004800510d2004432082110bf6180c85289571e8a31f44b48b0e842309e402e42079cb227720e2cef10531017600a850d002601742ff8d5901520714005800f1726001c299853f01de04fc65d829b04920cbc14e816f02e21a2c2e5833106a20cb463c8b47040e28ac51e8a59203a2a0c22783a910921162103cc79168e231c4648b1903e22d643a3863d1aa907c625e8382838b004c243805c837f0b2c4f3419f88b2275a054c3f907fa171a02ec0150026017421c80a9001e10c4260819f00ae04fc12486d1065e37fc18d40a9802602a421c8015086e10c423a8627123d064e0c98a22837b29f453285e9142d02a602e8015002610dc21884c10152067c02b813f053609240b886d11c01067e00381c5053606e4110860306a2318a054c439086e01740099073056a3ddc47e889b00a200442e885fb0d160b94054418599e60a6a0b5c215042217220aaca65161e285a095c2170436172202ec01500260a2c02d8059210613047624015802a004c02e812b0bfe1e4435a841502a21be437881f11e4a15ec2ba81bd098904ae0cf800f0026005402e815500b6016451c812b0bf6128c33f8185037e081c74682e502d5081e1cc8b5483a72bdc53141bf8026005402e805900b6067c0c28a3902aa04ac2fd867f001e128c301843107aa0b940e981bf0c1a05cc14784c507e60fdc2e741bf85260a540df80e909862d5402641d3895205c464f829b01d2074a0c2cf2505ca1842095c431033e003c0058013002a01740aa805b00b228e4254803702a205b40b882e50536327c07484bb040e061409585aa840f0f5433f84190656074c5aa8e8c83a72e0c14e8455168e31e40348747116e2c1c45e886f0586074c11a846f040e08ec142836b17fa2b8a11dc747117e220c61888bd10de29fc25a8c8900c6139427190ff1cee34dc57142078e8e22dc583820707260a1211acb8308be32e2103cb8318f20fec53f846f072e3dec87f8f590e0a0b2c50b41c386aa28920cfd08300b905561b7908280bb0054009805d026b17fc11d405d88620174007819f0026104c3018351026a0554103805701de1b441bb829882ab05b40b7850b0b9d04d6218805d001e004c209860306a2067c00a8a390bf611542e8800b168e0a7411a820700ae1b4418d82c518f2070c0348747117a21bc22f8e8d02aa13ac09a445f87f635fc142845f04b22b8a11ac29d0862017400780130826180c1a880151472067c2fd867f08aa17440058b4702ea05b40f985cf1e4a1a2c2308235080231e40348747117a22fc45b886f18622c1c36d8a7d08de12e2285c4610525104e009801508620174007819f082610641a8445f9e56098c22f44b999721d94142841b9d66106a1cbc745116e2c1c45f8c31117a21bc36e828515c60e4c0e18311072e285a25ac3fb08de1b7487f842506c629da034ca8300d2279a247ca11072f1a3c507439398f211bc1b58a2b213e312c50b436b8ec21ed2142cd6914c901a61658068833f004c02e800b001e0dac301843106a2067c00386c121f9067e009801500ba0dac21886030bf628e414281cb001603bc14c829d1b761a2c2e0839702e6067c15690dc86d7004c00a8a3900ba0a140e58431037203bc14c829d07261a2c1b5848f033e42ec746448f802606e400583970833126c39543fb8832273c1fd89c2883331cc68083fb8e5e1d944648bf91632193c6524397826204ec162803d072e127c5e7919b018d0e5e63c82671a961cbc3b288c917f22c64652864f1e4d0dae0098285037204c4218800f0016007c660849b1d2216ac2d484b902da15dc1b585ca8727072c14281b901de0a640988431001e2b742e385c91b7612e41a8816d0b5a126c1b2c36b0aed0a164db839280bb005451c801306ca17442fd8437087210c47bb88fd0022226c443880b11420174345864f0e2a02a41628cc2815310dc21c805100ba202c839864f0fde08bc4ac8ee7053a05aa00ac013015217fc00a848f1726407c25a8013015217fc2478b93001e356400a82c5037203bc21882850ad20cc41a8850b072e3a34156819f083201ac1fd85c50de90fee14e8c79168e172434583fb129628ac51e8a59203a27a4541899509b602c45bb8ba2872f0e5c14c450b8e9e00640c3850b023642d22b4c5ff0b8e172c345816d02e20a6414e82af15c2452c1fdcc79168e1d944648b1916b23c82142c48f002a02a46ac80130bfe06e42188c7901de12d45a3800f058a13bc14c816f02e2172c2e4833106a21a2c2b4844f15721d944648b1907f60a1425e8d21180d12f625e8a28850b113c5a383831a420a122b4c00f0bfe) (ReplayFast.packedGroup 6 0x2b629e844d208a33742158a8503f614342b68825114e22b445288af161630c45ad8867162a117422c8dcf08fe02bc2c48a4f13be02d40d080ac815f14f422690450ada10ac542850d104a22945ad845d115e219c23f8459114e2c2c58a88ad10f630c402f859319ba092c0fd816906b2057c4ed89df1ce602bc1ed89d0815f0ce43468825114a2d6c6e788a716162c544568c310e7e204c12382450f3a2a6c3e98815015e025412e8b7282bf20944528b5b08b211744538b0b162a22b443d815f03430d6441288af10ce22b4618824b149e39cc0d084030d22374c4d441a1904a22945ad845d016602d45ef8dcf08b22a643e487d5103e025419f82f116e505a654290451b9e116422e85670bc202d4056815f95f645dc55740ad9ce628346a28333028e190c69f405f8a7a1134822842b150a14342ea90210e42229c45688af10da30c443d886708fe017c51988f5143228bc51a8a37230e28c47288f491ce6300420a8d530c7e0c2c20186dd067a08b47f0405f8856143422685d50a7a2a1439088af10ce11fc4528b5b115a21ec4538b0b2042411466e824b03f6057c58a84590e1e373c02f8a7114a2299c52e8e7315f633844f08339016a02cc0568a9b0ca605e45bd405f889a1754215853d150a1c844528b5b0a1a3374125904502be229c5858b1503f6017c1ac88af10ce11fc456887b163221b4810816914a629a452f8f8b15f62ee453d8eb1034227ec39f88a28343297c8108eef0c7a2dec0ba900482d311342ea842b0a7a2a1439088a516b6143466e824b208a057c3878459114e2c2c58a88af10ce11fc456887b204205a452d8afb067215ac5574169889a1754215853d150a1c844528b5b0a1a3374125904502be1c3c4538b0b162a22bc433847f115a21ec436902109522ee431f870b155605d418581df1b9e22040d0873f1026091c11f82450006277c41a8169128106864fb81a113a1077e22690210baa14f48228cdd08562a1425482db03be401453689e703432bec5eb415f8e4222b443d8c31114e21b450e8a23144a288450f863f0e162aac3468aaf062a2f7436e815f103608b43f6405f8e4222bc433847f114a2d6c456887b1862229c43690210a7e459402f8483160615a422c870f1ce62ee457d9025067218fc3468aaf17ba1b740af8ac1045a0682226c44d0ae21b242b984bd14be15bc50885f7135915ce36485f10be6179c4d3856f133915c629e8f9d085614f45428721114a2d6c28686c90e2211641988c6320e5051e20583331786051c2b1456f9eca068c839456d88561f321edc2db07b515ae56089dc8983181c51244758eb611d43ab43db89820f6a2b4ca19144a280c54e8a208acf293c50e8a0912f228ba29fcc231439142e2218a1c89df015c02d81b91fcd12f62f689ac8977193c4e444b99362193c4d644b594c62cfc53644a38e62187456a907088bf117c31143b987a63a321dac3b9076a1572243ca750b06298a1deca2f0f1e2932104c58b0411017e39088ad1052017c45788671862229c436902111fe24ec5068a671466293c5348a5b081618fc3d68101082a1b842b183bd0d22051e0a38af088f7299c51a8a0f08f626aa23ac2e31ba907de0fb868288c33fd436d445f8e061882227c15118ba16a46d685ba884b29ec5ee89b08833115483a8b19110210648388933084a457220cca7b14ea3a5c53144158c7e37443904413938227245e189b8857715042a182ba85ff0bfc2e343fb970627f445f8c3111062f7482c8425134d0fb61a885c6857b1b1c15e43a18f0a30821ccc6b315a105765c1815d10de0e644468b190f96433a1cccb8320b21b6c36e8f5521fe1f3c6db89a4872f15042a18008872729a45d48c4d13510e0e43a812486ef21bc5e5436f89321caa1b5c5eb1d410d56346914486971b140f0432f89322452196c8751c650c6e2a08b368587182457e41938bfe064a15dc35103210ace3c68724851f1a3c51a8f59141d0a363c682ba851727bc4f689d11c7225f2108c63d0b5211520c1c6c10c7503be009805d030601642a182dd01de31643be8fe71c2e1dfc3c2868b087208440078295053610c414e84ef035e05bc0b882af068e252c1a882570b9602242e885fb04ce288c5148c2f143d099e22a8d9b05660e8442188410f5e30c445e905917ba3b6c4d8421181de0b7402b81848307017400981830bfe1e142b38f5d03271acc7cd418380ba004c0c1853d0a82064c301823b0872084211dc00f000e0d443648c62842301740c180130326180c2fd85d10a820844839800905d2356c79b86251e8a4294008803508161554434821b8c7e2c3c10ac9691899064e02e81830a82004c10a8193000a0b6c0958b4a842b001c38086c9065d064e02e81830a82004c83980090065014e36480530686171a0c1c21100ba004c10a8439032617442fd8603007a086c007800709461b1c59b836f18a61df439184550cfe10c405f823b046a055c0668c6700260dbc0c18a251446267c3038a29210a22346264157a202055a0c1c01306de01743638ac502ea05b40b781830b9e0a647b183ed07e60a741e99041098e106c54a874c846b349c01e904f046908ee693803d01d20a340ab80cd014a095411ac2671e522c147938cf1046a405c26d8b0f152a2d1210dc0130c0617ec10884390026017410a90830012))) (q (q (ReplayFast.packedGroup 6 0x21bc4208c311106219c20d843f20b2019452f893714160c1c0da41d188aa298c2438a7b1d4e28520aec15d17f1017e215910701de0044002843903a21dc4009805f003a074c4a58dfb03ed074e215910701de00443c28005087207443b8805f002600740e980d1129607de02c80bd068e0504024811718c1074e345845503ee074c7d98dd91e190746883842b0026017c3018437087217248cc81d083ef252c80d41d19b06252c562405f8022441c3c28455000a016421580ef016e00740fb868b086e10e4028835117060744263912b05b2083c02f80d1098a0e2c20c888d015f10945ee84db1349017e057805e841f323451441d18d1603bc83a84550322349c0048b83002605a418a823f015e08d4068838b098a39340e88f8d041e172c8cc82530f6d057622a815c841f1a2c5c18d2708aa17040b9802104aa0224221826710860a84618842482bb05740e94169841e278a057c455015e11540b48dd9042e29d20c8ca29144a287c2608191140508d622a907508322234212905905420fec25186ff047507de8838785000a0164008842b002600743be813b086e10e41a8803d0b9e171c8cc872322ea2b1411a4005800a441c21580ef016e0b7a0c8c5e91f0100264fd89f513fe312c4f54005a20e10ac00980b7003a1dec3be87850d161b1c0c880050012001c3018032802310ac8838013003a1dfc629877b166e1af40088137056e10c40fb42b78bf635f42738019082e2dc20fbc01105d210ac8838013003a314c35e877f166e1dec3c08437087201440fb84f7056e2a5c119802706590ade55982b71a790cb621591070026007462986bd0efe1dec0088781087203bc01e8131027611d427c8dd6862b276c11f8d27145e276c5288a4d02be1c7439f858311cd03c651189ed144a287c2608a030e7e17a42308e9680230ba421591070026007462986bd0d161dfc59b8781016e00146ad80f10022180c2e542e98856441c00e877f0026314c2df872683ef1d5c3ad81f720b50aee1968bf084bb17e42e3424f9b7e24bc74341b58c821cc47c087e70806102c18b840d102a117c0da87c4847729c422a8a5f0b06463a10bca15042e298a116c22d0c861b7211bc063162a1b7436d83b715e1086e02989f88327052c4bf4191800a00420b4c65b041d057e50e8a9f1499004679b82e90012001c7a2862510d2085c00840b788620074215910700263dac10e842b00261b2402b805b20e61724301823a815f29ec6ec89e280bf27cc52b89db14a229343228dd880a727ac58789f4806b146c58d401d8856143429e85410a86014c79b83971faa356c00282e9000e007401a846b00be004c07781930aaa3dc400888690e7e03c431280b71e3642bc60e8f59189223047a2830510ce180c05740f18bf6064205bc05f0efe014c1cb85430a8200140038d5b006a10ac009855510d2064c00880ef1e6e0ba44ae82df04d61de4428868b1ac63d1407882170c4902be69d838480bf014c63285430a82443a029c53d02d2419c29e9087043610ac286853d0a82150c0fd805f074a1b14883801302be3d4c72a877f02d202bc858842b002607ec55e84db164222f446088411096219c783910903362fb42ae855f060a310c2008403004e052c301833100a6116422d806f0e3a00a405b40af93e624944af89fb13de44ac63b823706621164424884b16162c64431824f015d08de4fd8d11032227d430189eb062234cc5f6421b80be441c215801302be39543bf8f2084271c8c7e5415f8856004c36285430a8214f410e82190372155431d86031e95051e4f38ba7164102be58a89f313f627fc8958e731e0e066c2ae83b5199602bc32b8e7480db0c2c2f58dc31d65014e3648b9100a5017e2a0842b00be1aec88380131ea61e142ff821d04262cbc2e6806d06e22e1a057c4db1ce6066c3e282a90f71017e29e850d0856017c00980ef015e051c5c1815f144a294c51b8a7114be27ec23585830435057e02f842b002602bc0a38b831296244c2f58c66828f017c057842b01de004c29e850d028e28945298a3714e2297c4fd846b0b061cfc0af821b9296278c5f1898e83bf1c744f1415f94a628dc2358a110622278c11f871d11ce0c3c263913b0c7a2eb20a3d14d0856017c009853d028e057c693414780be10ac009853d01de05a428681470343252c48a414783be051c5178a31140a06844d0421592d22f0a0a3c3730c7e051c4e989db13322c3c2058214828f160c39f823f028e3d1a0efc1df13d5051e31f8b0f062221cc436879f061e21144158867111a005c38e8bdb1bc624844ed84d909ba051c79841df93e627d44cd81a18816086a0b4c42b1b19057e4a58d98815f10ac00986c90a7a17ec2b78437057502b64a58a9080bf113429e842b00be0f6c11b405f8a7a1134215805f143228bc51a8a37230e28cc45988ad10f6176c08c405f889a017c05685e314d102b62ed85f31351017e66e805f0b2614f42269045049610ac54281fb0a1a02b45118411127e25bc5288a67114a22bc5ad886708ba11646cf8e7306760ce405789e0815b017c2c9853d089a411466e824b08562a140fd850d015a28944b8894314a629a44128589115a2294457887b16b6219c57d845d08b2367c739833913c602be41288af10ce22945ad8bdf016a02cc54c87d5102e02545b983b5062d) (ReplayFast.packedGroup 6 0x54617f815107d90cb613e89a285a328bc51d84cd145900460088dc085172c1c5bc4011865e00420f8c4cd149600cc19a414793b6296452b82cb066904d626380050f0a0b44070401187420042062c99313ce28a45418a49029612042898c1f16f100462ff801100f30fac48a4011826a00442ff814701de334418a80e11eea01e40628a59130e276c50e872b12962d94234815f17cd031603c814701de004418a8f75026a038466880c5146228644c18a3d13ae252c5b28d27140a351c46540c58022051c077813519a20c5403c8f7501c231e414581f1124223944ad89d513ba279c4bd89d908d6252c06289d316762d4c1888d8504160b3c1ee8f070f8a210420288bd21350a2e2ff8135002240745418a2b136626544a58b8500323c1c837883d17ca35320f8cb67122a0316467886711922c64465884b108204d407080110bfe252c693803d08ba11642af80ab0662050c6a680c5011207c412e8a29143e31445114079828e03bc00883151eea04d40708cd1051603046cc8c790296157c42f8b0700f228f45b189d680f3052c0608d990abe217c58388611632218c4208079182e2484472895b13aa27a44f383e719c237d47258b3a862b1e2c73d82b10eb22cac864811103890a2e09a9014828f2edc09a8315129631e4548828b028e26544be898306fa264a145c135062a252c1b4414785d23ec478e8a910ab2146459d88cb1192212c58c828b1c72051a18ac135002217fc5db831514b22a0c51584db06590c561998d2718f22af42ac82e90a322cec46588c910962c6422c83311a9a0c548ab848708ca27fa199cd27147628c48828a19140a2a348a3432d8032280480c8b4316410c7e51889a113ae281427485ef084d0c5618a82d99d36279a0f8c2d903e10c6e63c89d5143228ac64b8a1b1bbe2be43b2431593aa27744f0899913a6279c16f85ef06222a22174ccfd1046439216fcc7113cd0b665208a490c8a291212ece35088a28541888a6283e3290450d89a3148a281c2c183110bde1e7a0cfc4d120dd00ce16589d8802300442ff8e4480230044019834d002200cc17c819f1b8100ce2ff8032833f30843c885ff002209740f884a51a4e1e1463c878b001a31d42d48033007a2d1c31e86750ce61b94198809d16463da40d28057017e03140a1843701c2334416c884b033e2aec2af886110be2c64583893115063ae450042d990c6232c2af893114b109761a1803283e310b4008416b93062fcc51740118bfe1c9c16c85ff113e004433a804d0b520c841e3816b0d6a1adc78140118bfe0044019ce0f04b900463c8878b0bfe00cc21784390a0a0b643c28f77010e0214041833100220b7c0ac811f055e07c216fc94b02ae32a20f8c0e119a2366454881f1150629644f48a3d029a26520f8cc79101207c2008c2d900b2015c1a881a50bfe172437280110b510b662ff8435006505ae2e486f502d6069216ac9db0a26276215ec0b10e3a11dc72342b79eea1fe2146c6511dad03860708a4914ae132451442799a3228242428986847b38342c7865c83bb077411e865d0b22204a133cdf101421d4c6f5831f08a109665ee823b918a30a211aca2b1bd232e210bc28505a9083e465876683ef152c002855083bf0f4428341d3888603842648a4883a3129c51e41cd801a02fa0b4c1691b7a061c216842f110d05a64f48169036b00f40c8c0a309323e5c067416984d626520aec2551d1e028c0fa804c829b154c2298a4b19a2133460b41238bf600dc7d640cd92622db489a401f9be616bc0c48187039a0f0c02640199456096453240058032001413c9106803300148838e17085603bc29887870026017c6fc80cd00321ddc3458cf9051a41d41cc84310ba217ec301845500a6048c00f8a7113c6297c5088583084d048e2158005220e004c67c80ef0a620a341cc87870eee1a2c70b805f1bf2033400c85d10bf6014c22a860302433ae441d88bd1356269c4ce80f190de2c3a029c20f1449006688380050a621e1c3bb868b0856004c18d839901de33e44f689f913f619040788019220e10ac00980ef000a14c41cc87870eee1a2c4f68cf913f227ec32080f113ea1c9424d805313d621b42f4888d231503c64fd85d10bf6180c8c5896900a5033600291071c2e14c43c3842b0026017c0778df90eee1a2c18d8cf9051a41d41cc84311476279c4ff871d047e033407880199602006424d84eb1e4a10dc0c7839c81e3279c51d871d14f641d422a848714c6456c4458c38819b28a42e885fb0c0611542438a631916285205bc12301ee0532036c641177201b449540af96322efa032c6551c3d017e3648776803f077c51b401d88d233ec693401186da1caa002c4310856441c00280098342004a002c42b220e007400980050d7a1ddc0778fe7086e02dc0048f3d05be0d4409885550b8e1c8c710803d019a002c0b68ac5229d00162189107000a153400e9107001210ac8838013000a17ec21b8439003d002621580ef057a004a002c431220e10ac009805f19c610ac88380ef0022001400e805f0ef6004c3bb86b308aa1a2c00484c705b2416c1c5841901e222345c180ae801310ac8838013003a017c3bb86b300221154002877b0d1605a469380ef024241d4254819100120c5411f8b83046a0e2c82d8e4d1f1a0574129817503a2455c45e88bf1182)) (q (ReplayFast.packedGroup 6 0x15ce4f08a5116f229122b8cca9094915be5198521148515b66f08a40882708bc36b89b90bea104a1e4c3c90092045c7ab42978e662c644088749095e0a7406882968ad726ac32289a682cf163440981670b71026e04d898083d307a42e345698f620e722b3c50f182d156670a88910a0d15563658254879b0f5c6e541df8eb6077c3ac43338666132a03ac3cd00e915463bf8d648a830cc42a0454f8a1e380a1edc72b0e4e12343cb43878a8e12f205dc3db070e119c02c80ba8a9717d411d4547801e306a2a2cbef1885150e2898b348a831a2c688453d8f1a1c9a298c7571a5a1d62088c78b0915007e08886671cf22bfc46f811d003d146e33e906089ef14e427b45078bea38ca27cc49f1de50ff63bd87790d9e07ce1fe81f680eb199c57f8757023a01340f98075169908ee11d8e32879b19b43ab8ac9079a0d1a27bc53b03c112de24a8af4829b11dc0a64379806e172c68a907f06f111c66ed874485c3174c34b909d0db50ade4c789e3146e02c423883d083e326fc4e789b5137a26ec29084d10fe5051e35686ab0cc2199432f86290d621abc0f08147026e18ac14c82e0828f04c409f868b0c7a105c82d86e7053a3c8415b8f75058a051c07081f0856f0abc17041f1a0ba12dc53289cf14de27a42c087e0828f4174162842919a2051c79081f1096e1d3453289cf14de27a445e858104720ada279c63307ee18e2275c43308620f16319863b078a0e9a273c25304aa3bc414c810d1efd12f621a84331b8d0afe3bb877918d204fc0f0427984f231fc6cc41b78932028406540639a522342015c58106160c4c00d88790e721c4c56c869511561fe4015876302ce23244668811110230c425784ad00c601ec1ef87a50fea20c41ca863f057e2b6c0db8ad2882b105450e44a7943a27cc52789db047e2f4a251c26b12fd0976431886110822c6412e8c191c6d120e5348a0d078e296a172c299052604dc172447f8d2a39aa0cdc19b0aba037c1eb883288eb2ce423a82dd05b6078223acb390ef631b42a381e088c3280c50d8a1d1432349c70a8c13173d0e76205839c83a7212c4208d270ace074c886445f9ece2d0c71a445b83960a62226c4cd1bb6326a0c4c5ab0b520624192804c884f2654347898c83eb07d40c64425a09a29f220dc05b0d7e3a0a20cca090a26285a20ac4c10ab910464ec84c913b5103666a8762880b1a3c53c43fb8e761d0451e83ed800a28b21f3ca630bd626c21f0cfb713dd0f467248af91bbd0e7e2a3854503c10cb638c8e5284171d8c10587668563102c2668f8084b7078429c8f2283d7125439441e78a4239fa0e7c9e313ba174c4ef41c59e3e28920b7d0510ef20ff43bd415d82b2047a04dc31112fd00c6158803101060952040c32d130901464c689e108ee305a018c03105620204028825304aa02940e24051856209540288eef0cfa199c1588081006202947828e408103014477782b1010219ec0ae408181020ac40f7408185623a6414c813704aa10ac04d4055931629a45278b5114190146028877f00620ac40408e5f00aa1dbc28040559cba3b0a028c2b10eb601540288005010313cc02e405585621d643ad83d1001639746a7804d1bca020412d405185621d643ad83d11cbe07ac72e804c80630ac46f8825304aa03bc04e809707c2079c02680310eb20f443ad40318562095404b82531be203bc04e83e102de371c0f3804d0f1a1dfc202803119a231e40288057039e2a9c1cf86310d1601543b183fb0e7200ca02ac78d157a232c42082b104aa02746f880ef012e0f84129816f03ce1dfc0288057039e2a9c6e3804d1dde0f3402c878b073e18c436980550e4616a4263878d00623344202808907da1ce41f340559de63bc2028c0f51b2a0b9414a403184aa025c6f880ef092610cc02a80510a9e00c21f0c2b107c110163bf914a87f71dac37e876887db286c516846b08850f1e1e38bee87cf232440882b104a612bc06881c487c33ebc74c43db999e0e1a1e3c83f1905044615887590eb62bfc58f867d022243240c38e408777345418085ca876f278458789dc874b2fec51943a18c9e326a1cec14b091215921cbc51309950df6505863f141d0dc66518a1e86db1a3409243678e7a37321a3c6671b550d06210908a867f1c546ef85211a49093639c8521184d08ae5f38b78818b295c07080c48123190c115403989922fec6b58d190dae2e0c2d88453049a23ec4b58a0b14ca26244d3840b0e72144c01c8d4310c621844328841104e20446188d5706ce12b4186830707be0d0440e882f072a350432187a30122110a126c4c917f635ac68c833f0622093421f89951616144c6b7433f9ad62fec814404f8e72013c3b1424d890213245c48311081610fc4218b0b105221846ab89b30a262fba11ecd1103d33df42e541dd929e315466a8f2d0ab101d620b811d0b5e0f3417d804d03d218e2000cb1916161ccc71b8745087e078c08183bb0f721e9c02187d91036221419f8001012a09340ee823d1025000600080750b2a0c5a19fcb0b087e0eec399881106220c1c32e81dd012a01d403988130c2e30b20eecb0b087e0eec6c481dd0f390cf6399800100e630b425783e107290cee28c850f13d200144ec43339a62233a197c9df13d2417434a85130e721d8a15ec2bd13110bfe51e89d7147605ac3978b3316c9) (q (ReplayFast.packedGroup 6 0x2ea481984290c5e406c46686951862060e6408c4282a3028c27d8495029f11442d0872a823b199c0038f751be6197c31e905d05d205442e8860922963c8408e80e102463fac0a784d115210546393872b08d20f6c3cb829f02a229ec5418a3b14da29241268a1482a31c9c3cb829f0e56127c1ed8ba918de3dd4174914b152204742688fef029f291c4d189f10d2a0962091cfef144104767c990b10d2a4512074c62f01c22dba016ca25056e291a003c007220e03a4215802c81d3441c2fd80050cce197c00387f681cb3ae48954007800e441a01bc2d3044e327200ac671123627fa003c4391ace001c00a8df301ca10ac00985fb0986047435f8d73006d001e3358f251be610ac21880130bf6048c26283a30c52054461a8d1101d2126c0b680070b5a053c1b241238a6614bc25f811d83c2071c0c140e9801e068c0914015802a10ac07740158a62001466d8015023a14cc2978df301d2078413b80050a5a41dc29886670a1a09b46844277853641ca08ec005002a143431e811d085609dc52a8a81144e3b8439788b7160e0014540827b14c21d9a13bc53104ed0a6e1248fd915b909b631e862d05360a64162829d0669047629886671a1100562988df301d20014333863d08560054807824908b60b1414e8431023a09b4824411d9be603a4807845b023a13141d180050cce197c21580150cd21e4c08a85311c9e15e4053849d132109b666d9077066a402c13682168a6337cc07486691d1a116c80741b788a6154c28781b7206d140e2908fe91c9113fe2bc857f0a72029a0dbc005148d04be01e81b709323024097842f085202fa27ec42d1b8d13063ad85031a9d0ae615c825482ff08e40bf8d70869b003c1a6823c837304fc0dc447994fa1c5c4f1409389920c442f780928677205440d87f10f8a010c569851501b10ad60508e048477293c6bb8a58846b36442cf421b8596273a10bc9db0676275a0aaca05146228bc51a8897146d017648a805d01e31e34574405d922a10ac00980f100ba17ec1f5405d800a10ac02e8915008a14c48a690b11706085c0aa8371098227b210bcb8305d221ac4368b07111a085c31f821b046a1c5c715421b94b226cc6868a1682ab0ba410d81550a7e2e0c11a84fd0d1e1c5c587823a846b27744ea89e313b6225c4e941bd98f229dc50089e9047e29f40de857481e3001448a8531008a10ac009805d056214dc07885fb056a360a078c2e918f203c44fc89fb13ea32544cd40f1970631e40788a5f149a0a1411d8a0a81e331e411a82e90b1613fc27e8479119603c44d5458b98f229c44f190370b06119229bc00518f22454298842b00ba01141588a7714fa28044d989e9142e17d411f85370aeb299400c8ff08a6f360c00985fb056b151c15a45318856252c00944ff9c5638a211dc23b134d13f65058a0f13a6267438b8c948983289451584c113aa070c60644eb869a171a231c85f160e18d2158c2b1000a2d1c83e803108c634bc23187371a01118e4e38737139d0ac623182b080bf1dec59b805f05ba0782267c56318262f7a253c9a30efe163c4d18031137e358c50382151a2e290210ac5f5045e18fc10a87ce85632b2c1588a7488c7129c522846313b1129e39e89e10aea00c428444679f4e140433e8e7c88c715d4018873d0b19087610e81a8840f1bfc38b89d313c6081c4f340b9817214dc23344358c0a2c4220ccf6109d50d2e231872a804b00944ca43478cae0aa47054315980638da158c73d149109e639982b083cf1b0c1a54135808a199c09a85fb0852004c0f380750efe12f4219843504f2428c6d188d309e618cc1d386d300920f0c02b822101ea09248c14279886612f433383471d223c040118b971b49079e2148f05097904d658b86670b5208a41f290a30062133a088ce55188a04fc0b781f680c30cdc6f78b9e808b01840228d8c80c316d448a4045887a3d045da85ff02221e2c0308045062a079c20c8f1302de360c27e813504f2129c2bd83730afa0c4434586ad087e15d441e88e715e60f843c790328833079c0308045087a2ed4305878b09fe3b7a0f3c11103ce10646c144a79e822ed42ff81110f16408476886610d5a18c41e1853088330c540308045087a3d045da860b0bfe1744088878b15d604d46938f1302de15ec2be868b0d5a40842ba8373062210fc47383e1107a1064579878f1485106621e8311094e239c2878d1f13be08fc4fb4315976a182c62141e7862a360a030cbb50c16079c4ce9027176a182c0f3806109fa4342030cbb50c163d040f38a07142e1ce42ff8111087a1e2c50484190992018418a90d080c328245068713141616044ce88ed13d6132c5fd88cb119e2814693884b10f21fe44338333032e091c122806083cf3d045da85ff0f16360c01881e71486292c2c58cd50b2a2fec27e8a2d1cd228fa2cacf410101079e48a8d830b7200c47a08bb50c1617fc2e8878b17f631bc27e8cd103ce28f44f48a6f140208fc2ca41e7887a349c2dd8a4f145e160419b88b503ce131c73c8a508b771324641883d160e2d6c1cb91628b7304441b945b589321e2c3944597933a26845cf89a88b2b11b42c08337116a1f6c2638ed10ae908ae264822a8b1f261413789d88b1b268c13289be8b170b244f8457d8ef204fc3bb457b83c207dc35d8ad08aeb3f044fc87411489) (ReplayFast.packedGroup 6 0x16fc05c81e0876f0fac24687290f1a04a42e890b106e63634327808501de3dd41db813309a227640198717192a2914144868b19850ede3278085189e22f445f886f18620fec4e98999076e2f74345828887f71c5c62788b7160e021416584f11c561a2c82a8289897a072c20c8ccc825302148a583eb091a1ca404282e90f1a00545d885d1216203042298553025227744e9899905b2256c49089e713aa08bc1f4864f06223b9c45e88b711861a6c34e886f10061ecc2cc82ed0e0e02dc14441298e2e09a44d3899d11ba254c48c89b1133e12e41f48dd906223d440eb88bd02521a6c34e886f153214ac7dd8598807f1a6401f43e98c9e3ae21f2c8f90e5101d62688b20803f007c03a43799a560de21f0c67913390f6e1888645087e21c449543c987c238644eb408b90de21042cc8445011638321d1c4cd089a186c7a1400189a20002145c28b116d0b7e3a182de86cb00446c142df86ca0b7c4d843658ad60b7e13482de863f288c7b38a44859f149416787668567127c159431b88fa312a181c5f518990bfe28f8ae485c317a42058af119ce1b8434e87c505190b4e2fd83e4849b11b412642c38992153a15bc60515e907ae3c681ea82b3144c26485d302b2232c420802b087d03ce3e080f2853f17a4329817d1ad90a4e225827b830e053213bc69d059a1d92000cb0b000238d2136c5910c3d01de3bf8778805300a403b425b9eea0c6a12cc3fb063d033648d80cc846700142534039887a00e2113c75f0b6d03963a180e484371d7c46340b188a602c210cc46b16c1082623b84ce80c31c6403041cd8b020b820e3c5dd155107068328b9a837f16047de41b78e36438a0c1c719041105a638b846482b31c4c23f41538e2a32d201ac71d0069007600e8a8482a311ac655413d8e2a39aa09dc6bd0c6103d60e0900e81cf039c6e340eb81d6371a04bc0971b8d021e0438dc68107020c6e3406f80de371a006c00d01e902f600680bc8017002c07a4053944227b40e280528267268c268899e822b37cc279410b899204f205fca4914ae143c51d409f8a1e102c70a8563099a033a04cc1150216116a02ac667013218f432f800700aa027c5d48f751a0642c469187b7136a26644ef86950fdd027e32f80990cce0154003863d2162027c05f81bf150502fe0998f751a4602fc1ba4133843626d205fc695059604cc4cc409f8cbe199c02a809920ba236c85880071eea18f404f865f0cce026430483da813f071c69140998cce001c04c809f00aa197c31e80bf01c2340c55c90b10c12174409d414f8c12271469a87cb190e0e4a09dc13b117e30c43db811a817f02fc395413b8f96326c4df41259466177c4d0411b933234344e940bf817e124c48a40bf817e027c04c8055000e199c32f863d0f6e046a05fc4a1017d046e8588ba90236049451d411ba1622ea455c80e113ce046c234850f193622f445f884b1862165c1398412824b28bc51689a1140a326c08ec22f022d046e4d189bf140e08bc3e58117990e2f0a067ca570296264a04fc8db1be601548a78499013e00f40678df300aa453c24c809f022e053a074ca09140e25fc4e980e3899a031e23b856681633c4c836901108ba2e7c058897e817f01548a74099823a03a43c380071be619a432f816f122a054c24f8d65007a0f2427f853509ee14ec3ba811b043218ec06381cd074d0216575891480ab038c0038df30cd2199c32f863d010a3cec05f8e8d023a049402a8609023e12f40a68d9901c202646e382fd06020e14200825501122af40ac81510275056651d8a2d14322e7464d4151836e143c4d18a1b148605a46af8442827736641b4855d10c604ec4208443144904ee43188651082212c618844320da05a44cf411f830e364c6668ff70351015605f86691d1a19ac02a85550529015602a86690cbe038c05f811d083e3a340928df3043a0b7416d87731b26078404c8dc706020c0c1ff40558cbe038c05f811d0cce19a47468125010a001c6f9863d0ef21ddc10e82dd05b614346c9815903c212f40a683f51e26366428280e10c763c84148811f0112074c43188bd082a01540b5874516ba1ccc68d41258d8a1b0c31581e105ba0a4a08ec78701d20b7416d825a817f0fa405f40e98f0e1dec3bc86c509ed02fe0428f3b01c619a432f8e890e56391439385a7097a1e1c0a684a501d20e14180835715ce02fa074c23307de02fe8288fd0810b038c0038df30cd2199c32f863d15d62c8c04e90b11b720fa4880872b07d606d45d4857101c2021479080bf122e24143a2813b117e1df4618868b0305038e08e866916463a340038df30cce197c31e8151097a038c0748227229600cc09281a38a423e92092c22708de068c34a905d1eea04948154227a0ba3dd4016903f038f068c34a8765024b23244668b19186204944d8899f1ece268a0d1ca6d13be28847f7856f0fe500b60168a7c82d3177c62640e9814613ec24a90b50b4e1142071c11d0cd23a340a884bd1646001c6f986670cbe18f407182c501d2053621784fc81d341046688f7501c2366407482ff14b227a40a6899481c7410466885491eea18f414a829301ce038c0e4862d0c56371c0f0842d060203846cc83ff0e8a10044608d31157905460e58187191e3fdc172411d823a001c6f986670cbe05a47ba863d05d205443cb82c3036a))))) (q (q (q (ReplayFast.packedGroup 6 0x336425640918386017406b875f006a13d404582b306521324289868f0d160d242b990d5091d022e02e80d703861a3c3af82b1084e022c3c683291cce144c264848108c6157a045c727006b00d407e8091011604040f58a50820300d427a80910c0600f42a98b05029e3caa06bca470d1e2912048c091006a1d7c38b84790d1e2782048c03503861d7c06b8d7f020226ac0488a8a820303f401a4091811600c45d8803509ea180c3af805d21621a3c5228a0f01221e341948513171e132423e8332812300d485884f50c061a3c507808b00ba29143af85fb050a2ba45fd83290122055206bd0b1006a1a3c6974091971e361201ac08b0d160ac404880850efe314c03b857d006a05140fb8f1302f629a453389df20a200c4738823901ae046c410810081af00c47388a6714d20ac4233882101ad05ee04880850d16022c3bf857d18a605140fb803500ee41440188e7121621a346974145828a05be14490b0828b00d404580910efe26a45fd90308253067c50840358116024401a877f023b2fec48a40358c0617ec045868b01221dfc2be8c53010a174415881f7028a047401a90b0823b2844507899d141628141be89d3032226e201ac091010a1a2c045877f0afa314c0fb81290ba2022c048868b0efe15f462985fb0c0602140fb811d00ba0ac40da8035148a08cc0b74035856217440458091010a17ec301811d036a00d44f0899913ba08544da40358bf63f742e8808b01221a2c3bf857d18a617ec301808503ee0f5408e82b1036a062c284871d08e61a2c629850d0d2618fc2c1817f11ba254c48c899704721fec3f2830f0ffa21ac184803508ba166c3e480b302f505fe2c1863f0e3a1dfc049817f19fe26ea0dac9a514a229344ed89c10c7e06462c1871d02fd062e04580910d161dfc2be8c53010a07dc8a781458efe04a6018816e823b00f4042805d140a28d44d08a2d09d228c451789d70c7e024c50c811d04de260a08ec085145e28c44d088f3042a26f208dc08b0d16314c286808500ba0ac40cf80670816046c5338a43146628845e084c910c221944088c31095a18541c9411b8d1a071452282c314690406301860901af296c52e868d14bd024653e82050bf60a1430189b30116174404880d702020064811410193d229dc2c18a7d0c7e0ac40de8c790062046a06bc1eb011502464f48a7714fa08142fd82850b0618fc3018a1713661a4c348808b00ba292c4ba8911129a174415883290816024c515842919a228f463c847302fe35fc09789951f2a21344258c3110c60244080408b81ae04a404580fd8d1e42c2045c0fd0bf6035c002828508aa062c2e882b114e229d450789ab14ee1a7434d811d14a210ac0e180ef06222ec4045898d003228d4147871509c613944998f51046a14a40be8da0811703bc5d88a0f000a29dc4d5896f120624fc158808b086228d2045c48506223d6427184e5028a22f4437808b053e1ee20a2c715049e36fc3e2808b1a0e14a4107411d81ae001407e85fb050a29d40c58a0f0aa6047421582e6823b0ac4538831b0856288a080c4890a1e04040a2411b82fe273a06bd0b101fa17ec08d80850ba2062c06b868f2295035e042828508aa29c453a89ab148a29dc139869b0d3a271c06b8ca5063e0a746f8827d084d035e53882b1010a29dc50788bd117e22dc437884b18622c1c4078c4d080e04742cc859f02fa035c37f84d7059e368206bc58512de240c49f81fd059e36843d48a99106a35ec1ca80d7096104760428a77141e0c441af835b1446054c2148a34823703f42fd84550316174408d8a7114ea297450789ab148a294408e83a0823703f42fd8455031617448588191157206d44d889a3132e326c45f8c3104c6046a0dac1b5041243442668a41042a26fa0dac22f036a08265318a15042a27320dad0d1022f045c60e419181fa17ec0c5803d0ba20ac40c88a57134a29342c19015130e053c070815f06d5064601e82b1032226c44d1899d134e13342c18e590742267c460814f10ce0e744bb419188aa00f415881911492298c2438a15012628a40a790408323064413e8989130a25fc1d0840b190e0c0a0c8c03d029e3c5445f8c3104d2046a0a7c49903220ad207ec18b0ba20ac427a81332162067c104803d040a0014042806708160a2453389a9148619043488693099a08bc2b4814f01fa06d44c542898d1a45320dac499036a0ad2102c20514dd03f652184cd0c82288478a847d117a22fc4608c49108230c4433830d1c6a02445f785650a2a03f469f42098316183a0cfca0d0d1a283a0c5d0b1229a180c1aa413394da29ec3468a74825300148a5412395be29b208fc5fb069904562fd85a88173062c2d685a902da1b9461a40698816082200cc4291b060fac2e8848d0e521e348588085003213e47f5801301723c840348055020b10cc25e818704a60b045a640b989f212341f585d10e521e3485880850026417405c8069020902e625e81870396047c63581150da501a682e8d4909ea01a40998123045e02e4268904b13aa369c51182cb186e190425584228173276452290eb10ea34e2034c0691332277c4f082811d520db2034c2cb09ea13c4320905480330fac2e8848d0e521e34042812901de315c05c8069076e28ac00c819f149501a654189e70e2e01a205cc3eb091a021414486c10d7e) (ReplayFast.packedGroup 6 0x13a05bc19702aa02da11bc197046d00a60aa802884df065c67a4263832e0554578424f832e3832084c155032e0422119c19702aa1aa2118c19702aa33b20bbc155032e05da117c15509bd08ae0cb8d7a8453065c6654003832e000a113c1970f4108560aa8197100d083e0cb87a48413065c3ce4205832e055454c41c5832e05543e441c382aa065c3e241bd82aa1e9a021c155008506ee0aa87bc837305543dc415988d605620c4c6050cea06220dacd5d132d0396072874483473a441e1802483431bdc7ef806a812727644ee89db1332024c4e9419f8c760fd41e24197923209a4490419182aa1ccc2668c9b0e9212b425781e3076603ec4a8418b848232c20bfca19099228ba0bdc05705c905be41a839481fb03f44f341618b5a0be4444415f88b222a4424884b02be2c644318bed140e0e8450540fd9e16277203bc5c701fa01da0aacc4112a5051601e814e822f08a40a2851b0cce16a43e081170782428c2808966828b341482f4133897a0c041a883f311aa106a092c64f143d048e2c08a3082173ba41a840c5880614442ae408b85e60c5a043c515021500ee2c382450fc900b60168fa1098100b68978756804b003c04f400980761e5c08e80090076334407080150a9a452c63c80250c0605fc79081331832089a012c00900763344070854d229600944a580870059009663c82f710b207447b9841d04d6232c46780251082212c43384a10249021e63c8009007633440708797002a15348a5894b003a031406980870116115465381610461021e4a580c518f233440708015229610ec04381e90d160cc410d81bb11722322043c5c70b920d0c04381a51b2a072415787c681a745cc5b689308077068401d40338ec600cc3b2403b8aa600542a683592296004c17b814502fe048c0aa876311962324466887916322044618816f121a25244b989b114c6292453683e7096a08bc5ee818b0dbe194432983d9007620dc41c87c50f46134c06984ae82df0aac032817b12d6290452d89a711f643fc26885df068e1b7c1e684ac82ab1c4c84789a914b608bc2f5864f1fa605ea091c2f70d1e048c34d86951fde26a452188ff12da24ec52d85eb0c9e05ec23888bf116e30c44078c4d095e0eb40b7803b0dfe20dc750882d02a905fe0bf89ac828b0514858418b832e1a9c1668ea4828b153417b914b0026154c00a83591e42062c7f789a9148623fc4b6893b14b617ac29285230c9e05ec45e88bf116e2104618880f17ba313434e87c5153220dc01d8313075a0514616418b8a9a452c0d589a702ff09a420e417b8356193c7f78c4e82df193c62788b7160e22f442087630ece082c34d8127153220bc0a283af02ab0c2c1ca414586d6111c0398d7a82670bdc0e8885908d6334416b8c1101c2232458c88cb1082110c2858a2914360e8450f40159eea03bc00a4033834600ca016c46f005904a665f8a18824b2b1c23583050aba361c22c41178452199c3e085a90a2e0c8418c805b1cc6027a080c3a106ee22f2074c0ef00260b4c02e40cf863a007a05fc137001502d60a681cb0f8e116a04fc6330c720fdc1d34091824a0462040c94b025d01a60338085020100d6033808501162a0c01a853c80cf2454033894b00d101de62981b900ed01b65028a3b1432312c5184069806a42c406b81011dfa00140348a35140a28bc51d82d10c82102c0368983073a02d4432406d80da28ba034c0352162035c0808efd000a01a40408a5700db0dbc0364081957a01a4858806701ae040400285b10562020450788ed13a6281c320871d0a1e0e8c04882391a4e04bc4dc40918a1e1c7464d83a3089a22f412182411096339422c40818d1642c40338101000a00d406b8efd00d202442668e150102218438e8b190502326a048c09100d90206239850f099a3854431884b08b20cc42e34069a162040400280d7006a3bf40408a57142a279c05f8993019e01a2040c101000a020401a90b102023bf400280e9013e0da428784cd183a014204fc0051182219c040836908e6027a048ca450c8228fc503840b056204bc4d189bf0606321c04840b598620c0c4d0406d81c2349c158806d022e288c5228a75146a312c70a80b514b9045e0708117133e26844d189b11d5a300c70a4117881608bc2fa81171476292405f8e1510c221944088c31095a185418141178c82045a036ca0f125225845018a05133a281c50a86930d22312428786411d5a11c445e88b711820e441c6886f1082203c4338443095e2f04739810b00e61b643e2806d1cd9046e3208c988203022c8a540fd87f2314a06bc067006a1a2c1a585c680cf42c40458035040a019c77e813280cf05bc53380fd2162299c320808b040a0014521808501ae019c01a82b107d60dbc3958a331e2a128428788c10252219c5f640fda1621a3481940d780ce2a94266868d1485024661982711549022e85880350122022c1b781c281171a3c06b8a35011600d439540d7812200d41f5408b887a0244347808b14ea1d7c01a82b108d2128424f848f0652459c205831b1cb635a405ac3a910c102463af84270d1e251a045c68f0ebe022c4a38426811700d41b7805d01ae1a6c34e868f0ebe00d415881c301160acc1948091146a11ac38a84c90a2625bc49f857313c20d8c46588c9119e08ac1e8884b1022219c1da82f1016a)) (q (ReplayFast.packedGroup 6 0x1d240f184af01f6233c43388cb10f201042c9807b011e006c179804310360c5c23e8bef06ba3bfc534819106c21b32047d05d00f601bc46588791082232455e914b0a2612a40008743087a005426d843f088e11f400b89d3141a28444ce8ba90d2a05bc6ce407b80de232c42088c90082000455e84db087a181403d843f00fb349c1f58d1880f7181426d914b16322dd4627406f957a452c289804100021d0c21e801509b601ec037808f087e0c1403e8c75038101f68a5905d1ee501be55e8001008201ec8a585130b261d0c21e801509b617ec03e87630d1634442e4833102c205b4037863d022a0c1421f808f88fa023a037d14b0a261d0c21e801504161d8c3b384db193611340a888bd116e23041f1880f10ce12bc09381c3040a20543ef806f124e02e4223844305e60ebc23e8316817301cc07c80de80df1a2c2d8914b0a2623944e989d708fa2fbc275843f13c608cc03783070022186c1138201136901f602085fb157a452c289800109b610f438b8c7913a611f421f83050b5218f464d88c110ce2fbc4f180111742124c05c8b0080f7452c2898743087a005426d883d161621044078861117a313c3a4807d0e2e41944e98bef00f501f60f184af01f618f425683b307161d9c3b1820b024e1a2c30a83e30c623682035c9d319062772020c00118860dcc55e84db0002010467b8e1d00d50106020914b0e8610f400a84db0a261eac047847d19062c2c4208861117a157c3a4807d20ba0bac3b3408f96f2274a03ed14b0e8610f400a84db07422de403dc07b13c501068a58743087a005426d88c9163201ac67b8041040e1c5c832807b80220e22035c743087a00543a4801301de44b4008917280831d0c21e801509b6452c4648b19059a184c3a48c4f03c6233c43388110a2612b425783b301f601ac7a78041176101ae50588fb17de0552020c743087a005426d88c9163212a43a4829d1196210464182a7021a26e2000cabd2296136c21e808f0026417467b85131e9e01ac55e808f02e21b5c8a5843d002633dc289905d06b21d0c00a84db1762000445e88b711822c1c40788670ec61d9c10587ab095a12bc1ba83e3024e160410287f90fbe01ec06f804101ee0d7c2b04001811e05c4400843d011e004c67b8abd229638dc14e8743002a07c40b886d70a2641746cc815b00023cd43b382c520d60a52035c1f1157a023c0b8860b0dae452c21e801319ee144c82e8743002a36e46cc807d1e6a235c00081dd0ec61d9c0e0868b058a31d402a90610d0233240e4806a8003136c46588c9119e21044338b150abe052c00041f1811e24540b8860b07d505c68a5843d0e861534004841d054a42c41328196819b05c41e2408f8a9a180c5fb86030b620d6455e914b0e8610f400a84db053231e406680d3001203bc6778d0b216233dc23583a10c9e22f422681f102a2117c12f8017011e3392066cc790b62452c3a1843d002a136c0088cef1a16033423580ef19ee013c0a9833116d6353416f82cd089a07c422f88bd011e097c672407d957a452c0ad843119ee092c26d8e11051601f20adc24b0e8610f400a914b157a136c619827500fa22dc190898281e7276c527871b14a626942ef8a5100d20cea003c00701e6428c08a410396162c644088ecb087e1d2460e8307020606ec0dc820f105a0cf209dc13b05bd044e089815a86d3011485840f19e4203c448a41b390fe1f9430e861f048a0e441c681b30555013e38a884910962c2c465843f08860c2c02743638d16171a1afc85d0386258a1adc86310be212c58381530a8204f21a6c1870e020d34300877c861f1c6c2e98877111a2cfc0ce81cd044e36ba116c71b0ba6160440987d10ff60c3c43b888d110607fc3ff819d039a08b40ec4173800a12f400781cb199a2b741e28633043a0e6c023905702e50d563c28b1c80b7016c3be42fb85f616a2079c00701e503562fd86bd09de344461a8cbd01aa18c47dc81a4869b01542d5434b934a26841a3c5190a1e452c0028cf685330d1c8a582990a32421a1a3c299000a33dc287908686871dec3bb82dd0d720be219dc64105c7293c52989a50706428214ccabb042d09f650483bd149d074651d8a31146e07441d083ec83b31cf434689410332354c36e827d03b1077e3ac82e303bd05ee3c883e4806f1a7401b410d84aa094c778829902f60294086800b001a025a117c88d11162c64583822f10b6070a194c68b0eed0c865838b66863f33548a5405b80b6015c0fb4319863202c4239897e863b072c0a6431988ee02c2186c2311115099e24b804504ce3f0a181cbc517ba2672180c0a11f9a053215eca41057a277217cc1f703c243143bd42f785ee17ac47b42f7935a176453440e3931e28dc52380e313c50bc64c58a4301c6277a173c5d10e550b963eb81ba85c305340c385ac85af1f042d742c180d20b02166c2df0e890b062028a72856b1d14270864d0c9606e2159c0ab02863c3a0f7c1ef0c6505be4088b1901c230743a28749095e12b432b865501f60bd41ef804302dd048e0918a32855708240dc428f838606e2146cd610596168c13489a3133a140c4cf42898c0a12da142c12f1229065e4d481ab134d062e0cb818a82ab05544a84001832e0554000403f832e055401f427d832e055419d4273832e0554170427182aa0a32027c19702aa) (q (ReplayFast.packedGroup 6 0x41b4071806710c6218443c816f065a0242026c00d00d2007478982990002001467b8733157a136c16688bd11822104425887910ce42c402684a1012211ac02dce4708860acc2af404d8e66136c16688c110ce22f44258841087a3664836805b02d6110404385d302120142025cd83000200747898299000a33dc55e84db087a184c025805f1b3201b4800800d0002001467b8abd107a21045ad88bd00b60e84858404b887a00040028d830876184c0258743003a3c4c14c850519ee2af46dc860900aa32f403690610c62013417d8efb0106039c02c815c8097360c000801d1e260a640028cf7157a10f4025861308761b1436181e105ba01946dc860900aa01b42d4829505fa03aa032c00100961b1436181e105ba10f40028d830876184c00e8f13053233dc55e805f00da32ec032825480db10f46cc82830e66136c14e8e8d0e920eac45e88b711822104425880f10ce110c21f84ad095e05ac30c8d8f05e6066a032c113014a050405e807e80bf10f400080051b0610ec309800d003a33dc55e90b111de022404b82ef00be11ac4eb8a3311ea28c4091800280bf00343a18001050600747898299000a33dc3998abd09b6110c41e8b0b10822d6c4078861117a03fc25684af03a201946c5819a80971a2c00687431b06000400e8299000a33dc399843d0a0a2af426d86cf009612846dc867f059a0b7c3958157117a11342e88e9d108221e41c5811906f60dfc23583d31d1a4002025c001000a33dc21e8d99157a136c6c1802f0886022421f83050d1600343a1801d1e260a642828f3b00961dc40ca805f08762f3414b884910c2019e21e8d990aba05ac2008bd108b1017e017843d1b32003414c8d830002001467b8733157a136c2e8860905be2ddc430888d2162021c0628e73046d012e36783fd05f20c9c1f883f7070a182433f83b904a900be21e8d99001a0a6455e84db1616210443088bd2162157c7568e66801b000476a80010f0a122c21e805f1a4e007478982990002001467b8abd005e019c036902105be024c025800d1761012e16f873309b6096411f87db03061f943fd833710d620f43fe87ff1416267484484431b1e03640bb400d80da017c0008785000a10f41a18c69001a1de40f9813908760612006c05f0002001421e843b00be00043c283430eea0afc1f78d8300da0a6400e800519ee2af4006804b00de022485a81ed03ea1bda037c43d0e66136c3a181d3117a0b32006c05f00021e141a18775057e0fbc09f806d05be0a6400e800519ee1ccc55e84db0e860684343800d031a095c6c1400d800a10f43a180890106074c00688bd0e963902036c05f0002360c3c28005087a2da43568779027e15ec1fa806d0cc618ec778843b1d1e2f1a036cb6907de0fd43c286ad0ef218dc37681e50341019e00e8001005e10f402f8d270532001467b8733157a136c52d8a0d19060f6c41e8a67101e1ab4256838b00ce18f4318406794b6136c5068c83108222f4399874480bf00043c2811c80071c6c39984db07420c6c32785d3020222f445f8b191e863a840b18879186207fc121830b0626000c11381cd061e20d4102868d0a2a0e54226405b857a28c200ec91512960074000805b06aa42c202dcabd0dae0074000800519ee1ccc26d805b0bf6017c35e8fe700de143445e88c11082219c0358bef1e8d016e000801d000a019c35e8fe70b8e1724054805b09d60e7c095819e80b7016c0854067803a01b41f58001087a016c0338d11186a3bd40b0406d87d60004364843d00ce0de472281a50775019e21e8d2705321b5c0348abd0002001467b873309b61d0c16f8b8300e601b40908066803b252c00e4073887a349c3a180fd00da1c740af401d80e6000400e87710b92000421e8073000a311c1f5843a80e7000400e878521621dc40028cf70e662af426d85fb00be01bc45e884100d609a46218c83134d01be39984db1c6e1d14037829d0c7a07ba02fc5fb00d20b346438072803b2af40008d63003a0e64858832900be136c03e88bf118230c44338c4500e61c942498c4305322fba039c5d10bf6023a00ecc21157a42c409f850d1ac600040028cf70e66136c21e8743015e0a0c16d847503c2345c00e83f5170603f4036871d02be019c31e813a80cf2af4000800519ee1ccc26d843d1e2a113445e88bf116e230417a88411862203c4338443087e0c0c2578e7300e60ebc0338613033502be09f905117f607da047c2df060501f60028cf70e662efc06a917280f7136c18a8bee80df1ccc64d8749186612ec8314041917a22dc4608841101e219c22184af17ea39cc03980948003000463c806f004710c467b4001887a01bc67b801306ca10f40008041157a01bc67b800701de004c2fd914b09b61d0c034802304220ba427840239b062af48a5807b0a3a0a64286843d000201040378cf7000e01a400985fb0e86113c0778bb100fa00542a3811f047a063c011834f0756131407681e103f6023c2128aa311ca274c4f08281133208bc6a0408f8a3e14740e184db119623244208b190882313c3a484e1056a078c6d0407b887a00040208abd00de33dc00380ef2296136c4a280af1191001e00980ef000d01be0208001157a1d0c21e801509b601bc03d85fb00fa3af203dcabd09b6452c03788c91632313c3a1843d002a144c40884ad0766) (ReplayFast.packedGroup 6 0xc04510802f148613242898f8314d601146dc8a69141a2fbc42f8b0720ca2df2017c3010026008e4d4827f14d5007600d8a21000229b43bf8fc2803729a40428a4f000a290c00d8a2100021324536877f019e00d4809898b0aa226a450685590749006e81983011cc900660008cff144100560e58c8f09da0092004caf902a5000e042914b08d212347668a188003006c0118009003a000400d8019005e000c45e884118ce002481484d1003a0c4401b843f090a263a001c4d11b06002400e8001003600640178743087a021400a8e37000645ca01bc31109a200743a1843d0002021400a914b1896193c2f481fd090a3d9c75088d9117a22fc45b886f108230c45838977088e2d0413b82cf053e31f420383dd038608140dc808d0455006e01780090e8610f40008085002a452c63c803f122a030424f872b0ba2006c0778bb105d2421c01d89dd11ca274c16c89990c9e0c442368f59184a00dc27284e3008500ee3a1843d0002021400a80ef17620ba48438c791b06092c004914b0aa600ec1a94043866a08d4294817d051d00ee327823f05420fa47a881d71bb222f445b88c30a4e14a434e80b710de200c01d87b303860a1c13482ed18861fa40ea81811ad9006e8438cf709a200046c1808518f200740048743087a00548a5852101a6010c464801b1c923d6416589d2808710f458c8e37053a043201fc01d216100be017800109f22452017c009087a007400080852296004c67b89152162006414689d313be09344eb401d82f6000200dc56d0f550026000849b11ae000424d8b290e8610f40008085093600246ae88e3054900360d381a9043a087c6664001800200348584003853a139a000c02f0002000c0068d83003a10f43a1801b0c1e01e200dc055020a12f40e58d930c66087c0d44001a29a00340348003157a0074000800519ee190475688bf1862343c00d8a0d175209e200dcabd1d5a22f443c80031d560f82001c54d157a136c000800519ee1ccc0218749117a210400b8d83005e00fc229800d003a000c221808906e6136c3998749117a21bc32782f704ae05d45769144802f006c00b84468007136c3998749117e30c42ab83730c9e0bdc62680028087360c01f850d005e2af4000800519ee003400e8743053a0a845d88043009a0e8417b88bd117e210461880510aae017c6ee405189b64002026c001003a360c006802f007e14341508bb106e6010e2488db90c123cec05d8345069a12f201fc9151b0600fc55e802f08a6003400e8001000a33dc3a183eb009a016c02883a10c9e22f445f886f1862010c02f8c7d0007266400189a880bf1a2c0b980d680b7136c3a1835908fa09745f7405186e601366c1802f07d61744249803f00022af400e800519ee1ccc26d8db9164610cc01e80491c0a025c0c38253053a01ec3a48d1d13a622f445b8879101e06dc256805500830e2c74840038b02000a01fcabd005e360c1258001000a33dc39984db1762010423e8481007e193c32b865522360fac03a88bd116e21bc420880f008612b425780d901ba06f40dd87d9103202540458446807f010455e8481223600040028cf717621ccc55e84db087a3c5445b880f095e036c06e80d9117e30c445e884110de1134020848108fa00bc6c1824b07d61744021805100b600fc02682630dc1016e26d8051075e10242238f810dc2025410187d7038901461eb83e31f01010e5ab88ec807f360c01783eb0ba200040028cf70e662af421e8f15117e220c45e88410496007426d8043088e02543e987d90faa070c0de822505463224028803f141901360208abd0ab600040028cf70e6611341eb84091762136c21e8f15116e203c25780db01ba036445e886f090239dc02681b9045220b41278ea105e60e543498230809b00040028cf70e662af421e8f15117a21bc73b88c30f662104017800d1b06092c00e84db054601343e98095088e0bcc02d8aed04c6424c176405b83b605e4644820f01ae20c43098394809b39dc1278ea10b360bcc0bc820880832ec455e802f001a360c1258001000a33dc39984db087a245406083eb009a17445f7855d018a10240208f15089a22f445f88b710de2104441880f0882110c21f84af01b20bcc06e80db012a010c3e987d9049e08240de81790b35010655e84db0aba10245f78d830002092c0028cf70e66193c32b805111da01d40208e7305c901466dc837280870bcc18b826f102a206c41681c300860e5434981b10cae09b2026c73310c621844208b19102210fc3a28bbf22e612b4182863d07160b5a017c915009a2af4000800519ee1ccc00e800d053200bc78984db094236e48b99087117a230423588411096219c02d404d957a00040028cf7003a360c0068299005e42c45d88f130496421c0268a0d054201ea026c0711625012e4e98a0d133a42fc507402f801a42c401787431b06000414c801d000a33dc55e84db087a012c5198a0d17da01ec431829d04aa02240e9404b801a00bc00e8ba9087a349c3a180011e260a640028cf70e662af426d804b00f62fbc16182a910c6218447a887903a605bc0b381028097310c017c00d00020a6400e800519ee1ccc55e84db087a012c034804d1b7218246cc802f088210fc1828f3b00be21244258b1910c61d14858816b0c82014202fc43d1b323c4c39984db0e86)))) (q (q (ReplayFast.packedGroup 6 0xa640008a1f1432412c50e8435018e11a44c084a1133e369c50185e500c1009e5108a5b0002009c00d4003801a01d400f82cb00f6232c42580510006002c16f83011229000e00582df00021d0c00f82cb0ebe012402380ef1436288c51081290c82289403b8a03221a000c15b40778016011c6e480ef00923ed46dc8d9904b5014600f82cb00f6232458c88cb10f2000402380491e26002c03b807f00f203bc50d88f11446288450c904b189e3294106819d0846135c154824300a101e6005801f059601ec03b80470186007c165807b1192002c1588b19154201fc03b88cb10f201e475f801e80f3011c024800b003e0c0446d811904d6128c03c8bff131501fe000875f008e002c38f82c11b921e24144823b00e201f62158cf680f700043af804700923c4c00582b10d3e1d9486581c10f120a2414c407994ba0c044c6407791922c64000801f05961d7c02380491e26002c6278ca5020e0aa403b80ef1b92286c4788a231432412c21184d5072208340c581ba80ef232458c8ca50552313c083829d00160ac45508881119621e42e88743003e0b2c3af80771be20b9c24a872704aa1e5c13080a3031101de3af804700923c4c00582b105063d7c4e289c7138626f447085890332236c21189b907620cdc0dc81650b7900360068f2080eb1edc00f4015802a03c2039c0311e41015e08d8c0f0cf10156510904b133e0aec5014047803e011c3db404d8c7e26aa024c4290049011e012804381022452020c55d0abe102c0c9403b90961fe42c19114806700c4603402d84d2007a013c0451e41002e0058025801a008679080158002003e5ec801e801b00c46c1400b801e00843458429085633dc0a68c8f0492043c0688025001600b4553914b18f21a94748873900660e2c6d488c88017003c0a6842b002a00942148f21053210ac67b8733001e05341248c8f01a20a7402680210d16002c3bd914b18f2086c4648b19102201d402084b28017003c0a68c8f1d1a0094215824900f6043c14e8021001618f43328df3079e1e5c35e802708a20944006911e804f10ac67b8f210e66125c24c844904ae1d1c5c18175117a21bc8198aed18cd002e007814d191e0ab401284291e420a642158cf70e660924087800b00b203442168e9100860e2c25988551022212c430802708d2125c24c84490e460d4412b8ed90b9602c4168816a804f003c0a6824908563a44647810f0016016428b807b00ae008422882510e56447c2e081a8804b003c0a682490856323c087800b025a01ec026849503d615dc00a8e8d07960efc74840158492323c08780148043003c666814c801f05340078291085610b405f8049013e04dc03983c5033e3d845b4802d008d003e162842b19ee01e40a681cb08b610a403d800f004a3a44776906909e60f041df868b1fb20784380813109da452c63c8077008a1ce466890b10da61db408a88cd18622ae401085c5004e35744dc8507132d003e0a6845b156218f414e84290396003c03c842b058a16cc01d807d0e021b0c0cf8b69008f011c06a805480fb3c8414c914b18f20cd201dc14d08b62ac403c85b3013213b4215807b0396003c0428f61074e0f1414d8073028e01dc38480470076029a03dc1cb082e068a016c77f005901e62158cf700623c84399842d058a0534214831d08b60a7474682af016a1a2c7ec822100e6016409882dd229631e43b288cb119221e458c881100ea068c748804307160f041df8077053212b42668909194a193c529801106ae09f424b90b3070101de24a857680eb3c8431e8ca480e7079c71840158b660052010d11f0c1a088c01040719632326a02dc05b099205aa037c6bd00ed01b638a873910c6217c4258b0702a61d8c035c33106c5019e51b8a2f146228640bf83c7140900260048e4880cb132439c8b350d2a0cfc502405f867209ba02dc4c9087a366438a813d1196233c420884b10ce10fc182806680a30e441c682aa809b323c1248139021e002a021ce8d064a09ec2d740298b0a00a201fca6f000a290a01dc8db0bfa337419182e0806f1cf44098247036500ae24a8ac2803f2454786802b003e0284215830113b22774040812f13be182c13389e304ae279c20e8175010a04044ed402b86de007e00f89dd00561ca4250849313a6275400089e7008a278c07889db0816275c6c28cf700ba35747b789b48057007c4ee89d50002279c02289e301e2276c3bf89e9006e277c00981cf0b02276420882d5065e232c4cc886f10f200ac2ce81ad15b100de4ea800113ce1dfc4f4801f008a278c07889db1296274c205847d006e104416a855d107e01aa01bc9d50002252c4e989e70efe007c4ee804513c603c407789d1086227a439d89db13aa11f420588e5042e275c63c8bbb184a0ccc46688cf09b21374618886705fe09ca00fc9d50002279c6dc89d3003e1dfc4f480370bf60fac4eb80e9000203c44ed847d13ce01144f189d908220d6c70a403793d2275400089e7008a278c07889db13be004c82e89d908220b5439c8b34803f36e44e989d50002279c02280f10e521c9c68b801f092617444ef89e100d2085c4eb8589116100d64d18005136500be5278db9060241940098a0d1442290c23e80010992144c5368031008a27dc534840b0665008e0118375005d008e1808a2114da0004011402f949e) (ReplayFast.packedGroup 6 0x2fec3bf8431003e0ba48a58cf7063e1c5c2898cd7119220140148f870057027415c402980062ec400f823f003706bc7788baf050d00460048005002a1a2c0228069069204d4214801b00221dfc00280150d160d24214801b086233dc0078d1900062ec48a5851315221324020885f160e249c00f40278d160114034834900060d8c27585c9069e10c40668132802b001400480150bf62fdc1498386804b005c51240158012011400a90b080370da40044015800a002400780031762010c48a83eb17f6252c2e8877f003e452c38b8aa31196232446688cf108220446188867060610c467b80170992005200bca030a96267a00ac5130e762fbc2578169002e036450580dd049e09c2008c005086233dc007840f00722a42002c005005a2682004c009007a3c84000800b122a053c6c640098c062fdc7908001000a23ac50c4005801e002c0018bb10086001467b80091e4203840008011144a2c8446088671c2a02b4501400988a6010c0058009002a17ec395854d0949005602290b10086002400a898104d6007a00ac0150012009479d801a804b0024633401b800a33dc00784c90c06114c021800b00123664022800317621d041a3801b22961dfc03781df003e0a7411f871d04d600ec46c898d058e085200dc00f0992180c1a3845300161c54027806d00b601ac22c401588a6010c00580091b32001467b800f068e2a44264804110c62104425843f002a026c188891c802b0af400740098036114c0048d170086002c4a58d27008a42c40028cf7001e0d1c0018bb1004e0094430885f10222c1c06c8397005200548a540278012345c02290b11296010c0028cf7001e002c0018bb1028605240148027002a208a014cb83068e000c5d88069005223c44cf8a03143e288c1b885070b06223401b888a80531324014837d141e26744768a0b17ba160c18640298992102c2ac8d85134d009e00487290086002c229894b1a4e0114858800519ee003c1a38003176239e400a84c722960ccc26583d10c0e232c0558841157e15c2004c0430016114c4a58d27008a42c40028cf7001e0d1c0018bb10efe452c17484cb00120f4446783310156219c0128143042610ec0f440258ac6157c2648606800b010c00280112162452c38a800317621cec005800f068e132c4648b19004a3c843cb800101ca345c0924025801e0d1c002914b0e2a000c5d8800b0996233461888cb1096010c22980251296349c008805d1ede0b4c07a843708b211741958331015600f45c180270e4636c40658059013a10845538f3e804f403c02e80f52162252c005800f07762e541b185c71dea0c0c35f85a50c7a0d02012c043000a00448a587150016003c1a3845300062ec426580251196212c6894025919e219c46488051196212c42084530086002c6cc800522961c54254800f068e000c5d8801f1522000458a845d1c72334c7398f2102d202cc014805d131217ec08b401b8e3a007a00cc1450602252c1334015881e0442007c00b157900360228f21000210a4007400b802a1254561800b005a0a140da400b81e202148a588db11d642c401681968007009402490870036011479080270016000c2c982df003e0034015914b00322af2015c049008a3c8414c800b0b260b7c023800519ee3efc50490d100e204bc4248318801b012400d80451e42009c00580030b260b7c006804718be3c4c158801f06b2175c19b802b000a33dc0188033109221dc4688f91167900ce2eb859305be317c4368b1900e238ec49c8bbd059a2694121830909ae05da018ca5108f601c443b402b801a0cdc00185d706b2009c005804718be0124158801f22962af41658b671246232c43c847a804f00ac00dc00b00d20034023800318be164c0248f130562007c17b80270036115401886a104722fac02689ac804f021407881f92295006e023800305ee002c03480491e260b8c858800d087a002c023800318be012478982b1003e06fc1a589a1135623740e3801b1e4206ac01a83a100e21134266822d117e22dc446838f1d42090444181ff101e3b240ec401b8016011c0018c5f001a012400f81bf1342071c46e89ab087a0ac402e803119ee265c11c822c801b000c023800b14ce00340348a690c7e009c527801b007e26a43df8fe5111a271403880728037011c02480030016299c0068a691e26006c00f40278006002c0238a67001a29a40248f13003e02148a5801b859632544d4400d8056002c0238a67000601147908645003e293c006914b00333b4c03e400d808a3c840248047146600143c2801905e1000e02480470006452c0028085001a009c52d8a33149e006c21a804509320bc47904027801a000c8a58085000a33dc024800b004e01147df8f21006628c416f8a4d141601c442488d08067009c0018c152295009e0068003229602140028cf70092011c0058069004e3c840198a35145e28dc320807110ee0242019c0032296001467b8085001a009c790803300920a64023800b003e03cc26680c72162018c016899d1b7225da019c00b003e297416f8a4d14be01c443b8679134d009e00f80310efe119c7ee400d804e0004006402780a2011c001914b004e007c5128033000a021450e800b144633dc158801f1e42015c4cf4051808e000c8a58027009200140428cf70016007c0228f2101c2)) (q (ReplayFast.packedGroup 4 0x1c034891521620ac4007801b002a2fec3bf801f20ba452c2a1805480372454002800b003a00bc8a54015850a0014009800b216200240078cf7000e0ac400182c313420f2451a4007922a002c0038015029e33fc3bf803d0033028424c836f0016053c001837b1be2095c7c78450802b001c010877f019e00140228fc28013288466f8460800f0014007800b00062ec48a580091b720c04832800719ee144c00a8009000a452c83283011b72003c0018bb1008a42c400c8a210d2a009200cc0031762003c002914b001236e41808007008a42c439d906519ee144c89288cf10ce13242a24011802233da00acf2101c23d3a008c00b1a4e31bc007914b0a26000c5d8873b2162449403388cb109644348b284c902b2120a004c01100062ec48a5873b001600140048f210532253c4648b19002a2004097801301c22c8200ac00500161e5c7e1400980060ba400f800500222ec48a5873b0016003c0228019216218bc00988cb119e33dc668884110ce05a4004812308d613245f783d10886157c62180ab0112050c064401180062ec48a5873b001600140078bfb001a1e5c00f82e92162006411f801319ee144c4a788c9100a20440158aa700121324256838b003618e2004cc7b1441001600780030012011400280150d1601a401380110bf6) (q (ReplayFast.packedGroup 3 0x7a008c005002633dc48a800909421cac2e88db91f86001c03490b1001e000c5d88053143e0dc44cf877f2296144c3f54009800e01a448a90b1000a003c005800317620a140098cf7001213240708a211406412c2ee801117f61dfc8a59065002d00465018d271432337c68f4009800a0a140098cf7000e01a448a90b10562003c0058003176200541f587270012349c0008f210efe452c0088cd118de103401182c9066601942c98b35119623245c7840916d6281442083670432115c122824700bd00561428007000a000c2e880151e4200040294015800a001c85882b100062ec402580050c1e1744142801319ee) (ReplayFast.packedGroup 2 0x2a3c0018269000226ba001c9e50003360c007800b00062ec40028915000e01144008f21050a000400980e11442280c5908cf7117a212c468800d1431001e48a8005001236e400382670031001e48a8005001236e47e180072042003c0018bb1002633dc00880011e421dfc8a5851302d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1876667 : (runProg 6 (evenMask 217) (s1876667,get4 s1876667 0) p1876667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  intro h28 h32 h58 h64 h84 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1876667 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z2011,Z2679⟩,⟨⟨(R u65 Z399 65),Z3803,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u32 (R u28 Z1394 28) 32),Z4166,(R u32 (R u28 Z1394 28) 32),(R u32 (R u28 Z1394 28) 32)⟩,Z2236,Z2801⟩,⟨⟨(R u6 Z648 6),Z3928,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u105 (R u65 Z1681 65) 105),Z2372,(R u57 Z2922 57)⟩,⟨⟨Z866,Z4021,Z866,Z866⟩,Z1846,(R u57 Z2490 57),Z3292⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3651,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1156 71),Z4117,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2060,Z2723⟩,⟨⟨Z463,Z3841,Z463,Z463⟩,(R u32 Z1485 32),Z2269,Z2818⟩,⟨⟨Z686,(R Z3949 u91 91),Z686,Z686⟩,Z1731,Z2394,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z919,(R Z4038 u84 84),Z919,Z919⟩,Z1886,Z2579,Z3319⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3710,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u57 Z1231 57),Z4133,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z2139 u41 41),Z2755⟩,⟨⟨Z527,Z3878,Z527,Z527⟩,(R Z1531 u96 96),(R u105 Z2315 105),Z2845⟩,⟨⟨Z735,Z3970,Z735,Z735⟩,Z1772,Z2422,(R u57 Z3124 57)⟩,⟨⟨Z1037,Z4055,Z1037,Z1037⟩,(R u70 Z1938 70),Z2627,Z3378⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3759,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1348,Z4150,Z1348,Z1348⟩,Z2195,Z2781⟩,⟨⟨(R Z602 u5 5),Z3907,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1582 u91 91) u96 96),Z2345,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z798 1),Z3991,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1811,(R Z2459 u64 64),Z3231⟩,⟨⟨(R u6 Z1076 6),(R Z4072 u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u7 Z1973 7),Z2655,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1129 7),Z4105,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2025,Z2687⟩,⟨⟨Z421,Z3824,Z421,Z421⟩,Z1451,Z2241,Z2805⟩,⟨⟨Z656,Z3932,Z656,Z656⟩,Z1696,Z2378,(R (R u57 (R Z2929 u41 41) 57) u58 58)⟩,⟨⟨Z889,Z4025,Z889,Z889⟩,Z1850,(R u57 Z2499 57),Z3298⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3656,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u32 Z1172 32),Z4121,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u121 (R u105 Z2093 105) 121),Z2729⟩,⟨⟨Z472,Z3860,Z472,Z472⟩,(R u32 Z1496 32),Z2276,Z2829⟩,⟨⟨(R u7 Z701 7),Z3955,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1742,Z2401,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z949 u84 84) u91 91),(R Z4042 u84 84),(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,(R Z1901 u69 69),(R (R Z2588 u113 113) u122 122),Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3718,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1237,Z4138,Z1237,Z1237⟩,(R u105 Z2147 105),Z2760⟩,⟨⟨(R Z576 u92 92),Z3882,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u32 Z1538 32),Z2330,Z2850⟩,⟨⟨(R u32 Z755 32),Z3975,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1780,Z2429,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z1045,Z4059,Z1045,Z1045⟩,(R u70 Z1946 70),(R (R Z2642 u113 113) u123 123),Z3385⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3763,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u32 (R u28 Z1380 28) 32),Z4154,(R u32 (R u28 Z1380 28) 32),(R u32 (R u28 Z1380 28) 32)⟩,Z2223,Z2785⟩,⟨⟨Z616,Z3911,Z616,Z616⟩,(R u32 Z1589 32),Z2356,Z2890⟩,⟨⟨(R u1 Z809 1),Z4000,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1825,Z2471,(R Z3235 u64 64)⟩,⟨⟨(R u70 Z1091 70),(R Z4076 u91 91),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u7 Z1978 7),Z2659,Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3623,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1142 71),Z4109,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2035,(R Z2698 u84 84)⟩,⟨⟨Z434,Z3829,Z434,Z434⟩,Z1468,Z2257,Z2809⟩,⟨⟨(R u70 Z668 70),Z3937,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1707,Z2384,(R u57 Z3003 57)⟩,⟨⟨Z898,Z4029,Z898,Z898⟩,Z1869,(R u57 Z2506 57),Z3307⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,Z4125,Z1193,Z1193⟩,(R u121 (R u105 Z2102 105) 121),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z484,Z3864,Z484,Z484⟩,Z1514,(R Z2301 u41 41),Z2836⟩,⟨⟨(R u71 Z720 71),Z3960,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1746,Z2411,(R u57 Z3110 57)⟩,⟨⟨Z1008,(R Z4046 u84 84),Z1008,Z1008⟩,(R u6 Z1914 6),Z2594,Z3337⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3733,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1312,Z4142,Z1312,Z1312⟩,(R Z2169 u122 122),Z2765⟩,⟨⟨Z580,Z3886,Z580,Z580⟩,Z1547,Z2335,Z2856⟩,⟨⟨Z772,Z3980,Z772,Z772⟩,Z1794,Z2433,Z3199⟩,⟨⟨(R Z1054 u69 69),(R Z4063 u91 91),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u70 Z1951 70),Z2647,Z3410⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3780,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u28 Z1384 28),Z4158,(R u28 Z1384 28),(R u28 Z1384 28)⟩,Z2227,Z2790⟩,⟨⟨Z625,Z3917,Z625,Z625⟩,(R u1 Z1644 1),Z2360,Z2906⟩,⟨⟨(R u65 Z830 65),Z4007,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1830,Z2479,Z3246⟩,⟨⟨(R u70 Z1099 70),Z4081,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u71 Z1994 71),Z2664,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3635,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1150 71),Z4113,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2049,Z2707⟩,⟨⟨Z453,Z3835,Z453,Z453⟩,(R (R Z1479 u89 89) u125 125),Z2265,Z2813⟩,⟨⟨(R u70 Z676 70),(R Z3945 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1722,Z2388,(R u57 Z3013 57)⟩,⟨⟨Z907,(R (R Z4033 u84 84) u91 91),Z907,Z907⟩,Z1880,(R Z2562 u58 58),(R Z3315 u96 96)⟩⟩,⟨⟨⟨Z161,Z3690,Z161,Z161⟩,⟨(R u57 Z1220 57),Z4129,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u121 (R u105 Z2109 105) 121),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z507,Z3874,Z507,Z507⟩,Z1526,(R u105 Z2307 105),Z2840⟩,⟨⟨(R u71 Z727 71),Z3966,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1760,Z2416,(R u57 Z3117 57)⟩,⟨⟨(R Z1025 u5 5),Z4051,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u6 Z1923 6),Z2618,Z3372⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4146,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z2191 u41 41),Z2770⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,Z1553,Z2340,Z2865⟩,⟨⟨(R Z790 u96 96),Z3984,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1799,Z2444,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z1067 6),(R Z4068 u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u7 Z1965 7),Z2651,Z3417⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3787,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u28 Z1389 28),Z4162,(R u28 Z1389 28),(R u28 Z1389 28)⟩,Z2231,Z2794⟩,⟨⟨(R u6 Z638 6),Z3924,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u65 Z1670 65),Z2365,Z2910⟩,⟨⟨Z852,Z4016,Z852,Z852⟩,Z1839,Z2484,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z1105,Z4085,Z1105,Z1105⟩,(R u71 Z2002 71),Z2674,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u7 Z1120 7),Z4102,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z2019,Z2681⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3806,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1428,Z4167,Z1428,Z1428⟩,Z2237,Z2802⟩,⟨⟨(R u6 Z650 6),Z3929,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u105 (R u65 Z1684 65) 105),Z2374,(R u57 Z2923 57)⟩,⟨⟨Z876,Z4022,Z876,Z876⟩,Z1847,(R u57 Z2493 57),Z3293⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3652,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1158,Z4118,Z1158,Z1158⟩,Z2061,Z2724⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,Z1490,Z2270,Z2819⟩,⟨⟨(R u7 Z688 7),(R Z3950 u91 91),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1733,Z2396,Z3095⟩,⟨⟨Z937,(R Z4039 u84 84),Z937,Z937⟩,Z1892,Z2580,Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3712,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u57 Z1232 57),Z4134,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z2140 u41 41) u58 58),Z2757⟩,⟨⟨Z566,Z3879,Z566,Z566⟩,(R Z1533 u96 96),(R u105 Z2320 105),Z2846⟩,⟨⟨Z739,Z3971,Z739,Z739⟩,Z1775,Z2424,Z3158⟩,⟨⟨Z1039,Z4056,Z1039,Z1039⟩,(R u70 Z1940 70),Z2630,Z3380⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3760,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u32 (R u28 Z1376 28) 32),Z4151,(R u32 (R u28 Z1376 28) 32),(R u32 (R u28 Z1376 28) 32)⟩,(R u105 Z2198 105),Z2782⟩,⟨⟨Z609,Z3908,Z609,Z609⟩,(R (R Z1583 u91 91) u96 96),Z2346,Z2886⟩,⟨⟨(R u1 Z800 1),Z3993,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1820,(R Z2460 u64 64),(R Z3232 u64 64)⟩,⟨⟨(R u6 Z1077 6),(R Z4073 u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u7 Z1974 7),Z2656,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1130 7),Z4106,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2028,Z2690⟩,⟨⟨Z425,Z3826,Z425,Z425⟩,Z1456,Z2252,Z2806⟩,⟨⟨(R u70 Z661 70),Z3934,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1701,Z2381,(R u57 Z3000 57)⟩,⟨⟨(R Z892 u84 84),Z4026,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1852,(R u57 Z2502 57),Z3301⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3658,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1176,Z4122,Z1176,Z1176⟩,(R u121 (R u105 Z2096 105) 121),Z2730⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,(R u32 Z1497 32),Z2278,Z2833⟩,⟨⟨(R u7 Z706 7),Z3956,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1743,Z2404,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z952,(R Z4043 u84 84),Z952,Z952⟩,Z1905,(R (R Z2589 u113 113) u122 122),Z3331⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3719,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1269,Z4139,Z1269,Z1269⟩,(R u105 Z2150 105),Z2761⟩,⟨⟨(R Z577 u92 92),Z3883,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u32 Z1541 32),Z2331,Z2853⟩,⟨⟨(R u32 Z758 32),Z3976,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1784,Z2430,(R Z3183 u58 58)⟩,⟨⟨Z1048,Z4060,Z1048,Z1048⟩,(R u70 Z1947 70),(R (R Z2644 u113 113) u123 123),Z3386⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3775,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u32 (R u28 Z1381 28) 32),Z4155,(R u32 (R u28 Z1381 28) 32),(R u32 (R u28 Z1381 28) 32)⟩,Z2224,Z2786⟩,⟨⟨Z618,Z3912,Z618,Z618⟩,(R u32 Z1590 32),Z2357,Z2891⟩,⟨⟨(R u1 Z811 1),Z4001,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1826,Z2472,(R Z3236 u64 64)⟩,⟨⟨(R u70 Z1093 70),Z4078,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u71 Z1988 71),Z2660,Z3495⟩⟩⟩,⟨⟨⟨⟨Z35,Z3629,Z35,Z35⟩,⟨(R u71 Z1144 71),Z4110,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2039,Z2700⟩,⟨⟨Z437,Z3830,Z437,Z437⟩,(R (R Z1476 u89 89) u125 125),Z2259,Z2810⟩,⟨⟨(R u70 Z670 70),Z3938,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1710,Z2385,(R u57 Z3010 57)⟩,⟨⟨Z902,Z4030,Z902,Z902⟩,(R Z1874 u5 5),Z2541,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1210 u84 84) u96 96),Z4126,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u121 (R u105 Z2104 105) 121),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z490,Z3866,Z490,Z490⟩,Z1516,(R Z2302 u41 41),Z2837⟩,⟨⟨(R u71 Z721 71),Z3962,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1751,Z2412,(R u57 Z3111 57)⟩,⟨⟨Z1013,(R Z4047 u84 84),Z1013,Z1013⟩,(R u6 Z1915 6),Z2600,Z3339⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3735,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4143,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,Z2170,Z2766⟩,⟨⟨Z584,Z3896,Z584,Z584⟩,Z1549,Z2336,Z2857⟩,⟨⟨Z778,(R Z3981 u84 84),Z778,Z778⟩,Z1795,Z2435,Z3200⟩,⟨⟨Z1057,(R Z4065 u91 91),Z1057,Z1057⟩,Z1952,Z2648,Z3412⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3782,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u32 (R u28 Z1386 28) 32),Z4159,(R u32 (R u28 Z1386 28) 32),(R u32 (R u28 Z1386 28) 32)⟩,Z2228,Z2791⟩,⟨⟨(R Z627 u69 69),Z3918,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u1 Z1647 1),Z2361,Z2907⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4011,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1831,Z2481,Z3247⟩,⟨⟨(R u70 Z1100 70),Z4082,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u71 Z1997 71),Z2665,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3641,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1152 71),Z4114,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2051,Z2712⟩,⟨⟨Z457,Z3837,Z457,Z457⟩,(R (R Z1480 u89 89) u125 125),Z2266,Z2814⟩,⟨⟨(R u70 Z677 70),(R Z3946 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1725,Z2389,(R u57 Z3014 57)⟩,⟨⟨Z911,(R Z4034 u84 84),Z911,Z911⟩,Z1881,(R Z2563 u58 58),(R Z3316 u96 96)⟩⟩,⟨⟨⟨Z162,Z3696,Z162,Z162⟩,⟨(R u57 Z1223 57),Z4130,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u105 Z2112 105),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z521 u91 91),Z3875,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1528 u96 96),(R u105 Z2309 105),Z2841⟩,⟨⟨(R u71 Z729 71),Z3967,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1763,Z2418,(R u57 Z3118 57)⟩,⟨⟨(R Z1027 u5 5),Z4052,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u6 Z1924 6),Z2619,Z3373⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3756,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1321 u92 92) u122 122),Z4147,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R Z2192 u41 41),Z2771⟩,⟨⟨Z596,Z3904,Z596,Z596⟩,Z1575,Z2341,(R Z2880 u64 64)⟩,⟨⟨(R Z791 u96 96),(R Z3985 u91 91),(R Z791 u96 96),(R Z791 u96 96)⟩,Z1800,Z2453,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z1069 6),(R Z4069 u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u7 Z1967 7),Z2652,Z3427⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3789,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u28 Z1390 28),Z4163,(R u28 Z1390 28),(R u28 Z1390 28)⟩,Z2232,Z2796⟩,⟨⟨(R u6 Z641 6),Z3925,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u65 Z1673 65),Z2368,Z2911⟩,⟨⟨Z854,(R Z4017 u91 91),Z854,Z854⟩,Z1841,Z2485,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z1110,Z4086,Z1110,Z1110⟩,(R u71 Z2003 71),Z2675,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1122 7),Z4103,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z2022,Z2684⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3817,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1430,Z2238,Z2803⟩,⟨⟨(R u6 Z651 6),Z3930,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1693,Z2376,(R u57 Z2925 57)⟩,⟨⟨Z878,Z4023,Z878,Z878⟩,Z1848,(R u57 Z2496 57),Z3295⟩⟩,⟨⟨⟨Z88,Z3653,Z88,Z88⟩,⟨Z1167,Z4119,Z1167,Z1167⟩,Z2062,Z2725⟩,⟨⟨Z469,Z3858,Z469,Z469⟩,Z1491,Z2271,Z2823⟩,⟨⟨(R u7 Z697 7),Z3951,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1736,Z2398,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z945 u84 84) u91 91),(R Z4040 u84 84),(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z1895,Z2583,Z3321⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3713,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u57 Z1234 57),Z4135,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R Z2141 u41 41) u58 58),Z2758⟩,⟨⟨(R Z574 u92 92),Z3880,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1534,(R Z2326 u125 125),Z2847⟩,⟨⟨Z746,Z3972,Z746,Z746⟩,Z1777,Z2425,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z1041,Z4057,Z1041,Z1041⟩,(R u70 Z1941 70),Z2639,Z3382⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3761,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u28 Z1377 28),Z4152,(R u28 Z1377 28),(R u28 Z1377 28)⟩,Z2201,Z2783⟩,⟨⟨Z610,(R Z3909 u91 91),Z610,Z610⟩,(R (R Z1585 u91 91) u96 96),Z2348,Z2887⟩,⟨⟨(R u1 Z804 1),Z3995,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1823,(R Z2461 u64 64),(R Z3233 u64 64)⟩,⟨⟨(R u70 Z1086 70),(R Z4074 u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u7 Z1976 7),Z2657,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1132,Z4107,Z1132,Z1132⟩,Z2033,(R Z2695 u84 84)⟩,⟨⟨Z428,Z3827,Z428,Z428⟩,Z1457,Z2255,Z2807⟩,⟨⟨(R u70 Z664 70),Z3935,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1704,Z2382,(R u57 Z3001 57)⟩,⟨⟨(R Z894 u84 84),Z4027,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1860,(R u57 Z2503 57),Z3302⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u32 Z1178 32),Z4123,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u121 (R u105 Z2098 105) 121),Z2736⟩,⟨⟨Z478,Z3862,Z478,Z478⟩,Z1512,(R Z2297 u41 41),Z2834⟩,⟨⟨(R u71 Z714 71),Z3958,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1744,Z2409,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u28 Z953 28),(R Z4044 u84 84),(R u28 Z953 28),(R u28 Z953 28)⟩,(R u6 Z1909 6),(R (R Z2591 u113 113) u122 122),Z3333⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3721,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1275,Z4140,Z1275,Z1275⟩,Z2154,Z2762⟩,⟨⟨(R Z578 u92 92),Z3884,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u32 Z1543 32),Z2332,Z2854⟩,⟨⟨Z761,Z3977,Z761,Z761⟩,Z1786,Z2431,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z1051 u69 69),Z4061,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u70 Z1949 70),(R Z2645 u123 123),Z3388⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3776,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u32 (R u28 Z1382 28) 32),Z4156,(R u32 (R u28 Z1382 28) 32),(R u32 (R u28 Z1382 28) 32)⟩,Z2225,Z2787⟩,⟨⟨Z619,Z3915,Z619,Z619⟩,(R (R u32 Z1611 32) u64 64),Z2358,Z2896⟩,⟨⟨(R u65 Z821 65),Z4003,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1827,Z2474,Z3237⟩,⟨⟨(R u70 Z1095 70),Z4079,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u71 Z1991 71),Z2662,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3632,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1146 71),Z4111,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2045,Z2703⟩,⟨⟨Z442,Z3831,Z442,Z442⟩,(R (R Z1477 u89 89) u125 125),Z2261,Z2811⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1715,Z2386,(R u57 Z3011 57)⟩,⟨⟨Z903,Z4031,Z903,Z903⟩,(R Z1875 u5 5),Z2547,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1214 u84 84) u96 96),Z4127,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R u121 (R u105 Z2106 105) 121),(R Z2749 u113 113)⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,Z1517,Z2304,Z2838⟩,⟨⟨(R u71 Z723 71),Z3964,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1752,Z2414,(R u57 Z3112 57)⟩,⟨⟨Z1019,(R Z4048 u91 91),Z1019,Z1019⟩,(R u6 Z1918 6),Z2615,Z3341⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3737,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4144,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,Z2175,Z2767⟩,⟨⟨Z586,Z3897,Z586,Z586⟩,Z1550,Z2337,Z2858⟩,⟨⟨(R Z786 u96 96),(R Z3982 u84 84),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1796,Z2437,Z3204⟩,⟨⟨(R u6 Z1060 6),(R Z4066 u91 91),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1958,Z2649,Z3413⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3784,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u32 (R u28 Z1387 28) 32),Z4160,(R u32 (R u28 Z1387 28) 32),(R u32 (R u28 Z1387 28) 32)⟩,Z2229,Z2792⟩,⟨⟨(R Z628 u69 69),Z3919,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u1 Z1653 1),Z2362,Z2908⟩,⟨⟨Z845,Z4013,Z845,Z845⟩,Z1836,Z2482,Z3257⟩,⟨⟨(R u70 Z1102 70),Z4083,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u71 Z1999 71),Z2666,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3644,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1153 71),Z4115,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2054,Z2721⟩,⟨⟨Z459,Z3839,Z459,Z459⟩,Z1481,Z2267,Z2815⟩,⟨⟨(R u70 Z679 70),Z3947,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1727,Z2390,(R u57 Z3015 57)⟩,⟨⟨Z913,(R Z4036 u84 84),Z913,Z913⟩,Z1883,(R Z2565 u58 58),Z3317⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3707,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u57 Z1225 57),Z4131,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2117,Z2753⟩,⟨⟨(R Z524 u91 91),Z3876,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1529 u96 96),Z2311,Z2843⟩,⟨⟨(R u71 Z730 71),Z3968,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1768,Z2420,(R u57 Z3122 57)⟩,⟨⟨Z1032,Z4053,Z1032,Z1032⟩,(R u6 Z1925 6),Z2620,Z3375⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3757,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u28 Z1330 28),Z4148,(R u28 Z1330 28),(R u28 Z1330 28)⟩,(R Z2193 u41 41),Z2776⟩,⟨⟨Z599,(R Z3905 u84 84),Z599,Z599⟩,Z1576,Z2342,(R Z2881 u64 64)⟩,⟨⟨Z792,(R Z3986 u91 91),Z792,Z792⟩,Z1801,(R Z2456 u64 64),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z1071 6),(R Z4070 u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u7 Z1968 7),Z2653,Z3441⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3791,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u32 (R u28 Z1392 28) 32),Z4164,(R u32 (R u28 Z1392 28) 32),(R u32 (R u28 Z1392 28) 32)⟩,Z2234,Z2797⟩,⟨⟨(R u6 Z644 6),Z3926,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u105 (R u65 Z1675 65) 105),Z2369,(R u57 Z2919 57)⟩,⟨⟨Z858,Z4018,Z858,Z858⟩,Z1842,Z2486,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z1113 7),Z4087,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u71 Z2004 71),Z2676,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1127 7),Z4104,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2023,Z2685⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3823,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1450,Z2240,Z2804⟩,⟨⟨(R u6 Z653 6),Z3931,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1695,Z2377,(R u57 Z2927 57)⟩,⟨⟨Z880,Z4024,Z880,Z880⟩,Z1849,(R u57 Z2497 57),Z3296⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3654,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1170,Z4120,Z1170,Z1170⟩,Z2063,Z2726⟩,⟨⟨Z471,Z3859,Z471,Z471⟩,(R u32 Z1494 32),Z2273,Z2824⟩,⟨⟨(R u7 Z700 7),Z3952,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1741,Z2399,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z948 u84 84) u91 91),(R Z4041 u84 84),(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,(R Z1900 u69 69),Z2586,Z3327⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3716,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u57 Z1235 57),Z4136,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z2142 u41 41) u58 58),Z2759⟩,⟨⟨Z575,Z3881,Z575,Z575⟩,(R u32 Z1535 32),Z2329,Z2849⟩,⟨⟨(R u32 Z749 32),Z3974,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1778,Z2427,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z1043,Z4058,Z1043,Z1043⟩,(R u70 Z1944 70),(R (R Z2641 u113 113) u123 123),Z3384⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3762,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u28 Z1378 28),Z4153,(R u28 Z1378 28),(R u28 Z1378 28)⟩,(R Z2221 u123 123),Z2784⟩,⟨⟨Z612,(R Z3910 u91 91),Z612,Z612⟩,(R Z1586 u91 91),Z2353,Z2888⟩,⟨⟨(R u1 Z806 1),Z3999,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1824,Z2467,(R Z3234 u64 64)⟩,⟨⟨(R u70 Z1089 70),(R Z4075 u91 91),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u7 Z1977 7),Z2658,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1139 71),Z4108,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z2034,(R Z2696 u84 84)⟩,⟨⟨Z431,Z3828,Z431,Z431⟩,Z1462,Z2256,Z2808⟩,⟨⟨(R u70 Z667 70),Z3936,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1705,Z2383,(R u57 Z3002 57)⟩,⟨⟨(R Z897 u84 84),Z4028,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1866,(R u57 Z2505 57),Z3304⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u32 Z1181 32),Z4124,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u121 (R u105 Z2100 105) 121),Z2742⟩,⟨⟨Z481,Z3863,Z481,Z481⟩,Z1513,(R Z2299 u41 41),Z2835⟩,⟨⟨(R u71 Z717 71),Z3959,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1745,Z2410,(R u57 Z3106 57)⟩,⟨⟨Z1004,(R Z4045 u84 84),Z1004,Z1004⟩,(R u6 Z1912 6),(R (R Z2592 u113 113) u122 122),Z3335⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3722,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1277,Z4141,Z1277,Z1277⟩,Z2161,Z2764⟩,⟨⟨(R Z579 u92 92),Z3885,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u32 Z1544 32),Z2333,Z2855⟩,⟨⟨Z769,Z3978,Z769,Z769⟩,Z1789,Z2432,Z3198⟩,⟨⟨(R Z1053 u69 69),Z4062,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u70 Z1950 70),(R (R Z2646 u113 113) u123 123),Z3390⟩⟩,⟨⟨⟨Z368,Z3778,Z368,Z368⟩,⟨(R u28 Z1383 28),Z4157,(R u28 Z1383 28),(R u28 Z1383 28)⟩,Z2226,Z2788⟩,⟨⟨Z622,Z3916,Z622,Z622⟩,Z1640,Z2359,Z2897⟩,⟨⟨(R u65 Z824 65),Z4005,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1828,Z2477,Z3245⟩,⟨⟨(R u70 Z1097 70),Z4080,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u71 Z1993 71),Z2663,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3633,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z1148 71),Z4112,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2048,Z2706⟩,⟨⟨Z450,Z3833,Z450,Z450⟩,(R Z1478 u125 125),Z2263,Z2812⟩,⟨⟨(R u70 Z674 70),Z3944,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1716,Z2387,(R u57 Z3012 57)⟩,⟨⟨Z905,(R Z4032 u84 84),Z905,Z905⟩,(R Z1876 u5 5),Z2551,(R Z3314 u96 96)⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,⟨(R (R Z1215 u84 84) u96 96),Z4128,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u121 (R u105 Z2107 105) 121),(R Z2750 u125 125)⟩,⟨⟨Z495,Z3873,Z495,Z495⟩,Z1525,Z2306,Z2839⟩,⟨⟨(R u71 Z726 71),Z3965,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1754,Z2415,(R u57 Z3116 57)⟩,⟨⟨Z1022,Z4049,Z1022,Z1022⟩,(R u6 Z1920 6),Z2616,Z3353⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3739,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z4145,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,Z2179,Z2768⟩,⟨⟨Z587,Z3901,Z587,Z587⟩,Z1552,Z2339,Z2859⟩,⟨⟨(R Z789 u96 96),Z3983,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1798,Z2440,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z1063 6),(R Z4067 u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u7 Z1962 7),Z2650,Z3415⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3786,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u32 (R u28 Z1388 28) 32),Z4161,(R u32 (R u28 Z1388 28) 32),(R u32 (R u28 Z1388 28) 32)⟩,Z2230,Z2793⟩,⟨⟨(R u6 Z635 6),Z3920,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1661 u41 41),Z2363,Z2909⟩,⟨⟨Z849,(R Z4015 u84 84),Z849,Z849⟩,Z1837,Z2483,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z1103 70),Z4084,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z2000 71),Z2667,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3645,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1155 71),Z4116,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2059,Z2722⟩,⟨⟨Z460,Z3840,Z460,Z460⟩,(R u32 Z1483 32),Z2268,Z2817⟩,⟨⟨Z682,Z3948,Z682,Z682⟩,Z1730,Z2392,Z3052⟩,⟨⟨Z916,(R Z4037 u84 84),Z916,Z916⟩,Z1884,(R Z2567 u58 58),Z3318⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3708,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1229 57),Z4132,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z2138 u41 41) u58 58),Z2754⟩,⟨⟨(R Z526 u91 91),Z3877,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1530 u96 96),(R u105 Z2313 105),Z2844⟩,⟨⟨(R u71 Z732 71),Z3969,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1769,Z2421,(R u57 Z3123 57)⟩,⟨⟨Z1035,Z4054,Z1035,Z1035⟩,(R u70 Z1935 70),Z2626,Z3376⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3758,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1333,Z4149,Z1333,Z1333⟩,(R Z2194 u41 41),Z2780⟩,⟨⟨(R Z601 u5 5),(R Z3906 u84 84),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1581 u91 91) u96 96),Z2343,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z795 1),Z3987,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1810,(R Z2458 u64 64),Z3211⟩,⟨⟨(R u6 Z1074 6),(R Z4071 u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u7 Z1971 7),Z2654,Z3443⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3801,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u32 (R u28 Z1393 28) 32),Z4165,(R u32 (R u28 Z1393 28) 32),(R u32 (R u28 Z1393 28) 32)⟩,Z2235,Z2800⟩,⟨⟨(R u6 Z647 6),Z3927,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u65 Z1679 65),Z2371,(R u57 Z2920 57)⟩,⟨⟨Z860,Z4020,Z860,Z860⟩,Z1844,Z2487,Z3291⟩,⟨⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z2005,Z2678,Z3557⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1876667 ok1876667)
