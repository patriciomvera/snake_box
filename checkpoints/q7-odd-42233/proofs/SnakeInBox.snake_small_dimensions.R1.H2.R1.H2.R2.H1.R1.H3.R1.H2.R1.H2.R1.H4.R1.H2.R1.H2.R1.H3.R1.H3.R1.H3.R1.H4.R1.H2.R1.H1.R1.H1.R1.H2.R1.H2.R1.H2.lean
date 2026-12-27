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
private def s1876667 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 14832771277) (lf 9445818464107210014896) (lf 128658296356966)) (node (lf 120409073901723) (lf 136903762043033) (lf 3424585) (lf 120409073901723)) (node (lf 15906218155) (lf 141302345490593) (lf 15436144742) (lf 15906218155)) (node (lf 8523341883) (lf 1941613) (lf 15704342582) (lf 8523341883))) (node (node (lf 1630343) (lf 8781650092566125297862) (lf 140754200363224) (lf 1630343)) (node (lf 10805829783) (lf 14698504347) (lf 3359079) (lf 10805829783)) (node (lf 97318457409680) (lf 1612345848116068390) (lf 109961363914776) (lf 97318457409680)) (node (lf 55531042054213) (lf 132507057823949) (lf 117661166649416) (lf 55531042054213))) (node (node (lf 270353) (lf 1794243) (lf 210015244632126) (lf 270353)) (node (lf 11208532131) (lf 139103053766813) (lf 3383707) (lf 11208532131)) (node (lf 434217) (lf 62129454243913) (lf 14227767336) (lf 434217)) (node (lf 127007083520195) (lf 69826572574823) (lf 131955623329876) (lf 127007083520195))) (node (node (lf 117110136348821) (lf 1777753) (lf 141304224751857) (lf 117110136348821)) (node (lf 95668720124038) (lf 140202833862871) (lf 15436128358) (lf 95668720124038)) (node (lf 855787295844155546) (lf 132506789388489) (lf 123157382692916) (lf 855787295844155546)) (node (lf 8560226109437932765320) (lf 140203773452495) (lf 128657491050586) (lf 8560226109437932765320)))) (node (node (node (lf 1335443) (lf 15906611405) (lf 1024121) (lf 139653412798566)) (node (lf 6241394717) (lf 136904298930377) (lf 3408215) (lf 6241394717)) (node (lf 15906218149) (lf 1876069) (lf 16912539772) (lf 15906218149)) (node (lf 140200551866527) (lf 68726792478821) (lf 17046683702) (lf 140200551866527))) (node (node (lf 1417373) (lf 132505178579145) (lf 140754200363224) (lf 1417373)) (node (lf 14966579355) (lf 53332555817037) (lf 3506535) (lf 14966579355)) (node (lf 12617949332) (lf 131407277777063) (lf 123155503644696) (lf 12617949332)) (node (lf 117111747322053) (lf 139104127590605) (lf 126457259802696) (lf 117111747322053))) (node (node (lf 1450129) (lf 14832803989) (lf 141304358887615) (lf 1450129)) (node (lf 99517413499043) (lf 139103053717709) (lf 3506559) (lf 99517413499043)) (node (lf 8120606761) (lf 62129454227529) (lf 15301640232) (lf 8120606761)) (node (lf 7896134315035445444742) (lf 132507192090831) (lf 119861129461846) (lf 7896134315035445444742))) (node (node (lf 47832446984211) (lf 48934106603545) (lf 1157564759124410592) (lf 47832446984211)) (node (lf 102815948431523) (lf 140202699612367) (lf 16912523388) (lf 102815948431523)) (node (lf 103916399665325) (lf 1080992019110461640) (lf 131953475846196) (lf 103916399665325)) (node (lf 120410416455883) (lf 8855513644349823500462) (lf 126458870415456) (lf 120410416455883)))) (node (node (node (lf 1122437) (lf 14966989007) (lf 1024101) (lf 139653681234026)) (node (lf 14832345243) (lf 1558297154291458122) (lf 3391835) (lf 14832345243)) (node (lf 11745452199) (lf 130307497435301) (lf 1187880) (lf 11745452199)) (node (lf 139650795946142) (lf 132507057873101) (lf 119859250413626) (lf 139650795946142))) (node (node (lf 9961593105864873607174) (lf 8855446076609906933904) (lf 141304224653501) (lf 9961593105864873607174)) (node (lf 8191210140627843104918) (lf 123709890978005) (lf 3457393) (lf 8191210140627843104918)) (node (lf 3691307031) (lf 130857454854310) (lf 131951596797976) (lf 3691307031)) (node (lf 7822338331541218279556) (lf 8855504637150434525356) (lf 138551887888456) (lf 7822338331541218279556))) (node (node (lf 1220755) (lf 1761367) (lf 140754603065534) (lf 1220755)) (node (lf 810742502000967812) (lf 1826911) (lf 12080685108) (lf 810742502000967812)) (node (lf 1531963) (lf 62129453998121) (lf 16643981352) (lf 1531963)) (node (lf 99135754527527676485877828) (lf 132507192058031) (lf 128657222615126) (lf 99135754527527676485877828))) (node (node (lf 720660063086346376) (lf 48934106505241) (lf 3195139) (lf 720660063086346376)) (node (lf 129204361715875) (lf 8265145767599913156766) (lf 1105960) (lf 129204361715875)) (node (lf 139100906021021) (lf 131407546245323) (lf 12482723894) (lf 139100906021021)) (node (lf 129207314768067) (lf 13577312605488510992464) (lf 138553498501216) (lf 129207314768067)))) (node (node (node (lf 188423) (lf 16040714443) (lf 827445) (lf 138555109113976)) (node (lf 12684861589) (lf 14832853147) (lf 3440993) (lf 12684861589)) (node (lf 16040452263) (lf 129757741613220) (lf 10200875032) (lf 16040452263)) (node (lf 13624729795) (lf 130307900350637) (lf 128655343566906) (lf 13624729795))) (node (node (lf 1433759) (lf 1745043) (lf 140754468700348) (lf 1433759)) (node (lf 123705863954585) (lf 121510733455565) (lf 3219847) (lf 123705863954585)) (node (lf 450585) (lf 1908841) (lf 12080021544) (lf 450585)) (node (lf 1630279) (lf 62129856929895) (lf 123159530176596) (lf 1630279))) (node (node (lf 117110136283283) (lf 12617996333166656798742) (lf 141304359002353) (lf 117110136283283)) (node (lf 56628540153895) (lf 69825364451415) (lf 14228168788) (lf 56628540153895)) (node (lf 103916399583387) (lf 136905372803303) (lf 109963242962996) (lf 103916399583387)) (node (lf 128107132035269) (lf 131407411994831) (lf 139652339056726) (lf 128107132035269))) (node (node (lf 972865490711117960) (lf 53332287234073) (lf 3195149) (lf 972865490711117960)) (node (lf 1053937981860438178) (lf 12986944728738600517712) (lf 14228185172) (lf 1053937981860438178)) (node (lf 1135011022429847708) (lf 130857723322570) (lf 14630469686) (lf 1135011022429847708)) (node (lf 13758980293) (lf 132507192107241) (lf 131956697071716) (lf 13758980293))))) (node (node (node (node (lf 1204359) (lf 15906513101) (lf 8892402629997261095088) (lf 131956831289446)) (node (lf 120409073868947) (lf 136904298930389) (lf 3490121) (lf 120409073868947)) (node (lf 12685025453) (lf 9445746397716005191888) (lf 15704580202) (lf 12685025453)) (node (lf 8523341879) (lf 62129722712165) (lf 16107044918) (lf 8523341879))) (node (node (lf 684626317392527492) (lf 53331750395977) (lf 17181909224) (lf 684626317392527492)) (node (lf 12819112095) (lf 999920078253801626) (lf 3408231) (lf 12819112095)) (node (lf 131953275027600) (lf 13208364209916567142438) (lf 116558433779736) (lf 131953275027600)) (node (lf 125907571876035) (lf 132507057823917) (lf 119860189937736) (lf 125907571876035))) (node (node (lf 663569) (lf 1794195) (lf 210015244501054) (lf 663569)) (node (lf 11476967587) (lf 123709890928797) (lf 3408255) (lf 11476967587)) (node (lf 434201) (lf 62129454243881) (lf 14362001448) (lf 434201)) (node (lf 127007486189767) (lf 69826438324327) (lf 136353669906516) (lf 127007486189767))) (node (node (lf 7822122132367603810436) (lf 53332287348821) (lf 141304224751841) (lf 7822122132367603810436)) (node (lf 126455045701766) (lf 140202833862863) (lf 15704563818) (lf 126455045701766)) (node (lf 103366643761306) (lf 136904835899593) (lf 125356405981236) (lf 103366643761306)) (node (lf 8560262138234951729288) (lf 140203773452463) (lf 138553095848026) (lf 8560262138234951729288)))) (node (node (node (lf 1597587) (lf 8707854109071898132676) (lf 991333) (lf 131957099724906)) (node (lf 10805813403) (lf 136904298930329) (lf 3424599) (lf 10805813403)) (node (lf 15906349229) (lf 130307766132933) (lf 17046683655) (lf 15906349229)) (node (lf 105015844126878) (lf 68727060930661) (lf 109963645616186) (lf 105015844126878))) (node (node (lf 1679517) (lf 8265082710607389065360) (lf 2072701) (lf 1679517)) (node (lf 12819095703) (lf 68725987057755) (lf 3457387) (lf 12819095703)) (node (lf 12148048020) (lf 128108608413863) (lf 125354526933016) (lf 12148048020)) (node (lf 125907840344261) (lf 139104127590573) (lf 128656283091016) (lf 125907840344261))) (node (node (lf 1712273) (lf 121510599237829) (lf 141304358756543) (lf 1712273)) (node (lf 125905692565667) (lf 139103053717661) (lf 10201636888) (lf 125905692565667)) (node (lf 335897) (lf 62129454227497) (lf 15435874344) (lf 335897)) (node (lf 8486430125394151096454) (lf 132507192090799) (lf 123159664394326) (lf 8486430125394151096454))) (node (node (lf 47832447049751) (lf 53332287348809) (lf 1157564759124345056) (lf 47832447049751)) (node (lf 129204227498147) (lf 140202699612319) (lf 17046683653) (lf 129204227498147)) (node (lf 103916399665309) (lf 1117024664621465800) (lf 136351522422836) (lf 103916399665309)) (node (lf 129206375243971) (lf 9372026984762365821102) (lf 128657893703776) (lf 129206375243971)))) (node (node (node (lf 1220741) (lf 16040730831) (lf 1024085) (lf 136355548954736)) (node (lf 10805813397) (lf 1558297154291458074) (lf 3440987) (lf 10805813397)) (node (lf 12819226795) (lf 129757943210180) (lf 12080783412) (lf 12819226795)) (node (lf 1144019321196232862) (lf 132507057873069) (lf 123157785346106) (lf 1144019321196232862))) (node (node (lf 1302663) (lf 1761493) (lf 141304224522429) (lf 1302663)) (node (lf 1318945) (lf 123709890977997) (lf 3482023) (lf 1318945)) (node (lf 450613) (lf 127558852591782) (lf 136349643374616) (lf 450613)) (node (lf 8412634141899923931268) (lf 9298240007368015970476) (lf 139651399532616) (lf 8412634141899923931268))) (node (node (lf 1237139) (lf 1540282755513507910) (lf 140754602934462) (lf 1237139)) (node (lf 1026915284114751620) (lf 53332690034775) (lf 442373) (lf 1026915284114751620)) (node (lf 1414164371881812010) (lf 132506789404901) (lf 16912449576) (lf 1414164371881812010)) (node (lf 114912455614661) (lf 140203907735759) (lf 131955757547606) (lf 114912455614661))) (node (node (lf 7969714099905612644488) (lf 53332287332425) (lf 3219847) (lf 7969714099905612644488)) (node (lf 129205167055019) (lf 9371954918371161129118) (lf 12080701492) (lf 129205167055019)) (node (lf 139100905971885) (lf 131407546245291) (lf 13422362678) (lf 139100905971885)) (node (lf 981897982156300482) (lf 13577312605488510992432) (lf 139653010145376) (lf 981897982156300482)))) (node (node (node (lf 1122439) (lf 14966972615) (lf 696373) (lf 139654620758136)) (node (lf 14832345237) (lf 121510733373595) (lf 3473761) (lf 14832345237)) (node (lf 16040583343) (lf 1892455) (lf 98966247473176) (lf 16040583343)) (node (lf 1630403) (lf 139104127639757) (lf 131953878499386) (lf 1630403))) (node (node (lf 1695903) (lf 1794263) (lf 139104060407996) (lf 1695903)) (node (lf 725166411895472272) (lf 139103053766869) (lf 3391869) (lf 725166411895472272)) (node (lf 991287) (lf 62129454243941) (lf 442408) (lf 991287)) (node (lf 56630687899719) (lf 69826572574827) (lf 125358553464916) (lf 56630687899719))) (node (node (lf 99516339658901) (lf 14564384967) (lf 141304359002337) (lf 99516339658901)) (node (lf 56628540137507) (lf 123710025195727) (lf 14362386518) (lf 56628540137507)) (node (lf 105015911211163) (lf 132506789404873) (lf 116560312827956) (lf 105015911211163)) (node (lf 128107668906181) (lf 131407411994799) (lf 123159932829786) (lf 128107668906181))) (node (node (lf 1269787) (lf 136903762043093) (lf 3211535) (lf 1269787)) (node (lf 11879686315) (lf 12986944728738600517664) (lf 14362402902) (lf 11879686315)) (node (lf 1135011022027194524) (lf 130857723322538) (lf 15033172022) (lf 1135011022027194524)) (node (lf 14832738507) (lf 141303419363565) (lf 136354743648356) (lf 14832738507))))) (node (node (node (node (lf 1335431) (lf 14832738501) (lf 9445818464107209818288) (lf 136354877866086)) (node (lf 837756402579759250) (lf 136903762026697) (lf 3375445) (lf 837756402579759250)) (node (lf 15906250925) (lf 8302034753247350751392) (lf 16107233392) (lf 15906250925)) (node (lf 69823216705591) (lf 68727060930667) (lf 16643981366) (lf 69823216705591))) (node (node (lf 900799099506311300) (lf 62128917192777) (lf 17181909208) (lf 900799099506311300)) (node (lf 10671579287) (lf 1810525) (lf 3424615) (lf 10671579287)) (node (lf 103915996881045) (lf 1612349146650951718) (lf 117657945423896) (lf 103915996881045)) (node (lf 125907840311491) (lf 139104396091597) (lf 123158724870216) (lf 125907840311491))) (node (node (lf 1187977) (lf 12544200349672429617172) (lf 1720444884026638398) (lf 1187977)) (node (lf 11476983971) (lf 139103322218701) (lf 3441023) (lf 11476983971)) (node (lf 991285) (lf 57731273269289) (lf 14630469672) (lf 991285)) (node (lf 127007486173379) (lf 132507192090855) (lf 138552693194836) (lf 127007486173379))) (node (node (lf 7822230220957683957892) (lf 48934106603593) (lf 141304224686305) (lf 7822230220957683957892)) (node (lf 126455515504774) (lf 140202699612375) (lf 16107217008) (lf 126455515504774)) (node (lf 104466155389082) (lf 136905372803273) (lf 126455917625396) (lf 104466155389082)) (node (lf 8560262142083443753096) (lf 9372026984762366017742) (lf 139652607492186) (lf 8560262142083443753096)))) (node (node (node (lf 1597603) (lf 14027448523) (lf 991317) (lf 136355146301546)) (node (lf 10537361557) (lf 136903761928345) (lf 3473751) (lf 10537361557)) (node (lf 8707709976289488486564) (lf 130307766132901) (lf 17046757502) (lf 8707709976289488486564)) (node (lf 139650796044462) (lf 132507057873125) (lf 116560715481146) (lf 139650796044462))) (node (node (lf 1679533) (lf 8855378520966094717072) (lf 1711436585126035516) (lf 1679533)) (node (lf 14966579351) (lf 68725718605909) (lf 3375473) (lf 14966579351)) (node (lf 103366241058964) (lf 131407143297191) (lf 126454038577176) (lf 103366241058964)) (node (lf 125908377215173) (lf 9298240007368016167116) (lf 131954818023496) (lf 125908377215173))) (node (node (lf 10134659219) (lf 121510330671253) (lf 140203773386943) (lf 10134659219)) (node (lf 125906229436579) (lf 8265136760400524181660) (lf 327685) (lf 125906229436579)) (node (lf 991273) (lf 57731139051561) (lf 15704342568) (lf 991273)) (node (lf 8486466154191170060422) (lf 140203907735783) (lf 125358687682646) (lf 8486466154191170060422))) (node (node (lf 963853893275631750) (lf 66526963769431) (lf 1157564758855909600) (lf 963853893275631750)) (node (lf 129205167038635) (lf 140202699579599) (lf 17046741118) (lf 129205167038635)) (node (lf 139100906021045) (lf 61030211084363) (lf 138550545711156) (lf 139100906021045)) (node (lf 129207314784459) (lf 9372026984762097385646) (lf 131956428636256) (lf 129207314784459)))) (node (node (node (lf 1351813) (lf 13893198023) (lf 1024053) (lf 138554572243056)) (node (lf 12684894365) (lf 1558297154224209946) (lf 3375457) (lf 12684894365)) (node (lf 16040452267) (lf 129757943210148) (lf 1187894) (lf 16040452267)) (node (lf 13356277955) (lf 139104127639781) (lf 125356808634426) (lf 13356277955))) (node (node (lf 1433735) (lf 1794261) (lf 140754468831452) (lf 1433735)) (node (lf 53328528793625) (lf 139103322218715) (lf 3506545) (lf 53328528793625)) (node (lf 3691421737) (lf 1071984270166769830) (lf 138548666662936) (lf 3691421737)) (node (lf 8412670170696942895236) (lf 9298240007367613317292) (lf 117661971955796) (lf 8412670170696942895236))) (node (node (lf 1220629) (lf 1540282755513507862) (lf 140203706269886) (lf 1220629)) (node (lf 1026919682631049348) (lf 69825498701915) (lf 1089590) (lf 1026919682631049348)) (node (lf 105016045559979) (lf 136904835916005) (lf 17046683688) (lf 105016045559979)) (node (lf 119310502125765) (lf 140203907735727) (lf 136353804124246) (lf 119310502125765))) (node (node (lf 972861642219094152) (lf 66526963769429) (lf 3514795) (lf 972861642219094152)) (node (lf 129205167022243) (lf 9371954918370892693662) (lf 1105974) (lf 129205167022243)) (node (lf 139100905971869) (lf 130307900137643) (lf 14227767350) (lf 139100905971869)) (node (lf 1053955576194228418) (lf 13577312605488242360368) (lf 126459138850916) (lf 1053955576194228418)))) (node (node (node (lf 1237127) (lf 16040714439) (lf 2039929) (lf 139654889193596)) (node (lf 14832607389) (lf 14967070923) (lf 3490145) (lf 14832607389)) (node (lf 62125695672361) (lf 1612349146718330950) (lf 10200989720) (lf 62125695672361)) (node (lf 1663171) (lf 139104127639725) (lf 139650460008506) (lf 1663171))) (node (node (lf 1695919) (lf 1761475) (lf 2089087) (lf 1695919)) (node (lf 1008894837821505680) (lf 121510733455517) (lf 3416479) (lf 1008894837821505680)) (node (lf 3691323417) (lf 57731273498697) (lf 12482723880) (lf 3691323417)) (node (lf 56630687883331) (lf 62129856929871) (lf 126458065109076) (lf 56630687883331))) (node (node (lf 117108525703317) (lf 122610110881991) (lf 141304358969585) (lf 117108525703317)) (node (lf 56628540203047) (lf 140202833862875) (lf 15033475168) (lf 56628540203047)) (node (lf 104466222637226) (lf 136904835915977) (lf 117659824472116) (lf 104466222637226)) (node (lf 128106595131529) (lf 140203773485263) (lf 125358956118106) (lf 128106595131529))) (node (node (lf 120407194837147) (lf 136904298930391) (lf 3391803) (lf 120407194837147)) (node (lf 11611234469) (lf 12986944728738332016672) (lf 15033491552) (lf 11611234469)) (node (lf 1564735) (lf 129758144315562) (lf 15301640246) (lf 1564735)) (node (lf 15906480331) (lf 132507057856721) (lf 138553766936676) (lf 15906480331))))) (node (node (node (node (lf 1597575) (lf 15906480325) (lf 9445818464106941382832) (lf 138553901154406)) (node (lf 981871590655615122) (lf 136903762026649) (lf 3359063) (lf 981871590655615122)) (node (lf 12684992677) (lf 9445746397716005126304) (lf 16644104312) (lf 12684992677)) (node (lf 140200551866543) (lf 62129722712109) (lf 16912449590) (lf 140200551866543))) (node (node (lf 9887797121271134814212) (lf 132506252353743) (lf 16712007896) (lf 9887797121271134814212)) (node (lf 12819095707) (lf 53332555817045) (lf 3457383) (lf 12819095707)) (node (lf 12617949348) (lf 131407277777095) (lf 119856968712216) (lf 12617949348)) (node (lf 125908377182403) (lf 139104396091565) (lf 125357748158536) (lf 125908377182403))) (node (node (lf 1319057) (lf 14564368533) (lf 1720444884026638398) (lf 1319057)) (node (lf 93469629776035) (lf 139103322218653) (lf 3473791) (lf 93469629776035)) (node (lf 3557105689) (lf 66528037642341) (lf 15033172008) (lf 3557105689)) (node (lf 127008023044291) (lf 140203907735787) (lf 139652204838996) (lf 127008023044291))) (node (node (lf 47832447000599) (lf 66526426882133) (lf 141303956250849) (lf 47832447000599)) (node (lf 1400875) (lf 122610245099679) (lf 16644087928) (lf 1400875)) (node (lf 1548349) (lf 1117024664621465828) (lf 128654940913716) (lf 1548349)) (node (lf 1663051) (lf 9372026984762366017710) (lf 125359358771296) (lf 1663051)))) (node (node (node (lf 873787397950718084) (lf 14027448519) (lf 991285) (lf 138554169589866)) (node (lf 12684861595) (lf 8265118743802991411352) (lf 3490135) (lf 12684861595)) (node (lf 12819243183) (lf 128108474179749) (lf 10201735192) (lf 12819243183)) (node (lf 139650796044446) (lf 139104396091627) (lf 117660227125306) (lf 139650796044446))) (node (node (lf 918828892453732484) (lf 8855446076609906966672) (lf 141304224653533) (lf 918828892453732484)) (node (lf 14966841503) (lf 68725987057749) (lf 3408241) (lf 14966841503)) (node (lf 103366241058964) (lf 130857454854342) (lf 128653061865496) (lf 103366241058964)) (node (lf 125908377247941) (lf 9298240007368016167084) (lf 136352864600136) (lf 125908377247941))) (node (node (lf 10403094675) (lf 990910679573102740) (lf 140754603065566) (lf 10403094675)) (node (lf 125906229502117) (lf 9298167940976408625308) (lf 1089576) (lf 125906229502117)) (node (lf 991257) (lf 66528037642281) (lf 16107044904) (lf 991257)) (node (lf 8486466157489704943750) (lf 132507192058063) (lf 126458199326806) (lf 8486466157489704943750))) (node (node (lf 963857191810515078) (lf 53332287348761) (lf 1157563659344281824) (lf 963857191810515078)) (node (lf 102816082649251) (lf 140202699579551) (lf 10201653272) (lf 102816082649251)) (node (lf 139100906021037) (lf 1630363545496281162) (lf 139650057355316) (lf 139100906021037)) (node (lf 129207314800843) (lf 1974385) (lf 136354475212896) (lf 129207314800843)))) (node (node (node (lf 1613957) (lf 14966972619) (lf 827477) (lf 139654083887216)) (node (lf 14832378013) (lf 14832853195) (lf 3408225) (lf 14832378013)) (node (lf 12819226791) (lf 127558718357668) (lf 17046683665) (lf 12819226791)) (node (lf 13624713411) (lf 130307900350669) (lf 126456320278586) (lf 13624713411))) (node (node (lf 1695879) (lf 1745091) (lf 140754468831420) (lf 1695879)) (node (lf 6509830169) (lf 123709890977949) (lf 3449251) (lf 6509830169)) (node (lf 450601) (lf 130857387475110) (lf 139648178307096) (lf 450601)) (node (lf 8412670172895966150788) (lf 1957999) (lf 119860995244116) (lf 8412670172895966150788))) (node (node (lf 99516071190675) (lf 1540279456911376406) (lf 141304359002361) (lf 99516071190675)) (node (lf 1368103) (lf 69825498701911) (lf 13422862408) (lf 1368103)) (node (lf 105016045559963) (lf 128108608659657) (lf 12080037940) (lf 105016045559963)) (node (lf 128106595147973) (lf 140203773485287) (lf 138552827412566) (lf 128106595147973))) (node (node (lf 972865490711134344) (lf 53332287332377) (lf 3383707) (lf 972865490711134344)) (node (lf 837765199746654370) (lf 1843297) (lf 13422878792) (lf 837765199746654370)) (node (lf 851282596235411612) (lf 131407411765419) (lf 14362001462) (lf 851282596235411612)) (node (lf 14027432139) (lf 13577312604388730732592) (lf 128658162139236) (lf 14027432139)))) (node (node (node (lf 1368199) (lf 16040845519) (lf 141303956185305) (lf 1368199)) (node (lf 10805829787) (lf 14967070875) (lf 3514795) (lf 10805829787)) (node (lf 7583703081) (lf 1612349146718330918) (lf 102264782405656) (lf 7583703081)) (node (lf 1613893) (lf 139104396091621) (lf 116561655005256) (lf 1613893))) (node (node (lf 927837191354318982) (lf 1761427) (lf 210015244632158) (lf 927837191354318982)) (node (lf 1008894837687255184) (lf 139103053766861) (lf 3359103) (lf 1008894837687255184)) (node (lf 8120623145) (lf 57731273498665) (lf 13422362664) (lf 8120623145)) (node (lf 56630687948871) (lf 62129856929839) (lf 128657088397396) (lf 56630687948871))) (node (node (lf 117110136316053) (lf 999917878962077846) (lf 141304358969569) (lf 117110136316053)) (node (lf 127005338427555) (lf 123710025195679) (lf 15301910628) (lf 127005338427555)) (node (lf 104466222637210) (lf 136905372803301) (lf 119858847760436) (lf 104466222637210)) (node (lf 8560262142083443769540) (lf 140203773485231) (lf 126458467762266) (lf 8560262142083443769540))) (node (node (lf 120409073885339) (lf 136903762043081) (lf 3375433) (lf 120409073885339)) (node (lf 12684992683) (lf 12986944727638820388896) (lf 15301927012) (lf 12684992683)) (node (lf 4228341815) (lf 130857655943338) (lf 15435874358) (lf 4228341815)) (node (lf 14027432133) (lf 9445818464107210014928) (lf 139653278580836) (lf 14027432133))))))
set_option maxRecDepth 524288 in
private def p1876667 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14ec09c851889e3052c358438b870a0e2c2fb44ef8bce0aac2ee44ed8a4e019c2bc44e980560212273c021003e0cda068c0c301a113960958129020e034a271c35d084d138614284df86c6109a068c0fd01a1003e272800e89b7136c27d44d989b213e226ec4d509e9135e27484fc89a3137427b44cb89ce13ca25ec4ed09e1127e27184ee8923135c25e448f89a2127a23ec4cb09211006270848e807f137c23e401b899e1002008c0110035008e0088022800f001c01f4005800a00fa001c003007d003e282800e89f713ec00744f989f2003a27ac4f5001d13f6284800e89ef13f400744f38a0e003a278c50d001d13be281800e897b13dc007449f89e6003a248c4ef001d123e280800e88fb13fc007440189e2003a01ac035001d00ce019800e80430084007401f803e003a01bc037001d007600e800e846312f4248422f897a11f200cc49f091d000600c8000845b008420041cf86c61a3a00bc0170cc9073600b86628097012c11841c98042073a0dac0210391048e01081cc804b005c0da401b80360092090c04b045d018e025822c8027004c031406580260192024c049024102ee0248122808f011c05d40238036008a05fc047017d06c6010862080db007403640e5803e0392070c01f01c101be00e806e81ab005c0d84015802a035205ec0470179038e00f80e2836f005c0db41b3802e06ca069c01501a5034600a80d08d7f004c35f46ab83f21aaa336c0170cd91b3e04e82cf0d9b00b40bd44b3897e1102255c4b309551b2e16c85b68d930e5c1bc81f906250e4e1c88393005d1b1e076815c8d8b040407c46c385b2094a360c2ab0b6d12c625884b309351afe027808d00c91af6062815c8d77019c291464f8c621a12323c3c3087d18ee07a815c895b0fc4250c4ad094118960d58312875f05940ae808f08e50e8e1d1864e875b0eb401683ae88070d2c341418f805600a41d8418d831e00e40c640db81b61102200c1c9041e087420143d585960b2401742e1858a0b1c017427f805600b40bb422b88ba1082100c22507720d041c283f0839704ac093809900c5043e3128017062d01a603484f5026e13c2034c0690a22117431d845d0a2209fc034840103960f54087844f05c208ac1778201080a191c2ab84d50c8605d433586b9882e15d235bc1370a79191e22e851104fe01a40e583d5021e113c170822b05de04dc119864685df0d7c12ec57d026e15220e5c51100d2097422e827f007e0bbc055823d0396097c14086b70d020d7c35946b780d2144401f82ef04ba02ac22e827f047a072c12f82810466105c35ac52302961502359c52b02961522358c1370a39191e20b8540879b0d7c211425d80d2144422e83cd08b219141ac845105de097419a82ed803e191a034c2ed00d109fe13f86408803117435884228457100420383a504551ac61af82330d5f106c20c85ba84030ff4115820108691ab6283803e833b0a8c0ce81f48d57065c0fa46a986c6108a25bc457089d120608f83f681b7036c263431d896e120206dc0db0639116622c83cd089d1a9e129831d0d4b036c246467584d619d2351c4b5087d1a861aa83308d3f12cc258469d844a074234dc181088119661e081bb0cb210fa34cc3590845127624f849c8d2f02dc34282fb0983195c24a44bf897e12b626084ac8d2b017c03c469387720c7223ac47509391a461408424890b18b4242468f84fe109a346c0b705f51a2e06c831e8d1309cc33ac22505f112d626284a5896e129223ac67508ea12d2343c45708491a1603382548d07047c1f9468188ba108a33fc3bb087d19f612180848cf70ad421c467988b210d233bc3c30639144628881370a2919d611283f6864306ec190467387860c7a338c35908c2108a018c4570869009e01380308ca7194c0e8466f8376094a336c19703f206da335c439086e0b2c321466987a2037c198466780d607ca332c2050361198e10281b68693198c1a4853f0696169a1a4c35106921522331c5f90b5a0d342a746618cc216a41a6854a8cc30cf419f853e88f70b0423d465f83860cba269c107005d121e0c1844088ef11dc2438252899b134c09b84cc894f0f1c253465d85ae196e0c184428c9b0b5c32686598c62094a245c4b70915195e26084868cab06ec18e46538942130423f465181060592327c3a1005d190e1d286428c9b0b5c221464b87c2113a324c43f0c72125231dc4510c76114a323c117007d19161ac84208c870e9c017464186ca1082192c3c3064918fe0b6815e8c7b0eac01744bb897a12ea31dc2ef07aa00fa31cc4c1097d18de1aa8420890711d42414635872a10da319c285084118c624584b7098918be23384208c5b1304250462b840a00ba314c45f05161092035c1fb00d5189e18b8315040e0e8c0174625862e0c5410381b08c430874310462381ea0dfa310c11b007d129e22e844e84db03bc0b240dd877217a2035c1fd086901a61e98459089d000603580690001036e25984a68003036c06e826d0001187e2bd85ef826e151a2eac561026615ea25cc0d1063111ee15f802e88f305c413a447386f60dfc08581fd005d009e23d802708e611e2238c3b9063d09d61ce839b005d09b60188471097211ea0a6c13b029a14ea0a2c13b028a155a133c5d504ce16d413685b884cf09d413385ca8bab170c2ea82630bdd) (q (ReplayFast.packedGroup 6 0x133e28884ce8e431444390463d8a2218f2392c5110e490aa628882a889a7144426946f78a221bda0d3c511034d0ebe28883ae800b144400240038a22000a003c511000d0e8e28883a285c3144417043938a220e4a335c5110cd5190e288864288f7144423d46278a22189a0d8c511036100be288802e88e7144423942758a2209d223cc51108f11b9e0b1815d014e1d0a19ac5110dce000c003800500420cd215cc511057a0ae401747af85a619ba3d6c0950e4504be2888721025e10da37fc511000e1bfa356c51105d20bac35647ab8306185a06dc3c10682036a3afc5110ebd1ea6083809d02f104be084812e804714441ae80228f4f14440b8816f02ae00bc23d81ed05451c0628880070e011e9608c80e08447088c12b44458306111207bc37d06f2045407b47a3826e1512352c511057e0b0439082a88a2b144428a8434803312a400c826b05ae19ba138c2d70cb109660dd82710d261a9412c4199842a06640f947a187c611523cfc35306611e761ab83308f3701fc0b14799807600f40c847978786159a0efc3d3089d008e0ef81e1051a008a3cac4030a710be613182d305f11e4e055818a8f231444011478f80520b3a28dc5570272146a19ec33d067616b23a6c6df0acd1b062b481430a61176e2b4874d0ac90ab636085b9055a176a3c6c1370aa51e2e131833b0376068411282230cdd1e2608d83e88f0f144400280070006135a3c2c1190dcf144437341418aca05042a543e78a22023401743e587ca00f41f3475987721d62349c3410d251e0e1e184408e8b030c3a247818a2200140018007080114ee2ab81410a75197e32f877f8a22000c003800509cd0bb628882ec8dcf0014373477d801203340e5447785ae06ec23b81d08ef7115c211477986aa109a3bbc0c301a51dd60b6843a8ee703d41bd4771802a031a37ac2630de91dbe06080d289670eec25984028edb0e3c21a476b8916131432e476985b219ba23bc47708fd1d9e0c880c502c91d9600981288eb30d043ac404d80ee01e4026806e8ec705b40ae45998ae2167437185988eb703d41be40998256049c04c875a8ec3049c3afc16902d600ba3aec12b024e0c5418b8099040e1d6e085802e8eb309c436947578486090426e47558412027401747538e9e0b1c17086430ea305bc21b474f887210d40b886428a2b09d40ba84388a1f14540028003000e137202cc05900c2021a23ec50f000a001c001847c8e9b0ee42b343d58a220f52315c1db002d133e267862a8e43133c390463d899e18f2392c4cf0e490aa626782a889a7133c26946f7899e1bda373c4cf0dcd069e26781a6875f133c1d74035899e00d21a5c4cf069500ce2678032803b133c00e4037899e00da00fc4cf003d0086267802089cf133c27343d5899e0f521d1c4cf07450b8626782e08727133c1c941cb899e072a335c4cf0cd5190e267864288f7133c23d4627899e189a25cc4cf097100be267802e88e7133c2394275899e09d223cc4cf08f11d2e16c843e8e9307e40f94747811e02123a2c0fd01ed1d0e04880868e83026c094473f88b610d239ec3db09a91cee16c82548c8b119c3224739823e08941fa47378236064239ac0f3030e0592399c11502c91cc616e84528ceb0b4c33a44d581e60dea267c4cf026e13521e8c33307a20382349c1bb0d251cbe03c8075014202f2396c66f09821a22395c331066e1ca61ae81b48e4f029c0c5472587320e5c017472380be04a2390c17302ea00ba315c437086a05cc0ba862a89a710dc21a8315013a134a38fc15f01fe0592362c15f02c6044c362471d89420fca1a3c3470a911c6e08581768c7b0ea431e471984d619ba1fbc359084d047608e83f68e2f06b4189471586c606b418b471383760742111c22303a11c4614684de8caf0c5418c836301a9138e11982350a05088e32b847e816b0a34271402785fa088c05a80268e1f0e34189470d86321c2e068837c811309ac112867501120bf2384c23105291c1e1ca843a8e0b0e5418c45138a26000c0038005091d1b0615786c08e07025c03c4701800a006a37fc00509951bf637486d68df715a41e085648df3159c1dd85688def10e421b83ab08f51bd616b82548de717b41dd85ea8de30a3437646e982821ba2377c5f9077617da376c36308411bae0a185188dd304cc29d46e7800e000c00f46e587320c62154c275086d088e154822305f1069e1ca81a707aa10d2371c0d90ce5199e30582250b55069e1d58437020e03fc18c837b06fa069c10c86668da30d541af86d1044a180a370c49d05f119261e086490d111b7e2a681350b011b7626086748db71b6c2dc82650b491b6e131826b0b3d1b662aa81410add1b5e29c86d5826e155a369c1bb0d4d1b461aa83630b511ac61aa84228d1f0d541974665828a15aa331c5490282158a0a4c6190292154a310c56d0282154a0bfc2870849010e0bf85888083010c02082fc8a1b151409b85788a130d742114507828a14162a881410ad5140e28185050bb60b642e5450585aa0b5c2e445038be6176416985e4875f03d41d74501899604ec26e44ff8b020e242be44fd835e0c6227dc1150232031a27cc0df066d13de10d81c887170e2c27ac18108850e2e32d8570869f0e2c30583890bf10d2e01b803305e9037606e85ea808b0d2c1a785fa8023011400844f389e2) (ReplayFast.packedGroup 6 0x6ec06d44fd8b7e13f42e340558482015227ec7830b79121604d809d025911a6234856884cf183c2d885d70c0e1a4c30a42458236113a02ac23503260c3c09f8339002e0d5c1b082050cae0a940cf823b0dfe11ec15a826709fa01540a685c30c1a154430285850c26091424287dc89fb090c0a685c3099613f420d856a829f10340a785228dff081432b87e6889b1e342c34193846a064a16dc2db0bf6104430c4193827e055612081cc827f08d409f8801089a0554057819082ab04fc0c98801061e20340aa824104861c7422586fe889b04fc412844d053a0de2412c80d031204fc0c98801061e055412082430e3a1bfe01b84dd03da195c37f48238ebe04b2410c1330ac520461b2835d07d91c76151815b06f9112e121803282af206406a802d01ed04fe0aa8811101a157409f8435087605bc0b8802f03f2055c2258190827f05540c9855d10220ce409f835f06aa1c7240fc7dd0f0312d43c1471d8486201428780070f0e1e04380849f001e1f7408f83b9070a1c7209fc155101a157409f8811032104fe0c388110486201409f46ff82761bfa40ec61d0826171a2b6c81d0b8a106c2b6481d882a104c2ad45998b2e166429e481b87d61dfa37cc6f90add20660fc819701a9205e2f685e90bd615ec3ee85468d6f1adc2b842598b7e16d42ba859f0b7a148c12c85c0902b090412184d708261362409c4d9081a132a408c03b0d561992407c1450a66050c2b5480d82aa0904121855d0066062a0c9c2350325202e3558197006d1d563aa880a8f2f1e5c2b2480b8bfa10642b64809832a06d2401c60f0786181a0c9c1930cda14a40ab84350896200c3328190900f09cc2e5413f8dfe143c09f87008fbb036423844e9827615d20c9c66d0cca05544018529032619b4332880509d21f7415148058482090c01b44e9800e000c27481b6900705542ae47dd889610d22aec241048600d20bcc02b005a05e20aac23502a9102609b854c84b3019c12c434f881210542b541d9869e1f742fe415582aa00340ec855d061e1b8c3ff8005010202bc15186ab03da03d406a837b06ae0d841f647ff822e1f8607780c68dc7061c0c480048abb07640aa800d036e19b401686e30ab91f7630783830c291b8e057800501de0bb429487750ee115760ab852888df15242fa85f70afa1e0c25a86e286ef15d40edc1370a8107660aa87e103b2076c3ff830f06ae06ac1b183610aba1aac40080050fba02bc1bb818c881f110c22087f907821fea1bbc80101ca031c1bb844f08de10ec39086d7081e106c2e148018236044c1bd47ff801a06dc33686650056063400480850546112c21a85298a5217f420b85c48fc3003401280d5061e07e42aec55d0ccb02bc05382a28abb00141768113018d0c862ec8609064216ca100c69309420802234c5650aba159c349855882ab0554205c03d0076062a202c07500ee024c03243d385d20a8a1b3c5530b0e04f429a435b8aaa162409e853685b710242054155846a05520ebc5f7078617d20aac367001a05541b2835f004905561b3803d007605540c8836105d20f4c11d87e082ab0d9c01e800d036e19b4012802d03fe0d6c0eb866505b6087c202821f007a055423446658cca14a43ff41d785d20f4c0eb4405802a1dd420247ff8c32102e20585fc88d310ec202c04908d210123f8c5b10fe218523fec61d0bae0b5c2f847e38fc617323fdc5e905ae173a3fcc6170ba60b5c2f647f7837617423acc7590bb11fd62a587f3829614b23f8c61d0bae183c2f8860700321a4a3f7c5d30fdb185c301860b0fca0f0c35346a38c2e180c351860a8fcb180c0dd85ac8eb316cc30b86110c121d6429b415582aa1f921b3c3670f311fae01d81908fcf1f9c3f4c619081a17123f3c4090826170a1f2c75b07ca08823f2c0e5018d1f8e16b85e686cf00f400682e90cca0d9c3f18363061e0d540728235018e03540ad81f905451f8e11a800d05d219941b3866d004a075c0ed8449084914a620884130b7509de13b85290a4609bc2dc452984c609a429442778b9616d413b85248ccb055c0f487b70875055e151815708750d9e11a8367061e0ba401e86650c960394063815b054608642274665861e0ba401e844908de08ec3f081db03b20d5c0d5830501ca031c0aa80e9005e024c09681498cca10540a447e1861e003406a81f903fe0a8c110815b02460cac063436785d21f8432583668fc30ba400684490fc2075e11a81b7004a07fc0eb82208fc308d433647df82e200ba3eec2df01460c123edc411007d1f661bd839107261e6e3af879a8faf004403c47d582e60e9c21b47d387ae11523e8c78506651f3e10f80af023600123e6c3dd08a91f2e10781b48f93033409547c78482090c20047c58846109414683688d8f05bc36347c3850a0d9411546a387861a8c33947c1872e0d543478331033203141bf47bf887210d41d2872081e303c400247bb8296149227ec0c902e604b2124c24902e605d427e4249825a1eec124863d08751ef60b180a7010d1eee030812c8f730d5c32f47b782e205bc01747b5887210d40b8863c89fb00bc31e84fc8f67060c2bb47b18c460dec23c810b03fa0ed23b0c16f07a91d4e23287528d3b068434e4755882210542b145118a221d5204cc51101311d7628887608ea714443a9474f8a221d3a3a1c5110eb9))) (q (q (ReplayFast.packedGroup 6 0x33c3ae4031846a055411a805506ae00c4102825e82ab055401840558062081411a8055048206da187c1810085055e008807081b7150c2e7868b0aed015602a824102ad015618782350062081426d80550062036c0d1c47b05321c7a06dc23506c2068c06d836a89b7090432b436b869e1fa21b0c36b046a00c4102836104bf090406a40d98a8203642ba401d8042007412f44a98a9e180c2c180d90d45123e30a84110bf1120e357855b082e158a23bc53f026e15ca018c241006109a613282690a4111c60dd82650d4d101622183230cfe19ca1f2c0fd024d0c8e32d858083ff041c00a41d182b20df20cfc13f087d064e04081648247144c099850e81af086c10f8336810b03a40634031810a036c11a824301ae19b4018875b0996048c247403181ae08d406d87ab0fca0ce401886d906ee105c1574123806e00cc00d81350a1d00c63d580d701b600c43aa40d7846a1eac3f282430476021402a819f06720d7c1b1881901ae1d6c1bc859909b212443e384db001e006c1db871304ca06ec2688757044a036419140d78f5608d4187865703fe00ac11d87e506c6048c40c835f0486021406d819f0672182c21a8457083e118c36d819301ae16ac30085d10c2217ac333847681af1b6c032801101ae020405282a3080a0b4440787ef0fea19fc0e884c481af1b6c05e87d7101e04fc3fa81d1098a1e0c21f867305a20f943f080d708e212a424181830c19064e11d82350db6090c24887c709b6003c25e819309a1182e06d87e684e316ac30582710bd51f9e11a856c8fcb0d541ae80248f57036c2834719806a00dc019881a8ce71eac2c144fb830615fa237c61b0aed0ae607a816481b708d406d42af8afa060c23740db810a036c10281cd0ebe0c3c09340db810a1dd406d85288497020416f82a281b7021402a824b04861dd4187867306be0d541b181270fca0abc2cc881d0476036a157c77504760abc40a82b909f6031a15cc15901de0ae41e9871889f7039406284fb02ca0a7c22a42af8db6090c3ad837d09b21244200800f09ae134426d8159055e0a8c168872c8fcb090c3ba87130b3208ec3898267903a036e06d81830fc9036e40e813f01b6110420984c5094a099a3f2c5750826161a3f0c7e100091c6617580048ce702143ba87e68b331d6c01b83e786f2132c1f6424b83f219b43af830f02ba057c411808307ce03b4074880a810b1bf411a871902ae0524280843b02ea1c840fc8173101a00941ae880f067202141bb8417049611ba236c4110d650c7601a803702f300cc236408589960de407b837d0486204401d808482af08d40bc850106c60d541af880d033e0ce400b8157086a118c11d86db101e0c742c585930b2e166400c858e863b04fc34d84c5100e074618e84a5102e074433b8673103e1f942e9481f894a0c7430687db01b206ec2a148138dd2146a0bcc23502f110262048580901f155409b8588901b1c642808457046a10d421b8205039a11ec0838656900f152c09b857e8fef04dc2be47db8b561f7429f478d8a9e04dc2c14719846a1c62398c543026e15da38ec01b026e137238cc52902f31404187865702f215b236dc6db0b42201c2da471388be1cc22cec1370ae913a620684e8836717a40d98592815b15340a5852e8087010c2ce40a5815a029415146ff85be0a8c04f83068d570b5c2c74157903203540ab837906fa132c0158009010a00ec1f646538dd2123a0e8c6010b56199c3fb81d08c57173c342852c8573115415c82a28647194c191413b8276143a306c5730af615dc112860c8c3715cc337857e8c1b15cc389857e8b8716f42da85b90e32167a2b5c4fb0ab914060a680ba89cf047c2a440f18efe13e42734085810a03c410f82a289970de408a837c88db000c3c380050fb5112601c83ec857b10442be42b984321aaa158c5fb083215aa126c1830ae105e60bc812681d703ac1be424b830216520d9c3c30d35052615d81cc80ab090402a4145827e110425a8144827f04fc1e083bb0c01051622084c70d3e0fd430185ad0caa174a09fc6030786182a02ac13f040a01540a2830f0891051609f8205046a06da02ac24100a902ee2a881370b09015609f820500aa02ec12682b9028a141c3af882301fa03240b18081010600d40c8414580aa04fc12580bb031205140d6801105620af405e824d040a0c3c0a44145827e02ec1588055057a062405e82b9049a092c10281b303ba05240a2810702510526411814580f2203a05dc13f00aa081419c81cd002e0c3c1ab83610176052415b802f028a053e40080ed06f60df40f783ec828b05f43ae8144829307343f3847b02de11b437b4145828a186c30685510c0a184c40f8584817704fc0e6801706c20774187824b00aa08ec05d410d81da0a5c1be40bb840a02ec15a875d029102ee0c380bb03120814121829900de14042e1840508f6053c0b7810d01d2132a280c2050ebe12140b1802f01d214022e1c2cf101e025c026424b849618aa02ac0550319064e112847680ab064c187813f040a090402a8449846a195a02ac055027e08141208449056e0ac40178243052e0df407588128893090411a805503260c3c09f8205002e18ac0ee84491002062c3c980a300ee203a224c297090a0de41be82cf005e112407f86348a470adc01740db8b3e17042da85c70b7a) (ReplayFast.packedGroup 6 0x15c42c6828d86ca0a322c6c1510826175c2f8861d061e16c22b8c41306cd0bbe20b82ee8a3f104c22642ef85de1a0219dc33b080612843454301856a118c1ca8434809b0c040264511851213662338640899b14dc34285888967000c00384b289971094354828e8967001426c4445877216fa207c20302410cf621e840e863f0e0c259431b86861f720dfc3ef037d069e11a81a685c70f5c22f844f05ba0b8c22880af05da0cdc3bf811306fe20040fe8198861f09ac32642f984e61cb2097c0f50f6100b6016812e80fb0b7c03e427f854e0be2132c2650cdd07d61ef87aa837f0c6c3fc41b384d61eba0a8c151061d04c60cb874880d3042c2884019872a0c52000c0690fbe1a740d980190476000200cc463056a04c433d843504fe09d4047809508420a8c183828903de018a000c7df036601a40008041003206160fa85bc80331a743ef81b30cfa1834000806900821bf40c281bf063e0d0400c431f8b4e0cf433c41bf8b1a164c2c7858b0caa16520c2c6db030a180a020c3950626132c18a400180d20a3403487df03661bf418f860d0cfa1a7413b86eb0002165c2c9858f0a3e15c41e082d70c9e1112000c277061e000420787fb0afe1314245862a800309dc35a87bb07821a6c264849d098a068424584a507820b5c37a804104a613340df80010272105c2be460d8cfa06cc3ef80690b8e1bf418f84170bfd0c7e1ca860d062906ce03484f3041a01a437e81b30b7a07d431687c683eb105c2fa41b389e60c7c38887df0cfa1a740fa8463101e1b6c2a781b28a3b0904087431f80d21f7c34e867d03ea118c279880f0f1a0a3436d831e87a718ac2bf43b183fa0ec218fc1b306760f4a000c52d0a3a14ac19d8001063d0836140842682ef0ad4098867b086a042c13f820d02ed1a763ef8687828e1bf233ec7df00d21dea2d6c6bb0b69153e2d683450682153a2d6c5ad068614fa32dc1fd062518b6066874287fb0ff4279459b826e14e22b1c3070cb60a8a298c8190e15144e066810e89972064265874506f90a36146842689e311ac21144558816115223ec1370e01050e23e81430a2510a609c852a87fb0a2c21443e988ce108a1e9c3410b4d0dc62f884110bcd0236083802e8027013c0468012864304e42bf41f580d2108a0a2c3450a9101a611a880b0a020514034835f0642115c22d86f708a612dc21a8241072a18f40fa8789011e0f4a190c50100d20d7c0a2880b08ae1bdc02a847b020e1b943f640698a02202c0a28457064201a415a867b0e7e042c1fe817707d2023c1b8406986421404034836909e21b5c146813489e3202c280868702890dc622b84b7086a0dc415143f98ac60e0c2b3418b8f2a158a034c321101614040a284b708ae114c08d836500d200441fc82c103161e4c051824308ff0194202c42500e20a3a190c80b0a02051422b81470d4a1fb2138c2bf08f61c840848436828b1404405859d028a118c15a867b08b610d41ca863d041b023c04a819d054608341834145901614042ce823b0dfa0d8c36d835f00aa0ce41908531101e06cc27d854b0bd21b4408f8144836704fc1388747098a101434d81b286430e542cd42238dee116c39041a189e2151a098c463056a19ec21a872103fa080c37f867c80331e2c35284630db600642d385ff0fc619642e640198db600642ec85b30b8e17cc2c481a10376089434e822308fe18b4098832080330f0433c858f0b1600642c9467987821a6c26284a5082e19e23c5c1470dd7170420b85f88cab0b5c3c54019803219522cec59d0a82105c2a4459d8fee105c2ce414788c21f5423d87be826b1bac09a81470a39112601d8448901b08241da480b846a1f7a3a3c4a50e8e036a3f6c7ed08a51fe609f83b90c211f7e3ef844c8fdb113c2058788840316fc100859e8fbf104c1bb42018b7208042da427184e21742298c6db0ba61fe43f6413d8a9e160c09e85308b370c6406780cd01ee07bc2ae83ed0fbd06162cd85d30b5a160c2f681850c9900fe001803e8f771eec2a147ef8182007a326c1bb0c991fa620886068fcf175c20885cc8f2f1e5c2b741d783ae17fa3f2c5bf0786171a3a3c4a50e8d1f8620b85cc8e8f195423b445b87520afc21a40eb88f60a5c1ce80ea83eb08640fa43e988b60ad41f481bd048619ec22987470f12086415143e988b6113a0dec03b00720fa203ec72506e20adc03e82a2800306f40004077814602ac03b467d8056082433e47df86f61d1418c47d78192049a01fc005000e00fa33cc5bd0b6a19542cf43f9889e0fe433c47ab830e0ebc01a479b84ea0b04355c479087106ce35581b28d4b1a9428a40c781ea031a049c093012a04a21c8c3910d5d1dde06980c30d4d0ff61fe87770c851e3e089815e8cfb19f41514783848613623bbc095060d1abe0f6875a8d4f1a8c0f6837c8d471e6c01746738ebe19ca114c229041519fe33986c70fbd19ce0af815d00fe03b4017466d81fa1dda333c09f0cb7022c023460d8c1a033c23d87068c1b041c1ca80cd0e4207b407b44ab80760b7c0ce44658956131a1cfc39f056a119421a430d861a0e5c04c4055861601520efc2e903bd182e12082430eae04dc00d458182de11ea291c775019e11ea26dc75b01ea031c0f7837b02320fb226ac3cb09a90dae159852286c300b43c7425f82be058c08980f882ab)) (q (ReplayFast.packedGroup 6 0x20c145808507ba0864109856306d609044028299002e032c07483190036058a042c189030e050a041c2dd0e26061c22f844f01ca020c109830306d620140658084810706240c38122809b08ec00780ed001e013414484d9001e099c14d8083030203cc06980a481e7118c15a816d0871020e00780770106053c07980fb076903ce15981ed04961cdc0c8811306fd020e041814f07320dac35180f306ea092c0c8414f9002053c353819106d6090c15e824a8537099c0c081f102da14a2134c3430d050296303861d0c2a154c2c3860f014a12d418d426789060606007839f0099006e00d8270809b003c02680ec828b19840a285a6809b01340078753030214a212cc28b0ccd07c6081815c828b05142fa41038cda049a07dc1090eb9012602480fb020605720ddc03502c9060600783fd00990556159815506d500d612180ef048200d2026c00f009a03b63748180809b003c07682b5009a14a2076c04d037607c407680d38822034a0f8c1bb009a003c231843902da100a0ddc04d001e14a403bc463028d0136007807705be0b4402681bb04b21d6409f819f098a122c252844b0952036c134861b07a619643ed41bb810606ec14d86730aba0642026c00f00ee0b7c1458011009a10920ddc24104860a7c14e86530c461cdc15c40ed8bae181c30e86150b62183c076858680ef003c02380770a51043609f844080ef01dc007804704cd03b60dd8341083901de0078077056e0dac392810c80ef090c120807700fe0a84392859880ef003c041824101aa01dc15181ef00c603b40c8880109221c9404a8305051613ca076c2b90ce61c7c0b28375097102e618b8109062501de007804700ee14a2052c13f090d01de279800f051602e4076801100ee003c14580b9010202c438f836b014a0c140fb84aa81db00ec01c83ed0106018c18282b706d61c94076837a808f118c15a867b03e205c43db820300d60c1c181824b0516011a014c02b00520ed224fc7e50b7912463c78162888711840f8874f0582190a191c32309f6110a191c64706450fc61f882250c3d11f62c587390a79003e11d800e8897153c301854b06a216a220ec183083910be0a5854c883b1e0433b440381a6100609983e687f3180c2a58383080504ce099859a87cf10642ab43918876082c3db432587f215a20d2c313087606943db42ef82120052138c10b02f5051e3cd81f08107020c1cb81ed100a0f9a041c3970d5d003e398800f0dfa020c0a385288447183c13885868107003c20e82ef0dfa020c111852884e30ee419d8552844705b422b843904e2049a0fac7d708f5020e00785290106003c20e82ef0dfa05b4093866d0ec605f40fa841701a507d62dd85c10b8e16fc18f854081a717d42fc85ff0a920d0c1574083883a0bbc37e808301a605e607a81790fb20f24002808102c60e443af40d38486107417786fd0106051c00780d282f30f2c07987d881a7090426f803502f1020e20e82ef01a6020c2b7822303ea0c76287800308f9088e04180050dc61632100c0330321034e20e82ef0dfa003c069852901ea05b43b1816300fe09d4093814f0eed034e20e82ef0dfa034c06cc24104860c72069c16d024e034c084814f0d8d003e06c8571001d01561d08624801f107417786fd01b20c94111800f019a0ecc1b1805506320e042008200803700ac00d44018c3e100420986150b6212b430743b3862a0c5c103875c803700a41d9400f84860904007849f0eae135c00d87c707720e1422542018b7a170410085c48803104c303432581060394305830f819a031a06cc0d90dfa0c3c200835f083a0bbc111862d085e0e841898325099510be3af875d0252033c009825e864b0e8421740d9861e12442de85b90b8e16fc2ba865d098a129438880d90b3e06ec19244cb834a1e0a248c401083a0bbc37e84db07420d7c3168223085f0c4c0d28243085d1006187841d05de1bf4111840088970d0c18d84a10d051006200846b0995100623586f10fe2104c2de82010b810c3e20e82ef0dfa148c1af8593071a135418a80cd061e19cc120844b03210c3e0d581a50486134426e84bd092210040c1830e8a471bf420e82ef04460a6c40a44db8ebe1d7409480cf00b600ba217c41309ad0a6e06680f509b60e641cb86a28447088c0b6858100620a6c2178523024d0a6e0b687750c7a0ea41d5807f0d4618fc36280ef032202bc01d819c80630e54291831900620c520b0c29b02c1165638f80f88b270d7c387458f85d60624229458188ae1bdc22d87b6895b0ee41128693068212b20f8c4350b0210da041c1f101061cd22c6c081057207d6120844a83e30f7c07981f503e20dfa2b7c1ef07ba188c402436186c2203226fc1ef07920904311803688d3110c21f817d076e0eba15ec1f101ea00ca0c2c2bd0b0d060635b8181030a1f7c231822287fb119c1af83fc873f0a2426f4185830a060400082dd05a20ddc2948147056a118c28a880f027e1f840a88447098a122c13284170b4e0c0614484248303000416e856f03020b44241856d056a118c1cf83010b1a111c26284a508d20a24376458d8ade1e5c3b686fa85df0bbc05d457188ba0f32177c8070d6e1cc430f86e906ee0bbc0a8859d101e0c3c23b851f8e2213ca1b2c41704b90bbe177851f08ae1b5c11187c5082e1aca177c2ef0d0e) (ReplayFast.packedGroup 6 0x94007800507c2006432f80c10a3a00940028001001e00d61f084b70a5100960078001003e009402487a1000d00961f081c5065d006e3368162801f003c000801b06b2110c012807300120034334800505ce020405781650186031419981b5006a15b203bc0f3016101ce00080eb003501561298576804b086c10f832e8037003c000801b04860094006823b053e015401c80af05720fac074872901a1009600080250486003c120823b0e3201dc1a540258036003c000824104760a7c0128055007202bc0b282b9018a0fac3954055800a03bc0b2804902360d740da84f8809b16540b2404782220454198401b801e000406b803d0076201414f8766801f003c000807300360d6423383cf044e020c20383ff020a0dac183830304b20a8a00dc001001e011c0658055001a0024000800f00e601f401e803b008e006406081910d7a14a4026801b0629023607685c080fb02fc4024073801e0004039835907d101ce00080730136003a039c001001e08ec02a800d00e6023403e81b481b31bbc2ff40738002003c039809b86aa011c29440738002003c0238055013601cc294407d8512109a039c00100e60124051823b001a0024018807d05121d6c18a8313052e030418281d30665026e07a8073009202040b180a304760034311832f066204bc14b81b501820c5c14481d3060901ce2c6810e80ab003c0238025800201cc1aa80d8801f00040128359001e03c433487eb01f60004012835901e20034221800f0092020411d8143028e06d42948055007e0334167809b1045051e1ac8333018203140b1816b0c4e14a20a1c025088615b2079c0f30b89048e367819d022700ac36640fb81e2009422181790ad903ce2f882630bad03c6000802501d70d6403240bf83de0f643114025801e1e640128001017e032e1aa8528817f00942784073800201961208243003d012604282ed03620cc2012c00f0002090c012800d0476012406580bf06ba00440da80f1066e020405580a3018a058c0b8816d0f6e019415f82a300e601aa05fc00f0002009402480cb06620bb404080be8197046c1f540bf8002003c012823b001a012404681b502fa03140b1816d0f6e0afc01f82a303ce1b6433180b50d821d341dd838300ff0dbc232844080931e9c07580f50876058c03f8274804b090c120855d0401003e11d800f0886090c0008359004a00ec01e83cf0032197c19781c5006e03140b2807f06b2012411683a30a5102c63fe85f10bae161c3b58252804b110c121800106b20094006866901d200141e280810e3e057c0b280c3018a0ccc0da80b1005602740ce40b1806a05ea036c06d017e02c201ac28d03950096121800106b2090400fc01f00420cca007c23b006a00f401d800f000200941ae81c30cbe084c0658805001a073401140cb806a000401e803b004a0d7432f82130386003c1208023036e081c025877509e1012e2008662804b003c01281a30a5100961208025001e14a2012c001006a012c121800f006e009406587cb042a0e4415180f30076063c05e86bf02260cac00880fb0872107c03c88128227006435e84310845032e00780cb01e705b40f840cb806a00ec1218001006e01bc0658011001e03cc1948219054601fc35f80bd01f601cc21c40fb82de05643b840f3806a00ec1218001006e01bc0658011066e1af43db817103d202f40328221040601cc21a40cb8002090c01a80370022003c012803b0032020c19786bd0546084c037816d02e20e4435f80bd08621012025c24307b209041d78036806b032c121800f000200d41b0804b06ba03cc04681c10e3203a414c873307d503ce121858d0e7a001c002802101f5012e00780cb006a0d8412180f300960004120871901a20a6413683ea81e7090c000858d0e7a001c0794035819611ac000850900690236199832f02320faa01ac035009709040da40358096032c0078113075a090c12080010e32009406883eb037600d42b5807f05420574105808c8227090c000858d048203cc1ae80fb0042043e1d783db000903ee3e880f081e706d407883db0966104c3c340cb8346032a039c41f00e6204a076c3bb0b7d034e37985f28197003c00082430196034c1ae82410e3203a41f580350ad605740b78763002903a619880df018a064c19a40d38002032c121800f009609040da80250e3203441f581bb006a15ac15083910ec60bba068c33701e203140c940cb8cfe0e6c0f6843b03a20a8a052c39d087502161998785065d003e11d800106aa003c278404d86aa0ecc0668718806306d4026810e801f00041aa800f007600f400c803103861ee41098023035620143db86bc8107086410a832e8063090c12087ef0a390066198821d0665003e0008355001e020c018801881070d540d1803f00fe18f41898083087500660a383950032021421980d102c20df2042c3950e0e0c4c041c1ab0f6d003e00083550346020c018800e8107090c01f807f0c7a0c5418981a5101201363f78332807f0a8c0ce81f90cb5003e1ca80190a620c4a000c04d001e117c1808000802f105c01f4001801e013416e8001008e14a4007804d05ba0004389845f0106005c0ef835f010a0a2c1154083809a003c16e80010e2606240c3845f089e18a418e8219042605542b14017801e013416e8001008e1c4c0c4845f089e)))) (q (q (ReplayFast.packedGroup 6 0x195a055c0ab0e7101ae1cd843500d6081407540fd850618ba07dc3c7071e0e4c1c683cb07920c7407d80a706e6058c0c640fb8eaa05ac0c640f986f608641be40f786f60dfc0fe81f281e708fc11e871c81df094c12b82d309d901d6143805f00e901661a8811f0bb2089416982a704fe125c24d82310d3e0fd42408381076e0a440f3836d06f2184202bc6dd036501560b1815d014e0642028c22501dd013e07a8162807f14dc1dd852e806f15e4153857a80670a0c212402d88720b1c154401d888a170200dc40b08a2087c229400f82da003c028812880270154293400f803a05b4016800f024e04a4009801a801f05b4094800f0eea0eac1ca816d005a0074009877d04bd00b6007877502da00b41d4803e805b00b40b68102805b05b43b18163014e04a411a8058801f00b422b801d02da003c373803307ca0f52019c7410ec900b60b68439005a00cc001800f8576003a016c16d086e10e410480090e820aa401786c5009e00b2019c16d086e10e410486e702021d04017401d82da1c8c09381290032016c02b80f301fa00bc00e8437041210e200ec16d0252015c09387230032016c07980c30e3a03f4017846308ae03fc00e8503006600e407c827503d60de41db843f02da04a402d87230032015c0798127018603f422b8033007203e413a871d005e1dd4102803b08c207ac1bc83ed006e107c18982a508c6007428180f701f500de3bc866c8067021c248819102bd007609480570e460064140823d006e00cc179801c81e705b407940ff88ae203a07dc5b7082e177207bc4c3046205b4093829300f6006a079c7bd0ec502460b68437087218d431e83ab01221214066825e81e31a442e740ef816e09e417f40eb872a1c32074c28706cd037e1c3811c81971a3c3d28332816701a404e8319040a065c01780ff06f9020e16b82d30b12000c2bc40778dc21322038c41104aa14ac033857c80ab052c2a240538b96175c15585c8800b0fdc04980050ce214a2021c5750b6a171c2d685b70e7618c4220403d80860544126401f89fe161a005c1830af1001600283590c590016002801f038e001400f819500160fda00fc359003d002e34c846706b20014029803d051e1b6c22e846100160c4c00f801107460e841fd81b900b6136c3cf80e1007201bc03880b30482032c2818077091601542f782fb092a18e41c5881c80ef126426282fb071617ca029c1c1003d00f611b80048043149434685ca800b0d642118359000a007e1e88020800b119c2308359003e08e412180df08ba014c02881b9000a00f405a808302ad00f613b86b500ee18742f985890bb200f429b4077882601da002c0df007600e40da80e106b20cc41fd80050625037e1ac823f003d035e2bd82d50af1035634d824d088100d61418034819f06e434740cb855a178c2f882a70b8902e6391805f08661c840d4824e815712fc34d4085840a0b3203ec2f100060bd2022c0450e2a033411b8239097901162c4804500e70044026c061050e1eb403c404788c610dc21a82c50e41011609c8536807f04a43ae8061021200ba01ec2f704a2179428182ab0d2d00c633583fb087500963928319019e033407b81fb005d000e00185010e260b7422f8235000200c400c872700fa0b8c01280cb0a5218dc01f828905660dac12080d5017100c61f1844e800b0754213400384761404002851f0006140401e82350a02000400283550482090c018403d846a006406b8000800b001411a8528800b08d428080010006115c25b84530c960f5c00280a7008a08ec01e404586aa1bdc22d803f00d2134a01ec005008a08d42808001000612dc1eb84570c96114c22c8241048600cc01e82bf009a05240908023008d013623d817303e9011e11a85010002000c25b83d708ae114c00284590486006400880a3015603ac160847e800b011411a85010002000c22b864b000a02140394045846a14040018457000212dc1938422807b10d421c80e90cc900861a9832e802f16a439c854a800f01141a38550800b08ec00182350a0200043d08117046a00041f18039007a1574198835d008d000e11a82e905d6013425980070006001401080df0002005c042c3550109037e02686ad05d60ba409d404d81de01341b2823506ed013611a800107c60b941aa80df04820132077c0bb046a13a206fc79d01be1572075c43901d610d2076c5e90b72169413285ca809300e401e80490fa503ae0c7871a81d3042c1d8404d85d20bac02640d787c21152003c2e905d6001a068c603089612042a540c5894209a2060c4f3017f0a1c21340bd850a109a058c3b9100d02060ec80810c0d026e1ef831c81270a1c27940818c2a088c2fe407d85d2192a036c3630c6501360da8084806b118c210402588c605da00cc001001e006401d82eb031202042c787d30e26115c1218025001a057c0b2823b024603140b5806d016a06d40658332804b02040c4803900990066007800100320b94174802506ba00d4023c00d000a06d41f184f8806b003c00c8001004a0d54174855d00e50096007801905d2000401a80250006061c0238650806b001437183e301d10096007801905d200042ae8007003d00660078001004a090c00c835500fa00d40024083812602f203ec00106aa00040078025100a01ce00b84b2804b061c3d040198002) (q (ReplayFast.packedGroup 6 0x16c42c380b70a6a0174042401380ee000c00983b700361e3401380770ef6000c07981a104d60b4c0468499091603bc0678070811b09ac04a40898d3e046c2a14077807e203a039c02700360edc057832e804f045430080270f1a0ee43fa403f8f1a0eec21e8027085e00fa013c01b003b02fc00b401b803601dc00e8073004e00cc2f54027803604fc00e835d00220bdc056804d0e99007600d808d003604fc21e8355082e036200dc073076e009c0368457096e03ac04e801b01be01f408e86030816003c2ed8089003a10640584089801e176c06a841901110476013806d076e01cc22b809d096e037c03e801b01d6102c00785db0f1a0ee436f40df81be0456091878c81bf006c039802708ae152c34887f2803701cc013801b004b115c34884f28037009c03683b700e6115c04e84b700fa006c1aa802501a70f9c2be402586aa2084039802701a6009206ec4190a71034e22b8417083205fc2ad40d18bce10642b0402580e6009c1db8457013a12dc036807d1026115c00dc00f0035007603983b7096e0b4403680ed023a0374112801d0c02177c2e785bd04fe0a9c24b849b04621a7c148836d01a100761dc801d0bc200942e840b186ba0d8c044c5f50bee0ee42fc4027804e005c0198072804f184430b812106aa03641ae85b30aaa0efc1de80ed0bca145c275850b0672034c11284170b8e08cc28185d904d6106437c806f0a6e1334246848b0d3e126406f802680ef0eec3c6402784f20b4c044802680e71e34039835500ee01b405883bb101d02c603680d90822183a03bc07306aa1d540398355016201dc082c553012f10442a44077802201dc2fe84170b8a01341b3407780ee052c208852a80ef004400b804d850e0134082407381620ce409f81150f1a04740088121000601b406e81230c02152c2ef83850556047c03b8097002e01cc296412387721022039c28700e60412090c1bf0c1104762d483b90b5502c63c6840906ba02c208ac6070c2a0ee430740e786aa0c4a048c1ad06c60a140f281e3041e0452042c22501cd016e048805a803f10ac042801f0aa50216042801f826e007a08dc351090100961538024822f0d7c3174115881e1c5a019c46300650446124810f819a0152075c45708a1019e128806681cf09bc0734087815603aa004c009010d02de2f185f105a6175a04ac2d3044a19d417e82ab00b9022e04a808b009d02863108133082a155a04bc4150ac901e62e783430a8500f601e801680bb17c405b8534807b1384392803d10260a1c02e801100f21c9401e8813050e017404b80a081e716942d185210ae60266155806b84de01aa033c3d30c36095433780670a4101b631484f2807b00f41cb80990ebe03cc03680cd061e0ebc3ff80e481e70f7c1ee8373063a06240ae4099861a043c3c8803d072e0e3404c84270c5a108c18880f308be0154147811503c2066c0e484f70221045609082110223102c3e6410f8e4a1c440398016808b0b643d9403d807a0e5c3af804500db005c02ac239021d011607a80cd0c761ffc02a403d802e1c941ca838d008a0e0401e811108d601b4039844b0fea08cc19e813d098e0f0434f83f108ed044603082c305060286127830b084d01d615c87cf0c4500be026802e80df004403a82870d2a028411c823300dd043e11b871c821710e416582a8820b017c3974103900610440eb40838af6020c2bb40ff8d7215f2076c235002d039e17e84c10d0903563da83d507561d42065c11701c902ce1af822a815f096c213409b87ba026a055c01709e60a1c2308424813b1144057844e810b15341c4854880ef11d4028406b85a61a5a023c6750962040200bc017013900b628a802d00d2011a00bc0170b39019603b84f4802f005c1bb841b0a720ddc20d80170da9016e03580b280b3115c3784041837203fa012c2d305f1005e3ef8105001e010402c80ab06720d54032800100221a44140846308ae005c065870700b60214012405b80b61c0a065c395007a059c390880f019607e438280cd01e5032e1bc837d076e039c06a84c3098e08bc34f861f02a611f2055c04100b202ac0794059839e010200bc10507de0ddc225861f101e04fc00b82a700b102ae006851280cb1df40798040802f10f401e810507de0ddc09f810d098a131c26484a50d3e127430f8477002e1a24032868b01ad019608283770a96151429f82d50c9101662c885a301561512020c059087a003c01e8103020a0fbc1bb806500020cf428184c50992122c24e804106c61b6c23780ed08ee1a2415387a28083040c02c843d020a0fbc007803d067a131c34f84c5094a122c000850309e6032c388804101da04fc08283ef089611dc00b86d301b5032e130842680cb13cc02c843d0206003c0828355016a18b436d8041019606e408580650a05042e1c584c5098e122c34f82530b9616842e885430776040207fc3b70d1d016607f8355020604141bb810b08ae17cc1ad87110c5a16cc2aa805900ca1792085c6b101ff040c007810507de03fc048880f01d6006c3c484b7015e01f2084c4630845040e2318047020605d431e41058f1a16743ef809d08c20f3204ec377081a02ea048c091072a145431a84cf013a0092081c43708720eac170410186a21ce2075c45708a611440de821f00f902ce1ca8635086a027401781070166) (ReplayFast.packedGroup 6 0x2401d807b046e1d6c02c81e7052a124c118848b092e00a41308285050e091c20f81b502561dbc199806700a60082014c00700aa0ae411a875b0c76023c004803b026201a401c800d049e049421380c706520392011c00700aa0ae411a863b011e002404f806900b60a0c0198305002a1d7c10181f70eb5005615c863b011e01ba006c007075e0152003c055000e056c11a823700e200ac01f80a700e603dc0468799094e0144014400782fa08d4003805501ea013c1198069001a01143ad8773100203e40fc81f7076e1f3c18e86e30146044c40780830156140c3c683ed088e039c263869f0baa005419680230dd215640808538801b01540278479046603d40068007046a1434138803700c61b8c1ee808d094e00a601480350079018e2268025101e11a42618065016d00de02a804f08f2001c138808b022608d403480f5001a01b43cc81f301ee01d403980fb01061124014803700c501a607a80690159014622b8078800f08d4286800f089a05f402a8233000e013c0b3875f02d601441db87cf00e6028c0c4880f0882130c25d8231010202b43ad805903ce07dc041802505220aac1b8408385060c12040c44d07020e4c1cb8209040610b4208848f09de02f4182407381361cda037c2710101005606381ff014a0052032c23105560014148405b8c760ae4054808f001101663af81af021e0c62020c6090006177a01bc4e106ae0334283400189e614ec0008095003a01bc04e8184800303fc2ba84130b0e1c442b9805908ae16240008355041a15dc0768413009215ec13985870156160c2bc8037008219d2000c5890aea104c2c380ab0b0601242bd857f000200dc06b864880b31c442b985750826161c0558049084a108c358805b05020ce42bf8013010611c42bb40478bd21c4404a80010b5216f42ef827308260a9c16a8607001e02ac2cb8603044a019200dc60300da17a400185df010a16f420982a70c0e115c039801b064214b402c854b0b52011c07840858fea02540a0408181ea18ec089804480fb01b4407826104fa1da42da406181c603940658119075d012e0f3875a805b17a42f68547068617ac009802c809302e422640418932125424586390d8601043a5403586aa0f5c024868f0d421b240cc83790f820382017c5e9005e173a018c00500fd00be16b82d3101e000c2864025805e203c01282d70e6100be01280030a1a0b4c398402d870a17a42f68547018a205a012c5ef0105004600b8283087a004c05a86450205001600284f2800f03d402a4005802e001c28080050022025405040118eaa005c14384250022123c233828d0111004600b8755017e0a1c02f823507de0da4391812b09ca041c008824f101a0214040841104b9004605f81a903ba00ba002c50109e600d400280070096005c04e802d01110016280800508ae00440bf80168023001c28080050022009401a80b9010e01f4007840a80230044002c501006a02e40038017000a13cc04e8088800b140401a80b9101e03b40558007000a00c406882d5033e131c34f80bb085602ac049801300c102e60198016813b0a1405580b90f8901860308383055d00d606186fc804b01b40438457015600d43c4809c802300942804007829a001c0088504800f00440038355009502ee2b384190bed00462798011002e053414380ba80230044280409580be1f2402a4011800e005c1aa835d002201bc0604011884a001c00b835d0022118c04a40c188da0d9a02ec48f002e08cc3f3823508da017205ec01704f61f9c1438283050a11b406f40b78be210542b040938ad2106405b409181ba152203ec0d30a361064214406183160fcc20c84e68063157c20c85dc800f005c0608500800b053405d8007000a030c018403580fa0c7412284528063005c0028339006a02ac00380310f22024409a80da8063005c19c80be800f001419c814d002e001c15880ab017a0d22003c005012605342fd81e7002e1544003834d0c2616bc067872100620f540a5853300be04b406480548063001400b81e7029a024c00386130bf615441a685af019e1c8419f8605067210ec00b83a70c860184096876f00620cc2067c2c9074a06a411440938672109c00b80ab050a0d22002c09305b61d5419c8017084e0a140a280050691024e04980cf069e005c279810f002e03641a740998a5a177c04c857e812703a4049801681b714e42ac83510ad1033e19c80db0c0e03ac2a983450b62033c31040eb8bfa0cfc2a940db829a186400b80db0bfa03a414285b1069a154a074c339084d036e0a680db0c31037e128805c81b7005c074877881b3017c09540cf802e03360d6801700aa033418b40c38222005a05bc5f9015617f205ac35f01f902c603784f2815f1ba429c40858186021402240ad8eb607ec0224095809a13ca046c37f042e03da044c011009902160fd837c805b118c016407980f21d8408540798d5610d2022c00d007d002e21f8441008a002a03bc6cb0b6901ce0d3805a80e3029c004405180aa03d4239804e807f0dec1be821903e5009e03c80da803b02d40374013802601b403b401b802601b401f861d00360422009c4f3004e02d400d878d00e601dc3bd8003002617442d085cb0bae014c1c28225003a149402880890935004e00d801d0f1a01dc001807300361dec009805d8be2))) (q (q (ReplayFast.packedGroup 4 0x940108007000200b4155806b0f1a015c00a853f0e221462008c00d004a001c00085f70bce17e403284a306361522004c001001e115c06a8820800b0024014800103060044262848b000a0064003801f012a13ca00cc007003e104c0008183087a003401080190b6e16fc2de8077070a1704015859f0b8601f408b402b800e008424f8019001a1444388827700850046209843d00420034003810d088213f419181d7016a0092002c42b0002060c0108007082a00140158139002100ae21e879700fe159a008c0170002060c21e8021000e00ac018801103ae0f0c023852c805717dc04a852e80130024226402982660002005c00b0091008e007844c804300040108132801b08cc0064021801a007600e84f2802b04dc0004007800e0036004844d0017104c0ed80008013003c37e4007800e00341db8233046a143402a863b0572023c03d80230012014413a880f09c61d6c00581e70e12130a004c00700aa08d400a80230466009411a850d000e015415c863b011e002404f807b02ce016c00683b70ebe0084229880f087e130c25d82310102012c14a4021800e015431d875f004608d415c8069011e003401083930e4a081c23583d70052093c0928061018d00a6142828700b9008600380550c7605a40118233004a08d428682b9011e) (ReplayFast.packedGroup 3 0xc002800106760c240078090800b000c0068021000e18040028013002200bc2f4800900820fe420c84af0aca019401140098042000c0038601000a180c00480008023000c00380210c020014301800100da203c004c183063e152a002c021000602ac3f44003801a0084002880f000601b400b80090bea173c2f4801b016602ac14380990899002600b8005101e01b4001850d001a002405587c3089a009400885cd0bce169c03284890365004600480050ae2203a004c017000a203c03680030a1a003401080070026002422680250022172c2e980650946009a008c005101e000c286806d002e00242268011001a)) (q (ReplayFast.packedGroup 2 0x1614000c6fd09e600140018711002e027400040038162005a000c05f050e02fc001804d00020774391812b0f52093a002c01d002d000e0058003002a02c405740038092138400a809680030004055844d0822000a000c00700060c2400081d9001e10641924001800e004c3c6800500060c24000833b020a) (ReplayFast.packedGroup 0 0x14d000604dc00085508007)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1876667 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u70 Z1946 70),Z2907,Z4153⟩,⟨Z622,Z2259,Z3654,Z622⟩,⟨(R u70 Z1093 70),Z2471,Z3968,(R u70 Z1093 70)⟩,⟨(R u32 Z1538 32),Z2753,(R Z4072 u91 91),(R u32 Z1538 32)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2005,(R (R Z3099 u122 122) u123 123),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z717 71),(R u105 Z2320 105),Z3784,(R u71 Z717 71)⟩,⟨(R (R Z1210 u84 84) u96 96),(R (R Z2618 u49 49) u59 59),Z4020,(R (R Z1210 u84 84) u96 96)⟩,⟨Z1707,Z2791,Z4103,Z1707⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 (R u105 Z2107 105) 121),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u65 Z821 65),Z2365,Z3881,(R u65 Z821 65)⟩,⟨(R u32 (R u28 Z1386 28) 32),Z2653,(R Z4037 u84 84),(R u32 (R u28 Z1386 28) 32)⟩,⟨Z1775,Z2811,Z4119,Z1775⟩⟩,⟨⟨Z466,Z2223,Z3301,Z466⟩,⟨(R (R Z945 u84 84) u91 91),Z2414,Z3928,(R (R Z945 u84 84) u91 91)⟩,⟨(R Z1478 u125 125),Z2685,Z4055,(R Z1478 u125 125)⟩,⟨Z1848,Z2849,Z4135,Z1848⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1951 70),(R u58 (R u57 Z2947 57) 58),Z4157⟩,⟨(R u6 Z648 6),Z2266,Z3718,(R u6 Z648 6)⟩,⟨(R u70 Z1102 70),Z2541,Z3976,(R u70 Z1102 70)⟩,⟨Z1576,Z2758,(R Z4076 u91 91),Z1576⟩⟩,⟨⟨(R u70 Z277 70),Z2049,(R (R Z3104 u92 92) u122 122),(R u70 Z277 70)⟩,⟨(R u71 Z727 71),Z2331,Z3791,(R u71 Z727 71)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z2627,Z4024,(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,⟨Z1730,Z2796,Z4107,Z1730⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u105 Z2150 105),Z3246,(R u71 (R u70 Z344 70) 71)⟩,⟨Z876,Z2372,Z3885,Z876⟩,⟨(R u28 Z1390 28),Z2659,(R Z4041 u84 84),(R u28 Z1390 28)⟩,⟨Z1794,Z2835,Z4123,Z1794⟩⟩,⟨⟨Z490,Z2227,(R Z3313 u96 96),Z490⟩,⟨Z1035,Z2422,Z3936,Z1035⟩,⟨Z1512,(R Z2696 u84 84),Z4059,Z1512⟩,⟨Z1880,Z2855,Z4141,Z1880⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u71 Z1993 71),(R u58 (R u57 Z2951 57) 58),Z4161⟩,⟨(R u70 Z668 70),(R (R Z2297 u41 41) u61 61),Z3735,(R u70 Z668 70)⟩,⟨(R u71 Z1148 71),Z2586,(R Z3982 u84 84),(R u71 Z1148 71)⟩,⟨(R (R Z1585 u91 91) u96 96),Z2782,Z4081,(R (R Z1585 u91 91) u96 96)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2062,Z3199,(R u7 (R Z298 u5 5) 7)⟩,⟨Z735,Z2356,Z3829,Z735⟩,⟨(R u28 Z1330 28),(R (R Z2642 u113 113) u123 123),Z4028,(R u28 Z1330 28)⟩,⟨Z1741,Z2802,Z4111,Z1741⟩⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z2170,(R (R Z3259 u123 123) u125 125),(R u105 (R u65 Z403 65) 105)⟩,⟨(R Z892 u84 84),Z2382,Z3908,(R Z892 u84 84)⟩,⟨Z1428,Z2666,(R Z4045 u84 84),Z1428⟩,⟨Z1820,Z2839,Z4127,Z1820⟩⟩,⟨⟨(R Z574 u92 92),Z2232,Z3319,(R Z574 u92 92)⟩,⟨Z1043,Z2430,(R Z3946 u84 84),Z1043⟩,⟨Z1517,Z2729,(R Z4063 u91 91),Z1517⟩,⟨Z1895,(R Z2880 u64 64),Z4145,Z1895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z2000 71),(R u58 (R u57 Z2955 57) 58),Z4165⟩,⟨(R u70 Z676 70),(R u105 Z2309 105),Z3760,(R u70 Z676 70)⟩,⟨(R u71 Z1155 71),(R (R Z2592 u113 113) u122 122),(R Z4015 u84 84),(R u71 Z1155 71)⟩,⟨(R u65 Z1679 65),Z2786,Z4085,(R u65 Z1679 65)⟩⟩,⟨⟨(R u71 Z311 71),(R u121 (R u105 Z2100 105) 121),(R (R Z3207 u122 122) u125 125),(R u71 Z311 71)⟩,⟨Z772,Z2360,Z3868,Z772⟩,⟨(R u32 (R u28 Z1381 28) 32),Z2647,(R Z4032 u84 84),(R u32 (R u28 Z1381 28) 32)⟩,⟨Z1746,Z2807,Z4115,Z1746⟩⟩,⟨⟨Z457,(R Z2195 u59 59),Z3292,Z457⟩,⟨Z907,Z2394,Z3918,Z907⟩,⟨Z1462,Z2678,Z4051,Z1462⟩,⟨Z1837,Z2844,Z4131,Z1837⟩⟩,⟨⟨(R Z579 u92 92),Z2241,Z3373,(R Z579 u92 92)⟩,⟨(R Z1053 u69 69),(R Z2456 u64 64),Z3958,(R Z1053 u69 69)⟩,⟨(R Z1531 u96 96),(R (R Z2747 u113 113) u125 125),(R Z4068 u91 91),(R Z1531 u96 96)⟩,⟨(R u70 Z1938 70),Z2886,Z4149,(R u70 Z1938 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u70 Z1947 70),Z2908,Z4154⟩,⟨Z625,Z2261,Z3658,Z625⟩,⟨(R u70 Z1097 70),Z2482,Z3970,(R u70 Z1097 70)⟩,⟨(R u32 Z1541 32),Z2754,(R Z4073 u91 91),(R u32 Z1541 32)⟩⟩,⟨⟨(R Z188 u84 84),Z2022,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z188 u84 84)⟩,⟨(R u71 Z720 71),(R Z2326 u125 125),Z3786,(R u71 Z720 71)⟩,⟨(R (R Z1214 u84 84) u96 96),(R Z2619 u59 59),Z4021,(R (R Z1214 u84 84) u96 96)⟩,⟨Z1722,Z2792,Z4104,Z1722⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 (R u105 Z2109 105) 121),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u65 Z824 65),Z2368,Z3882,(R u65 Z824 65)⟩,⟨(R u32 (R u28 Z1387 28) 32),Z2654,(R Z4038 u84 84),(R u32 (R u28 Z1387 28) 32)⟩,⟨Z1778,Z2817,Z4120,Z1778⟩⟩,⟨⟨Z469,Z2224,Z3302,Z469⟩,⟨(R (R Z948 u84 84) u91 91),Z2416,Z3930,(R (R Z948 u84 84) u91 91)⟩,⟨(R (R Z1479 u89 89) u125 125),Z2687,Z4056,(R (R Z1479 u89 89) u125 125)⟩,⟨Z1849,Z2850,Z4138,Z1849⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1952,(R u58 (R u57 Z2948 57) 58),Z4158⟩,⟨(R u70 Z661 70),Z2268,Z3719,(R u70 Z661 70)⟩,⟨(R u70 Z1103 70),Z2579,Z3977,(R u70 Z1103 70)⟩,⟨(R (R Z1581 u91 91) u96 96),Z2764,Z4078,(R (R Z1581 u91 91) u96 96)⟩⟩,⟨⟨(R u70 Z278 70),Z2059,Z3158,(R u70 Z278 70)⟩,⟨(R u71 Z729 71),Z2332,Z3806,(R u71 Z729 71)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z2630,Z4025,(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,⟨Z1731,Z2797,Z4108,Z1731⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2154,Z3247,(R u71 (R u70 Z345 70) 71)⟩,⟨Z878,Z2374,Z3904,Z878⟩,⟨(R u32 (R u28 Z1392 28) 32),Z2660,(R Z4042 u84 84),(R u32 (R u28 Z1392 28) 32)⟩,⟨Z1795,Z2836,Z4124,Z1795⟩⟩,⟨⟨Z493,Z2228,(R Z3314 u96 96),Z493⟩,⟨Z1037,Z2424,Z3937,Z1037⟩,⟨Z1513,(R Z2698 u84 84),Z4060,Z1513⟩,⟨Z1884,Z2856,Z4142,Z1884⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1994 71),(R u58 (R u57 Z2952 57) 58),Z4162⟩,⟨(R u70 Z670 70),(R (R Z2299 u41 41) u61 61),Z3737,(R u70 Z670 70)⟩,⟨(R u71 Z1150 71),(R (R Z2588 u113 113) u122 122),Z3984,(R u71 Z1150 71)⟩,⟨(R Z1586 u91 91),Z2783,Z4082,(R Z1586 u91 91)⟩⟩,⟨⟨(R u71 Z308 71),(R u121 (R u105 Z2093 105) 121),Z3200,(R u71 Z308 71)⟩,⟨Z739,Z2357,Z3830,Z739⟩,⟨(R u32 (R u28 Z1376 28) 32),(R (R Z2644 u113 113) u123 123),Z4029,(R u32 (R u28 Z1376 28) 32)⟩,⟨Z1742,Z2803,Z4112,Z1742⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R (R Z2191 u41 41) u59 59),(R (R Z3260 u123 123) u125 125),(R u105 (R u65 Z409 65) 105)⟩,⟨(R Z894 u84 84),Z2383,(R Z3909 u91 91),(R Z894 u84 84)⟩,⟨(R (R Z1450 u25 25) u61 61),Z2674,(R Z4046 u84 84),(R (R Z1450 u25 25) u61 61)⟩,⟨Z1826,Z2840,Z4128,Z1826⟩⟩,⟨⟨Z575,Z2234,Z3320,Z575⟩,⟨Z1045,Z2432,Z3948,Z1045⟩,⟨Z1525,Z2730,(R Z4065 u91 91),Z1525⟩,⟨(R Z1900 u69 69),(R Z2881 u64 64),Z4146,(R Z1900 u69 69)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z2002 71),(R u58 (R u57 Z2956 57) 58),Z4166⟩,⟨(R u70 Z677 70),Z2311,Z3761,(R u70 Z677 70)⟩,⟨(R u71 Z1156 71),Z2594,Z4016,(R u71 Z1156 71)⟩,⟨(R u105 (R u65 Z1681 65) 105),Z2787,Z4086,(R u105 (R u65 Z1681 65) 105)⟩⟩,⟨⟨(R u71 Z312 71),(R u121 (R u105 Z2102 105) 121),(R (R Z3209 u122 122) u125 125),(R u71 Z312 71)⟩,⟨(R Z786 u96 96),Z2361,Z3874,(R Z786 u96 96)⟩,⟨(R u32 (R u28 Z1382 28) 32),Z2648,(R (R Z4033 u84 84) u91 91),(R u32 (R u28 Z1382 28) 32)⟩,⟨Z1754,Z2808,Z4116,Z1754⟩⟩,⟨⟨Z459,(R u105 Z2198 105),Z3293,Z459⟩,⟨Z913,Z2410,Z3920,Z913⟩,⟨Z1468,Z2679,Z4052,Z1468⟩,⟨Z1839,Z2845,Z4132,Z1839⟩⟩,⟨⟨Z580,Z2252,Z3384,Z580⟩,⟨(R u70 Z1086 70),(R Z2458 u64 64),Z3960,(R u70 Z1086 70)⟩,⟨(R Z1533 u96 96),(R (R Z2748 u113 113) u125 125),(R Z4069 u91 91),(R Z1533 u96 96)⟩,⟨(R u70 Z1940 70),Z2887,Z4150,(R u70 Z1940 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u70 Z1949 70),Z2909,Z4155⟩,⟨(R Z627 u69 69),Z2263,Z3707,(R Z627 u69 69)⟩,⟨(R u70 Z1099 70),Z2483,Z3972,(R u70 Z1099 70)⟩,⟨Z1547,Z2755,(R Z4074 u91 91),Z1547⟩⟩,⟨⟨(R Z190 u84 84),Z2028,(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z190 u84 84)⟩,⟨(R u71 Z723 71),Z2329,Z3787,(R u71 Z723 71)⟩,⟨Z1312,(R (R Z2620 u49 49) u59 59),Z4022,Z1312⟩,⟨Z1725,Z2793,Z4105,Z1725⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z2139 u41 41),(R (R Z3236 u59 59) u64 64),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u65 Z830 65),Z2369,Z3883,(R u65 Z830 65)⟩,⟨(R u32 (R u28 Z1388 28) 32),Z2657,(R Z4039 u84 84),(R u32 (R u28 Z1388 28) 32)⟩,⟨Z1784,Z2833,Z4121,Z1784⟩⟩,⟨⟨Z472,Z2225,Z3304,Z472⟩,⟨(R (R Z949 u84 84) u91 91),Z2420,Z3932,(R (R Z949 u84 84) u91 91)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2690,Z4057,(R (R Z1480 u89 89) u125 125)⟩,⟨Z1851,Z2853,Z4139,Z1851⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1988 71),(R u58 (R u57 Z2949 57) 58),Z4159⟩,⟨(R u70 Z664 70),Z2269,Z3721,(R u70 Z664 70)⟩,⟨Z1105,Z2580,Z3978,Z1105⟩,⟨(R (R Z1582 u91 91) u96 96),Z2780,Z4079,(R (R Z1582 u91 91) u96 96)⟩⟩,⟨⟨(R u70 Z279 70),Z2060,(R (R Z3182 u61 61) u64 64),(R u70 Z279 70)⟩,⟨(R u71 Z730 71),Z2335,Z3826,(R u71 Z730 71)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2639,Z4026,(R (R Z1320 u89 89) u122 122)⟩,⟨Z1733,Z2800,Z4109,Z1733⟩⟩,⟨⟨(R u65 Z396 65),Z2161,Z3257,(R u65 Z396 65)⟩,⟨Z880,Z2377,(R Z3905 u84 84),Z880⟩,⟨(R u32 (R u28 Z1393 28) 32),Z2663,(R Z4043 u84 84),(R u32 (R u28 Z1393 28) 32)⟩,⟨Z1796,Z2837,Z4125,Z1796⟩⟩,⟨⟨(R Z524 u91 91),Z2229,(R Z3315 u96 96),(R Z524 u91 91)⟩,⟨Z1039,Z2425,Z3938,Z1039⟩,⟨Z1514,Z2703,Z4061,Z1514⟩,⟨Z1886,Z2857,Z4143,Z1886⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1997 71),(R u58 (R u57 Z2953 57) 58),Z4163⟩,⟨(R u70 Z673 70),(R (R Z2302 u41 41) u61 61),Z3758,(R u70 Z673 70)⟩,⟨(R u71 Z1152 71),(R (R Z2589 u113 113) u122 122),(R Z3986 u91 91),(R u71 Z1152 71)⟩,⟨(R u65 Z1670 65),Z2784,Z4083,(R u65 Z1670 65)⟩⟩,⟨⟨(R u71 Z309 71),(R u121 (R u105 Z2096 105) 121),(R (R Z3205 u122 122) u125 125),(R u71 Z309 71)⟩,⟨Z746,Z2358,Z3831,Z746⟩,⟨(R u28 Z1377 28),(R Z2645 u123 123),Z4030,(R u28 Z1377 28)⟩,⟨Z1743,Z2805,Z4113,Z1743⟩⟩,⟨⟨Z421,(R (R Z2193 u41 41) u59 59),(R (R Z3263 u123 123) u125 125),Z421⟩,⟨(R Z897 u84 84),Z2385,(R Z3910 u91 91),(R Z897 u84 84)⟩,⟨Z1456,Z2675,(R Z4047 u84 84),Z1456⟩,⟨Z1827,Z2841,Z4129,Z1827⟩⟩,⟨⟨(R Z577 u92 92),Z2235,Z3337,(R Z577 u92 92)⟩,⟨Z1048,Z2433,(R Z3950 u91 91),Z1048⟩,⟨Z1526,Z2736,(R Z4066 u91 91),Z1526⟩,⟨(R Z1901 u69 69),(R Z2884 u64 64),Z4147,(R Z1901 u69 69)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z2003 71),Z3052,Z4167⟩,⟨(R u70 Z679 70),(R u105 Z2313 105),Z3762,(R u70 Z679 70)⟩,⟨Z1176,(R (R Z2615 u49 49) u59 59),(R Z4017 u91 91),Z1176⟩,⟨(R u105 (R u65 Z1684 65) 105),Z2788,Z4089,(R u105 (R u65 Z1684 65) 105)⟩⟩,⟨⟨(R u71 Z313 71),(R u121 (R u105 Z2104 105) 121),Z3211,(R u71 Z313 71)⟩,⟨(R Z789 u96 96),Z2362,Z3875,(R Z789 u96 96)⟩,⟨(R u28 Z1383 28),Z2650,(R Z4034 u84 84),(R u28 Z1383 28)⟩,⟨Z1760,Z2809,Z4117,Z1760⟩⟩,⟨⟨Z460,Z2201,Z3295,Z460⟩,⟨Z916,Z2411,Z3924,Z916⟩,⟨(R (R Z1476 u89 89) u125 125),Z2681,Z4053,(R (R Z1476 u89 89) u125 125)⟩,⟨Z1841,Z2846,Z4133,Z1841⟩⟩,⟨⟨Z610,Z2255,Z3591,Z610⟩,⟨(R u70 Z1089 70),(R Z2460 u64 64),Z3964,(R u70 Z1089 70)⟩,⟨Z1534,(R (R Z2751 u113 113) u125 125),(R Z4070 u91 91),Z1534⟩,⟨(R u70 Z1941 70),Z2897,Z4151,(R u70 Z1941 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u70 Z1950 70),Z2910,Z4156⟩,⟨(R Z628 u69 69),Z2265,Z3716,(R Z628 u69 69)⟩,⟨(R u70 Z1100 70),Z2485,Z3974,(R u70 Z1100 70)⟩,⟨Z1575,Z2757,(R Z4075 u91 91),Z1575⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z2045,(R (R (R Z3102 u92 92) u122 122) u123 123),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z726 71),Z2330,Z3789,(R u71 Z726 71)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z2626,Z4023,(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,⟨Z1727,Z2794,Z4106,Z1727⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u105 Z2147 105),(R (R Z3237 u59 59) u61 61),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z840 u89 89) u113 113),Z2371,Z3884,(R (R Z840 u89 89) u113 113)⟩,⟨(R u28 Z1389 28),Z2658,(R Z4040 u84 84),(R u28 Z1389 28)⟩,⟨Z1786,Z2834,Z4122,Z1786⟩⟩,⟨⟨Z484,Z2226,Z3307,Z484⟩,⟨Z1004,Z2421,Z3934,Z1004⟩,⟨Z1481,(R Z2695 u84 84),Z4058,Z1481⟩,⟨Z1852,Z2854,Z4140,Z1852⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1991 71),(R u58 (R u57 Z2950 57) 58),Z4160⟩,⟨(R u70 Z667 70),Z2271,Z3722,(R u70 Z667 70)⟩,⟨(R u71 Z1144 71),Z2583,Z3980,(R u71 Z1144 71)⟩,⟨(R (R Z1583 u91 91) u96 96),Z2781,Z4080,(R (R Z1583 u91 91) u96 96)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2061,Z3198,(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z732 71),Z2341,Z3827,(R u71 Z732 71)⟩,⟨(R (R Z1321 u92 92) u122 122),(R (R Z2641 u113 113) u123 123),Z4027,(R (R Z1321 u92 92) u122 122)⟩,⟨Z1736,Z2801,Z4110,Z1736⟩⟩,⟨⟨(R u65 Z399 65),(R Z2169 u122 122),(R (R Z3258 u123 123) u125 125),(R u65 Z399 65)⟩,⟨Z889,Z2381,(R Z3906 u84 84),Z889⟩,⟨(R u32 (R u28 Z1394 28) 32),Z2665,(R Z4044 u84 84),(R u32 (R u28 Z1394 28) 32)⟩,⟨Z1798,Z2838,Z4126,Z1798⟩⟩,⟨⟨(R Z526 u91 91),Z2230,(R Z3316 u96 96),(R Z526 u91 91)⟩,⟨Z1041,Z2427,Z3944,Z1041⟩,⟨Z1516,(R (R Z2721 u49 49) u61 61),Z4062,Z1516⟩,⟨Z1892,Z2859,Z4144,Z1892⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u71 Z1999 71),(R u58 (R u57 Z2954 57) 58),Z4164⟩,⟨(R u70 Z674 70),(R u105 Z2307 105),Z3759,(R u70 Z674 70)⟩,⟨(R u71 Z1153 71),(R (R Z2591 u113 113) u122 122),Z4013,(R u71 Z1153 71)⟩,⟨(R u65 Z1673 65),Z2785,Z4084,(R u65 Z1673 65)⟩⟩,⟨⟨(R u71 Z310 71),(R u121 (R u105 Z2098 105) 121),(R (R Z3206 u122 122) u125 125),(R u71 Z310 71)⟩,⟨(R u32 Z758 32),Z2359,Z3861,(R u32 Z758 32)⟩,⟨(R u32 (R u28 Z1380 28) 32),(R (R Z2646 u113 113) u123 123),Z4031,(R u32 (R u28 Z1380 28) 32)⟩,⟨Z1744,Z2806,Z4114,Z1744⟩⟩,⟨⟨Z450,(R (R Z2194 u41 41) u59 59),Z3291,Z450⟩,⟨Z898,Z2388,Z3916,Z898⟩,⟨Z1457,Z2676,(R Z4048 u91 91),Z1457⟩,⟨Z1828,Z2843,Z4130,Z1828⟩⟩,⟨⟨(R Z578 u92 92),Z2236,Z3341,(R Z578 u92 92)⟩,⟨(R Z1051 u69 69),Z2435,Z3956,(R Z1051 u69 69)⟩,⟨(R Z1528 u96 96),Z2742,(R Z4067 u91 91),(R Z1528 u96 96)⟩,⟨(R u70 Z1935 70),(R Z2885 u64 64),Z4148,(R u70 Z1935 70)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z2004 71),Z3095,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z714 71),(R u105 Z2315 105),Z3763,(R u71 Z714 71)⟩,⟨(R u32 Z1181 32),(R (R Z2616 u49 49) u59 59),Z4018,(R u32 Z1181 32)⟩,⟨Z1693,Z2790,Z4102,Z1693⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 (R u105 Z2106 105) 121),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z791 u96 96),Z2363,Z3880,(R Z791 u96 96)⟩,⟨(R u28 Z1384 28),Z2651,(R Z4036 u84 84),(R u28 Z1384 28)⟩,⟨Z1763,Z2810,Z4118,Z1763⟩⟩,⟨⟨Z463,(R Z2221 u123 123),Z3296,Z463⟩,⟨Z937,Z2412,Z3926,Z937⟩,⟨(R (R Z1477 u89 89) u125 125),Z2684,Z4054,(R (R Z1477 u89 89) u125 125)⟩,⟨Z1846,Z2847,Z4134,Z1846⟩⟩,⟨⟨Z616,Z2257,Z3652,Z616⟩,⟨(R u70 Z1091 70),(R Z2461 u64 64),Z3966,(R u70 Z1091 70)⟩,⟨(R u32 Z1535 32),(R (R Z2752 u113 113) u125 125),(R Z4071 u91 91),(R u32 Z1535 32)⟩,⟨(R u70 Z1944 70),Z2906,Z4152,(R u70 Z1944 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1876667 ok1876667)
