import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1835470 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (lf 132503030849705) (lf 16040714439) (lf 139104396091597)) (node (node (lf 31338296188951) (lf 128655746220096) (lf 31338296188951) (lf 31338296188951)) (lf 94905178124558541550665754) (lf 48934106505241) (lf 974899)) (node (lf 14966595743) (lf 12819325103) (lf 69825498701903) (lf 3383707)) (node (lf 89464347826477860678565896) (lf 99135754527527676485877828) (lf 61029808136231) (lf 3522881))) (node (node (node (lf 1679533) (lf 119856968712216) (lf 1679533) (lf 1679533)) (lf 1466515) (lf 132506252353743) (lf 69826438324303)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 15101272217) (lf 1769656)) (node (lf 106113677910173) (lf 106115691421873) (lf 140202833862815) (lf 3277077)) (node (lf 129205167038635) (lf 50032947060803) (lf 1071984270166769830) (lf 3424599))) (node (node (node (lf 10403094675) (lf 128654135607336) (lf 10403094675) (lf 10403094675)) (lf 12416606359) (lf 14698602707) (lf 140203773485231)) (node (node (lf 981886983818403986) (lf 1884262) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399665325) (lf 999920078253867162) (lf 14020088513050675347516)) (node (lf 15235113123) (lf 15235326147) (lf 53332690051153) (lf 3227941)) (node (lf 15906218155) (lf 5436448843) (lf 15638012073) (lf 3539297))) (node (node (node (lf 810733705035423890) (lf 109963645616186) (lf 810733705035423890) (lf 810733705035423890)) (lf 12953526453) (lf 103367511432038939215151126) (lf 132507192107241)) (node (lf 14832345237) (lf 9298023808193998979228) (lf 16980353243) (lf 140203773386943)) (node (lf 56628003266595) (lf 56630687883331) (lf 1013430876934635680) (lf 3424565)) (node (lf 16040468655) (lf 1695823) (lf 1071985919098699946) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 864788446912544936) (lf 53331750412361) (lf 1080994218401956012)) (node (node (lf 84628054144109948558278664) (lf 117661166649416) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 103916399648939) (lf 1777879) (lf 111830139851395718072385586)) (node (lf 12819095703) (lf 140200551866527) (lf 52232909938719) (lf 3244301)) (node (lf 8560118005452542083208) (lf 99135754527527676485861384) (lf 108203214755541699262988326) (lf 3375433))) (node (node (node (lf 647215) (lf 128653061865496) (lf 647215) (lf 647215)) (lf 64325524299813) (lf 1080987069898670284) (lf 140203907735787)) (node (node (lf 50031738707987) (lf 1785946) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860085) (lf 52233044189211) (lf 8523849851)) (node (lf 1335331) (lf 869299194305118384) (lf 140202699612367) (lf 3408153)) (node (lf 129205167022243) (lf 58829979639883) (lf 62129454243881) (lf 3359067))) (node (node (node (lf 14161240211) (lf 105565196386356) (lf 14161240211) (lf 14161240211)) (lf 12013854871) (lf 14698569875) (lf 9372026984762365821102)) (node (node (lf 6241361947) (lf 2080894) (lf 6241361947) (lf 6241361947)) (lf 139100906021021) (lf 1810525) (lf 16980476124)) (node (lf 29140078370853) (lf 15235375299) (lf 12986944728738600517664) (lf 3309863)) (node (lf 12684992677) (lf 7315497029) (lf 59930564976683) (lf 3424615))) (node (node (node (lf 1252017190694215698) (lf 1523770) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1581241) (lf 119311441748119) (lf 1085498367919587504)) (node (lf 2214846487) (lf 69823350956091) (lf 15101305037) (lf 140203706269886)) (node (lf 15503532199) (lf 127007083520195) (lf 7181459523) (lf 3359035)) (node (lf 12819226791) (lf 5302214727) (lf 62129722712109) (lf 3506545)))) (node (node (node (node (lf 145138219417609) (lf 3506559) (lf 145138219417609) (lf 145138219417609)) (lf 3557187619) (lf 62128917192781) (lf 69826572574827)) (node (node (lf 101715094462613) (lf 128656283091016) (lf 101715094462613) (lf 101715094462613)) (lf 105015911211163) (lf 14564384921) (lf 15168323762)) (node (lf 35736342749209) (lf 1581121) (lf 69825364418591) (lf 3162383)) (node (lf 58827831877675) (lf 128106595147913) (lf 128108608643239) (lf 3490121))) (node (node (node (lf 1695919) (lf 102265856147496) (lf 1695919) (lf 1695919)) (lf 93091568025196665124454420) (lf 5839151171) (lf 132507192058063)) (node (node (lf 102814874558611) (lf 138553095848026) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311925) (lf 104576584825607806998102042) (lf 8523833451)) (node (lf 11208532131) (lf 869298094524989600) (lf 9371954918371161194702) (lf 3162395)) (node (lf 3020251173) (lf 129206509478091) (lf 16175145191) (lf 3277149))) (node (node (node (lf 29139004497941) (lf 123157382692916) (lf 29139004497941) (lf 29139004497941)) (lf 101167016493206) (lf 14832672917) (lf 62129856946225)) (node (node (lf 10805813403) (lf 139653412798566) (lf 10805813403) (lf 10805813403)) (lf 139101174472877) (lf 68725718605901) (lf 139104060407996)) (node (lf 99517413531813) (lf 13758931139) (lf 123710025212121) (lf 3506473)) (node (lf 1433647) (lf 15906480331) (lf 131407411962059) (lf 3309929))) (node (node (node (lf 10671546515) (lf 138550948364346) (lf 10671546515) (lf 10671546515)) (lf 101716973658265) (lf 999917878962176198) (lf 1085497268139327664)) (node (lf 6375596059) (lf 11732417495893935505438) (lf 16980353181) (lf 3195139)) (node (lf 15503581351) (lf 118211393151171) (lf 15504007363) (lf 3522875)) (node (lf 35737416622121) (lf 100949364644900102929465414) (lf 68727060930605) (lf 3252619)))) (node (node (node (node (lf 13423149193) (lf 102264782405656) (lf 13423149193) (lf 13423149193)) (lf 12148170915) (lf 12396716473473078771788) (lf 69826572574799)) (node (node (lf 7969822190145161576596) (lf 119861129461846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846779546229620890) (lf 1777865) (lf 7986798679)) (node (lf 53328528777241) (lf 11806208975238779568160) (lf 123710025162959) (lf 3293455)) (node (lf 102816082665643) (lf 8560262138234951729288) (lf 131407143297191) (lf 3211601))) (node (node (node (lf 5570207763) (lf 119858042454056) (lf 5570207763) (lf 5570207763)) (lf 846777897163571348) (lf 1761491) (lf 140203773485287)) (node (node (lf 120409073901723) (lf 128657893703776) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187765) (lf 121510733439179) (lf 8255266875)) (node (lf 11476983971) (lf 5570617411) (lf 9371954918370892693662) (lf 3408159)) (node (lf 7315365933) (lf 129207314768067) (lf 15638257833) (lf 3440993))) (node (node (node (lf 12147925139) (lf 131953475846196) (lf 12147925139) (lf 12147925139)) (lf 35737953542185) (lf 120960373522580) (lf 13577312605488510992432)) (node (node (lf 10805813397) (lf 138554572243056) (lf 10805813397) (lf 10805813397)) (lf 7084401006900703232156) (lf 12839366271999406604316) (lf 14093884496544902529086)) (node (lf 98967590600869) (lf 47833655337027) (lf 8302034753247350751392) (lf 3309867)) (node (lf 7449468971) (lf 14832738501) (lf 1071986469458690250) (lf 3309933))) (node (node (node (lf 1253401) (lf 119859653066816) (lf 1253401) (lf 1253401)) (lf 12953526425) (lf 999917328870719638) (lf 958547)) (node (lf 86441664369572614550798358) (lf 12953575583) (lf 69825498701915) (lf 3449251)) (node (lf 57727112224777) (lf 963883583378350274) (lf 1053968771877191842) (lf 3408193)) (node (lf 62125695672361) (lf 13893198023) (lf 132507057873101) (lf 3375485))))) (node (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (lf 132504104607919) (lf 16040845519) (lf 139104396091565)) (node (node (lf 18143619751945) (lf 131954281152576) (lf 18143619751945) (lf 18143619751945)) (lf 94905178115550791936065562) (lf 53332287234073) (lf 1007699)) (node (lf 10671579287) (lf 12819325087) (lf 69825498701855) (lf 3227913)) (node (lf 128104984289445) (lf 99135164195684672269221896) (lf 108203214782563847118798918) (lf 3547567))) (node (node (node (lf 13691617436) (lf 123155503644696) (lf 13691617436) (lf 13691617436)) (lf 12550824099) (lf 132506252353741) (lf 69826438324271)) (node (node (lf 50029725442067) (lf 138552827412566) (lf 50029725442067) (lf 50029725442067)) (lf 68723839311931) (lf 14564270233) (lf 15571026104)) (node (lf 864779649745649816) (lf 106115691421857) (lf 122610245099727) (lf 3162391)) (node (lf 102816082649251) (lf 58829040083011) (lf 1071983720075411622) (lf 3473751))) (node (node (node (lf 12013707411) (lf 131952670539816) (lf 12013707411) (lf 12013707411)) (lf 12819308711) (lf 14430134467) (lf 140203773452495)) (node (node (lf 2214830107) (lf 1917034) (lf 2214830107) (lf 2214830107)) (lf 103916399665309) (lf 999920078253801626) (lf 14020088513050675216444)) (node (lf 8338730055520019054755) (lf 13624729795) (lf 53332690051105) (lf 3309861)) (node (lf 11879686309) (lf 7315497035) (lf 1080992019110232232) (lf 3195235))) (node (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (lf 12416622745) (lf 103367511405016791359471638) (lf 132507192074449)) (node (lf 14832607389) (lf 1564735) (lf 14832853149) (lf 17114710238)) (node (lf 1324114368627269666) (lf 56630687948871) (lf 1859683) (lf 3473717)) (node (lf 11745452199) (lf 5436465227) (lf 1941613) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 1080961229026328744) (lf 62128917192783) (lf 1135039063399170220)) (node (node (lf 84628054252200188107210772) (lf 119860189937736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103916399648923) (lf 14564384921) (lf 1859795)) (node (lf 14966579351) (lf 17114325167) (lf 69825364451407) (lf 3260685)) (node (lf 8560118009301034123400) (lf 128106595147973) (lf 108203214782563847118569510) (lf 3408201))) (node (node (node (lf 148439304618014) (lf 131951596797976) (lf 148439304618014) (lf 148439304618014)) (lf 93089501971846011145191444) (lf 1080987069898653896) (lf 132507192090831)) (node (node (lf 10404224882845128286226) (lf 126458467762266) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860077) (lf 104576584825608357357961290) (lf 8389615723)) (node (lf 2617548835) (lf 869299194305118368) (lf 140202699612319) (lf 3424537)) (node (lf 837765199746654370) (lf 58829979607107) (lf 57731273269289) (lf 3391835))) (node (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819161239) (lf 14832836805) (lf 9372026984762097385646)) (node (node (lf 2214830101) (lf 128658296356966) (lf 2214830101) (lf 2214830101)) (lf 106115557138605) (lf 53332555817037) (lf 16980476092)) (node (lf 1315075283132653602) (lf 1613893) (lf 12986944728738600452128) (lf 3408169)) (node (lf 15906218149) (lf 7315628109) (lf 109412288176133265261609034) (lf 3457383))) (node (node (node (lf 1252047977422446610) (lf 126456320278586) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 1515689) (lf 122610110881943) (lf 8892402629997261095088)) (node (lf 6375612447) (lf 69823350956063) (lf 16980386013) (lf 140203706269886)) (node (lf 11745419427) (lf 118211393167559) (lf 7181459491) (lf 3391803)) (node (lf 16040452263) (lf 7449731147) (lf 68726792478797) (lf 3359091)))) (node (node (node (node (lf 145140366901257) (lf 3539327) (lf 145140366901257) (lf 145140366901257)) (lf 3557187603) (lf 62128917192777) (lf 62129856929871)) (node (node (lf 119307280507029) (lf 131954818023496) (lf 119307280507029) (lf 119307280507029)) (lf 855787295844221098) (lf 15101272265) (lf 8389566517)) (node (lf 53328528793625) (lf 35738356162593) (lf 123710025195735) (lf 3211535)) (node (lf 58827831861283) (lf 128107132035269) (lf 131407277777095) (lf 3162443))) (node (node (node (lf 13825851550) (lf 105564391079976) (lf 13825851550) (lf 13825851550)) (lf 93091568025198314593222676) (lf 5839151123) (lf 132507192058031)) (node (node (lf 120409073885339) (lf 139652607492186) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311901) (lf 122610379350227) (lf 8523833435)) (node (lf 11476967587) (lf 4765294659) (lf 8265145767599913156766) (lf 3195163)) (node (lf 7315234859) (lf 129207314784459) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 1243008891927830546) (lf 1474612) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 104465954029718) (lf 120960776290500) (lf 62129722695761)) (node (node (lf 10537361557) (lf 131957099724906) (lf 10537361557) (lf 10537361557)) (lf 139101174472861) (lf 68725718605853) (lf 2089087)) (node (lf 94569275629730) (lf 13758963909) (lf 123710025179345) (lf 3522857)) (node (lf 3288719399) (lf 14027432133) (lf 131407411962027) (lf 3359083))) (node (node (node (lf 14429642899) (lf 139650460008506) (lf 14429642899) (lf 14429642899)) (lf 12416622761) (lf 999917878962176150) (lf 974965)) (node (lf 4228112407) (lf 12953575611) (lf 9298167940976811278492) (lf 3219847)) (node (lf 1035923583082487970) (lf 127007486173379) (lf 15504007331) (lf 3277119)) (node (lf 62125695688745) (lf 14027448519) (lf 13429734148749316948012) (lf 3449251)))) (node (node (node (node (lf 147339658756124) (lf 105563317338136) (lf 147339658756124) (lf 147339658756124)) (lf 12148170899) (lf 132505178595533) (lf 69826572574767)) (node (node (lf 7969822186296669536392) (lf 123159664394326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855786745484361882) (lf 14564270233) (lf 15638143161)) (node (lf 53330676293661) (lf 11806208975238511067168) (lf 140202833862871) (lf 3326223)) (node (lf 129204361732267) (lf 8560262142083443769480) (lf 1071984270166999238) (lf 3342673))) (node (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (lf 828761849185206420) (lf 1794259) (lf 131407411994831)) (node (node (lf 120409073868947) (lf 131956428636256) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187757) (lf 121510733373595) (lf 8255135803)) (node (lf 12013854883) (lf 6644359235) (lf 9371950412022486253726) (lf 3178785)) (node (lf 11879686315) (lf 981897982156300482) (lf 128108608430249) (lf 3473761))) (node (node (node (lf 10537345173) (lf 138550545711156) (lf 10537345173) (lf 10537345173)) (lf 35737953542169) (lf 120960776175764) (lf 13577312605488510795824)) (node (node (lf 12684894365) (lf 139654083887216) (lf 12684894365) (lf 12684894365)) (lf 9298023808194401697964) (lf 15101305051) (lf 14093884496544902398014)) (node (lf 1368103) (lf 47834058006599) (lf 1013431976714764448) (lf 3309873)) (node (lf 7449600047) (lf 15906480325) (lf 1071986469458690218) (lf 3342701))) (node (node (node (lf 18143619768341) (lf 123158187999296) (lf 18143619768341) (lf 18143619768341)) (lf 12416524441) (lf 1777753) (lf 958515)) (node (lf 10805829787) (lf 17114341567) (lf 53332690034719) (lf 3482023)) (node (lf 89462576903014139050622984) (lf 1035941177416278210) (lf 1892455) (lf 3440961)) (node (lf 62126769446953) (lf 14966972619) (lf 132507057873069) (lf 3391869))))) (node (node (node (node (node (lf 141841429446674) (lf 3539325) (lf 141841429446674) (lf 141841429446674)) (lf 132503030833321) (lf 8781650092566125297862) (lf 1135039063399416012)) (node (node (lf 48930482233365) (lf 138551351017536) (lf 48930482233365) (lf 48930482233365)) (lf 105016045559987) (lf 15101272279) (lf 811091)) (node (lf 12819095707) (lf 17114325179) (lf 52232909938767) (lf 3178765)) (node (lf 6789194545579406164104) (lf 99135754527523827993837576) (lf 108203214782563847118798886) (lf 3227973))) (node (node (node (lf 385055) (lf 1245208) (lf 385055) (lf 385055)) (lf 12550824083) (lf 1008921229322191048) (lf 69826438291535)) (node (node (lf 50031738724379) (lf 139652339056726) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504365) (lf 1794139) (lf 15571026104)) (node (lf 1008894837821505688) (lf 106115691389105) (lf 140202699612375) (lf 3277079)) (node (lf 129204361715875) (lf 58829979623499) (lf 1908841) (lf 3490135))) (node (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 12819308695) (lf 14430134419) (lf 140203773452463)) (node (node (lf 1946378261) (lf 1966192) (lf 1946378261) (lf 1946378261)) (lf 139100906021045) (lf 990912328639266970) (lf 14020088513050138345532)) (node (lf 29139809902627) (lf 14161600707) (lf 53332555735073) (lf 3211559)) (node (lf 12685025453) (lf 5436448837) (lf 1925227) (lf 3359079))) (node (node (node (lf 47830433718291) (lf 119859250413626) (lf 47830433718291) (lf 47830433718291)) (lf 1515701) (lf 103367511432038939215052822) (lf 132507057856721)) (node (lf 1302559) (lf 35738356244527) (lf 139103053766861) (lf 17114710206)) (node (lf 11342766243) (lf 12027736550504854511682) (lf 7181492323) (lf 3506485)) (node (lf 12819226795) (lf 6376005711) (lf 68727060930667) (lf 3457393)))) (node (node (node (node (lf 13020446866) (lf 3441023) (lf 13020446866) (lf 13020446866)) (lf 1080969475564880040) (lf 53331750395977) (lf 1957999)) (node (node (lf 84628054252200188107210760) (lf 1638472) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015911276715) (lf 15101272279) (lf 1859763)) (node (lf 14966841503) (lf 17114325151) (lf 69825364451359) (lf 3293453)) (node (lf 8560118009301034107016) (lf 114912455614601) (lf 108203214782563297027211302) (lf 3424585))) (node (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (lf 93091568025198314593337380) (lf 1728595) (lf 132507192090799)) (node (node (lf 10404368998033204142098) (lf 128657491050586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860061) (lf 104576584825608357357961242) (lf 8389615707)) (node (lf 2885984291) (lf 869299194305052832) (lf 140202699579599) (lf 3473689)) (node (lf 1053937981860438178) (lf 12175328513094859710530) (lf 62129453998121) (lf 3440987))) (node (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (lf 104465954128038) (lf 14832836757) (lf 1974385)) (node (node (lf 4093911069) (lf 131956831289446) (lf 4093911069) (lf 4093911069)) (lf 106115557138589) (lf 68725987057755) (lf 16980345020)) (node (lf 99517145063587) (lf 178125984538690) (lf 12986944728738332016672) (lf 3424553)) (node (lf 15906349229) (lf 13758980293) (lf 109412288176133265261609002) (lf 3506535))) (node (node (node (lf 10268893331) (lf 128655343566906) (lf 10268893331) (lf 10268893331)) (lf 1515673) (lf 122609976631495) (lf 1085498367919390896)) (node (lf 2080595991) (lf 69823216705583) (lf 15101304989) (lf 3162371)) (node (lf 127005338427555) (lf 127007486189767) (lf 13060772241828601151522) (lf 3440955)) (node (lf 16040583343) (lf 7449731143) (lf 68726792478765) (lf 3391859)))) (node (node (node (node (lf 11275534473) (lf 92369177608216) (lf 11275534473) (lf 11275534473)) (lf 1482931) (lf 12396644407632502292552) (lf 62129856929839)) (node (node (lf 101715631349909) (lf 138551887888456) (lf 101715631349909) (lf 101715631349909)) (lf 855787295844221082) (lf 1843417) (lf 8523800679)) (node (lf 53330676293663) (lf 96716463925156082222497824) (lf 123710025195727) (lf 3244303)) (node (lf 10994520702001000833058) (lf 128107668906181) (lf 131407277777063) (lf 3195211))) (node (node (node (lf 1204243) (lf 109962437656616) (lf 1204243) (lf 1204243)) (lf 101716973740181) (lf 6107586627) (lf 140203907735759)) (node (node (lf 102815008776339) (lf 1835104) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810925) (lf 122610379350219) (lf 8523833403)) (node (lf 12013838499) (lf 5570601027) (lf 9371954918371161194654) (lf 3244315)) (node (lf 7315267629) (lf 120410416439491) (lf 132506789404841) (lf 3375457))) (node (node (node (lf 10268876947) (lf 126455917625396) (lf 10268876947) (lf 10268876947)) (lf 104465551376534) (lf 120960776290452) (lf 62129722499121)) (node (node (lf 12684861595) (lf 138554169589866) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 68725987057741) (lf 69826438225983)) (node (lf 98967322140834) (lf 112163609419970) (lf 123709890961617) (lf 3162411)) (node (lf 3154468903) (lf 14832771277) (lf 131407411765419) (lf 3391851))) (node (node (node (lf 14429708439) (lf 109964048269376) (lf 14429708439) (lf 14429708439)) (lf 12416622745) (lf 972895731106496662) (lf 1007733)) (node (lf 6375596055) (lf 140200686117051) (lf 1826911) (lf 3227907)) (node (lf 1384489) (lf 127008023044291) (lf 15772442819) (lf 3350935)) (node (lf 62126769446959) (lf 14966989007) (lf 13429788191944845393964) (lf 3187075)))) (node (node (node (node (lf 1417373) (lf 109961363914776) (lf 1417373) (lf 1417373)) (lf 1532083) (lf 123709085573321) (lf 69826438324327)) (node (node (lf 7969822190145161576584) (lf 1753174) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548349) (lf 1777817) (lf 1900760)) (node (lf 53330676293657) (lf 11806208974138999439392) (lf 123710025162911) (lf 3195157)) (node (lf 102815948431523) (lf 8560262142083443753096) (lf 1071984270166999206) (lf 3359063))) (node (node (node (lf 5570256915) (lf 1376296) (lf 5570256915) (lf 5570256915)) (lf 846776247694688404) (lf 1728707) (lf 131407411994799)) (node (node (lf 837756402579759250) (lf 138553498501216) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187741) (lf 122610245001371) (lf 2072701)) (node (lf 15235080355) (lf 13356277955) (lf 1843297) (lf 3211553)) (node (lf 11611234469) (lf 1053955576194228418) (lf 16175145161) (lf 3490145))) (node (node (node (lf 12147957909) (lf 139650057355316) (lf 12147957909) (lf 12147957909)) (lf 31339638497305) (lf 1761367) (lf 13577312605488242360368)) (node (node (lf 14832378013) (lf 139654889193596) (lf 14832378013) (lf 14832378013)) (lf 9298023808194401697948) (lf 139103322218715) (lf 14093884496544365527102)) (node (lf 56627600613411) (lf 56630151028807) (lf 1013431976714698912) (lf 3375413)) (node (lf 11879702695) (lf 15906611405) (lf 1071986469458493610) (lf 3285391))) (node (node (node (lf 13745439023113) (lf 1572928) (lf 13745439023113) (lf 13745439023113)) (lf 1531963) (lf 53332287348809) (lf 1007735)) (node (lf 10805829783) (lf 140200686117039) (lf 53332690001999) (lf 3514795)) (node (lf 89464347826477860678582308) (lf 1035945575462789314) (lf 61029942616163) (lf 3473729)) (node (lf 11216124835161333678124) (lf 16040714443) (lf 139104127639757) (lf 3416479))))) (node (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 132504104607917) (lf 1712209) (lf 1135039063399415980)) (node (node (lf 48929945329673) (lf 139650862661696) (lf 48929945329673) (lf 48929945329673)) (lf 105016045559963) (lf 14564384969) (lf 679987)) (node (lf 14966579355) (lf 140200551866543) (lf 69825364451415) (lf 3195149)) (node (lf 8560118009301034123428) (lf 99135754527527676485877768) (lf 108202919607636519910162470) (lf 3227975))) (node (node (node (lf 647199) (lf 126454038577176) (lf 647199) (lf 647199)) (lf 1482805) (lf 1080978823360118984) (lf 132507192090855)) (node (node (lf 50031738740763) (lf 123159932829786) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504349) (lf 52233044189259) (lf 15571026104)) (node (lf 1008911880453079196) (lf 106115557171361) (lf 122610245099679) (lf 3375385)) (node (lf 129205167055019) (lf 50033081278531) (lf 62129454243913) (lf 3539287))) (node (node (node (lf 12013756563) (lf 102266661453876) (lf 12013756563) (lf 12013756563)) (lf 12416508055) (lf 14698569923) (lf 8855513644349823500462)) (node (node (lf 4093878299) (lf 2064508) (lf 4093878299) (lf 4093878299)) (lf 139100906021037) (lf 999919527894007962) (lf 14020088509751603462204)) (node (lf 29140078338083) (lf 14161633475) (lf 12986944728738600517712) (lf 3227943)) (node (lf 15906250925) (lf 6241787981) (lf 59930565173291) (lf 3408231))) (node (node (node (lf 47830836387863) (lf 123157785346106) (lf 47830836387863) (lf 47830836387863)) (lf 12953526441) (lf 103367511432038389123694614) (lf 1085498367919587536)) (node (lf 2214846491) (lf 35738356244511) (lf 139103053766813) (lf 17114579134)) (node (lf 11745435815) (lf 118210990497987) (lf 6913024067) (lf 3522869)) (node (lf 16040452267) (lf 7449747535) (lf 62129722712141) (lf 3482023)))) (node (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (lf 3959857203) (lf 62127843418185) (lf 62129856929895)) (node (node (lf 84628054252200188107194376) (lf 126457259802696) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015911276699) (lf 14564384969) (lf 1728691)) (node (lf 1318945) (lf 9371810785588751483038) (lf 69825364418639) (lf 3326221)) (node (lf 1400875) (lf 128107668906183) (lf 131407277777123) (lf 3457353))) (node (node (node (lf 1695903) (lf 98967321215016) (lf 1695903) (lf 1695903)) (lf 93091568025198314593337364) (lf 6107619411) (lf 140203907735783)) (node (node (lf 120407194837147) (lf 131956025983066) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977629) (lf 104576584825608357357895706) (lf 8389615675)) (node (lf 2886000675) (lf 869299194036617376) (lf 140202699579551) (lf 3490073)) (node (lf 1417261) (lf 120410416455883) (lf 1621357445551800392) (lf 3490139))) (node (node (node (lf 29138736029715) (lf 119858847760436) (lf 29138736029715) (lf 29138736029715)) (lf 104465954128022) (lf 14564237461) (lf 62129856946281)) (node (node (lf 6241361941) (lf 138553901154406) (lf 6241361941) (lf 6241361941)) (lf 139101174472885) (lf 53332555816989) (lf 139104060407996)) (node (lf 99517413499043) (lf 13490495683) (lf 12986944727638820388896) (lf 3457321)) (node (lf 8707709976289488486564) (lf 14832738507) (lf 130307900334251) (lf 3539303))) (node (node (node (lf 14429659287) (lf 131953878499386) (lf 14429659287) (lf 14429659287)) (lf 12953526453) (lf 122609976533143) (lf 1085498367650955440)) (node (lf 4228112411) (lf 69823216705567) (lf 16980353229) (lf 3187075)) (node (lf 15503515811) (lf 127008023060679) (lf 15772475619) (lf 3506491)) (node (lf 8781505959783715651750) (lf 7449862223) (lf 68727060930637) (lf 3424627)))) (node (node (node (node (lf 13423018121) (lf 98966247473176) (lf 13423018121) (lf 13423018121)) (lf 12550840499) (lf 12396716465226540220488) (lf 69826572574823)) (node (node (lf 7969714099905612644488) (lf 139651399532616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 15101272217) (lf 8523800663)) (node (lf 35736342732825) (lf 11806208975238779568176) (lf 123710025195679) (lf 3260687)) (node (lf 10994736874783114616866) (lf 128106595131529) (lf 128108608413863) (lf 3457359))) (node (node (node (lf 1812111379) (lf 117659019165736) (lf 1812111379) (lf 1812111379)) (lf 846777897163571364) (lf 6107586579) (lf 140203907735727)) (node (node (lf 120407194820755) (lf 126458870415456) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810909) (lf 122610379350171) (lf 8255266907)) (node (lf 15235063971) (lf 5033746499) (lf 9371954918371161129118) (lf 3277083)) (node (lf 7315234853) (lf 129207314800843) (lf 15638257865) (lf 3408225))) (node (node (node (lf 10537312403) (lf 128654940913716) (lf 10537312403) (lf 10537312403)) (lf 1515577) (lf 118761350267028) (lf 13577312605488510992464)) (node (node (lf 14832345243) (lf 139653681234026) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 68725987057693) (lf 14093884496544902529118)) (node (lf 98967590576290) (lf 1630279) (lf 1013431976714764496) (lf 3195179)) (node (lf 4228243499) (lf 15906513101) (lf 129207851638955) (lf 3457387))) (node (node (node (lf 963857191877664914) (lf 117660629778496) (lf 963857191877664914) (lf 963857191877664914)) (lf 12953526441) (lf 999917878962077846) (lf 958563)) (node (lf 6375858207) (lf 12953575599) (lf 53332690034775) (lf 3350935)) (node (lf 22542605918217) (lf 127008023109831) (lf 15772442787) (lf 3375425)) (node (lf 35737416605737) (lf 16040730831) (lf 139104396091627) (lf 3219847)))) (node (node (node (node (lf 1679517) (lf 117657945423896) (lf 1679517) (lf 1679517)) (lf 1466531) (lf 132505178595529) (lf 61030076833839)) (node (node (lf 7969822190145161560200) (lf 126458199326806) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222026805) (lf 15101272265) (lf 1900728)) (node (lf 10625612834976808796184) (lf 106115691421881) (lf 140202833862863) (lf 3227925)) (node (lf 129204227498147) (lf 1663051) (lf 1044962122311188646) (lf 3408215))) (node (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 1728659) (lf 140203773485263)) (node (node (lf 981871590655615122) (lf 139653010145376) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472891) (lf 999920078253867210) (lf 14020088513050675347548)) (node (lf 12013887651) (lf 13624713411) (lf 53332690051161) (lf 3277089)) (node (lf 12684992683) (lf 1053962173398212802) (lf 16175145129) (lf 3514795))) (node (node (node (lf 12147990677) (lf 105565599039546) (lf 12147990677) (lf 12147990677)) (lf 35737953443865) (lf 103367511432038939215151174) (lf 13577312604388730732592)) (node (lf 12684861589) (lf 9298023808194401632412) (lf 14832853197) (lf 14093884494345342271550)) (node (lf 56628003282983) (lf 56630687899719) (lf 1013431976446263456) (lf 3391797)) (node (lf 12819243183) (lf 8707854109071898132676) (lf 1062978719843958954) (lf 3375473))) (node (node (node (lf 18143619768329) (lf 126456722931776) (lf 18143619768329) (lf 18143619768329)) (lf 94905178124558541550665770) (lf 53332287348761) (lf 974931)) (node (lf 12819112095) (lf 140200686117023) (lf 69825498701911) (lf 3547567)) (node (lf 89464347826477860678582280) (lf 1646665) (lf 61029808365607) (lf 3506497)) (node (lf 106114751783081) (lf 14966972615) (lf 139104127639725) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p1835470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9a09dc13b02720a4a538c6ad099a1afa537c1bd052527962e089e494db187436b4a6b83520a4a534c403006527ee32b87c593f61f12533c32f0652036c0924a658cb21b044f4c7fb0fc1181e14d829301aa2412302c6050042181a024c04913d1298e0b4824c94c3234434b889e94bf05bc12a4609803e00743044a5d887613843668a5b92ae12fc0e680d5123e008a4e7c573139d276e10e869105260a6418189da94b3079c0d64a5789e213bc0114a55803e008416c4a53821a0c3a528c4130c1e169c2f28656949f0f5c2124a4d8b7e274a3f6c7ed0d11292e371863714930c340194a478c6e0c1c3724a458a5a245a521c48f12d929062978032947f1b9c17f8032947b28f431a8637147128f637286e30a5a14bc49a4a3b8872122422a4a3980660c3429786e6946f042423c4a3581aa1312388c7f50e2128ce19f83bc911712644454a3181be25ba517c20f0459285634c8a14945b1aa44e54a2b8d521afa514c1fb0cbd289e31c86e2944b11fc4f14a23843a1a42395c7f30e55287e50f880e944304dc2bc478d8fe61e32477c48711dd287e3e58582943b1ac436c4a1b8bae0a6a50cc0470179285e31786e2942b117c2c18a138f961e8a508ca0b0ef9278623e89e0941f1fa436b4a0d85621a4c3614a0b8fce1f92504c43908e1281e17486d8934b185c1af89a50dad1c5638a802a8f7b1efc3de48ef887223ba502c6ab0bca1afa501c9ff0a91280635782a90d852586357896093ff1e743da49fd8cae201e40389fb90121f7a4fcc217052927de4d586c293eb26ac36b49f38a921b0c4f8c7fb0f6d27be136809c93db028425646fb8df6178c3f289c48dfb1bf43de49eb80b208f24a7c06f129d27a64ef869093af1ac44eb45058a0a00aa4f3c36f0b6e123c1cd49e5891e1a8a4f1c11d0a91278620985468fd320343e4c7f30f911bf64e286fd0fd1277e00380090af127760fd817e93b7012405f49d983f619624ebc6110dad2756135825093a709cc34f49d182de168a4e7c16f0b3d267e08e899e8f0315e434846ff8dfe1e024e6c61d0b05272e27f86d69393099410a8236938f104c32b49c58826197a4e1c61d0b0927061308330937f13241a58458937b16c434f46f18fee1bc247ec8fd00551c16028822e8ddf1c1400d46ed8dde1bb24afc35f08bd064e220895e832306440c984ad0956029405483ab074a23d23c9c2e90db90b763fa879285b70b7400e82da848f04c4123823a92af10ec260460193760b44300895693771b3436589b989e225ba4dbc16903150b4616982d0936b18cc0b6859c89cf231444685ad1079139627384e48ebf0bec373474b8e961d7a4a7c48b129d248e31989228f1f1f9c3c749b382de09424d8c2750d4126be13a869e935b056c12849ab92821fe24d4c6290dc51d2e3fe874a934f13fc4c389a59272117a3d0c7f30f411e76404879c8ee707ec0c042f180560bc438b87dd0ee51c6e16b82d50e35268e1af85828e471c8c3fa873a87cf0f941f3471b8c02008a37bc02b0dee1c6a4d0c2a90501267e209854c933b1f144048788933702ec2634971888225c24ccc2e312c5265e19e837a932b1a5431286d6932709943514991859e1b323a9c6ff0ea51d363f9874c931f1be4361496f8c0225ba4c6c2fb12991be637c876092cb0bcc4b2498b82d216724c4c21d060a0a524c3c4ff0d2e1b6a4c2c52d1307190c371498186de166a4bfc6d712821ed24bec1e9006525ee2d8869c92f3099435049778a9a0f9e1f386d692eb09bc35049738ffa1d7a4b8c51308e525be30180228e5f1efc397496d8b7a1a722c6c61d0b191cc63fa873092d717044a143ef8db60fbc36c4969805602b438987338fee1cca4b3c2cf04c20caa4b2c21d049d258e10a8265049d258615186c28e9f1bec3a7495f8a460edc263495d8b72256e13b869e92b318bc372495789de1b223fdc7fd0ff52556246869c92a71224351495189121a824a7c43908e9253610a8261049d252e21c84850a3611ca4a4c43b09b613023b3c6ff0ecd251e31b803285a30b44011494586ae11d24a1c2730d4525064048806927f149423c493d899a1b0a3a3c7f10e8d08ce134869e845708ac33d82328ed309fc380c7010ed124ee13486a08f231bf43c849398f421fcc406478784de1a7a282c7150fe21e1a1b1c699085e14141b1845e926f0c3449ac30b006524ce21c848708e924c610a826504a124be10782a9045924b607184f3079e0f742ef492b8596008a48fc3cf123d24a621c848908e5249e2008920924b06a42f049238c6200ca3e9c8090fa524860f6803291e31a4c478491f87a21b2248ec68f0516130248dc0b90065246618483070065245e31a86e28f971f9c3e548eb91d6001248ac0e30529244e05d84c0922314a4019490f8ade1a42486c449088e0032272c4e50045242e16485fc92130b241638022920f088c112c225001924162ed85e1039a0f4401149038766008a480c64111ff18fc01948fd8e261bce00d86f30e0d23ee30785848ddb1bb400248f98aea0ee42ef48f78aee003247ac00500361bb43fa87048bfb17fc2fe802291e7085c15c829491e30ac436048ef86de11c2476c6990b0523ae01586f10fee1c4a474c71300551be637c87fe91cf0d0419f85d891cb110c222800c91c701bc23a48e180ba115a46fc0d30045) (ReplayFast.packedGroup 6 0x1c2c39d850116670f9c08f854c96631cc43774769854a06cc3b4875c891711042454b1f8a022c7a597c8590c2e21524c0c5b313012cb601d806a965704e40d54b298a462c9e17b803283ef1c440fb86ee964b124456947a5843e1e92591c52300652c861bb8032963f0f9c2a34b1d891e2b3258dc61710fd2c66462861111852c36174887c84f309e458642a5854a05245174b1788f62b5a58ac577033e176a3a0c74102952c4e11780c505012c3e3998757032e0a0c01b80ac8713003c1c4456b8ad62c3c463496983b225a252dc6cd14b61b22588c5fd0d952c3e13e8a3494bb0fec5194a3589c21b3436481cd0876297451a80df0046247c2628041154928d60e6843b09c2115422c849907b60d54011833f14692c3624886a095bf22dc30b88ba9587104c24185468ad722d42b588528ddb10dc002456b919215ac3768ac28fb71b2c36684f10bf9006e00d87da95872b0c46388a9118613e42448adf0d422b04409887d0dfe0ba414f8a950fb91bb641e88c90ad6231c3768b0b89f222a2584c4130c22195a376c6ed0b4a2bf6244869c8ddb2b0c454848915be1a74350880d1016203c40888130f921dac50587bd0dfe1bb444685bd118a1f741348afd10f91bb635086ed118225ec46284130c2219740fd8ae584d221f2376c20f15ca1f7424186ec960f10e4245c48b160b01bc239415d82be057447546ed886a10dc2b2861d041e16ac4e1858302be05741ae800515f21bb438a82ef05020a9c15286ef09962c0e2068546960307ec18b4aff80de093a095c18102fe04ac0b14afd853e2bee0fd87a895f310dc21a8af7814e23aa57ac26910e91eb6469841311210b7634484ab095a2b942b383c107c602941d682dd0ddd06463b687ad032209fa579c6db05d208cc43f4af193fe2782577c9390dad2bb64c38a9515d71bfc4094ae986be2852573c1fb04b20c5a353c2790d4d2b962b2861d0f2e202c36b4ae388020de22b5c8a71586231c41e88b510a6232444e88a9041e10bc56f880d101e204c3d0868914161bfc2b5887d05d20a7c54a8ae1904a12743ee86a08ad72b0446185650ad215ac4608acf104a11fc22f846100ca019c13480050f5e1a7c44685a50b620d6c46287150c22104c0f9865c95bf1b6c36b82e910fa09a4560869f1186275c30e88c515bb16c44604adb85de0bb447e4ad9914209a44de889e95af1a84134826d10352b5624e8ad384da1a82568c0a911e92b3e24e8ac8959b16dc34e4ac1958213c427785fd05a21b2a565c8b5113a13dc4544ac984f21a82074c0e90076030c0554ac791921a5c44e4ac584da1a7a561c6b50d7622ca560c6c90d9a0b4c2fe4abf843e05ca391c5e30d9101a607480a50152047c3918068957b047c37a873e9577213c27b884c95731cec08f48bf885e1182453c8bf1572229c283889a957313e427f8898917f22fc45284f71165066e0cd85dc956f14b45204ab587ea0ffc1cd46078352181a205c411081623f2559c05f059a08e2558c10102492abe0b685a28f5700c41fd85e10f5606aa556c6af0d5621b2555c82b104e294440e4aa9823a152a514c82b145220524e1c5650d2a270a553c60f0b952a9608380bc8fef1fdc4624aa38806192c550c02d0a7114d62bb82190d2114c629a802f0a612a7e35786a910e52a7621e85750d212a6e0858076901315c42cd47fd847208fc10c81528fef179446147f5916a1fb626688a88eeb1fac3f687748fe71fc427984528fe3115c07084528fdf01cc12747ed8fce1b041548851099a213a3f5c6ad0d5e21923e1c00704361f0a3f3ca0110a51f7613688248f8701643dfc23b047207240a947b388760ee41d984b506aa114a3bac77510ca1ab435f47af893216dc35147ab8bb207042f047a9823a097c18e47a5844200323bac867099a21922c6c6950b19006e3ba801a80571ecc015470b8fba1c2a37ac7dd0de900163f880048e831fc43a0471f8fe21c7a381c7f10e0515b63fb856c8f2b1fdc3ca47578fee1d5a38ec7f70e391d563fa87548d131fcc34447978ffa1fb23c1c7fd0f551dae3fe876a8e1f2024387477190121ea239cc7830ee11c663df87ae8e2f1efc3d243f18fce0fc2344c7ef0d111c3e3f586888adb1f0c2b643f18f2e0fc207cc73901f100ae38c802a8e171c5c015401b8e1e006a384c70900351bd6385801a800b1bd400249258aee24920c8c6b9032127f634b89fc8093011c02440518d26014215bc693056d28b634b8a2c848f087c12347938d6a1e4a2c6c5650b19297e10f8a5e94031a4c50049b58ae626d2497c693125d2a6635488f094670f345194a97843a298a54ac11d04b60c62549c02105c12a461db85de951f100c1fa866e951b19a41fb867095170edc2b7863b0bb11f5e1db84048fab1f9c3eb47618fe61d82389c7fd0fa91c1e068832a856b1aa415b862100561c4c3fb8707056a17b42f5801a9513041c14a408b809e022a2fdc5f90bf6008a388c71100552a1e0e081ac950b146c3734a83870e0e24199834c856f135c15b86c2856b1b0435f82b7056a135400d405180a20adc1174a81819e08ba386c01b0f661c3253fc507085e117a05ac0b5001929f62f286c093fb104c4fe8a2c8fcb1f943f387ba94f71fec3cf4a7993ae26ac5024a778d521b02378c6f100091e163f8878494eb01341174a738946)) (q (ReplayFast.packedGroup 6 0x1e3c3ce88050eea280415b83cb099a21e456a82690466208435085a508f612244458899001e009c37987090f0a020a015c2e905da0bbc10782a9145e0a9411781450056133427c8a010ffe1fe4401877112821ef40658051009e03b423d847f090602142a583e7081623a403586f1086a0b72065ca0110061ef43fc8941162e2c7c2a4871101962ae2015c2e910f22ce456a826910421a8423d802a81db13e458f854711d21bcc37883c1086a12aa073c4cd09f228044d586da8007000c4644083810623a41ad80e708be0cd41a640e788120d6c1c1408381ee13f4474407f81de2cd201cc03700720a0c3cb81d700fd000e00188b48077083c1548a010d820f2c0bc803b0192033c140822f0ec21db201dc4d90dea1ec2013c149054a06d43a5818080071294107856b055209f454f8003004e10ec0bd8257056a1b6c406880b10221e843fd876b0f7a280415b86c1050209fc26a81b30dea1cdc19c881504b620cc11986a108f6122424c8837106a00ec05680ed01ce11942a6835f0826020a19cc49d0d410ad612b84ff0363254441b417b841e0aa415a817b0db6203440587610ff61dac5178a0104fe06c409684d503fb1d04384417b856a083c15485030a0205ec3ff87f90ec21c044a0822f050209fc36c803712d105ee27f883709ea083c1548a01099214fc2a0848914762bf42298a09009a16941a58357071608bc41a87630f1e0e02013c20f055209f454f802704ae09740bd86db101a202c3b087a10ed60a0413f87fb094a083c154827d153e280415b86c109aa06cc350847b023e1c2437a871f0e6e0ce20bdc4ff023e1a82013c43b094a083c15482b5004e1ffc3fc87610e02250411782810db600dc28180ad0e6a1c7c0fe8052804f0ad410782a914021b0426484d502f205ec36d880d1016204439587610ed61ef4517822f050209fc0a2804d006e115423d86f30e121c3459a87990e3e1d64012802701da039c02981970bca0e8a0bdc17b056b083c15482b487471534046800f082d0ce601d8053015a08c4076814508ca118419c8004856b0adc3ff87f90ec21c045894051856e1be402841fd8a02140c10782a902f61ffc3fc87610e022504117828104fe1b64027896882f71404281820f0552280436084d502f21bcc38688e90fb205ec36c880d10161d843b58b35050105ee311861b0be505e610787688007000c41e417790061ef42a4408b89aa2c0a041c8430b6220fa001c27d0ad62a7c001803d84ba0ba456b849d1049004e204854c8007004c23d82e905da0bbc252820f0552000c3b08a2f054a08bc0a2804d007a014423f8483010a013c21d84550992280440087f910061f5438089410f7a022c2a586d707ce102c474806b0c3a2c3a01ec47b0079000e23d84a50eda1ffc4068b3914021d8c3ae853f0e9e00f423f84830dae0ba42528003132a1864035c5430d4209a457a8a43110500f61748ad68027129401e801300570aa41078761045e013c0288a2f028a0a943a682ed05de01ac40087f910061f5438089410f7a022c36b802b166a1bbc1418755167a1c42015c6d705d20bb4177820f0552135458f85490a8e00ac4748083081610343a4875b0fa22cec587408b85da0bbc10782a90a021b5438a88e9000a1bcc58783a30bd615a42e5406b8552083c3b0822f009e014402682a5145e0ba417682ef14021b0426a8b350dde1c3459b87110fb2140403582830e72204c36b82b50c3217ca035c76100a2135437787110a021d5437a8725099205143e4872b00fe065c34482b50bca172421883390dae01ac40783f10a8a02340bb81790b0e28ec2a140138ec20aa4107822f05d2129404588030f7a004c26b80cb0a9213fc56b811f8912127440f40138116200c3de87f912821c043b082a505d20bb417780130a022c7c1f384d5157a1532009c2a90ec228bc0a2820f045e0a943a6870b00561c5447487210e7e1d243ad87d10e061bcc5878053023e135401c854f0d12102c206856503fa004c2d7408b85521d845178145041e08bc15282e905da0bbc50082b70d82135459a86ef0de61bd43aa873d0e42047c02980390e221a24280807f05061dbc39c87bd102625da03fc5c7032d00f6252876d0f721ffc4068b390ec61d743b2874f0e5e00f450084d505521b0415b84a501161b5c3ce82a90d82280426a82b705da0bbc25282b500060f9c4ca83ed0c32153436b860d05d20b8c2b68149036a15f42a1846500c601fc0bd818102b6169412a8af30d1a16722bec48915ca1a822b6c70d0fb217ca2a1cad910ed000e17682ef0e1623a439b800281170bb4177820f0a0213fc2a1870b11d21cdc39286f303660a0c0568b2d011500f62528b390ec61d3c3ae87ff1402135426482a90d820adc406876d05d20bb4177873b167e2ccc36b80039402135415486c1056e0bb4177820f0de60ad40a481b3036a0a0c056803d0002000c387856d0afa15fc0be4b3f85da0bbc10782a909ea140447486f303660a0c050895696731ffc59c4b3d8c42065a59dc61d03fa16be2d7816302fd2ce6406876d1402135415b82ed05de083c1548a2f054a2cd40a286f30e1a0a0c47487590a02065c15a86d6966f28bc15288f5828a23d201dc4330076118259ac20f054a08bc37a80370e6e02b2599c80d0f721cf459988e88e7720343dc87370e62) (q (ReplayFast.packedGroup 6 0x1f462de849f0d39161e2c3892e8ca315bc31e86508f8318e437247b3820601da3d8c50713ad1e762da898a8f1310bc27b845e8a1f143c4ca4775885e1dd23c2c06313591dd628384608edb1084333476985d623f23b3c6b30a0e1b6a3b2c42f09ee118203ec5b900f91d8e25f84030bb11d7631f85290dd51d6e34a800283d307a40b947598d2607ec1588a648e9f1fec3bc474785f61b9239cc1fb0e6f104c32e45c9834e0a6a008c5c900211c9615883168e4306b414c4701829223d227ec5b90d45004e27e80128d4b16f435246f58d26150436046558876116218fc23b063e08f2066c31b019a0c5a144c2890355194e27b89e08ca3069c2ed464f8d6a281a313c6271301186e3548a0c8acf043408382968a17147c48b44dd84f61a820bec1fb02f90fc61af856507e1136604f809b01fa049a268c2f50dcd12a61fd84c4882b1a644af43f18c1e23b21f7c4850e490e9e02e823886771a64231832794261622177c69906be16ac0078589133a0e1a16ac2d505ae008a176ca3509c20ace36686c9058e0b24141c3db004507ce14a81bf053507664fc829903ca2a1a08bc2b3022e0c720cbc43b0e92136c04284c10f66131207bc4eb0d921b340e680f700460f5c2ab8561064e058e080812281ef036c06f84d881e30c14149408784ca0932040c5710ae6003203fc0f711d101f60b4826b031101ee2b288fa80d7189c2ce403b88ea00ae1ff8996805319942b040278a0e2272012c83d000b07640018005118a009424a802704b2097456b402785521ad4107853d004e00a43ff87f90ec21c044a0892f054a09fc14087370db20514078806a80531ad4254803a804f1ad428583ef135600ea012c49512762c32002c49505521ad410788c5000a1b6c406880b101e1fec3b58a0b14021b04155827f050217bc2f2875b0ec2083c154822f125e0514064874d0a7a1bd438686f30e421d643cc8197004a00a430d81f303aa2cd426e869d0b4a19740bf800f08290016462875b05da0bbc15486b5041e00143ff87f90ec21c043b88941125e08bc15286d713ae051430c88e90eae065c14180c5006e1bcc58786f109a22be401340058d6a0aa436085e50bde280426482ab0e1e0bb4107807b15b61bd4384870d0c321c843a387590dae2034405880f0e9a1d843d0876b125e08bc03f8145009a00ac0028053086a0e9c344833b0ace0fc40b186530caa05fc043807d08c628ec49d887680f70bb417786b5041e020406487630eba1d3c380894105061b5c30c86510c9e01ec0a2812f02f9134e0e2820a8953143428582a90d6a083c50082ab0952134426982810de61ce447488130e6d1d06500870b8e72201226ec0a9014a014a0ecc1d910791366275845b0ac2156c1fa83d30d3a0e4c21341d98d6a083c00187410e7e136446c888505d20a7c12c81d889b3125446284f504fa13743ad84d912e61de443e82e90e151d6e12b86a089b31364107887d053e08bc44e804d0e69136635a820f0a22143c283887905d20a7c12c870b0ef61de43bb87610ed62504517822f054a0a0439b86d9028a031426c44dd89ba156c36486cd01b61d560e682d88e9728ec22b84e906791d2621d84db08a91d063a088c510fa1c3e12c870e8e83000c39fc49512751cf636b89d70c2e232a39dc4950d4107660ec870a8e6f1ad4176861b0db11cd6275872588721152388c5650f2d1c3e35a82e90e162bac36d41d98ef61de43bb87610ed625041528a2f0502076413f470b853e2c02382c47d06be160c342845e8e07097c01e42ad89ae0ab436140cb843e032a089c41309062b0c045854d09ae044a155c2ab0be21b0236ac25f023a0c6a312c33f0c470f341aa403985d200e20bbc1771401172638187088b8f0d7c23244118dfe1f021e4c4110792195a218c359086116be21d84e108a901fe38687590552083c03f41d987de1b640a280f103b201ae474861100d5161e37c8a008a831be4117407f925e01fc2a0457f887210ec453435d8c4a0d7450f8994886310c422f457d8b4a1a8a2b5ca010ad327c42a34545899a28022a1c79d0f1115061418145032d14fe30b88c089b3184458788e889ab01bc24889ee887f087c00644098ee21ed21f6c25d00a20a9437943e785d20f1e14f8ae687470ba436d4113822623f21d0c43f00190cf619e838b06a905e60bc84be8707158c2c2435b8892088434841d7899e075a1a6c7090f0a2a0a19cc2e9066b0a7c54a42dd87fe14da15ac21f054f15dc34841d7814a12b20d9c00f070905ee04284c482f3041c26240ed8a9a0f1c2a440e782e2168a065c16b04990216069804100c1020e140876b0ef1020610782a7150101ee474806b8eae065a028c20f054e1c12027c2ab0d8206cc13f40038006214a01ec2e9054600e608e83188007000c4644027874212aa001c0030ad6009c12b8039107620e426684f914021ffc40187a10f7a2b5440a86a108f612242a48837010222fa01cc027000615ac12e803d00722b54411403984fa2a7c0738038807b00f4013403995aa2082013c003041e15ac154827d153e009c41d8839099a13e40738a0105d21ffc40188330ec21e843de822f04d22b54350881508f612242a4883700f622fa013c027116900ae3b58038804f000c13e856b153e009c07388a8804f09f417782ed05d200ac3b1875d0ece) (ReplayFast.packedGroup 6 0x2ff61ca84549343083c4d04bfb8f8a29425fcc855109a215c1f8884a97ef22dc435887f10aa0cd44134bf5888211c25f9c2cd04c3098411b4bf1872a0e2c2384bcb92760c3a1d7c3af001616f41aa83cd179610ec25f85230b62229427a8a870b7a12a414386cf05c616944638bd311922fbe5f5880d0db52fb64068beb8f922f46461889d118222341af89cc914b2f4453088a497d31aa435888d4864b0c943364bd5918618744604bcb8a522f2a1d7c22308762f7425482870d9e02cc1488305075e13d429183fb0a2a2a1c5f385c106a62f540114be797be2f6e44a8bdb11b12f7e5e988c51192298439e880d0f92230c44e88c107e222321d7c223087612a414380b30522002c25f83af06aa008c2e08bd597aa2f7a5f2c8c9179b2f3444e4be3916e13fc44f4be191b6228427f88ba97bf00c40e782f304192f762b9869097b7237445188d5117a233c34183f095572aac4144bd9919a0d7c4494a618d2a29825ebc8c30aca23025eac1370d212f4e35486ab11ad2f4634c8a60979f18444fe4bcd89fe22d25e5c43b097d2f26084810305352f1e2718a3a95e7111c579440b87a60f642b0411b887612a451984c48023046c08e80108637102c18d4ad1814a2b425e2c5e50eb12a26083821d05362a240df81ac96d70884019817116d527c631b86e4890f121c4f84bc3802e06125e0c4570fe20182049c4590126114a5dfc37500192ef6180830300652eee17982949773100c0868920964f0be4593463b8c7a18ec0194bb78cde199c0e38208976b07ec5324bb38386082a5d8c3f306f1125e24b8b7508a92ebe18286ea975b291c3728635006524ae0b48250859b0b344954283947627e406f82829207130425f80b3120526be4d789b10946170a5d5c26d04d600525d4c48914112e9e27586cc974b170424c826b0d45058e2b081630aad2e8e35c86b710c91c6e4dd871b174125b624c896c97431b2c3648b9f89de0b52507c26f0e75270e30e8a0f13852e760fd86d497371b3438d86c895c71674571859e834b06940194b998c8a1b9215dc2bd0576008a5cbc3a511f92e561638a5697270bcc1264b91817e008c08282c7171f0674149493d8d26214a316c62b0c5a00ca3f5c4a50fd624f224dc055093522fe14c8293020a22fa5c6c293052a06842d9c0b300450db62d9863106da16825c5c4e309be008a5c4c42f09ee10525c3c05d01b603741d3868f08a92e1616a86cb039608f25c1c4f50dcd2e063728b4504a92dfe349802496fb156c2af83d5084d2dee0e480e305bd08fe0e681cb047d2d1e128859f168e16725bcc9e90cad24fe1fe8441098e24fc25f8b7781ae2d72544c10d15112dd627484ed00452dce23e84149167137c26248b19162237435688b291631aa435988b096e3177c2ec81e703552dbe2ec85dd0aee07940d542d785ae1b22341c7cb101e1f3438b86170d2e11f427f868308292db61fc834307752dae039825496d3002403b4b5d82062d725b3c0d902452d962f2885693e30dac23844078cde19a420385e313e2151a5b1c4270aad102e08a840a96c3123423843bd879e0ef25afc4c7097e035c05e4b5d808a02f25adc6e7168e1b8a5acc16704992d5e06f82e096ab09ac14d813902e52d4e0858b4496a30c2c5a54b4f8a5a2d3631f86e2969719043724b4983da191a5a3c109124d2d160f58032967701d4239400582ea0012012c6d300492cae1138b2a939b1a544e647ef84421fba002c6d300091c1634c8704804b089c012404f8d5e013a595c6d300052ba63078ae885df120417743a38d6a0e8a009c47d00251b1e34986c6855b1abc15642ab8d5e0aaa0ebc6bb03ad1eae20187aa939b15944e64b138d5e2cea1f8c5a707e1287630e8a1c8ecf1a5c3b347758d2e1dd2557c573155d2a1e2bb8a868e6b121439a40f1843a03c247dc1e316550a261fc8b12827f04fc1444133826623ea1cec39907e60e723d9c0450f652d0e21c8690868f0d1c1dd4b41843a0c141264b3f88ca24e44c34b3d800e0182584c5ad16111bd635782a90de909c602e827104752cee34982a90d81126e24d8454927f110449f4b3982ca093259ac2f50dc92cce22d8455087a0d52515c00900c127c64f88a2a965b05640a14b1f842a021a58bc13102a52c4e1a1837a961f17dc3644b03885e141c20a40f38db603cc2304af984da1a8a55fc24f157e094a57ac4470d21244e22489128ee716b4007825f0ee52bce1dc84be95d3169c2b28a0695cf1f2c4078a2c95cb02ec2624adb86820d5256cc34112ed1a0e34186d695af017422a4abd85e62af406988f2957b098411c4ab98b7e09ac34f462391ce188a54ac25103d2093a50ec69514392a1e0d485de943f08ec11b80df143d2a0e10b823715030b041618022943f07340114a138b72250a503c48115d127e621c848908a527be1ee80e300451bb621a86ec935b1b3436482c912dd0b5e2fe82d70d9904864d6832b0242008a4d6c20706512676019852f132f0bfc37349958c8a0bf437242198432086c00643698b3a166c1b4816f001912a621d84a912ad262e06f806093031b9c54d825492ef0f6c1aa49698d66141c36b4289837e0a224afc0d5017923ee0de81aa91eb0b3c06e86cc91db037409248bf81ae02fa03fc3e500fd222e11c823d04e6054a363c2b10d8d099e13382f3152d)))) (q (q (ReplayFast.packedGroup 6 0x2c8c5d4414f81760f645e5844b0096132419e83550876136c22884e1171617042db8c0f029e302c49982f5050a231c1cf87810d7e235435586c711011e065eb88010faa230c46288c10d562a9a0a7c217047a053c3c0493397c6303c1718c0b0646202c1808a69114a2f8449988dc850b0c1c17a820d050a2a2c51086909517085c5454285850a1a442bc819d1232073c2948287098d2f2e2de8354965307940ef81ce8e430c0410e872095cb06842ef4a91880a00ca545c22302a929a61818b2317e91f5e294863f0fad08f610b823c94032ffc0d085db0bbe0edc325428d8c1e1d62142c28d050a073a4f5c00b05221eac086803290c728b4431470b8d5e2ff43858a008523111c00483b90521235642c8a0510ad233e5fc8858875f235444a88a3119e0fc446c421b83da1b8a0f4c21517e506160a1800c8267098c61b404b81760ebc0f4810d096a2b940258a6911cd012e1d780bb03d212d4572810d17162a44270845109b612dc25989eb07b20d541cb89110a720c3c0068a8b08061e9445285dd009604cc0dd82450496086c0c28c089223043448841e9875e02ec1ec833d16520e541c9843b09c611445c5834f179607a260ac003180e21c20f4cc290b8216dc60a81ed09360c3c54883b70f4a09a40f484c716ba094260ac7d7162a00cc5ff8ae5001a305460e4c29856a30a2548c19f006615dc5484c2982120414006822100952f2e05d83af16520e4c1ec833d17951c2e385827e983b1a3425d804a97fb0aa4151884897cf012c0064bcb861a0c2c47f8bb98fae00ca5b8c86912c221f24f5c3af017627ac08684b50a462b9401949eb81760f6419e8441089611c21d7c0bb09b6112c1d78b71021a27ac5b8810d01760ebc22584db08760f6419e8523183a11d25b8c3af0176138422584db08760f6419e847116e217042db88a512f230225b8c0bb16530f6421d862506aa002414843af875e10ec05d8b2900120cfc1484b2988762dc405d84e307b20d545948bb90b6e1b8c1fe84c7009202f2191cc0f06452ee65b8803285230a442634b71805e041451984c6965302ec271843b006200b451984c7017a16dc02449eb8a7200c45e549338d7e1fe44a088c917aa1b621d7c529126d0c8e3fd86bf118d0a4606b8105017908f6540823c817730641918b2916e227ac05d83af126618941484b7186020c8a594c32301760ebc49acaf30c47244c006429197720a4224dc5bd0b6e192a148c5d90bba1a2c14884c488930414006844909810c8e19180bb183210ec1c58623001200cc254840301a62ff424d4623875e02ec60c843b0c4624ce1a7800c8c47189426280bd003e007456d8b708937188c5948354871710ec25f84c10c4a034c5fe4323875e02ec60c843b006207b40f281df15ca239c31183b3001a0e541c58393093611540698059007e015c4ab8933004624d429c85c102aa073c1918162926b01640ef81e505fa1b2449a85c102a92ca60108b6e95cb07b40cd8b6e943b1fa450e437192260dc425f49eb80660fec166c44915c9086e166821b13d52ab6435861710dd24d602c805705b6073c01146f590c62dfc426432590ee21d443f83f111050a3e107829f050102ee19283af023602ec147843b15590dc619f800c864b1b241d789350dea0c9439f837109ea30641718b2918520e5461585b917cd30ae60786b9185530de10a823a9853306421d8c28986b30d40064c2b958e232436d880f1613282c5844c258006302e49e88c696132234461883d116a2c2446243718e7e0bdc35c8c1908760b8c2d28c2506e222941348c2b072a302a615c43b1856115419f8625001a17041108c35807e2a52612c43b0b6e3092615c43b1856130a1b8c48906e130ae0698454864b0c9439f86f497df00fc00643258dea24d460c82e30b4a30ac27a893b072a113c244853908060fd419285bf0b6219b410383210ffa1ae45f788c6985710ec2de8c258c4a12fa1b8c473141200cc039837100191bd649a8c1908760ebc1878c2518561bd424a8c28985f016400646f5806214e437a8c2f0b8630ce2448c3184d61a82617c38b069e24cc616c07300191bd627a8a3b09121a844bc8ad50b72013412b88c7184e1fdc34088690dea214a615cc19126a0c3c61281df03da00c421d8c2b185a30a66148454985b154c3364c2b8a7228ec614c0d30235309e434887d119220f445a8825182330441d14c25887600c451984be981723245f68be0926b046c0828c0b0a5224d2605c11b020a034c21d84bf079a0cfc6054c23921a1314610c0bb00192ab600683410d210c8e191856081a7010406946b9955a21c435c88d4983f1fdc3604c1d982a11ac29c4c0d8d2a23025f4c01f00420b7a1d7cc0d075e30645f44c1b90fa0ac44294c0d875e30646068032983304340828956982f07ec43e4c15848a1a82609c4950a7130465758702981f1fdc4634c0d981a15dc5ff4c0d805a10ec0058007023602f4069801f18172ff41aa4be9860200ca5f1cbd317d12a7e54f86b510e12f8636d86d917c2185c5f14bff83da07942ed4be997d223721d7c3af17fe0e54017843b000e12a406984549813231c603c93d180b000c43440d381a602f2601c855109a214442e885910961a0c5fc4c0187fa19b25ffc02f075e002c0038355003e02f42544bef914a24f40018bef10e5) (q (ReplayFast.packedGroup 6 0x1a5c001419b9816303c563819b00061bd460b8c1d10c22f3c43344bd898a05e450082f5154a257c5e3869b003a12f43fe8872864b0c9444045b3942a0d7c44644bd8b72175224dc611118910fe5f6862a879b229431543b790161fec46388c51186214c2ec887c872b1b2402580610012111c19f8341030a053c1db85b10b7a13d42d283cd0912251c1ca43cd80c2111c19f8341030a053c17a439591921ae45308394876f10fc34d84c50e0e2a921cacbed05b5053e0a7806086e30d0451142db89361b5a0d2ca81052506162238179034a2c3401940618876012416d804b030a12f414e8061097e0dc42d9891d073e0f345ee82c71796302c60788c70f0223545f18c1e80c31b2403041ff8d622322048c89d111a23144648bd10d0622d2030c049097a10ec0c28a5d098a0a2c0598179059a0b6c025862317ba018429480330d2204dc09e8a4703fe0e5422a8091131507fe1aa85c300420b8456781ff04ee2f0a030c049087612f40c28a5d098a0a2c16d829d0c462f7427a806118162f8c46480bb076e303436b43b790161fec60f88c680c306145f1804905b610ec25e8a5d098a02cc0bc82cd09ea16942de85b11796232401082e100c2148c45283b680c32b3c03084551476304a25ec1850876012402584bd06e216cc1118b8e8c47297461144bd94ba308c11182930282288a1dbcbeb101a2f5436b41858876012425e8623122612fc2608903123a02e40e483b7001a15dc0c24623809601244598c2300960124459843b10c6089434844bd8092012c3258623009601243258c23097a089414a48b3950e12f426148638d1a12f450d464b844629aa261c223098518ae05d86d68b6712fc26083cd0b6517661588a7c898706a414d42db8092012c10b82db07b211445c58a8114de08f216dc43b0092085c16d8395089e1a6c312823b0d220b3409b800c85b710ec22a80590092085c02585d90c4a1b1c16d852309850b6e024843b15ae012c22a85d90c4a016416d89628bb3016402f821706a62a040118b8f0019130e4b1826510c624ca05bc5d9161a192a024c04909c21b22024c043009602dc02485b70b7218941aa801f07b218ac261848910e7302c5638c04898710ec22a8c0b180a2b540308085158e130c293852316d518ae2db862506aa007c1ec8a190b7210ec28a844f0d362f743df42db90c601da024c0b70876010c16d85bd1796189400f802107b2145424484bf098a05e45528539000e0124018862b0b1d17460188aa085b702dc02182db0c4a0d5400f802107b217422eac8c917b62f345ef45d18876145424484bf098a05e45518aa50a72001c55380488b1f06ac2ee4515887610fe500845485b7170402180b705b60a36605843e816f10ec26d84950e9202dc2db80ca826b05c412640b7892a1d2426d843b016e16f406540b7892a1d2426d843b016e032e3128a00816f1cfc1c984950e92136c05b80d90ac102de24a874909b60a3402185c106a60e4c24a874909b610ec02580b70a2a00cc24a81351876032c3468c34887f23246068c1485b70e544bc419b91ba21cc0cd885c851b10ec500811b146600bc069419b8d26000a09ac26d02c5010e0258a35008616dc3128355003e0f6421d8a190d22163c3724043809604d41ca893b008504d621d862506aa1b1c00f88b30a5614a4552803316960122021c8c70b82012c6228c4105b610ec0218b8b026a21a416d88c1118a1abc2d2819b181e230c41e887d051a214a0cdc19b133608340aa81cf0f4a1a442e986e4826b12d42ea86eb02aa2a2c2e881350d21010e1ca843b05ea11545008c47008610fa623c6910ba21b92622c6e7128f1b942958529128d310621d8c410c4a0d542e1801f07b22fa41398a19140208e2620c5c1087631042288c43842a099461b8691026e1efa620c39508760bd422a8c3f8a6a30ba2eac4b50dd62a2c32085d5041a073a50cc68f098a05e450c4bf597fa2fd44234c3d95d6193a61dc7a50d21145e35a83a30a2e1b5a048c24d0122095261cc86105d221d224dc6db093618744e54c2b88e60dee1ff837a9853179432c4c1d90de009442c4c1790da009442b4b65808a003258dcb6510b1272e43582e910fd218e085810309851d8e4e5864f10e2218c43341a5876e1d8a0c2c1a50309145e58d8882816f145428b80b7098114561db8515097d06162ed8b4503092fe65a28252836b19740da865697eb0ac442f470781aa1c1a5f9c68f02d60952591c659162b305c41e4aaf80662abc0064b0d8bb2079c2ef4aa78bba00c40d5419b8c82066a05bc02d0c9602da54fc02d0c9523563758a8b097d144e2898a0885eb0bd408d88d508a92a2e1fe8a3294d30bd408d84550a56034a510cbef08e9266e2bb819f0bbd02de05780b71336008a4e5c88710ee21ec54f89ca91ef11d4348807311ed280625f88d50989266e58a800c92670934006816b0065235608380d28faf2c3443446c78c4a0d541ec84be893721b4174888085eb12fc1c5802f146502ee05d86170c22232a05dc8cd0c3a234a025c04b0176053e1a08447144502ee0a780bb07b22f2c02584c905c60cf41aa843b09b613845c583930b6e068417a8a010d1a15dc24d84b509762ea414c829d1502302c45288c711921aa44fb8be0893717740f6849b0806266c00642f5860e0c243eb8032850b) (ReplayFast.packedGroup 6 0xaa410785c1107a126421d875f002621f43ff880504b207ec3b086ff045e0c743d4804d021e20943ee8457072e027a030c4db00c20e4c2ae894901f60e2a008c8c70d06034c02c8c0b0022239a009c86908762dc458984c90bc6010c2294011911a237445a8413113a1a641af88530b8605d421d85a50ebe09ac148842b0022268c2c5856317ae056c3488641043e08840068af3077227ac3628252802321f4209847d10d21abc2d287c70f9a1f243fd87910f7a1f8c5b882b705560e041c3865d07921324379801103ea0e2c00980e511d110ae34c886910a6083c35785a50dd60b8c47c84c916e20bd438587ff0bc61fdc0c787c90bb6158c4d1429191ba183430786eb11860c2c18688f909be0a44215837d177123e660c838a91cf034c4624683918e034c2d288dd118a2234464889d179a025c45a8a2d0d0620343d0870491bb10ec26d87ad071618940bc419b96fe214a04bc097118902f60178a9e812f185c464408789321a8202cc21504ca10ec0698059012e1a4446e860513be010c0cd80bd0af204f409b8931010e30dc186805d00ed02f610a8691017a0d2449b86c512c5237646e86e680b30164048c49912f1016602c860500861eb42d280908f5b10ec26d849508a5024604884b3891225e202cc21504ca10ec29a8867153a1704363800d096601645c58151186d01ee498896302b60b8c50e807a812f110406986e70f5a1b8c04b8b4f124123865f787be91bb1b8c320863f14910bd65bc86be81a7230417a89a911920bd4069843b0d2a26a42df886910ce3092144c489051123562508ad291671a541af89a685131104144847290cf099429a821518861a4454a857517dd0bd646082f510ce16fc2de85a51192230c4348695184a25e42448bcd17a21fa425d42f58876136c24a855708a6199402140d38876136c4a4849505ea034c22a428988e20a24362487397aa2322433c6e7037a292a430c43b09c2296a3d6c6e30dce1eb45a4485b8876136c25f46c5897e2ddc26344e5854627644f486c48973139425c85ff13351f4e3e987de817b00bc00483b5017a131a3fec02f005a191a3d6c401127d1e6e37381ed14911e6648281bf05bd1e0607f810901390e2e1c5878081a703ec06943858d5e0e123c0c95701a619523b1c305175912de18286e6809712dc025437186161b9204bc525021204142638371012d06162ba83b90309066e00e819a87b7149437142d589c210ec36686c9058a0b541ed83d11402195237bc90b0d991bd602886f2847f08fc5c542c185822e2a311c1a90285187606c80db0471181e11182988333066414945d989c226ec58786c912de28c406a854b82361952271c06f128912f621d845289771ac453644b5843e2ce2249c8470746212215dc21d05e60aec5c642c18582054410b8236822b1e6408a44178aee088c303411591d2105c08a854a80c310ec249806086cf01cc1b3800c8967016432a444b91a622e43d6865688330a8c5da43c580da00321c7c43b11c10dc623c838f08e5066e21d805f033503d637b879b06e103ae07a80ea870b0aa4107827e81d703ac0464371870a0e1c1e28418864708745dd423d9716255a0f7ca7b141906f62948916834b088c14d81ef1235066e5c58458812f0a2423c406189b6114a025c1f31715012630e8a148087010c02586e7009216dc2dc801900c20f64271843b0c4a010c26381a516ba11442258355001202f407d8097067a2ea426d84e1171616c4264804b0336239c47c860d037e06ec1968ac717ca1d8a0cdc5b10b7216dc0cd88c6834b012403083d9087616dc56d8a22829f2c2440040b7888e00cc05c84c68093010c02586e7008601841ec833d1752136c0de84e3087616940a7804900120cfc1a0834f098e02f401780b70ff9053e021806107b20cf45d484db037a13845c584510992012c0d28c0b029e2f8c464832310162f941e6414f9716053c0d088f8837b010c03083d9067a2ea445285bd0b7e2b6c31284db09c2138c21d804b098e288c5ae8622834b08f410b81bd0349053e5c5814f0d1a15dc61081f2829f2b9425d814e844b06fc2ef404380c212dc0258b8b00860d3c112404380c2112c02184b307b20cf456d8475051b1a4412086a080870dc402584bd051a0dc40308b8b0896012c25b84b500860d3c61885c286e301842708370896b08740f943718dea018414684b30b4a11445c58781069e12d42dc886106e2310c2ec400591922114438885b158e0012430c6f500c22e2c3c084b50b72112c47c81a112f221ca3b1c8c90ec620443de8c27117a225445189e111b112d637a806117161e041a7828d0b4a2a8c25a87fd812223023c0c061096e012c11244b580c212d447385dd0342012237ac4db00c10896024814f829e08940f9428d80c212cc1ec804b0b7a16fc2d88adb08a2138426d89471446310c146455b914a3022293c1e703c6168a25ec5290a562e64019428b8f7a27820a7c223033a0a6a030c0610012111c19f83410516053c25f419b8b4a258c0cd42f5892a156a145c6cf098a05e4348828b12bd053e030833f0682061422380090096053c17a85250a5614a4534849d0d360e5654d8bf90dc90bd60a7839500c20cfc1a08185067e111c004834f097a111c24a82f48a47148c29380328c47258c60445d99816066c43888dd1146))) (q (ReplayFast.packedGroup 6 0xa521bdc4eb05650676111819c82f716bc270817a8077122421c803b125100fe21c8457178200fc004892906f611d2267c4950d3904662678118923b0e4400c49198ade217e2dc885e8a73042c299c53300b214e2488c1f105ca1b521ebc6c907ae15822afc3f70806157a1d0c43d0741027e1378ab280bf017c13a849d170e027a47fc2cf0d95072e10b82391506017c0e580228d73190435c48d98b72274a467ca11173919663b5828e877b02e41de431b83421772066c0cd063507e62f481f90cb122f608e881c8eab1b343aa86c886870d0c2634885835a03c20b5c30b02d6087c12a486f918a22d4412883d162a1ea443e434387f20d0c1de48618ffa04143754845860e06622ddc1410d21061e2dd8186898310ec26080850ca9195e209860f0cad1f4e102818d039619aa0d1c2230066068c48c82928eab18243aa45cb8826172c3e9865690631fec5b888c68f8b24a43e1cb5b17510bb602182ed0c0915062dc869c8a57047441245298f86020202cc0590a8214ac29480330f370c2c5cc475d843e2f722a0c0590a821e6c37147418f66095235cc30b0dd51aae12c88148a2b302c60d86aa81b3049c06c80dd08a90ebe22986250a290e56006805508ad08fe24e843b15ae017413a823f093a09d41c780430d450a1624c896a846b27fc2a6405980b22d4411a86e70eba247211acb51061a244447f86e280b308d429486e7060a01620dec49d09b9016611a852910c20e540de843b0dc60ff425f84db098e0284264802f00621b9c49382850c1a0b8c35c801105121a7434f849904d627bc418805911b222144228895117a0ebc3e2873880b301643a08682846b08d44378647123a1b8a437c2351492311211ac70b0469149656c8042846b0dc456a8234876b0bb424542358876251c16a83b50d22149424c869d0d4218140218bc1046a115a292c43b076a1a441ca802d0c1a07b45a2894705aa1b9c2928a9b043a258c12986b904d627bc4188c0b118e2ff435543b5805a07b45a289470dce1494346898085ab10ec27082d50d9a0bb44c5845880b3016442a4395872a0ed42a0c52913050ed61ca899510de00ca1cac3950a521d7a1cac395076a21bc01988cf13bd13463498540872b21bc21d83950a52134437183fd16bd0ed61da843b043e1a421dac35b10de10ec1ca8529001a0ed42688b5e872b2b3c437875f05f609a4292839490e30bec1348abe90df14ac4cb485f82d209ac5a38a629063217c437883110da21c45e28846923f2c5418b42cd923e0b32532c5b1046529760168a5c936b26d401949f78d5227dc36b4a6198361b0a52ec90712c3258414d459d83c6079c2ce45518aa21a7252dcb1514c9293e00f8a9294970ff41fc858a833b067414c4a1d943a25f4493859c9467088c5ee449b9186126c4644a3184d62a5a50ec59f168a166a50dc59d0802167a50cc03313d709ac4f545598b52276220ec41d0ab1039644680e51181280635486db135629da0ddc2090376071414945538aa61a724fdc1cb02ad26962df869c816f00b401780b68d57303c35588c48407080c17b8a668c17007c00e860a8beb0f6c464418b80de09b44d28afe82cf08040b3818a885319c433381e104110a9e11182a687330e6c1cc83d3085100e601c88168037006c2fa49ef8702233441f85ad111d0ef626383bd09810f6e46083db118527ae10e830116b1274650e89cc938707240ac49a98b821a724d3c1cd05c126964be82509347282c4ec45418a821b0a4adc5bf12b52686464809714591aae460887d107a231c46185a903f61aac3078a64896b0c1425a47378b4e1cda4b0c1f30359257e1588afa92af0874126438382b60e0a18ec65914220c7208cc1190a910c4e40687e30f72153436f83130cb90fc6307841307e2169c4fd494793be0d6a07dc5c101f502de1dc80b6928b08741278b5504a924fe127825504d605ca499c6db0dae0b8c3068416924315d457a491d8a5600ca48dcb9d102d244e11080769207056c58f48f983d61b92473c5bd111919be3378a4f0cd1237640583a2919f0bf45a548b389461a92398c2fd13e11c2e18589f089cb1abc27246b18da622ca060c007018112f6086873087b71ac4385428387920a0a161c2c30979079631c83db0ade1f044c286e30a5e07921c9c5c1072507964be85a3006607942f08bff07a22db20c8c6b703210ede60583b680f71a5403d48b3914a2f8242bc697134901662bd80588eb711f445943cd8da60f3220cc6af083103065c880c081ef125407b435d8d2a0d72398c02d15111c2e34a89c28d8b00845c241d9842e0762224c10d0891144e34c89a289771a5425d4485890a144a341c6af13410a0e0e682828b1715cc4e844878872121a2adc47d171112f610a8abc894305c4590448b89c212f2215c6d314c10f260e689ee82c305842c2439384f629ca1b3c48f08e60d9c238438b8ce22a3421240ad8e6202b201ec9610e9e00f21c0c3810b56169c4214381912616a441a42ab89422be2148c33915d6261a144c2650d3d07d624886a281f709ec35140e58b5620f2008ca3500210186575833880230044460405990b2214442588cf17f6215a009c8470eb62172008c0111252122421d805900262fc422b803f09162f02009c2890023231c069805900221704030855b1816231442988b510d2) (q (ReplayFast.packedGroup 6 0xb3416a45558b3e1554456459f8d6e230a022c21d060a12dc37284030ffa191c5c081e701e20a6c1648045017d155635b88a88a17167c256447790e61b5a08bc117107911b6347868b10bd1116222881b0d56205a222c44504ba096c41944459092097c417440d866a0f1c40a42f58d5a0bd219fc8a3130a24da18ac48d127508e61d48b9683ef221c34b887682db15bc3e08639144e043429987ab07fe162a01cc029092a03dc35040298c0200a4259816d00522c9401c85bd0b62122421c86a1007e00ec1208476805305b443485d9005222a2039c8550d322132014c0390b62230401c85bf0b6200a4039871b113a2b542d2835f067e1c2c4dd829d088a11b411c83e10c6a245c37284f505c6142c20a879f0f461e9c3c1878f0dfe2094429883d10fa22d4007825d01f204740eb8387062a10340f881f68a171204412446d8e1611141af840f061a183431486e717ae13d450a8a0708fa208a222c50b1492111219fc0390b6200a4039889d15aa16944648507067e13ac5878bd7104a21cc503433f867e11f42408822867f1aec58187a1101a1f5c23642d386be0c9c20a4181849e093454d800702e501ce473803880531764014893b09120602014cad5007216f42d882d3091225e401f803b00e601d42aa84eb0e6a0cfc5b380288aab0b4c24480390b7e25e40b68a3d0cfe19e4602447793761a4452a8ada85a717640c0c12b113905b64af89ba825710bc45440398d3a1a7c095896f03021b34169829d173626b42fb85d90912125424e816d0fae00e20f6c87905d221920b6cab903021a7c095896f0d9a0b4c34e8495093212242ec86030bee22a4565889d11921f74446842f0e1608240f6866f0c1a18bc5eb80e5140e230201cc16d007211b645a8987113900e612b88130dfe00e445a88690fba0ce443e403990a2211c01c8848888b27c4221c1870dcd103e372810d0dc508e601985330c6e1b8a0f6ca8f122d06064dc812a80e301c4006416d974621b435d88ac829309cc11c4027804e22a2095c6c90d96038c34e84ef00460714338855509320e2a08bc5c3022e11dc23a85190a3a1a3c4728443088a00cc0b68aaf03da095208bc4e70b8622340958117118e165c1bb8149128e1cd42758b6708a6102c19e41498d1e11b45be876f146e048a095c51b0dc6164c23b4117904a21f412f800f118a25c445488c90fa625c445486ad10fa097c00781fb0af610e4494894708ea13d41ff85970066074408b85e30be217bc32888690fae0a8c18b877b0eee1d343b08941074604ac49886730e8a1bd4429411790fa097c00781fb1262214c3ac8a990c321ffc40088050e9a282c37f81810cbe045c3928149081e1da23e9c6ad0d7a21f446281fb181e230c24d8c290eb21f8c429874d02fe056c498476f96fa007c06e8b62840700b410140fd842a093c4b380fd0c391ce610086e48dab0ba45418aeb0da91bf637e888a8c9323544124521969e2d4451c451f909a2aec27f805910b9144e45e8874830f147c0c3438d8b5a1ce21b6c6e70dca1ff4100c4030a65062640389d6830f148401941678cee19cc28987e912d1020638c876e80db05a42da8a63125604245a38923010215cc2d0807300da059c5d880170fa6055c0c4416782d216d42d0836d006608040b38187071a27ec3354401801615cc5714369800e273c1b484010c9128de07f80fd04a925f634585db07fa177a1e8c5db0bc20f441dd45c9860217224afc90909de26b2187c02f00620c3a45fcaf10ab522be30b8968914726143738b99148122663f285469117104c2a7405780ae0032416cbe30c55208610a8265152a00b40848173163d187630e81248c0f06a43034789905a208453e881e8cb71f9432d474f91922c2c45a46df977e168c4be810d146d05360a683a0815f02bc262406b8ade01aa36ec8a31132278c40f884d106e1ab4506874f12bd1b163b389390ee919b6443805910f1167e3b887f8893f1a643c441db8dae076c36d42f58826133417a44218066147c5a640498a0e01221eec5dd120a19b41a4842107750b1634a83990db61acc30b88ae83b3209c46688b7133e223a070c2c50d9a0384270849e81c30b1436586cd07ba085c00380e11622008c0ec80410d89038600e80e11115127e16286cb0d9a085c45f81c114ad0e6636f867d0db90dbe244836f0b6e23bc55a839885ff2b8c1a2859e841709bc47f82cf12ea26444d7820b093e170a105c20b06561b9c06e8ab084170bfc17e88ed0662071c105454f823a120c2a74a8389f20e8a388c00f01e9196630785588a131adc38841118bfa1b3a07cc6bb014e0444173850900ce196407c4a7d8d2e1dd42838aee94df10bc359850710ad2776134898b85f6094a337c66f14de2eda481c2e312050cfe275873513161b42112c3c901c615d41ec833f044a008a39bc5c315f916060fd85a70826003c08e854f0f721eec3a6878d141627741c385810e6d29ee35486170b4e11f453b84ff0d0a215a53bcae70a2529ce24a874894df1094010820894db2bf444e4a6b919201644544a69803a13ca533c697167d14ae295887c93c7226c45184cd1131111e3458447121a05bc57149df82122c7a4cbc5b1051118c61bc8bb1006218c45db4981903e226c4f1887692d700c410449478a3a123423949438b7e250a2d7c1f316ae) (ReplayFast.packedGroup 6 0xcec2c58c2d049615c42d141bb8fee06ec1f6c8b50b6225520ddc7f700fe111c1f685e3132e16c4429859f0b4200f43d2886902e206ec33444478b6a05a42d043ed80fe162c3fb83ed185a16c42cf43ed80fe162c47287f70bc611e41f68b2707ea16c433343ed8fee01fc1f68269049d0fb634685b10b3501fe3fb892300fe227403a89970872214c4a388b5007a21a410e830304aa166419dc48908e901fe03f87f7132e214c2d886bd0c5e23245e986331246183418f837f116a00f451688691016087418187fb046613f426688a9088e02e45198960866b0c0c05a431f88d222320f7c42f099a07bc22f407f8f621fda01ec03d10fa01fc17bcacf104901fe3fb807f0b6216f428482270a7a1af42f1807905ee22a402c8043119230942158489007d0bde34987f700fe16f444685b1007a21f418f889d091224ea03fc509044e14f403f805905ee0cd4454407f8a7a089c28486bd1192309434b8a6c807b14f4284803d115201fc17b8227066b0cec536407f8a1220f4154827d0d7a00f445484cd118617ac34987eb0ffe1d8418888310f6e1de43fb85bd111a2b54412811d066a153c241891107da01fc0bb403d8a12089c29e87f70d7a01644648c250d2a2b7435e88c90a12089c29e8c250d2e227406982a9041e1a4c24486a304da209419c803d0ef613243b08a751475142655c87f688d325b43fb433b916a214c49e87f7063e0c864b6888c863f083c21788c31182156c34c85090f3d0bde3fb82cb113a16c457e42cb8f62178c01489970572232434b8c24857316c43cd862f142e2564333830d07ea00ca103c5a5051107a61ba837700ea26d461641538bda23f2079c51101e5034e56a80d2825729dc44e40d3907a209412f887d104a20f412e885304ae303c2f1813701a6048601082cb024204aa069c83d104a303c12e82330b7a223412b89bd1182214c2f1813712c6018c58f815b17ae24ec23d85a5042a1cfc2868203057212240c080d3113904de17b82f9006624ec10a812b026e272418f81e90642106c226844f18020f7a09bc21502a62c5c09b893100ee11a4348412b842a0b2c10389c10e7e1872069c35f01a604ac19d450d963e2c5c4e441038a1a040c003450d96ca040c00441e58a1a0bac36d416d83ca05b23d8c49512f50d6e2b7835a8f57099410a824d126204245b4478f84ca08540b7878e8f4f08543ae86910ae230ba3c7c24d12621e2e08480768f0b1274515464789322b32210c4210c8d1a9e616803a8b1b127435344bb8d3212ec40687a10f9211943c2858c8f0313343b7477793fe156a28dc51b0f86252a3b7c4f71406156a16bc7db173e0b5a07ac48106be10bc34c878b0f3e118c1b1806701e918ee2e88a530301128e2518ac88c2312743514427821618ea0c4c5e50c2213e417a89c70ce606221f9c42707e6146450445918b221d660b7874587421a42022c05900891246349849085a71a64169473d80520db239ac6d31059159627f8a668093159402445158d7a1452392c7a511ed082e014820a8e37041c430421984322382382c695115d172634b87b082f710ec0bd44478882111a05ac0b514b907d64728a2081ef00a407b40b1816207d225cc69712d10d9e4728366817f08742e440b189722432006c0b10019015602a800c808f011c00640418082003201ac0350019002600480be800f001c05f4077800e01da0bec25f02f9160612f85808deb20ac40d8815078e206235cc031005a14cc35c46df8b4e1c1235bc48114dd036e36b85171559034606d80d10c0d1aae4f489c48ce3271c4ec88748caf20ec3ac887a88432d4418684208c8f1b9c3728641030d18de466886b115620fc413887f116e07ec36a41df8662077c195435b86b60ad400646298d1a094409e8a9483bf077c5d941f5887a13bc52b85ff1336067c4be83ba8267017c011406f80ba04ca02dc43900de09b410e88e300b624740fa409d85c62504162409b8fb60b1c4858a570d91016e127809d01361e0402d81268923263c116422184da01bc110868f13662392110c26d09222c1447183770c520434110868d031518a63f78628844312444718377160a04340c58927043e088436f4629977e11bc52f4603821a28722ecc5d91009175616085c2823710ec5c5845308aa046c1a988de89b3017426c45c1892a269416043f18912250a160c6030aaa01640ff8c0f0c0a17542d285c100861eb445a83f10ce623146058273119202ec44689c70fbe250431b873d113a13d44fc82c100210fc602c85550f5a22d460781ff0c520fc444e89f909921afc3ff88010ff21f2450589410c8e235c46d88d10cae225a323cc0f0176223422589c7119a186625d861913990fc66078bd707e202ec4468a7713fa23322eac26b0c06191c57e86a3093201642aa85d48cbf231453d88c087e3235c1f888da8c8f1254351463789fe20b2314c555118d186627a83571751180e2dc89d30c03055c0e1c5410932005c24485b9038517de49185a080fb16e4135807c89fb302c5304157893a09ec27e407d80fa055c4db4401802e070e135816900fa26dc20081578386055a2f8c331065203fc47645ef9026176637f886e8b3f0dd440443f1912e0fc44684555859a28d2260c05911910b5627a84bf0c4a13020ffc55500b207fc46142cd89c20ed4366849d1212))))) (q (q (q (ReplayFast.packedGroup 6 0x28143ff88030f1a1ef41c383890ca62b0c19982b906c90a3614680dd09350a364618263181e16e412585a5118a0a3445a883d05961fb446342cb90fa302c0fd88c7111a1aac502428d84c6092c2dc85a5116a20f460788c70fda0a3443e42b989f61412146c1fb051a209437e888c851b006402fc275093a017c26c427989061602131c8c51182183c461424b918a230c2db860f1181091e02c849a84831e9c621423788760d6c15a80590c4a0d5436386a700422a8c2e8858e84070874490843b14460ad449a8c21017e131425480330892218a0efc2cf03be08da0fac0850b5d061e27b84ff0cd9045e37186e5060e2ada073c439022e2d8428e8519006612142468afd0b4a1a840cd818701ba0c5413585c3040613a45ba84ed09d6302c45881f508ae0d5456d800b01ce149c0aa860d0c7a07844638c0f0c0a073c14e8a5b118907d65158b3d03e9080e0c3848d13f20fbc5b3856108160fca08bc48d0d422bf421c818703e20c54135807f0b862d9c1bb8b7d08de045a0f8c439091a1d2a0cdc48d12f1061e0c3848d09b902ee05d8398830f255411085c281bb1cfc0cd830b030e1b8c0cd830b061a00cc0c384950abe0fdc2ab80dd11aa048a0cdc49515a6209421088c3092a07c43738a85033613d40c3889d11821c2c4628ae9111a26a421080cf0a2a00e446340959212116c04a83d683e30164454842f0a3622720f4c5c3051106ee2f2865883372e642214005981621a4369800502ff1b4c563819a82c715bc10e8a230ca20e8454381a914962ef40198bc914bd054e4ec8137900e12e2095cad50e7e08cc49d896d12b616942d8848901d604865eb88c110e62234464812b116903ae2d88269040621c43af8747080614e2015c7f700560c8204fc519090d01fe28e8b3a807b0f6456d403584c60e9a015c07f113a0dfc01a8137024210e401e8b050056238a01ec09f026e01fc44e837f0872048401a87f7104a00f445a801f15b60a3401d401f803e108c1ec8162807b04dc4bc885301d622a40ff809f10fa133408e8483007a283443488030f7a152427a84f9096e232209bc07f09122272090cad312f201fc44e837f006a00fa075c07f113a0dfc01a848901d61a84079c48904da099401f40eb80fe22741bf80350912178c02186a3007603ac09086bd00b2232434a8441013e30c44c98241048a30944348a2306822b6c6168a4f02820a4a075c95500861eb203fc121013e21f407980eb116a01fc4548781023a2b8203fc0eb116a03d403f885304ca0854079812106be016446484bb118503d627f84f714d503ae03f80d390a6033e24a897880ff1fdc55c869301e6048434c81ff06fe027c43e803517ae1fdc326883d01ca01fc0af8ad5104a003c46180cf116a034c4648059115210bc07a8797041e21a45238187096d034e1af89cd13a21f343e582eb0f22203c2878710819f027c43e8121006a2f5c08e878111520164464887314ed01fe07981ff019e2b8401a837f01ca1af4069883d02420d7c34c8bd70b121f3c3a987cd0f221cbc3e387fb013e21f403f87f70c9a003c17780eb02fe0f9446181f102a61c4426b8a0c819f033c079c47d0902192445a40cf806a0dfc07286bd01a620f4090835f0d322f5c2c487cd0e2e1f1c4b987fb013e21f4158869300fe0b4c2188687085e10cc116822f11521c0406780590c36232204fc121006a2f5c3fb80f3013e214c234888d127611ec2448495093a227445a869906be00f4434826915720bcc1018abf01ca255c031815b064e119204fc7f704de027c44684990d49027e0c0889d15aa2094240826f013e1e8c3e5869f0fee2b540908181113a0d7c34c826f006a2f5c2f185a50b7e16240ad8137163d027e0c0889d01e604842f18415013e10bc41288a90b1a1274021838e813f01e404f4181891225d204fc26f01e61fdc09080350bc61cfc55c8979026e0854101824f0912027c031889d114a171a0b4c107128903ce0b480f311921fdc01a85e309f213fc454889d04f2290c57e8489008625d401f40f381e605a639f88b481e7016445487f709ee03cc44e4121806a230204fc93b0912256c43882fb046609a402c821502422c7c04f818102e6008c374800b048e18d433183bf089a113c1ef40f38e6229144ce4035806a29943fb407f8bd6230a03ac3ff07f212fa036c69714fd00d635e806d02d2232403a889d0d2e1fdc4cb803510d21ec46124035806a1fdc2d8807f063e0dfc03a889d00da03cc2b88809068a288a079c5b106f2162c2d082cb02e221a419a8032806b1fdc4cb8853127a16c4036887d02d22f4c4648075113a01fc18f85e307c206ec2c5859b101200d42b1868d059621a40f488a901e61db445a40f38a0e10bc34b847d099a07bc30d83590ffe1fe43d08689128203cc10881db11d507a601887f7132e214c0b488c917a601d444e8c210f6212a44b088b509920b8c30d89ab130d06ee3fb85b100da01d418f837f06e618c2036c07f0fee1e743468571132e09ac03641698fee178c15c407583760dd43d2824b03d201d412a81690b2e297c472824f005a0ddc03f831f06fe1fdc13489470cdd07a612581bb06ea1e943fb84a104aa16c40f4424b8fee16c40dd8377067600cc181824b12aa22d219dc3010fee0fb4125c7f7132e21a401e8852837701fc2c588e50376) (ReplayFast.packedGroup 6 0x64624c893a82c32b3c0e340a78aaa229c464802900fa055c33a8bed079902961718956810319ec33c867503221f2405284ad01020a3a052c3a50756055c33b8673014e2b4405282390c3e0582041c67b0cea0a8405280830631050e30b8152826f14b424340b1804229a203ec38f18161554454838f00fa24f42d883590b6e22340588495116a104c123887d0912227424e85b9107a302c128809b02da232405c8852816302c435040f78ade288a05cc1fb02ae0e7c3398137017221a43eb83c715d62a0a058c247071e01f42d885b90b6e02c43478c0b076a22a413687a5043a03dc45a82510fb6295411280df145502c603e838f18160ed445482470b6216e42db826d0b2203dc45a82510ade1f6c04d890f0e8a270c52a8143033e02c411e8b3284a320f449e83591816077c12885e3111a1b2c412887d053a0e345088afa84a3055c446882510fa2c542098483023a1bf42538338848f24ec123807d071e302c2aa88a908f61a6c244889d0b22093412882e305f6018c36288c8848f01f42d8838f18162b041b98609159e00e4346868f12761a6c61d8a2b048e1164366835105a10e3e03e8979020216e42448228838f03fc4c881c714ad0e1e182874113110e1641e89a310f908a6120878f074101f6144807d18150546462808f882622644e3407d82a201f44e9824080fb2b140a8875d00fa023c429407d80fa2e9400b408f899e22d435e8359046621f45628825005220f434e8499111a023c3a8877f0ee608a443741518c8e05420cccb290331086e299803304361b9a19cc65b0a99081e43482e906721bd20abc2070b4a0e1c01483850b4a1af41ac8c33174a22342d388c102ae10021c4c05915950e1e10385a50d3a1694014849913a6139a1c2c4e709321a72103c207181505461d0843902de05421bdc429071625ac2124115823a2aa42a483c107c604521bcc8890b56227a1b9c6c90d9613bc16843498cf219dc1f583e914290d0e249885c847b037c16c40b98da6183404b8b19124a23042b783a1144502de10e823d006502be05b80af001612f405c80af0876131c1a48a2282f310ec2918343175102de057843b016e0ee42ba81791716068457281cd0acd08f61818960821b00ac35f40af817202bc11e8907060607ca057c373120e10ec086810b009602bc0bc4373920e02e4017843b077a043414d85bb016902be05c829503e60ecc26180af004502b605686ee86e3185c4bf8ac286cb2134217884e86b71af41acc8c50052231a1a7c837107220fc42188150d6e20d21a2c70511890cee0728120830f21ec0c38876866b112c46585a711210cce201853a8573094415c824c861b09443c5824c85ff114c00f8354859f24c458f82b9861a01da15bc69f0d42123c2e141b98bc20fec1e840c78d5a133453886c3095612b40dc83c3018e15b2154c51f10a10a2e01782ca84e3032440542618c7215bc2cd828b057108de10e891882a31a2c17f414d82a20534138415180ba09c40a88496846308745c941fd842a0b3c1304101893a25e206cc439093a2c1c26a810101b106de1a78452830b1c1c081417f8ade0dd42d18471084e11d20a5c56f0c4d032606487fb0086037445a8545115104b61fd85dc8087010c26040c99192010e021873f0259010e45a87fb0d261abc15486c309922c4c1e585e3056e09f43f5814b0c9a03244b9820f0056171443e88a90ada06dc118804d0caa010c119414b916a052c3fd86930d5e0aa4361827d0fd6132458985e3115223044628c1f0d2a06145958ba5046e22344fc8a7b1139052e3fd86930d5e0aa436184c91626178c13e88b50fd622a460f843b030a0d6a096c87d019304b432687fb0c361dac174868301922a641e58693041e013c38687d90be61714015412d8ff62a6430d83cb0ed60ba434180c90d26083c02782a912e60e140fe87090e3e1c343a18037009a13241138a3b00a6096c497812d029605d40bf41fd8d2608bc1188259025a07f2198c34f1456115a194ca9d185d0c9e10a843b121d089622a8457044a0d52190c6f70d9102be48680e301be02bc1dc8be685ef002c2bb82f6863f072406f8022862b01dc10c408d823a097c046430b80aa1152177ca23043a2a741d081a905ee25f417742f9837e1772082c105000d0bde2ed85df07fa0eea177ca4f059504de09b865c85972ef41494125800a232207fc26f059e0ca419880ff11ea049215cc6e30c061b92131c889103e267c43b41df8c1a077c131849b051b1b8c372830b021a1a7c019824307fe1682047c25f001e16b408e848308261cbc3c887bd011e0e24445804d137d0a2e1ff86e28497220444888b9111620a201ec439091228ec01e8456822b120c379811480c301845414095892a1a84275837b174e025401c420b81ba082c139899111fe06f4123ca570792071c2f841df89362b540ef85b904c5077e123860d0dca0c143718371156e0bec17184f501ba092c0ef886910fa231445a889d111a214c3aa840d09920a2c3bf41df8dc6103c1b8803307fe170c120858b074103f610a80fd03be0be430e4247848e230c46382630b7220f4125888d051a126c13182f7118a184c30a88a90596037415c8673127a22d44ba84cd0912227456589e10f721e843b2806313190b2e06e848311690ae606e857b0b4a22d40078413099a)) (q (ReplayFast.packedGroup 6 0x235401c41e1962a19720ebc2cd057e055a0eac42f113907360f281db11d1071e3d58218837f0dbc47789e70b6e154a0d5c13102e5037e345821500b2272411d80df17d21e6416f8a1f0c7e06fc1a385de814f0c1420b403181ba18bc50b8031014d0236007808c8347254457e82770b85067e269832a833b191457e8ab70b262ea204ac19d105e212442880950831067606487e102ce195a0cdc0310dd50626016830912c1061606a8102830710ec433416987122f920b3c671138e20d2060c4ef14ae138448480c10339057e345845482af09a44b282f3030a0c8a0a5c499043a2a7421c814b0e4a0ad41b58367185a14dc016830302d104ce10e80e10ade058c3a285ff02de06a4596411984f6184208bc439091227e43f884f281ff04744f940fd8f921e8436f40fb860a1c2c3b1810b02d102e606e802905f61d7c49d86e506da2adc23581eb13b902a611a8b72806300c401685328113075c204811880930d7c02440838fea21f4454811d0edd01f6014826503fa03fc0c180fc809b2254349884a8037006c463801b18160854132807d1182045c0418157073e19e433b8825111a013404488b501ba066c4648097113a059c50388a909ea216a044c8c5111a2304605853d0152016445487f5011222743bb8652811314f402c87f5111a10e42448b4312ea00f443e888b0f76282c5288089118502a6462853d111a230460588c9017229ec21d889d0d22254c01e80a9011314d4194404d904a302c10a8265118203ec46480cf116a120c0af889d087206041f888670d22310c43e883d118618a4026811d001e018c044872d0e4e1f2c099415f8cf219dc33a84ff0eb6240c16940fb904a302c10a8265118219e433b805901ba2ae445a89510906227456580fb05a60e840ad82b8827f1f8c3ef87c90267250430c412f843e0c3208bc499003625e460540fb842a09943488c430c5203ec084cc2f10422da207dc077027a277a05cc8b50ce619d43a787f506e102a644688c30baa062445440a78dc619bc1fa8bb6814b085c0d487448107006c04140958d26133458d84e51091020e0808c0a808f09d43088353072e04ca00dcad50d7a0d6403e80470072006c16b88b50106232417186e70dca190455b889d158221f404d886905ce0b943ed829d09ea18342e281570cf219dc42988c1104a281c12d811d08fe22341a48a15174a23a419b8b150f2a0c741e183ac8107011c560809b0fad006e02382d7003501ee2418262803700e403e88c100f6020c0238ac10d7a01f40ab855501361f6c4548869053a025405288c90dca1b9c3208ab7003602e2052c6730cea1b6204ac1570cf619dc3398675101a202c3e4876b0b0a160c13f828107d20cdc0ea812f01522bda041c60d0c2e1b944644081974a223203dc01b008e2b0435e807d02ae19cc33a8555007201ec46486170db202e44078c33070901ee01c88b5008e1f6c04d855515821af403e8157073e01ec2078081050617f42ff83c90436037c01880830bc21a2c2ba845508b212644bb4083853a21a433d8675031e04fc47d81ab04fe01dc3b589d50ef220f4041840d10f9020e48d884881030be45b7407b8c1a1b843e280b880370f0c0238853158221f4412825b0bc6171435e85550072026c36488a9116a21a452b811d010606bc00d40478d7a01f42aa809500f6011c39e82e3014a2b5407d85e317421b2c36480a706b2230c454889d116a214c14e84c910d217a427b88c1010221f207dc0a500fa01ec02380950e7a0b8c2aa802903be1af40ab80b8819b07643f289c6817319e433b83591152227445a84f7118221f44128a07111a2e9441e88cf1645029603e807b008e025417d873c808f01ec04a802900fa30cc57e87c50b862adc02384a306e60bf414186090dca2ac40f0832c808f01ec02380a510f9011e3e2852f0a5a2adc2aa8029022e0c1c0f380a7050618240d182970526002402340a78d962e5436440a58d7a00a42598359186620f40fd85551152230c1d283a9012a22d403d87c5156e074427a895100fa19e443487550992295c0d78853053e230404087dd05ce1ea447e87790f06075a03dc0a5020200a404a807b091202944ba80e11866155403e815710d223240ef86730cea029c3e5880f0dae1b6432781ed09f221ea053c8c90ce618dc244843903be19dc2c1858506ae056c5048475021614dc1878b1e814b025403d8489186623242aa802903be1af403e81570ce619d41ac88c3115222d41d483a509f218ac40687c9014a24ec45a88c3107a19cc33a862b101e282c0fc88130dfe214c460887d07b62094437815f173a0abc3b440a58052122421c81df0cee19cc46084e30b05025601484eb092a02545d386c90072073430489b1159e0b6203dc8c90aaa00a40ef807d02ae19dc3398675114e029c0c883cd101a1f2405280e1050a02e431b8585118a21a4464867300f622b44408829108207ec36a88b880f7056c464826500f62c7c3d58109062902e61428029135d029633a802900fa0f3440986ff101e282c0c884990aaa077c35e815706b2230c454889d116a067c03c80fb107a07e442988c110fa0f6c58a87dd02be0f9c05c825902b621a405280cc833f22d42aa88a911861af4014835903be01f40ab8ba5107a07e442988c110fa0f6c412886f02be2e7415782eb0471) (q (ReplayFast.packedGroup 6 0x14c419281bb036503de45d887b117222dc41d85e50376050c09f889a816f2034405872b0ff607f4051c849105e205c425808d89060232035c80d10221e843de87651301000606988a9016e03ec000826704d208c44de87af02de0e8407b88b5127a23240a78a708003087405185b1000201ac2b78758800322a446486b301a602dc07d893d0d7a051440187bd0ff2028c2d88ac5038609f40918169116a1acc266800110ee07dc21780ee8003133449e8001102e28944264001899a2b1c41e889d118610bc000414594e21b0442882b110f5048e2d88ac5043a10e424480270b62254c18183010486048c01940a381a603ec49e80b71152191c0c2888d014610e407b81df116a0bd446240a381f6034c56a81c3030a191c46480b71152231408280a310f904160ef8167031503ee1328ad512a2236411440d38d7a2324454821d092a1cfc06985410f6221f405b883d118a03ec13287af0a5215f4073889d02a618340ef8163014a1d143058905020903ee4628541107a21f40fd80b711521acc42988f110021fe450589410146230c0ef80fb18522eac2be40a3816e08744878439014503ee462883d10fa07ec46181df1852172427381bf1139034e39f801f01a502de2f181630055028e32686bd1152087444e80a303be058c487860b0742269c10b40a38972202c3fd8a9910a501fe182895901f5000653c86ad0c360ac412c87f913ee25043b88621000212b4255807f039a028c1d581450de100be017802d016d06e64be890b0531063e21c8a23054e15d46168c2b0e4906261908044828f00a40ef81ff0aaa087435e80390d9e178c082818f0b9a220446988cb0ab20cd45d28840820b0414149400b801610f43a2834108a61e1422c40098aaa08740a38a5709e2030416387450d9615e40e08299051600220a3c5550d7a00e402288a7114a00a40ff88c903ae18ac0c28ad5043a038436482b30bc618240a3818906b501160148044836f132425b88c90d7a00e42528133036e229c1ad88a50a7e223435988b511821b5c40680fd113906de10e8a9d087227e415386a683670d5c5ec8ba9114104ce11b81328317077c46484b91139051e24c8647028e116a0c4c1df101a1f24464816703862f420b3c80f1416059c45a41858b4a1a7c34e826b0932139a0a3cb3d145615e43a2409f94ae027a096c995130628fa091c3770bed030627880c0820f041c0c4405385f6262c0858052813f0e840db809e823308741658115830a0a6a068c2f3129a0b0c08188f2818b088c31140bd810a0c7c14c40ab8bbe176c05e83fd1689027e1d0845308aa0d4c02b802280ff1acc50686f900fd00de25684ab006e0eac1d2870080ff0ac4248858704561a1c3408211095a12ac4fb80c507d601fa04ec5bf0231014e39c875e80031aa40e6871d0e66186c40187bd0ff21dc43ff87610db60bac0ed82b10d2601fc0008211015608bc11684af00a6051c08a407f8c361fe43b886a90db60bac0ed82b1039a1c5439986ed095a07e403f402783ea1154013845680ff134410980aa804f0f6427980d7122900960d4864b149e0bda00fc87d1182086424a80dd1192089c35e8695004a1f4434e821b003e009c434821d153a01fc34583a105de06a42fd86610cca06e427680d10ab901fe10e8a9d0436235424a8a2305fe13a42768b7515b617ec0d08457010a0a6c14c8303038a18b41ee40278192202c01383a2803f009446a84950d3a1f4406e88c90d2a089c21c803f003e2b6c19e8a23141221a427a806d81922372012c21901ba232434a821f0d26009443482270d7a01b4345843b07420bbc0d4860b134e276a036c21901ba232434a821f0d260094434821d153a1af403f889d092a089c1538a23013e048c27a812d013a22342e1821b08aa0d7c15588a90b5e20941718481058a24e4036412381ba12544648695043e1a4c0128869043201fc10e8a9d054e288c04f889d02462524072888d0b8622a4013835f05560274412834f08a612041a5806d0a8606ca04fc8c9113a3084013809e8247087411386bd129202fc013809d08aa015402b85af060600cc091841c825b288c153821d153a037446486950562125434982270d7a13d404f80bf013a1154229820300ae16bc1a982e30606008c5008033066606842f1812c813b13245ba84db0c3607cc04e87f8813f1aa40508c21008222a40af842f0992142c30d407f81ba232434a8693004a21a424a822701ce10e404f82a7043a01fc1b38a9d0066062c39280bf010a0fbc0f88550843f12544d48495134a0374464869504320ac444680e7113a09ac35185a5043622a4013821f068a0874454842f06be1a543548693044e1af4406880b0f421f243fd84670d82018c2f188c513aa0bbc30b8382843f1aa4434827101b5086e26d87ad14e610ec10180ca8433037446484950d7a00ac54c87f91282230434a821b134a170406e88c90e6a0864013421b91820374464802b15321fe44a087ff0f92089c10d87d10a29086e07288c30c322f4210ccba501cd055e13482f302ae093c12682bd0206130c05f8172842f192c0d48105820a0a620feca0d10f903ee07d84b681df25043b886db0dae076c25584ad01de0fac17841f9806e031405541ed83be27d408641e7966a09a425b823112ca100c5a941e58b8605b43aa4039918e) (ReplayFast.packedGroup 6 0xa6c0f9896114b2066a035c001043a1d141d08009060a079c06e8963049e09b40fa8a3b08b20d0425b86e5016a080202dc001001201fc182821d00aa016c12a816b0276251406a871b000d016e000800900fe0c140f3821d00ae2d0458f826d03ea016c51d807680b71ff40858bae80af04e408a813a80ab000403f80dd1152231c35681e7043a15cc0b78b43168205a41368387053a00ac45a8041005f1de44374009860a037437284b70312026c0ce8643040214e452f84bc8003087400088c701c201ac3a28009026615c4017803f00aa021402b86cf05320a540e0872080af000446380e100121804017806b043a1d142b888a9005204cc0ef88c903ae015c44e803f0972204c37f8039053a21ba02ac3a10566116201fc3a1093a0c2a017c001118e13c4264803900ae229c01480090266077c10e806b0e8a15c40eb88a911921acc44e842f0972202c3c184ad014200bc093803f04da0f1402a849d013100fe00088c70052002409981df00ae227401c88b514ae06bc26488c9115209f402d803e80af0004463821d00d61d14004857102660e8401c848900ad016e00088c7001204cc4128039116a087403587450ae20e8423d847f113a015e616892908ea12f416e403f89f210bc35984b910221c6425584ad0f7a29f42a48547018603a41e08b3080130004463803f0912026c004403f98620004463803900d6016c1d081d701c200a445488c90d6608740aa85c3158a00fc54e80a5031e295c22a808500ae2fbc05f8111127e0a7417185ef0d6100fe10e874501c215e41a0803f0011016e10e87450742075c0708029174a12640aa809f003a02942bc833100b60022052c2c70bfe06840e78199041901ae10e8001118e03040eb8029007222a40528133146610e4236806b118a00a42738723020901ae00088c7014a28cc2b9813300d600a42db836914360c042ce811917e50296035821d0002231c01480391152232435980a518662e9413588a5114e14c4126812f017a2ef4562880d101616943e4878301560ad40d481b7085a27b40dc40ab97a22322052c0010072232445488b509f2230400088c703ae21f40358001118e232445486b300521a5405e80a501a202ac41e40a5901e282c4058713043a030407086cf014a17fc2bb81590189034610e82c9050e040c12a40bd926618aa055c06b0002231c07080ab0aee181c4e180c48157000446380e1005222a446486b3043a18ac405880f10261c4c50586ff014a0a74055829b05c6214c12c8b01118902ae10e814116860022052cbd7043a03040eb80290d9e18240a3406b8002231c0eb8029007222a446486b3043a056c0b7813d02720594348842d0afe10e4452800d00d624cc055880b101e178c48587831416181c05084b1073e17843068b2306b101ae2fa800d86b223042d4883c80030034000821d00d6256c0ab812a80d70034068893d04d208c40ad89650002034c45488c90e9e22d4266806b12a616941ed80718872087454e82a7185901ae134896505e60c4446486b3043a09f4452889d03da10bc54e80ef0ff21b0c14e864b16ca0c8a006c00101a622a446486b3001a1d3c43e88b5099a2b54412811d00d6227423f85490f721edc3da87a10ff625043ba8a0d0d62018c4cc885280d7087406980010d7a00343a788b515aa01ac54e843909122bf439282a7186225e42e1836b06ce009c1818536801b034c46480011152003445a84f900d7232460688a911921acc0158041101611da020c7fb0f06133453886790047006c255401788fa120c40f400d8002034c35e821d153a029400682ef0aee005c527804106a618941e986a70a620df40118293052a069c5b2893e80470c0c18080228083005c05286bd001a0bbc2bb868b043a2a7400080d312da01041ca8453004e00fc1ea83cf06060c04298837d0045010635e80d3014a25b400b8a4f001a0bbc2bb868b043a2a740008489093a14c41be804108b202140fa80bf05320c0c01985d70ba6048a020c49d0912008410e8a9d07aa0f3c020806b04d61a6c214406b843a2ae454a40418f6601c405f80238c5a2a4200bc0a50d7a003417785770d16087454e80d31192000445486b301ee22940b4811712da1fcc23d8041093a005c0118459099213cc06b80e317ce0a5403182e30d8a1b6c035889a8047087454e805717de008c54a81a1040a16fc05e818c80831fcc10e8a9d04d61a6c1c5837b038a02c40d082990082116208bc0a50d7a0034177868b043a2a7406983551796021c5d28499158a2eac0138303060218b4019841f073619ac5b6831b041103de10e8a9d0002034c35e814b0d4e045a006c0a5127a087454e86bd01a6232400088a90d66178c2fc85fb028a1fe44a0800d029625dc08b400d843a2a7446488a502d224cc36d8745001a0b8c2e7829a814b099404380f7014a17e454081ca81ef087454e800101a61a2c2bb8c3f10ce00f40a4853106fa2a0407b8071143218b41d881238836101207bc21d12c60a1c5f340a5843a1a44052897d177a04644b140b7919222a44f780f709f2133435e8ad50d2a1cd440887bd016e092c46940b78d7a232445489ef01ee13e434a8735101a1f242668ad50d6627341ab812308721224259847500c602da091c6bd119222a44f780f709f21a5439a880d0f9227344078a0b069e)))) (q (q (ReplayFast.packedGroup 6 0x2601d84cd000e05a407d805d1126207443a883500121044015405d8076133402dc8bf1189015e4638059000e03ec13980250d41004e463800700aa05a400088690d5e040407d803b1192229400982730d42293443e889d08f6036c44688110f7a231453d81d880ab03ec4a88afd04e6002c2e1401381f604040c188c701f6229400988c8809b0e4c4d7404b803a1f94004404792821e4c43e401d89ce00744464013800221a40038012806316c40184045842a1efc0848a94807f24c416781c6807b1a541f38617187900ee00388b48073230402c8007000221a401c8837109a222440f8379053e120c08e803b11421b740fd827915f613243be86fb0d9100ee02c8007000221a401488c713c605a40bb4039800221a402c88a90d7613dc34c8039007611f41af803d118a205c01481ef118d00f602c88a9023a0d6423e8780807713dc00088690d76224c425881d00520a7c23f811d118e013426689f28073016445484f7000221a435d8039118e0a8c26688bf103a013423f80fe807319344f780591152223432684f7085e11f42ad8413117e1e8c05484c91416047436485e3145100d600587368067002c13282b6805707ec0008869173a1ea417182e9053a2c7c46489c911f206aa013cbf701921de2005c00b12a1004e43e88b5107a20943a78c108017099401488c7000e00045fa8c0b0016214442a801300b222a43f589510ffe09b4079872b0076018c051400b92a200044348029118e0324394887d000e09b4079803b00c622d441e8825011a2232003c0cf0072002c3d880068017002c0158027050a039c44e402b80161254000802b050a00cc000886901ba232424a800b0056284c43e8285111a22a401a8481104a08540a6403585d21d9c40687a1111a2c0c460402b8016009e3008026801721f4462802b0016039c00088690072037446480351152227415182e90ece204c37f891e806b00040058495006710ec3a484db01961eb2015c87d107a097c570400b892a00e435e8001001600ac43e883d04be209410a806f006a01745bd81c9008e116a015c03901ba232401587af10fa000443488c505460ba441e81fb11820c5c34a8097187900ae132800b80721af406e8001004e002c0924027800e00e2010c877030e220443f8883103621d42178ae8803f1e7c2ad401d88260782005c7b1163a039a004c5470a92104c2894007803e214a000c21d0002016421d80af1192001c54e8203056a138426d84df1716308446382bb034221f445a81f3017e1aa414c8ad505c600cc14e8a81104a064c4298aed1139001e000821d0aaa0024132826904da00840fa800703e62e2c2a5400780021554463821d08761a4400e800904d209b4132802103ea00f4539816900b224f400381ff119202cc3d98255027a30842b88341001622940b98457099222d40ee81eb08f61a6c20381ec8043002413280010aaa231c49e801d04da09a400381ff043a10ec3488059119202bc17183010066009c059808514e600f40b4802b08aa002c32a80750d3630841aa8ad9139e00841e98429076e02ea015c43b0992137c0868adb0ff2200c22b89410f7a11ec36d86971301009e2aa88c7127a07fc02c88c902f212a426484db02d200fa00ec0010932046c00e800904da099421d8027167a115c01580450b7a0bb2015c0010aaa231c02c800904ca09b424c811b003a009c59e8a7303fe24f410e843b0d22057c264810d10021f540a0813d146604a401581af0ac62324057827d0536012c12a82930f660a740e28487116a0694019860d03a20154281850111d21d5c0ca85cd1185015649e8c0d13ed01160008555118e0164004826504da126408d801d004e2cf453981ff127a087421d869102be132408687f9128228cc5d588c905c62ef41228ab508e622940b486da804f0024132826d0932000421d811b003a0cc45d5821d0d2202bc2bc8c210b6e07cc180824500662f9c25484510739002604389510002087421d8691001212543d685250d4500260008555118e05a400381ff043a10ec3488059119202bc00485730ae20904610893d004e0b8c18080330952132401fc10d0ff2250456386da804f087409a8960801300042aa88c700b20cec003cba504d6000434f85bf0b721752000c21d00020c14003826b13d612d4127800912c2040c00e80d51109002600488c70002079c182821d000e09ac12784b5074228c45d280dd153a01c45b283c517de2624013802508a9009e07184f307b2115c012c47b116a209444e88c101062232004c001060a001c518809b0089001e0008305043a002400380250dca12dc52b809b0806041c16388450065009600383a10012000418281e701ba0874058802501c600fc58f896302060a6c0f18173121e2582012c305043a03c44c480d7020609540f18173121e06b2003c009000201fc18281e701ba087406080b1004a0154013803f13121c6c06b8006807f038c170402780020c1410e8b1f00ae258a012c64b0aee06a4496400980020c140f3821d0012016c01380a70c96130c0d4890101aa2f244b189a70049009e000821d00b62a74004830503ce03741d08745007e243c43381f5004e28ec22c84990d722b6c0b98a4f070d016e000830501ba087402d874500d601dc616834113f101de1d0807716ca1ecc1a0809280ef) (q (ReplayFast.packedGroup 6 0x155446380591192002c1bf8009000221a429e8019003a0f34601801f8086202a00ec01700160dfc2ea8afc8033005c29e800109ea05a40088afc802f001c00f88c9002e2b0405c40179152004c46384cd002a14f40b4800b06fe001c00f88c9159e009400088690042005c00c8413117e0072010c00704662ae4075401f800e007c11985a500160dfc0098029002a2b0421588a909f2002421f401f801a11ec00a842b0da6004c29e800110d2231c00f8ab91849007e00988a9099a13e4005800110d2005c00c841314f600762b5884c8033002c000886910b22284064801e802f22a400984cd001600044348855113e233406487b70ca50056244800c802722d439f8006801b24ec003400b800e06444464009800221a435d86b514d5001e00b8007067e00344604007804200344608007002e002c004800110d2004c1108015118e2fd442980c9005d005600b800b0442004c00a81bf1192122401d800110d2006401181df115213e400e80470fbd008e21c84890ade243c61d837502fe092423a4019801205ec312848a801b00341358951002d0036006837f0af60062006c00d0af61a54464802b00321a0433f86730cfa0024013844510fa005c02c88a900160024003800110d204dc01389370062231c2908b830eaa13244298825107a230c14f80230ef61de43b08783145e08bc02880368063002c004803b000e00045fa85d90fd500ae00b826b13ca2232006c081001200342bd8c0b0002231c5fa800b0076001c603805911521fac40286ff003221bc013c017000e2b1406c8391129d006601a8016801b005c61986bd001a0024000886911920d6443e883d007a214a006c6bd002e30cc2bd800d00160024000805911522b5429087c50eaa13d426480190043002c46240198016077c004800110d200ec003883d0af62f5c35d801910a6083c010802390fa0a7c43740218ef61de43448783004500662228853086e10d433c887d053e07ec412886f118614ac3bd831d0ec2179c0288b36802f002c004803b000e00645d280130042005c4248073109a2164154884b08fa169c209802711922cbc07e8312804f00ec004800b10b2104c426847d000e0aa4424805906ca02a408e81bd102d005e00588c5003206f40108019174a00ec012801700b222a4013889d111a10bc209852b0151009e02c80071595005e010801900262e9400580090076000443488c9114a005c35a80271152138421d803105aa00aa018c00110d21ad401d881d10ea222461c8290804f000443488c90d6a2294005803b09f200ac40e806110e9008600c80131181006656a887d0012214c01d889d01ea006401380211079009e005803b000221a446488a50a2e2bac1034021913a0064005805911522094462803b085e0004434829f01ea047423f8afb01f202243bd87790efe1d343d080c90f7a23041b1849f001a03b434c836108c20194380815d02f9006600088690032232400580090076231444e80f50d2e20f443e870f10a500663238ad50032001c000816d007600942d2800b0012001c000802703ca132444e80f5004100960128033103d009e00581df000221a402c88a90d76002400388c7118a303c04a402588fa015200cc009158a002c00082610d3a11ec00c828d0c8624dc5c187550992008600581df0076012c46240198016077c02c88a90076001c46388c502d21334025400b801600642d8896d15fa2ae40184019805200044348009000e006461288c90032002c2d88029118e002401d800110d22b1457e869703ee213441b881f01921de438140198016004e0048600801700a4009800b013a005e00b80071192002400088c717ea21a4357803b18622e9423d848902d200644248855102e212c426834305d204743ad835f101620443c086790d0e10cc2b287fb0ed61ef403382ad009e0a0404580ac80330004434806d10f9005e4648c330855002e0038013119200a44638009000221a400580170d2a272c42a8ac5004d005e0038013005200240008c088017001c00988c90052002400088690b7a3094005842a802725b40098489093a2ae4004803b007221f2009c96d0d3a16fc0058009007621f456a80388013002413a80171166004a00bc00901f60134009c009000e017c0de8018801300246198009149a004c07d8021114a00040ff88c90012009416d88110f7a20343e487a1012200ec0038325058222a44468017113a2c0c0ec4025800e05a2010c0090122004c0ff80fb0076001c02c88a9149a008401288c702d2133460780410f6e1f84555811d0a9211fc019c483111100960098009149a077c07d800701220164454802104e600ec4e986a10b4a11ec5d085e3113a03d4012888f019a2332012cbd701ea10bc2d94009807e231c004803301f6024402c8007001600944bc403381f6024407280fb0026024401f88c70012002c0038120801312cc0198007007e002407d8001118e004c0488265042a02dc144863b002100ce07d88c0801303ec46080591152231401f88c70076133404880fb0026001c00480330042222441b8279103d002601f88c700761334048845d01ea002445f805588fe207201fc09101f600a40f4401381220b5c009402b8c2e036c406881101fa1ef403d881e8027015408080fb0002004c02b826510ce011401f813101bd) (ReplayFast.packedGroup 5 0x6c32e81b5118e074c0894011801a00440018007002e23240028a0f001610bc4548555118e22d453d88c4802f001c001826f00b222a4217895111390036006857b000a001c001826f00160dfc44e89530b860034008cc331139000627a80070006283c137800102d2254c008874e801b01e40038003141e09bc005845d09020d7c34c8017119200341718215049e018c23187a1101a006c0b48005000e000c50788c90016002442b80191175006e0038003141e01f43c34019800a268446340178af60164454800f118e004c26680070006283c22e8169000a016c005400f8006001c1058786801b002c240845d000a001c0018a0f0012003445d816910ad003600580090eb500160028029118e001c001826f137a29340c1812a800b001c001818111520754003800304de26f446080070006060444e8005119222a4003800312ea11ec3c385a5141e00a4463818102d209bc4de800b15aa29343268b0300921e7c3fd8783008a04bc0ad82d3116a19dc0634005800e000c56a8a4d0f0e060450780ea8007000c003895d0006001c53288c5001a095c39d88b5001a095c005837f09ce00540018007082600142aa8ac1159e1a844548025107a003c46488a700321534087801705c6006c0168171026a244c1294017802a002c1bf8007159e00942098ac104ae1a842aa88a9119200642a681df002e13241888009000221a41cc880b101e1dac50589c70bc6214c368820f04ba0a7414080690f11006e0cf832e8033077c3da89410972214c12e811e802f0dfc01284130a8e1ed4429894104ba12e440f400f802e001a002c01500160dfc003800110d2231c0028169119201644548acf099a009400c400d802a002c0008869001a11ec24a800f118e00140b488c900b222a445a8413099a00662b487e6801f003424a800b06fe139c0038ac103be003c33b801b116a230c00c85e306e5006600580090b95003e0038ac103be003441e849d092a11ec005837f09ce22d40078852802f08cc17d812d0dca1654029400f800221a4003855511520054005889d104a10bc00783730bc6271c3f18761054a2b2c00589c70fc61e34209800110d2022404784cb0699000e00380170aaa302c02c8019002a22944ad800110d2007c00e84db0005007e00380170032256c2aa8059002a22940008869092a309200ec0170876002c1bf8001075d006600c801f003a001c005837f0345007e00b800b06fe001c5678495032d007600b8059114a05a400e80590aaa231c464800b0cbe227200ec01700b2155446388c9001200044348adf10a2007c36b4019802e006445a800b06fe17542674019802e))) (q (ReplayFast.packedGroup 3 0x14003800304de0b04294400d80060c9c000c0011181002600380030302001c0018a0f02d10006002800b06fe15ec00081750b8608cc0034001800e000c0008009023e25d2004c0010012232400288c5000e000c507800b001a22a42aa823f118e29ec411400d800200244648005118a001c001800b12ea11ec537400980160014462857b000e000c507826f00b222a45678975001e2544411811f118e05a426688be8003001c001826f001a00440008059115210bc0d840018016001c0018a0f002220ec002884308260dfc1c0800d0cfe1a1403c857b0012232400086170dae0d74406880f10221f2450587bd0b0a) (q (ReplayFast.packedGroup 1 0xc46c8ad5002a002c1bf8013004a00140ef800d115200242738007118e303c2668150800f000c0038a0f02c223fa006c43b0006085400686910002) (ReplayFast.packedGroup 0 0x280010ade000c56a80150f1e08543a240058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835470 : (runProg 6 (evenMask 217) (s1835470,get4 s1835470 0) p1835470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h60 h64 h91 h106 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1835470 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1196,(R u71 Z2003 71),Z2793⟩,⟨⟨Z533,Z4097,Z533,Z533⟩,Z1451,Z2232,(R u57 Z2922 57)⟩,⟨(R u71 Z721 71),(R u91 Z1571 91),Z2390,Z3341⟩,⟨Z977,Z1820,Z2613,Z3619⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4023,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 (R u91 Z1258 91) 121),Z2045,Z2820⟩,⟨⟨Z580,Z4128,Z580,Z580⟩,Z1484,(R u124 Z2268 124),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z768,Z1615,Z2418,Z3417⟩,⟨Z1039,Z1857,(R Z2645 u123 123),Z3719⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4043,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1351 91),(R u121 Z2102 121),Z2847⟩,⟨⟨(R Z631 u69 69),(R (R Z4147 u50 50) u114 114),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1512,(R Z2325 u125 125),(R Z3180 u64 64)⟩,⟨(R u65 Z837 65),(R u65 Z1676 65),Z2437,Z3491⟩,⟨(R u70 Z1093 70),(R u6 Z1909 6),(R u124 Z2693 124),Z3764⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4078,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u91 Z1402 91),Z2193,Z2886⟩,⟨(R u70 Z677 70),Z1533,(R u106 Z2361 106),Z3257⟩,⟨Z911,Z1760,(R Z2487 u128 128),Z3566⟩,⟨(R u71 Z1146 71),Z1958,(R Z2752 u125 125),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1210 u72 72),Z2016,(R Z2802 u114 114)⟩,⟨⟨Z549,Z4103,Z549,Z549⟩,Z1459,(R u124 (R u106 Z2252 106) 124),(R u57 Z2929 57)⟩,⟨(R u71 Z729 71),Z1576,Z2395,Z3375⟩,⟨Z1001,Z1825,Z2618,Z3652⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4027,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1287,(R Z2061 u72 72),Z2834⟩,⟨⟨Z599,(R (R Z4133 u50 50) u114 114),Z599,Z599⟩,Z1488,Z2280,(R u57 Z3106 57)⟩,⟨Z792,(R Z1635 u128 128),Z2422,Z3433⟩,⟨Z1048,Z1866,Z2654,Z3733⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4050,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1362 91),(R u121 Z2109 121),Z2856⟩,⟨⟨(R u6 Z642 6),(R (R Z4152 u50 50) u114 114),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1517,Z2329,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z856,(R u65 Z1685 65),(R Z2458 u64 64),Z3505⟩,⟨(R u70 Z1100 70),(R u6 Z1924 6),Z2710,Z3787⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z4083 u50 50) u114 114),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u124 (R u91 Z1408 91) 124),Z2200,(R Z2907 u128 128)⟩,⟨(R u7 Z691 7),Z1538,(R u106 Z2366 106),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u91 Z933 91),Z1775,(R u57 Z2505 57),Z3589⟩,⟨(R u71 Z1153 71),(R u7 Z1971 7),Z2757,Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3885,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u57 Z1225 57),Z2025,Z2808⟩,⟨⟨Z556,Z4108,Z556,Z556⟩,Z1468,(R u124 Z2259 124),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z745,Z1587,Z2401,Z3382⟩,⟨Z1013,Z1835,Z2624,Z3658⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4034,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1294,(R u57 Z2078 57),Z2838⟩,⟨⟨Z612,Z4138,Z612,Z612⟩,Z1494,Z2302,(R u57 Z3116 57)⟩,⟨(R u65 Z821 65),(R Z1639 u128 128),Z2429,Z3441⟩,⟨(R u6 Z1063 6),Z1881,(R u124 Z2678 124),Z3746⟩⟩,⟨⟨⟨Z433,Z4055,Z433,Z433⟩,(R (R u91 Z1372 91) u123 123),(R u106 Z2161 106),Z2863⟩,⟨⟨(R u70 Z661 70),Z4157,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1522,Z2337,(R (R Z3210 u122 122) u128 128)⟩,⟨Z882,(R u106 Z1724 106),Z2462,Z3514⟩,⟨Z1110,(R u70 Z1941 70),Z2738,Z3799⟩⟩,⟨⟨⟨(R u91 Z512 91),Z4088,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1415,(R Z2217 u123 123),(R Z2911 u128 128)⟩,⟨(R u7 Z701 7),(R Z1555 u27 27),(R u106 Z2374 106),Z3319⟩,⟨(R u91 Z942 91),Z1783,(R u121 Z2528 121),Z3596⟩,⟨Z1168,Z1979,Z2768,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4018,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u121 Z1251 121),(R Z2035 u8 8),Z2814⟩,⟨⟨Z576,Z4123,Z576,Z576⟩,(R Z1479 u125 125),(R u124 (R u106 Z2263 106) 124),(R u57 Z3013 57)⟩,⟨Z752,(R Z1610 u64 64),Z2413,Z3388⟩,⟨Z1032,Z1849,Z2639,Z3690⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4039,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1318 u122 122),(R u121 (R u106 Z2093 106) 121),Z2843⟩,⟨⟨Z622,Z4142,Z622,Z622⟩,Z1508,Z2307,(R u57 Z3123 57)⟩,⟨(R u65 Z830 65),(R u1 Z1655 1),Z2433,Z3462⟩,⟨(R u6 Z1077 6),Z1895,(R u124 Z2682 124),Z3760⟩⟩,⟨⟨⟨(R u106 Z457 106),Z4059,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1386,(R (R u106 Z2168 106) u122 122),(R Z2881 u64 64)⟩,⟨⟨(R u70 Z670 70),Z4163,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1528,(R Z2351 u42 42),(R Z3233 u64 64)⟩,⟨(R (R Z897 u66 66) u114 114),Z1748,Z2483,Z3524⟩,⟨(R u7 Z1126 7),(R u70 Z1949 70),(R Z2747 u125 125),Z3816⟩⟩,⟨⟨⟨Z527,Z4093,Z527,Z527⟩,(R u124 Z1420 124),(R Z2222 u123 123),(R u57 Z2917 57)⟩,⟨Z709,(R u91 Z1566 91),Z2385,Z3333⟩,⟨Z967,(R Z1794 u67 67),(R Z2537 u114 114),Z3615⟩,⟨Z1176,(R u71 Z1997 71),Z2782,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1198,(R u71 Z2004 71),Z2794⟩,⟨⟨Z538,Z4098,Z538,Z538⟩,Z1453,Z2241,(R u57 Z2924 57)⟩,⟨(R u71 Z723 71),(R u91 Z1572 91),Z2392,Z3353⟩,⟨Z990,Z1821,Z2615,Z3620⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4024,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1260 121),Z2051,Z2821⟩,⟨⟨Z587,Z4130,Z587,Z587⟩,Z1485,(R u124 Z2269 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R Z786 u72 72),Z1616,Z2419,Z3422⟩,⟨Z1041,Z1858,(R Z2646 u123 123),Z3721⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4044,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u91 Z1353 91),(R u121 Z2104 121),Z2849⟩,⟨⟨(R u6 Z635 6),(R (R Z4148 u50 50) u114 114),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1513,(R Z2326 u125 125),(R Z3181 u64 64)⟩,⟨Z840,(R u65 Z1679 65),Z2439,Z3495⟩,⟨(R u70 Z1095 70),(R u6 Z1915 6),(R Z2696 u114 114),Z3767⟩⟩,⟨⟨⟨Z474,Z4080,Z474,Z474⟩,(R u91 Z1404 91),Z2194,Z2891⟩,⟨(R u70 Z679 70),Z1534,(R u106 Z2362 106),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R (R Z924 u3 3) u27 27),Z1763,Z2488,Z3568⟩,⟨(R u71 Z1148 71),(R u7 Z1962 7),Z2753,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1212 u72 72),Z2019,(R Z2805 u114 114)⟩,⟨⟨Z550,Z4104,Z550,Z550⟩,Z1460,(R u106 Z2253 106),(R u121 Z2942 121)⟩,⟨(R u71 Z730 71),(R u91 Z1578 91),Z2396,Z3376⟩,⟨Z1002,Z1828,Z2619,Z3653⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4028,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1290,(R Z2063 u72 72),Z2835⟩,⟨⟨(R Z601 u5 5),Z4134,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1490,Z2297,(R u57 Z3110 57)⟩,⟨(R u1 Z795 1),(R Z1636 u128 128),Z2424,Z3434⟩,⟨(R Z1051 u69 69),Z1869,Z2657,Z3735⟩⟩,⟨⟨⟨Z417,Z4051,Z417,Z417⟩,(R u91 Z1365 91),(R u106 Z2154 106),Z2857⟩,⟨⟨(R u6 Z644 6),Z4153,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1518,Z2331,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R (R Z868 u2 2) u50 50),Z1693,(R Z2459 u64 64),Z3509⟩,⟨(R u70 Z1102 70),(R u6 Z1925 6),Z2721,Z3789⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u27 27),Z4084,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u124 (R u91 Z1410 91) 124),Z2203,Z2908⟩,⟨(R u7 Z695 7),Z1544,(R u106 Z2367 106),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u91 Z935 91),Z1777,(R u57 Z2506 57),Z3591⟩,⟨(R u71 Z1155 71),(R u7 Z1974 7),Z2761,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3886,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u57 Z1226 57),Z2028,Z2809⟩,⟨⟨Z557,Z4109,Z557,Z557⟩,(R Z1476 u125 125),(R u106 Z2260 106),(R u57 Z2953 57)⟩,⟨Z746,Z1595,Z2409,Z3384⟩,⟨Z1022,Z1837,Z2626,Z3661⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4035,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1295,(R u57 Z2080 57),Z2839⟩,⟨⟨Z616,Z4139,Z616,Z616⟩,Z1497,Z2303,(R u57 Z3117 57)⟩,⟨(R u65 Z824 65),(R u1 Z1644 1),Z2430,Z3443⟩,⟨(R u6 Z1067 6),Z1886,Z2679,Z3756⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),(R (R Z4056 u50 50) u114 114),(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R (R u91 Z1373 91) u123 123),(R (R u106 Z2164 106) u122 122),Z2871⟩,⟨⟨(R u70 Z664 70),Z4158,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1523,Z2339,Z3211⟩,⟨(R (R Z894 u66 66) u114 114),(R u106 Z1730 106),Z2466,Z3515⟩,⟨(R u7 Z1116 7),(R u70 Z1944 70),Z2739,Z3801⟩⟩,⟨⟨⟨(R u91 Z516 91),Z4089,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u124 Z1416 124),(R Z2219 u123 123),(R u57 Z2914 57)⟩,⟨(R u7 Z703 7),(R u91 Z1561 91),Z2379,Z3320⟩,⟨(R Z947 u67 67),Z1784,(R u121 Z2529 121),Z3610⟩,⟨Z1170,(R u71 Z1991 71),(R Z2776 u50 50),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4019,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u121 Z1252 121),Z2040,Z2815⟩,⟨⟨Z577,Z4124,Z577,Z577⟩,(R Z1480 u125 125),(R u106 Z2264 106),(R u124 Z3098 124)⟩,⟨Z755,(R Z1612 u64 64),Z2414,Z3390⟩,⟨Z1034,Z1850,(R Z2641 u123 123),Z3696⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4040,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1319 u122 122),(R u121 (R u106 Z2096 106) 121),Z2844⟩,⟨⟨Z625,Z4143,Z625,Z625⟩,Z1509,Z2311,(R u57 Z3124 57)⟩,⟨(R u65 Z832 65),(R u1 Z1656 1),Z2434,Z3469⟩,⟨(R u70 Z1086 70),(R Z1900 u69 69),Z2683,Z3761⟩⟩,⟨⟨⟨(R u106 Z460 106),Z4061,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1387,(R (R u106 Z2169 106) u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u70 Z673 70),Z4164,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1529,(R u106 Z2356 106),(R Z3234 u64 64)⟩,⟨Z898,Z1751,(R Z2484 u128 128),Z3550⟩,⟨(R u7 Z1130 7),(R u70 Z1950 70),(R Z2748 u125 125),Z3817⟩⟩,⟨⟨⟨Z528,Z4094,Z528,Z528⟩,(R u124 Z1421 124),Z2223,(R u57 Z2918 57)⟩,⟨(R u71 Z714 71),(R u91 Z1567 91),Z2386,Z3335⟩,⟨Z972,(R Z1795 u67 67),Z2594,Z3616⟩,⟨Z1181,(R u71 Z1999 71),Z2783,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3879,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1202,Z2005,(R Z2800 u114 114)⟩,⟨⟨Z540,Z4100,Z540,Z540⟩,Z1455,(R u106 Z2250 106),(R u57 Z2926 57)⟩,⟨(R u71 Z726 71),(R u91 Z1573 91),Z2393,Z3372⟩,⟨Z998,Z1823,Z2616,Z3635⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4025 u50 50) u114 114),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1261 121),(R Z2059 u72 72),Z2823⟩,⟨⟨Z590,Z4131,Z590,Z590⟩,Z1486,Z2276,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R Z787 u72 72),Z1618,Z2420,Z3427⟩,⟨Z1043,Z1860,Z2647,Z3722⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1354 91),(R u121 Z2106 121),Z2850⟩,⟨⟨(R u6 Z638 6),(R (R Z4149 u50 50) u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1514,(R Z2327 u125 125),(R Z3182 u64 64)⟩,⟨Z847,(R u65 Z1681 65),Z2450,Z3500⟩,⟨(R u70 Z1097 70),(R u6 Z1918 6),Z2700,Z3784⟩⟩,⟨⟨⟨Z478,Z4081,Z478,Z478⟩,(R u124 (R u91 Z1405 91) 124),Z2195,Z2897⟩,⟨Z686,Z1536,Z2363,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u91 Z926 91),(R Z1772 u3 3),(R u57 Z2499 57),Z3569⟩,⟨(R u71 Z1150 71),(R u7 Z1967 7),Z2755,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3883,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1214 u72 72),Z2022,Z2806⟩,⟨⟨Z552,(R (R Z4106 u50 50) u114 114),Z552,Z552⟩,Z1465,(R u124 Z2255 124),(R u121 Z2943 121)⟩,⟨(R u71 Z732 71),(R u91 Z1579 91),Z2398,Z3378⟩,⟨Z1003,Z1832,Z2620,Z3654⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4031,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1291,Z2064,Z2836⟩,⟨⟨(R Z602 u5 5),Z4135,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1491,Z2299,(R u57 Z3111 57)⟩,⟨(R u1 Z798 1),(R Z1637 u128 128),Z2425,Z3436⟩,⟨(R Z1053 u69 69),(R Z1875 u5 5),Z2666,Z3737⟩⟩,⟨⟨⟨Z421,Z4053,Z421,Z421⟩,(R (R u91 Z1370 91) u123 123),(R u106 Z2156 106),Z2859⟩,⟨⟨(R u6 Z647 6),Z4154,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1519,Z2332,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z873,(R (R (R Z1718 u2 2) u42 42) u50 50),(R Z2460 u64 64),Z3510⟩,⟨(R u70 Z1103 70),(R u70 Z1938 70),Z2722,Z3791⟩⟩,⟨⟨⟨(R u91 Z503 91),Z4085,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u124 (R u91 Z1411 91) 124),Z2207,(R Z2909 u128 128)⟩,⟨(R u7 Z697 7),Z1549,(R u106 Z2368 106),Z3317⟩,⟨Z937,Z1778,(R Z2511 u50 50),Z3593⟩,⟨(R u71 Z1156 71),(R u7 Z1977 7),Z2762,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4015,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u121 (R u91 Z1246 91) 121),(R Z2033 u8 8),Z2810⟩,⟨⟨Z565,Z4111,Z565,Z565⟩,(R Z1477 u125 125),(R u124 (R u106 Z2261 106) 124),(R u57 Z3010 57)⟩,⟨Z749,Z1608,Z2410,Z3385⟩,⟨(R Z1025 u5 5),Z1839,Z2627,Z3663⟩⟩,⟨⟨⟨Z368,Z4036,Z368,Z368⟩,Z1298,(R u57 Z2081 57),Z2840⟩,⟨⟨Z618,(R (R Z4140 u50 50) u114 114),Z618,Z618⟩,Z1499,Z2304,(R u57 Z3118 57)⟩,⟨(R u65 Z826 65),(R u1 Z1649 1),Z2431,Z3445⟩,⟨(R u6 Z1073 6),Z1889,Z2680,Z3758⟩⟩,⟨⟨⟨(R u106 Z451 106),Z4057,(R u106 Z451 106),(R u106 Z451 106)⟩,(R (R u91 Z1374 91) u123 123),(R (R u106 Z2166 106) u122 122),Z2875⟩,⟨⟨(R u70 Z667 70),Z4160,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1525,Z2343,Z3231⟩,⟨(R (R Z895 u66 66) u114 114),(R (R Z1742 u66 66) u114 114),Z2472,Z3517⟩,⟨(R u7 Z1122 7),(R u70 Z1946 70),Z2742,Z3803⟩⟩,⟨⟨⟨(R u91 Z519 91),Z4090,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u124 Z1417 124),(R Z2220 u123 123),(R u57 Z2915 57)⟩,⟨(R u7 Z704 7),Z1564,Z2382,Z3321⟩,⟨Z951,Z1786,(R u121 Z2531 121),Z3613⟩,⟨Z1172,(R u71 Z1993 71),(R Z2778 u50 50),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4020,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 (R u91 Z1255 91) 121),Z2042,Z2817⟩,⟨⟨Z578,(R (R Z4125 u50 50) u114 114),Z578,Z578⟩,Z1481,(R u124 (R u106 Z2265 106) 124),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z758,(R Z1613 u64 64),Z2415,Z3413⟩,⟨Z1035,Z1851,(R Z2642 u123 123),Z3716⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z4041 u50 50) u114 114),(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1320 u122 122),(R u121 (R u106 Z2098 106) 121),Z2845⟩,⟨⟨(R Z627 u69 69),Z4145,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1510,Z2317,Z3158⟩,⟨(R u65 Z834 65),(R u65 Z1670 65),Z2435,Z3470⟩,⟨(R u70 Z1089 70),(R Z1901 u69 69),(R u124 Z2690 124),Z3762⟩⟩,⟨⟨⟨(R u106 Z463 106),Z4062,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1389,Z2170,(R Z2884 u64 64)⟩,⟨⟨(R u70 Z674 70),Z4167,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1530,Z2358,(R Z3235 u64 64)⟩,⟨Z902,Z1752,(R Z2485 u128 128),Z3563⟩,⟨(R u71 Z1142 71),(R u70 Z1951 70),(R Z2750 u125 125),Z3823⟩⟩,⟨⟨⟨Z529,(R (R Z4095 u50 50) u114 114),Z529,Z529⟩,Z1428,Z2228,(R u57 Z2919 57)⟩,⟨(R u71 Z717 71),Z1569,Z2387,Z3337⟩,⟨Z973,(R Z1796 u67 67),Z2595,Z3617⟩,⟨(R Z1187 u8 8),(R u71 Z2000 71),Z2787,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1204,Z2011,(R Z2801 u114 114)⟩,⟨⟨Z542,Z4101,Z542,Z542⟩,Z1457,(R u106 Z2251 106),(R u57 Z2928 57)⟩,⟨(R u71 Z727 71),Z1575,Z2394,Z3373⟩,⟨Z999,Z1824,Z2617,Z3645⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4026,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1269,(R Z2060 u72 72),Z2833⟩,⟨⟨Z596,Z4132,Z596,Z596⟩,Z1487,Z2278,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R Z789 u72 72),Z1625,Z2421,Z3432⟩,⟨Z1045,Z1863,Z2653,Z3724⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4049,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 Z1356 91),(R u121 Z2107 121),Z2855⟩,⟨⟨(R u6 Z641 6),(R (R Z4151 u50 50) u114 114),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1516,(R Z2328 u125 125),(R Z3184 u64 64)⟩,⟨Z850,(R u65 Z1684 65),(R Z2456 u64 64),Z3501⟩,⟨(R u70 Z1099 70),(R u6 Z1920 6),Z2707,Z3786⟩⟩,⟨⟨⟨Z481,Z4082,Z481,Z481⟩,(R u91 Z1406 91),Z2196,(R Z2906 u128 128)⟩,⟨(R u7 Z688 7),Z1537,Z2365,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u91 Z929 91),Z1774,(R u57 Z2502 57),Z3570⟩,⟨(R u71 Z1152 71),(R u7 Z1968 7),Z2756,Z3830⟩⟩⟩,⟨⟨⟨⟨Z161,Z3884,Z161,Z161⟩,(R u57 Z1223 57),Z2023,Z2807⟩,⟨⟨Z553,Z4107,Z553,Z553⟩,Z1466,(R u124 Z2257 124),(R u121 Z2944 121)⟩,⟨Z739,Z1584,Z2399,Z3380⟩,⟨Z1004,Z1833,Z2621,Z3656⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4032,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1292,(R u57 Z2076 57),Z2837⟩,⟨⟨Z610,Z4136,Z610,Z610⟩,Z1493,Z2300,(R u57 Z3112 57)⟩,⟨(R u1 Z804 1),(R Z1638 u128 128),Z2427,Z3437⟩,⟨Z1057,Z1880,(R (R Z2668 u50 50) u60 60),Z3739⟩⟩,⟨⟨⟨Z424,Z4054,Z424,Z424⟩,(R (R u91 Z1371 91) u123 123),(R u106 Z2158 106),Z2860⟩,⟨⟨(R u6 Z651 6),Z4156,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1520,Z2333,(R (R Z3209 u122 122) u125 125)⟩,⟨Z876,(R u106 Z1721 106),(R Z2461 u64 64),Z3512⟩,⟨Z1105,(R u70 Z1940 70),Z2733,Z3792⟩⟩,⟨⟨⟨(R u91 Z510 91),Z4086,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u124 Z1414 124),Z2214,(R Z2910 u128 128)⟩,⟨(R u7 Z700 7),Z1550,(R u106 Z2372 106),Z3318⟩,⟨(R u91 Z939 91),Z1780,(R u121 Z2525 121),Z3595⟩,⟨Z1158,(R u7 Z1978 7),Z2767,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4016,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u121 Z1249 121),(R Z2034 u8 8),Z2811⟩,⟨⟨Z575,Z4112,Z575,Z575⟩,(R Z1478 u125 125),(R u106 Z2262 106),(R u57 Z3011 57)⟩,⟨Z751,(R Z1609 u64 64),Z2412,Z3386⟩,⟨(R Z1027 u5 5),Z1841,Z2630,Z3684⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4038,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1317 u122 122),(R u57 Z2083 57),Z2841⟩,⟨⟨Z619,Z4141,Z619,Z619⟩,Z1500,Z2306,(R u57 Z3122 57)⟩,⟨(R u65 Z828 65),(R u1 Z1653 1),Z2432,Z3446⟩,⟨(R u6 Z1076 6),Z1892,(R u124 Z2681 124),Z3759⟩⟩,⟨⟨⟨(R u106 Z454 106),Z4058,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1375,(R (R u106 Z2167 106) u122 122),(R Z2880 u64 64)⟩,⟨⟨(R u70 Z668 70),Z4161,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1526,Z2345,(R Z3232 u64 64)⟩,⟨(R (R Z896 u66 66) u114 114),Z1746,(R Z2482 u128 128),Z3519⟩,⟨(R u7 Z1124 7),(R u70 Z1947 70),Z2745,Z3806⟩⟩,⟨⟨⟨(R Z522 u67 67),Z4092,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u124 Z1419 124),(R Z2221 u123 123),(R u57 Z2916 57)⟩,⟨(R u7 Z706 7),(R u91 Z1565 91),Z2383,Z3328⟩,⟨Z954,Z1789,(R u121 Z2532 121),Z3614⟩,⟨Z1174,(R u71 Z1994 71),Z2781,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4022,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 (R u91 Z1257 91) 121),Z2043,Z2819⟩,⟨⟨Z579,Z4126,Z579,Z579⟩,Z1482,(R u124 Z2266 124),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R Z760 u8 8),Z1614,Z2416,Z3415⟩,⟨Z1037,Z1852,(R Z2644 u123 123),Z3718⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4042,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1321 u122 122),(R u121 (R u106 Z2100 106) 121),Z2846⟩,⟨⟨(R Z628 u69 69),Z4146,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1511,(R Z2323 u125 125),(R Z3179 u64 64)⟩,⟨(R u65 Z835 65),(R u65 Z1673 65),Z2436,Z3472⟩,⟨(R u70 Z1091 70),(R Z1904 u69 69),(R u124 Z2691 124),Z3763⟩⟩,⟨⟨⟨(R u106 Z466 106),Z4077,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1392,Z2191,(R Z2885 u64 64)⟩,⟨(R u70 Z676 70),Z1531,(R u106 Z2360 106),(R Z3236 u64 64)⟩,⟨Z905,Z1754,(R Z2486 u128 128),Z3564⟩,⟨(R u71 Z1144 71),Z1952,(R Z2751 u125 125),Z3826⟩⟩,⟨⟨⟨Z532,Z4096,Z532,Z532⟩,Z1450,Z2230,(R u57 Z2921 57)⟩,⟨(R u71 Z720 71),Z1570,Z2388,Z3339⟩,⟨Z976,Z1799,Z2607,Z3618⟩,⟨Z1194,(R u71 Z2002 71),Z2788,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835470 ok1835470)
