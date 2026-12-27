import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1820730 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 105015642742935) (lf 53332555817037) (lf 8658083953)) (node (lf 101715631349909) (lf 1597507) (lf 6778806339) (lf 3342667)) (node (lf 3422871587) (lf 12175328513094859710530) (lf 130307900334251) (lf 3506559)) (node (lf 1053944579064430763) (lf 14430134419) (lf 132507192107217) (lf 126458199326806))) (node (node (lf 1433759) (lf 34638576115739) (lf 53332690034775) (lf 3178765)) (node (lf 120407194820755) (lf 55531042086981) (lf 1876069) (lf 3391835)) (node (lf 1368103) (lf 14832771277) (lf 16175177963) (lf 116559507521576)) (node (lf 3288719399) (lf 1761367) (lf 974899) (lf 128658162139236))) (node (node (lf 14161240211) (lf 1548349) (lf 123710025162959) (lf 3375401)) (node (lf 14832345243) (lf 13893165251) (lf 131407143526599) (lf 3424615)) (node (lf 127005875364007) (lf 14966989007) (lf 62129856897071) (lf 1917034)) (node (lf 8781505959783715651750) (lf 53332287332377) (lf 7986798679) (lf 8781505959783715651750))) (node (node (lf 47832447049751) (lf 69823216705583) (lf 53332555735073) (lf 3277117)) (node (lf 14966579351) (lf 15637995657) (lf 1908967) (lf 3359091)) (node (lf 8560118009301034123400) (lf 132506252353743) (lf 131407411994799) (lf 123157785346106)) (node (lf 3959840803) (lf 104576584825608357357961290) (lf 1933500) (lf 3959840803)))) (node (node (node (lf 13020446866) (lf 855785096552431766) (lf 123709890978005) (lf 3187075)) (node (lf 7969822190145161576596) (lf 13356277955) (lf 7181459523) (lf 3391829)) (node (lf 12013854883) (lf 129207314768067) (lf 1071986469458690250) (lf 100065759117336)) (node (lf 7315365933) (lf 1744981) (lf 1085498367919587504) (lf 123159932829786))) (node (node (lf 1204243) (lf 105016045559979) (lf 69825498701911) (lf 3326221)) (node (lf 981871590655615122) (lf 14295802051) (lf 107598382910851810972958756) (lf 3408225)) (node (lf 56628540153895) (lf 15906611405) (lf 16175177957) (lf 126455112319016)) (node (lf 7449600047) (lf 103367511405016791359471638) (lf 811091) (lf 131956831289446))) (node (node (lf 1243008891927830546) (lf 12685107373) (lf 122610245099727) (lf 3162411)) (node (lf 12684861589) (lf 15503843527) (lf 1044962122311188646) (lf 3359083)) (node (lf 1384489) (lf 16040714443) (lf 61030076833871) (lf 116560447045686)) (node (lf 3288703017) (lf 15101272279) (lf 1900760) (lf 3288703017))) (node (node (lf 118209782161559) (lf 140200551866543) (lf 106390194929471083827036192) (lf 3440961)) (node (lf 2214830105) (lf 14564335753) (lf 1908965) (lf 3506547)) (node (lf 58827831861283) (lf 1080987069898670284) (lf 140203773452463) (lf 139650460008506)) (node (lf 12282388627) (lf 121510733439179) (lf 115457138711704186634747998) (lf 12282388627)))) (node (node (node (lf 11342651529) (lf 3825655833) (lf 14832853149) (lf 3326211)) (node (lf 50031738724379) (lf 13624729795) (lf 15369789635) (lf 3539285)) (node (lf 55528088969251) (lf 5167996997) (lf 1071985919098699946) (lf 119856968712216)) (node (lf 15906218155) (lf 102762974726248130400518164) (lf 974965) (lf 131956025983066))) (node (node (lf 3422773267) (lf 105015911276715) (lf 69825364451415) (lf 3260687)) (node (lf 1946378261) (lf 15369609413) (lf 1062977070778040484) (lf 3514795)) (node (lf 100616656707747) (lf 5302214727) (lf 16175177901) (lf 1490998)) (node (lf 12819243183) (lf 999917878962176150) (lf 1859795) (lf 139654083887216))) (node (node (lf 85772108734610) (lf 4228341815) (lf 140202699612319) (lf 3522863)) (node (lf 2214846487) (lf 127008023109831) (lf 62129454243941) (lf 3285391)) (node (lf 57727649128487) (lf 8781650092566125297862) (lf 132507192090799) (lf 125356540198966)) (node (lf 132503030849705) (lf 15101272277) (lf 8523833451) (lf 132503030849705))) (node (node (lf 963857191877664914) (lf 860289795624386718) (lf 1013431976714764496) (lf 3178821)) (node (lf 123705863954585) (lf 1044949476048404616) (lf 16175145129) (lf 3187075)) (node (lf 102815948431523) (lf 6107619411) (lf 9372026984762365821102) (lf 125358553464916)) (node (lf 30239992635415) (lf 122610245001371) (lf 115457138711701987074490430) (lf 30239992635415)))) (node (node (node (lf 1679517) (lf 12416524441) (lf 14832804045) (lf 3547567)) (node (lf 10404224882845128286226) (lf 15235375299) (lf 15504007331) (lf 3473751)) (node (lf 125905692598437) (lf 13758980293) (lf 59930565189709) (lf 131951596797976)) (node (lf 15906349229) (lf 990910679573217428) (lf 958515) (lf 128657893703776))) (node (node (lf 10403111059) (lf 855787295844221082) (lf 123710025195735) (lf 3490073)) (node (lf 4093878293) (lf 56630687883331) (lf 1892455) (lf 3424613)) (node (lf 127005875314855) (lf 7449731143) (lf 1957999) (lf 1785946)) (node (lf 16040452267) (lf 1777753) (lf 7852564565) (lf 16040452267))) (node (node (lf 47830433718291) (lf 8523341879) (lf 8265145767599913156766) (lf 3473719)) (node (lf 10671579287) (lf 14564335815) (lf 15638257893) (lf 3457393)) (node (lf 101716168335497) (lf 1513271052884099148) (lf 140203907735759) (lf 139650191573046)) (node (lf 1466419) (lf 15101272217) (lf 8255266875) (lf 1466419))) (node (node (lf 84628054252200188107210760) (lf 11806492702015303909408) (lf 1013430876934635680) (lf 3342663)) (node (lf 123156108132504) (lf 1663051) (lf 109412288176133265261609002) (lf 3383707)) (node (lf 129205167055019) (lf 14295916739) (lf 111225898279995991999184944) (lf 139652204838996)) (node (lf 93696104730989123407757334) (lf 990912328639266970) (lf 17114710206) (lf 93696104730989123407757334))))) (node (node (node (node (lf 1335443) (lf 855785096552530086) (lf 53332555816989) (lf 8658083937)) (node (lf 101715094446217) (lf 4765294659) (lf 6778806307) (lf 3178833)) (node (lf 11208532131) (lf 120410282221763) (lf 131407411962059) (lf 3539327)) (node (lf 1417261) (lf 14698569923) (lf 132507192107185) (lf 128657222615126))) (node (node (lf 1695903) (lf 32439015923739) (lf 69825498701915) (lf 3195149)) (node (lf 120409073901723) (lf 1459212463857246274) (lf 59930162274341) (lf 3440987)) (node (lf 56627600613411) (lf 15906513101) (lf 15906726117) (lf 117659019165736)) (node (lf 7449485359) (lf 52232641372183) (lf 1007715) (lf 131956697071716))) (node (node (lf 7748434236364146507923) (lf 4094124077) (lf 140202833862871) (lf 3424553)) (node (lf 10805813397) (lf 14430036163) (lf 131407143297191) (lf 3457383)) (node (lf 819750800968704162) (lf 16040730831) (lf 69826572574799) (lf 1966192)) (node (lf 26941189365801) (lf 14564384981) (lf 7986798647) (lf 26941189365801))) (node (node (lf 100615582834835) (lf 105015911309487) (lf 106390194929471084095537232) (lf 3350935)) (node (lf 14966841503) (lf 14564335813) (lf 15638257833) (lf 3391859)) (node (lf 1400875) (lf 15101206733) (lf 140203773485263) (lf 126456320278586)) (node (lf 3959840787) (lf 104576584825608357357961242) (lf 1802428) (lf 3959840787)))) (node (node (node (lf 1122313) (lf 855784546461073558) (lf 15101305051) (lf 3195139)) (node (lf 7969822186296669536392) (lf 13624713411) (lf 7181459491) (lf 3424597)) (node (lf 15235080355) (lf 981897982156300482) (lf 1071986469458690218) (lf 102264782405656)) (node (lf 90673421238059478307651620) (lf 102762974726248130400632900) (lf 1085498367919390896) (lf 125358956118106))) (node (node (lf 1543675923) (lf 105016045559963) (lf 53332690001951) (lf 3162383)) (node (lf 981886983818403986) (lf 15369543875) (lf 107598678058756990325784612) (lf 3440993)) (node (lf 56628003266595) (lf 1695823) (lf 132507057823949) (lf 128654135607336)) (node (lf 91277957943850287122169894) (lf 122609976631447) (lf 811059) (lf 139653412798566))) (node (node (lf 117108257235091) (lf 12685107357) (lf 140202699612375) (lf 3195179)) (node (lf 14832345237) (lf 15503909063) (lf 1071984270166769830) (lf 3391851)) (node (lf 26940786663461) (lf 14966972615) (lf 69826438291535) (lf 117659958689846)) (node (lf 62125695672361) (lf 1777879) (lf 1900728) (lf 62125695672361))) (node (node (lf 100615985488019) (lf 140200551866527) (lf 123710025212113) (lf 3506497)) (node (lf 53328528777241) (lf 15638077577) (lf 15638241449) (lf 3539315)) (node (lf 10994520702001000833058) (lf 1728595) (lf 9372026984762366017742) (lf 117661971955796)) (node (lf 12550824099) (lf 121510733439131) (lf 115457138711704186634747966) (lf 12550824099)))) (node (node (node (lf 11275534473) (lf 3825541145) (lf 15101305045) (lf 3416479)) (node (lf 50029859659795) (lf 14161600707) (lf 15369789603) (lf 3359063)) (node (lf 55528357437477) (lf 7315497035) (lf 1941613) (lf 123155503644696)) (node (lf 12685025453) (lf 119311307530389) (lf 1007733) (lf 139652607492186))) (node (node (lf 10403094675) (lf 105015911276699) (lf 52232909938719) (lf 3178773)) (node (lf 2214830101) (lf 15369674949) (lf 1044961022799544484) (lf 3539297)) (node (lf 127004935774371) (lf 6375989323) (lf 15906676941) (lf 1523770)) (node (lf 16040468655) (lf 972895731106496662) (lf 1859763) (lf 16040468655))) (node (node (lf 116558702747794) (lf 4228341807) (lf 140202699579599) (lf 3359031)) (node (lf 4228112411) (lf 1035945575865442498) (lf 57731273498665) (lf 3375473)) (node (lf 89464347826477860678582308) (lf 1712209) (lf 140203907735783) (lf 126456051843126)) (node (lf 97318457409704) (lf 1777877) (lf 8523833435) (lf 97318457409704))) (node (node (lf 963870386419851410) (lf 1144019321196232862) (lf 1013431976714764448) (lf 3342661)) (node (lf 123705863938201) (lf 1044953874094915720) (lf 1908905) (lf 3219847)) (node (lf 129204227498147) (lf 6107586579) (lf 9372026984762097385646) (lf 126458065109076)) (node (lf 93696104730989123407855654) (lf 999920078253867210) (lf 115457101795695841518534718) (lf 93696104730989123407855654)))) (node (node (node (lf 1679533) (lf 101717040758936) (lf 14832803997) (lf 3383707)) (node (lf 102814874558611) (lf 8338874188302428700867) (lf 15772442819) (lf 3490135)) (node (lf 94569275629730) (lf 14832738507) (lf 59930565189677) (lf 139648178307096)) (node (lf 8707709976289488486564) (lf 972894631594852500) (lf 1007735) (lf 131956428636256))) (node (node (lf 12013723795) (lf 855787295844155546) (lf 123710025195727) (lf 3522841)) (node (lf 6241624093) (lf 56630687948871) (lf 108203214782563847118798918) (lf 3457381)) (node (lf 100617059360931) (lf 7449862223) (lf 62129856929895) (lf 1835104)) (node (lf 12819226791) (lf 53332287348821) (lf 8523800679) (lf 12819226791))) (node (node (lf 47830836387863) (lf 8523341871) (lf 9371954918371161194654) (lf 3506487)) (node (lf 12819095707) (lf 15638077639) (lf 15638257893) (lf 3482023)) (node (lf 101716705222821) (lf 14027448525) (lf 140203907735727) (lf 116560715481146)) (node (lf 3959873587) (lf 15101272217) (lf 8255135803) (lf 3959873587))) (node (node (lf 84628054252200188107194376) (lf 11806492702015303843872) (lf 1859683) (lf 3195211)) (node (lf 123156108116120) (lf 58829979623499) (lf 131407546245347) (lf 3408255)) (node (lf 129205167022243) (lf 14295916691) (lf 111225898279995991998988336) (lf 119861129461846)) (node (lf 101717107957927) (lf 999919527894007962) (lf 17114579134) (lf 101717107957927))))) (node (node (node (node (lf 1597587) (lf 855785096552530070) (lf 53332555767885) (lf 8657969249)) (node (lf 101715631349897) (lf 5033730115) (lf 7181492323) (lf 3244369)) (node (lf 11476967587) (lf 129207314784459) (lf 131407411962027) (lf 92369177608216)) (node (lf 3288703019) (lf 14698569875) (lf 132507057856721) (lf 131955757547606))) (node (node (lf 1695919) (lf 94905178124558541550665770) (lf 53332690034719) (lf 3244301)) (node (lf 120409073868947) (lf 1459221259950268482) (lf 107598678076773038304280644) (lf 3490139)) (node (lf 30239724216359) (lf 14832738501) (lf 15906726093) (lf 123156577386536)) (node (lf 7449468971) (lf 103367511432038939215151174) (lf 1007699) (lf 139653278580836))) (node (node (lf 46730922074131) (lf 4094124061) (lf 140202833862863) (lf 3457321)) (node (lf 12684894365) (lf 15503777987) (lf 1071984270166999238) (lf 3506535)) (node (lf 1035923583082487970) (lf 13893198023) (lf 69826572574767) (lf 2080894)) (node (lf 3288719401) (lf 14564384981) (lf 7986667575) (lf 3288719401))) (node (node (lf 118207768879251) (lf 105015911309471) (lf 106389051217826615441096736) (lf 3375425)) (node (lf 8191210140627843104918) (lf 15638077637) (lf 15638257833) (lf 3424627)) (node (lf 58827831877675) (lf 16174948557) (lf 140203773485231) (lf 128655343566906)) (node (lf 12550856883) (lf 104576584825607806998102042) (lf 15839494332) (lf 12550856883)))) (node (node (node (lf 17716936713) (lf 1515577) (lf 14832853205) (lf 3219847)) (node (lf 7969822190145161576584) (lf 14161584323) (lf 15504023779) (lf 3473749)) (node (lf 15235113123) (lf 1053955576194228418) (lf 1071986469458493610) (lf 116558433779736)) (node (lf 11611234469) (lf 102762089264516544363790356) (lf 1085498367650955440) (lf 126458467762266))) (node (node (lf 1812111379) (lf 103916399648923) (lf 69825498701855) (lf 3211535)) (node (lf 1286173) (lf 125908377182403) (lf 107598678076773038304034852) (lf 3473761)) (node (lf 56628540137507) (lf 5436465227) (lf 132507057823917) (lf 131952670539816)) (node (lf 11879702699) (lf 122609976533143) (lf 679987) (lf 131957099724906))) (node (node (lf 117108525670547) (lf 103916332482716) (lf 122610245099679) (lf 3244331)) (node (lf 14832607389) (lf 127007486173379) (lf 1071983720075411622) (lf 3441003)) (node (lf 31338833174565) (lf 16040714439) (lf 132507192090855) (lf 119858981978166)) (node (lf 7583703085) (lf 14564384921) (lf 1769656) (lf 7583703085))) (node (node (lf 118209782145171) (lf 140200551833775) (lf 123710025179345) (lf 3522881)) (node (lf 6509830173) (lf 1044953874766020804) (lf 15638241449) (lf 3252619)) (node (lf 102816082665643) (lf 5839167571) (lf 9372026984762366017710) (lf 119860995244116)) (node (lf 12550824083) (lf 121510733373595) (lf 115457138711704186634616894) (lf 12550824083)))) (node (node (node (lf 147339658756124) (lf 12416639145) (lf 15101305037) (lf 3482023)) (node (lf 50031738740763) (lf 15235342531) (lf 15772475619) (lf 3408215)) (node (lf 125905424130211) (lf 6241787981) (lf 62129722712165) (lf 125354526933016)) (node (lf 12684992677) (lf 121510330671253) (lf 958563) (lf 125359358771296))) (node (node (lf 12013707411) (lf 102816351084699) (lf 69825364451359) (lf 3326229)) (node (lf 4093911069) (lf 1026937276964839618) (lf 1062975421309026468) (lf 3375461)) (node (lf 100617059377319) (lf 7449731147) (lf 15906676909) (lf 1736788)) (node (lf 11745452199) (lf 999917878962077846) (lf 1728691) (lf 11745452199))) (node (node (lf 116558702772373) (lf 8523341883) (lf 140202699579551) (lf 3408183)) (node (lf 12819112095) (lf 14564253893) (lf 62129454243881) (lf 3408241)) (node (lf 89464347826477860678582280) (lf 62128917192783) (lf 132507192058063) (lf 128655075131446)) (node (lf 131953275027624) (lf 14564368537) (lf 8523833403) (lf 131953275027624))) (node (node (lf 18143619768341) (lf 1144019320927797406) (lf 1013431976714698912) (lf 3162439)) (node (lf 88521290514584) (lf 1044953874766020744) (lf 1925227) (lf 3416479)) (node (lf 129205167038635) (lf 14430150867) (lf 1974385) (lf 128657088397396)) (node (lf 93696104730989123407855638) (lf 999920078253867162) (lf 140203773386943) (lf 93696104730989123407855638)))) (node (node (node (lf 13691617436) (lf 1531963) (lf 8265136760400524181660) (lf 3178761)) (node (lf 120409073885339) (lf 1613893) (lf 15772442787) (lf 3539287)) (node (lf 125355601207458) (lf 15906480331) (lf 62129722662989) (lf 1376296)) (node (lf 1433647) (lf 990909030104334484) (lf 974947) (lf 139653010145376))) (node (node (lf 14161207443) (lf 846779546229620890) (lf 140202833862875) (lf 3162395)) (node (lf 10537361557) (lf 1468220762757849154) (lf 108203214782563847118798886) (lf 3359079)) (node (lf 127005338427555) (lf 14027448523) (lf 69826572574827) (lf 1867876)) (node (lf 16040452263) (lf 48934106603545) (lf 8523800663) (lf 16040452263))) (node (node (lf 47832447000599) (lf 8523341855) (lf 9371954918371161129118) (lf 3522871)) (node (lf 14966579355) (lf 15638143175) (lf 16175145191) (lf 3506545)) (node (lf 101716705222793) (lf 15101206735) (lf 140203773485287) (lf 117660227125306)) (node (lf 3691405347) (lf 1777817) (lf 15906611389) (lf 3691405347))) (node (node (lf 101715631349911) (lf 11806492702015035408416) (lf 6913040483) (lf 3244363)) (node (lf 1335331) (lf 58829979639883) (lf 131407546245323) (lf 3441023)) (node (lf 837765199746654370) (lf 14698602707) (lf 111225898279995991730552880) (lf 123159664394326)) (node (lf 105015777091751) (lf 1810525) (lf 140203706269886) (lf 105015777091751))))) (node (node (node (node (lf 1597603) (lf 828762948696850582) (lf 53332555767837) (lf 3162371)) (node (lf 7969714099905612644488) (lf 5033746499) (lf 6913024035) (lf 3375445)) (node (lf 11476983971) (lf 120410416439491) (lf 129207851638955) (lf 1245208)) (node (lf 7315267629) (lf 8043744303020015894674) (lf 1085498367919587536) (lf 139652339056726))) (node (node (lf 13825851550) (lf 94905178124558541550665754) (lf 53332690001999) (lf 3260685)) (node (lf 837756402579759250) (lf 13758931139) (lf 107598678076773038304280612) (lf 3375457)) (node (lf 56628003282983) (lf 15906480325) (lf 15906726061) (lf 125355600674856)) (node (lf 7449468967) (lf 103367511432038939215151126) (lf 1007667) (lf 128658296356966))) (node (node (lf 46731190542357) (lf 1423171021246398492) (lf 140202833862815) (lf 3522857)) (node (lf 14832378013) (lf 14430101703) (lf 1071984270166999206) (lf 3539303)) (node (lf 1035927981531652258) (lf 14966972619) (lf 69826438324327) (lf 102266795671606)) (node (lf 7583703087) (lf 15101272279) (lf 15638143161) (lf 7583703087))) (node (node (lf 118208171548823) (lf 140200551866551) (lf 106390194929471084095537184) (lf 3408193)) (node (lf 6509830175) (lf 15638143185) (lf 16175145189) (lf 3473779)) (node (lf 58827831894059) (lf 16175079633) (lf 140203773452495) (lf 131953878499386)) (node (lf 12282388643) (lf 122610379350219) (lf 2089087) (lf 12282388643)))) (node (node (node (lf 17717067785) (lf 3825655849) (lf 14832853197) (lf 3227907)) (node (lf 1269787) (lf 15235326147) (lf 15772459235) (lf 3490133)) (node (lf 8338730055520019054755) (lf 5436448843) (lf 1062978719843958954) (lf 117657945423896)) (node (lf 12684992683) (lf 102762974726248130400632852) (lf 1085497268139327664) (lf 128657491050586))) (node (node (lf 1812127763) (lf 103916399583387) (lf 52232909938767) (lf 3244303)) (node (lf 2214830107) (lf 14295867589) (lf 1062977070778040516) (lf 3490145)) (node (lf 56628540203047) (lf 5436465223) (lf 16175177933) (lf 139649252048936)) (node (lf 11879702695) (lf 999917878962176198) (lf 111830139851395718072385586) (lf 139653681234026))) (node (node (lf 117108525703317) (lf 1564735) (lf 140202699612367) (lf 3457325)) (node (lf 1302559) (lf 127008023044291) (lf 1908841) (lf 3457387)) (node (lf 22542605918217) (lf 16040845519) (lf 140203907735787) (lf 123157516910646)) (node (lf 7583703081) (lf 14564384921) (lf 15571026104) (lf 7583703081))) (node (node (lf 819742003801809042) (lf 140200551833759) (lf 123709890961617) (lf 3547567)) (node (lf 6509830169) (lf 972891882010476680) (lf 1974505) (lf 3449251)) (node (lf 129204361732267) (lf 6107603027) (lf 8855513644349823500462) (lf 123159530176596)) (node (lf 837769598262853778) (lf 122610245066907) (lf 115457138711704186097745982) (lf 837769598262853778)))) (node (node (node (lf 1417373) (lf 12416639129) (lf 15101304989) (lf 3514795)) (node (lf 50031738707987) (lf 14161633475) (lf 15504007363) (lf 3424599)) (node (lf 125905692565667) (lf 14027432139) (lf 62129722712141) (lf 128653061865496)) (node (lf 15906218149) (lf 990910679573217476) (lf 958547) (lf 126458870415456))) (node (node (lf 14161191059) (lf 855787295844221098) (lf 69825364418639) (lf 3424537)) (node (lf 6241394717) (lf 1630279) (lf 1062977070777794724) (lf 3391845)) (node (lf 127005338443943) (lf 6375989319) (lf 8855504637150434525356) (lf 1753174)) (node (lf 12819226795) (lf 999917328870719638) (lf 15168323762) (lf 12819226795))) (node (node (lf 1237015) (lf 4228309023) (lf 9371954918371161194702) (lf 3424567)) (node (lf 14966595743) (lf 13356277897) (lf 62129454227497) (lf 3441009)) (node (lf 92919941079177) (lf 62128917192781) (lf 132507192058031) (lf 131953610063926)) (node (lf 131953275011240) (lf 1843417) (lf 8255266907) (lf 131953275011240))) (node (node (lf 84628054252200188107210772) (lf 11806492702015303909424) (lf 1013431976446263456) (lf 3211591)) (node (lf 123156108132508) (lf 1044953874766004360) (lf 109412288176133265261609034) (lf 3359103)) (node (lf 102816082649251) (lf 14698586323) (lf 111225898279995991999184976) (lf 131955623329876)) (node (lf 93696104703966975552176150) (lf 999920078253801626) (lf 17114710238) (lf 93696104703966975552176150)))) (node (node (node (lf 148439304618014) (lf 33539064487963) (lf 1826911) (lf 3227913)) (node (lf 102815008776339) (lf 55531042021443) (lf 8634112179769926238370) (lf 3359067)) (node (lf 125355869667493) (lf 14027432133) (lf 62129722662957) (lf 102265856147496)) (node (lf 3288719403) (lf 990910679573102740) (lf 974931) (lf 126459138850916))) (node (node (lf 12013756563) (lf 855786745484361882) (lf 123710025195679) (lf 3277083)) (node (lf 12684861595) (lf 1468229558850871362) (lf 131407277777095) (lf 3408231)) (node (lf 127005875298467) (lf 14027448519) (lf 69826572574823) (lf 1884262)) (node (lf 16040583343) (lf 53332287348761) (lf 8523800631) (lf 16040583343))) (node (node (lf 47832446984211) (lf 69823216705591) (lf 9371954918370892693662) (lf 3391803)) (node (lf 12819095703) (lf 14564253833) (lf 16175145191) (lf 3539313)) (node (lf 8560081976655523119240) (lf 16174948559) (lf 131407411994831) (lf 119859250413626)) (node (lf 3691405331) (lf 52232909840411) (lf 1933532) (lf 3691405331))) (node (node (lf 101715094462601) (lf 11806492700915523780640) (lf 7181475939) (lf 3260747)) (node (lf 2617548835) (lf 58829979607107) (lf 131407546245291) (lf 3473791)) (node (lf 1053937981860438178) (lf 14430134467) (lf 111225898279994892218925104) (lf 125358687682646)) (node (lf 101717107859607) (lf 53332555817045) (lf 70927023743073) (lf 101717107859607))))))
set_option maxRecDepth 524288 in
private def p1820730 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16b445c49438a2a1dd243bc4f310ed25060848107046d24fe0bf82368aff1bdc2bc446188c215fa49ec01107ba023249dc05d0e1904b62e1812d090e12f249cc5470bd124de0bd8236926b0df42db48dd89d6172a35ec8dd0d7924ce1b8876c8fa70ac4257461d847e08dc05f87d28a5b007c315861c8a5714b429548d78082235a33ac6f10ce924c623e85bb0a7e12f2497c139040524b626b88b6925724ac2df85c50f0d24ae3a585bd0eb124a63d585bd0f01249e09f820a802f006400b8536924b0ddc20685e3112e248e1f98199017e1ff400e492187fa103423384210e71210616484c88d27084407788b904f2210434948ab893222aa48fc2650ffd247620d84190039223e20a888e9237109c234832f0749246600c801b0499245e10b85cc922b038c1394913877622d2488c20f03b609440f946e38dc616ba0e8c1d10ab61632487c4e7096d243613785fa9217177c2c780cd03260932484c375078a0e62483c26f08aa17ea482c005000e23ca14bc3f507ee0a5c18648bb88fa11fc3d3489f8b8a227c45d88b88c571bc4315490385160c3235dc5af11760e92255c38b0d7612aa34cc5c10d3124060e7857e91ff1344252468b8dde1a2a47ec1e50b6d1ae637786b88c6f1bbc31b48e18786238232ec66f0cb9229e0028039114d23ee2e885ea8a0f141c11f48f9807e029a47bc55d0bed23d62a985f68d330e9425d86c30d3123ce0f785b691e323142f448ef89c2173a476c6db0db123ae1ba83ae91d309542f548e780ba084445c8259118207d21c3c003000e0e1a46dc8db04ed239623f84a691c707d43f781f28c5f18bc00f48c7918e07d2357c6b10d5d23861ba87bc8f93001405288a6846b16d418487c9046a0fea46fc0ef1172119c43486a68def1bdc46ec6f90da5236e12085130bc1236629c85f891af22f42db48d589de2062459c5d11165234e16584e107960bd2468c3c1119f03bc23348cd825212f2309c1290b5e12f430986e29197180412c886d119307cc463c6fd0caf1bbc32b48c58dfa1b0637786c0918713842e448c18d361ac432d48bf89d2172a45ec003000a127a45dc6950dea1b8a45cc5c500ba0e9a45bc1cf0af122d61b6838a916714f42f448b1870a029a437c60310dd218e23f85150a7a17fc43184a6915f0db41c748ad827e1332455c13f099122a620585e2914f0c341fd466d8e0609e430cc6190cd922960ed81f49147151c25e48a1883e0fca28cc47f0a320a84252489f8bb2076c2d7489d856e0bc2305c6f30c15188e311801e9137039c12b827c8c43188400a4609853a0bc2303c6090c0d22660b2816907c60f84048809705fe0bec3e2489786ee0fd244ac5e30bc2106c422403b807601ba449c7fd06152246194888f882e0072446c3250569222e2ab858c9113123425947db88221f6a2acc349067a16321afc55906be1632443c2c9098922160e8858c9107174c4364881827e081a43fc12103e521f612f885290f7065400e4879841a172a43bc3dd0b9d21d61e785ce90e7153c2fb487189d2173a437c42910db16fc12c85ec90d7204c1d246978dde1a5a434c6f90d25219e1ee85cc90cb1234263486390ba17a2430c20d0b99152e2dd854b0bd1217e052823e8a5714ac00e46478c32191a321c6ef0c85217641186b490b7085427985ce90b30acc25748458a5e211242bc53f095b11f425d44a989521654256485583ca099c11c4853885216f42f6485188a6213e2b385f6909b0b2c262484b90461a9a424c1bb004d186e30d86f6908f208c2f546b78dea1ada422c531003918e63588638908713bc2e446538ca6210637c86648c7b1bc431e483f84f20e461fe82410bc50e361c685970721191618483f88c2b1854322483d888617ea41dc3c5101d20e629a801c906f0b0c1d94835891a13642624833878a1722418c2cb076520be27988268c27184c35f482d89e61722347c2150d1d20ae16287b28d1f13cc2e546178c2e1a3a414c3c50b991aee35d86db0d191a2637a8688904f0f2c2e7482587921722411c6f90ded208622583b6903f13642e4481d8a46178240dc3d30b9120661e585c8902f0aec1d2833b097520561d285f310271a5c37786fc90230f4c407c4e90b9110be2e08371085e0aec1d2480d89ba1722405c47d094d1ff618d87fc90130dd41e283b0833f067c0b547ff869a1ffa403c569069a009a402c17b0a21200e23f851509f1200609984e309911b2637c86c88fff06fc013464182a61af437c86408ffb0c742ef47fb8b6a08b41fa47f982da08ea3fbc26b04d2009a3fac4990b6d1fce24985b68fe315642fb47ef80c2017c09747ed8cb21b0e36d86c2825f04b409787b98f7200023f5c0a507e91fa630a86ba8fcf01740fa47e5825207ca3f1c451089e009a3f0c4950b6d186e30d86868fbf0e143eec38300111f6e207801c8fb3092c3e047d78496092400e47d583d607b400447d38a1614440cc831d00391f463e085e08f9f02743e047cd860a0072316c563004d188e316860d802a183431147cb8a7612f2303c60700011f2624d83090a1d1f1e24e80088f8b000400a86070de218823e1c6f90ca51f06293852500391ece2d987b28f7f16fc12f85ea8f7b0b2c1d747bb85820c1c14d47b9803e182c379862c8f6f18b400f438186fe0e0400447b580d20eca3d9c1390991) (q (ReplayFast.packedGroup 6 0x25f61dc88c292a31e5c29f879a92430f2c407491b87961732434c73b00561e4c3a2871d0e72108c12a85ed0dfa1c0c32b8619078a1734106886901de1ba444ac9690252230c39f4869878a1734106827d04f2073c12088950e851c4603483b08c6b049c09187b88b170d4c2c54625896612bc0cb811a855b073c13b42a580d20812141c1cf0db501262918049034b24742ef40958252228a024c535091e17840ca818f096a142c28782ad0692224a015c095034a1d1439b84a10f121e4c274851b0e821cd439d873906da0eec1ff893d0dfa1bec380868b0d2e1a7c357838f07160e941d383e107c6119c015828305f6024403a82a5009218d4339451b891e148c2ef85e1095e0c94230c0cd0839100640985e8834b204404a40d18c321c0a04ac73d08ae087406887890e6e1ce404a83b906e21cec1df870711861cfc23e89170e8a1e4c39881a503b625da0d2c21d0e2102563c9873b034a093c1b887450e3a214c04a86fd0df61bfc38087030d2e18c434f86af0c320e940f081e30a36183c33e840107c2118c1f18331061e024431284610601100628d860f11da100c200862508c209ec3a0451b85721a3439f44618226090c0e481650a3509ee1fe85e30bbe090428985210e86135c0e7846104f508961ea8916834b0dc43c987450e3a025412a88530dfa1c0438186970c621abc30c83a703b2076c02b8731040a0834374805b01de11a448d827904fa090c0e2862b08ce0c5405d8620812b0dc42d58481090611fc3a0825510a61bf437d86ff0e021a5c32f869f11da1abc1d2809507fa248448e83e108c60f8c0768183061e025c3e240958bc6177c12085130a42089c1128743012a025c496860f06720694317468d87a6230a110c3d30b990346110824f130603443994675842e219a068c97101a218ce2ed873881a3034439a82bf930a1cda068c0d10e79070e15280010ce5034639a87370e720db439d83ff0e3a17dc29c82bf01a21a2434f86a1071e0e2c1f183e103c2078c150829f0122181c4be8633074a0124096c86901de2542068c3ff06da1a5435486bf074a0e9c2318467065e034409686870d1a185c33783e307c2024404b8287061e193c0f0821f0446182c30787b70cfa189418081c30226146a15fc47d08fe1cfc2ae8740825b0e3c1c5802b00ea02cc14f870700920f7431985cd0b9219d430386e9099e04b415f49838e661cd43c487370f261ce439e8983130b0eec39d498386da1d1438e873b0bda0ffc37e86fb0e021a2c34b869f0d5e0e2c45783a5074e0f8423382a1053e02cc015897c844317ec11046c98cde1b2444c84f884430884399402f81a200bc0578098844308844c0c74512ff16f439b451b8a36062a4bdc4e104c3085c2e542218f261e243a287350e3a1cec39e87390e6e0ffc1b783bb12f61a2434f838b07c60f84150829f012a024404b897d074a194438085ed0bd2098411083350f6e1a84241860a92fb1adc198897d0d42078430786790cfa189426983010a361a924bec47d090619e23c9c5d50bb61e4a4bdc6fb127925e612f89778d421bea33cc331057e000433c497589c2172a202c40505420e2a4b9c3010c1e19f24b8c73b12df1ce4210873692db1edc33d83008e231c442ea85d30ebd25ae2ea87108f1325ac4b6878908621df24b6c42308521dea4b5c79d0f0e10843c9496983b607ca388c93d0e2105be0b7850c92cf114c4b2c455004d258e1a0834b05e925860048295076518760bd861c92bf0d5c1aa862292bb06e40de810e8dc300941a385110dc205f226fc4df0989228e24285bb114524f612a85ec90af14ec27b474d81ba029a388c86d0e8d1be623f84a484bf16fc12f85ec88b7008422f445788b6008c22b46f586f2126c2db46f381c201c2378c5a50b4e0e9c46081f68ddf125c26246ed8e2201743a646eb8736032c1cb46d1820a1b42374c707042e1cc2373c4d10e511b96128820f04ed1b8e1e988708dc314240c885108d63170c35846db81de084c13f46d1831a046a358c1db04a2083c09481f30ca609da006c20f0252055400683bf11711a96089880a8cc7134442b40158cc60052000c663000118d63318634803f1b4400f46118da2184233fc6d10cfd183e376860e8c3f1bb430f467b8de619ea325c6f30c95192637886488c631bbc31846a18dea1b8a34fc6f50d41197e37a865e8c531be4314466f8df21a7a0d5c66f035518ee337863a8d371ac435246518d621a6a0c5c6db031516be37585ae8c9f1ba42d746318dca16ba314c6e10b5d189e37385ae835719440d5418b8c9e062a00fc631003d005631480148c4b189400a46118c4e0052000c6110001183e3078000900b127440248e38b86238a44cc5d91131218e2e8886291cf171447348cb8b7e232a255c5b90955205e2e0881691af00fc46b48a7870a229a3e4c3850f91215e2dd885690fb175443e4877843221da498c4d11261249e0f389269003086449e45198b7214623dfc5d50f7d067e24c8800830b06140cf49038632240a4adc4eb0b9d25660f2892e92af1bdc2f549558b120d0c2c7495386fa0eba367c6db0d9d254635384668d971bd4365494f818208e24a6c0dd0471252e0ba82368c5718ac00f49498352069c0f9442d885a17b24a3c43106e20e922d4c5a909491b6636c86db0d59182e3058000928b) (ReplayFast.packedGroup 6 0x61c30641a3824e068c25e49f582261f1608887c493e7017403b49f189de18424e9c3d71185158624a856113a527be06c807093db160423a49eb86e210841d241c98392044c0a949d7828a06f44eb49e986e210c41d349e78ba610c42f649e586e210841d349e3883e17ea4c7c5bd131d27862dd802a93bf06ec0a249dd91820ea24edc3bd117127660bc823e93af06d428549d582fe08f2330c53d11f5184e2e685c909d6086a308c3d70b9109e60a184cc83ef108c2e985ed07c6093c04782388177184433040b98f8607da05bc53b090a184a05ac27d016a09da059c0b904f202dc05988ae817302ec05c88ae93a705e428541f384b207ca474c5d511d1274607180dd0475273e1e789cd84321732372c1cf0dc9272e1de88e6939317143f3487985e621e417b49c78aba17e24e2c5b303f6171c26449c389c2131a4e0c2a1053e1f124dfc5ff005526f61a383f893770a4c19f82d28f730ae415d87b890f717842ef84b1019a21ea4dbc249049626da4dcc65d0b5d26de48e801d136b0c9c2ef49b3844610342f185df0492092c4d8c32700390d9e1b38478935f08e40c7823e935b135c23f853d094a24b44d5c6b70da9267e20985df0bc606644cf801d064626a6238847901ae03d24cfc0c50192267a4d3c267046d0a8e18882a28fd31fa4252454d892a15324d2c0d900dd1f2e24287ca93470dbc1f149a18c2e193a4cfc413073e11e417285c8933b03144cdc199049926664bb85ea932f0f5c40747e98fd2189a41cc5331071265635c84a69323104c2f1432f891a0cba4c5c6970d1621a403a88ae9307084c077827c8247121c09184bc84f7095413d492586ea0f0c1cb490b87ba21c2477c4e9096123961ba83770f11236e1b683a48cef138442642bd8cee0af2463c3dd11dd1ef61e587bc8cdf19bc3534879867e0da2433c3d30315218e25a86d10a1d211e1c281e90b6d02462018090907f0d2c22e458b83ce152e24e85b6812302441f1443781ba010a18ac469062a119a19cc0bd00660142197c4db109909ee077827883170acc1cb415186fa0f3c388414b86720e92033c43710d6152a015c21d00561d1403382230e69019e39d871d04aa052c39e8067041a084c433870680cf175403385ed0dfa1c0438186570d5e18640a887370316211c38380ef107e119a0a8c3bb06da05442ea80670bda1bf435c86ff11da1c0c30c87010d5e1bec36586970c8608741d282b7065e14e443181110226162c3a181cf0a8a14f413b827d0e820914073827b12be118a2c5c8790bc2177c1fe87db08c6064c2c548798d72144c29088450e8202b423f8519094a18c4310829f11b5218e29c88790e86073c431853f02a61d0439f8121092a1332197c69706da0e9434586b9043a231c3a188790222044c47285e10bbe09041fe827904ee118c48980e701da071419782a10c45239635c85130a4221143a080ad08fe146427b8621094a18c414288db83c6181a463c1cf11b624b243cc8790bbe144c29088e4912b11fc3a0487987fa1044231884506a61784277890a908f260c1e788950e61019e2ea841f08521cdc1be86830822019c38380ef118e199443c8846918f09f413c81cf04821d0c42285e090f323541e588c30f7f1d0c29f873e87231d0429e874280cf0df434187db0822103c10e8983079e019c39883b10a72076c3df8057118d01ee023807a82a3175426b84d30e861cfc46a880d0e6e0ee41ee842910a61c1c37e87010e0603bc32b86af0c32119c1c881508297175439d821d1326090443c8997132224942f686fd0e06195c30c827904ee03bc0e7814b0e0e1d0c4b484e7132924964c98241083e10a439b837d13121a0c38387db0bba03bc0c982790cca208c2f58539124a1d0c29e898b0e81265e10989890e0d26464c982410e7626442f687010e061abc30c8277039e1d0c29484e71216177c1a983fd11aa118c1dd87369323264c120841f08521cdc1be86830fb617740c989890e0e03bc13c86690cca190c41185eb0a7224943a181cf0a7e054c39f812110cb13a44324879932609042ea84cf132217b437e87030cae186443c8151899e09e413b80ef02a21c1c4b4899584c21cc24c9c5e30bc214d43ed4991899e10a440c87368903120c240860a91cb23943a0498f885221a24c6c48f0961262e40e8523091e13a42ef84b1032a1f6a4c4c3dd101d261e1b68786930b09443ac4983879e245a418c069034f0f3441841a38346069c0a949738796230a492c4e70b11248e23f878291970f74461406786fa0f3c1d883af00ce019405383fb068a0a4418680090f8212740b9850a90d30db41d3486181ce09e23c9c36d0c611d3628e83570aed1a0e2f185df12460fd2111c40d0bc6177c0cc8377124a087c064801d0ffa0fe4019874c843f0ddc206809787a60e62015c793005621a43a280970e39072e2f081950235025e39d873908461cd404b83b910c2062a04bc7350e761ce404b89210e79062e1dc83c10b92173437488d509c2076c3a1873f0252232a04bc423012e24f40f181e107fe0dbc37e86fb0dfe1c04345869f0d5e0e2c1f183e108c60a7c15082230122087c19686070d0618841ac81130a3e072c0c54097884624f41ff836f0dfa1bec380868b0c621a7c357838b0902120c23f83e307c2118c1508097065a25ca2a6c54d0989))) (q (q (ReplayFast.packedGroup 6 0xe0c002830915812b2656486030c021e6a564c79d0c0a1ec2563c75d00ba1c2a562c7770c0a1dba561c04300112b0655f83fa84e700941394abf8182036c053417d81b600241c283f482df06fc0b7817c957b1794124824b0562007255dc027068e277e1c289de95730edc1d783cf13492ade1c88744956b00941384ab385160022529ca530e7d2ac6224802684f3138c13c4aaf82521f2a556c7df07e502f605e85d50ba21d9205ec7690bb21eba019c03301792aae55287590b861eaa554c26b004d2a86393879f0f421d4406988c501291e162f685eb0f0a14fc5504aa7837e06dc2854aa58b7616fc3a940c381c6036c1fb40bd817a029a046c1090b6d022e045808d0186014a551c75d06da1d6a54cc44f07ed24a654c89290f0d2a863cb84290f011e163d8878508521e6a54fc0d114f12a763d887a911461eb2494c5bb12512a6e45d87a1090a1e7a54cc5c11251217642e84a4952f2a5c54c870d077e1dba54cc3bb077a1c4a54bc77d0ed60f043874a95952a17142e18780952b1d2c2e087529527092c00e4a9181be036411f4a8f81b200e40394a0b8706282a546c377112e240c1fc4a49916a0e2c1b7877a84fb292413e4a8b8376050a544c689071529ce2468a72929b03740f2823f129a063c0bf4a8783ce002252ac55b0bf10f0e1e18a54905713944154a85888a17da536c56714d90b3e167800881d30b3c266407b81d201ea2aac5550aae009a541c499092e00224d8c2c70769242609c82068f9b242449280c91361068e1fa83f3013a1f32020c2490b6a17840c881a3008208f2540c217042a004a475c3c511d5252e124894a94ff13cc1e982150b9d29f62ec85d70ebd29ee1e9884294f3181453c48f1822a12ca451c54711e2228a53cc1cf130529de00982ee94eb15a42fc4a7389b6221a538c5e30bbe092c41c4a6f8152007406d824902e208da0d1c23d046e036c0d14a6d8592132a535c5210a1929a62fc89e90415299e12c87b0947b09640fa42db888620f42fb81bf04e228f406a83b505b611da532c4e105e20bb41ee801294c7092c124822b003a1f6c18283f693df081c26489ef098d29861a4837d07f620841f98a5f818228ea4a6c0e3129929762d984c90dde06f40a141898b7614fc0c4893094b709642f845a58b4e169421488e682fb1424286849d036e05f23e9c5290dd71f4c43d418b8566062c25784b30dd60ca40cb801c886f16cc2d880e1086d29661a282910615295e27184c680e3001403845fd8ad217f251dc0d91475295616383ae94a7151c3a04a5184de09b4013415d82ba004a527c05d0e0d293615b869894970db41b7873708961ce2524c0e712bd05060a084c6948f1a8437d85f2948b151c50a4a438e66076c3984a4186360c3251fc3bb0842118a51ec0df04e128ee01c80a6947317ec4f785f6946f11f451b48ff88fa23fa4fec74313fa1cfa51bc4bb09a628d6268872c862f0cf418b8368826b04d410140f981ee03e40618011011528ce10a823f020e0512518c36d07761aec2d782bb057219744714a2b84da28aa517c453145b158c2fb4a2b8aca17e2514c1bf0add288e17982f5063e0ad24f7c0df0ffd0586008816093d306f401340b789aa02da4d6c51513591f9e10887e68adb17fc4f4456b8ad600942b640b78b8602da349c3bf0d2526b630089ac93170ef44c544838b72120a3f3c5bd0fcd09ee301827a8de31714378496b843a25aa4f4c5bd14450cd623f8334927b175449e41f38b7e07ca048c5db01211a9626986a48cf30a1c33c46e1869e1b824b0c5b112c1034e2a380d293cf16f44f349a78b7a27a212fc5d504bd02c624e80b085470a14151418d83ca269a082c1050319269601c89a4910f221c0134691807227ba03bc0770c761a42513c217121528960f585b6944710a44594a2183ca099c101405180060142123c109028502ee05d8246943f05ec285482186fa2082241c6890d6e120a50ec1310405229600180528b53094445244838b520e2a07fc48301fe129a50dc5150af1150e2a1857c84ff00140284189918a17c20c3c187031209fa50cc47d0979285e08f810e931f0eec4c7451f8a3e188250ac20f0b7e096423e84d3025212f436386c30cba1bfc0f985a70bd5255e29e89571259220e30184231105284e29085de94231a5c37e886e93f7071c4fd4a0f89b2172a506c275020e08fa19dc3830b6d052e19d814a8fd70e143f547e784b21f9a505c30907e5282614a82d2940f0f741e98054940b0a3c15a49df814a0fe24bbc37112ee279a31fc941028518be2788481842a172a19ac51509ed06a610389df0409034e2dd88fa816305ec287402d8652033400e401f8d3e16e42e983e1134617b419a80d3005a02c40d4801f0c5e1edc31f860f090202640f086a0940709242f045178bc6177c125884485f716542c9851705f613da364c5d70d9126f626384c5058a04fc004489786ee26f444b467f860219fc31f46f3807a1bca076c0ed080e119a500c5b50406081c06f807093770bdc4dd82f293ff032402849fd8a761d02358c71d0e7e1cc43a187330e76073c30286b093f7073431149f9819a030411d49f78ba610c42f4480b86320c2a3e2c0bf014d06360c6817c83470304054415388fa27d43e281a302a50cde1d48337074d1f1640586a50f89054e31a87b702a6) (ReplayFast.packedGroup 6 0x161412085dd07fa21ec3a185b10e6e0fec04787330b920ee42fd824f0e6a1cec383871d0e8229e42ec86690cce1a2c32f8b151169140e2fb83491162104454644fd85ba172424883cb0bee17ec0df87d30ac609c406d84fd07fa103c20887db08162b041b487d10f82063c55f850310f60f743998afb152a1cdc39a87310e7618e438347d3967212462fd87f114a221cc46a82dd0b92172c10685f70bf606fc127827101b612442d8836b07ba1f4a479ca5f0a5221ea3e9ca43152a1f4c54d8afb0e661cc452781f50caa1a842ec874091af24ec3b544918fe221cc34183fb0922103c46b830d0533001c14c88f296630954336c0ef0cd9244e18e84ae84230844383463986da0eec077805d04222a6432a865b0d1218e4328891300f20ea414e800b11391d9e3b381050a1d28ee10c85ca8e130944384449187ea0fec18d830d1476124254cc1db04222cc23c9c7930df9280619483210b1d0b7611182dc8b0b297c4c985fb0bee1a0c2ef83830a4620e45998a29017e2a6216ec4e905ba280420588a90bbe06642c2824d0f8a02fc27e4a0189e60b742778a01167217ec2fb81bf04e2036c5a284fd89fa17da5a2c2dd09de280459c84110fa22b7e12086b0957f2b7c2d8850e94030b742fb84ef0bf609bc33a87ff002618b45148349068622c420788d7157e0fec1c1874314c22b4c50085c705dd2986302873a94030b742fb853909de19d431685fb0e8628a41a488b1081e235c54d8a61099e1cfc39b85c114022cfe39e85150e81235e46b8a3a94032afc1fd8a01024212f436086d7167b1cf4496871c951b22341c180a6947700141c28b3307f522c62fd85df002e22c24cec0bf018a0a5c1fb833d08e90b7627482dc85cf01b40d442dd85ce13cc16e8aab09de2b2439e8745167a00ac38f874707d226fc3a143e9951a1d0a16ec4f3167e0b745a282e7881622a4173899d0bbd0b761be82dd079601b41f483af05220d1400481e7126a127451d4b4592521cf459e8b43968226fe3b187ab137e1e5a5a0c575167a2b244f049a193420e2a59fc4ef0e852cf62dc87349163030c4584a3b861a00642078a3b07e92cee1e583ae8f3b1e543ce8725151a1d3a316c5fb0bee28ac137862c93c31ccc4f0874495c3008c5704b398bf617dc1838a28966f151c29d87ae88130ddc20483d1072d245e1ed891694a7294c3a24b358a46177a585c377081a1a0a52fc53316150fa61f98a5f07f505ce3ed83e90a4e05ca25ac535022e12d2599c34906192ad63c189c90e2d1246003849111e51f1620585f7164a2ccc1c288a90bf61f1455a8a289667102c3414ab586920fda183c0231569029e0118005060e029c1fd4a1b8e7a27f450d874289fb0fdc27e85de966309444e44b2f8e7a2cb623e873e964b008c010856e95bf0fec0b98ade914f00e445383fb06360fd242bc48510ad29862fd81bf06fa2c943ff8a61004d2cae38e81290e7d29ae28b87db0a62280a1f3c1b714d60f9c509412f885604ba594c26d0bf12c9e51c83b0964b112c06f82dc9647112c2fb41a18d8623b42a08a19034215e2336c66d01a52c863e08411163f1f642f14b1d918a198a58dc17b021d2a4e0f5823c8b0b16145498844963306dc11c48b187e622c41fb4b1782da08da45ec8bd15dd2c562cc822696270ddc1cb49398ba224e250ec1e714392c4649e87329527031423a461d893a07ac30e494b9622252c5494b11847208dc04e81750039068e3ed81a290c3183405d88610f6d2c3e02b8206961b01b416180089617103c2ef4b0991d21cca583c6cf0dfd1ee602c87b880c7018c00442dd876e0b741d84a678bda17a4533853f0ea52aee55d87ea8fe3113c3f84b0584660c1c1fd4b0384ca098c01341c183d608fc0e080a3004d0c0e1c183f507e60274181801c8f771eec00442e788ea0b9c2394b01860e009a57fc383004e028c1fd4acf959e177a57cc25513090fae2da83eb135d2ace1fd8af9135e07b45594a9d8e7618143a1475795561cb43d4875702522a7257ecadb15f71cd42dc873c8ff309243fc4af983d605c411f4af7869e15c2283c92915e50fc62d983f10a0d24de0f5893695eb08bc2874a4583d62912579c5470bd11d5612c875495e3028c11f4aef83da16da2bfc8b30a7a15fa576c34b069e1332550c4991449299e53387568ea709643a9407780ba01da522c17b047d1d463a8825915411d2e3c087230f0629143a54aeb814610fc1fb4ae98a121d9c2b94adb80561cca22dc02508b52a3629f8a1492071c74466873080670ddc56d8a8d1206008c01949118e3a1a1c39844ab86da0eec25546878252244205cc0b90d0d2b9e01c8008930b26143b44987930e1de247cc0bf11f11c863c188b90e2d0a0e38682830e4104ee2da813b041525762da895d0fbd2b962bc8ae3839e1c9a527ca4f0e6d1d9e28481b90a1d097e571853f0eae097c3b34ae38ec6097c3a94ae1804215ca56fc0a100112a1e0f48a8695bb09643a34173893a05cc28747c7876616dc03687c695b70fcc56d83f895ab1e0c3cc8ad510a52b6e06e803295b30ae41d24ad7918a17ca56ac2550ec9151e2a3853f0a7a1e9a2a3c7a90a8e1eb2569c325081a0ad2568c1b70362066a4eac26303ca2752567ca030fb5248e0ba850e8eff248c3bf4acd8896254a565c0df004d194e3298a789583)) (q (ReplayFast.packedGroup 6 0x2a6c289833b15f608743a089fd0e7e1cdc39a873b0e862a742e084d10776011c38e8b3d039e1af436b86df0e621ae431b86c10c3219d425385190d4a2864383814f029a1b6c03d80ba808f1cfc4fe874309a21d0454d84f30d1e21dc2e587310e0e0834077812f0cd21aac36b8a1b0e9a15dc0e681c706aa011c203886104ae257a023c0ef0776039c4af804700ee22ba097c05d07760db42e086b90c6e1a5c36084a513e6276c19b8a19053e01140974367838e15e219dca6b01ad0ba60f282051466082a104c5ed0bd2093c29c861c83d3126c19d41e38e661cfc0f18485165e22c43a041e3811a10f439b8929132e023421e874504aa175439a836d083e2bec20585df1152144c48c8199003a03140f185f30dfa1bfc31888ed06ce290c3a1868f0c022cf20f1c74514a6284c3df41898baa076c4bc40d78e7e035c2428b2f0e8213a419e40d78e7e035c39940ed8a2a1af206bc73503c61cdc04680ed07ce2b24494841f0e86035c3a2873b00561c7412a8b1115f61c0c51381578c3229e438340d787ce03b40468743159224a422d8915042a28741b6841f0e8a1cec12a8b1107761bf438086970d5e035c279898f074a1c1c02b82b701de08241028469024216cc0f483530312002439e82ab05e2055c25942bb8dfa1a5c4c741e38e6e023439a83e701da0db4564841f0e8a1cec3df8a430e620eec473870701ae0ba2076c3e7011a1cdc54e836d0b82107c227845103c61cec3a18027077628ac4fe87410d1e19d438e870709aa073c34c82bb057203b44c982410db619a434b86c110d21f2c02d80590c6903b62e0873d15f603b20f1ca9d0e6e14b439d40ed89a2145429d85d907760db434c88b705721b5c36e86b90c621abc28c84a703c603b44fa452d87760db43a180270e620674296871d0cb6205e43b87068cb722e44608a988a5b13540e78683041e196432d86570c2a1b0c3288669102e0036006889b0a590f9e046841f07ce24a42ee87450e6e13f457d85d516220db401586fd0c5e290c31843e7811a107c22784510bba1cdc39d8a4b004e2bec1dd8a550ab6233412783e714861cc43a085d9113e21cc383820f0c5a1c72466c26d14a91af6268892d0d7a1eea458c40b16690d9e1eb836681af0f7400884f312c6117c07080d7100115662ac87868bbb139c2ee462d89e228ea239c4ef0c590f66191836881e30f640788472803f0dbc00f47858bce1e12405c515101502ae00180aa8fe3174c3f840678b82019a173c00305cd228e2268ab08f9b038c3e647c58ba21f123c9c4d50f251a1e2ba86868b0b00b42c244558aba2c8c24a89c710a217dc22a88a2915b15742fb843d092a11142fc80e3114721242668027036e1444553831d14b1054e269815290e71714518481995922bf216dc3c705b51e164948784901717444ab45078bce141a055ca6f01551fc62de89768fa70f444cf40678576019a173c1e905cd068626881a08f9b00844a647c58b76228a3ddc5c3119910163ef87ba872b16e42024033872a00ca3c9c5c3155d05f6071817c8de7001c52e45a587fe28fa28dc3bf0b490126024851a8dd716ec49c468789722cda341c5c30d0d16160cc87cc897b126445643c386ea0f0a25ac21d15f1124624984b48857103458943ab8b622572116c22d11f10b761d586f285170a2c405402d833200b2095c60d0c421edc0958606828f148c4c640e78856039c233412b8a8204ac25e408d85ba184440c814705ba023419ec523091e1baa046c491011a24a416e8afb067a28ec39e8b430e850cf657d868309220234494873d0b0a1cfc56487430e7a2bec5a082150e6614fc23e85d50e6a1cec39b8b090852095419e86fd0312076434b8121161e263a2c2cac91252290c2c285d515f21cd43c287370dfa0db459686308d0712443a2466d94f21c722a8c76b0e1a2a643a44537863a14da1b0c3cb07622c341d7433d91d21e4c39b42e98e662aac47486fd0cae244439f41478922023416e815d028e09842e585c9041a085456482e9132609043a287330e761cfc3838b310e810ba65648afd079624a20aec40b1152177c0cc8919133a09320a3c491011a0b740a389931592090452185cb0b9208341e583dd0b0a2be439d873f0e0e1d143368740828f023424882dd028e2aac5648a3b15f9051e57d8a9b092202f404682dd10322b245218aab0b0a1cd457c873706da1a8437d87850e89023624882dd02ba284c20588d51252051c57d808d0c5e199a0a3c48f11e502363168a130a4217843ed81930b1215442c781950b96172410d82e902be051c0b9849d011905760ae840b1152177c48c8845018a02fc23a8361052d057616e85c9067a23540ae433d932614a42ef833d0fb50576248892902ba18bc57d866789fa2b6a0aec2dd02ba18b61ee85c882bb2354521849105ba161457c815d0bbb264c29485df0fb6172419ec193032a163c171890e82bb057427e833c8ab3180c3be433d8bba1cd20aec5df0d06178c422852f070602fc2e582b507ee0a5c2ac8345067a057417845dd882221142f082410e6e1cec38387310e8a0db421486928b0b1d6c3b0875d15461da438587470852272a281c02b09fb1cec3018744892313f431685fb0bee13f413787ff05ba172c540821504c2172424883cb0f8a28a41a1834905e20a74281899314be) (ReplayFast.packedGroup 6 0xa6c0f185b711fa08cc1fa83fb082208d40048291060a06fc0dd84cc846b08d4004429b870a2bba0f1c009070616dc0f1823308220fec11a829106110276535809c83c70fcc1fa80a305c20a4400441a389c2210205cc2c506110276023809d03460df405c82d1167502e620780b9092a1f2454140b98fb6103c1be80d711fa24d43e481eb0faa02e41678ab305360c220d1c37d0fd60fd454180b8825f126400440b98b6e23f40f582cf15710276023809d0b66125c24c8009014a1fac4d787da813b0c641fe8047025e009401184e1110e157c29c884102420a5c164809d08221f6c0f180f707d60c7c0cf85b707f624ac54781d903da20042028afb152e0a740d187790f0e1d6438d88b50422017405c41a392562b243a085d10e6208440d14319825e011c012802309c2221c1a1855f059202743f583190012067c532829d15f61d1439e87410e8626b438e4319804a008c1c18b0107e50c2626484c5037a15c2097c047025e05b624b8499092a0c240238499092e0582097c12f008e05b43ed83eb11fa16dc3ea84e1058a1bca14dc7db07d6035c14d83ed0ff20c162b882788347096412b416d825e027402387eb0346138418285b50706002409e857102da0eac11b8249023d04f6263813d020e2bc4013412f808e04bc24b8499092a0584184c40f0f9200220b0c7eb001104be02384e3025e1f6c1f585b701ae1f541628319099204dc57f40d7881e1f5c3ed84110f8205d406b412f808e0c7c49584e315921fac0d1830506d60e0c004819f02660adc26385390ae206cc0b08a970e761cc43a28737085204ba182c5b707e60fd418487d48347068c2da894b0a4a0c142f28af507ed068e2db81a30ff60fa629385e4863f08544ac43198fb60a441f684c50ff215c2097c86b025d08d63e0823486130a4405182e1899227a4262409d808e1364246809d004600944208297059229cc1a182e103c629943f582b106121f5c4a042e1891a101c0998aac852f0d241a284c483c7103c3ed87d707d623f431f409d808e0cdc26c848d013a1f6c0cb83eb05561f542db409d811a027441c8abd095d02361fb82970632244a023c1e3008e10f4046416189e608640b04135842a04d20f1c04703c610e4046c2e10119078e02381e3008e0f5c421831e87cf121427c43c189aa22da18fc04707820f9c18f804705c20cdc43b841f0e8a18dc300874287cf011c48b83c187ae102c2f1824b0fae0d8c4d443b18606002218fc997008d0c2620282ab00110c0e0f6885e85eb1a4411f42e788da17220b6c7eb02ee05b41818008832f12cc0cb84ae85c3102c4548acf04961f5c19187fd08ea11c457583db01e9011e023837d00f6112c1e58b271599080e36087ba83cf124c51241d7963208f20cec58f0b0e06cc0e9407b808e235403d406f801201bc41b40bb83d6152a03dc0bb00f606740f382e10406075c3b489850f561ec43ac872f0e36194c34141d7833a01ec17080bb03ad0b86490804684bf0bd4179831f06d1079e3a2819d00f602ec4c481d795562b243a1873d15f600ac4df871f07d21d1a0cec07b155602ec046841f1592011c1be83cb09e61d0c3a2819d0dfa195c36081e70e7a075c10685ce83cf01ec02383cb139e184a0ebca430e7e198c15b83b300ae28f4398419d84be25ac56e85f080f702ec046841f008e075c0f383cb1146067417087450e7601ec10688711032061e2dd873e80f71d0c39a8547017a2b2439f85bb15e61bfc380870311da1abc30c807b04aa19b4383407b8e3e1c2c26a81cf116e29e407783c100f615f40c3825d12bd0b861e5837d00d2085c43a82e705c20eca173c069042e0b9c04541e781da011a0ebc0470796216c05d808d0892075c5648afb13c21cfa0ebc48f0a4624d44238ae903ce0c240044055819601520bfc21511b905461fd8a4107e903b610a882e81770cdc023837d017622f41e583370176011c1be80ed02a2075c20f844d00de0ecc15b817e852b1d443d3417f95562b243a2817f0dfa1b0439e873f0cc61d0a0ebc37d07620f9c4d2806f07f60fd40118a4082a303b405d83370ad6011c1be81e511fa216c0a888a304c6075c1d680470892004c1be88fd159e0f6417783271409075e4b0810b0415071e179828f144507063cf87c50f4105461be88fd03ca254c14a8009021604341638b03038208dc0c981d6826b0794131813481db0cdc05d8a9b1592011c1be852d02a2071c2bb86c30f561ec43ac872f0f5e1a1c07646c3883e054431bc1c70a8e1cc4555817f0dfe23b431b86c30ea2285451a47518f521ca436ec51512591b0e0e385470e622aac0bf86370ba21bfc47687570a2a2cf231bc7a7142a1caa2bbcaab0e8a15dc398861d841e1c722bbc73104b20ebc1d882b700ae15dc59581f88aef151c32c86570d861bf451b88fb0f4d14b64e780468a332cfc3a1417f82fe1d4c0bf86eb0ea9101e20887db1072046425843e786fa0ebc1d88291134a0fea1aac195023d05460f28151042e0a942248b0286770f2c416433796422b3a06bc0d71245095e46485ea84072b243cb879d0f35071e3cf87a30f4a1c9c26a875082ff151c2f840d787da08ea023c0470176035a0a7c9af02fd05360f28202825f10a452d40eb88a209ac2fd40bb9326297c3eb407b880e01de0758466808f1cf406b8acf1642)))) (q (q (q (ReplayFast.packedGroup 6 0x1f9a236c42910a6204c46d4451930e023414dc45105361daa22fc985096a2b720fcc969158e07e222cc6ed0ef5114614d8932889f1c3c467877c889b03bc386444b88260c62220c5d10ba61e3a0b8c1eb02e110f602e85c5077e279221cc51d0a3d109e2f18527111d100e1eb882c80ef100c03b43eb888226c21cec5e10bbe09244474383892a0d6e271813885a30ffc5244297852e0c32160c0e105d90a9e16887ae84a70a9c01382c104a50c8e16182c105db1164046845e857f0ca420e429b86de0db43bd425386b60bc2039c00500e507160e2825313050a662ef832308f1088e1a1834f08ed078e0e981ad036208da0ccc20f025219043dd41519322177c0648838826f023422482cb0611030e23f851510ba22ca046c223011a10f402380eb115a0572046c223011a030c02381e305da009a061c45112190236111804703c6030c04684dd101a23d42a98451053617e442481b1057d037e16c84ca811b2a7404640c3844603aa059ca8710560b14532408d8446011c09b85f70bf6213c2ae80df01b602cc26c848d1326297c046802d10f502ce06f80b30446011c09b85f70aba213c2fd88f502a20e0c1c28009033e030c2078ad306d229920a8c1370bf6037c1378223008e17dc2ae884f01d60fac14c40df8446011c09b884f07d6009a059c223008e04dc2fb855d109e17ec2608807097e036c2e482d50166065c3ed808c8167088c07582b7026e17ec02385f70aba201c06f826f097e17241dc80db02a20dac465839d05b2033c47a84b90e66109c39880b307fa030e2ef85e30332030a059cafb0b920ee42e5820d016610e42e28736887318e439b40b383b61c3c38b87150e3217142ec847f0a2a268415080b2884f1df43a787990e261e542e281db0bb22a642dc847f13710e763b5875b0e92235c2a885c513b90e3632883a8866f0a741c640df86fa037c06d8151104109f6083814282d302d413e414b90720e7419b40b383b60db42ec86310d9a193c32886170b5e186432e825103ea052c02f84f909ee059c0b486790166109c46d414b83b609441b68949029602ca202c2670bf50fbe24c813310810fae11183eb008d0fb62ad85f6816702cc3db43eb8ad204dc2fb40b3816627ec306824304ed0c16121860c85a3176423f86ba826f1f8c1118137008e271c1118047092a114422782d0857f132c16c888a826f04dc111804708a2113c26c848d02e629d209bc74107d6088c075804708960afc57d8569083e138439985d9026e0bb452187310e6e17641b6830508fe1cf2182c2510c3a171435d85af056e197443f84ca826f107c3478569026e295c521847b060a0adc398873706da171435d43eb84461cd2182c4e506090c7e2f1831f0bbd028600280a1004d05460a883fa87631e8c3ca87150e4e2b8c36d434589da23c20cbc4db091a065a0a8c345052205421d5c269162d0e7648c85e4822f124c08b84b0866f20e400e85e5032a12c218fc017133506660cc8536863326dc2f140a18142054218bc5690bed028e24b80a284470f4c4618222860b04dc265430385221bba176c26d14e90b3e002800703de1bd2116c36905d9088e1168337044508b6116844f16150b361ea89cc845b08b453d856f0bee1144013429984e217d406d83fb02a2001414c429b8bee17e42288270845b08b42fc8269044508b611683d5050726cc215422d837206fc116823386ee10342f189b313fe0e72116c303044507b61e9882c83c7113c4274139827208544f7892e838f0a5c14882e082ef1d743ad8aa30e8e276c38540eb813a03ac04e8177089e011c013826914e905de023809d02ee213c013417784d217f209ec76f05061dda05cc32106d1028e2b382cd09890276023809d0172125c24c8495027a028c0718176827b29ac09e41bb891a16c416583cb038e0ecc2e7807f002504f602384e10279068e3fe89de827b011c04e861103460d2c09e41a3808e02e424684950932125c2d9809d034600941a0834f0012029455d814f111a078c13a41a38346212411984ca8347068c01384cb001206d418141a395ee06e41d84177804200240f6814e827b0b2c22f40b994d602e206bc34b069e131205cc09d008e068c05c81eb0fea0fbc0bb802101c629142b884e1027902e614d87dd008e0a6c0d1809d0376028c071800901ae138405c40d781ae191205cc1a3008e0a6c05c80088377011c04e829b0b6e06ec00482cf05c2102c14888a9045a0fe20bbc02702ee08fc168c4e102e50b3e22f82cf05c1053e0a7823e836706cc0d784c6848f06d40dc84c683470274023802515da0d2c1a784c509c6068c2db88fd048d068e01280230b6a1f7c1f7813f1419027604e816d93a6011a04eca6b02da068c2d880470932125c00480a507f60d141a48317091a1fac44680250046027413a84e103c7132c09c8a64834702740f1804702da00940118275027e068a11ac349068a12f20b8c1710479078e04e816d0fbe0a6c2db8b05001106ee270804682e70b8442487ff098d05b6023816d008e138404e8047037607ac3fa81730466131c42480a303c508ce0df857083c7011c04e81bb03d624d43fa81731606093c083823d0fae103c04683f705f21d1439e8ac912561d0c3a0853d0ba2145423f84f7160e23ea0b9c1eb14c605cc0bd85e50f9e08f20ddc29b0fba) (ReplayFast.packedGroup 6 0x59e0b38a4681bf037c2c6410d83ca08e4132823d13aa07f42aa810d098d064e23f8ab482cf168c40a877e821329f43b285db0f1d0336521873f0e621f9438e40a1832a177c2f080cd0b9617240b3820d003a1f5c0c9858f0b122554237853907960f741e982d905f6023403d854d0aae132405081090b6e1f7c0cf88ab043504260fd810903dd0286090808d017a211c1c280a108be24ac20f87450be61bf432b81f90e6106562ef85e1019a16c42e48167003a064c2c7858912aa11bc1e98a0705b20bec046807b0a9a15542ab8a83086e02820b3c0cd0036105420c8321033a003c126415b89ce14a40b385cb0bbe17840668193003a0c94190890f02b606720b5c7450e0e1ce439987370e6210c432d41678a52139c2c785c90bbe178450080cd003a0b8c0ca890e825b0f2c27082cb0f7a0d3c1d641198a2a135c30088b7101616442e886d50d960cd44d683110b421b4c41185770666200c32f843507be04440b38227048a1eda088c60101a7174426b8515116e1b54365880302c60cd417c86df0c321b4c41185e709421ccc069824f04b21cc40888739013a04b41bb829d11fa26b4147859111662b4c45041118e66034c12d825d09ae145445b86d70ba21b543658803066a1ae423f82fd0f6e192c0888119094e12a4211805d053a1cec2098431124a1cda088c113022205aa096c73103ca073c2f3809d081208dc39d82410ada1b6c39b87070dd20a92069c4d70a2a22dc36988230bce034c2bb880b0e7e107c2de8737025a1ce4470809c825b108c39d83c9118504660e7847f0a2a22dc2bf86d70b22265202ec05d15f5033e2f182bf0bc101d65178a2b120e009a02ec92100ba0cbc39a89970e76124c39b89890e0e0ef408c857500ea023439c83ff019e1acc54e88ce819f265c08c8575153a186403a8735132e1cec249808d0e720ffc39b89890e0e0ef40968735132e1cec03a808d0e720ffc24984e90b92172c3a0805d0e3a1cdc4c48707077a04642ba85970b2210f443483a50e62015c15b81cf01de29e436d8467049e0904354854714ea17e449385e30bc21b2c24684c9138a1894192841d0a2614dc05680cf0e6501d639a89970e76124c274874113120174009871d0e6e1c1c1de81190b2e16443a285ff0ada0aec37e87010e061a2c34b86af0c320e9415b84f10e720ffc2d2846706a601d419b82f089e31d142ff809d0e66073c12a898289271cdc4b7842902ff02343a2405d8a4a1cd439b89890e0e05fc398805d09d60cf43a083bd023215d42cb873b05761d14046873912de0ffc33b42bb857615b2230c219118d0cbe278850884bf0f2c27488d305960cbc1a1825e839728a42fb80e305d904663a18afb0bba14a40e581190562265c17d411989ce14a448781190b92177c2f083d7001e033412641cb8a52139c4cb8461121e12bc24981ca88c30ac42ee852905f7177c23085e085c3124c08d400b80160bba0b2c88f0bbd033e2ca85930a72159c26184f909ee0bec170816702ca0bf406786228903111424041e7870e079a2a7c5cb1196086a2a3c5fb0bf22c94296c34f05d9149627586108a13123c291881d0bbe033400e819511dd13c629285df0ffa0c942a344e58ffa1422240c447004d0e361c6864e88cb0a2c1a4850a8753000c45589bd069a15c21b2c4e509010d6601185aa83b7076c4dc8968865b16c428583490a1d0a862858511063a0c2a139c3a50752108437640f984c62762045c02304e500461ee801109e6022c400800501f2008c169825e84eb1ecc484410188fa0a7c15086c106de174c2dd89310a7e198c31885e902021bec34f86cb13460f8401883310c1e193433e83010a2a15fc4018899030907de468870682932a5c14d87350e0e1cec39c87370a5a03bc2de873108ce079435486a70d3e208c0fb40e7847a08dc06d8274813314fc4fb407981ce118c04c832d0cfd003e39d87350c8219e419d84f10c5e052434387310e6e03ac1088a97053615d41fe87070e7214b402e843d01de1d1434a869d0d2e1a7c31d86ab00f211941b2800f0e82187c2eb868507c20c3c17e835886cb14842a785e10b0e0d943eb46878c5a19e633c868f0e6119e643b833b0c8203ac1fe829b152e1cec33c87068d07195434a8ad911c519e639b8677953a237a336c1eb070e1fd2329c8510fee21442fd8a7512c919162b289668c8303ac19d8970809b013400441619416058231fc17b152518e61bd8379001216c41598344875b0ecc1d683ae8c6f009c0a18aec8af71b642bd461788461dba309c7a50f2a108c3c540f581ea11c2306c9e71026269a2fec5c113d517c60138445145917be1ce8839082e092c2f145d98bc6105c3e845cf8bbe142c286841509360c2a2dcc3070bf20d3c2fd45ab804a09d22cdc3bf11bd10ae1e9842a8afb103404e45778be2166c2f7454b878a0b2c27088e112c6097a2a4c9430ee1151e291848f10c514de41c85350a46092c49f4427873a1f642134203825217ac12b86fd0b56080a200c5bd134e10c4200452d80ba146c508898e875b0eb407082e08a3f005c15f401f8ba6007c2f4451d8596234c33b8343061113b600982f689bb180c3ae870b03f2146c32b86fd10a512d6238847701eb031c07a44b3842a256a182c2fd0a9213da122c245060912c6425888288eb1bf432b8697128a)) (q (ReplayFast.packedGroup 6 0x4e410a810f150624bc48480ed01160b04453406f811a00cc04e8733025e00642058133011a010c5648033013a1d0c20780bd04aa01bc02e87350e6e16f41b681150df605dc350406f808e138c1be806f0f7a0b2c1e5888d089208b2097c019081602340218033013a20640978980826700642058132826f12342034019808600cc023808d013a006409b83db103e0c7a09bc0190267010c0198047011a027402e88c710ee2b2410b812f12562b6a097c0430066011c270837d0f7a06ec09b41158cc22b5200cc019000a00cc02385df030213642468a5f1072172c4238297022a086a00cc033008e2a0c046809d030213640a580430066011c0c084d9150604bc046809d00ba0454099801901ae21040ae83f3024204fc564837d1256117c3a2802b021a1cec26e87468033010c0198047025e06045418115002600640b6836911a600cc0b680430066011c097818102662a0c08a84d9011a178c2e580bf04360fdc22d83a8822b010c0198047011a0454099c7df07f202fc4c9411589b204541f78133033e0d1452b82d70ae206cc0af4181808600cc046809d063d04be2ef80430066011c046831d09c20604181812f052d06061a485711666008454181c68067064c2158033043d02f60c0808d017a064e046857d01d60a0c2f183d50fae068c11941898bf6213c18b8aa882b7056c4c4821b117d06063a085d70e7105ae538891d0a6a280a0adc5ef001e29c201cc1e504ce10142fc834f164a15bc53481b9031a08fc1258039015102de38e80b70e8105262e184b90e3a1d143df8259040504663a087430e72046439e40f584460d0c07a410f8b6a16c41ad410d8e0e084c38e41098a3e0c7a070c31f0a3e0312037c37f000e001441783cb058608541d783b301c201ba06fc495138e157447b80e305da16e4370834b0979032e39f85c10e6d03162f0891905f502ce12881da808713bc02140a18c2e1db203dc7810f8a1e0a035c73906de1cd2021c0430a2e01ac2e4881b079627c403d897f0bce1ccc02e850280f701ac02185cb014217241ee821b13e20f2c40d83b90a2e14c4290851302b61d1404688cd03a60d7c0878181018e09bc29c85810bf6107c39e8a9b00f61d6c3b0875f0ec60ffc086407b95361ce439a873b0e7e0ffc06f406b83da0314059836b0142211402185e30a2e18bc03585210b920ee431680bf0a5e01ec46a816a80f701ec1fc83f5068e0c3424b8904818b02cc2e480430a2e028429083c907a20a6c0ae843f008e10ec1738555110a009a059c9f10142010c2f185170c5e01ac22f8521017a172c106862d0b9209040ad83cb07a61d14495805d0e6202cc332873b0e6605dc301827b031210a438740b394861f0c31481930e7901ae2e483b90b96083431680430a2e18bc05088450bc603142908513016629ec03540b3816627b42fb40b389020b9c0e84095890217ea035c5e711aa114402e808d021216e4521815b0302031c29c855315362a542d7864f0cba1944399855100d6093c38485fb083e1cdc45c873080d71cec03583ff0e7101ae521810900ba16bc39d864f0ca2197431886cd0d461cdc398827303ea0e8c0a44043814214c4448891d00d6160c02188d50bf217dc06381b105da074c007862f0b71010e0508531123a1f6c44888d50086003c31785c90c5a0ee40b5404382b6028429085310fb6235448e806b005a010c05980cb12521d1454d829b00ba110435086bf0e7a1d0438e873f0e62134c04a40cb83b2078c52140b38166010e05085210a6222443ed88d5123a0a6c035858300ba211406580c112fa074c0d881af035a06cc26589f908f616c42d98497025e0adc084804300ae06542d08666832b01744c0838d0e6d05de44a873c80d70284298891d0fb622442e585c9077201ac316800f042a05dc1e5816b853605aa0bbc0a10a4214c43ed891d02b62244035800f0212172c10a8a430c5a17241dc820d00ba0ff428985e711aa0d7c2288181018e14e42a98a9b152a1a8431386310caa1a5436786a30e761cc42498149821205dc39085a909f2226422c40c78bf2038c2fb406b8b920ee42e5815b014214c4448806b018e23541af84730292060601382ed07d90526298891d0bce148454d884501821f6c01683fd0a26086c42a826f0bf617e420f85390b021cfc39e810d8e66037e009845100ba1cdc3a0871d0e72134c36486990d6a0adc30486f8818f01ac05985c90b960f7410d40b381421724298891d00ba1f6c448802d07fa09841e587890e8a13f439f814913c101ae2e483cb016616842d681d90142148429887db005a211406085cb0a9e0434084826102b6047c2e480cb018e247444883fd0a5e043c3c484570e8a037c0ce82c505b216344458555098613040c0806b01c9037e1dc824f03fa037c29c85810be61bf438086970d5e059c0ca83a482cf156422740b381421484298802d108a03042e5854f021a172406580c7123a1f6c0ad88910a5e0f2c059810f919a154c47a835f004e038c2fc40b38536042408f878908ae1cf44c08167033a0b1416c82d50b1a222c2aa84c10986060407280b300d7043c0358008833b27140ce84df09961bbc2d8812f03fe010a0cec5810aaa29940728a0503fe13220b3c3b900ba093c0fe80df0a7216040b38195856e299450284c882cf059c3b482a70f0d) (ReplayFast.packedGroup 6 0x4c39d897f0bd2186c54b805d0bd21bf438086970d5e059c2338463074a0d4c15b82f1053a0e2c226402580ba1ccc2748033004a01fc00989970e8a13f401585bb0b7a1cdc12f873e80ff13a43a2807f0c22140a03fca2709d22a94495890b091a01fa019c05d0e8a026c02380eb09fa1234019873312fe00aa012c48f028e148c3b384af05160ac41558025020a02da064c3bf0d561acc34b86190bfa016c4f281c50f71031e02583988007036c00140b78a16143c1a4830a814b27c430884e909c21ccc3a1820d0e7e16ec29f80a50c02095447487030e3a186415640a58482176412a81190e39028e141804681332c0c11b407f85961474184807f01ae057a042c06513a627f2032c9fd010a14e40328099156d019629c808513fa01940528ab70bee17242fc83d301c6172c17680250696035c53680a3068212640a181590b720bc433c89b5056902964fe8391010a14e4246883505921d14045c5f7011617e204cc5f70bf209b407185cb004e07f41a584ca812b0d2c2fb406580ca27f40428539104a0cec42680950375019603289fc812b004c2a540658a720192043c7390e0e1cc421e88c11391021627089fc810307940f4837711fa162c0b080a501f20fe444b802702fa0fc203ec3470a2101ce04c88c51261006e15984e907a60bdc179833f00350196270884d0b62019201bc5f70bf209a44b34005843625d410d88bf0436001448d8736800b046c023806b0e721cd43988707008600dc00287450083174c01640378e762a7421083ff0b3500d63f68176805b1cfc38e85e70e86180426a873f0e6218740a4400b87ae203c002c073005a14e439e83d7011a001420f84810aca156c2b480bd153617242e68403099e083400587330e721cfc38e87410a32032c39b8371063e0ff423584130d92017439a86b50166129439886e9053a2a041de8a4d05dd002e2f380730102114402e802d000a12042b48117152a0f5c2e6820d0b92133c2018565153602f40dc855b0bea11142238539011a1cc439f87430e3a02dc48181cf02520764363839d046e08fc32380170fae02a40aa8363064e0b4c0054005805a17ec0df824f00fa01cc1eb808d0bce17242e689f11186100c10680410e66021404a8271152a086c06a80f108ee105c20982eb00ba11440438005114a00d401b85b708f618cc52186a10caa0332042c3d714522c94183891701e901062fd802d07ae17242678403118627c42e680730e7a02342f3814b04ce09ac1ce8081017a28a454d8a9504361ffc289805d08a20d741118471010a223c20a82ef0082281414e85b703b21fa203ec02d00fa17ec0df8aca80fb00b41eb802306ba088c25a807d0b9901ce01683d708861734039802306ba04cc111807d096901ce22188250bf61fdc52882da805b0f5c2e481b303a6274c0e8808d09de100c2fb8443005a02f418f841300ba076c39b402d87ae173420181b30bf2031c54280270436274c2fb8443152a06dc10685c903a21ccc04685e70bb205743e0802d01e6032423c82e505d60e7c043805d08a201cc449851108f61c7439f808d0e721cc40e380b283b71cfc39c87310e860dc405b41d383a206cc52141d18bf217dc134848083672a140638b29004d045e1338117080a17e441e8217088e120422281b90365020620989910fa60f5c2e6844b0fae0e7c0408298838f02f42ed814b0e6506ce0f282f514d102ce09480b2836312540f288fd0ac2014c058817b046a2c0c0138a91124d06be45b86f702e5016e1b8843300b60e9a0d6c25d0859069e2de894681b3069c06c8002834f2b9c06c80a881bf115406f411b84360882081c103023500ce270837d0065006e15983d906d2216425b801b05c1063e51c88ea82cb146c43783bf085211d2080c42307fe0dbc26885ff01321bf43458101071505762ec808d02ca063c54285ce812b0574515809482d3135c0e7889b016a05a431584391201069602985b68347170c34141698c0a05a201cc08d0071067e2f38a66833b0eec23641958086151a09ecac50279064e2df8256830b11f435e4181950e1f1a04cc5bb013105fe242830482ef170c3f241738b7a27da0a8c41302a105b61c0836081f3079407c409b91620062029c37900a5002604d8008813f027c004406d80da0022025c04b001102960528008806b00d40044037806e0022029c37b001100f601e8008805300a40044005800a014a054c0050151000e00180a882bf0b1c1e683b481eb03d42fb415d945609bc2f8414b829609ac13485f0829717ec2fc8565090104e6211878c826f009c2af888682670f1c1f5412f890e18c2096c32f0179045e51082670bf617e4223844513d1045608782490fb20692087c5e308361f42053c4950aba271c45688f701be031c134863705da0d1c402409d87aa1732032c4e1034e00cc0328a8280d3085c03488310b6a22041c0408b81c605ca037c2cb037622ac1c08032802b19c433986490c56181c00a8185084a0dcc048403f84221cc2019c12d1099006603781330032103c20584110fb6010c0198047011a027426c848d0a6a12bc08b81370fbe004c2db803f04be022a01fc7df011a00fc14480a7061100fe3ef8297001200fc1fd408b88b6035c57b8309098e0a24543814280df00642058033008e023404e812f09c605fc03781d91486))) (q (q (ReplayFast.packedGroup 6 0x133c07580310536028c39c81e50b6e0e1c03881a9042e2a5c04d83fd0172093c132826304ce009c3a280a90f1224a42e987850dfa1bec37f87010e061a5c34f88ed0d5e1cfc1f18167034e0ae400087428173079410589d7028a1f040bc89f880e303ac01883870086028c01e8293051a02ec03282170b8e2a0403882ef0136008c05c40bb81d600c41c3803d04ca19d40384065802a03ac0f2812d029a05e40a2400180ba1cd4032853f0656093c2e984f5011e02ec0b1822900020f841fe80db0bca144c0d740bb865a1f6411e40018d82017439a800100cb1c9c39280b10e4500060e78123116e0c4c18086810cf6000404987b7024e06aa019c0a301d60122018c01501d600c401980650ca600e2032c17d00630e840518043002a03ac39c805d00de02ec05e8065153600e43a280a90e76108c06e80fd0e6a0ffc39f836f0b7617a437e86fb0d8218c434f89a307c200c439e811b095a0cc414381b681bb01bc05d80390796028c00a80eb070205b447e87cd093e0c8c22e828f0f6a0d0453b40bb879601bc0518043002a03ac06e80e311fa02ec24d816d00da060416380f90042099404f82e881f3028c0138a2b08b9038e02180f9070205ec0a78b03000e02fc07f857281bb149c3ec811f026a16c41c0837f02f6040c49b8b03031a080416383b501ba038a09ac7d90f82079447e80bb0013126c280800904790056051800f06ca03ac07f809b002903fe04d8038802b017439c87450ba6010c05480a30ad60054259833b09d6079c3c4845712520a6c28380c30e6a1c0435786fb0d3e1bf434b868b077204d439c85d307fe0f8c1f0838b08c6023c17c829d06a621dc08b819305be0d4200ac0150187028c39d4015808602a402e87390e8a174c211818b0ee21ddc3ba87730a92134437585bb0f8a15fc06186fd0df61bfc0d081cd0d721a7c36588ed01fe00520c5c7450e72108c0218085014602a42e9873f0b7617a437e87010d5e1d0c3a285bb07fe108c10a887710b613cc41383b908ce059c4c580b10e29054602180850152079405187390712174c4bd84e100de1e2454b8151042a24240bfc05708021cda0a8c043010a028c009873b0e6e03b61ff8389152e01742de81730dfa1c0434586970d5e22d414e819280df1384076806e8153028c27e40038086021405e801903ca1794289800302c613e43d687a7078229fc3954003800608da04ac039003207940a8891d083602ac12481a50bc2127c0c8823d012a02a20a8c043044a07942ef8319002e054201cc0430071035606a81ac82a30f4c346839f00a3014413f849f0349007648e801c829f127450f40f9870205ec19640ab883602aa06ec34f15c21172066c0dd029d007602980cd003902660f280f9013104b611b80f9847e092c06c40bf83ca06e40de80f9046e02fc105410383d62c6a027c4db091a013c1e9818a809f013c1e982b30259013e31c82b3032e136c444810310ca123442c839302a20acc2958581009e13b20a8c3930c720acc26d848d10b2071c299801302a221e2026c50f0a162b841a489e8803b014c1cb8399055e013400e414b8b72052a00ac85702fe0bfc00a41c79072013c0964003800608f20c9c389152e118c2278353113a236a088c4230e0e1cc425888d0814b023401940a387ae1724279871d00861d0c05181110e81028e1eb85c909e617344e980a300161d1421380a482230f5c2e484e90016274c0518745008614f427a81190e7a0954088401f8b7a1a5434b86890dfa22d41c7829f003d04962a2812503250716009854b11c2234c27082e683771c443da841f056e2c742f4408387a6020a0dbc60b057906d60da827c801b083c36286c70ca2191c30c800c836715a44198967097e23aa0a7c02104d6053a0b8c92b005502fe05f80d8827310a42108745011a1ce203fc95100fe14fc09c40ab8832247420687d7015605c200ac5d70a76215c1f3874d0af2005415141b18bc2005c06741ad83ca12540d881a50a4e04fc0bd8a1681a316fc0d680d11135063e540816482fb0cec021883b004902460218811004901de048866f00ed059615982f305ee0cfc50489bb031505862c9802c82bf0954399415d8a7214fc2fc8744812f16c404b409d80ba16641668743013a08943a0871d041a1cc439f8035806a1e4a0acc6c90da5020e15986e310ce13a44dd839f0c72020a0aac9d108b9052e00581950086072a0a4c18f1011051e22983c282872b4458b40e78e62039c39b41338af611a2096c39f0736247424880528237046c26b86e682371cb426987a88107020c009411783ca009c132814e81e316ec1038205024203c2082c54106cd00463a2878909fa067c37e869705361cdc08080570e8a00440204101874e1cec1dd87348023086400840f58e6e0dc439c4049809213ac19740f1849e03c2079c0430f450106020873881e32b5c50c40e782ca1c1a058c3bb0201001e058831b000d038e28883470541028e02383d10145036e3b583ff0ef9035e249873a812b0084011809901cd022e2ae8495098a025404540d583ca0e0a066c2a9072d02de154827f0735026e58f85de800f001c24e80b680ff1e44211879a806713a4019402592420092019c48f028e148c36884af08ca143a012c033132e13f401284e90e8a0cf4538812d07220ff44c487890536) (ReplayFast.packedGroup 6 0x564e182d280231f0404d80c10fb2010c00085b5002213fc11d81bf003a00bc0108023069e0d3400a402189fe0454075857302aa0082017c11501d61ce400887c1013603043ec84ff047600743a285d3049e14e400785230a26010c00087430f1224ac2f986ff11da13f459e401d8ac61fda008c7d5050207643e08115000e1f64004804301d6000400e802f002217e42fb823100fa1fda008c4fd002100be00e87d50002001c3ec81150136003c3e080c1004e0024291804301d61334148851102f208c42fc8018803b1f5400080070fb2045404d800f0f8203040138009006e03a400e4027836a2a2c11d401d8086045429180eb0002076427e801c804316d43de40098b66002200ec7390e8a174c39885bf00ba0074211807f0142184c3cb836f04b211f44cc401d8e72174c39885bf033e1bf439a87390ba616fc02e836f165e18c200cc7450e72017400c873d0e6a1cdc39d873f01621d0a00cc2c5002d00463c4829b0e721d142e987310b7e00440cf8a97007e1bf432b86970e7e1cdc0f983a700ce1fba00bc279098900561d783b7079e00ea003c0070fb21f0431f80c10135001e08a80eb02f6001c2ef400386520c6c28640018002000c00a840d0101005600c80038006099c00081e5002a005c2fc8405123a04541a780cd04920eac0134017802a00040f280aa802b000c133800b000217e420280ff022a06cc2b3852d0582249c3e640038002079400181a5002a005c06a8497004200bc01e8339003a179411e82390322275200ec0010006012c124801c80970f4c000403d8002079404b81a4805f014c1ea80c68043000420d83fd014601343c48043002a005c06a808503ca000c0d2849701521ce43a285d30e6e0dc40b986fb0d3e0f8c047802101ee00bc10b806300960f54044402f808602a400a8001002e0354042804d0e6e028c39d891d03060ff43a28739043a00f4017404d8002079400181a5002e125c00a80d500a6028c1e2804c807b08743a2804301520054000801701aa021453f803d01461cec0f28003034a125c02983b9077e1cdc026c06d10120ecc3e6883e807b1c143a1871701a61c52017c42306e2174c0b987010d360f841f186af0802119c23180af005e0c3c31e8620802f000c00a800103ca010c53f83d3023a007404a82490a4e05d40cd814303a9005600081e500060694246883b0dc60f4c274818e800700040f280ab00061fcc1ba804f0105000e00080031542126406a8015008613841d4884104c6091c04c813a8007000453f80150002079405580a901461d1439c821d007a1cec21180030f3e005c394403d80ca0d541f4811e802f010c3d4808501a61e9a001c01501521d1439c85d3008616ec01e8003009a005a032c49d0205000e37f88ed0df61b2c00081e5015617940018527093a047c081404d83ca092c11580d9041500f61048af2802f005400b849d0c7e0d540814017812a0002001ca9b0002079405580430bca005c00140158152010c05187390e8a174c00081e5024204fc0858107026216dc1b588e506ea24a400a80310072082402686fb0dfe144c3ec869f11da24dc31f820103fa023c1f282f90a2214e439f80f115ca03ca01cc03100861d142e980850a0e07043a1807b0dfe01cc47682948063010c08d80f30f3e135439340158002079408585b706ea04fc05580828003028c39d8735006200040198043002a03ac39c805d007a00e43a2873f0e6e0094058873c8043008c0108116807b000401880a301d6079401e806504ce17e420280cd0a5901960a88744807b03ac336403380861d0a000c0eb0062028c02180150e720004032803304c200f42fc874501521e244948013152e1cec39a87bf0ba617a44258070807b005400980a3152e03ac0218739049e099c3a280a90f1224a42e985ed0e021abc39f803d0e6a1cec038c0ed07fe113a01ec53f0e8500ce00a80eb006201c4032809f028a000401981e504c2004c045803d0b6e099448f802706860bc4146888d0135027e13180be811713ec24d801500020984009803101462a5c29c80eb00e2019401980430e7201740a2803d049e0994133891f004e1d140548789068615dc17886fd0e060a74446868b0c32179439d824105a204f201ec1e5007a082a038c3870b1500f607580bf002a0004130801300ca00c402181e50d2204b452282390a0a1f5c2db803d05ba094c2028ae080cb0004075803101461ce40f287e1092a0e1c032808b0e8a02a422b85d312f62a5c038853902fe028c00081e50fc212540758031070e0194045845712f601c400a820b0986026c02a87d706420c94532407183ca05042628887058a027c01e823901ca092c07d4065892a00041328263026d0006270800080ab253c067401f8fae1f6427240018002126c24e85b1002a028c07581e50cea026c02a807115ce019411c824b003d019602b803101462a5c0758739049e099c3a280a90c1a1cda00fc09b014603ac20e83210fa2090400a80010b62127424d8033008619d402a807100ae22341fe801300622a5c23d84cf05361ce402e81e5025a019428285c70bf20bbc3a280a90f1224a415b80b90cd21aac1d8813d02ce007c1d340b980861b0439f874302ba12ea038c09b03ca2b0c06087c10fa21074115822f0ffa082c28680bf028900060218033002a)) (q (ReplayFast.packedGroup 6 0x439984fd02e1002e005868d0e7e010c001833b00161d0c398868d0c3a000439982511486028c358871d048200d4087874080170cec006800b00061cc44b98921001e170c39f400f811a1ce400187310c3a000439985db0e7e1c74597806b0165003602e81ed07961724005805d028e023400187310086000439984e104a220a40a4821b12ce02742b282cf021e17e4449858502dd002e00187310086028c00087330e8a13f42df800d0056002c2708160801720cc005400d801613cc419400b92e6002c0be873c8017010c000874300ba000c39887450b7e1ccc2ea845f1486030c023873908461cfc39a853f08fa0dbc523400381460004399800b001a0e2402e800f00060f2c42d80110e8a061c0154011801a0e2400780470016010c0518001124201d4070400f801600341c4806e801b002c006800f00de1dca007c00d0e7e002c021806914fe0712006c00d008616ec3a2868f0e86167c2ce85910e6a002c1e5808d0e7212e402180a300021ccc1ba8147044a2944009801b0062057403a89e3063e0ff420d80b7150e01441cd829d0e7a146425286b50d921d02006c735001620ec00581ed06ea0f14006800b0086030c05180010e661d1427e85d50e861c740af853f0bd61cf438181bb02ad003600581ed097200c41ba83c50086030c000808d0e72089403a8149063e107c1fe841b016e2a1c028839b053a00cc3028043010a0004399871d09722a6c006873d0e8214640ac86dc801b165c39e87410a321b744d586f88017002c02e80430186028c0008733153a1cd439b874301ae0eec1b6800d011a1ce41ff80090a261a3c38e81cf001e037c042874112f61c1c46880ef0d561ab435381330d1623b43648357071e0e2c36e8489091601140e1400f80161cd400680c3011a1ce41ff868f0e3a000439985db0e6e0db405180d700862a7402e873f019619d438388d10d5603240f0812e801b028c06b873700161cd40218a9d00ba030c00087330e8a17542de8255127a00ac0ce86fd0e020adc34b86af131e015c00680470e7221dc1ff81f6801b08542718274801729fc112800b0e6e030c38383bf01de010c3a1871d0d1a1cfc26a80a3153a032c09c810d00260004399808d0e7203d403b80190e7a2cbc00686690cd6190c34b86c10d5e10bc02d85fd074e0c5415c8059025618d40e4400d839e030c0518a790db6093c120810f0329002e39b80010e661d142ea80a309fa010c06181390b7a1c740af87430bda2a7c383400981460004062400582960006000800381460022000c0030022010c00b80eb0146002c007829b000a005425080010e6200340ca824f0362090406b87370e761a4c40b4011802e1cd2005c0170e6a0074005801701d61ce4007829b00ba000c0028015117600043988043010a1d0c39d873707fe0eec008873e803b005c0758739001e0a6c02e8003000a005445d84a100022a5405e87310e8a09643a584310bda1fc437e80a300721a5c0f88100802f010c0f68003002a128428c8003010a1d0c00a801700021cc40c2871c802f001439f4015802e005200cc3d309d2059200bc16b0e79005639e800102b5003e02180a30e861cec302833b0002001400189210e860214398873f0e3a14640c2873c801b028c3a284fd0146003439d40058d1a1cd4051800f0ca6062420f800508c21cec02180a301d600043988a9d0e6e1ce41ff836f0b361c1a002c0010009003e021800f00021cc43a28003010a03ac12c871d004a0462007c0010e8a010c05180eb15920cec3c480170029003607580a30e720ffc00a40079312086c50740038146000c00c84fd001a04540758739000600643a285d300021cc42df80070086026c2f0800f048200740cf85e9092a14e400f401d80021cc438186190e86096430e8277039e1c7200cc037003a19142fd400d883e0064006874480330454075873908461cea001c00307fa026a00bc73b0e72036c398829b0b8a1d142e9886d0dfa1a5c08083ff10ee235a001c1150006003c04d401581d61ce400087350e7621dc08840038006000439f800591960012001c009022a03ac14d800700860174000873109721cd439b873b0e8601041dd8745014a026c2f082fb0e7a2cbc008853911b208a400140118e3a13540e785c3120606140cc86bf09462a22006c5f7003a17ea004c0431539001e021874314c2045404d800f0a46010c00387d90f8200241fe80010182009c075801100aa075c2db836b070208f427f8015014e00c454a87f7065617dc20f824f0e8602b4289873900ba13d4398821d0e7e0064140800d0e7a005c23e81df0c62189c3f486a303420f8c1f08093062225b2006c73b0e7a003439a87370e3a18741dd805f02521bc200cc0010e620454021809b07fa001c3ec87c1001200442db83810a46003c060802701d601540eb836b047a13fc00a80a70bee107c39f8031152a1fdc195824f0e8602b4289873909ea087401480170e761cf4006c5a700ba1cd439b871d0c3a0eec09481cf030a05dc0d186f10a82196435b8689090601840068615072a0a7c0a94017952a1cf402e847d002e1ae431888ff03ba1cd438e86a51381005e23e86690d461aac36b83e307c21cd439b873b0e3a187408283bb02d2044c2558285062201e200ac0eb00021ce43a285d306b2006400a80170059) (ReplayFast.packedGroup 3 0x280030e62000443b82108003002c39b80030e6200043998251000a290c06180070e8a023443b8086800f000c0058005018621dc0734005801600040018a430e62010c06180a30e6600143a284fd08be175400387370e3a1d0c43e820f039e049437f870301a21cf4476861909ae1b9405a824312be150c0b4400781220016002868d000d001639f800309720004021800b0146001c0028adf021d001e001800b000e2a54007873e800f000c003805d001a023400580030086028c0008009014e0422007c05d001a12e4007808d0016000c05180490009003600580030146)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1820730 : (runProg 6 (evenMask 217) (s1820730,get4 s1820730 0) p1820730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h32 h60 h62 h90 h100 h122 h123 h125 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u124 := (R (R (R Z4060 u26 26) u60 60) u90 90)
  have u126 := (R (R (R Z4061 u26 26) u62 62) u90 90)
  have good : Claims4 f s1820730 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1365,Z2331,(R u32 Z3273 32)⟩,⟨Z565,Z1640,(R u57 Z2496 57),Z3670⟩,⟨(R u1 Z806 1),(R Z1875 u5 5),Z2733,Z3885⟩,⟨(R Z1054 u69 69),(R u121 Z2106 121),Z2888,Z4126⟩⟩,⟨⟨(R u71 Z311 71),Z1440,Z2383,Z3372⟩,⟨Z619,Z1710,Z2541,Z3735⟩,⟨Z898,(R u70 Z1946 70),(R u126 Z2781 126),Z4037⟩,⟨(R u7 Z1116 7),Z2170,(R u57 Z2922 57),Z4148⟩⟩,⟨⟨(R u65 Z412 65),Z1481,Z2413,Z3508⟩,⟨(R u70 Z668 70),(R u100 Z1773 100),Z2632,Z3787⟩,⟨Z942,(R u71 Z1993 71),Z2813,(R (R Z4058 u26 26) u90 90)⟩,⟨Z1158,Z2236,(R u57 Z3013 57),Z1158⟩⟩,⟨⟨Z493,Z1549,Z2450,Z3602⟩,⟨(R u71 Z730 71),(R u100 Z1835 100),(R u124 (R u100 Z2681 100) 124),Z3833⟩,⟨Z1002,Z2045,Z2845,Z4082⟩,⟨(R u57 Z1234 57),Z2297,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1373 u123 123),Z2356,Z3318⟩,⟨Z576,(R u65 Z1670 65),(R u57 Z2505 57),Z3708⟩,⟨(R u65 Z832 65),Z1895,(R Z2747 u125 125),Z4017⟩,⟨(R u6 Z1077 6),Z2117,(R Z2907 u128 128),Z4132⟩⟩,⟨⟨Z368,Z1456,Z2388,Z3380⟩,⟨(R Z628 u69 69),(R u100 Z1721 100),Z2564,Z3759⟩,⟨Z907,(R u70 Z1951 70),(R u126 Z2790 126),Z4042⟩,⟨(R u7 Z1130 7),Z2194,(R u57 Z2926 57),Z4154⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R u126 Z1516 126),Z2419,Z3517⟩,⟨(R u70 Z676 70),(R u100 Z1778 100),(R Z2644 u123 123),Z3801⟩,⟨Z951,(R u71 Z2000 71),Z2818,Z4066⟩,⟨(R u32 Z1174 32),(R u124 Z2255 124),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R u32 Z1174 32)⟩⟩,⟨⟨Z510,Z1575,Z2460,Z3616⟩,⟨(R u32 Z751 32),(R u100 Z1843 100),(R u124 (R u100 Z2687 100) 124),Z3840⟩,⟨Z1022,(R Z2061 u72 72),Z2850,Z4089⟩,⟨(R u121 Z1258 121),Z2307,Z3232,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u32 Z1381 32),(R u126 Z2365 126),Z3327⟩,⟨Z590,(R u65 Z1679 65),(R u121 Z2522 121),Z3715⟩,⟨Z849,(R u6 Z1912 6),(R Z2752 u125 125),Z4023⟩,⟨(R u70 Z1093 70),Z2143,(R u57 Z2914 57),Z4136⟩⟩,⟨⟨(R u1 Z385 1),Z1465,Z2394,Z3386⟩,⟨(R u6 Z638 6),(R u100 Z1731 100),(R Z2589 u122 122),Z3763⟩,⟨Z926,(R u7 Z1971 7),(R u126 Z2794 126),(R (R Z4048 u26 26) u90 90)⟩,⟨(R u71 Z1144 71),(R Z2219 u123 123),(R u121 Z2942 121),Z4164⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R u32 Z1535 32),Z2424,Z3543⟩,⟨(R u7 Z691 7),Z1789,Z2648,Z3823⟩,⟨Z958,Z2005,Z2836,Z4070⟩,⟨Z1196,(R u124 Z2261 124),(R u57 Z3116 57),Z1196⟩⟩,⟨⟨(R Z522 u67 67),(R Z1581 u96 96),(R Z2482 u128 128),Z3632⟩,⟨Z772,(R u100 Z1848 100),(R u124 Z2691 124),Z3866⟩,⟨Z1035,(R u57 Z2076 57),Z2856,Z4116⟩,⟨Z1336,Z2317,Z3236,Z1336⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u124 Z1421 124),(R u126 Z2372 126),Z3339⟩,⟨(R Z601 u5 5),(R u65 Z1685 65),(R u121 Z2529 121),Z3721⟩,⟨Z884,(R u70 Z1938 70),Z2759,Z4028⟩,⟨(R u70 Z1103 70),(R Z2166 u122 122),(R u57 Z2918 57),Z4142⟩⟩,⟨⟨(R u65 Z405 65),(R Z1477 u125 125),Z2409,Z3437⟩,⟨(R u6 Z650 6),Z1760,Z2594,Z3778⟩,⟨Z933,(R u7 Z1977 7),Z2806,(R (R Z4054 u26 26) u90 90)⟩,⟨(R u71 Z1152 71),Z2223,(R u57 Z2954 57),(R u71 Z1152 71)⟩⟩,⟨⟨Z478,(R u32 Z1541 32),Z2430,Z3577⟩,⟨(R u71 Z723 71),(R u100 Z1830 100),(R u124 Z2675 124),Z3829⟩,⟨Z985,(R (R Z2034 u8 8) u36 36),Z2840,Z4076⟩,⟨Z1216,(R u100 Z2267 100),(R u57 Z3123 57),Z1216⟩⟩,⟨⟨Z552,(R u32 Z1610 32),(R Z2487 u128 128),Z3651⟩,⟨(R (R Z790 u72 72) u96 96),Z1852,Z2722,Z3881⟩,⟨Z1045,(R u121 Z2098 121),Z2881,Z4122⟩,⟨Z1347,(R Z2327 u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128),Z1347⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1370 u123 123),Z2333,(R u32 Z3274 32)⟩,⟨Z567,(R u1 Z1644 1),(R u57 Z2497 57),Z3689⟩,⟨(R u65 Z821 65),Z1883,Z2738,Z3886⟩,⟨Z1057,(R u121 Z2107 121),Z2889,Z4127⟩⟩,⟨⟨(R u71 Z312 71),Z1445,Z2385,Z3373⟩,⟨Z622,(R (R Z1715 u2 2) u36 36),Z2560,Z3737⟩,⟨Z902,(R u70 Z1947 70),(R u126 Z2784 126),Z4038⟩,⟨(R u7 Z1120 7),Z2188,(R u57 Z2923 57),Z4149⟩⟩,⟨⟨Z417,(R u32 Z1483 32),Z2414,Z3510⟩,⟨(R u70 Z670 70),(R u100 Z1774 100),Z2639,Z3789⟩,⟨(R Z945 u67 67),(R u71 Z1994 71),Z2814,(R (R Z4059 u26 26) u90 90)⟩,⟨Z1164,(R u100 Z2251 100),(R u57 Z3014 57),Z1164⟩⟩,⟨⟨Z503,Z1571,Z2456,Z3613⟩,⟨(R u71 Z732 71),(R u100 Z1836 100),(R u124 Z2682 124),Z3835⟩,⟨Z1004,(R u100 Z2048 100),Z2846,Z4084⟩,⟨(R u57 Z1235 57),Z2299,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨Z141,(R Z1374 u123 123),(R u126 Z2358 126),Z3319⟩,⟨Z577,(R u65 Z1673 65),(R u57 Z2506 57),Z3710⟩,⟨(R u65 Z834 65),(R Z1900 u69 69),(R Z2748 u125 125),Z4018⟩,⟨Z1079,Z2138,(R Z2909 u128 128),Z4133⟩⟩,⟨⟨(R u1 Z370 1),Z1457,Z2389,Z3382⟩,⟨(R Z631 u69 69),(R u100 Z1722 100),Z2565,Z3760⟩,⟨Z911,Z1958,Z2791,Z4043⟩,⟨Z1132,Z2209,(R u57 Z2927 57),Z4157⟩⟩,⟨⟨Z451,(R u126 Z1517 126),Z2420,Z3519⟩,⟨(R u70 Z677 70),(R u100 Z1780 100),(R Z2645 u123 123),Z3803⟩,⟨Z952,(R u71 Z2002 71),Z2823,Z4067⟩,⟨Z1176,(R u124 (R u100 Z2257 100) 124),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z1176⟩⟩,⟨⟨Z512,Z1576,Z2463,Z3618⟩,⟨Z752,(R u100 Z1844 100),(R u124 Z2688 124),Z3841⟩,⟨(R Z1025 u5 5),Z2064,Z2853,Z4113⟩,⟨(R u121 Z1260 121),Z2309,Z3233,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u32 Z1392 32),(R u126 Z2367 126),Z3331⟩,⟨Z593,(R u65 Z1681 65),(R u121 Z2523 121),Z3716⟩,⟨Z858,(R u6 Z1915 6),Z2753,Z4024⟩,⟨(R u70 Z1097 70),Z2147,(R u57 Z2915 57),Z4139⟩⟩,⟨⟨(R u65 Z399 65),Z1466,Z2395,Z3412⟩,⟨(R u6 Z644 6),(R u100 Z1733 100),(R Z2591 u122 122),Z3764⟩,⟨Z928,(R u7 Z1973 7),(R u126 Z2796 126),(R (R Z4049 u26 26) u90 90)⟩,⟨(R u71 Z1146 71),(R Z2220 u123 123),(R u121 Z2943 121),(R u71 Z1146 71)⟩⟩,⟨⟨(R (R Z472 u66 66) u90 90),(R u32 Z1536 32),Z2425,Z3572⟩,⟨(R u7 Z700 7),(R Z1798 u67 67),Z2651,Z3826⟩,⟨Z973,Z2011,Z2837,Z4071⟩,⟨(R (R Z1210 u72 72) u96 96),(R u124 (R u100 Z2263 100) 124),(R u57 Z3117 57),(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨(R Z526 u67 67),(R Z1584 u96 96),(R Z2484 u128 128),Z3641⟩,⟨Z778,(R u100 Z1849 100),(R u124 (R u100 Z2693 100) 124),Z3868⟩,⟨Z1037,(R u57 Z2083 57),Z2857,Z4117⟩,⟨Z1344,(R Z2323 u125 125),Z3237,Z1344⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z1422 u90 90) u96 96),(R u126 Z2374 126),Z3341⟩,⟨Z612,Z1687,(R u121 Z2531 121),Z3722⟩,⟨(R (R Z892 u66 66) u90 90),(R u70 Z1940 70),Z2760,Z4031⟩,⟨Z1105,(R Z2167 u122 122),(R u57 Z2919 57),Z4143⟩⟩,⟨⟨(R u65 Z408 65),(R Z1478 u125 125),Z2410,Z3439⟩,⟨(R u6 Z653 6),Z1763,Z2615,Z3780⟩,⟨Z935,(R u7 Z1978 7),Z2807,(R (R Z4055 u26 26) u90 90)⟩,⟨(R u71 Z1153 71),Z2224,(R u57 Z3010 57),(R u71 Z1153 71)⟩⟩,⟨⟨Z481,(R u32 Z1543 32),Z2431,Z3578⟩,⟨(R u71 Z726 71),(R u100 Z1831 100),(R u100 Z2676 100),Z3830⟩,⟨Z988,(R u100 Z2038 100),Z2841,Z4079⟩,⟨(R u57 Z1229 57),(R u124 Z2268 124),(R u57 Z3124 57),(R u57 Z1229 57)⟩⟩,⟨⟨Z553,(R u32 Z1611 32),Z2488,Z3663⟩,⟨(R (R Z791 u72 72) u96 96),Z1860,Z2727,Z3882⟩,⟨Z1048,(R u121 Z2100 121),Z2883,Z4123⟩,⟨Z1350,(R Z2328 u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128),Z1350⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1371 u123 123),Z2340,(R u32 Z3284 32)⟩,⟨Z570,(R u1 Z1647 1),(R u57 Z2499 57),Z3691⟩,⟨(R u65 Z824 65),Z1886,Z2739,Z4015⟩,⟨(R u6 Z1060 6),(R u121 Z2109 121),Z2897,Z4128⟩⟩,⟨⟨(R u71 Z313 71),Z1450,Z2386,Z3375⟩,⟨Z625,(R (R Z1716 u2 2) u36 36),Z2562,Z3739⟩,⟨Z903,(R u70 Z1949 70),(R u126 Z2787 126),Z4040⟩,⟨(R u7 Z1126 7),Z2191,(R u57 Z2924 57),Z4152⟩⟩,⟨⟨Z425,(R u32 Z1484 32),Z2416,Z3512⟩,⟨(R u70 Z673 70),(R u100 Z1775 100),(R Z2641 u123 123),Z3791⟩,⟨(R Z947 u67 67),(R u71 Z1997 71),Z2815,(R (R Z4062 u26 26) u90 90)⟩,⟨(R u32 Z1168 32),(R u124 Z2252 124),(R u57 Z3015 57),(R u32 Z1168 32)⟩⟩,⟨⟨Z504,Z1572,Z2457,Z3614⟩,⟨Z735,(R u100 Z1837 100),(R u100 Z2683 100),Z3837⟩,⟨Z1013,(R u100 Z2049 100),Z2847,Z4085⟩,⟨(R u121 Z1255 121),Z2302,(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z1375,(R u126 Z2361 126),Z3320⟩,⟨Z578,(R u65 Z1675 65),(R u121 Z2516 121),Z3712⟩,⟨(R u65 Z837 65),(R Z1901 u69 69),(R Z2750 u125 125),Z4021⟩,⟨(R u70 Z1089 70),Z2139,(R Z2910 u128 128),Z4134⟩⟩,⟨⟨(R u1 Z373 1),Z1460,Z2392,Z3384⟩,⟨Z633,Z1727,Z2567,Z3761⟩,⟨Z913,(R u7 Z1962 7),Z2792,Z4044⟩,⟨(R u71 Z1139 71),Z2214,(R u57 Z2928 57),Z4158⟩⟩,⟨⟨Z454,(R (R Z1528 u90 90) u96 96),Z2421,Z3521⟩,⟨(R u70 Z679 70),Z1784,(R Z2646 u123 123),Z3805⟩,⟨Z953,(R u71 Z2003 71),Z2833,Z4068⟩,⟨(R u32 Z1178 32),(R u100 Z2258 100),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u32 Z1178 32)⟩⟩,⟨⟨Z516,Z1578,Z2466,Z3619⟩,⟨(R u32 Z755 32),(R u100 Z1846 100),(R u100 Z2689 100),Z3854⟩,⟨Z1032,(R u57 Z2067 57),Z2854,Z4114⟩,⟨(R u121 Z1261 121),Z2311,Z3234,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u124 Z1410 124),(R u126 Z2369 126),Z3335⟩,⟨Z596,(R u65 Z1682 65),(R u121 Z2525 121),Z3718⟩,⟨Z875,(R u6 Z1920 6),Z2754,Z4025⟩,⟨(R u70 Z1100 70),Z2161,(R u57 Z2916 57),Z4140⟩⟩,⟨⟨(R u65 Z402 65),Z1471,Z2398,Z3420⟩,⟨(R u6 Z647 6),(R Z1744 u66 66),(R Z2592 u122 122),Z3775⟩,⟨Z929,(R u7 Z1974 7),(R u126 Z2797 126),(R (R Z4052 u26 26) u90 90)⟩,⟨(R u71 Z1148 71),(R Z2221 u123 123),(R u121 Z2944 121),(R u71 Z1148 71)⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),(R u32 Z1538 32),Z2427,Z3574⟩,⟨(R u71 Z720 71),(R u100 Z1827 100),Z2654,Z3827⟩,⟨Z976,Z2019,Z2838,Z4072⟩,⟨(R (R Z1214 u72 72) u96 96),(R u124 Z2265 124),(R u57 Z3118 57),(R (R Z1214 u72 72) u96 96)⟩⟩,⟨⟨Z528,(R Z1585 u96 96),(R Z2485 u128 128),Z3642⟩,⟨(R (R Z786 u72 72) u96 96),(R u100 Z1850 100),Z2700,Z3875⟩,⟨Z1039,(R u121 Z2093 121),Z2859,Z4118⟩,⟨Z1345,(R Z2325 u125 125),Z3257,Z1345⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1428,Z2377,Z3351⟩,⟨Z616,Z1693,(R u121 Z2532 121),Z3724⟩,⟨(R (R Z895 u66 66) u90 90),(R u70 Z1941 70),Z2765,(R (R Z4032 u26 26) u90 90)⟩,⟨Z1110,(R Z2168 u122 122),(R u57 Z2920 57),Z4146⟩⟩,⟨⟨(R u65 Z409 65),(R Z1479 u125 125),Z2411,Z3441⟩,⟨(R u70 Z664 70),(R (R Z1768 u3 3) u36 36),Z2616,Z3784⟩,⟨Z937,(R u71 Z1988 71),Z2808,(R (R Z4056 u26 26) u90 90)⟩,⟨(R u71 Z1155 71),Z2227,(R u57 Z3011 57),(R u71 Z1155 71)⟩⟩,⟨⟨Z484,(R u32 Z1544 32),Z2432,Z3579⟩,⟨(R u71 Z727 71),(R u100 Z1833 100),(R u124 Z2678 124),Z3831⟩,⟨Z994,(R u100 Z2042 100),Z2843,Z4080⟩,⟨(R u57 Z1231 57),(R u124 (R u100 Z2269 100) 124),(R u126 Z3204 126),(R u57 Z1231 57)⟩⟩,⟨⟨Z559,(R u32 Z1612 32),(R u57 Z2490 57),Z3665⟩,⟨Z792,Z1866,Z2729,Z3883⟩,⟨(R Z1051 u69 69),(R u121 Z2102 121),Z2884,Z4124⟩,⟨Z1353,Z2329,(R (R Z3263 u123 123) u125 125),Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1372 u123 123),Z2342,Z3317⟩,⟨Z575,(R u1 Z1653 1),(R u57 Z2503 57),Z3707⟩,⟨(R u65 Z830 65),Z1889,Z2745,(R (R Z4016 u26 26) u90 90)⟩,⟨(R u6 Z1073 6),Z2112,(R Z2906 u128 128),Z4131⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1451,Z2387,Z3376⟩,⟨(R Z627 u69 69),(R u100 Z1720 100),Z2563,Z3758⟩,⟨Z905,(R u70 Z1950 70),(R u126 Z2788 126),Z4041⟩,⟨(R u7 Z1129 7),Z2193,(R u57 Z2925 57),Z4153⟩⟩,⟨⟨Z434,(R (R Z1506 u26 26) u62 62),Z2418,Z3515⟩,⟨(R u70 Z674 70),(R u100 Z1777 100),(R Z2642 u123 123),Z3792⟩,⟨(R Z950 u67 67),(R u71 Z1999 71),Z2817,Z4063⟩,⟨(R u32 Z1172 32),(R u100 Z2254 100),(R u124 Z3098 124),(R u32 Z1172 32)⟩⟩,⟨⟨Z507,Z1573,Z2458,Z3615⟩,⟨(R u32 Z749 32),(R u100 Z1842 100),(R u124 Z2684 124),Z3839⟩,⟨Z1019,(R u100 Z2054 100),Z2849,Z4086⟩,⟨(R u121 Z1257 121),Z2304,Z3211,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u32 Z1380 32),(R u126 Z2363 126),Z3321⟩,⟨Z580,(R u65 Z1676 65),(R u121 Z2519 121),Z3713⟩,⟨Z840,(R u6 Z1909 6),(R Z2751 u125 125),Z4022⟩,⟨(R u70 Z1091 70),Z2140,(R Z2911 u128 128),Z4135⟩⟩,⟨⟨(R u1 Z379 1),Z1462,Z2393,Z3385⟩,⟨(R u6 Z635 6),(R u100 Z1730 100),(R Z2588 u122 122),Z3762⟩,⟨Z916,(R u7 Z1965 7),(R u126 Z2793 126),Z4047⟩,⟨(R u71 Z1142 71),(R Z2217 u123 123),(R u57 Z2929 57),Z4161⟩⟩,⟨⟨Z460,Z1534,Z2422,Z3531⟩,⟨Z686,Z1786,Z2647,Z3806⟩,⟨Z954,(R u71 Z2004 71),Z2834,Z4069⟩,⟨(R u32 Z1181 32),(R u124 Z2259 124),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u32 Z1181 32)⟩⟩,⟨⟨(R Z521 u67 67),Z1579,Z2472,Z3620⟩,⟨(R u32 Z758 32),(R u100 Z1847 100),(R u124 (R u100 Z2690 100) 124),Z3861⟩,⟨Z1034,(R u57 Z2070 57),Z2855,Z4115⟩,⟨(R Z1263 u90 90),Z2315,Z3235,(R Z1263 u90 90)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u124 Z1411 124),(R u126 Z2371 126),Z3337⟩,⟨Z599,(R u65 Z1684 65),(R u121 Z2528 121),Z3719⟩,⟨Z878,(R u70 Z1935 70),Z2756,Z4027⟩,⟨(R u70 Z1102 70),(R Z2164 u122 122),(R u57 Z2917 57),Z4141⟩⟩,⟨⟨(R u65 Z403 65),(R Z1476 u125 125),Z2399,Z3434⟩,⟨(R u6 Z648 6),Z1746,(R Z2593 u122 122),Z3776⟩,⟨Z931,(R u7 Z1976 7),Z2802,(R (R Z4053 u26 26) u90 90)⟩,⟨(R u71 Z1150 71),(R Z2222 u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 Z1150 71)⟩⟩,⟨⟨Z474,(R u32 Z1540 32),Z2429,Z3575⟩,⟨(R u71 Z721 71),(R u100 Z1829 100),Z2660,Z3828⟩,⟨Z980,Z2025,Z2839,Z4073⟩,⟨(R (R Z1215 u72 72) u96 96),(R u124 (R u100 Z2266 100) 124),(R u57 Z3122 57),(R (R Z1215 u72 72) u96 96)⟩⟩,⟨⟨Z550,(R u32 Z1609 32),(R Z2486 u128 128),Z3644⟩,⟨(R (R Z789 u72 72) u96 96),(R u100 Z1851 100),Z2721,Z3880⟩,⟨Z1041,(R u121 Z2096 121),Z2880,Z4119⟩,⟨Z1346,(R Z2326 u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128),Z1346⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1434,Z2382,Z3353⟩,⟨Z618,Z1701,Z2537,Z3733⟩,⟨(R (R Z897 u66 66) u90 90),(R u70 Z1944 70),Z2766,Z4034⟩,⟨(R u7 Z1113 7),(R Z2169 u122 122),(R u57 Z2921 57),Z4147⟩⟩,⟨⟨(R u65 Z411 65),(R Z1480 u125 125),Z2412,Z3446⟩,⟨(R u70 Z667 70),(R (R Z1769 u3 3) u36 36),Z2626,Z3786⟩,⟨Z939,(R u71 Z1991 71),Z2811,(R (R Z4057 u26 26) u90 90)⟩,⟨(R u71 Z1156 71),Z2230,(R u57 Z3012 57),(R u71 Z1156 71)⟩⟩,⟨⟨Z490,Z1547,Z2433,Z3591⟩,⟨(R u71 Z729 71),(R u100 Z1834 100),(R u100 Z2679 100),Z3832⟩,⟨Z1000,(R u100 Z2043 100),Z2844,Z4081⟩,⟨(R u57 Z1232 57),Z2291,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R u57 Z1232 57)⟩⟩,⟨⟨Z561,(R u32 Z1613 32),(R u57 Z2493 57),Z3666⟩,⟨(R u1 Z795 1),Z1869,Z2730,Z3884⟩,⟨(R Z1053 u69 69),(R u121 Z2104 121),Z2885,Z4125⟩,⟨Z1356,Z2330,Z3272,Z1356⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1820730 ok1820730)
