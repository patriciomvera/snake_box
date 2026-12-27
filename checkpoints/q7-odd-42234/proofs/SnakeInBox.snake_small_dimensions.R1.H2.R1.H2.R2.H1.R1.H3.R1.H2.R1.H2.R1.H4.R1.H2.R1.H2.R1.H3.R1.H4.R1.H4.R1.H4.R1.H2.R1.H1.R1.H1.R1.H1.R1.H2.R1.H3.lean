import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2436973 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1157563658807279808) (lf 155655) (lf 155655)) (node (lf 56628540137507) (lf 16912449553) (lf 56628540137507) (lf 56628540137507)) (lf 35738221944865) (lf 123710025195727)) (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (lf 58829979639883) (lf 1892455)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 34638441930775) (lf 138553766936676) (lf 34638441930775) (lf 34638441930775)) (lf 1008921229322190992) (lf 139104127639781)) (node (node (lf 4228112411) (lf 17046741118) (lf 4228112411) (lf 4228112411)) (lf 35738221977629) (lf 52233044189211) (lf 679987))) (node (node (node (lf 73733) (lf 3293449) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 128653061865496) (lf 1384489) (lf 1384489)) (lf 9445602264933595545776) (lf 9371950412022486253726)) (node (node (lf 5570207763) (lf 3162431) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (lf 7315497035) (lf 843817)) (node (node (lf 7969822190145161560200) (lf 3506547) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655833) (lf 51133264076821) (lf 1957999)) (node (node (lf 53330676293661) (lf 14228185172) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 68725718605909) (lf 8523833435))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827026554915) (lf 131952670539816) (lf 58827026554915) (lf 58827026554915)) (lf 55531042054213) (lf 141302345490641)) (node (node (lf 86321931657363) (lf 3424585) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833321) (lf 119860995244116) (lf 132503030833321) (lf 132503030833321)) (lf 15906611405) (lf 59930565173291)) (node (node (lf 120409073868947) (lf 3441023) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703145) (lf 12617996333166656897094) (lf 132507192058031)) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (lf 69823350956063) (lf 139103053766869) (lf 1153060608667254972))) (node (node (node (lf 1679517) (lf 3506467) (lf 1679517) (lf 1679517)) (node (lf 1053944579064422562) (lf 139650057355316) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217785703672605851654) (lf 6913024035)) (node (node (lf 47832447049751) (lf 3408215) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834773) (lf 123159932829786) (lf 33538661834773) (lf 33538661834773)) (lf 16040730831) (lf 1941613)) (node (node (lf 10537361557) (lf 14227767301) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 53332287332425) (lf 132507192107217)) (node (node (lf 55528894308389) (lf 14227767313) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 53332690034775) (lf 140203773386943)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 92369177608216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 141300197744829) (lf 140202833862871)) (node (node (lf 139273) (lf 3506485) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 7449927719)) (node (node (lf 48930482233367) (lf 3391851) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437233557518980268054) (lf 138553901154406) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5704933443) (lf 139104127639725)) (node (node (lf 10805829787) (lf 11274616839) (lf 10805829787) (lf 10805829787)) (lf 95507501207548606221221916) (lf 104576584816600607743361050) (lf 2089143))) (node (node (node (lf 1122437) (lf 3260685) (lf 1122437) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 98967321215016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602263833815416992) (lf 53332690018337)) (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 139650862661696) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 7584129065)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (lf 31339638497305) (lf 12544200349672429617172) (lf 69826438324327)) (node (node (lf 106113677910173) (lf 14630838362) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971869) (lf 68725987057749) (lf 8255135803))) (node (node (node (lf 756683911430455428) (lf 3227927) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082665643) (lf 102266661453876) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 9445746397716005191888)) (node (node (lf 117108525670547) (lf 3457357) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855234388183685070992) (lf 128657088397396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436465223) (lf 109412288176133265261609002)) (node (node (lf 981886983818403986) (lf 1187973) (lf 981886983818403986) (lf 981886983818403986)) (lf 864792845495992488) (lf 14967054551) (lf 131407411994831)) (node (node (lf 6644097059) (lf 11274616849) (lf 6644097059) (lf 6644097059)) (lf 69823216705583) (lf 123709890928845) (lf 1720444884832075870))) (node (node (node (lf 385041) (lf 3309861) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 116560447045686) (lf 7315234859) (lf 7315234859)) (lf 963883583311200390) (lf 1876069)) (node (node (lf 100615582834835) (lf 3359067) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464596172608782372) (lf 131956025983066) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972615) (lf 59930565189709)) (node (node (lf 12684894365) (lf 14630821978) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 6510288969) (lf 141303419347121)) (node (node (lf 125905424130211) (lf 14630469649) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866551) (lf 69825498701911) (lf 141304359002305)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 105563317338136) (lf 100617059377319) (lf 100617059377319)) (lf 106115691323553) (lf 122610245099727)) (node (node (lf 1187977) (lf 3424567) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 138550948364346) (lf 4228243499) (lf 4228243499)) (lf 129207314784459) (lf 130857387475110)) (node (node (lf 101715631349909) (lf 3342701) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515577) (lf 139653681234026) (lf 1515577) (lf 1515577)) (lf 5839151123) (lf 139104396091597)) (node (node (lf 12819095707) (lf 12214255623) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 122060556427466) (lf 139653413519542))) (node (node (node (lf 73735) (lf 3211535) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 11274879016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 12986944728738600517664)) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 15033172040) (lf 62126769446953) (lf 62126769446953)) (lf 13758980293) (lf 925769)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (lf 4362543129) (lf 121510330671253) (lf 69826438291503)) (node (node (lf 106113677893785) (lf 15301927012) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401632412) (lf 68725718556749) (lf 1711436586065559612))) (node (node (node (lf 368669) (lf 3162395) (lf 368669) (lf 368669)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (lf 954875284410613892) (lf 9445746397715736690848)) (node (node (lf 117110136316053) (lf 3342673) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (lf 7449731147) (lf 131407546245291)) (node (node (lf 6241361947) (lf 12080685108) (lf 6241361947) (lf 6241361947)) (lf 1531963) (lf 48934106603593) (lf 140203773452495)) (node (node (lf 11476967587) (lf 12214255633) (lf 11476967587) (lf 11476967587)) (lf 96111964126363120197550110) (lf 139103322218653) (lf 14093884496544365527102))) (node (node (node (lf 647199) (lf 3457321) (lf 647199) (lf 647199)) (node (lf 7315365933) (lf 125356540198966) (lf 7315365933) (lf 7315365933)) (lf 4899528773) (lf 59930162520101)) (node (node (lf 118209782161559) (lf 3277149) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 126458870415456) (lf 103916265447573) (lf 103916265447573)) (lf 53331750412365) (lf 68727060930605)) (node (node (lf 14832607389) (lf 15301910628) (lf 14832607389) (lf 14832607389)) (lf 35738222026805) (lf 119311441764505) (lf 9445818464107209818288)) (node (node (lf 125905692598437) (lf 15301640209) (lf 125905692598437) (lf 125905692598437)) (lf 7084410014100092207262) (lf 52232909938767) (lf 141304224686305)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 119856968712216) (lf 127005875298467) (lf 127005875298467)) (lf 141300197728433) (lf 140202699612319)) (node (node (lf 1204243) (lf 3391803) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 117660629778496) (lf 7449600047) (lf 7449600047)) (lf 129207314768067) (lf 925799)) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558569) (lf 1744981) (lf 8855504637150434525356)) (node (node (lf 14966841503) (lf 12886007872) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 122060489179290) (lf 8389615723))) (node (node (node (lf 1122439) (lf 3326223) (lf 1122439) (lf 1122439)) (node (lf 828759099802173576) (lf 123156577386536) (lf 828759099802173576) (lf 828759099802173576)) (lf 111063963566275) (lf 123710025212121)) (node (node (lf 46732801155093) (lf 3162439) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 16107044936) (lf 106114751783081) (lf 106114751783081)) (lf 14832771277) (lf 1925227)) (node (node (lf 120409073885339) (lf 3539325) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 120960574849172) (lf 132507192090831)) (node (node (lf 7084274890716363292816) (lf 15704580202) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244535) (lf 123709890977997) (lf 141304224522429))) (node (node (node (lf 1286289) (lf 3178785) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (lf 47833655337027) (lf 6778806339)) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840787) (lf 128657222615126) (lf 3959840787) (lf 3959840787)) (lf 100949364644900102929465414) (lf 130857723322538)) (node (node (lf 4093878293) (lf 12885426181) (lf 4093878293) (lf 4093878293)) (lf 94905178115550791936065562) (lf 6510288983) (lf 9372022478413690945710)) (node (node (lf 29139809902627) (lf 12885426193) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117051) (lf 9298167940976811278492) (lf 141304358756543))) (node (node (node (lf 1695889) (lf 3260715) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 138550679928886) (lf 15906218155) (lf 15906218155)) (lf 99135164195684672269221896) (lf 15839568036)) (node (node (lf 6715326495144419672198) (lf 3375457) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101167217803412) (lf 139653010145376) (lf 101167217803412) (lf 101167217803412)) (lf 101553901283135817486237712) (lf 132507057873125)) (node (node (lf 2214846487) (lf 15704563818) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 119311374647448) (lf 1007699)) (node (node (lf 8412490009117514285188) (lf 15704342545) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1581121) (lf 69825364418639) (lf 1157564759124345056))))) (node (node (node (node (node (lf 286727) (lf 3162371) (lf 286727) (lf 286727)) (node (lf 56628540203047) (lf 16912621692) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779568176) (lf 140202833862875)) (node (node (lf 1695903) (lf 3391797) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 117660227125306) (lf 15906218149) (lf 15906218149)) (lf 12175256455500821782594) (lf 6913024071)) (node (node (lf 18143619768341) (lf 3309923) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680279) (lf 139653278580836) (lf 34638307680279) (lf 34638307680279)) (lf 1080978823360118928) (lf 130307900350669)) (node (node (lf 6375596059) (lf 139271) (lf 6375596059) (lf 6375596059)) (lf 68723839311925) (lf 51133398278171) (lf 1666398938913718322))) (node (node (node (lf 172037) (lf 3178765) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 131951596797976) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595545760) (lf 1843297)) (node (node (lf 1812127763) (lf 3309887) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 128655746220096) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 6912811049)) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (lf 35737953542185) (lf 12544200349672429731908) (lf 69826572574827)) (node (node (lf 53330676293657) (lf 14362001415) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 68725718605901) (lf 8523833403))) (node (node (node (lf 79790579942186610048679940) (lf 3293461) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (lf 97926681079912863791333380) (lf 141302345474265)) (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607917) (lf 123159530176596) (lf 132504104607917) (lf 132504104607917)) (lf 8707854109071898132676) (lf 61030076801067)) (node (node (lf 837756402579759250) (lf 3506559) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703129) (lf 12617996333166656897046) (lf 140203907735759)) (node (node (lf 2885984291) (lf 17046757502) (lf 2885984291) (lf 2885984291)) (lf 34638576148527) (lf 121510733455517) (lf 139104060407996))) (node (node (node (lf 1679533) (lf 3178789) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 98531217821732469624815622) (lf 7181459523)) (node (node (lf 84022336846697872777953286) (lf 3424599) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (lf 13893198023) (lf 62129722712165)) (node (node (lf 12684861595) (lf 14228168788) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 6510288981) (lf 132507192107185)) (node (node (lf 55528894341157) (lf 14228267092) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 69825498701915) (lf 1153061708313116862)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 98966247473176) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389105) (lf 123710025162911)) (node (node (lf 270353) (lf 3522869) (lf 270353) (lf 270353)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 61029808365607)) (node (node (lf 48930482233365) (lf 3441003) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437260579116744491030) (lf 139653412798566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5704933395) (lf 139104396091621)) (node (node (lf 12819112095) (lf 11275395112) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 122610379350219) (lf 1892567))) (node (node (node (lf 1220741) (lf 3293453) (lf 1220741) (lf 1220741)) (node (lf 92919941079177) (lf 100066832859176) (lf 92919941079177) (lf 92919941079177)) (lf 4765294659) (lf 53332555800657)) (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 14227767368) (lf 16040452263) (lf 16040452263)) (lf 7315628109) (lf 827465)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639465) (lf 121510599237829) (lf 69826438324303)) (node (node (lf 106113677910169) (lf 15033171975) (lf 106113677910169) (lf 106113677910169)) (lf 7084401006900703232156) (lf 53332555767837) (lf 2072701))) (node (node (node (lf 237585) (lf 3277079) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 105565196386356) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 8302034753247350751392)) (node (node (lf 117110136283283) (lf 3490127) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320592) (lf 131955623329876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6376005711) (lf 109412288167125515646877738)) (node (node (lf 1286173) (lf 10201636888) (lf 1286173) (lf 1286173)) (lf 864792845495992472) (lf 999917878962077846) (lf 131407411994799)) (node (node (lf 6644129827) (lf 11275477032) (lf 6644129827) (lf 6644129827)) (lf 69823216705567) (lf 139103322218709) (lf 1720444884832075838))) (node (node (node (lf 647185) (lf 3162407) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 117659958689846) (lf 3288703013) (lf 3288703013)) (lf 1035941177349128326) (lf 7315693667)) (node (node (lf 118207768879251) (lf 3391835) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464596172608782356) (lf 138553095848026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714439) (lf 68726792478797)) (node (node (lf 14832378013) (lf 15033171973) (lf 14832378013) (lf 14832378013)) (lf 103366643761306) (lf 6510288921) (lf 1153054011731837136)) (node (node (lf 125905692565667) (lf 14630920282) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 53332690001951) (lf 141304358904033)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 10201137176) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744801) (lf 140202699612375)) (node (node (lf 1319057) (lf 3506487) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 139650460008506) (lf 7449468971) (lf 7449468971)) (lf 120410416439491) (lf 843877)) (node (node (lf 119307817394325) (lf 3285391) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953558581) (lf 138554572243056) (lf 35737953558581) (lf 35737953558581)) (lf 6107586627) (lf 139104396091565)) (node (node (lf 14966579355) (lf 12214919222) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 122060556427418) (lf 729145))) (node (node (node (lf 188423) (lf 3244303) (lf 188423) (lf 188423)) (node (lf 828759099802173604) (lf 116559507521576) (lf 828759099802173604) (lf 828759099802173604)) (lf 13356277955) (lf 12986944728738600452128)) (node (node (lf 29138736029715) (lf 3195205) (lf 29138736029715) (lf 29138736029715)) (node (lf 91882494582086001678942224) (lf 15301640264) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832738507) (lf 925737)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (lf 3825541145) (lf 120960776315076) (lf 110620845065368920025317422)) (node (node (lf 123705863938201) (lf 15435874311) (lf 123705863938201) (lf 123705863938201)) (lf 9298010295745849426076) (lf 68725718556701) (lf 14020088513050138345532))) (node (node (node (lf 630813) (lf 3195163) (lf 630813) (lf 630813)) (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 1026932878448541828) (lf 9445746396616225063072)) (node (node (lf 117110136348821) (lf 3227987) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (lf 6375989319) (lf 130307900137643)) (node (node (lf 2214830101) (lf 12214255621) (lf 2214830101) (lf 2214830101)) (lf 94905178124558541550665770) (lf 5973401685) (lf 140203773452463)) (node (node (lf 11476983971) (lf 12215001142) (lf 11476983971) (lf 11476983971)) (lf 106115691405495) (lf 139103053717709) (lf 17249067247))) (node (node (node (lf 9961593105864873607174) (lf 3162411) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 126456051843126) (lf 11879686315) (lf 11879686315)) (lf 5436416071) (lf 7315693605)) (node (node (lf 100615985488019) (lf 3342685) (lf 100615985488019) (lf 100615985488019)) (node (lf 103915996881045) (lf 128657893703776) (lf 103915996881045) (lf 103915996881045)) (lf 53331750412361) (lf 68726792429645)) (node (node (lf 8117414157133615939732) (lf 15435874309) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311931) (lf 123709622509721) (lf 1153054011731607728)) (node (node (lf 125906229469349) (lf 15302008932) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751483038) (lf 69825364451415) (lf 141304224686273)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 123155503644696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197728417) (lf 8265145767599913156766)) (node (node (lf 1543675923) (lf 3440955) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 119859653066816) (lf 11879702699) (lf 11879702699)) (lf 981897982156300482) (lf 7584145481)) (node (node (lf 7969714099905612644488) (lf 3359091) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 51133264076883) (lf 9298240007368015970476)) (node (node (lf 8191210140627843104918) (lf 589831) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 1810525) (lf 8389615707))) (node (node (node (lf 1237127) (lf 3178773) (lf 1237127) (lf 1237127)) (node (lf 828759099802157192) (lf 125355600674856) (lf 828759099802157192) (lf 828759099802157192)) (lf 1613893) (lf 123710025212113)) (node (node (lf 46732801187861) (lf 3211591) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 16912449608) (lf 132503030849705) (lf 132503030849705)) (lf 15906513101) (lf 61030211084387)) (node (node (lf 102815008776339) (lf 3359103) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719529) (lf 990910679573102740) (lf 132507192090799)) (node (node (lf 8264866511433774596240) (lf 16107044871) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356244511) (lf 139103322218715) (lf 140754468831452))) (node (node (node (lf 1417361) (lf 3211553) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687899719) (lf 6778806307)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 6241361941) (lf 12885991488) (lf 6241361941) (lf 6241361941)) (lf 94905178124557991190806554) (lf 53332287348761) (lf 1974385)) (node (node (lf 29140078338083) (lf 12886089792) (lf 29140078338083) (lf 29140078338083)) (lf 106115691372719) (lf 9298154428528259072156) (lf 17114718431))) (node (node (node (lf 1302663) (lf 3309867) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 139650191573046) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 129757741613220)) (node (node (lf 7895918115861830975622) (lf 3408225) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366241058964) (lf 126459138850916) (lf 103366241058964) (lf 103366241058964)) (lf 132505178595533) (lf 139104396091627)) (node (node (lf 4228128799) (lf 16107044869) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 123159866687640) (lf 1007667)) (node (node (lf 8412526040113556504708) (lf 15704662122) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356260921) (lf 69825364418591) (lf 1157564759124345024))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 17046683665) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238779568160) (lf 123710025195679)) (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 12175328513094859710530) (lf 6913024039)) (node (node (lf 48929945346069) (lf 3342691) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437260579666835947558) (lf 128658296356966) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5839167571) (lf 130307900350637)) (node (node (lf 4228112407) (lf 1187975) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 104576584825608357357961290) (lf 2089191))) (node (node (node (lf 303109) (lf 3195149) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 138548666662936) (lf 3288670247) (lf 3288670247)) (lf 9445602264933595480224) (lf 53332690051161)) (node (node (lf 5570224147) (lf 3350935) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 131954281152576) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 925797)) (node (node (lf 50031738724379) (lf 3252619) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542169) (lf 12544200349672429731860) (lf 69826572574823)) (node (node (lf 87045020344130017658339344) (lf 14362402902) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472861) (lf 68725718605853) (lf 8255266907))) (node (node (node (lf 79791760533807327459983364) (lf 3162391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 139649252048936) (lf 58827831861283) (lf 58827831861283)) (lf 97926681115941660810297348) (lf 141302345474257)) (node (node (lf 117108257235091) (lf 3260747) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607913) (lf 125358553464916) (lf 132504104607913) (lf 132504104607913)) (lf 1695823) (lf 58830516477995)) (node (node (lf 981871590655615122) (lf 3539327) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973658265) (lf 12617969311018801217558) (lf 140203907735727)) (node (node (lf 6644080675) (lf 10200743953) (lf 6644080675) (lf 6644080675)) (lf 34638576148511) (lf 139103053766861) (lf 1153060608667254972))) (node (node (node (lf 918828892453732484) (lf 3195173) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703019) (lf 105565330604086) (lf 3288703019) (lf 3288703019)) (lf 127007486173379) (lf 7181459491)) (node (node (lf 84023517438318590189256710) (lf 3473751) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538930286613) (lf 126458467762266) (lf 33538930286613) (lf 33538930286613)) (lf 14966972619) (lf 68727060930667)) (node (node (lf 14832345243) (lf 14362386518) (lf 14832345243) (lf 14832345243)) (lf 104466222637226) (lf 5973385289) (lf 132507191877809)) (node (node (lf 88255274378863047984037892) (lf 14362001425) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 53332690034719) (lf 141304359002353)))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 100065759117336) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389089) (lf 140202833862863)) (node (node (lf 401425) (lf 3359031) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 13208364209366475784230)) (node (node (lf 84628054252200188107210760) (lf 3457387) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819308727) (lf 131957099724906) (lf 12819308727) (lf 12819308727)) (lf 6107619411) (lf 132507057823949)) (node (node (lf 14966595743) (lf 12080021511) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 122610379350171) (lf 1892535))) (node (node (node (lf 1351813) (lf 3326221) (lf 1351813) (lf 1351813)) (node (lf 101716168335497) (lf 102265856147496) (lf 101716168335497) (lf 101716168335497)) (lf 5033730115) (lf 53332555800609)) (node (node (lf 10403111059) (lf 3522881) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 14362001480) (lf 16040583343) (lf 16040583343)) (lf 100344827939109294114947140) (lf 827433)) (node (node (lf 10404368998033204142098) (lf 3375485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639449) (lf 121510599237781) (lf 69826438324271)) (node (node (lf 123705863954585) (lf 15033491552) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401697964) (lf 68725987057741) (lf 1711436586065690716))) (node (node (node (lf 368657) (lf 3293463) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 12080185396) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 9445746397716005191840)) (node (node (lf 99516339658901) (lf 3178833) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (lf 7449747535) (lf 109412288176132714901618730)) (node (node (lf 2214830107) (lf 11274616837) (lf 2214830107) (lf 2214830107)) (lf 833265998702641304) (lf 1777753) (lf 140203773485263)) (node (node (lf 87650737709102135901454371) (lf 12080021521) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216672815) (lf 123709890928797) (lf 1720444884831944766))) (node (node (node (lf 253959) (lf 3227943) (lf 253959) (lf 253959)) (node (lf 7315267629) (lf 119858981978166) (lf 7315267629) (lf 7315267629)) (lf 1035945575865442438) (lf 6778806341)) (node (node (lf 100615985504407) (lf 3440987) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363446580124630417428) (lf 139652607492186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040845519) (lf 68726792478765)) (node (node (lf 12684861589) (lf 15033475168) (lf 12684861589) (lf 12684861589)) (lf 104466155389082) (lf 5973286937) (lf 1153054011731837104)) (node (node (lf 125906229436579) (lf 15033171985) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 69825498701903) (lf 141304358904001)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 116558433779736) (lf 127005875314855) (lf 127005875314855)) (lf 106115557171377) (lf 122610245099679)) (node (node (lf 1450129) (lf 3522871) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 12885491776) (lf 4228243495) (lf 4228243495)) (lf 129206509461699) (lf 6913040457)) (node (node (lf 119307280490633) (lf 3309935) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813337) (lf 139654083887216) (lf 31339772813337) (lf 31339772813337)) (lf 6107586579) (lf 139104127590605)) (node (node (lf 12819095703) (lf 12482723847) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 999920078253801626) (lf 720952))) (node (node (node (lf 319495) (lf 3260687) (lf 319495) (lf 319495)) (node (lf 792726454291169416) (lf 117659019165736) (lf 792726454291169416) (lf 792726454291169416)) (lf 13624713411) (lf 12986944728738332016672)) (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 15435874376) (lf 106114751783085) (lf 106114751783085)) (lf 15906480331) (lf 7583899689)) (node (node (lf 102814874558611) (lf 3473789) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719541) (lf 120960776315028) (lf 132507192090855)) (node (node (lf 123708011454621) (lf 15436144742) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808193998979228) (lf 105180088500219139439820828) (lf 1711436585126035516))) (node (node (node (lf 630829) (lf 3244315) (lf 630829) (lf 630829)) (node (lf 129204361715875) (lf 123157382692916) (lf 129204361715875) (lf 129204361715875)) (lf 1026937276964839556) (lf 6913040483)) (node (node (lf 6641530511650192507012) (lf 3277139) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (lf 7449731143) (lf 131407411765419)) (node (node (lf 4093911069) (lf 12214902838) (lf 4093911069) (lf 4093911069)) (lf 94905178124558541550665754) (lf 48934106603545) (lf 8855513644349823500462)) (node (node (lf 93469629776035) (lf 12482723857) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405487) (lf 139103053717661) (lf 17249067231))) (node (node (node (lf 1302673) (lf 3195179) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 128655075131446) (lf 11611234469) (lf 11611234469)) (lf 5436416069) (lf 130307497435301)) (node (node (lf 118208171532435) (lf 3318163) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366442524836) (lf 131956428636256) (lf 103366442524836) (lf 103366442524836)) (lf 53331750395977) (lf 68726792429613)) (node (node (lf 1302559) (lf 15436128358) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 123709622493337) (lf 1153054011597390000)) (node (node (lf 125906229502117) (lf 15435874321) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588483047582) (lf 69825364451407) (lf 141304224555201)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 8486322024707362447494) (lf 125354526933016) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197695665) (lf 9371954918371161129118)) (node (node (lf 1812111379) (lf 3522875) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 123158187999296) (lf 11879702695) (lf 11879702695)) (lf 1053955576194228418) (lf 7584145449)) (node (node (lf 7969822190145161576596) (lf 3391859) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362543159) (lf 48933972369429) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 1105992) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 53332555817045) (lf 8389615675))) (node (node (node (lf 1368199) (lf 3195157) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 141302345490653)) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 17046683720) (lf 132504104607919) (lf 132504104607919)) (lf 14832738501) (lf 61030211084331)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719513) (lf 1761367) (lf 140203907735783)) (node (node (lf 8265006124671624773776) (lf 16107233392) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956091) (lf 123709890977949) (lf 140754468831420))) (node (node (node (lf 1679505) (lf 3244321) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 131953475846196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687883331) (lf 7181492323)) (node (node (lf 47832447000599) (lf 3490133) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286643) (lf 138552827412566) (lf 33538930286643) (lf 33538930286643)) (lf 14027448519) (lf 129758144315562)) (node (node (lf 6241624093) (lf 589829) (lf 6241624093) (lf 6241624093)) (lf 105016045559979) (lf 5973401673) (lf 7584211025)) (node (node (lf 55528894275619) (lf 589841) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372703) (lf 9298167940976408625308) (lf 17114718399))) (node (node (node (lf 1433735) (lf 3178801) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 105565599039546) (lf 12685025453) (lf 12685025453)) (lf 50033081294923) (lf 15369535652)) (node (node (lf 7896026205551489900678) (lf 3440993) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163456660) (lf 128658162139236) (lf 846777897163456660) (lf 846777897163456660)) (lf 132506252353743) (lf 132507057873101)) (node (node (lf 6375612447) (lf 16107217008) (lf 6375612447) (lf 6375612447)) (lf 68723570860061) (lf 1794139) (lf 811091)) (node (node (lf 1368103) (lf 16107044881) (lf 1368103) (lf 1368103)) (lf 35738356228129) (lf 105784551419033653416149022) (lf 1157564759124213952))))) (node (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 17046839422) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 106115691421857) (lf 123710025162959)) (node (node (lf 927837191354318982) (lf 3473717) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113813212455107) (lf 7449927751)) (node (node (lf 31338296188951) (lf 3457383) (lf 31338296188951) (lf 31338296188951)) (node (lf 11437260579666835947542) (lf 131956831289446) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6107603027) (lf 139104127639757)) (node (node (lf 6375596055) (lf 10200743943) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 104576584825608357357961242) (lf 2089175))) (node (node (node (lf 565253) (lf 3244301) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 139648178307096) (lf 3288670245) (lf 3288670245)) (lf 9445602264933327044768) (lf 53332690018385)) (node (node (lf 5570256915) (lf 3375425) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 138551351017536) (lf 16040452267) (lf 16040452267)) (lf 6241755205) (lf 7584129097)) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (lf 4362543157) (lf 12544182333624451366932) (lf 69826572574799)) (node (node (lf 87046200935750735069642768) (lf 14630469639) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971885) (lf 53332555767885) (lf 8255266875))) (node (node (node (lf 684626317392527492) (lf 3211543) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736874783114616866) (lf 100067638165556) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681115943859833552900) (lf 123709890896033)) (node (node (lf 99516339626131) (lf 3342667) (lf 99516339626131) (lf 99516339626131)) (node (lf 7084346957107568115856) (lf 126458065109076) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436465227) (lf 109412288176133265261609034)) (node (node (lf 981886983952629915) (lf 139269) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288604825) (lf 12617996333166656798742) (lf 140203773485287)) (node (node (lf 3422871587) (lf 10201735192) (lf 3422871587) (lf 3422871587)) (lf 69823216705591) (lf 139103053766813) (lf 2089087))) (node (node (node (lf 253969) (lf 3227941) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 12214403126) (lf 3020251173) (lf 3020251173)) (lf 127008023044291) (lf 106993846205060452603936802)) (node (node (lf 87421443301523) (lf 3490135) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638464533) (lf 128657491050586) (lf 31339638464533) (lf 31339638464533)) (lf 16040714443) (lf 68726792478821)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 104466222637210) (lf 5973385241) (lf 141303419347153)) (node (node (lf 99517145063587) (lf 14362484822) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 53332690001999) (lf 141304359002337)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 102264782405656) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744825) (lf 140202833862815)) (node (node (lf 663569) (lf 3408183) (lf 663569) (lf 663569)) (node (lf 7449485359) (lf 131953878499386) (lf 7449485359) (lf 7449485359)) (lf 129206375243971) (lf 16040911015)) (node (node (lf 88520954912905) (lf 3309933) (lf 88520954912905) (lf 88520954912905)) (node (lf 855785096552431766) (lf 138554169589866) (lf 855785096552431766) (lf 855785096552431766)) (lf 5839151171) (lf 132507057823917)) (node (node (lf 10671579287) (lf 12080701492) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 121510733373595) (lf 1761463))) (node (node (node (lf 1613957) (lf 3162383) (lf 1613957) (lf 1613957)) (node (lf 101716168319113) (lf 105564391079976) (lf 101716168319113) (lf 101716168319113)) (lf 5033746499) (lf 12986944728738600517712)) (node (node (lf 84672462880915) (lf 3547567) (lf 84672462880915) (lf 84672462880915)) (node (lf 8781505959783715651750) (lf 14630469704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 6778593321)) (node (node (lf 87421711769747) (lf 3391869) (lf 87421711769747) (lf 87421711769747)) (lf 4362543145) (lf 119311307415701) (lf 69826438291535)) (node (node (lf 123708011454623) (lf 15301640199) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401697948) (lf 68725987057693) (lf 1711436586065690684))) (node (node (node (lf 630801) (lf 3424537) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 9445746397716005126304)) (node (node (lf 117108525703317) (lf 3211601) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 139652204838996) (lf 3959857203) (lf 3959857203)) (lf 5302214727) (lf 131407546245323)) (node (node (lf 1946378261) (lf 11275378728) (lf 1946378261) (lf 1946378261)) (lf 864792845495894168) (lf 53332287348821) (lf 140203773485231)) (node (node (lf 11208532131) (lf 12080783412) (lf 11208532131) (lf 11208532131)) (lf 69823216672799) (lf 139103322218701) (lf 1720444884026638398))) (node (node (node (lf 385055) (lf 3326247) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 123157516910646) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 59930162520133)) (node (node (lf 118208171548823) (lf 3490139) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464594523139899412) (lf 125359358771296) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 68727060930661)) (node (node (lf 14832345237) (lf 15301640197) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 123709622509781) (lf 1085498367919390896)) (node (node (lf 99517413531813) (lf 15033573472) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833759) (lf 69825498701855) (lf 141304358772929)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 117657945423896) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171361) (lf 140202699612367)) (node (node (lf 1712273) (lf 3359035) (lf 1712273) (lf 1712273)) (node (lf 7449468967) (lf 116561118134336) (lf 7449468967) (lf 7449468967)) (lf 129207314800843) (lf 6913040425)) (node (node (lf 119309428007061) (lf 3342703) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825655861) (lf 139654889193596) (lf 3825655861) (lf 3825655861)) (lf 102157552558725185994768402) (lf 139104127590573)) (node (node (lf 14966579351) (lf 12885426183) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 120960977551514) (lf 8523849851))) (node (node (node (lf 581639) (lf 3293455) (lf 581639) (lf 581639)) (node (lf 828755251310133384) (lf 119858042454056) (lf 828755251310133384) (lf 828755251310133384)) (lf 13624729795) (lf 12986944727638820388896)) (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 15704342600) (lf 132503030849709) (lf 132503030849709)) (lf 14027432133) (lf 598057)) (node (node (lf 120407060603027) (lf 3506557) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974313) (lf 118761551593620) (lf 140203907735787)) (node (node (lf 123708011454617) (lf 15704342535) (lf 123708011454617) (lf 123708011454617)) (lf 1564735) (lf 123709890978005) (lf 141304224653533))) (node (node (node (lf 9887797121271134814212) (lf 3277083) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 125356405981236) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 7181475939)) (node (node (lf 7822122132367603810436) (lf 3375445) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (lf 7449862223) (lf 130857723322570)) (node (node (lf 6241394717) (lf 12482723845) (lf 6241394717) (lf 6241394717)) (lf 94905178124558541550600218) (lf 53332287348809) (lf 9372026984762097385646)) (node (node (lf 1351717) (lf 12483436602) (lf 1351717) (lf 1351717)) (lf 106115691405471) (lf 8265136760400524181660) (lf 17249067199))) (node (node (node (lf 1433745) (lf 3244331) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 131953610063926) (lf 12684992683) (lf 12684992683)) (lf 5973286921) (lf 15839568068)) (node (node (lf 118209782145171) (lf 3342687) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366442524820) (lf 138553498501216) (lf 103366442524820) (lf 103366442524820)) (lf 62128917192777) (lf 110016382146554406048989228)) (node (node (lf 2214846491) (lf 15704342533) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 123159866687700) (lf 1007715)) (node (node (lf 6641602578041397330052) (lf 15436226662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371806279240076607646) (lf 69825364451359) (lf 141303419248833)))) (node (node (node (node (lf 873787397950718084) (lf 3227913) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 126454038577176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7121298999747529801888) (lf 9371954918370892693662)) (node (node (lf 3422724115) (lf 3277117) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 125357211287616) (lf 12819243183) (lf 12819243183)) (lf 6241755211) (lf 843849)) (node (node (lf 7969822190145161576584) (lf 3424627) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825655849) (lf 51132995624981) (lf 9298240007367613317292)) (node (node (lf 53330676293663) (lf 14227767303) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138589) (lf 68725987057755) (lf 8523833451))) (node (node (node (lf 1630343) (lf 3227925) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 128654135607336) (lf 58827831877675) (lf 58827831877675)) (lf 46734412161093) (lf 123710025179345)) (node (node (lf 83418980732527781374738436) (lf 3375433) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 117661971955796) (lf 106114751766697) (lf 106114751766697)) (lf 15906480325) (lf 59930565173323)) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (lf 101717107875993) (lf 52232775720983) (lf 132507192058063)) (node (node (lf 8265006124671490523280) (lf 16912449543) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823350956087) (lf 121510733455565) (lf 140754468700348))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 1053944578930204834) (lf 138550545711156) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687948871) (lf 6913024067)) (node (node (lf 47832446984211) (lf 3359063) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579221) (lf 139652339056726) (lf 31339638579221) (lf 31339638579221)) (lf 14966989007) (lf 130857655943338)) (node (node (lf 10805813403) (lf 1089608) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 5973401625) (lf 141303419363565)) (node (node (lf 29140078370853) (lf 1187912) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117047) (lf 1826911) (lf 17114587327))) (node (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 12482838586) (lf 15906250925) (lf 15906250925)) (lf 58829979623499) (lf 129757741613220)) (node (node (lf 7896026205551422750854) (lf 3490145) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 131956697071716) (lf 1499191) (lf 1499191)) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 2080595991) (lf 16912449541) (lf 2080595991) (lf 2080595991)) (lf 35738221977645) (lf 52233044189267) (lf 811059)) (node (node (lf 56628540153895) (lf 16107315312) (lf 56628540153895) (lf 56628540153895)) (lf 35738222010401) (lf 123710025195735) (lf 1157564758318907584))))))
set_option maxRecDepth 524288 in
private def p2436973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40c1834b418cfa19e425f870f00c91f4e12c86de8dc7195c37186c88ea71e2c21b84e308d11d4625a827900c906fe0df8af30f322bdc3cf8af916821d445a687be8ea31d4c5a081bf15e61e945708593037e2bcc3cc8af70ea61d443cf8af906be2d343f14753837e2bcc3d28ae10ea604e43cf8af913de2d043cc8af712da1f4c1cc8065169e1eec3c2871116f11f4e0df8af30f4a2b843a98b410f322bdc5b587c28ea706fc579879915ee1e7c57c896d13de1e945708b41135a2e3c1f58b4d06ce1eec1cd839900ca12d42cb4751837e2bcc3cf8af90ea226b44f787a515c22e3c3a2875315e91d465a081bf15e61e7c57c87a515c227bc4d6875116ee139c2c84751837e2bcc3cf8af90fa61d443a18b788fa72d040df8af30f3e2be43cc8af70f4a2b844f7896d170a2dfc1cd80650fa616445a9c4b50f751d4e3a98b5296ff06fc57987a515c227bc4d6836506ce0a9c5bf4b85837e2bcc3cc8af70f4a2b844f789ad07320d941b3824916ff04fc0434b7787da0fac0434b4f837e2bcc3cc8af70f3e2d3c57c4b41837e2bcc3cc8af70f4a2b842e289ef12da171c03283990b821e7c57c8b7706ca09e43de87e90fca1e1c3c2878916362d025bbc1bf15e61e6457b87a515c217144f7896d0b8e01941cc879f15f21e143eb87bd0e2e1c4c58f4b5d81c2037c5ae49079232241a1b1c3630b312dc605885248e8f075c33f41bf837e2b0c5bb8af90f0e2e1456941bf97222bdc3a38b7104a227bc4b681bf0966175403241bf97222bdc5bb8af916e21d1c369825704b209444f789ad12da1f0c3dd8b7f06c20d741c8839b003e019424584b1010e14e43ea80a9018a06fc0cd4b7797222bdc3a38b7104ae096412889ef135a25b43d08b7715c2126424b8491003e021c03281410b8e2e4a5c2c5190a7a2e4457b8b710e8e1b4c12889ef12da2e141c8839b00ca12cc3c287890f762c6c5788a6f0fca2d525c2cb9115ee2dc43a386d3170a2e4457b8b710e8e1b4c12889ef12da12cc032816517292e463a38b7104ae096412889ef135a25b43cb879b15f22b8424c84970922007c0438065172205041f6817106cd2e563de87d706cd2e4e1b381990b252e463a38b7104ae09644f789ad12da1e5c3cd8af915c212645c7801f171b05042c94b8b81ba0c1a5bac5430a4a1f865c588de8e8f2dc412b825113de26b44b687470fc22be43cb87a115ee2b8409f8139010e1c2403286d70b8a13b42c847e18e8e2dc412b825113de26b44b687e115ee1e6c570813f02722e3c5ba80650b222e2626086d68fc32e243f087c30f0a1bec5bc4b85969e1f023f0c747171227bc4b681650e121f843e987bc8fc327bc4b681650e121b5a3a3c7e10b322b843d08af90f362bdc3a387010df62d2e3c28b1e8e8f1b5c3f0859915c21e843a38af88fc32dc41288257170a2b843cd8af717121e8457c87e116961b5a3f0c7e106cd2e164f789ad12da165c5c78af90f2e2bdc5c285c700c92e265b8825713de26b41b08b8915f22e3457b879b15c216645c7c6190c2e021a5c6cb8915f227bc4b68b83171a2bd43c28b52971b1cdc36b4b8b903a235a5c4cb7106c209444f7896d0f2e1e8457b8ae1073601945c2c5c50b2d2df62e2806496e32dc41b589ad13de2df457c8b8516ea1b7c36c8b7112da2e0c57b879b15c2125c0438b8787d60db25c2cb7d15f22dc41f6836c97070e6c3844b7f93de25b424c848f15c21e6c57b839b073201925becb7113de25b43cb8af716fa0dac5bbc79715ee0e6c5bb4b7d8dba1c241cd836a96e327bc4d6896d16fa058c5b8813f16f62dd457c879716ee2bdc38486dc96f71b6436f8285096a01925b8cb7d02c627bc4b68ae116f61e6c5b84b7d93de26b44b68b83027e04e41b28b7d0db21b7c384849715ee021c3cb8b7e97072b843cd8af706ca2df436c8b4b8df61c045a54b81855207525bfc3eb15f12df60c889ef135a25b415680870e9a139c57c86dd0f2e1e8457b8ae102721c225bdcae10f422be436c87478e6e1d1c5bccb5315e92dde4f7896d0f2e1e8457b8ae1073212440324b758e9e1d340434b739062202602b880910492dc63848af69007200c0054b6f89321b725b6c00b00ae200c4948822911b24f44464b6b8f3e2be409c813f13de26b44b68b6b010e185c2c8848900ca1c5c3898b4a96d71e7c57c83eb02720d944f7896d0492019438a87111695230e461892911992d2e5a58af48e131c24383806496d3125c5b3c6170b212d961c5836696c70f1c3e54b6187061eba5afcaef0d562ac25aec2010406002c0398807125620c25adc83100e52d6640a893296af10d436b4b558f2a1a6418e8aa496a71a645784b518aca2ac25a7c7e7169b1f945a4cb4915e92d2e3528aee96931ac45584b4796361e525a0cb41168b2a8434c8aa496832d0453b8b43863a1e525a0c795167f0c7459ec69914e52cee0f9867c9673296459bc69914b92c965928b22965b0c9c5324b25964a2cb40f98b3594ca2cce1978a2a96632b1c597c69915952cb6592831f063a07cc5174b2b96522b4c2b48aac965315642ae8ab0964f299c2ae8a6a964b0c4417a8b23964229941938a4696430c5c18e8a4a963f2c7c57d869915fd2c7e34986a5160d2c7656a855915dd2c6e58d8abf0ab22b0a58dc5630aa62b4a58cc02b015605840a1807500c9) (ReplayFast.packedGroup 6 0x24418883170642273c4e38571192703440904c918f2e0254049842708520edc1b787cd191f301c3d84c8d8eea1dcc370872119171eb460387c8991318c43d88bb111f5187631c807900ea17042e5861c96eb2dd4643c91513fd13de27b85690c5d321606582fa9907024c0488311063a0cc44e989c701e215c408f4b7580b2017430486130bb2025c04a87e516ea1dd2640c56913bd31de2b48794989315ac5f04b7580b2017430486130bb21c2c4f98b77189120761a480d1069d18e602e8059103a18e430486130bad18e65ba881d13c618e44f7891513fe31dc37d8097012a02443db87350eea27dc3f989db0ac61e5434986a106220c9c4f98c7f9396273c63ec1f304751ede04b80950ee61edc3b74c77987a025c04a807900ee1c2c3b7878b0eb131763cf8c5c98e70c144a08891924e22425e2c9431742148a31cc9e3103a31cc4e7863918fa276c5e289d3062e31ea5e2cc77178a024c04880f1067a047a63bc09301220c441968c7698fb278c1938c7a98e720744f1863d0c722dd463989d318f602540498311063a2dac4ed4c7b8f2a31e62b289de98e7024c0488b8513b631cc63a8c77938e03c408f4c758ace2f82639c31106722f163ca8567138d2e1604a809317092f060498bc513b61f341de8bc113ad2dd640e805d00b217742ff85da903b278c03c807513ce2dd440e861e96eb278c4f38b7513de153c3ea87890fbe274c04a8093100a109c5a189da98e3239c480889298d72384498891c96eb278c4f3881d8c7220746358b7513b531be049809106220cc408f89c698d7278c40e8c6b138e279c2a9809501221e54188832d0666273c4e58c43047627dc0f9869313e530de04a809306220c8461b4c6b8126024408f834718d12dd62a9809301222f844e38805023d1f863f08c5a903b036c4f189e70bbe166c0498091103a273c2a98b75016202e446fc9c7100a048240ecc6f01b6279c2828093012201d44c285530a86237c40e88d70a4631c407e8c6b024131c663889df088227cc17c81f318d931c619b8c6881f7024c0488075130a03ec07f8339024131be06d89e70162154c5bac50516e931b635b89ca98d70d14634c9cb0d6e277a633c0dd0a8531962aa8be098c711042914c618e421dba62fc5050a45317639187c898b714142924c43812a024418883211885316624e859898af1f943de4c558fca1eea456c945080a206e40d88ac98a717a43e44c5185aa0c1a627c50f10052dce3cc86e70f5d201e49588068d9b2dcc03944a1859a0c1a241c6cd0d9212842414c4d8f3e1ca41df87ca989702dc1754c498d2627da623c327059e0dc41744b77812e02543f28b769047208c02b4c45862e1e52621c239042a274a620c6ab13e530fe3588a070fd627fa61ec9f318771aac4ef480586221e52401c805100530e622d8540986f274c1ef8426986b0e0c3d84c3381720baa48ac6b113bd0ebe0398733106e23d448a43ad875e017c1d64bb38fe630c45d18711176530c63df87bd0baa2f8a617c7970f6224b440e893b16c52f9627f8be4985b0cec615c21504712e8e1d28ba2985312ec25b86768d5f1abc35ac5cf0e2a1eea357cbb50f761ef42e88ba28d53205424d46a78d5e1a9c51886a915651a9e35a86a71475309e3a087728d5f1abc57f4c23983e1c5438b8c22984b307c389871118472df40328c21874a1efa60fc7bb0f7a0e8c5be46af95721abc52046958d2a2ad43578a3c8d2b1a5434b8a3096fb171c5be4c1d89ce136c3b94c1b87420bda60cc6070c91305e2ae879497a705ac2608bd2982b0c9c3ca4c138ab21e52608c6e10ced303e1e38bdc981b0a040324c0b8a9a1e52604c7ad180f2e644964c05877e1f32601cb8f0a81300649388e28fc31f842a04bff927a237a5fec1f30cf12fde1d483a717ed2fee196879497f307cc37c867897ab211449488588997132c5ea4bab86822eaa5fbc71100c914a601380230a512fd61c582f497e70d04162841e91ef0c843ca483991ee204e039881310712fc61bc835491b3236449888fa97df10cc23545298b5214a2397c72f0f912fb60a0836c97d71c340324be987421efa5f3c6f90edd2f96386877497c71c445e94be186621e525accb5911092f7e5ac88da97bb17a43e64bdb973223e246ec2a9010d206646e87b1103224da5ecc88311512f5e2f6863517ab13343e448839262220a5e9c71300c92f4643e8851925221425e3c5df178d2f3e0cc83f4979b1f3426b87ca979701cc096883110a724ac4294bc98a8213543e44bc7903a24ec3e64bc587420cd42114bc3858a109a5e0c39706cd2ef6013802317792efe2278064977b1414293487186e61ec240bc81710e12eee3c18881127a246a5dcc611092e16625dbc4490a652ed638b80649767174c3dd4bb1926224ba5bfc02700462dfa5d7c3d916c92eb62f187cc97570b142144ba9893216625d3c5b70b25222e40d888a974b0b1411c4ba3874601925d0c81911b9222646e890111112e7e49888d8973b0d045cdc1f304652e6649e893a972f167c3d8486d924a21b25cac353112f207444b4b918e021ef25c7c8e3124e25025c2c33516d52dfe283852696ef1cf43b94b6b874210a25a9c3a10f7921e64898878969f0b3c1bc82e8969b0e74032481589662d4a081c2cd1276250440e88151102229c44882eb080a)) (q (ReplayFast.packedGroup 6 0x1a645634d258d262b12691c39117a610a2690c1b70ca5347e3278649036e15e268ec6fb0f79346e24b86d69a3306c42144d178ad22aaa68ac4ed09be1dca689c76d09c21dd2688cac50d562aaa687cacb0d4a2b12686c4970e921b5a685c693158d3386555869f158e3334534878b157e1aac2ae8ce115892f6e5ed8634921b24644864d0996561e52683c6d30b2d33863ca8311062e3382682c2e9110b249c4424d038ad62fea484c931121134060af842299df1ac455548318ada1e52412c79719e21cac03988311256209467786ed0dd6015a67fc56b0f2933f638186d7096219da67dc19306cd33e627f864e97a71ef45e987be99ef1bf437f806499eb09441b2482f905e01ca679c27904b933c62d783870f6133be3d787ad070e0e142d68056852f0a6414b830499db0f3c675c5ef0f9902de05b838705d533a60ad82ea9057015c47a882a99cf17cc286854099cb1e6437287ae99c7167c56044bb8eda12ec3b94ce199a2293a66fcbb111c133763cb87ae900f201c00548b5924a22d266dc25706c933663c08c669167233c49588b283f707440fd4cd783a60d9266ac79b0b3e1eb2669c7290f9133460f98bf4999f06240af81ba999b1e346634ccb8aba2aaa664c50d1581331e5638cc58d3e2aaa661c36d06ca058c5bd4beb8e1e2faa371c7990dc522e649488b899832d8c3e58cbf877a299238cc06100be1c6265ec5c10f7e32ee2c98591050a058c40a8064997324cc47e85af0f6205543184cb7879e17ec3e64cb588d21374275876e995717542e98064993b173c2e880648bcf179c31a84c90a8132560308063075532462a78c5e99032a341b98aa298d700bc33e4c6389761402629c2d507720c1248ec91d0f0530f60f4867891bb00f446e4561950229fc5438a850ac2141c6314bf7859e0b345314be78caa195c582482f925220ba5c2c43509392dde015816d17c52dae3c18c6b0a81275e4b88bf714ad24ee015802f0a71212e03980e3106a244c4254915859e0ba2471c7990dce1eb246dc79718a523063cb87ac912b249c46d484f924e213a321c927118101664f386430f1e238c44a89d30c3a025c049805900ba325419085dd138e15cc32848e381f6238c44a861d012e024c02c805d0bba302c328489593a6225448a8c7b13c524be2b28794922b03ec471c5b711bf32044f74895922a27fc02c805d192a0c742ee87f713b51fee5f389f28f6f24cc44883068c87279c48a89ff01f616ec2e089ef13c6158c3c789d30f2a02540498311063a0c5c4ed89cf0fe62daa2ecc8af112903c64e380f113a513de3cf87ca86030d1c20f40fb987a03ec3c58c9a81f7187404b84f70126016402e86430bb2194407d8c9d140d03ee27b864300ba01644f5861d012e024c2ec865113ce14342f989df0aba321c3fb89db01f6250449388e30a861e5406d8c6e81f7190c4f58a030f36279c28685f313be1f3407d892711c60c0207dc643140627ac3cd859b12661ec41b780fa860315742a187950d3e0c044fb878d13a503ee30e809709ee024c02c805d0c86176432880fb13b61fdc64340fb93ce27ac2f9861d012e13dc049805900ba190c2ec86510bb6280c3cd859b0f6e24fc498892f186a273c07d863d0f291ede1fc87c713d6280c3cd807700ea016c02c807900ba1f343e483b7077a1c844eb836506ce051400c801b04ba126c36b86f90ff5190e32189150f6e27fa321cc870c861cd464d46438e161c8427b89eb012e0254049809100b201742cd89fb0f4a190c39e86770eea281c3f987f113b627bc2eb85e30a621f244ef893b0ad224f447c86310346237a321c70b012e025403b80790eb21f943ba44f780b2017427b8b7713ce15bc2ed86430a9a15cc4e38b850f2930de1de87ca9783037418d8c67077e31c41834b5d860e2d741824833906601ca5bbc9eb178217cc5bb8a06978315343ca8b77140e13dc321854d13d6166c61b85cb13c6277c18887a10a1a02540498c91124e23b44a085870f9a048c1db842713b60c9c18e89cf1782274a648c8db11c6148c2388540970b0cc4190832d13b6274c5c289ce986f0c4427b864300b201742cd8a030bb615d464889c70662276a5bbc4f70c86016402e8c0b1956176c2ba89c7066230dc4ed44f793d6016402e89ef0bae176427b89df196a2ddc5034cb58ae2279c4ef8cb10f42166c2a6850d0bc232dc65a87c8996f250449d8927127a238c47c854118db11cc31748ff8e16315a27bc4f71956281a27bc9c713de15342cd85e313be2fec4e784f711fe24044a18cb689ef024c27b863113fe068c4ed87f307422eac6364cb78bc61e843e487210f6e32c265ac7210f6d32ce390877099631ac44ff4caf876e107a656cbdb0c6132ae5bb89de98870ccc62189ca96ef1a7c35889f716ee27fa654c69f13ed329e48088fe994b1e6437287ac99470c4420f8b249943158c3ca4c9f889a19da64ec7eb190d32363ce83790f61187630e8c8681f70c741988c6f13a6271c07480d101f521c63ce88708c3b18743ea861d191a1cf464dc9f719331a7c4ef4c978f2a0cc44e34c8d812e02543b94b7597fe23e231ec55d13bd18e62af87948c3b187431c807900ea187c2db86208c3b18f45ba861d1406281c2ef859b190e1e5c04b8095191918f631e89ef0c721e3c4e98c95190332043ca4c958126) (ReplayFast.packedGroup 6 0x133e69f8a3688df0b3c282859d08de20dc46488f91196234c31884631a6e2fec2a18587062e22f2237c6550f0a110e69f8a3c886328e469f8a548017009c00588b6885f10c426485250a4602d423784a30885028e69d80a311722c6c4da87cd128224fc44a8c010ac223b44ea8d470a1a15042a1842f0d2e28ca217c8d516fe167429285850a46026c2178441099d351e34b8a3493ab1a5c51d44cf899e356c51482cf11cd23b651b86979a8e34da2b0ca391a8e2d1a051cd3b150e2a045498a89150a2a0c2ce80a3173e1582051ca81150e153c54285071a7a16744ea899511c223ec49f85410a8618bc31887cd0f9213240bc82991052215c051858711da22542b040a382f2028c0a6812a899f356c47382d70d2e133a6adc6550cb6133a45cc7a30f522bb2458c7bb0f7e0e943844443804e22c445c88030cc2110a425c3c91095356642488329aab25e45eac8e7127d22f60bc8125025206945ea80e2899f00dc2678443001622f26a4cd49163635526abca331a7e293a6aac7891a821e526a9ca551aa3294c2f08a509a9f216c0d24d49936a34ec58d8805163635226a6c8590349352669e8d491a9728b43568a889a9335143ca8d471472290c51d8a33145228d451b82cf0a1a16746a48d4b128135262ce894f13961f2439086a51482352447e8d4b912a218433685229a9318bc31884ef033a1dac21183a517c5351e19586ad14ad35163ca8d439a860cbc1938a289a8728bc1958a4a9a83350418f832b148d35065148317145534fe19587949a7b1e8c3d08a849a7734ec69e8ae10be62b4a69ec5e30bd22b4269dcaf915be1784576498f85aa0c124bec98f12f934e612c8cc29a6f1e5458e86ad1472348e2ac8a34997f034c1cf82f698d731ac5158333141931ae190831f1411270e53a86e714e126f651c8569146126e6533897914fd26d658186ad148926c615382ab03a926b612c8cf70db126a667b86d6934b1e743cc8a8c9343288c50f869b142526760cb80fc93331e6c3cc8ae693270ef41e38a64931f1f344bc8cbe93172c443738b02930b064c0a1497d94fa3014531495b92b62c343738afe805b00b46354979878e1f324baca8b14e60b541e3835292d31e743cb8a9292cb25942b4856d14352596558856b1425257e048804892b71b943778afc92932bbc2b58a1c927b2bbc2cf8ae2926314dc0b78532924b18742df892492571e6c3ce8a84925309cc36c49278dae248c38f492183a224820f0c1e1169d24962c585c300ca248e36b82790dbd248613a81f6923f1fcc69146af8fea1aba00fc97d003d24764b289209237258c48f491992b62472489c955123524164b6891892072604489490192f2241247ac95f120523be4a8890091d725d447a48e992e223ba452c94f11d507ee4b488e8811325244524039805200e2043c02d03f501260148048808f00a4023402181120082021c089008500860188020808700c40214017802e021a00ac015010d004e0098086803f26f400f4921934a007a48fc9a1003d24764cc801e9237264c00f4919935a007a489c9c3003d24164dc801e9207267400f4901931e007a47ac9b5003d23be4d8801e91d7262c00f48e99352007a452c985003d01f603e801e80f701ec00f403f807e007a01ec03d003d00e601c801e80ff01fc00f403b8076007a02bc8a500ad002e452800a90df2294437407391ea01ca407c8f5101d213647a884c904323d4410484391ea210a414c913105120464898810901b244c40648c592262312416c9251059202e492880a90cf24944334849924a212241fc925107d207e492881e90eb24ac43a48659256219241ec92b1079228649488a090e724a4439486b925221aa422c92910892186493886091cf24c448e48d5926223aa44cc931113120de49e8836915f24f4474489d915e227226cc90109b1234e48088ee9197240447344ad923212b23c1c9230f052326490878290c3247c3c1483792361e0a333c9050ccd20d648186668a2f235428b482d91a6145a26cc8cb09b112b646484ac839b21840e64073906e01ca414c83500e5015e4168056904f209c02b48119052015a005c8110015203e407800a901b2034005480b9016002a65ac699062b1a7c55c4103862a040a3a9c03f0ea52f4e0498bd2984b00fc65a4c0f8fe630924ebc70b13ad2d8e3d18c0e88c7156460a40e580660392159c08d0565069604581a4834f022c0d340bf804602fa230c7a316c5079601281e481c700cc0714205806a0812103c035040d082601a8208888f00dc2314443806e1182013c027088511160138446808b009c222402180420112021c021008513e604784f8817b008c05e4d358f2e2d82699c7970f9507ee13a81fa99a30d046684c63812e318a5f7c03f17dd11a601f846888db00fc236446b807e11aa024c0390091140604b85008a07025c28140d58056035206bc02b01ad036601580d88593025416442c7812a0b1a0dcc0930371011e01c80468377024c0dd40f9807603e207ec03b01f9087601e821c843700f410d40ff807603fa228c02f08a10b2e04a82ca837b024c0de421f807a087a229c02f08a51156017845483f300b40fc41f7805a07da667c093199d2e162588b849a63079c0f7825c9a5f157c6334d2d83460c942024d2b82e21774694c0630769345e68b87949a4f))) (q (q (ReplayFast.packedGroup 6 0x32342d683790f5e33c41e483cb059e18943e4882504520d64134882b102221ec12380050012145a114c3c9078e0f2c053812d10aa215c40f886d105a20a440880090e5e077c341826d0412221c40b8021845211dc0104d6f928223f442d8b5b0996069431a494f929e365c57c4c5d82f618c24a7c05d06a225a44a78c5d16fd2e563418269172a220262ec2cf06f216a4646892d112e2e641aa83530f961f3405dc2930bda17bc2d48c8d1266221444a857d059e0de46bb89c9131220bc5ad856310c6214c285812d1ade014405d866905de2f260e181e48a17142c05a8524929f0d4402e8969129d17e62fc8bc8945317e4601872e929f0ef41e483c707960edc3d58351129e28e44e48989145628bc2d48563191a24b449b8b99194e1e545fd8311099a275e2f489858f1e28d24a7cd771af9133631887c90c5e06742668423084e20bc13e88590766052c0d240a38bda364202ec0a300ba28a44e78a5f129e293c2e087bf0f761ab435989d714b925b652d872314b925463df87bd0e2e2df24a7ca5f14aa28a42b186ad139e254452b8c231a890c8e32d8659100d017605182cf00ba2be457b896d13de28e43d18323158617043df8cbb06de177c195898518b90c8e51c894f153a0c8c6bd494f93de25b46118d7280bb01744a78d771485212e1e5884a929f01744a780a2983f362c3848c1e9b2f35dc5224d958a0a2b7a6c9caa9077229ea4a7cca11aee272c4a78d43184635ba314c4050c521e526acc307052e35640724d91899618ba6c7c7251541363657f872315f9362e2e38c20849f093c36c4d878a0a150a6c1c2cf06ee02ec175405d814601743d187a7148a2c5c5678b110b821eec38086ad16050176051805d11d932f60c68424807b005c009803c93030bac0a783549163214c43a824706b20274096405d86a201744c08a07148a2b3c2e087bf0f7632ec14286ad1606308c3808d830755017602e8d7514650176458832b116217043df87bb050a24ec1a88d8718ba177c65e85930b22017403c8b190d5a14e44f987011709317645885c10f7624ec1a88d8b0d5a363461187010e1627ec62e89fe9b1b170449d89f30862303c57e8c5d15fd362e2e087bf0f760a141d5816d1b13302c29a4d878b821efc1b782cf130b361c4a048b18b821efc1b787bb12760b3c1a889cb197622c44a08d871a860e945d18815097e165c4c285389163170449d89cb1976177c3e683bd145e10c460788b1147d361e44282eb0f2a02c42a685349a5b251440d893f1132250444282cf077a0dc46964bcb85262f2a65dc7bf19761eea6c2c7090f79360e0b1816d0b2e14e46c0c4e51709261605589849aff2b0c51c8d7d865635ee5a887949af322744a245278876149a341c2cf0d0535de1958ca09aeb1adc55545098a12142c4014d738d5a2bba6b8c515101535be51d86ab146135b64fa89b30d9935ae35b8ab29ad319e46a48a9c9acf31dc5574d6598ee2af26b1c6631ac3144c4734d5d948a1adc55e4d4983ae311a051c0a316ff28e4221c6b71561028e22180a291db290c46cc6b71575110e22189d491a715a45264443888622f635088b98d3e28c227ac4f50c5d110e221878b0ad22ad2221c78b08851aa661485008d070dd40ef82e8885f1c042178cab0f7510be38b87bd050209dc33f86d90dba113427386a885db008c01282ec8147028c341842f159a2bdc52f8add11da290a34bc54f0a0a25044a188951802234c430442f963610bc5228d3f14c110be58d8697163634ec45c8d49085e293c5148a5514a6296c282859d11b2250449f89431802235465385430f2a161c3188333063e0cbc45e48d992f21f245238729099f1e3452c442f9a762c6c6a484cf085e28e41958b46885f0b3c33488b90a1a10bc46c8b7f1ab910be2868941128622546008861194e150401b8795065628cc4a6842e91b3143445c89790f921c846ae8c5d088635842ce8d630e161dac33b84ef087618bc46c85229ac734fc5204d618f1a29a26afcca70c5d357669f8a3e885f16742174d498e021eec3de8677097a05c42eb4d2d85d60d546968405029a02740bb812d017e20fc42a4d47878e0c1a5bfc65d0e52239c49f87c88d071a0c57b8a5f15ba2ca452146838d06275651486b714991a0e3418af9148a2ca456f46838d0628d41958d088d0734ec45c8b7f0efa275451c85591a8e250460085410f2a35043418d489ab729046a9c6b11461351e4a789cb0f9a25e41de8a2b145e10c451f865d1a9134de226843896ff0b3c45c89d5147228dc2ac850d16d6239c49f87950f9235043438d489653156469f49d586562ca43ca456189ba1402051c9d506a2028c2b08a5f16fe290a2b0cd470ac234ec45c8d371aa62dfc51b4d5787960f243664d539aa62dfc5224d53859e1434473893f12f22dfc51586931a931e3451e4d378cae2dfc4e5894f147e10c46a18d3696ff0cac69b49eb82522db2458cc5d148111be047808b0c6910c645885d50ba61c245d187bc814735241db80a308622a1c5408a2d149223b4541443188de2c6c6a984cf0862178469f8a3488df11bc3d48ac115c228dc5298ad111db153c69f41fb93d6005c009801503f511be58d846f147634fc52b48d3994e1504217c42f0c5d11be58d8d5708de1a5e51a8d3f14a111be218846f0ac31ab4514446f88de) (ReplayFast.packedGroup 6 0xd4c20182eb04d60494094828b056602fc421887e8d07016c4a0805d1a7e15a435986ad110a2ae4559870b0cf2075c6238682908b23b402d805d108a216c51a878f1a8213c242dc46310b521162be85190f460cac69f8d2d0ad21acc341405b96fe1e8c02d8979108a290c53c8b290f1e2b72422c7a300b61f341de805d108a216e51787f31ab5213e0c98596908b1acc02e805b1089212e0d288299052217a422c7a30f9a0ef469f85690d0511ee23d86d6907b058405580d4906b29943f98a768d072a543f98ab880b71a0c41e8569157615a42a685e90bc601744de85df0f460cac3598835155e0b3c1a885c1108a24ec2c985910a6614d444081230962058444b835516320dbc02d87c317c62ae241ac3bd106921162e0893b0a6614d42c98591016205840558143086a12c4175808300ea0dbc24e87090f8520d61e388350fe62a643c7899286ef0b3c1bb483d9a7e07643ca483594ee20b63c78ada8d071a0c6bf48258ace34fa410c7010f850dde1bb8ce8902f0f1c4eb8a2a8e4f12ac40446c5859e0ddc625468380ba199e3338a431466158c51886b114821fcc6a246679aee35d21bdc37b0f5e09a41a9463387960f245ad462b85aa351a02ec05d13a90d5e1a9835705b204b2313c8d314a91896257850089eb273c0098017002a23ba266c85f02f2069202ec05d0887291419584d881c7156456f405d81c60d4402e89690f56110c3128a39146e167c27a8c8d076e0f2c1e383c9077a24b449b8a2b1732329c5178a39146e178c4c489c906220cb426685591309189619584428ad716a4671444389e2110c071835100ba25a42b584f51acd17be23780a30c6220bc0a98d4c8ad70d442b5859f0bc632344968b990bcf1e542ac8569155a1e3c4dc456b878e29b43ca85590f1e2b4227ac59f0bc6323460387cc81c7038c522832b01c613666b28af881c7038c5bf417f910a226a086c5b5102223c2071c94f0afa0b3c02e837906a225a4071810d139225340bf81d90f9a250449f8885176222646468cf10f5e0d541a985ad04d20826413883f10ce0cb41044229802a2292104c269045202fc17781c3041108a6002809d05de082633981e483b3275c6a0417f929a2724167837900e205fc3e68941127e22145d88899122a0bac646835506a6099c0e1809d0b5a209c415881110ce21ec42b81e5025a2dcc037824682ff01c44c489c9059e0de42f785ed0bce24cc4968885112e2e64175835506a61f2c04e8bca821b0d444b4832b008201c6167837909e901062be82cf06f20104499892d110a225c5cc82eb06aa1f3404e85ef025a215441f8d03017d01062be82cf06f232343d785ad09b208242f387cd128224fc4a1884f110a226465382ed122a0bac1aa83531012208c40881d9013a08a44678873108201bc038817f02ee02fc12386e50ad618d4086804109f1179e64685178c4a1e5227accf1126624b44428897130113661678b94895b0cac68b40e3929e0d4402e8969095a038a26ac5ad09e9038e2788311065a26f41e38a2b13ae0ef4517898913920f241e583b70f560d442658933125a24dc6008b99194e1f2426685ad0b5e1e3c51a80a5814a2f5c26a81a50a8e150442c8511108a038a052c3bd07920f1c1e588291026217c46881a50c6a1d7427c84730a8e1504052884a899728ac4eb8989129a27241678379191a33c43d785ad0a2e1f244a08943110a3004653878f146a132c41e880904de1362265c84710b62d6c0d284ca8a2f1b846788a2b13ae26244a689c90e42209451f878f146a145c40486f514761b6449086788a2f211c6b78b5b18021354279c5470a82029407144f1937a1e5226cc2ef017e026c2888542899718d42f384c90a22038c2a344ad80ba0d444b4894f0656002223bc4f30c69111e3608246808b1244280400984120de40048933110a24540eb81e1078e15f43ca80450d66052c223878f1655111e4e9895514e22d0453b40458ad2266c1bc8933110a24540ec81e1059e0bac34182ed126e329c4968b99112e24d41e483cb008a16b431282291012208c3e4835916b621cc3958246808b15ac1de83c907960114404885b16b606942f684cb0c6501162b583bd07920f2c1678379008a1f2422384f10e5618cc4588d4e888f20a45ad8841116202fc050809d10c21b0c1ac40458ad215ac1e483cb059e0de42f686271052204c5ad8841116e22c405f86eb000e028404e804510c20d6436284ac80130f241e582cf06f2323467887af0b5a0824004888505da245434182eb03c20764404882b102222ec42087950c4a18ac2b580bf000e0284430800116b615642b486a1088e20d441286bf0f9213644a142098f2a077e2b489dc801333fc6098008839325943ca4073922a1a0c0ec8b6c801334241e3807300121e3c4c840738f1e254a010c44d0a6500264a0889b191a16b41bc87af19e20f241e5857d059e00243ca86250f922094010835904d220244158b5b10f6243c39382470dee072c5dd81e080431f241e483c707960b3c1bc8229110e220440b883708ee077c37a826d039204b4002800700e61cbc41a8667104221bc104802080e701cc4198835103e1a2c01041c990aa215c40f886d10521cbc01081c9041111de404882b16b6243c393866b0ded08a6167868305d6204404e8857025900263ca89411136)) (q (ReplayFast.packedGroup 6 0x3448f4cab801a32aa5f5c00d17d532760068c9c998700346614cf7801a33da618c00d18612f8e0068be2976700345d94c23801a308a357c00d0d5d2e8e0068ba2981f00346074b7d801a2df23a8c00d0ea12d060068b4080cb00340324b7b801a2dea384c00d0e112e0e0068b829b171a4c4744d7f897e114a6bec7a10be61f226bdc4b109350b2e13e82ca9aef058c0a14d758d661a9445281f311d135ce13a825a9adf0c7c3ca4ba1874205ac3df497182ce10920ddc16b037515162f4862e89a71f9c3dd42098a8a134c2a1402d84122d3a008c74b1775003e3b0864e801b0044007800d005a2e844b84d69835e109a6b3c50d0be6150a6b2c4fd0ed5356e3d085f30f99354e28685e10a85353e32f8661101535362c8829589da1b5a0bec17b02fa1f32146c33705f1071e14a828c8383071c0e082e8851b0a342014b6d81362db26a3c79910b135162d0879b0f610dfe28385a10a4909ae1bf82e904d6100a696c5a91919348e2b885369a2f095c1b64ceb90ce0792674c2ad07e92e1e12b8b8699c70e0c2014c5f8e4613da62ec7cd179a17f2625c1d90f5d30de395882e98670f3c18381870f991a0e1c286828b0f178c3d087cd0b0e0edc09183669833154c3ca489f862e32822f5c5eb18b90e26408889f0711303635888f497eb23ac5ebc01f0d3623d25e5c7a3079633aa252c4a3094a317a5e4c15d02b2316a5dfc21305720aba1e6c21107b60c3a14bc3cd052e1f2a5ddc2570db12ed61df830497431aac47a4b958f4630da337cbb10f5a2e7c473866f0a452dfe0cc819306d1196e162823a8cb3196432d880296b3020c2354b4d906e24b2594c4e50b2d2c662b7853493af1c14381806493ab0e9c1d48064939f1ef43dd867902e230324c2c399073626124dcc5d90f0526166558065097e1eea4c0c36704ee0db23dbc3bf059a1edc69a477f8efe0ba24b1c18d037124164f78015002624124aac3850dea1eba468c65b05a2239a444c2eb1112149222cc34317e903e60c780f885a7143c22c8544816702cc16982ea904b14d429b8171177d187665f8b4c8053234401443ad802a005c01d4029904a21fc221835100521eac30e83ad0fee0f1c1db895f0d6e299c509833d036e109c090827d02da0eca397c5f50e5d18761de861d12771adc54a461d90fe110c3fb83c7076e209435b8a670c3a284a412c3c7104a24ea4a7c4fd183124ee533878d009120962b68d3e80931a8455a402991a200a2017c44f0ced00a643f8443005e0ef41e383b706a220944778029140629e45538a250fee06dc19e842704fa0ecc0b68049024100a647786ad077a0f1c49d87f10a762a7c4b88a1d074600a40db8c9d129713fc329493b8fe214ec47783c706a21c2c49d85cf02e200a41d5802b850219e2014cba3005200ac4aa894b036e0cf4090493b8fe2236638587ba904b0ef41e383b711b2209449d48d98d5a23624a6c2c30849236669f856515661fc438587bc909f141c2c347c581520352017c3bd076e21fc22186ad005e2b344f18963152e2b14385884f0fe21f1464e82c3084a191c3ba402f8d5a0ef443f844311b21fc42e5802f0a761eec5d9870b153d24ee53c8aa7144a1fdc30e490f8aa6361a478c1c304ce091a477c56717f523b60e281e491a7197c43048d18a9a34fa467c89d127123365d088c8917706dc3264325864a30ca45ac50514650c8e1918b5a907316dc29a45fd907217f2191c323106d22c621b84e308d1221e2e887be90ff20a46ad486f8e2a2ed230ec1b7067a108a29dc61d10dd00be015802f12c6172c29d461d8126025c30e865290e7172c29a4503889e140a437c093012e194242dc0370066151242cc65d11cd213e1d286ae90531acc35b8ab8902f1574279437d8b5e0df43d84445888a22d441346838de21eba221c44313a9199e13787ae8bdf10d425884528bcf198c40544438012110a2d6c4590175039604d80e489e315c429a44cb8b8214d2223c829034d072e0e58446895b2214175420996b232320eccb5905d502ee2878540814b1e3c4f240718a0a150202ec8af11f1016e1de87cc80a7213c2c840418df219da004cb7f00ba016c3d587f90eb61ff41fc83790f460b3c004832b065a27244c48041146616a42b18c8d126624b449b8885112e2e6465380530bc628dc40b87cb06aa02ec1a940418012017402d87ab0ff21ff41fc8519065625344e48317065a35041bc87a3059e01044a0893f110a2ec444c8c8d19e21ebc2d6807106f60d54104835280e314643d183cb07921e3c69184ca80830cac0ec832d1312272418b8d410eb60de40208c8d126624b449b8885112e329c3c980538f461f341e483cb059e028c31786310bde18cc41782ef10ca216446681a500a2014c0a684f906b21aac5e440418f461f341e483cb0f9214644c489c90b5a16bc3c78a350ab2132c49989371802329c05240098f2a26f465084ad00b6010449f8bb1191a167c004404189e23284256805b0bce178c004cd670a321e8c00480710a321e8c00480408bcf1e8c1a885e680b7017402d8941110a199c57b8a390d5a1acc5778af50e161fcc6b4466780ba1a0c33348458e1619e2341c683148634fc2b48aba8d07016c4228d030a3201743418a371aa6251440d893f1132250444287a3059e29043f98a2f1a860ef41b88c4706aa) (ReplayFast.packedGroup 6 0x1b62007c75f001d08a602c80170451369e34c8da69bb329cc6ebc69914ed33ee0cc8cfa9bab01642e485cd00c9374e2df85969ba30efc3e74bc18ef61de42f48bc095db374458b879b15d937463cb87a115d5373e36e86d7054e096a6e6c699151537263ee86d69b8b0a9412d4495803a125412e476780b2124403285bd0266164a325c64d0ece192a6b9c5a1118135b609c836a9ac71ca452d4cdf8642291a660c7f71b7121ae4358862996306dc3284ca994ba1ac45264c9b94b2326634f8a4c992f0f8c1f084f499170b0c2144c838d26296263fca570d56293207ac0f500f531f60ca80ae8c4b136c3124c7b927e1182073c0e700f531e63cb8c8a98d3083c11b4c6591ce24fc3e84c5185020d925c0c0590932124409c814100ca2e0403e4c41980e016a61fc2d5140530ee52482d5148d2d76259849c940f1414501cb4d0f5927ee2cc859102ca050a4fbc05f0bb90eb602c8013075927ce2b58ac30b422b824f7c4bd0bb917660b683b488bb14142a78b6b0f06117c22e85d916b92286155803d80b200f2275c38309d500a616d802880130b6c004431b86363712275c387114100a6110802886f71e741bd40098f8e0022243c48709d51ede18987b69097022c42549e792e635b24f1c7a31981016e3d1805a86fb1e741be402f8e1a00ba4efc7a51ac508663ce821893b71ca427b49798aa6316a397c7a10e5d24663d18978879b0cec1e648eb8ade21ca0e5c2690395025e271809691bf07446b940f9815a03e246ec059002a004c00b88ea8c13016400a8013002e24622d9c05911b900f600a803c812b0e443df4091878e263a044c5a9192101e62f1859f0c5d01de00c80d480eb006c0a1405980ea02244f1805913de158c2d9407591be01d418889db187627cc04a8091065e31f203ac8df00f201dc03a84f50112278c02c89ef0ac60c9c30448df80b2237a4e9c79d06f2312a2d8c0d1068a0be2044c089193508661bc87ae811301644f789df18d230ec4f98095012201dc03a80790b62279c2ab80890af608644e98805047607cc62284f48b63277c02c89ef0ad21e542d88c98939715646a941f983a207e24e3c3970f851fee12c86d88bdb006406c453b87723142184c2cd061111de64787ca88d716a446040fb8bd214142d4854119be2302078c5ed08ed025e21b846a81271bec3dd405993be14ec61f8c4114061e5c02c8c7901f603c44f18097012601dc03a80790ff6279c2b78c830c96177c3e48941110a1e5435b856d0d3e272c4e389f70432274c58c80b101a213d41c182cd05d51fee63c80f113c602242ae8575192d01663fd89fb18ca02244f38059140e1ca43c589f698cb31e40788c6513c51fee3908cb1012e025435587fa98f314ec4ed87f7196114ee29d854d13be31e42d889da98f303c44f1853b18cb15d44e3854d17c103ee07889e30b6e03ea078cc7901e218264ed85b38b62277a0c2c7cd030a150a2d8c095012201dc03a80790f2a1a7c35586b7062227dc4f989cb185a08ec4e981f3062e13d22aac5b30f6103c64ef80f1195110fe2d8843f0a4503c62aa80f113ce154c3ca8b43065e274c10c89ca81e315542b980f118f5016604b809313ce0164304864a8aab14642aa853b1b9214f42bc45f997fe2e642fc49ff83da0bea2aacdc9138e155404a809118ca1fdc4ff86a518fe27ca632c9c71b9231944ed4dcb8f5a304621d8c109b93271c2b389e70f2a271c190878f13a531fe3ca8311065a0ccc63f4c7d98fa272a6e3c79d06e61eba643c0d705f5310662087f1190d37161df8b8a98df12642c84c4198de277c35889ff0e163102637c7bb0b7603ea078c31d18de0cc40784dc38fe62fa26e0c26d0805326664189da988705042cb463d843e08d2044c63d0111086604a8091042a0cfc11c408993be32644fb853d012a024c04880750112278c60c86b70622310c4e589c70472048408f8215043136fe090811f043302a407f408993be32644fb853d012a024c04880750f2a1adc1888c430112272c11c89c70036085407f811e81130254049809100ee01d403c83111886271c08f8121015203fc0688089043213d411c832b139536f6068853489d71c0c22586d709d610e26ddc3d31b7605845b24dbb866a0bda6dcc2c50ed936de1cb83649b6b096436e4dad85f20bd40b68dac9b670bd46d8c393072a01926d7c2f905ea19e433e816d097e36b614280649b5719e437c8da9960e369e3588ab497031b3c1418b81198536961b3836d02e209dc0324da3871e04e40b94d71898205c403245138a2635c26cfcd9f0ba232745f18da187321ef26cfc7bf0f760e6c5f148a186f20e141e888a1104536764e980150026005c4894d9b8fe60b143ba46298c52145c3d846299272206c3144d998f962f340be828f16b5365e06882f69b23015c48886f6965319c43bf49859652164a462c485118a215a2d5c2cd06260c12215c1a10b5618c205dc42b0175003600689848c3b003430e49d5801a27521d6c00d075921be006886e93af00344eb4d85801a3612218c00d0861273e00689ce904b00344124cbb801a32ea4a8c00d12a1307e0068c1e807b003401e442f801a10ba4d6c00d135934e60068d3880fb003403e49a9801a26a2492c00d124901ee006807a8077003401d407f801a01fa01fc00d007d2f4e0068bd2923f)))) (q (q (q (ReplayFast.packedGroup 6 0x24fc48c4ee394ee297418b82ea9dc31d3c12586d8827b04f403d4edf83de0bd276ec4e717093b6e13b82fa9db329f41df8a629daf0de41ac4df79bee1b62769c133027a3b4c0324ed58b22064c2cb4ed3849e01ea61dce6505f52fde5fb8c3a9da32b645798ec517b93b3e58186931615064e0c98e649d9b285c2ae8a129d9729fc2b48a869d932a241de8a9e88a717bc22984bd0b213b1e54883bd154d3b1654683bd15453b0e00981428e4b3b0c392872316093b0e583872916193b06538831714ad3afe12886dc9d3b066474e4ebd93b639525acc78f1d7a2d641fa40f981f2152a75ec78f07ea06540cc854a875b06541d64ebb94ea1b9453b4eb98b7a019275bcac9159e276c5634eb582de05c417d4ea181063a82759c0dd141d3ac634c8b129d5f088c4434ead8ace154c50b4c238fd2308a755c33905f13aa60ca8191015e01ea753c37906e6292a752cb090d42290a751c22305ed0a7e156829e9d4302141fb4e9f897a114a74ec08303222e142cc4e9b9b620bea74cc1910b253a5e585869916293a56538832114393a4e5c68e850b213a460e081c69d1f088c6424e23859e388a72ec55d0aa62aaa4b6c96d14c11146258843508a134be72e8a831a5e283a746c2cf06e20d52745cc1915b93a2655189db15413a1e39487d09d0b2e1421a807e9ac7358c52c4e8394f60c5c5304e818cae2a3273fc43308d139f65448e7b8d4a2a3a73cc34505ed39de585869f15792cb6009801e96432c845964e759cea1e8c3cf8a8c9ceb2a4c3d38b109ccb02ac73249a5934a2a443d38b0e9ce72adc2b28ac89ce3094c0ea4e6f87d60fb400a4e699c9e39a2736c2ad054a1b62735ca450d422c2a734ce5b162d399e3fb8770878b0f145674e6582c2050a5f8c2cf17e108760ea87890439398e2828ad314d6227c5284e619596141456d4e5f97461f0a72eca830a0a2a02724ce491589396e3cb879f161d39661a18d968c931fac3244e519ca22c4a72bcb1715ba17a457b4e4b9c962b5272acaf10bd22b5a729cb1515b617a457a4e518d322c225f3cbe715fa197457d4e4f8f2e1e6458840e381c62be2726c7c30f760e443ff4e4b8bd22bba724c5a915dd37d66fa8ad49c8f2aec34f8b089c8b12dc228449f893e0432721c13902da0daa6b6c065092226a20c7cdb11ad902b60c780ad01fd390658485a115c938fe0308063076532c63fb8cb0878b158c2a98af90bfe2b7a1e1c3c3078a2d6a443c1f306820bf2357c7f5110e1aba70ac0151c29252e3fb894a9c7b0ae41ed84269c770e9c38987bc9c7326145c285969c6f302c29949518b8225443dd870110de058c0b68e35930a165c5c2853890d70194111886a9c6729dc3588a669c6315c46de4e2f8ae238ac0688535097a32ac4ea8e2d83de0bf2715c0d11a4527ae09289ea9c5329c4713c6ab14cd38960c9836d19f609dc12e4e2386f20864710c8cf06a9338e6718a3c9be737cc56a446781da0c3a01fc467007d387e2b38565142538761c184049c372c543588abc9c331acc5224e1787a60d9a14fc29f0ee1385600980171205384e2768199055a0052705ce0b1479384643388269c1f1adc5574e0d8e7a1fb43f1491d802e004c00a891c9c171acc5834e0982de035a703c065089e14ca702c3371b59380e26e84689a6b15d46ea853499c71adc55a4c378d6e28f23b3c6050ecd30d62828b6a96db1cb461b486b819a0bda393c397138e0bdc0668be28b1316842c44223873e0e7403242058b26164409c849100c9071e1c181c708060ba41358223040a21ac0f2468b8f2e0efc345865f16d909b61c18797115624cc4a08ce3080a34d461a826d1b32055c3934bd988062f641744cf5873233d24b1c96314220c74506496386620c8453246538ca6258c3244a858f4e1e945424b6d87060c4c16687cb128224fc4a2888511222ec440d8305060e30d45b0826b05d607040ad84ab16d90fbe0d683ef01da066a700c7bf0f7637fe38889d49bfb2b6c6fdc69915ad37e634c8ada9bef095400a4df58d4a2b6a6f9c6ab155937c61c7838d00c90e6e1cd839900c937be3df87bb073621ba23fc47f0d99207617a881d05f5367e3f88d9e9bdb1a7c55643af8f962f341d74dc184e237020a2c14500ca06441cc8deb849a0d925cbc57d12562e5a34ac69514761a8457d4d7196021ab4521405980b235c26d2c0591b4936ce02c8db29b3f01646cf4daf80b236ba006c0590019275602c89d490df016443749d780b2275a6c2c0591b0910c602c8430939f01644e7482580b2209265dc0591975254602c8950983f016460f442f80b210ba4d6c059135934e602c8d38935301644d4401580b20052009c0590025005e02c8016923f016448f4cab80b232aa5f5c05917d5327602c8c9c998701646614cf780b233da5bbc05916ed30c602c8c3097c701645f14bb380b22eca611c05918451abe02c86ae974701645d14c0f80b2303a5bec05916f91d4602c8750968301645a0404780b2011a032c05900c92dee02c8b7a8e1301643844b8380b22e0a6f4c5651559379e02c803d0026005c00a803f0d21379602c85c30b7e01926f1c50d0bc230e26f0c3390c3b034430e4ddf80b232ac38d4dad80b207cc5fe867d097e36b26eecb15077e2a926d8c0591b61187602c8d9705f218746edc28102e20ec23afc0590e12) (ReplayFast.packedGroup 6 0xb545a65015898212e43ba48cd919a148a6ffcdff0f7d0aa6154821ea027130438f4b2d802a2cb2808c4910b721642474c01311d1232646588c8916b22d451a500f956e1ca455e500d95921ca4567500b8b7212242c8500984f60a0421250079d723fca7f6cfed0fc5401627f82229ffb3ff47f0489b91360d52493cb89124d281e2d48a069c430b543ce83731b8e0ee4710428d83e60a32801c0830036124c0a18598a0030cc45054fff82c6019260fc7e9183d3ff604180810ea93fee545869f14fd3fb62db8fec9e0b275c36785bd1e09346e3a68d1a9ff33ae43b385909e0b04cc2ca4df79bee3c1403e4923892e248a1d8cb7b04ee0ec2751c3411d452e262488b889fef0afc20f4e238f3a388a7fac74507c21f8a6e4c3ed1ee601ea022c7370df23724022876a9fe7164c3278ec38312057c7614ff1891201927f7c7370df23faa7c4c79d1f113fb62c98539032239927f5ce6d0db2237c33f475f8df61d7a7e4c7a71f913fa61db87e283c30cac0f04fe7959a154c56e48e9802a005c4744f6b8b1a3daa798cf31161d3f9604180850e860fc43f14c599d86005c62c4f43868e109a69cc3eb1a7201f2796c5931cca14e25e8c12d17a20aca022c0450c2e14026e4c06100c63cb2022c7370fc637247b780448ebf1d7c5be8c5498af12647a1475f80be1cdc3af827718ad3f8e0668e789fc30f8c30c87e281d703ac01d4fdf9daa14e2456c8ad13b52e0e38485c717061efa7eec14100fd3f6e06788389fb32a841938a589a0f04e4683818e9faf2bc42ac8ad69fab0c5c2504fd384b207527e8c16702d20bda5bbcb770f753f3e3f987c1085206c45f14fcd96063f2e3558abc997b066465e42a5854a0d9a7e4c2cf106d38d62e08c3101261eec5f18b7702c638d27e3c50514d1241600b89049f8b37c41ea842484630d040f7823099a71e7c6694fc386e20c9c2014fc1955a17a45584fbf87a63ef66f88f9c9f770b141a087f7044610827dccf6f002a1cec6fb4fb78fee2eaa7c7cf8d0ad23e3a7dac31714a93ece1a381b708513ec624c89229f5f1fdc0d78baa9f5b12446da4fab892205bc0324c7d9ee631f40094fa9831e124436e418f831e01927d3c1ef050d3e966f282049f4736c47ce4229802608a27d0c9d50f853e761b3836502723e727cfc78f14c936ee11183d31b760d947cec25100c915565be8204870f0e1c2aa41f984ea07e27cdc7f10f8106e60c4815f0371387e70f8a150ada2aaa7ccca7f0aca2a027cbc32f066228227caca8b0e522a327c9cf9303ea2df44104f9385021c040f689d50922373a074c0e900753e4606682fc8a37146c6a34ebb9d760c7c52086e5147d1d1e4418bb104322d3c37087469f1f295418b8a6e9f1b293418b8a669f17293c18b8a689f130de416783529e9715747a54f878b6e36f27c2ca2d063e298a70bcdf11c2d3e0e1c68f8184f20d927bfcde50b253df655585a91561116e55d845b15b91dc63a1877087330e645be4f7b87ce0f9400a4f799b620d9a7bbcc090f953dd62c98591027212340324f7382822e344c083670b32379475c81710966177266bc38d19ae3cfa7b3c9211ece07da435c34310d53dc600a8017002624742ae88f497771cec5dd4cdb9cda336a75cc5b91d7132c62b98cb098a331440fb4f6f892e1ce436b4d7787aa35da7b6c5330a7203442bd4f6b930237927a8c493002d27de03189f696a33d442b18b509ed30a041da4f6785020da27b2c017027e16627b1c7450fc5264e4c98d929df3257c77c4f3393aa3cca7b0c64708493d3e74d82751e9d2d5e39b8b569ebf09dc36e4f5d9be20da27adc6b114fd3d6655a8565158d3d5e126836c9eab180430280169ea729bc2d48a689e633cc45794d77857a109261dcd7718753d46555856915853c8e79187c89e9f36c41b24f4d84220aba7a5c50518712cd659a8f49863a0c7c5174f478aba2a627a2caa3180a29d27a1c0531a9a3ba400b4f418b22164c258813900c93cfe12681d49bbb377453b4d1f8fee347a79ecaa1077e29ca626cab5152a31345334f3b9e4e2b2a6f5c065071a37aa79cc25906d93cde1c58e589e6b2a7c3738aa29e670bec08b82f49e6316a45644e719ce20052797cab50aba2b5a643c38b08b2321a324c6030c913cb639b8d6c9e573b5471c8b851e53020c7324f27962616a457a4eeb9dd62c22620cc4110e13c0e4388c0717293a9e7538f0314913b36766856d0abe2ab2792ca7f077a2a526dec5751b793c8e3e68ec50e523c72790c5ff0b21105617c841505f53c7e111834105e9364e6c98a929e3b2a2c1de8aa09b2b36545674f1b819e34d26a6c4971a990a5624b82949e332a1c2f48a829e2f29841938aa89b1f363c5524f15866e0bd2789c27d07650d3e69a834e9e23125c30085909e1f164c2cb861717093c361ac8f0b86a63c260c0812c9e0f2b5c6338a1e9d5b3ab455f855f1429091e1ac83550522091a76bc79d1dad3c1600981371dc20192781c38314f93c065338eff8d3e29ca77ec6030fd63bbc77dc7370fc534060b18d009df30d2408c4ef794ce30e4539497182da25c2237c46f13d93bd654e8b4314dd3bce56985a9157d3bc62108425068e333a777cb851dba185c3f14eed954a0ee453b4d2f9a5e298a054c0a900753bae2d48af09dd31b5c15386dc9dcf0c5c1968a0c9dcb)) (q (ReplayFast.packedGroup 6 0x82c0b182fa84171e541888d4304160aec11947d58e8a1f543b54ed58a7214cc76a857b019e4102787c7851a6f34dc57d8e6f8d3e2aca69bc6930d562ad23edc7450fda0af4631446d9a6e1f6c3ea81130c06185c354876b0e1a2fac09c846d1e1d34de08986170c061e143ea87db18c6186434a82bb11e925463a2858b91d21a4c46e446d8c2e04e40b68597054a419c24e41498d262c02089c6130c062cac3c28b4b022637942df81490f123c04129903b1dae2544111903684a72d0c5a24149822616346f28617029239bc7ab41498f0a184c30b846d1696044c2c58d370c322fd4839801282272d2c309860316561e1412981131dae113c71c85350af61f543c4908319ae088c0a45083965641b434d9081868a36b27c0cb431541335e7808951862a1a643efcc4514b10c5618a8b068227184c301895104a62cac7b685390a6615ec0898117019e1f543c487df20da310e2118f13084d094e5a586190c2e1e144a890811b0211342278e39188604e40328bf503d600541298e6f19ae19e41b28f811a6142063c286130c063db43c487df0faa14e4299857b022e044c595906d084e41fc15c869aa0ff186430b88f492a32d2c3ea8950801b00343df48f591ba1a7c47a507d92c61e5283dc6b1156541e63ca90779f1a1aac7604e3596261a9458047e58fca38d283acb130d622aea839c3eb1ed50c060d58300a0e33db4837cb2b20db2c8c3ca506b8d561ab451841a183421012834ce9b072609d41b550678c2e186400b50658026005c01c5063837a059c0b585349d672a0c7598a62a0c33b5429a505f8dc20a7a787cf0f0a71417634c8aa081ab25c406a474b8e961b7a82dc5990b220594801505981023722647c797191e1f2282bcaa7077e29e282aca6b1f8e15026e4cdc906d9414e12886ff0db11c8e55c8723156d36366c68b029a5301846944d87849a0daa63ec2a518f9300e2f48c031b0d41465628ad51606392c038504f9be2108a807d00f15693e066d88f810e35413632e86c8898712342614bd5859a2f52825c4fd0c021dcc16184111d72193a824c7970f9a301c66e504784ae330a23bc79708ed36966d2859297771be45dd4f75971a094c1248f7500f9373e111839d09221c0c6e7504584a2275c36e5043808e08ea820d03b0cee12d40324fc79f8e29aa7bbc7971eed081675c8204a07f1c943e5503d82fa101281dc67d050619da81ccc55027e3dcc79c807a98ab02040418c54a06f07d417d500d81720bba4fcd00d158d1b364bb89b713f21b3281ac96f135e27c436650138576084411c42a5854a0daa7a2c7750ed60a841634f3d8dce296a798c7b119ba3cc43738e4899a7334c79e87cc99a7334c7a24e0b97d619da28ec51d05d5218e43181e48d371a6c7054b5d8b322d742c944a1862612827b2c1f10cf134c614283b488ab12fc22a4b838502336a1cccb83073131ce63987ca83b307643d841f99a6207e27a5c4970b2d37fe3908db89a73355469c891c8fc314143f04d55970e00547378d549ba3017c0fa8b409207310c4814dcb9b6236cc17b81f5019a01920c7c703031d37264c0825c9b0f17a46e84bb5859a0c4c5da84a487331eec1cc87bc977b0fb46aa4b87977a05045c34d55827e3ce469cc0810c3231546e44c5b87d60fb43044c5589323d925dec74f04ae34e424c86de895b27dc80944a58f2e0b341df8313095910ae3ce87a3162d0b663d182d51aa90b5e2d48b9f1762372c044429d83e636bc11d8237053a087a0d1c7e51c762df46ff8c548017153c330865f0caa1df43bb83730b521ec44998937112a30046538089177a316c7a5885b1b0e18bc04d84a5001502ee2a785a90a0a1e744388933126e22546008861194e2ef40448c5b10b602ec16c82d7085618c440181a3107602f2819c7f7057a1be439d876c808b1fb40224bb58d162ed280cc8df0db1318e3b98c630ed9246e0098017123523d60098017002a23d248dc01512353fae37c8e6c9fb71be43f587370fc61b5c2288fea9c5f0eec746414580320512712c623001136ae0cc8e249b330d1471745898a0e1622217c951085d1ad63f88e3b193a3802357c7f50d5e1ad45d14d079a0e019263ec14118f91a2e01a868a811b02346cc4149868640620a2c145029128a60f98daa80531f1c014445f88be28a26bcc7a31af138960408e2497031b4c5c04f4f8aa637a2782c6051e093cae0318f4e9daf14c47954e9983323a625d6c7a1175916263cd858893a70b3c4e94bc18ab62f0271ec5751fb534e63a78d3884630afc1184de3859e3b5a5f8c79d17e10fbe30783ee9bbf0cec71e4ba18982377a2abc5571bc5104e2098ba093270d444c94ff58fda3fd2590c2db1641125604284949af710d46bd4059850a0162818c2cf0b521e745a68c8ca05f1c0433c419f833e18c2816c5e919a53dbe37c8f6ea057027412350298e0219dc80ed01d0cf13e4e3808f930cf135e61de8b951af23a32783cf0714e5409e3ba8d130a011a761758fc911011a6e34e86a30d36290234ecab90d3a28c2812cdaf03e608ec11b82b9043d408e0f98f14989f14446274daf83da36ba810c4bd0ced407e3948d47127e13da80ec45120373ba446f86dc895b218413640d7895a09b2055c0ab02c2035a80cc2f7022639940c884228c5729143158a2a96e31e045b882f6a02f) (ReplayFast.packedGroup 6 0xfac58d82a305361e2483e8b9b17c1318606a8785198d316654c8c43968629aa61dcc19154e0c7453c4c1da0d635ac51d4bf58d5a28ca5f0c95f0aee36fc0de815f02d20d9a158c2b114852f5e35b8a4096af2ae43558afe94170b0c3b64111884a04442104437886e16624d0c3110f2a2c743498fd691c70aec7a648bb8106125c4fd481d9dce337c50544e38d322372246c1f1046510de271843716b9050e030848d00f6050a253c4a7094618ba229c29b11bd0e761f0874f0fc503561ce80d5117616dc5d38b6918de1644248861d0e6e2d1440e84530df237dc471495197ae237245dc39d01aa187439b88bb13422f844a886f91ede01046e88cfd0cf21b645ab8f7f1bee237a5f0c083168a170c6f285bf19ee093c280876f04e609f413d8b6f190a01ea4a8c9a10c3a22ec06a8737073a114c2e18de519ee25441278085092e416c03f86db0196237c76d49518c3a03541ce88bb08a6170c67b8de50f0a25442c54b4598de16442c98491026633dc76949a181aa187439b88bb1e1e1be47b786a90cf21b643b788df057624824a8cee101a9114e63784531e59238e80c8678917703541ce8737103b414c7d247e9996a36a2236cc4f11cd0e761ce86030f0a186430b846d0c391f963f484308c3b32d430e47d5847a3c32324cf0906b118763c28da889b70d8434f86a10df22ff4518446395422c245458e2114e510363c48d9c82271e1430981130d3e2a545568ab108c629321cec6030c262cac3c28253849a1a7c54a8b430f12299a126cf8103731e24539411395422b5c578846314b103563c3824d03721fbc08985b70b222e9c3c280d51fea094c20687431dba3b0c7f98f2d09fe1d9409983e300ca10941ce87d4881b1fbc2db85911fda1f8c8258b8486bf15d445d42538fde0f6409f81391dfa0d7a06ac24d022606e43c487ef0b6e16445d387851ffa035430e8e650a9a335c79684b11dde2e1411184db05ee103432740d58fde16dc2c88ba707b205043f18eef09ce1d5429985391eea0a842ba8365071603520dcc24d0f0a06e47c38ecd04a62a545f08a1284a73b3434f8aa117c2287a0dcc24d03721e1430e854d04a62a5460a8a4c84a71a7c7ec82528c3b16dc41c8ed70a6509e634c8b0c8373044c12681b904f23e1c3c482b79d9a41f20dccba7027e16dc2c887eb037213fc27e849d1ea20fac7b141b98fd62e9c2db86490c9e15d40dc42798f122c8c3c2825304f21a6455c42798f121e14591869f04a73cbc3ca424d8f0e0adc13c85bf04a6088c126878502262cac6f285c30c3a3fd43f682c3204e0a0c74787e50e8631641f1880508411f963f6877318c63f8426d89fa8c3b088c59587950d362c7c188888703de3c5414e80d1008d094e15b8785049a2cac13c85c10b7e37942e182530f2a0c4430e8de1008e1f9434a8beb03ea19ec76b82f88fcb0b040f7823a8c3b1e54188861d20f91f6e1b0863d9542132e5a18a72882313bc630425396562d141298f010f2a378419889a0856f09e43c28b2b0b7e37942e182b708221fb41618789204e2fac83c44118f2a3f64205c69f152a0c9c52642b78f0a102a126c2790b7e37940898785049a0f641c682b708220d9413a8f1f0d3510463c2811304f237942df824d056e102e3c484ca856f0f643f682c30fc61d0c2808f830ee9093659582790b7e379412683e920da36c4595879520fa0c446cb42af960a238c57d424d8f0a1e248368db11e560d94068824904ea09cc12680470c7a207213cc787056e0abc08985930b221f6c13c87ed0f1202b43f28ed7170a3bbc60e853508160b14208857b1003257c08c47e58226164c7b687d503223cb23eac7ed0fca164c3f187431d863cb429c8533026620f408b8c4284f31f6c15b82af0226164c2c882791dae17bc76e8b850962020c26d85350af61f546e8908100ca0b1c09b876f0cea30ea3edc785056e044c2c98591027204fc3ed82790fda0f641afc7e320820d7a3edc5ef1d263d045f587d983d619e23eacb2b04150d863498e6e86bf1d0c4a842b78f0e0abc08985930b221e1415b835f06c23b5c25887890a6a15ec26582231cb1132e5958cd686c31e1408985910b260abc15b835f163e3cb4099904086bf0f645c68139027e3d445fa8015091237aa15bc2af0226164415b880106be0d847778e9d0f120fc21b0c78506be3b5458f435f8f0a0adc40082af022616442c98b8d027e3d445fa801509ce1e243f1835f20e217bc5928d08856f044c2c985910f0a0adc58f8ed51dae132c2bd84b116561e2401581371d0a41b40f68f32805721bc032802b0f850ade08982af0b2616443c28139027e0adc1b0835f0f8621bc58f436186ca0e6c24488f4856f0d843a887c2855f044c2c88085170a020479681130b2202145c285930272410408982af1fea2d2a157c787022616440428b8504f32cac7b6820b8f1241b2089c1130f0a180c30b820b0b7e14046f285c30c3209e43f682c30fb61dd483388dd002600545f58d8a84f3044c3c286030c2e082c2df85011bca170c3098b2b20fe1d1415b8c630ede1f6402c8beb04f20a0c15787950d2a0c44108907920fa034417e420b82261e1430186190c2e082c236c7db11e9082e089878508da184c3018b2b1e1e3b5476b8e39089a113c30c861711ea180c30b85010faa2fac33a813700fa))) (q (q (ReplayFast.packedGroup 6 0x3546624613958e2b5c53985530fbe1e543528311063e186457d45dd8016180c2dd8cba8b17387c3ca45558f0e1e243c280d500161fbc3f583639bfa2cc42a9863d1bae0a762a98b5484a7343c2a98df4837306ac7a1414380262d744fd8013028612720d1c13f16b90386387876e80171e1c07081a304a6002c0dc874d0033125c49186df1176006412d41b98f1206e2114c12d03860d620dcc0d50016094c58d81a306c606e43c285550b1617741f18015120a3674832889f0d42325c11483410539177606a8b1b034606e41b1800b04a61e142aa858b04ba32d22c5caf114e6227c52c8795063e28a451e455592360f8c12e8b3086c706e406a8b1b0f0a0d8a1cccb4314f10d8e31e879520fa2c8c350908108ba28ba0dcc78901aa094c3c281b906c60f8c2c5436381aa068c3c281b900162c7c12ec7ed1df506e658d87da81c3068c129800b01aa06e43c480e11a721d3424b8b670b3227dc09c8b8900c903860d1800b01c21f7412e849706c61b7a12ec0e107da0f6406a8253163636745a18c5a81c3068c070874d1a362da402c8b891f3903860dc800b034640e412987851b3a005c070890483f32e242ee41b98016068c1cc85550fae33d20d1c7890f0a2ccc06a825303462afc5698a6b15ae37e444f8a51037218743508a3483730d8456b41a38f0a07e40d189a51666035458d825304ba184c28289ef037223345798a75113e296c30e8d6f147d2336282879514061974350869f119a29bc5158a630c3a40c452348cd940619742828f8d0c3a3e1451c82d50b52281c60888cc94072bc4539889f063e296430e8a3c83730d845f389a514e62a2c80b81b893df2c2453c8c19063e0c5c3498a4314be1874580461384a603545638a690d262b143098cfd0c3b0b141a08b9d043f36bc10f461381aa310a12ec9a516362cc430e85051ca2369c5838a77163e3c9c586865d05aa31143ca8a03119a1b846118eba83f303540058b1b03462ccc3c283d91ee6094c66b825d0fda1f8c3a189ef03f2184c33b41f987b2035483c838b16ca0d9409c81f9190d27be06a8b850b32164409c89ee84bb0f6406a8c4507162d941b2813904ba2c7a622ca77188a297266bc0d51636068c599878500160f647b982531a4a335c1c58b6506ca04e412ecc8703da07d412e4cd78eb6335a692c75b163d33f66b78a3299bf3184663c6b11f193216535831714a1318653b831714b90dd6401880b1046215411f837518b304b41ac4c439f161e5261dca15210228ca599c7891665308e21d8c1f83e619ea607cc3b15992cce06a8b1b18b21e1406a8b1b1666303c60f8a65182a291c3ca907d2102117260fc0d516361e145998c0f18322c8c4b190811e91303e31e8c0d01761a4c5384c0d8d262a7a5f6ca9f0d562a525abc6ab1575068e3c281a31846303c58f41a38f12068a4d0c27504b90b5e0f9834505e9068e06a89a105ae035458d8b3316ae29dc0d18be1964630625abcb3318322c8c18e81a315490b5e3c280d51bf6349c34c82d715412d2e05d8a769673044c2b18af10d262bba599c0d504992cbe6a48a5889972d5c352907a84a7094c00580d509963fd43c4878713432a6458d8c428997132c12987871bf1216e67086b31465132e3c282530f0e2b5a129c53d0f0a035458d800b09963fd412948058d3e2a545a18a668ebf36b452044cb81aa1e142658da90a7a2c6c3c486990f2a37643508311062e29046d68a5c8c3336b451e44cb8f0a002c29e80d51636132c5a546179cca164a309cbeb0e1a04e46d244cb8f123fd43ed41b983722c22264cb4103e2019222ec31d16650b5e05d8a72856b2a7c3528aa485130c74650400b8c32185c0059067120a184c48e8289081a038646e80d51236153c00a8013007a03843048699003e1a4c47487950d420c5c11484f5058a2e72151c7950d420c5c1148cd109e90a2600586170c32005483380130512007c39e8de68513004c00a8c0c81c3153c5a140bb863a3062022c3171831002e3c480bb0c261e1400580e115ae1a6456d80450545038622e80bb170e184c06a87850016307c1f08b1b0e9e177c26580e10fda0af402284bb0eda26845cd40e18a0a0fe41448e510b5218743ce87951bb22c7c188831706422ce46d782d719fa373c47088fb00e2243c42d862f0c620384264819d1096107c0a582b500c918766e68a8e899702ec3c2800b15e21a643498af5008a2bba22ec0d50f0a2b1c59780d50176002c3c28ac7008a3492005c0d50c262c6c3c2861d0bbe02ec5c3800b0f12093422e8a9d14ca2a8444f84db14951176265879509b62c8a126ca97168629a2005cb1b0f120934598869913fa26ec4bd8af515b62a945478a771dda2c4c005831d05aa1e7422e461d81761d7c05d8b870c2603543c28b1b163e3e4c10540bb8c26035458d80bb07c2187460787450fda0af425d876d100a2e6e21084271be2088c1428169076516366d68a32855f29f47e48a4a85471a4c56a41b99dd60aba089cd25158d02ee3c2861307d603542ef87850c3a044c0d182a3198e0b6c60c84c303721a7c55b8a9514fe2aec32e80ba83732a8418e81b889872bc434f8ab085471e1430982a307d737b456b42a398c2044c1f580d50c3a184c3c286190c2e34dc60c83111b5e0a8c5f6836506da01f46d8858d0d521c3422584c28547) (ReplayFast.packedGroup 6 0x29ec6be8a6a8d7f1eec33b84bd139d19be3df85d11b09196625f85328ca302141fa46098bc6016a253c4a70a4516263d2885889ef27ac12344f583ba144c47342a38e4213da06bc7090f85007e42586308027007c009403d877e0c4c16680d68073033c0d9811a803f23d43c58f708027005c00a8013007200f43ca8311003e1824328832f064e237445284f50d2608dc0f988e8803f0c4400b8015002600e401e801f11ba1a6435082a3174a229200fc311002e00540098039007a19644528ba5046e007c6ba84f5062e162232cc017002a004c18f85888ca3005c00a8013168616263c689128ab71fcc68e431b8c462b74512855b0635142e5f180d311d512a656785a9162d11061a08dac887b0e8438587f30f79105602c8171082910d602c81710cfe105625e84351ebe0192170cc5712050566005878914d902f64f4800b1409001e5d88b9f0f36141c6a287ad0a4609c40ac84a91046204402b8841116e244421e8007017a0b84285841511cd001e003809f0cde009a21ecb9f0a0e148c254879b11aa110421e86f70a1602f404f809d11ce1afc2c4450b973e148c254850b05a2200a30fc79b0c3d18f62f485e10c3f29ec0058a6c8c3b357c4a1461b84860d4a18dca25154e0c6c53c461795a62b742cf8ad08c273d4c53c431b962e395c5e08c05128222446008cd9063515562f48bdd171e01c21cecd95001615541ce8abe8c07364c4c98ed88bbb270c53c45d993162c5a2c6cae315d61b9c5734555873a3322163caa70b422a5a0dec085058d06264c085d906cd05a60b481890379138e1cd8366891b278c76c87ca88c73b7c032444593e62bac57b859d1599105632c86630ded0b4646882d10dee199447340d78706035a1f8c19707d7186c005861e846308c4032439d8a0e1414568423984260ae411c4363844638b4032429d83ce083411b40ff803603fa13fc4e109da194213cc2f71b66034c1418064843f2244136421d94c6086452342058f162caa0a1c4a7088903565a8879481572b3c6508af881532bbc54f8a7105122b12006c00d1c6d002e0a1800b0c060d8c0a185550156002c301878501aa08141ce80a90e6e09747f083d911ba3f6c1b040a98016180c1ce87890f0e03545658adb14ee0a8c1f190110152011452e42058286155405587890016180c3c282050f0e177406a821d0e6e1f8c7ed821f1ff23ae41f885931cda048c370836108c5087e37f89290ed908765658adb160e0a7453b42058bba002c301821f0e6e414c10240ab8286155406a800b0c061e143c387890eb609e4808839d07d61f7424684e301521a645398a59062e2012054c00b0c063fe40d7839d0f0a0354111842508460afc13d827304fe10541a1821d16de02a4055819a891b03543c28d26888f07d433c43eb8016180c06a875b0f0a1e1c3c48279073a3f842714363810a1d3400c84970e9a002c30187d3040a16647d88fdc8547005c59642a1825a091a13ccb3d20ba2cc418e8804843f2e1c3c28d55177a005c0098950829b05dc0a6844682871e1c10f855502861e14582890504f1087e2aa81430f0a087c56b89051bf1087e00586030aaa050c1b1821f0e86412c3f1421f86c61e240a1878505460fac6eb82a10c260a8c0a183630f5626943c283eb0c3a141432e800b0c061e248058c1906220c5c59b8223091a166c10f8f851d7630fa246c0830016180c30b82f6843f3ae458f82bf043e12321f5c00b0c061e2480580d5158e29cc58385530fbe1e543528311063e0c8457d8a3d143e36bc757902501860334801803886c70a8c00586030aaa050c3c280d50f123f941b141438f0e1e141f582a30f0a0a842aa863d01aa002c301878902861f5c2c683e31ffa06bc7f08c190622109c3b282c3200d050e0058603002e00540a1458d81aa332c06a8ac70f2a0d8435083110b1a3e2a3ebca971542299460c8be106223d246d68c0c8f332a84371c69f152918f63c2878901aa18f455f8a6b1bd22d0a31ec0d507f21f5c05d8f00881b0d8453942a38f0e155431e82a10016180c15189010f0a2c142068aa307b21f8c3a18278881b0a8c3c48a7501aa2b2405d8ad885471e6415086130aaa1b8c3c2800b0c060a8c4828aa507b21f8c2738b1f0b2216e475c8df11f060d9413a867885471e6415080d50f0a18f446e891d12361034304855305460d823ccc2a10c2603542aa86e30f1218f43cc890515962d2c56d49058016180c27e87430ed61dcc13f8eb90c9e16442c9815f1fe11e6606a891d123602ec20647558dd61bb441346e38f0a1e6400586030c7a03543728755120a41741ec87e30e42139c2c8859b0b723ae46528df11f0624d41b2890d047a09d482686e30cf22bea482c0d50f0a1e243ad8b31167e201660c8dfa8eab1d6c3aa880507b21f8a480c0170026005448048cd945e0ccc50848bb954a1ac454a480592362474206829d11b91f6e72e8de9157d184e3c382a10c26177406a87850f122c2456e8acd181e27bc758463d8016180c1f6813f1b4a16e42c9461380161fac3f39074855707b433c42a18f121e1c06a800b0c0615543c286130fb618f440283e11fea1f8c53b8adb05420aac58f8c190d420c5c5208b9d14b920167a788048fb72afc5658ff50faf332c126463d958e2b5c5838a730aa63fd47c046138f0a035434c86128c3b)) (q (ReplayFast.packedGroup 6 0x39c40eb81e905622e320dfcadd01fa3064566817d8aea20e2051c54909d2002c38086f90ff2063c0e785df0e0a275c38186e10592028c0df9049162a0f1434c879502fa2c2a0dfc00b0bbe1b840df830d1d061e5c3e6893f176223042358fb50c250c362ef813900161b8470b830d1e2e3d2c3cb87cd0b3630220dfc139177a06641b782a500262ee45a340a393ae04e41db8bbd0df21c0c4eb8705031e073c2ef870100161fe4274854905921b840df892d126e2e6465380a314ba298452a87970b52158c3ae87c8837f1ebc66e87b5095206fa051c6f90e06275c382818f039e177c380800b0ff213a42a482c902961b840518e970f2e33744968b990f92216c6508b7890b70c9c18b8d8f1f7e3762051c5df10b6337449689371732329c051485b80160f143ca817d8f1a3a0a051c8ef0f2e1f2414c885b13762bd479d8563182a18c4051817d1095216e3588ab10b52158c3aec75d0c5d0b2609c800b0dc22b2c5278acf0f2e1b4442d83b7178233744968b990f921c8436f825715860edc6818a1505922a5c19380d4859337c467081b1059210925e0c139177b0dbc1b3485b80162b3c52790490706216c54b49859e72384c3e946d18dc21b4c1b6836b076e0dbc8244549839e275c09c87050a9113a60c78701039e275c09c87050e062bdc2748acd0a9337942cb89850da60db41b58e43033220942a483ea89d3297c09c889f14f2385c1868aa717720c9c745430d8272262c0098cfb07ce05c41b686d311e9073e4eb8139039e246c0b88592839f275c09c8ba90e0a1c044918bbd00f601640b78c7c831f275c09c8705031e1b4c2cc8705031e1b444eb81390e0636c4152800b19f6004c5dc830d1e9613a46688dbb1d6a073c3488790831f063c7d4430d80160a5438189d71b623e8c683816f05ee0c343284bbd9246125c2cc816502820194243807a8bf314142a985f8927707cc26545e18f02158c29245ab8a7a188c2f085ab1ca505ae0b58bd7157105ae311853d127615da0aec16b17f905560aa815d0ec924ee18a855911ae1e54265831714ba00fc5fe48d78f1a29da2f5c0cf0b8614d22d5c00b15d115460688eaa89d7167c49d421f843e16aa044c5510bd216a404488d7173e22545cc88fb12661f3414c84d50f6217ac275401f8bd2235c5cf8895173217e447d8cb9196e0a6400f4ba584da0e0c6824b0f873e107a31ec8a50d210c6e18d8af6875729bc31e8a6a837710a4210818b03750bce0b6828105e60eaa575ca5b0f3e29824ccc99915d62c3a5cecdef19561c5c6d04b8d859a0efc5ec4aeb8f4a2baa5c3c74d0e9e004a23fc48108fd2dde2e78ba296d32f4c21443b98772263a5b3cbe7150a239a51eca31146a30e451e4b5d84ee2dea439cc310b962ddc4394b55810602043ac40f3815e01ea01dc0f300752a165428a8d0f522b9a5a5c3c71d0d2cfe0db87f708512cf615e83e1084d22e66a0878d117110663b784190ed52cee51f86e7147524d62608059126922e645c8a3c87470e8c64e4b378e4211da1d1c3a319152cce2e58f9a96630d147c84b2d8fea1f0230ec61d00b52afe5288d510bd2002c5304a07940e0e9c1d4886f09a5281e3f389fa9407033450144d3993a134a501c33905ed27ee3de87bf0e2e32724fbc0c700f5111e38b844693e730a47a244678c1a119a4f7c4ed07d5119e3078012867f0cfc23344538ed61db427e8d7b08a61b6a4f4c7390e76004a4f1c76700a519460418650931f0b544dc898e939f1b6427386dc93872f5460249a58332004a4c5c3e51a2d254606781710a690fce041808507e525261b5836503220fd2462c4c7118924ee2f18c78926b0d9c7c1816500c924a6064807a924731bc5c6807a923b35cc5ef837e923709641b549138e620f243e5490d8cbe3582482cdd51c0d240e3c58ecc91d319e433b81f5089e019246ec0d30b9a14d238fc71f16a239747908abe8e3f2d4472e85651e422ab232dc3d706c90a0e0b5828313ae132a232c3d700250a0e030805f073e0334443871e82d70a0c23283a106820b143f98be3175605ac7e744658742119444384ca88cb0a0c066886f09950a0e1d0834108ca0a0c1d0834105ee119401f8e0917d10a0e60d82f5018e0a0c03284c117d112fe513832114f511963fa87f3007e1e343c584411d5a118c3ca86a514ee0c84511446392923a543ca4239944e29ec56f8acf0642306203ec2c5046500fe01f807f097e2cec1a088dd01a20bcc023865b099500fe1a082f705ea032c0f3803f00f701ec03e403f80fe12fc59d83411b2e12d4260853305ee032c17a81e7087200fc023823908ca004c2658faf0af501fe1a08cbf0446118a03ec07f00fa004a46ec34105ee3a8c02c84bf0a71038e46e873501c61dac47486fc81c723a43c5878d14f6240c3f98aa9063a038c3ca490391d21ff446e88e9058a1cd4480c76f0dfb189436b44af8e6a1bf43b784af0dad23d6099859691d31e3453d88e90fee23d2474c78d11d20b1453d88f595522d0c55e855d0f162b7a474c7350eda237637c8fcc916f37c41eb8424914b1d0439f801290eb108c2138d011e2521662d187b284371c2c5fe41cf839e086a402c0d10aea21ca3efc93b145d1f766f28fde806b00cc01a830913210a663e482990f991f5e1a38bc28ecb1564318470990ea201c09482468dff) (ReplayFast.packedGroup 6 0x2a343738a8887f71bcc3758afc879f0a643664389914a16cc3484143982617ea078c6b714761eac2ee895b0dc21e545a18ec11e6a03c41628faf0fee050a185c7ed0ee10b8e30a8611002509c63b68d130eb1090657d86e71609081e1618dd4834b1b844ad83dd0fee36e40d241858fee22946b28184839b0f8c70641a58d6e2cea0c2c8a5002605ee15e876c82f3079c03e4155897214020a1d0050ee903c61b08afb15fa1bac37689f112de26bc2fd87970f561e9c08380430b5e1f244118b6d196e03c2021c7ab182e1aac1b08afb00860c74078c78d0bb9010e2fd89410d5625bc08385af0aba1e9c4a18ca708de2bf43aa881f0dda30042d685a902861eac1b08afb135e24fc48486431122167c2558c170ece0884188895b0dc22a7c16281550202010c0788175114a1dbc277863508f205ec0bc84570a861a443c081fd042a0c2c2ee40f18dda204442f8057118e208c2d6879716da069431a80f108e61b342a0877d189e09042414155808e30ac2314107982e15743d385fb0f2e06144a0893f128630045d88ca70d561ec423784d50c5e1d94239896f04e20ffc0aa85471022041c26641858f56305c3b3855d0f4e17ec3cb895b0dc21f343e48721030a18bc3b284ef07fa1aac54f82c50edd06163cb85fb0aba1e9c3e486f50f9a0a643d58c170ece23f447d8ca7112a30045d886ab0f620d8457e89af12de27c457d83fb0d7a1aec54f818506fa33c45e48a890e3e33843c68f3708c5061637583fb04e21eac3b382210f2e1b343aa88231aae0e241e7818510da313c17182dd040e073237ac72b0d562bf22fdc5fb15dd1b363da8afd0dea1b323dac6ed0dce40d23d3c53d0bd217ec72547679ae21d7e59d86b707b917ee3738af2830b17ec0c2475d95b21b9c56a474b95921b9c56243dd956e1b9c55943db87b60f74009471f9e7a295a381ca210dce2872369c7f70446108c21081b50da30b0c032469b88ce1f8a30dc317059a30ca309c2c51b721dbc3fb86248bd717dc1e087cc8b9f30545244555836e1fdc3eb454f836e0cf421344d38a9e134c1e2c3c51509153e5488019001624aa269c5eb15261f9c00585550c2632742e7854f15122e44269827705021d3436e84350935153e2f58a930fce153c73d46138bd62a4c3f385550f7517ae2f587f10a9117ae2aa8d3d0b761eea2aac70115121bec73d44d3801624ac548854f09a61c0473e44d38cde134c13b86d88a9f1cdc04985d1193a2d7433745498f4613a226dc5c109b513a67ad8a8e89b7397c3ff87ba89af135c147882e804f009c45984f889532f943858ba30cf21f040f88c9c88572d041cf8b3086ff2a243558a7e800f2e7c003837e878b002c73a43758432233c7c4433385aa202c40388330786186a18ac03b025e03ca186c5750a6a008406242e18f4e0dd2164c00b16b1087e189821e858f396c79840c78a7a031a158c54f0aa90a0e00582e084ab1e7c5a542178f46244a0dfc13b20b1050626d8cb481f7153c07d40cb8e6a26a203dc0cb00f504d609a807a825f04bc03d413b827601ea07bc0f700f50306060807a818b031403d40c3818601ea06cc14100f5026604c807a8037006c06c419f942a28646a28a24831f0b1c54d417d8b3a067a0b5c341161d057e2b28aba826f2b742ae8aba8193415c58b40c79e0e3bdc2a18c3901ba284a00ac0150f1a031a00ac015018f032437c8cb514521a6a00ac16b002a1e2c595800b0df2386c06486f90146031c3ca8a631f0a0c8418e8a0f050629f2063c0c90df21c143818795062238cc190831f063a05f406480150d6236bc063892d173224643c58fc0818f032400587010df2005405180190e0a275c37087af0f5a0dbc2cd818f08d6031c03d815f1555031e09b80c71fa205ca0c7ca9d14360a0c51c416b8e021be483a40c9831e06fc051878d001600544eb816b14de2a1c52a8443062e03243ca854d0bd505ae0c781bf0f1a1be44eb82170bd615342b88795190a3e3459186b102d5085e37c887f01931c140df8de5031e005405180c903d2083c3c581d50da615ec83040c98e0a028c0df815f1bca063c00a89d700f6032429a81cf8f1615ea0dfc6f9195200545a8818f037e1e54358878d1f1906fe00a86f915ea2b2c44f88d6831f1be43f441639d72278a00ac0150df2058c18a417d86221d7c1978333154a21ac5114163802a369a07ec13700f502be6d789f705ed006621589691521005637c80af0032125c36980fd002a085c0ea81e910fd03f600c87050ecd006605787051d72028c07e816302fa180400c417d80a600520b1c0af0e923c1400a40fd84aa1d2a057c7051d72028c4eb80fd1c7a057c03d813701922e9c58c878d133a02ba0afc499089a1f7207ec7051d72275c07e807b18de12647aa85970e3e058c0af878d01461c1424c874b1b8a0a6c651879481fb1c1475c8f1113ae04dc2cb86cf0df204dc75c85930c0a004c2ff801b08d21a44109887e8147073c0c789d70272002c38286f9014617fc75c86050c02004c12b859709321b3c661898b1c8616cc0df8b1515be3a0c158807b015e03f460c817d159d0ac673881e91c3106fe0e780a30c0a18044eb81390e0a3ae400985970932095c3678cc30b661c0c1528df106de390c4c585ff031e1c0437c85df0da22c4c52f8a79154e2c840df80af00f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226439b877d02f61a6a27bc1590fd6220c1bc82db0cf2075c48a84f70aa71fac2a9832d036e28822b5c7370db1154e16d832b062e0cb445c8a7514420f7c3eb417b8e8a05ea27bc7370db236e4490448389ca35ec33f41fb858a0cec11d41598ad6002c4418bb10f3a0de43d582190f621b8449e84f70d8a2b840ac86e515d2154c00582db06560c5c193832d117229b42418a19058a0f7c6dc8d1303721d140fd415997621e7400586c515c233c41bc87b10ad624f43d5844515ce1bc40ac896717621e741bc87b1043212ac37080bd1132220c1678b4f05d61d1c13780a1089e113441185ad10a21f52378c56b00162ec43ce83790f621b145708cf112ce086425580bd11060b3c4738159169e0e143ae86b31b21056618b81588d8b002c5d8879d06f21ec42b5893d06a22e5c36283170f1229ba339c89913be1b043b346178b06144c0e18de289ef0de45d8879d0f62086444184f7169e075c005856b0ce513de1bc835117621d7c5cb896b13561e743d885a500161eac10c84ab017a22641678317064e29bc54e87850fda1e3c5788af50c2e243467286f10a1a20ac473887b0cc213da3afc7ab00162ec43ce83790f622b843af832709061e143f6876595ca1a6634c8ae88ebf002c2b58bb10f3a0de43d8821911062d3c0eb8673927a1b8433c456b8016220c5d8879d06f21eac3af876515c208643d8856b0fda19cc241456b80161d7c3348bb10eca2b8410c80070e6e1e741bc87b10ad6166c37088990dae1dc43bec3b71f1208f436c477180161f8c3c484e514da35ec18b8e368ecf27ac1ac476580161d7c33480bd11062ec43ce837906a208643d88955172e001c25585a5135625ac39b81e1104e28e427a8a9d0fda1d9227ac8830f3a0de4167832709ea311a3b2c6e11b7113d659484f48ebf2ec41bc835104321bbc57a8b9715d11d761378e1106511d66037812c88db079419486ef137611b456d46738ce6311a3abcbdb11b502f6027804b00d201ac0268067017a40d43a5c6ab13b902f605e89e111062ec43ce8379059e08643d886e10b361cec29a854d0f2a01ac0348067009e012c026831713a227743c6871e8e7702c429382ee8d8b2ec410c86e10d891c7e34f89e68e0727f435889dc8d8b220c2a9cb4f0a4f075c33c40bd976232344418379059e02f4282851f13ca0bac3c7831713a102f605e82cf06f216845d882190dc2220c5cf879d11ce1b1405a82eb05de0c5c0eb867113a227c43c789e50cf6154c29346c58f3a0b3c4738bb1043201a4033804b11321b1442a8877025a072c6f146c58f3a0b3c4738983128e0134441837910ce0ca448a831713a21c0c40586610d891c0e32f86c58f1a27d2194c67111d902f65d885a1017a0864034806700962264441879d06f20b3c195802905d63e245f880b50a3e04b4473885710f2072a039c32906f202cc362807309b31adc4cd44318016269a17ec7f5086107d600581f509b207d400585b7159e24bc55e41f5801607d4741878d1ced07d6188874b05fa07d45be87030e3e016481042fd8e760bf23a5c16f0e9607d403284c120411d2e18882f50e77016433c471f8e0636c402c82231bb619e2381c31105ed1bd653d831f14891bce12480d10a711bae069886e8bcb2c943ca417d8bca05f210ac21504651b9e0b8816d11ea126407946cd8b6e04fc30285928ccf1cec36c824b1ad9194e57385a11591190e46f80851af507ae0f580648c1f03441e045dd89fe17720d3c85d034d17ee0d788b68bbb172432945d996f6246a2d6c6d90dba139c24d458d93621d5a2a0c36507ce0f9400944d5818603ca266cc711715120e54d859f154d11be39a86d888c719a44da869307ff038c58543dd87ba0a942c9859709ca004a1eec13f17250e161c286670efd0f3e65a878d160d0f0617c81f5104a0bda1dcc0bf000a40aa1d6c3ad049332ac1d38248875b0eb443780d3075214e433a82fa875b0eb433f81f30fbd0eb62278fa0849332ac0fa82fb195607d42ea886f0a6219fa120c5a5104d07fe15683ac839b06bc00941a583fe0ee20a1c3c1207903c619c8d96800f0d840038240808713f4185400787ba001c79a87ab0f1a17740d28b42800f07342fd814307ba1eac4ad80070e7a1764021878d0d5603c423141cd8f56256c021878d0bba1b843fb81af0ebe0b143ba84ff07ba06943ca8311062e10a4111871e834b15742314007800e06942fd41078c1e0732003c95b0dc21eac00385d90fda36e43b340078f56001c2c686230086020c3d5895b0dc21d9c162876f0c4a140425c8052800f050c311804301061eac3c685dd12b61d6c370859f0f2a1d9c1908317058a1c0c38f876f09de14041ee8079096e041c35588fb0eba26bc4b789f11c56001c3a5404392b61b843d581850bf6010c2c6859f0f0a17643c5875d020e0f720a1c56907b9010e370895b030a1e34005814307fe118c3d585d90bf617745b1804307b9050e00586e112b606143d5878d0bba050c1ea8013098a1e2c1e7875c82871b844ad81850f1a092438f814308c71e2c3ae41438f56177418b81428493002c370895b030a22943d5878d0bba0e2c5b2836502721e2c3ae8249098a0f3e1ee87ab0bb21e9c72785fb020e010c2d783ce8493004c1f582bd04923dd43b784b900c90fee09f8b64879f0fec67683ce87ff) (ReplayFast.packedGroup 6 0x1e741bc87b1043212ac02180bd11320b3c41d884110a220444aa826906f62c0c1ac83cb0b0604b20c7c88306f22454196879d059e239c5d88219000e1ae4441837905de1ec40ad84ab004624540838043017a226416d818f135e2c0c6c88ec104d20dec3c6835915f60274330865f101a203c42b884110f6072c0f1cd45017d063e5d8879d06f21ec40ad82190956008c05e8899059e255446888111056215c420887b0772091c2d0818e82f7041c1bc8883122a0c5c53b83cf020f02f444c888317621e741bc82cf04321ec46728683095605ec28c81e30b4a0a4448a82ef00462044415884110f6041a148c1e311322ec41bc8ce50f3a1a0c3d88219095602f42d28025105621ec148858310d20b3c194417b82f6078e5d8875b04321bbc3ce868306f233943d8889903c620a415c81511bc60a440e18ceb10ed0ae60128bb104321bbc3ce83790f6212ac3418ce5017a2264167881110561d7442b886910f6239c0f28291014e070c785418f97621e741c383790f62086444c82cf0a3e02d4473812d0302063a0f1cbb10f3a0de402187b1043212ac3418ce5017a226444182cf05b62454177832d0046056c408882b104e215c420887b0772147c05a88e7031e072c4e08e830f1a353c58541cb87920f2c0e58c58831f3e245f88759039505ee5d8879d06f21d6c3d8821909561a0c67280bd1132220c1678d450b4a25844cf88111056209c420887b1052015c48a82ef020f0cb41dc405797621e741bc87b10b4a086425580bd11320b3c30b81e2808702f444c888317621e741bc87ab059e002c021817b04321ec425582b905da2d3c175837704de2044415885710d221ec02b818f020e3394148809d07660e1409643b380de0eec0acc8f11f11041e5748d451595015e44182cf17620564021817b05720bb43ce83790f620ddc05e821909562d3c13780571222209c3118519021a0ecc4dd8aa5020e13d437b43b397621e741bc804302f61ec4441815905720ddc05e82cf05da08642558b4f04de188c28c810d105621ec434889919ca0a441c2c5830653239c359832885231e741bc82cf06aa378c14888f085730c9c45d41e38eba239a0bdc1590fde010c00580bd11aa22644418bb10f3a0de4167817b03c60bb45a782eb01620ae423383850f121e143c383b313762ba453b8b0715b6243428688e7038a195457f83c30e9a1f8c1db877d1f122fc4370826710b227aa1e1cae90a1a26ec0eb879d002606bc1ef87b30dc209bc33f87091af61b7411e835306b20f0c4f585f108fa16121efc59b0b42193c56585030a710ece44182cf05da1e745d88683017a0de43d8821909560ddc02b88f302b2188c00583b30b6a29b40228ad087671e745d8868306f21ec410c84ab017a220c16782ed06ee20ac43d88111082166c17580b1113235141dc81010f2a153429a8eac870b056415c846711060de4167879d176205ec0f182eb01621fbc00587b10b36194c1af8b1905a33b343ca42b991060de4167879d17620564021817b03c60bac05882ed001602f444c82b9161a2b9c10c87b10d063514255859b06ee194c408882b108221ec58c83b90c722b6215cc08506f21e745d881590086078c00587ab0e9e1e143d882b90b421a6472042b98086002c5d8879d06f208643d886e10b361b5c6bd8e370e8e2b2c3778ac483c71fbc16d8311065622e43d881e308ce0f8415c8427036e1e2477341e38b360c5c3f7800b05b61e247738a6d06be35147c5417b82b21fbc0218bb106f21eac16d835119ca05ec188832b062e0cb45208a7714460f7c0db854f10ea108c6ef82bf07de0ecc23380130d3605c4270864e82f7002c02183791762339457489bb12f6220c5a78107817a2ec43ce837904321ec42d281e30ea9010e0ac800b017a220c5d8879d06f20b3c3ad82190f621b84255817b020e1bb402182ed169e0bac1bb875500ae24441c282d109ee269c6a2899e89ef1e7416781e31582147c05a85e711cd0b4637684ab0f3a000c16881e30a3e2b021c2c15917620864370817b020e01cc021c7eb05b60c4419588b9058a010c3b6874500260f8c6b440739762086428c86ed06f22dcc3ce87b10b3612ac31180bd11060b3c1768b4f05d60ddc08680b10eaa277c29a88670aea078c001898700e607920f1c4ab017a22643ce8379059e13dc30b88e682f7078c0bd8bb10f3a0de43d8821909561d6c05e889911060b3c1938c4711ce0bb41758377070a2ca40e288271b22351c33186c106b2027440587851365078e0bd8bb10f3a0de43d8821909561b840ac87eb001602f444c82cf12b2265c54d88e703c613dc55186d9047a154c7f483528aa70b3c1bc879d02b22ec410c86e102f6078c05e87b1095625644cb800b1536239c27b8aa30dae1eac0c7859b0c1a1e246bd8b211c6d13de3ce86650dda19ca0f1c7370e7a2a8c6a38aa082f7002c0bd8a9b0a1a1e1c54c417b97621e741bc87b1043212ac0ac8623017a226444182cf02f60c9c62382ed05d60ddc137851f021a209c4cf861682f714643c381590c462ec43ce83790f62086425580bd1132220c1678327188e0bb41bb826f021a209c28689a30c2d041e0ac800b017a22644418bb10f3a0de4167835109ee05ec0038ae7136e25dc57e85530f662d3c2d185a503c6209c30b8b67020e06120bdc1590fd6)) (q (ReplayFast.packedGroup 6 0x226404c833300aa08242c182e0814f010c0838009162a02841bc802303ae220c16782eb157a02c43fb82c500ae088401280bd11322e7c0db83470aaa063c11983b70b663e240ca81c304ce04740f2854d0aea15cc4348acf073a10fc41540a1808600247e5406f91060de416782eb0086041c0048b15004622643ce83551bc60edc11e81c304ce155451380b301722b3c05081b5076e155416281d7157a011c11d833b082e29ec0378adf0ade1aac581890517d60a1a050c88305d6155451380b9159e02cc05887f7058a2ec4213833b14f6026616281d7013201bc56f40999632166c2e687b301322d0458140998cd21a4c1ff800680df289c06e855f0442270401281d7157a011c11a81fd0612224c46582d310061aac43140578086041c0048b151132220c5d8879d06f20b3c16d87b106fa05441bb8af906aa0cb478b8e83076e0ae4513400997621e74004822100de0e1c02b400997621e741bc80010f62220c16d8e251a8600240b1817a80df2ec43ce837900021ec410c86e10046226444182cf06a2088402b85af02a20ddc2d283551bc60cb459083271536070c5088a97132e2a742ba878f153202dc0e58ec880af2ec400082190f3a0de43d884ab004609bc01280bd11320b3c408875d10ae239c03683cb077a265c02b8003000a08a2036cbb10f3a0de43d8802311323e245f881c30b06000a000c09907f2008c0eb889911062ec43ce8379059e0b6c3d880a1000216bc0a8837702c60d5445c83b7058a0bb4148819f098500065d882190f3a0de43d884ab004609bc01280bd11320b3c40888271056215c433887b021a0024110875d11ce000402b8003000a070c1a98359079604b2001c02317620864137879d06f21ec425580bd004a20ac43d882710ce204442b8899059e07945b98247014e04b4037818102b100063ce8351000201b400189ab03ca2e5c5b982a0821b008c0128bb104321e741bc87b1095609bc05e881110ae208c050809911320b3c16d86230fee06dc0b1875d00e6239c45c87d7076e3e245f881c3014e160c086812d00da1422050cbb104321e741bc87b1095602640118025020e02f444182cf05b626ec414805701422bd40ad8519070e01cc3ae82e711ce3b8c3c78e6082b7041c57a8ae913760b6c5d882190f3a0de43d884ab004609bc3708025017a226444182cf159604342ba815b02a23b8c6f1882d038602dc57f81cb8e7620e205bc26f004a22645d8879d16e619c412388e710f61444287880e8143041c41482db176208643ce83790f6212ac011826f0132040401280bd1132220c1678d2d19e22044413882b10462104433887b014207745b9846d07721e3c77140a18dc2075c33c8afe8133041c04c89bb144620a402b88ef016d02665d8837906a2028400482210132072c5cb89ab00ad072e50c8d0315c102665d882190dc2008c0eb86790afa2ec43ce837901421ec404c81cb0b5223bc50d41cb816e285204ccbb10432001c35c857d0f3a0de43d884ab004609bc01280bd1132220c167851901323b9c1758377102220ac420887b016e0ee204cc5191762028410c86e10f3a0de43d8859b000e315c004857d058a12ac011826f004a075c05e82cf067608cc1068099016e261c50d8a1d19e2077433888271016239c287878f142d02de5d882190f3a0de43d884ab004609bc01280bd11060b3c19680b71a0604320cfc33b042902860cf862311062ec43ce83790f62058c050817b86ee01ca050c7f705b60c4477380a1117101ce3ce82cf017a008c0128bb106f21ec410c84ab0eba239c137882b10f6188c44c888305d6147c08680570b06000c4cf8073048d058e0118bb1043209bc3ce83790f6212ac0128107017a226444182cf03c200a41958bf105d60ddc6c8817b0a3e058a02bc02317620864137879d06f21ec42558025017a015c120419f89fa1fdc01181d717620864370876b0e7219e4003418f836e003c59f41638b060432050c2c507b6109c0d78013008e404a007c4fd1a261dcc68a8059001d008e44182cf06f20bbc0118915020e02f444c8bb10f3a08643d884ab02b6063c33480a102c620446c8885710820cb447386c106a60d640c0809d03c604b20bdcbb1043222643ce82cf11ce00a43608f8882c7220c167837905de2ec43ce87b102b6226410c826906b202741bd81810396168409688530a4240342d48519076e1bb413180a1031e05ec48a8043017a1eac16d832b188e0c5c45c82ed0652286c510819f14223dbc819816300250ca61db879d06a20ca415c8aa9132e3e7c3c686331532117c78e43298b5214643ce87ab15f226ac3c686331dd61e3c22f8ef285db0b6c19588b9062e0bb20e5c883059e0de4177879d11322ec410c826906b20274091837b03020edc376818f0f62056c370817b016224543d582db06a20cac6238317065a22e405f883b10a204b42be8b9703960bb65378a650aaa3b9a0e5c1cb142a2a5c22282b9858a0a463fb854e83970d4433c867703d2113407980e90076286c5108a1113d21fdc22940a191060b3c1bc82ef17621e743d8815b0432245405e88990a3e02840e5826906f60d640c08583025a215441f82908397028428f815b0956008c40888410521063e44182cf06f20bbc5d8879d0f62056c0118915031e147c05081cb05230cb405f41cb9762) (ReplayFast.packedGroup 6 0x5ec4cb84d913120b1409189bf068e1e3401a888f000626546f88b3f039500de06f89b3062e1e344c84033807e0542018c99b0d6226ec4cd80310d5626ba018c99b01be26cc01880370cf219dc21d8185135615a40c088a503b602bc27784790f1622fc4d18bff006502be4d5856902b619dc2268679005e05ec4cb81590ed61dbc0cf82c5083a019405781f68303266c0c289ab0ad206040ad8677089a19e401780830d5205640bd899702b6076c35b898903e201940d4812e82b3037c4d9815b005e05ec4cb82231be210644c689950e7a110c3ca8bfb02b1061606f89b30302056c33b844d0cf200bc4cd817b132e06140d781c500ca076c494812f1a6a2c6411189871d9a2fec4c641db83d20542097c929025e05ca0e2c17b132e06bc04187f702b60b0c1408dd103e240242148cbd07b60d7c1a6418182b619dc298852b038a166c33c81d71336048c4df8181132a00b44c68bfd02a106060ad86770a6214ac0e2802f133605ec4cb8df103021fdc0e5cc77135507160bd899702b60c441e0898d06560cb44c4815982b2261a0cfc1f102a106062cd80df1366056c33c81d7005e048c4df817b132e06040c28dd5035e0b0c6e88429116e2634188802d132906060ad802f133605ec4cb9027058a054635b8988824705ec4cb815b02a20604091810d13761fcc0178ba3031b409c3e082c31955048e0a8870b024506060a8817b0d5e265a0bdc17b0302266a0bdc17b168626420c0c0df136615743c589a282f7037c3c689b282b705444cf815b130e159c26c898911de1e544c683111b59058e16284a882b7048c26c8989133e266c2b2879506221aac4d78159132e0c9c6d6898c82b3037c4d9878d13220c5c4c681f3085500ce01980370a8e354c2f48431138105464d786ab1335043e0f98341058a36bc11d82330262221c78a82a9008e043c5f9413183e60e7c5a0412393760436358899a820f2dec12c83b081bf1a7c4cd40dd80022ffc48780df173217e43e6829906060c8a05ec0fd01e502e655f8a5481670964128813b0262123c032406b8102020c2a0894880d311841d587c880cf0eac82a404f8e162e8c599404d8b92252a025c2490a72113c4ea82fa800300044ee806700d20134035804b009e1c7a000c78b13ca27742ae8000814b0e4404a89350f79028609a8064811f15d469a806d819e2412000c7950002276418e89d100d601a4033804f009601343c6806d13cd022e3cf87cc80db00044ec832701722732000c70300da000450089dd0fe602cc4e482c50d5627c43858d9b1852409a000c0a1139a0c5c4e8806d13da1e2450280a500da27b405089cd062e27443c48a0503be022c04786350f2e01b44f6831713a20cb41fc806b00d2019c027804b009a23f447d88f9180200045cc87cd0f921e343c783d113ce27944518559109a1a1c27940a58bd20292050c0b313920b1418880a1138a0c844e880b913ea011c61540b981662724188806b00d2019c027804b009a36b43499034814302cc4e489dd0172088c35580a113e207cc59840b993ba0184050c0b313921aac4f88beb17f901b618880b3139202844e8831706420c744e689c513b206dc38182c50fee155403683b706de088c1d0838b09fe280405c8a05017a193c2ef81992092417c1fb40bd8b3613046598476817313fc3fb8b3d07c6119c009864f09820c2a050c0a1138a0cc44ec87030166272416289dd008e02cc4e4869f185a27d2050c703062202e44e6832713b202cc4e482c50fee028205cc0b313921d2c6d689f0816f03442d881ef1a6902ce35b89dc80e740bc22387010cee406c258845119563e82037c2771939002670d800901c639da004ce1b00ae39ac39a86d90012248433c89b4801339ac02b87350dae124436c8d0d0086315c004822300e6017c161824f0496004c09e8e99168a065c302818d05c603cc037841f01860cd411c40739cd6015c39a86d90086315c6b6807313ee26d4053c1d10cf101ce39a8d6d0dae12441118c571a1a01cc7dc80fd02e6164c07981b50f160fc2039c065044604cc0d4817280df2a4c071873508861b64333824f1f62088c46f807b05f5010e0fa804280db0d0c59f4057802a010e58180258d4a118c58a40238932315c75f8eb88013386c012802303ea3dbc5dd80091c2a12441eb8fbc804b0054011c463160500266da8282800b2fac3878f1a8007010c0048d5d0086002416d822100ae000c0378f1700e5000e02b8221008600240118025017a22645d8879d06f20b3c1a88af9172e08643d8826f095620443ae885711ce01b4001800503861922037c043020e002458a82c505b61fdc0378311065a3a0c51380a18572063c1ed406f8086041c0048b150046075c4418379059e0bac05880a11606029c51380b9159e01bc29a80998b9a2d02037c04300120284581888306f20b3c17580a7144e02e40838b150046075c3ce8bb1157a01bc3118057004a02f4484869f1616038c33c8b110dc21ecc04c81db038a070c47386cb0b06127a04cc02303ae010c0838009162a028458182c506f21e745d88883059e0bac0538047046a289c55e81fd03f629ec05c8acf0ade2b7c06e83090d3e2c2c10987f7168206d403781230cfa14ac0588173001e004c0ba86790dc21ecc0718b110ada224c46582d3013a015c4e08025017a))) (q (q (ReplayFast.packedGroup 6 0x3cc09d906309923be21efc2d5137214ea1e8c00b0261085636482150d8d07460e889a0845b08b451a43cf898219621e5c50d1192150a1e4cb8719d10f0e2df8de51be20f06128836a876b05c41da43bb9762335213ccdb104f10bbe1778d5a86af1cbc1504303859e049c430889a85a7336c36e86d91292139c2a04265872e275438383c4809714e4025844f0cea3e820a8c7cb060611da04fc09f05a502361de808d0802214c0a8826506ad0ee61de83030a2e016a1d9c0d11cf10ec60e28636875f0e842ad41458baa05121cec86503c90d3e2ba83390c1d0bee17d82f703e60d3a1c0c239044d04c60988380870f0aec370876d0c821dba104c38304120b3474843858ec21d8c3fb871117c62e8c2e881b5084a193c1bec2ad033213b4009424f8fee33e412740b3858a2f92050c25704a202cc009848b092a0282149c3d508c90a2e16283410841089e481879483072edc11e414f836e15d40268c9304463edc4af4131829e060c1138ae3026229b418e83211536286455781f30d6210ac57441318306089c571813115360cc48408a18826307cc78a878d02621d92113c6ab155d060e529831714da1e341be4177858a2cfa0a7ce0f146d04b61b882cf115622a4442889905d60d4c7468293030602740a7812c82a70dc41678327128224fc4a288851132206c62382eb06a63a34202826b0806089c0a9828b02ee02745e843818f2a2abc34f855d15ca1e2c568437d95ca1a7c557437b95c6002c581437783d231a20d6c0c503590d663708beb1182335410e80cf0362166c6d18a6c868b0b142108bab1b72062c45243338f0a29ca194c5350a66033c227802a864729e447b8a248637113c379431383e621bc4ea8b3086170c446d683099f2e2332118c4fd09fe1fdc7dd82231756062c0da85b304610c1e5788ca106220cbc30c4303928a206c3ca862d08090bf61a38d1885f31fcc5a942f3858a3eca178c41f0ed2108a148c2910db50bbe5c78ce685cf00f4058853485c30efc10442d381360c1a0c2c01309fa181c658412b813a053c095412d825a214c0c242c9973222bc2c342b98bc632b448c42a982760d9a150c5eb05320612148c49700250a1e3869020847708ec57a42838c4a1b6a0dcc3e3037109f6552831d14ed09de5d984cb0fca0bf4380902f0cee113c2268ba309b616b44108275195505162e98cab0b820e6c0a28d8684e7411c34d426d9cce13f427f85fb002509a64908c5084cf021404083ea84c705bc1d482f6835b06b4073811a849f2e8c596418d8a162cca027c70b0fe600bc5d1804f03190856121823f0429092e2ef85951a75091e00a867884830d14716423d80f614d211dc5ab15b506ee5f187c119560b0c0dd423981a20d140f982f8837b3d1481381bd0a0104562278114845b2ab43518ad681c3017c070827b1681087e179867e83ab1a8451841d3819e05ca08ac70d0cf5029e59a879480a7020409f86cd022a007402980a71b9206640ca85931efe10dc2df839320d20dac296827505ea152c0ea40a780a6045400e813f014e17046d58592814f002c02981d30d9a029c08a801d027e02043fe821f05c63dfc3c58b5504720dac6798273045908e6029821f014e074c00586cd027e0204171878b16aa3dfc3fe827d050a08b63b68b1e80a7045462a849900a637941288ebf050a2dfa10fc115003a04fc040821f07ce372210fc6cd20de074e08a801d027e02041eb81d31b91086652d831714e907561888d0883a70f5c08a813f0932014c6e98de504a23d720dfc0070f59068e09f808113020d9c6e486e70769045e08e811b045a0d2208ac13f022e164c2e08f7f001626041eb811504a201ac13e828100b21b342df80830ffa1b640d181d50d1e409c2c641a3822a04fc08b8f7f04a2164c005898107ae01ac02c86d90e420f9c2e0836f0d9a06541db859b010203cc29680c503461e2c16441a380161e4418d846f08ee386a08bc1150332065c7b5822900a5045604181a303323dac029849d00c204fc1b681bf03a2074c67d813f1c7214cc2a68539032e066408a83fb01a20bc4187907c822b04fc71c85330a72029c03b8117022a08dc60e40a7827e020c10c821f13020db46f28f7f00a6065c114849d037e12d40534229827e0d9c4c084911e721b9c032421f843e028c5b78c5704a2379210fc01d043204fc82c4219827e06647bf8219207604fc0cc8f7f032a3a7422680a30fb203ca10cc13f0332164c7bf8531207507b606c859681eb03d407941e383da11620d0c3810341037618981db1122078a018c03101b90006018800118b90856000803108fd0836000803109ad08260188001043d07ee00080311749007e018801e81130004044403d8062000401e414d806200040a641f7800200c425241e3806200045da41e1800200c42fe41df80021a2a0eec00100620eba0edc001006209b20e5c0310a250236018808c838b00c442541a9806200046ac419f8062202a0c2c03100022d6a0c0c031000220ca0bdc001006220ba0adc0310002204a0acc001104d0546000880882470004411410d80621a5a06fc9e9135102be6ea8b18806f03ac08e403581860bda019c7970c3d00c60bd899702b6037c4d9899b006200d4019898c806b00dc4cd80351062261a01ac10d1376056c06f89b3133600dc35589af005e) (ReplayFast.packedGroup 6 0x2e0058f0e803735fc29c4015876638c2005c01d0fd61cdc37c86d700161dac27e8d7b002a3fac00983ed1fdd005600e87370df2006c36b800b002a008a00ec01d004a006c3c38b2b00660fa41ae85e48067010400e802500361cdc37c87fb0dae02843c38b2b09623de4105402580361cdc37c87fb0dae028400583d90fda36e45d7825d1ece120a011c6f90cf2190c020401d8e6e1be436b801b0c4a1dbc14d88df0cf1006e37c856a801300244cc800b1cd1002600481310f362bb43c28e4680330304079401782b6245a00ac7eb04e500260058019001204fc00a80d904b2005c36f8cc30ff62e0424b82931ef60fd200bc00b0032002409f89e9002e1e5c70d40178012002c00c801501b204fc09c80450036028c00b401b8012002c0388018802f3eb46a6806500262e0c4d8401580160064004857d045200540128797052a002200acb010f2e0dea004c00b0012005c3cb84990086165a004c00b0032007400482a506ce0dac48d825107ba3ae46f2801b00262ee458d80150045006e0cc81950b323eac07940158016006400483dd0f2e010a004c01d0016006400a87970012006c1c98db1072a124408381ed00b23ae425c87fd0ed6386a00dc00b0032007400a87970036015c3fd401b8016006400e80150f2e0024694801b0076248c7a580331316004c0cc8197034500ce7a5892300161e5c5308aa906de15f43bd803300a601940b680f301b6065c009825706da0edc250888f11060ba40eb8025048e0dea029c251050a1b6201dc0150f2e02f2004c00b0011006e00580150f2e006c0048f168037002c00e8019071636c41ca8491020e2e240f64015803a002c00c801b154e00541988327063a289452f8a7900a600ec26a40158016006c00e8019002a0e4c6d883950922041c0f680810f29006e00e800b00320e346f884910fa607b4040801a802b00740058019002a262c029803b01e605b40c48d3106ba0f9c148403b8016006400e8053131603a401d80f7144a004c56e8f4b0abe008a029c7d31e72125c7bd4015954e297c1b7801d001600640648a7900a602ec3fd8015029102ee05d80f301b6128444888ab080a1e540858a2501d604da05dc00b00321dec17588811106223445483051faa100c202879503fa036c112819d021215345218a25023a046c1178fd301e5014e0b681891a620d7436c401d801600643bd8779003a124424b86d50d9e0db41b58e6d052607fc1be836f1b62004c029818b07ce2c8c2c9859b02e20ed47b480bb01e602c405e879714be2b340af8888817b002c02140bb801600642f68f3f017a1e5c05d81f50f163b3a05ecb2314be2b344778a251816045a05dc79700662b3c56f80bb155100762cc800b00320074276898503da3ae46f2837d06da0d9c12b82e316560fc407983230f2e00246958aa90f2a030c1988a26803b09441b582850db9005e005801909322ea42cb801d0102005c7d840819d72379457b85631599005e27682511d7e0a141b48b7f055a005a022c00b003204e42c7804501b208a404089a9124d02060058019008a03641148071827e27a471a40458b1e002c00c813f04b21f4c36e89e90101008e00e800b0032008c06c858f0fa5008e0058019003a008c03081710b7a05bc2e182a51f3a246c57b80bd008a004c3288aa701d2312451240238016006401182590bb1008e005801d00362a9c0118497177216643008af71892289403880f301d20e62038c0c50645008e00d8aa700160064009898b0731007600580190932007409c813f01be002c00c801d045238d200ec3c315ba126400e859b0016006458b87790eee006c5d48aa70bbe008c02981990c0a065c5668af706ce068c02c84150dae10e439084570fc2306460180b1065e29e45218071051a132a011cba9001600640118fb1124a3ae40fc83ea804727bc75c8f550046094414282ad06d10f0e24c801d0016006414a801b17521854171825713163ba436f805907920da214ac4990016006409c813f0452037c71a4229827e04e424c80a3208a3ba403284870025020600a8e348037002c00c801b01020f0c02240819e96165c14984911f790116566800b003202040228293045241d2022c00b00322d941b68fbd14be095c25988ef0b32289417180e9008a2b72040c00b003212645d481f9032e0a4c1ff80168037002c00c83e507860a54005801900361e545dc829316ca020214ac29501e50ffe12b8ee909823d7214ac00b00320f940fc829317520a541b6825705c501160228a78852b0f9456e8acd0016006407981f905262d940408c1883f32ea400582290c020a5400a84ac8037002c00c816f06462ea400d8b6505260df430081f886473f9c00c87950102030c512832306622a9c1e98b648103297c69f8317117229e43c680811ca10f9600580190b2e12441ee8df11b622a9c60a8a5e84532c5c72d8aed1ede05265ab8b0081031ddc00c8aed00e227a41f280130f1a2c247b7814880e31e34584808107ce014c09f9039159a0d9c79c85df0c0a065c1718b2b04521b9c56e8cf708b63064038831111ca0c3c48381fd0dae1c8434643e584ae0f9447143fb8e8a004a1d9ce2b097a0ecc2d88d991b62376a1f7c79507de400452543ef864e2fec50843e38b9e29f209dcbb31b3e15c42788d230ba61754226814501d6)) (q (ReplayFast.packedGroup 6 0x10e7c682fd022e3e2c0058317103a00cc6a08b23062210045f5804300be2952021c39514c21c2c52f8beb019e1b8402184eb053a14e433a8b85089a01f410780fd0261045e08b82fd8df2337a08bc1171f1a002c18b839514c20c44591881d076e0f1c524840104872fac0d8838f05e1045e6a0800b062e0e54575881d16460c4466f839514c21b84162870b14be34cc7bb893f0b522ec452a87af06de2cfa071c1ab060203bc1428fff0335017e02f8f1a8067337c370800b0e162fac386803301c6350459182c500160c4440e8317022e2952071c0091a822c8c162800b103a0c5c52f80e30f1606e60218f8c81c72c8c0d88e83010a020c005831114a2020449f8bb111821ebc235859b06de3e2c0e9841f07ee0eec09c408197ba2d8c1db8a491be2107a021c69f14b100ce18b839480172c8c1fc8d410622291c40e832d1f1a41dc6638a77058a00cc53d83d100161fb410c81b900861b843858beb0e1a2e6c0a583b707b20f845318013098a1d0c3b984ef0102045c537408194f215a42cf8cd5126e0dd47118ca70486049c1d840438fda0b146dc8d1307f500ce6a09077198e29dc59182c50086188c01980810e421dbc17e8a730d5200cc6a09077198e29dc59182c501021c843b784dd09be13ec04180430c4618942778f8d0ad2105453c881d12a6291c188878b0d22321433b8679099210ec11581b1011236fc534852b0a5e0bb408c807901b60caa040c0331f1a010c2b4841514f2350483b8cc714ee2c8c1628a470622020407183b71a6624fc4a18003194e1a7c5318a7305260f5c452878b0ede184c64284ef09be151403c859b05d9020640e8b23035606740198f8d0086188c20a87c7198e29dc83b8d4106b23bfc01dc013114a020401d802f0a010d660198f8d008615a4311841514f235046638a7716460b1417e8a730e7e1e2c3b78c85075613bc3ab42fd8d3e3e3210ec20b0dad038e53c8009058a291c20f80e306de188c3e48c8f127e3d4c0018a63005e37c2071c62307561e2c77f40339f1a1a7c53980330f163212019cb23103a41dc6638a77082a010c019892d17322fac0d88a7900123504162831111b62f740718cae80671b843118a7906b200ca071cb23198e29dc83b841500862fac37c82190e5229cc396872b02961b8453c8009148e0cb41fc836f071e1ebc5318933125a24dc6008b99194e2f2c0e2818110921e2c7c680430ad2188c523832d190a0eac31a8473102d03261628b9b05fa318c1c78ea08087105453c80091a8241dc6638a7716460b14523881d062229bc07181b70fee2cfc05983b71be203245fb8a63000624fc0218d330bbe1c84326835f1b7215cc37086f91f8e08741ba82191266105e3618860882b1f1c6a09077198e29dc59182c5148e20741fc8311106a1c2c1fa8d13082a29bc07181b7049e2cfa20ac6230d51102e1f2820b04b20bb2057c905019e02ba201c38d071e24121d2c1df05d9093e3fb8ba3074a0e445f18b7709fe3a8414f89a5049d10063588c6081930dbc2cd80c900b229e459b876c87ff06ac45243f58fe60b146cd871117c62e8c17e43f1827204c2195cb7513950b6e16d832b11710fb606c82e286730ce46e543e98c8a1db21f2c225045e01921b2c54d1a423b32059c7f701650d56112822f0da21fdc689877505263d82137c4fd04b2193a12ac7f7058a06bc5f288b682f70edc2aa412384de095409185f50dd205ec43141a58cba0692091c35506a6049c09286bd0486048c3e885f502f501762c2805d0c610aee1cb89c703a20a1c0b2833681031d0410982bb0d221dbc0408676854f09c43b682ad054e0d92152c29b04e601920e8c36b054a0742132c26503f2004a1eec7bd0f7609cc5d1419385da064c09843c99b022e1479482e287870e5c07843b58b361ee45b843b380ae1e521d1cc8314ad0e6602b86270f290e56526869f0f0a29621c9c81d0aaa35021bec507169a35121bdc2cf0d390da62ba810686331a4c55041a586320692034c7a300d10d8e1e28ed086bb017c82243578afa18821a2c57d0bb50cde2be85d6864715f424d41478afa051a098c59702610bb62c8813085c7164c098413d827a04c206cc0d9026103f607e8130858f124c09842a18b7e04c214ec5c302610a6e2e38130852b163c0984133826604c209cc139026104fe09f81308523170409842738b8a04c2132c61502610976302813084b3180409842478bfe04c2117c5bd026108a62dd8130844b16e409842158b6e04c2105c497026107e6308813083eb122409841ed893204c20efc4910261068e3d580090f61063e3d2821482a31e5c0a840dd877e0372044c797011106263d082a082e30d041a2415f963a41420adc7ab058d053e1e28f22826f1e841ab41178fee063a084c0610bb9041e3f8887281ef077c170404b8492012a013c4a3004d038e19382ec80d7196c03540df8f4217aa064c7f5074503061a1814e817b0cdc14e40bb86820d8a01cc5750071028e00580e28143099400440818866391202bcb2300ae0c9c205805280f71654098405780ae2932038cb991759015e591869f099d01165918327008a014e3c68aa0808b0c9c37140438f461f3201dc76f0ed60af43fe4033801229e47a987ac803303ac00c402594be167c52a401d80f60072011c9630391007611e8e9f0a6d) (ReplayFast.packedGroup 6 0xc444ea80f105ee0bd4069806503de0c2206bc3a70481025604a80a197da0c74714409592c60eb411c845c811706dc2ba804c803719dc7b2844f1956397a006cbad0522003400d8ba3072215243e687cb17ba177c17681df0e4a1e2c0a5401b80361f342a480a1175a0a443e180950116035c383813909c5022e04587cf0e461ac4586401b975a0a443e185df0bd20bb417181330296006c437813902a9006e14882e305da003438c85ef0ea214cc29c8571003620f46db81558a921e2c81f414b8476317c56c41338522035c41081610bde14e2050cbad05221f0c17187c70f9a1f3c0458549027221bc06b8d8d0d4a2c3204ac3b7175a003400d85df0f9a15241e982931e6e337c0fc8d08801b0a443e387ff0f7e1eec03b85df0f9a02842a48057001901de3dd87bf050a0bb417188151ffd006e14883b70f8e006c2a487cd0bbe0bb417181911cca14e425885ef1746208481f8b850f1a3a8200dc2911c9a0a4c1ea8095081e006c2bd8535079e09e441e82e309ca04c200dc29104ca0bb417181f5058e04e413c83ed10de01dc00d412f9132277c2d185150b0605640cf824506b5045e22482c51b721fdc3b7878b09723db206cc139019226b406c40ff80063b92071c6130dad03260f686d6810f093c2aa40818fe6101c75083f70f82055414f407d84fe09b203cc00318f501b61288ebf05260a547ae405f8396234c0cf40598aea14d47b2806c807707a41078232806f07a41078fd28067082c1ae840a804b00443fd86d7041607b40ef8293002637c4154401f993e30f4062803680173e34200808100160c5c00f8a4900be0164012836f1a820e54019881d16460c44162807905260c0445280130076084c5df808700f901e66a0805916460b14012836f00662074188873f0ede13ec03c841f036201947b2907680f300cc6a08b23058a016439f876f09f613bc309800b062e02040648a511f1a29542b4801f14920e54530805f14be00241db8bdd128641dc653854500f213242cd83f081731d2410e408186222c8c6a0881d004a0dbc0bb8cde803f3e34200805916460fe4005881d02020c5c6a0839514c2017c0048a5f01023e2c012836f06220b1459f8f8d0f1629542d48563078e294473182b1003e11c464840818016350418b839506a2017c02c802506de00cc40e8b230622337c83b82c5167e00bc64f8677099230f40d880cf083e3a8401d8195025e14ac08e405f9646350440e8033004a0dbc02f800b062e0c446638a5d1f1e038a02fc7f51f661f0415f8c9c80b3002c18b81b880871b5c82981df00c900960128721008635040058317072a2984019881d16460c443c99077193e30f40628c9914b23d947c68d350cee19e43588a55089e297403282c50ede013c30981b10d52158400484df0f161a44528822b0102048408c89410a56036c6008d6705d90096021800b062e00cc40e8d4116460c4401290770aea06dc64f8c3d00b2031452f81170a6900960218d4100160c5c019881d164603fc0048a5f00be2ec43d8859b004a41dc64f8c3d018a14e42788c991f1a113c52c86b11eca29740328679036203f4171813103a6099c6c08df111be11ba02fc00b062e29546a0839514c200cc40e893f08c21f2452480b90bc6017c64f8c3d01d6036406280f280bf002c18b8ec10d26017a07fc0ff0085045e1ca8a611baa0afc2cd8dd5185e11dc52483b7071a107a07fcb231766337a02cc7f50b961eea021ccdf1f1635040058317072a2984019881d16460c441628043167e29542b180e30012016452f40e3858a2cfc52a839514c21fcc7e784290b36067448f83dd05722922021c00b062e2c8c0218a5f17462c8c6a08033103a0fd425b8f8d0d5619dc76040439f16002c18b804314aa158c6a0839514c22c8c16280330f2e01662d487b1125a24dc5cc8ca700b202e4064cf8d00160c5c34f805f8f16296202cc7c9082218ba021cf8b00160c5c6a0839514c200cc40e8b2307261fdc0db83b7049e002452f80431a8a1ec42cd826f052638fc005831716463e343fb80331a821a7c3558db914b23b044528677099204cc12e845100f5010e4968b991bfe34ca019d07705fa010c6a0800b062e0e54530881d00661b84591831112da2bac6b182c50e162fac52f81b11f1a017c7c5856500b2032420f839304860dbc52483c720921e2c05c40c983620e5453083b7052603241c4878b0ea6115c2348a5105de03fc08e816f032503260ca819103320474058816f123a0b8a02cc311164635040058033103a0c5c1ca804312da2bac5308d630e16297c02f8f8b17d606c40a5870d04321cb4395832107f201640098175038a03247c68f8b0aca3504005831716460b1440e8311083e0e4c1b78a550aee16a407185df191103263868beb0e160b141498bf71492032459f878b0aed03261db8a5f0e420e5453086e106de102466e80c9126624b42b9889714a20d4c282841680b320746a080331646002c18b8395008625b45308d631f1a0c44575805f1f161594162872104261a443c58457116229442bb83930fee2cfc1db8c2700b20bbc31f82ec80bf2fac0d8870b14be1c34162839514c21b8400280cf14aa017c2b88a51010224fc5d883bb0f5e0a741b7853905e2074c73f81330711017e5f580cf036204744a8893105e219d40ca85b300f9)))) (q (q (q (ReplayFast.packedGroup 6 0x51476281090f1e0d8a084ca8d078a1d6c0a98a5b0f2a086c1978a3e817b04cc3c781450266042432e877702520494025875b00421e345858aa115163c7405e8153060e29620a2c133028a0eca084c3b302120494025821b02aa1e52084c1330f1e0ecc099878d0f3204cc09281290f1a05143cf804b0e16008400680bd12821e54197810902b22ff445a41598622300444a811310c20ed451e870b051a307c1e481928213395434f8fc0817b042405e4145809604943858145138e09cc19c83090f29051e57c828914f504ce09283b300961c2c5fe80a6825304a40068ccc8253003412640278a0e04a44a0893f1286225446a8ca70a461614317842d090211d401341298b3a141c3d087c90f9a037c02d872b07fa0624318885311fa23ec44a812791aa1494095884e824b34dc5f68119024e04a43c681248253049c08c878d0d560a245334127801a3442092c28914e1048e3558fc0823300845af41139c0238ec152410384e60e9205fca970ac62a72025c8bb09960084006804b19de1ac45588ca10512158c02b832f061602fc43787150752280c1898a2a8097012c2654093872e1ef203bc78f02c101be562878d1a15017e441851d11cd0086010805f0fe205d202fcd370f1a00840ac805f00ee024c35a86fb0fe2367c5c887bb00de32540b68c9c8127008404986b5001a002c089892f06c22ad2072c7a11732223405a848d0d120c12049c02100be1bec39a86d900df1fc4049806f0cdd02d65cc888d01be0a5c0ee405f82b214f4010800d02de180c1e2818d00ee017c5548acf14f62c445498b0b063a141c16a81a50cba20dc3c1898f07be220444e82011f9a19a435a8a6106e2311c099832506f60d4c072823f073a211a02fc02102b2063403b816f078a180c006805f14d229d453985070cba276c4a088610d6a2fda02fc021016a05a40ac818d00ee05bc1e286030fe2003402f8959152e2a8c53e8aa10a0e1ad44fd82d50d421ca432e8589055e292c1b7878310c2263c49f88811b060c0c17481c1113a242c1018123031d017e01080b502d21c2c0ac818d00ee05bc1e286030c4600340a38bf700be141c497900f18e612344a0888510c21a1433c8b2f1515017e1e2896115922a045638a4f13f23adc1b88d79020631cc4a088ad024a049c094820100be069a05ac18d081a0634010815900ee05bc006814702322fdc0058be7078a180c29e8113125e31d428383a314fe239c41b89c306e2223c49f88810bea17dc175848d016a06a203bc7f10452091c03b418d8f1605620bac70b0d7d05be6cf802082db0a044e786dd086a0c8a0b4c6b5001505863ed8794827f04fc12e82e282b300343ed802b028f1ad40104145872e408a09dc31d18a5041e12e8012817f1ac43ca887f064e2ff452640958f1e299a035c62303c2000402d84d2802f005c39940218042132c025800d0fb621fc3588a950f2a0c9c18e8a4d1c0a299a025cab9001a2b2c2b28aa510fe1e5413e83271c0a2972010c78b0fd100360068787012900360068a95001a00840258a9d00ae31da006c0bf028e0034035813b1cee041c385804b0042015c0a288810f2a3b2c2938c46828b008426185e30f422e645ff860912fa2a2c53f85570f1e2a0a09dc1070096008402b82910f2a15341948964817f0034025802100ae041c684870b0f2a15344b28329193e05143c780c5027501ae025802100ae041c006870b005e327c03580bf08863d9461e84c9195624a46c440bf80ae0276765879480d7041c3858c9f108a00bc025878d07361f0c65581451eca09ec13a878b04d201ac612865107110036025802100ae041c33485191c361ffc2178b9d078a13a41de8147059e0dc44148b49001a250449f8945110a226440d8c4705d609ac6248e8d06a606840e181e5013a21a442180be828f012c010839882671ea40938e2e820f0254025802100ae2d7c3ca856906c21e2c55a40f183be04c406cc0d9027e27a204ac0211656012c1d94021812a15bc0838020812b00841b48094804300843c784cb0b9603c404ac04b1d9a0fba010c09506d20082078c5750651025601085750b960ca42654021804202542b781068057002c3ca40218b96132c04a88eb0ade14cc227802102da00aa010c5cb0f86012c2e584cb012a15bc01088eb008e0d2c4378929196a21fc1bb8da8812b012c00582d08097012c4ea85d3012a38c40788805012904261de8f19029d02f675e814e812b04cc02589d5012a02f43f88c0b021102f602589d50ba602f426540d782623604171400d801a386a025c04b049232ac0a380d101ae30720a3c0950096172c0e4404b828e1f0c35a84cb0dd6012a0a5cbad1ab62b4a0a3c14701e32cac0784147828e052c0c6878b163d052e47580d310de1f0a0a3ce3102672594078c0950f2902f64ea83970e2a113c10f8538812b02f43c78094817b02540788309029602f4099411986322a7a05ec5d3008e15ec05e818281e304cc2e9814b00c20254188855101a20f0c0788e3102b2079c29c84b1089203a40798169023208ac18787891d520fcc0a383eb05d90566099831b18390556554832f1489052e04a86b502960d3c05b86a682971ad4184893b06220254184814b0d6a011c821823704220b2a0a5c6b5012a0c4407882f5061207cc15a833114461a9450e4133812a) (ReplayFast.packedGroup 6 0x1cd405c80c900221fec08383ec814f031c60e80bf0f16342426580a5004e029c3c58009042a1fdc3ca8ecd015215541af892d076e2f1a012c6e1004a001a05fc0bf018f031c3c58ad4818f305c55940bf9f961e2c05f86ab0f2a029463f8aad12ba2a5428685f30706031c82483bf0f1a2c9a063c66b0f1a07dc59340bf8f2a029460e82050f2a1aac26580a70f1602a44968b99155a3b340bd8d5a815300243fb87af06de0bcc76640a78dc2001c39a8cc0814b00345ab40978552004a049c2bd0025021e004814281031e3469b404f801216a416f82dd10321782012c735004900ae09c8cf701b1009e69b80bf0f161f6a010c78d0015006e3558a12802f0e3c04b40098012003600b80210019005e00b8c1c801b03e400b802b0036003401383a111fe024a013c00d003600ac21e800d010e00ac5a8801b004e0ebc0548017009e28ec51c8a45147e28ac5198a2d0bc6195c28382d8809f35bc0274027801a0ebc3f98026809f1ab4538402b80360204006804f16a200aa040c01b001a2ecc00b80810056158c5fa8ac48057021c015408195de005c04040878036021c0068335014a00343f981131b860be413184c1066d029600683a10fe6396465f81ba810f006c043870b001a1fcc35f4087801a006c3f9808707a60292043c017010e024e3c28694810f005c2218d4a81031ab451c4017801a005c357800d0036005c3858d9b058a03c200bcf0f1f9a006c0408d9f0036020435a80cb1be6040c2f9850d01260f1400d800d0102032c3e380fd010e3b3416287f317ee031c00b8b6b014e115c0fe86910c7a1c841c281af18ca366c1db84ff1746109200bcbf70016005c7408a88802f037c32b8a71002e287206fca75002e2882053cbf70016143476680df11ce029c75940c797ce232406341038152006a043c00d0fe6021a053c88f012238a2040c01b01fa1f1c04080cb014d020600682c50fe60e841a08bab0516104c48f818b17c60202049c01b012634da07ec01b001a0cec162800d0fe603f45d18711202a1eea07ec00d0fe62da2054c00d0fe602a207cc00d1766006a043c1b7010e0bca00bc3c7002d037e3d085f30795032e006801b058a032c3858d9b01be03c600687f30e16409c25c88d881bf00343f9816281971e2c69b40bf8f1a00aa054c3dd0e262f8c1528c20812f0a4c2124093801a1fcc39a86fb1b7101761a181b1019a0482025c44d01f9006e43f801b00ba132a00dc0a90016006c02580d4803721fc054800b0996024c04b800d00361e5438b8ba10a9a0ca205ec1570389025e04b80a98f1a1fa2036c06d04160d7204bc09718d6012c0e440978996025c02ec05d0fd1029e595802a812f012c00581c8812709dc00640318a0a2e64676803080e73c64697406f85da0b8c04b80f880bb057400640538be62ab2025c00d0d5e132a010c6af0019005e2668c66801b005c010800d0f0e1f6a010c3b300421e1c00b40218042005c0068b1b0d6a281c1294021802e1e24010879520fa2cd45fe87150625008600b878900420034054801700961e1418c404b802e1e54349831d0665009e700839701262f8c75a816503a1008635a84ca802f00840068b510766029c013804b002e032c0aa8bf90f1a3b3a00bc0a70096009c37d8021001a005c05f879500a62a7c03986770616271c25e833880a71a4c0294017804200345a880cb065e029c07880270d72012c3ad8021001a01bc00b8a3917f2046200bc5070f42178c2ce8017077a182430e8129127e128c23a88d50b0a10b42638485118613e200bc59d0bc6141c3d08017128224fc4a1889511aa329c05e85250a461614427817d0c5e10b4462812a802f16742f185070f42037c5d682990f92049c1fe801709a20172037ca3317f201ba065c021001a0352053c0a70042003408140a7804200345a8804b004e032c5fc80a6819703c402580270df6008400681030196264c0a280d5024a042418e80be824b03541268507024a2a7454f8a650bc604a433682d8824b141c3d4831d14de29c434985e30b3a1824539893f0e6a235423d85848207002c06a40cb80420034081804b004e1bec4e380f100420034092831104c60cdc25980cb1a6d0496010800d168e1e2c59c879481e3012c013812501e204cc039802100ae04de3c78d0881e30034013812501e240a2081ca6314fa2a041448a8681e3012c01386fb01e2009c02586fb01b2040c2718e6d179d040e37d80d907360f0408141338df6036409980f184e603c2099c98b07360d9c1b583e704a2004c032820b05360fc2081c10305c60a6c032410994d2158c53740bd8b4e129a013c021001a2d440848125004e1e5402b8e0502a9009e09983c5021202f402581250eb600840068137028e1e5402b8027062236b43ef40278cd20cbc0138e05147d009e2ce85e3004d051e010812502122a743ca8057065e381451c413795862a5c3ca8c4900ae0cbc61d41278b3a178c3d08bad026e037c429812711f618c41fe8794824f141c5cf8126826702f402581250e160084006884505760eca084c021001a2d4405e804b024a1c2c010800d021204cc0a2caa9028e2b3a099c603049a19dc21d8ef50253141c5d6859d17890426092804b0e161e5483e831100ae2cd43938dcb097a307a05ec021001a2d44092804b004202f45888aa30266)) (q (ReplayFast.packedGroup 6 0x6bc3fb857301de32c4326819b09fe059400640238c1606bc3fb856f009a193410388b6803f005c00c80a5003e162c3fb81b7030a0af45f28fc4803f00643fb80a5003e008c2b784030fee253c29a801305260af408884210f1e0d3200fc56f08061fdc0538023129e14d4149883d06cd005e73b80f119363fec00b8001014a19a43ca8003127e007c3c7802b1e5d007e00188a90c06007c4b98aa114e6076c44280a8802f39dc64d8017003202947fd802d01e21e5401487da805b03c404187950a9a00b40138f2f1d9a155434f803107b6299a016c1af0fee182c326859b008600b200bc01701e1008e2b78dd5058617345f580230eea1db468982710066191c45082ad008e1e3c2139009046a0d3200bcc9b002e39da019cdd502da1f6464f87751a2603ac31d8bef0a95005e00b859b003202940198ffb0f2a00b43ed804383ae0262019c0170b36006405287951ff600b40eb80990051007e34f815c802f000400c8017193639dc0788ffb0f2a000c79787db127e007c015c08d00b61a7c029401f9d9a1fdc1b284fd06ae0d7a00bcc9b1cee03c400b801f1ff61e54014cf590d3e00c404a401f9d4e000400c8b1901621e3c5fb860305d60514440888b1732225c08c85810afe2fc40938a8b12ae29f407b8a62802f326c73b80f100321fdc05280171ff61e54001854d1c3e24fc0db864d0bbe008c085900f0aca27e200bc7f7014a15bc58c8533129e02c45f78013057a005c7fd800313a624fc370876d0e420ab408589710bbe1f142a540178ade001405787d9061900060008019014a0b440b0802f042a15d400285350cf20c3406781ea80031e2c73b8c9b00920584024809d0092000407e892f01bd000600080170092331434f8795152a2adc1c1865d0f1e3134533893f059a017a000c019014a000400b801f0092058200fc6f90056091c171859b044a08bc1f2804304a21c84169836d06de0edc23b84c90265005e05280190002007c00b8029004d007e37c80330526007c4f4813f044a01b41f240298002012400c80290b15005e05980171be208bc5f583548053091c3fb81b7196215cc32684ff09fa0f946f882931299000673b804902c201240008a4f125e2932000c75b0032012401480511d4e14f4311806f012e000c49f814f0f1e000204ecab5125e2b1a04bcf9907c501460808051044204ca000c003127e223c1678603000229cc094815502a60782000c003127e22a4018821714ca021c0004029993603c4052801900de1fdc1238049012e257c3ca854d1c3e3e64739878f036e0b3c00183790c9a223c49f859b045e0f940a282c30162046c06d862b00522fac151876c812f0064052809717d608bc0da8c0b0c95025e16280190fee36e413882ad0aaa162a037c049014a015637c901d0081012600c80a5012e009c10a878f0ade2c64123806f009201543ec80ae812f0854038809385a201be10a878f0ade091c0374071800a016202acbeb02ce192a024c2150ade091c186806e804f1e541168f2f0aba075200bc2c501661fdc6f882a717d606d4137801680471be40494019804e006200fc02b1e721b6436b80430192095c105838f012d006606a801909861e542b48049137900666848c9b01e239dc052801f020e1e3c0b1809d026e130c227844d00aa00643708beb00e2178c1dd893f02850066227844d187a409c1608065026a006401140558df201542648c3d13d204d449480f4826f05b4011401f9936007c078c0f101af1a7c06f401f9a12029409b816902de113c6f8801f039101c609c829d01ad007e2648e770ae20d1c06781b109e2007c178859b053a1b841db80cb125a01c4261416f814a07240b6c5711262382a0b4cffb02c71e542618569157a2ad40aec03114cd02461e9833b048630f464f80e9018a03cc33b8135089e132201ccdd5036e022c6f88065007202b40e9407987a606dc045833d209d00c6001888f00f21a240484009801200c202fc00900bd02d600480b4825f0024097415980120df2006c00d06890526006814882af00240df415580120a5a0a9c0090c3500060048000829b002414c4147801212320a2c00903b1050e0048cd282670034752412d801230d2095c0090c5104a60048bcc821b0024086412780121e0a092c00912e90466004897c8227003438d410b80121f22084c0090f99041e00687fc8207003453c4101801a297a07ec00d159903e60068b1281e3003458440df801a2aea06cc00d0e39032e00487ac818f00243d740bf801a290a053c7f705e6022c6f840a5802234da049c7f713d21dac3b684fd012500463c28fcd018e132c60e80a7017e0294008802680ab1bf43b540278f163422008c02718fe085402a813f114a1e3406580110f1633dc1f8820b1162004c1c490468197001c3ca878b013700245938ecd059a0404046838316c21edc6258933125a026c44880b9973200241df8c050f962f340c3853f035102367a38a9480ab188c0138c7f1d4e01543c687350c0602342ef825d04b241241c38012811b085417685ef1c6d015600480070f5e1e5449689391732206c3558a7f152a3c9455b89d31c462e5470e8bcd0e5a042c0a64051801a0024553897f15223b1c167837102a62e5402d8bcd025a3f0c0438405051e083443e82b300a20154135817f011902a61df82088023) (ReplayFast.packedGroup 6 0x3440738e5901e60dbc09e80c70057301c01540558002001c0d580d1044602ec18083b7032205cc2cd8f771f99014e00080d100a602ec28081b11d4205aa029c001097212dc7b64051817e0c7c081404f8e7e13ec3b7404d8f160112025c001041e05e2024c78d008b00640018311001a34da00ac0150001010e00082231f763edc75082ad039901065348321142900f651c831f14dd00ee5378321143500de0878d368007000c01b4021820e27cc0de400380760084001887f0702000201dc003004200bc00f80650f161e54000854d11ba2caa01bc029000500ce2208000801700040178223003e0194069800b053a0bdc29a8343039d008600180290002008460e8795165602dc766402d9c921aac7be40298f160582013c73501c5008e0008735007e038a010c78b0005007e6e880008023289c50d8a0d16c6285a007c0011b5e33545cb86e106de327c01a4003801e0b443c38002801f000469b9081003100366d68000800703c43f48e770eb6000c0028d37001a180c0078a8b154229cc1b982d500222b1c2d08d4502b23c0c4968897016a1b0c092401180022ad43ca856d143e08e461b400f800a003430180031a6e003c0088ffb06e6007c010892d114e35146e3887112c229a45648eb71b82169416a893f025e407a00fc00100220dcc3ad86b917f21a845158a3305aa3514072892c8023000453e8a65152e0b5428386a1203e28bc5fc8aa2801f0004002800d0c0634dc0078ffb00221e54010854d125a371c43886e10b36327c155823c802300045fc8018801f0014371400d9a6e00047028018800739dc001800f0139000e0078161000a0044301800d001e14f400f869f0042229c3ca8003127e3e64739900f14ce2a545558f0305aa146a001c14713b604a474487311902000a010cb99111a051c4ed8e890d123e5409d8a74803f05040004011801e01da006c00f001a02aa007c001001e08546de8092801f000469b800d16162be467f86a1144e08e4522400d800a003c006860300020014007869f152a29fc558814106e6403c0a8400f95162a8478e8af106e60ee40958c40801b000469b8e051179002e0058001042a06d41cf80d302e614e44ff804a801700045f588e8800b1fa40008d37021e0062001c08700d500060108001001e001400180010f0a386a002c01f000a0114052802d001600343588a6712ba0b341df81fb03ae1e5433c86e1013500363e3802d00160e0c0028045014a19a40018681000225ec6ee8a7703b60b3401e82e1110a22440e081c70942027c3ca88a7020a02e2005c0011176001601980050016008c006801f05a100360008ca90002386c001801f0f1a003401d802702c2000c0088029068e06dc0008575080600dc020859b1baa3d947fb86e1076e3ddc3588722808300dc2ba8040806f00dc1868dd50e0a3d92013c6b114ce2ab40138a7e8077000c008802902c20d1c10a830d00760afc047400d800200343ca4041861a14cc02c820f03d23cfc22781128073335406585a1158500ce3c28002806314a44b040298052002e005802d8f1a000a014c01f1a11008e000887e80430004654401f8f16000a007c0f90d62037a006cadb0aba2ae2002c0df00021ac407c40038fd200060008021000600043c4800a8007326c0018001065a0b6c0228005143e000419682db008a0034002c7f7058a0004005855505e606dc00783da8007326c000832d004634dc334800105b60cb400280570016007c0168e7705b60cb41fc82ff0006338426180f11656013c2d4802912e62b5c55a8e55160a0224086847111b603ec35d812c805300c449f8028806316a45cf8bb103460b944bc8dec805b0004188800b00ae0b6c69b8005065a007c2bb802d0df20b141e9890113d203b40d5833f023e08ac33c402d9a6e0004005800500ae0cb416d8055003f0fe417f8091003e39dc001c0f11656130c7fd800311c223ec49f8bcb00522b5c55a8e55160a236c0a6872b0302212427984730a8a02f431a40298d3e2ab48168ab6803f024416286f90082327c33c8c3d089e03a406281f109920f3412d831513d20a0c00f4023801a287a00fc6f913d21dba006c69f14250016000878f00150006000801f02c2007c1688005014a007c00640018f0a000200fc7870001006645e8ce2800b00043c38d088003007c0b0801f014a000400c8023005200b41a482b712be0012016c02900460294017801f003213242e68071056d0016002802f114a15d46df81b317d62d0403287d904f603841f4830c80531e340004023814a00640118029003e0b42015c6ff1afa118454140298fee00bc2ba800505e6254426440058aea257c002808f193e1f640d640278be603fa011c0a50002007c00c82d1114a1fdc04780051415007e3c580018032029400081610f2a3b34006c01f004d000673b8c9b0002338c45e80018032000455a800d1062287a006c0a5003e0272000c00d0002006406b80230b1615bc3c786e30d3e257453383bf07060b9c170859b0d1211da011c0a50f1e007c66285070f2a15944ae8a9501ba299a00fc0710b92173426440178d422822006c01700320294006801f04aa009a00fc00d02c2003400b8019014a0b443fb857500f2029c0db808b12be37c401c8d770e1e0b0c03e8012801b005c0008019003e0f5c011858b0c16))) (q (q (ReplayFast.packedGroup 5 0x1c79b8ce1005a2d7c69b80090a0e002c0ab8fcd059224b2005c0010a0e000c1c580a3004e0b24370892d1ae50026000800307163cdc1a18177000e34dc3c68b5f005a2d446708025019624cc4968937112a300465380311f9a1e2c0048e4b156631b40af40098d56299c7e080091559001e00082c507162ebc1ec87ed1de1000e00180070016012459a400b8016000c188800c8017020400180a1000f002c003800f8f0a0062005c033099600040038785006d001e003887f0002000c1888dad0996001e0008003062201240038b351b5a000c00380490141001e0008049008a000c188804d000e31ac00580c1036e003c00f8daf00221cfc452801309fe1c3414386771a3e112c0cb80c31001004e00081b70da601940ff80cd100100463fb801109fe1c343b540118002007c435400f800e3072005c001000e01240018c6b12be1bd402880450622013401e800b0aee017460e801f1b5e2fac03286771852112c061803502420ffc20c400b8002000c1888c1d003e36bc005802f001e088c032892d006a06c45cc8c9f05e20edc0a5400780020134024804500060c4416280070fee004402382310ee61dd44528043007e13040d785791295004600087f7058a03042aa8177044613fc25d9015114a066468f4007808a00cc0018311009601340248149002612fc74a803b0af6001c02085a90022055c46086e1004d004600184bf126624b46008b9900e61aac008832114cd001e000803300460074003802b0e4213ac01c82a1030500e603f80008057000401f811700fd004e024804d008a00cc0a482c50056014c0038fcd00261c844528039076e0c041b7815b125a2e64034837e807300b47bb401380aa0114019802b009201340298fcd002612d422a80590002015402280330056000c1888049009a15dc0298149000e3f3400984c1096a0b1425d8b2b0096030c02b80db015a092c0988039126624b45af837f18022e646a9891914d5015e000811d083639e2009c055058a01143b784b70972013c30980030622012c024804d005615dc029806304be01840198149000e004c0d5805700b3052421c845700b200b40ab4059965624cc4968c0117320dfc0af80670246246202bc0010186039c08e401380260fac1098bbf0c7a0edc7018075049601ec0848c0700710156000804500660124001831100a6012c11180551dbe036202ac00104460b143b78501010a3a841308bf303623e9c032405380020b1401384af19ee088c7f1402b80020124026804500660524001831100960b1401f802300a61dbc39088a500aa3f34000800700ae11247b6859b054200ac0ab40578002) (ReplayFast.packedGroup 3 0x1a000cbfd000100a60b88000804f38140004025807e0002011ce9b000100866688000803f2fcc000401d81a6000200ac38b0001004e0f9800080233c3c003c00300120034003801900261e340088b350051004e00080090006003400f800700422fac38680cd1b963a6c188867501aa05b4684401180021e346e880d1005e36c417d400da1020002005ca330d422b1a004cc1d001a0204003800b000e00545958008801b020400080b7000e02840148d3680172d44004c0a10f29001e00080030716001c16b887f0002001c1a180031b960e2c17b81e30186112c3868676800f132c60e81490002000c1c5834302ee)) (q (ReplayFast.packedGroup 2 0x2fb40048331044d0026003801b143900160048001800a0004003800d06121e5400580071eb2159c00b400d800a00040038e1f20fa009c69b40018fd234dc00180190026000408a8beb003a008a004c003002a001c01c82c5004a013c01482930fee0d9c667801e800f001c004800d10fd001e008800d001e) (q (ReplayFast.packedGroup 1 0xc00289030042009c83e40058996000c00280210002001c013890320f900160038001000a387c3c687950012001c74a83211c4d00160008007000a) (ReplayFast.packedGroup 0 0x1c001800518d6089c00040058f1a0002001c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2436973 : (runProg 6 (evenMask 217) (s2436973,get4 s2436973 0) p2436973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h52 h58 h60 h64 h100 h123 h125 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2436973 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3316 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,Z4011,Z913,Z913⟩,Z1601,Z2410⟩,⟨⟨(R u71 Z311 71),Z3563,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4079,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1866,Z2594⟩,⟨⟨Z527,Z3763,Z527,Z527⟩,⟨Z1328,Z4151,Z1328,Z1328⟩,(R Z2059 u100 100),Z2784⟩,⟨⟨(R u7 Z700 7),Z3938,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1493,Z2280,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3357,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z4027,Z951,Z951⟩,Z1635,Z2434⟩,⟨⟨(R u1 Z377 1),Z3606,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1146 71),Z4096,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1915 6),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z579,Z3840,Z579,Z579⟩,(R u60 Z1385 60),Z2130,Z2806⟩,⟨⟨Z755,Z3958,Z755,Z755⟩,Z1520,Z2335,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z161,Z3417,Z161,Z161⟩,⟨Z1017,Z4044,Z1017,Z1017⟩,Z1707,Z2469⟩,⟨⟨Z448,Z3654,Z448,Z448⟩,⟨Z1202,Z4114,Z1202,Z1202⟩,(R u70 Z1951 70),Z2707⟩,⟨⟨Z625,Z3883,Z625,Z625⟩,Z1412,(R Z2191 u59 59),Z2839⟩,⟨⟨(R u1 Z795 1),Z3977,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1544,Z2361,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3485,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1056 u69 69),Z4062,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1769,(R u57 Z2503 57)⟩,⟨⟨Z493,Z3718,Z493,Z493⟩,⟨Z1275,Z4132,Z1275,Z1275⟩,(R u71 Z1994 71),Z2753⟩,⟨⟨(R u70 Z664 70),Z3917,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,Z2234,Z2888⟩,⟨⟨Z860,Z3993,Z860,Z860⟩,Z1569,Z2383,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z4015,Z924,Z924⟩,Z1617,Z2414⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3569,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,Z1880,(R u52 Z2601 52)⟩,⟨⟨Z534,Z3803,Z534,Z534⟩,⟨(R Z1346 u59 59),Z4156,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2072 57),Z2788⟩,⟨⟨(R u71 Z714 71),Z3945,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1502,Z2301,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3376,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z972,Z4032,Z972,Z972⟩,Z1639,Z2442⟩,⟨⟨(R u65 Z396 65),Z3615,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),Z4101,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),(R u52 Z2660 52)⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,Z1389,(R Z2143 u58 58),Z2817⟩,⟨⟨Z768,Z3962,Z768,Z768⟩,Z1526,Z2341,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3425,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1032,Z4049,Z1032,Z1032⟩,Z1724,Z2482⟩,⟨⟨Z454,Z3675,Z454,Z454⟩,⟨Z1212,Z4118,Z1212,Z1212⟩,(R u7 Z1965 7),Z2722⟩,⟨⟨(R Z631 u69 69),Z3902,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1423 u124 124),(R u123 Z2202 123),Z2844⟩,⟨⟨(R u1 Z808 1),Z3981,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1549,Z2366,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3495,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),Z4066,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1794 u100 100),Z2541⟩,⟨⟨Z503,Z3733,Z503,Z503⟩,⟨(R Z1291 u58 58),Z4136,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2002 71),Z2759⟩,⟨⟨(R u70 Z673 70),Z3922,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1478 u125 125),(R u60 Z2240 60),Z2900⟩,⟨⟨Z875,Z3997,Z875,Z875⟩,Z1573,Z2388,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z4019,Z929,Z929⟩,Z1621,Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3575,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1124 7),Z4088,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1886,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z565,Z3817,Z565,Z565⟩,⟨Z1375,Z4161,Z1375,Z1375⟩,(R u57 Z2080 57),Z2793⟩,⟨⟨(R u71 Z726 71),Z3949,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,(R (R Z2323 u105 105) u125 125),(R (R u123 Z3050 123) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3384,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z998,(R Z4036 u100 100),Z998,Z998⟩,(R u1 Z1656 1),(R Z2458 u64 64)⟩,⟨⟨Z421,Z3632,Z421,Z421⟩,⟨Z1181,(R Z4105 u100 100),Z1181,Z1181⟩,(R u70 Z1938 70),(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,(R u60 Z1394 60),Z2161,Z2824⟩,⟨⟨Z777,Z3966,Z777,Z777⟩,Z1531,Z2346,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3441,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1039,Z4053,Z1039,Z1039⟩,(R Z1741 u100 100),Z2486⟩,⟨⟨Z463,Z3696,Z463,Z463⟩,⟨(R u57 Z1225 57),Z4123,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1974 7),Z2730⟩,⟨⟨(R u6 Z642 6),Z3908,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1428,Z2225,Z2849⟩,⟨⟨(R u65 Z824 65),Z3985,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1555,Z2371,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3512,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1077 6),Z4070,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u52 Z1802 52),Z2548⟩,⟨⟨Z510,Z3746,Z510,Z510⟩,⟨Z1307,Z4141,Z1307,Z1307⟩,Z2013,Z2768⟩,⟨⟨(R u70 Z679 70),Z3926,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1482,Z2253,Z2909⟩,⟨⟨Z884,Z4001,Z884,Z884⟩,Z1581,Z2393,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z4023,Z939,Z939⟩,Z1628,Z2424⟩,⟨⟨Z368,Z3591,Z368,Z368⟩,⟨(R u7 Z1130 7),Z4092,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1895,(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z574,Z3830,Z574,Z574⟩,Z1380,Z2117,Z2802⟩,⟨⟨(R u71 Z732 71),Z3954,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,(R (R Z2328 u105 105) u125 125),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3390,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1002 u116 116),Z4040,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R (R Z1687 u105 105) u113 113),Z2462⟩,⟨⟨Z437,Z3642,Z437,Z437⟩,⟨Z1194,(R Z4109 u100 100),Z1194,Z1194⟩,(R u70 Z1946 70),Z2700⟩,⟨⟨Z616,Z3879,Z616,Z616⟩,Z1404,(R (R Z2168 u105 105) u122 122),Z2835⟩,⟨⟨Z786,Z3970,Z786,Z786⟩,Z1535,Z2357,Z3200⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3469,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,Z4057,Z1048,Z1048⟩,Z1748,(R u57 Z2496 57)⟩,⟨⟨Z472,Z3708,Z472,Z472⟩,⟨(R u57 Z1235 57),Z4127,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1979,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3913,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1453,(R u60 Z2229 60),Z2858⟩,⟨⟨Z847,Z3989,Z847,Z847⟩,Z1564,Z2379,Z3247⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3522,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z4075,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1821,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z521,Z3758,Z521,Z521⟩,⟨(R (R Z1319 u89 89) u122 122),Z4146,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2034,Z2780⟩,⟨⟨(R u7 Z691 7),Z3930,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,(R (R Z2273 u100 100) u124 124),(R u57 Z2924 57)⟩,⟨⟨Z894,Z4005,Z894,Z894⟩,Z1587,Z2399,(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z916,Z4012,Z916,Z916⟩,(R Z1609 u64 64),Z2411⟩,⟨⟨(R u71 Z312 71),Z3564,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4080,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1874 u5 5),(R u52 Z2597 52)⟩,⟨⟨Z528,Z3773,Z528,Z528⟩,⟨Z1334,Z4152,Z1334,Z1334⟩,(R Z2060 u100 100),Z2785⟩,⟨⟨(R u7 Z701 7),Z3939,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1494,Z2283,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3372,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4028,Z952,Z952⟩,Z1636,Z2435⟩,⟨⟨(R u1 Z379 1),Z3611,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4097,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1918 6),(R u52 Z2657 52)⟩,⟨⟨Z580,Z3841,Z580,Z580⟩,Z1386,(R Z2138 u58 58),Z2808⟩,⟨⟨Z758,Z3959,Z758,Z758⟩,Z1522,Z2337,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z162,Z3418,Z162,Z162⟩,⟨Z1019,Z4046,Z1019,Z1019⟩,Z1716,Z2473⟩,⟨⟨Z450,Z3661,Z450,Z450⟩,⟨Z1204,Z4115,Z1204,Z1204⟩,Z1952,Z2713⟩,⟨⟨(R Z627 u69 69),Z3885,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1413,(R Z2193 u59 59),Z2840⟩,⟨⟨(R u1 Z798 1),Z3978,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1545,Z2362,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3488,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,Z4063,Z1057,Z1057⟩,Z1770,(R u57 Z2505 57)⟩,⟨⟨Z495,Z3719,Z495,Z495⟩,⟨Z1280,Z4133,Z1280,Z1280⟩,(R u71 Z1997 71),Z2754⟩,⟨⟨(R u70 Z667 70),Z3918,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,(R u60 Z2235 60),Z2889⟩,⟨⟨Z863,Z3994,Z863,Z863⟩,Z1570,Z2385,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4016,Z925,Z925⟩,Z1618,Z2415⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3570,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,Z2607⟩,⟨⟨Z540,Z3805,Z540,Z540⟩,⟨(R Z1348 u59 59),Z4157,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2074 57),Z2790⟩,⟨⟨(R u71 Z720 71),Z3946,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,Z2304,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3378,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z980,Z4033,Z980,Z980⟩,(R u1 Z1644 1),Z2446⟩,⟨⟨(R u65 Z399 65),Z3616,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),(R Z4102 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1925 6),(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨(R Z601 u5 5),Z3868,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u60 Z1390 60),Z2154,Z2820⟩,⟨⟨Z771,Z3963,Z771,Z771⟩,Z1528,Z2342,Z3158⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3427,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z4050,Z1034,Z1034⟩,Z1725,Z2483⟩,⟨⟨Z457,Z3686,Z457,Z457⟩,⟨Z1213,Z4119,Z1213,Z1213⟩,(R u7 Z1967 7),Z2725⟩,⟨⟨Z633,Z3904,Z633,Z633⟩,(R Z1424 u124 124),(R Z2218 u105 105),Z2845⟩,⟨⟨(R u1 Z811 1),Z3982,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1550,Z2367,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3498,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),Z4067,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1795 u100 100),(R u52 Z2542 52)⟩,⟨⟨Z504,Z3735,Z504,Z504⟩,⟨(R Z1292 u58 58),Z4138,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2003 71),Z2761⟩,⟨⟨(R u70 Z674 70),Z3923,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1479 u89 89) u125 125),(R u60 Z2242 60),(R Z2906 u116 116)⟩,⟨⟨Z878,Z3998,Z878,Z878⟩,Z1575,Z2389,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R Z4020 u100 100),Z931,Z931⟩,Z1623,Z2420⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3578,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1126 7),Z4089,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1889,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z566,Z3823,Z566,Z566⟩,⟨Z1376,Z4163,Z1376,Z1376⟩,(R u57 Z2081 57),Z2794⟩,⟨⟨(R u71 Z727 71),Z3950,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,(R (R Z2325 u105 105) u125 125),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3385,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z999 u116 116),Z4037,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1670 65),(R Z2459 u64 64)⟩,⟨⟨Z424,Z3633,Z424,Z424⟩,⟨Z1186,(R Z4106 u100 100),Z1186,Z1186⟩,(R u70 Z1940 70),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z610,Z3876,Z610,Z610⟩,(R u60 Z1395 60),(R (R Z2164 u105 105) u122 122),Z2829⟩,⟨⟨Z778,Z3967,Z778,Z778⟩,Z1532,Z2348,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3443,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1041,Z4054,Z1041,Z1041⟩,(R Z1742 u100 100),Z2487⟩,⟨⟨Z466,Z3701,Z466,Z466⟩,⟨(R u57 Z1226 57),Z4124,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1976 7),Z2736⟩,⟨⟨(R u6 Z644 6),Z3909,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1450,(R u60 Z2226 60),Z2850⟩,⟨⟨(R u65 Z830 65),Z3986,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1561,Z2372,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3517,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4071,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u52 Z1805 52),(R u52 Z2554 52)⟩,⟨⟨Z512,Z3749,Z512,Z512⟩,⟨Z1312,Z4142,Z1312,Z1312⟩,Z2016,Z2770⟩,⟨⟨Z682,Z3927,Z682,Z682⟩,Z1485,Z2256,(R Z2910 u116 116)⟩,⟨⟨Z886,Z4002,Z886,Z886⟩,Z1584,Z2394,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z4024,Z945,Z945⟩,Z1629,Z2430⟩,⟨⟨(R u1 Z370 1),Z3593,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4093,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1900 u69 69),(R u52 Z2653 52)⟩,⟨⟨Z575,Z3833,Z575,Z575⟩,Z1381,Z2118,Z2803⟩,⟨⟨Z735,(R Z3955 u100 100),Z735,Z735⟩,Z1517,Z2329,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3412,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1003 u116 116),Z4041,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1693,Z2463⟩,⟨⟨Z440,Z3644,Z440,Z440⟩,⟨Z1196,(R Z4111 u100 100),Z1196,Z1196⟩,(R u70 Z1947 70),Z2701⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,Z1406,(R Z2169 u122 122),Z2836⟩,⟨⟨Z787,Z3971,Z787,Z787⟩,Z1537,Z2358,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3470,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1754,(R u57 Z2497 57)⟩,⟨⟨Z474,Z3710,Z474,Z474⟩,⟨Z1269,Z4128,Z1269,Z1269⟩,(R u71 Z1988 71),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3914,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1454,Z2230,Z2859⟩,⟨⟨Z850,Z3990,Z850,Z850⟩,Z1565,Z2380,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3524,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4076,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,(R (R Z2590 u113 113) u116 116)⟩,⟨⟨Z522,Z3759,Z522,Z522⟩,⟨(R (R Z1320 u89 89) u122 122),Z4147,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2040,Z2781⟩,⟨⟨(R u7 Z694 7),Z3931,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1490,(R (R Z2274 u100 100) u124 124),(R u57 Z2925 57)⟩,⟨⟨Z896,Z4006,Z896,Z896⟩,Z1588,Z2401,(R Z3312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z4013,Z921,Z921⟩,(R Z1610 u64 64),Z2412⟩,⟨⟨(R u71 Z313 71),Z3566,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1875 u5 5),(R u52 Z2598 52)⟩,⟨⟨Z531,Z3774,Z531,Z531⟩,⟨(R Z1344 u59 59),Z4153,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 Z2067 57),Z2786⟩,⟨⟨(R u7 Z703 7),Z3942,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,Z2297,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3373,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z958 52),Z4030,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1637,Z2436⟩,⟨⟨(R u1 Z383 1),Z3613,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1150 71),Z4098,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z590,Z3854,Z590,Z590⟩,Z1387,(R Z2140 u58 58),Z2811⟩,⟨⟨Z760,Z3960,Z760,Z760⟩,Z1523,Z2339,(R u57 Z3122 57)⟩⟩,⟨⟨⟨Z163,Z3422,Z163,Z163⟩,⟨Z1022,Z4047,Z1022,Z1022⟩,Z1717,Z2475⟩,⟨⟨Z451,Z3666,Z451,Z451⟩,⟨Z1207,Z4116,Z1207,Z1207⟩,Z1958,Z2719⟩,⟨⟨(R Z628 u69 69),Z3886,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1415,(R Z2194 u59 59),Z2841⟩,⟨⟨(R u1 Z802 1),Z3979,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1546,Z2363,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3489,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1060 6),Z4064,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1784,(R u57 Z2506 57)⟩,⟨⟨Z496,Z3721,Z496,Z496⟩,⟨Z1281,Z4134,Z1281,Z1281⟩,(R u71 Z1999 71),Z2755⟩,⟨⟨(R u70 Z668 70),Z3920,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1476 u89 89) u125 125),(R u60 Z2237 60),Z2895⟩,⟨⟨Z868,Z3995,Z868,Z868⟩,Z1571,Z2386,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z4017,Z926,Z926⟩,Z1619,Z2416⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3572,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,(R Z2620 u59 59)⟩,⟨⟨Z552,Z3806,Z552,Z552⟩,⟨(R u123 Z1355 123),Z4158,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u57 Z2076 57),Z2791⟩,⟨⟨(R u71 Z721 71),Z3947,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,Z2306,(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3380,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z985,Z4034,Z985,Z985⟩,(R u1 Z1647 1),Z2448⟩,⟨⟨(R u65 Z405 65),Z3619,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),(R Z4103 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1926,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨(R Z602 u5 5),Z3873,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u60 Z1391 60),Z2156,Z2821⟩,⟨⟨Z772,Z3964,Z772,Z772⟩,Z1529,Z2343,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3428,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,(R Z4051 u100 100),Z1035,Z1035⟩,Z1727,Z2484⟩,⟨⟨Z459,Z3689,Z459,Z459⟩,⟨(R u57 Z1220 57),Z4121,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1968 7),Z2726⟩,⟨⟨(R u6 Z635 6),Z3905,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1425 u124 124),Z2223,Z2846⟩,⟨⟨Z814,Z3983,Z814,Z814⟩,Z1552,Z2368,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3501,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1073 6),Z4068,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1797 u100 100),(R u52 Z2544 52)⟩,⟨⟨Z506,Z3737,Z506,Z506⟩,⟨(R Z1293 u58 58),Z4139,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2004 71),Z2762⟩,⟨⟨(R u70 Z676 70),Z3924,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1480 u89 89) u125 125),(R u60 Z2243 60),(R Z2907 u116 116)⟩,⟨⟨Z880,Z3999,Z880,Z880⟩,Z1576,Z2390,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z4021,Z933,Z933⟩,Z1624,Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3579,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),(R Z4090 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1890,(R u52 Z2650 52)⟩,⟨⟨Z568,Z3824,Z568,Z568⟩,⟨Z1378,Z4164,Z1378,Z1378⟩,(R u57 Z2083 57),Z2796⟩,⟨⟨(R u71 Z729 71),Z3951,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,(R Z2326 u125 125),(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3386,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1000 u116 116),Z4038,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1673 65),(R Z2460 u64 64)⟩,⟨⟨Z431,Z3635,Z431,Z431⟩,⟨Z1191,(R Z4107 u100 100),Z1191,Z1191⟩,(R u70 Z1941 70),(R u52 Z2666 52)⟩,⟨⟨Z612,Z3877,Z612,Z612⟩,Z1402,(R (R Z2166 u105 105) u122 122),Z2833⟩,⟨⟨Z781,Z3968,Z781,Z781⟩,Z1533,Z2351,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3445,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1043,Z4055,Z1043,Z1043⟩,(R Z1745 u100 100),(R u57 Z2490 57)⟩,⟨⟨Z468,Z3703,Z468,Z468⟩,⟨(R u57 Z1229 57),Z4125,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1977 7),Z2742⟩,⟨⟨(R u6 Z647 6),Z3910,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1451,Z2227,Z2855⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3987,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1562,Z2374,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3519,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4072,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u52 Z1811 52),Z2586⟩,⟨⟨Z513,Z3756,Z513,Z513⟩,⟨(R (R Z1317 u89 89) u122 122),Z4143,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2022,Z2771⟩,⟨⟨Z686,Z3928,Z686,Z686⟩,Z1486,Z2262,(R Z2911 u116 116)⟩,⟨⟨Z889,Z4003,Z889,Z889⟩,Z1585,Z2396,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3341,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z949,Z4025,Z949,Z949⟩,Z1631,Z2432⟩,⟨⟨(R u1 Z373 1),Z3596,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4094,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1901 u69 69),(R u52 Z2654 52)⟩,⟨⟨Z576,Z3835,Z576,Z576⟩,(R u60 Z1382 60),Z2121,Z2804⟩,⟨⟨Z739,(R Z3956 u100 100),Z739,Z739⟩,Z1518,Z2330,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3413,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4042,Z1004,Z1004⟩,Z1695,Z2464⟩,⟨⟨Z442,Z3651,Z442,Z442⟩,⟨Z1198,(R Z4112 u100 100),Z1198,Z1198⟩,(R u70 Z1949 70),Z2704⟩,⟨⟨Z619,Z3881,Z619,Z619⟩,Z1407,Z2170,Z2837⟩,⟨⟨Z789,Z3972,Z789,Z789⟩,Z1538,Z2359,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3471,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),Z4059,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1760,(R u57 Z2499 57)⟩,⟨⟨Z484,Z3713,Z484,Z484⟩,⟨Z1270,Z4130,Z1270,Z1270⟩,(R u71 Z1991 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z653 6),(R Z3915 u100 100),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1456,(R u60 Z2231 60),(R u52 Z2865 52)⟩,⟨⟨Z854,(R Z3991 u100 100),Z854,Z854⟩,Z1566,Z2381,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3545,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4077,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1854,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z525,Z3760,Z525,Z525⟩,⟨(R Z1321 u122 122),Z4148,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2045,Z2782⟩,⟨⟨(R u7 Z695 7),Z3932,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1491,Z2276,(R u57 Z2926 57)⟩,⟨⟨Z898,Z4007,Z898,Z898⟩,Z1593,Z2404,(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z923,Z4014,Z923,Z923⟩,Z1616,Z2413⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3568,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,Z4082,Z1105,Z1105⟩,Z1879,(R u52 Z2600 52)⟩,⟨⟨Z533,Z3789,Z533,Z533⟩,⟨(R Z1345 u59 59),Z4154,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2070 57),Z2787⟩,⟨⟨(R u7 Z704 7),Z3943,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,Z2299,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3375,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z964 52),Z4031,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1638,Z2440⟩,⟨⟨(R u1 Z386 1),Z3614,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1152 71),Z4100,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1923 6),(R u52 Z2659 52)⟩,⟨⟨Z596,Z3861,Z596,Z596⟩,(R u60 Z1388 60),(R Z2141 u58 58),Z2814⟩,⟨⟨Z761,Z3961,Z761,Z761⟩,Z1525,Z2340,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3424,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1027 u5 5),Z4048,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1718,Z2476⟩,⟨⟨Z453,Z3670,Z453,Z453⟩,⟨Z1210,Z4117,Z1210,Z1210⟩,(R u7 Z1962 7),Z2721⟩,⟨⟨(R Z630 u69 69),Z3899,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1418,(R Z2195 u59 59),Z2843⟩,⟨⟨(R u1 Z806 1),Z3980,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1547,Z2365,Z3211⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3491,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),(R Z4065 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1786,Z2511⟩,⟨⟨Z501,Z3722,Z501,Z501⟩,⟨Z1283,Z4135,Z1283,Z1283⟩,(R u71 Z2000 71),Z2758⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1477 u89 89) u125 125),(R u60 Z2239 60),Z2899⟩,⟨⟨Z873,Z3996,Z873,Z873⟩,Z1572,Z2387,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z4018,Z928,Z928⟩,Z1620,Z2418⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3574,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1120 7),Z4086,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1884,(R u123 Z2638 123)⟩,⟨⟨Z564,Z3816,Z564,Z564⟩,⟨(R Z1369 u89 89),Z4160,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u57 Z2078 57),Z2792⟩,⟨⟨(R u71 Z723 71),Z3948,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,Z2311,(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3382,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z991,Z4035,Z991,Z991⟩,(R u1 Z1653 1),(R Z2456 u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3620,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1158,(R Z4104 u100 100),Z1158,Z1158⟩,(R u70 Z1935 70),(R u52 Z2663 52)⟩,⟨⟨Z607,Z3874,Z607,Z607⟩,(R u60 Z1393 60),Z2158,Z2823⟩,⟨⟨Z775,Z3965,Z775,Z775⟩,Z1530,Z2345,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3434,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,Z1736,Z2485⟩,⟨⟨Z460,Z3690,Z460,Z460⟩,⟨(R u57 Z1223 57),Z4122,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1971 7),Z2729⟩,⟨⟨(R u6 Z638 6),Z3906,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1426 u124 124),Z2224,Z2847⟩,⟨⟨(R u65 Z821 65),Z3984,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1553,Z2369,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3506,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),Z4069,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,Z2547⟩,⟨⟨Z507,Z3739,Z507,Z507⟩,⟨(R Z1294 u58 58),Z4140,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,Z2764⟩,⟨⟨(R u70 Z677 70),Z3925,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,Z2250,(R Z2908 u116 116)⟩,⟨⟨Z882,Z4000,Z882,Z882⟩,Z1579,Z2392,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z4022,Z937,Z937⟩,Z1625,Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3589,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1129 7),Z4091,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1892,(R u52 Z2651 52)⟩,⟨⟨Z569,Z3825,Z569,Z569⟩,⟨(R u60 Z1379 60),Z4167,(R u60 Z1379 60),(R u60 Z1379 60)⟩,Z2086,Z2797⟩,⟨⟨(R u71 Z730 71),Z3953,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,(R (R Z2327 u105 105) u125 125),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3388,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1001 u116 116),Z4039,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1679 65),(R Z2461 u64 64)⟩,⟨⟨Z433,Z3641,Z433,Z433⟩,⟨Z1193,(R Z4108 u100 100),Z1193,Z1193⟩,(R u70 Z1944 70),(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z613,Z3878,Z613,Z613⟩,Z1403,(R (R Z2167 u105 105) u122 122),Z2834⟩,⟨⟨Z784,Z3969,Z784,Z784⟩,Z1534,Z2356,Z3198⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3446,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,Z4056,Z1045,Z1045⟩,Z1746,(R u57 Z2493 57)⟩,⟨⟨Z469,Z3707,Z469,Z469⟩,⟨(R u57 Z1234 57),Z4126,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1978 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3911,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1452,Z2228,Z2857⟩,⟨⟨Z845,Z3988,Z845,Z845⟩,Z1563,Z2377,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3521,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4073,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u52 Z1819 52),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z516,Z3757,Z516,Z516⟩,⟨(R (R Z1318 u89 89) u122 122),Z4145,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2028,Z2776⟩,⟨⟨(R u7 Z688 7),Z3929,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,(R (R Z2270 u100 100) u124 124),(R u57 Z2923 57)⟩,⟨⟨Z892,Z4004,Z892,Z892⟩,Z1586,Z2398,Z3310⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3353,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z950,Z4026,Z950,Z950⟩,Z1634,Z2433⟩,⟨⟨(R u1 Z376 1),Z3602,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1144 71),Z4095,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1914 6),(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z578,Z3837,Z578,Z578⟩,(R u60 Z1384 60),Z2124,Z2805⟩,⟨⟨Z749,Z3957,Z749,Z749⟩,Z1519,Z2332,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1013,Z4043,Z1013,Z1013⟩,Z1704,Z2466⟩,⟨⟨Z443,Z3652,Z443,Z443⟩,⟨Z1200,Z4113,Z1200,Z1200⟩,(R u70 Z1950 70),Z2706⟩,⟨⟨Z622,Z3882,Z622,Z622⟩,Z1409,Z2177,Z2838⟩,⟨⟨Z791,Z3975,Z791,Z791⟩,Z1541,Z2360,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1055 u69 69),Z4061,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1763,(R u57 Z2502 57)⟩,⟨⟨Z490,Z3716,Z490,Z490⟩,⟨Z1272,Z4131,Z1272,Z1272⟩,(R u71 Z1993 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),(R Z3916 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,(R u60 Z2233 60),Z2887⟩,⟨⟨Z856,(R Z3992 u100 100),Z856,Z856⟩,Z1567,Z2382,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),(R Z4078 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1860,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z526,Z3762,Z526,Z526⟩,⟨Z1322,Z4149,Z1322,Z1322⟩,Z2051,Z2783⟩,⟨⟨(R u7 Z697 7),Z3935,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1492,Z2277,(R u57 Z2927 57)⟩,⟨⟨Z907,Z4008,Z907,Z907⟩,Z1599,Z2409,(R Z3315 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2436973 ok2436973)
