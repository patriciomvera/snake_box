import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2434438 : Store4 := (node (node (node (node (node (lf 286739) (lf 13624713411) (lf 140754468700348) (lf 286739)) (node (lf 4093878293) (lf 1712209) (lf 3318163) (lf 4093878293)) (node (lf 1384489) (lf 68725987057693) (lf 1867876) (lf 1384489)) (node (lf 11363464594523139899412) (lf 860261) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 1695903) (lf 1630279) (lf 3326211) (lf 1695903)) (node (lf 10805829783) (lf 6107586579) (lf 3408241) (lf 10805829783)) (node (lf 102816082649251) (lf 139103322218653) (lf 102816082649251) (lf 102816082649251)) (node (lf 3825639465) (lf 1941613) (lf 3825639465) (lf 3825639465))) (node (node (lf 99516339658901) (lf 113813212455107) (lf 3326223) (lf 99516339658901)) (node (lf 123156108116120) (lf 5973368903) (lf 3219847) (lf 123156108116120)) (node (lf 8707709976289488486564) (lf 123160269373646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 104466222637210) (lf 139104396091565) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 6789122479188201341064) (lf 15906611405) (lf 3277119) (lf 6789122479188201341064)) (node (lf 125906229436579) (lf 14564368537) (lf 138548666662936) (lf 125906229436579)) (node (lf 131953275027624) (lf 9445746396616225063072) (lf 131953275027624) (lf 131953275027624)) (node (lf 139100905971885) (lf 8892402629997261095088) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 1597587) (lf 55531042021443) (lf 3129406) (lf 1597587)) (node (lf 10537361557) (lf 16174948559) (lf 3391845) (lf 10537361557)) (node (lf 128104984289447) (lf 123709890978005) (lf 125358553464916) (lf 128104984289447)) (node (lf 103366442524820) (lf 7584161893) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 5570207763) (lf 13826056386) (lf 3547567) (lf 5570207763)) (node (lf 12819095707) (lf 46734814781461) (lf 3359091) (lf 12819095707)) (node (lf 7315234853) (lf 1826911) (lf 7315234853) (lf 7315234853)) (node (lf 12416622745) (lf 7315693613) (lf 12416622745) (lf 12416622745))) (node (node (lf 810733705035423890) (lf 5167996997) (lf 3211559) (lf 810733705035423890)) (node (lf 11476967587) (lf 1540282755513466902) (lf 3441021) (lf 11476967587)) (node (lf 4228243499) (lf 53332690051153) (lf 4228243499) (lf 4228243499)) (node (lf 33539064504349) (lf 1135039063399366828) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 7969822190145161560200) (lf 6375989323) (lf 3293515) (lf 7969822190145161560200)) (node (lf 125906229502117) (lf 12765570287955625000986) (lf 125355600674856) (lf 125906229502117)) (node (lf 3557187603) (lf 128108474179749) (lf 3557187603) (lf 3557187603)) (node (lf 1135011022429913244) (lf 24830951474) (lf 1135011022429913244) (lf 1135011022429913244)))) (node (node (node (lf 11275534473) (lf 14295802051) (lf 17249042672) (lf 11275534473)) (node (lf 12684894365) (lf 1080987069898670284) (lf 3408231) (lf 12684894365)) (node (lf 8560118005452542083208) (lf 139103053766869) (lf 125359358771296) (lf 8560118005452542083208)) (node (lf 12819308695) (lf 16175145189) (lf 12819308695) (lf 12819308695))) (node (node (lf 1220629) (lf 15638143173) (lf 3244301) (lf 1220629)) (node (lf 14966841503) (lf 12544200348022960848916) (lf 3375481) (lf 14966841503)) (node (lf 12684992683) (lf 6510338127) (lf 12684992683) (lf 12684992683)) (node (lf 34638710399019) (lf 68727060930637) (lf 34638710399019) (lf 34638710399019))) (node (node (lf 10268893331) (lf 6241787981) (lf 3309867) (lf 10268893331)) (node (lf 55528357437477) (lf 6510288981) (lf 3408255) (lf 55528357437477)) (node (lf 12819226791) (lf 141302345490653) (lf 12819226791) (lf 12819226791)) (node (lf 68723570810925) (lf 16108085422) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 120407194837147) (lf 14966989007) (lf 3391829) (lf 120407194837147)) (node (lf 2751782947) (lf 120960977551514) (lf 116560312827956) (lf 2751782947)) (node (lf 31339638579237) (lf 127558718357668) (lf 31339638579237) (lf 31339638579237)) (node (lf 4228341791) (lf 206715166064696) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 1679533) (lf 15369609413) (lf 3187075) (lf 1679533)) (node (lf 14832607389) (lf 5704933395) (lf 3441003) (lf 14832607389)) (node (lf 3959775267) (lf 123709890928845) (lf 138554572243056) (lf 3959775267)) (node (lf 1564839) (lf 131957033566376) (lf 1564839) (lf 1564839))) (node (node (lf 86321931657363) (lf 1044953874094915720) (lf 3211535) (lf 86321931657363)) (node (lf 123705863954585) (lf 118761551593620) (lf 3473785) (lf 123705863954585)) (node (lf 15906250925) (lf 778319) (lf 15906250925) (lf 15906250925)) (node (lf 105016045559963) (lf 139104396091621) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 1253401) (lf 13758980293) (lf 3424565) (lf 1253401)) (node (lf 95119098552483) (lf 6510288981) (lf 116558433779736) (lf 95119098552483)) (node (lf 132503030849705) (lf 9445746397716005191888) (lf 132503030849705) (lf 132503030849705)) (node (lf 103916399665309) (lf 141303419363561) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 120409073868947) (lf 14966972615) (lf 3424599) (lf 120409073868947)) (node (lf 96218610196643) (lf 68725987057755) (lf 116560715481146) (lf 96218610196643)) (node (lf 29140480991253) (lf 24025825318) (lf 29140480991253) (lf 29140480991253)) (node (lf 105015844126878) (lf 208915598639164) (lf 105015844126878) (lf 105015844126878))))) (node (node (node (node (lf 548899) (lf 13624729795) (lf 139104060407996) (lf 548899)) (node (lf 6241361941) (lf 1513262256791076940) (lf 3490145) (lf 6241361941)) (node (lf 26940786663461) (lf 68725718556749) (lf 1966192) (lf 26940786663461)) (node (lf 103916265447573) (lf 7047258153) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 1695919) (lf 581699) (lf 3350935) (lf 1695919)) (node (lf 12819112095) (lf 1744981) (lf 3441009) (lf 12819112095)) (node (lf 95669055742114) (lf 139103053717709) (lf 95669055742114) (lf 95669055742114)) (node (lf 3825639449) (lf 7584194661) (lf 3825639449) (lf 3825639449))) (node (node (lf 117108525703317) (lf 120410416455883) (lf 3277077) (lf 117108525703317)) (node (lf 2885984291) (lf 6376071239) (lf 3375485) (lf 2885984291)) (node (lf 1433647) (lf 123160269373598) (lf 1433647) (lf 1433647)) (node (lf 103366643761306) (lf 139104127590605) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 7969714099905612644488) (lf 8707854109071898132676) (lf 3350935) (lf 7969714099905612644488)) (node (lf 99517413531813) (lf 15101272217) (lf 98967321215016) (lf 99517413531813)) (node (lf 131953275011240) (lf 1603340847951945796) (lf 131953275011240) (lf 131953275011240)) (node (lf 139100905971869) (lf 9445818464107209818288) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1597603) (lf 55531042086981) (lf 25636356158) (lf 1597603)) (node (lf 12684861595) (lf 15101206733) (lf 3424613) (lf 12684861595)) (node (lf 128104984289445) (lf 139103322218715) (lf 131955623329876) (lf 128104984289445)) (node (lf 101167217803412) (lf 62129454227497) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 10403094675) (lf 15638143175) (lf 3383707) (lf 10403094675)) (node (lf 14966579355) (lf 12544200349672429731908) (lf 3391859) (lf 14966579355)) (node (lf 7315365933) (lf 6510338139) (lf 7315365933) (lf 7315365933)) (node (lf 12416524441) (lf 8389501005) (lf 12416524441) (lf 12416524441))) (node (node (lf 954848893111279762) (lf 6241755211) (lf 3227943) (lf 954848893111279762)) (node (lf 93469629776035) (lf 1540279456575832086) (lf 3473789) (lf 93469629776035)) (node (lf 4228243495) (lf 53332690018385) (lf 4228243495) (lf 4228243495)) (node (lf 68723570860085) (lf 1080994217999302828) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1269787) (lf 6375989319) (lf 3342667) (lf 1269787)) (node (lf 810742502202319010) (lf 122060556427466) (lf 131952670539816) (lf 810742502202319010)) (node (lf 3959840803) (lf 130307497435301) (lf 3959840803) (lf 3959840803)) (node (lf 1135011022429847708) (lf 25233784920) (lf 1135011022429847708) (lf 1135011022429847708)))) (node (node (node (lf 147339658756124) (lf 15369543875) (lf 17249042656) (lf 147339658756124)) (node (lf 14832378013) (lf 696403) (lf 3424615) (lf 14832378013)) (node (lf 8560118009301034123400) (lf 121510733455517) (lf 138553498501216) (lf 8560118009301034123400)) (node (lf 1564857) (lf 132506789388457) (lf 1564857) (lf 1564857))) (node (node (lf 46732801155093) (lf 15637979273) (lf 3260685) (lf 46732801155093)) (node (lf 8191210140627843104918) (lf 121510330671253) (lf 3408249) (lf 8191210140627843104918)) (node (lf 15906218155) (lf 6510338079) (lf 15906218155) (lf 15906218155)) (node (lf 34638576115755) (lf 68727060930605) (lf 34638576115755) (lf 34638576115755))) (node (node (lf 10671562903) (lf 6241755205) (lf 3211569) (lf 10671562903)) (node (lf 55528894308389) (lf 729173) (lf 3441023) (lf 55528894308389)) (node (lf 16040583343) (lf 123710025179345) (lf 16040583343) (lf 16040583343)) (node (lf 68723570810909) (lf 16040706222) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 120407060603027) (lf 13893198023) (lf 3424597) (lf 120407060603027)) (node (lf 3154452519) (lf 122060489179290) (lf 123157382692916) (lf 3154452519)) (node (lf 31339638579221) (lf 129757741613220) (lf 31339638579221) (lf 31339638579221)) (node (lf 1432179320012783646) (lf 206715166064696) (lf 1432179320012783646) (lf 1432179320012783646)))) (node (node (node (lf 13691617436) (lf 15369674949) (lf 3195139) (lf 13691617436)) (node (lf 4228112407) (lf 745555) (lf 3457387) (lf 4228112407)) (node (lf 10994520702001000833058) (lf 139103322218709) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1368215) (lf 24294293578) (lf 1368215) (lf 1368215))) (node (node (lf 99516071190675) (lf 1044953874766020744) (lf 3244303) (lf 99516071190675)) (node (lf 123705863938201) (lf 120960574849172) (lf 3506553) (lf 123705863938201)) (node (lf 12684992677) (lf 778271) (lf 12684992677) (lf 12684992677)) (node (lf 103916399583387) (lf 132507057823949) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 88520954929301) (lf 14027432133) (lf 3522869) (lf 88520954929301)) (node (lf 99517145063587) (lf 5973385241) (lf 123155503644696) (lf 99517145063587)) (node (lf 132503030833321) (lf 8302034753247350751392) (lf 132503030833321) (lf 132503030833321)) (node (lf 139100906021045) (lf 141303419347177) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 837756402579759250) (lf 16040714439) (lf 3490135) (lf 837756402579759250)) (node (lf 11342766243) (lf 68725718605909) (lf 1736788) (lf 11342766243)) (node (lf 11363464596172608782372) (lf 24025546790) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5033730115) (lf 141304224653501) (lf 5033730115) (lf 5033730115))))) (node (node (node (node (lf 141841429446674) (lf 111063963566275) (lf 1153060608667254972) (lf 141841429446674)) (node (lf 6241624093) (lf 14027448525) (lf 3514795) (lf 6241624093)) (node (lf 31338833174565) (lf 68725718556701) (lf 2064508) (lf 31338833174565)) (node (lf 103915996881045) (lf 925801) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 13825851550) (lf 647239) (lf 3449251) (lf 13825851550)) (node (lf 14966595743) (lf 51132995625029) (lf 3457393) (lf 14966595743)) (node (lf 4094009387) (lf 139103053717661) (lf 4094009387) (lf 4094009387)) (node (lf 3825541145) (lf 8389533805) (lf 3825541145) (lf 3825541145))) (node (node (lf 117110136316053) (lf 120410282221763) (lf 3277083) (lf 117110136316053)) (node (lf 2886000675) (lf 6376022087) (lf 3391869) (lf 2886000675)) (node (lf 3288719399) (lf 123160269275294) (lf 3288719399) (lf 3288719399)) (node (lf 104466155389082) (lf 139104127590573) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 7969822186296669536392) (lf 6376005711) (lf 3342661) (lf 7969822186296669536392)) (node (lf 125905692598437) (lf 1794139) (lf 1376296) (lf 125905692598437)) (node (lf 3959857203) (lf 1603340847951945764) (lf 3959857203) (lf 3959857203)) (node (lf 851282596235411612) (lf 9445818463007429755056) (lf 851282596235411612) (lf 851282596235411612)))) (node (node (node (lf 13020446866) (lf 1459221259950268482) (lf 25636356158) (lf 13020446866)) (node (lf 14832345243) (lf 16174948557) (lf 3457381) (lf 14832345243)) (node (lf 6789194545579406164104) (lf 123709890977949) (lf 138552693194836) (lf 6789194545579406164104)) (node (lf 103366241058964) (lf 7047258153) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 10403111059) (lf 14564253833) (lf 3178765) (lf 10403111059)) (node (lf 12819095703) (lf 12544200349672429731860) (lf 3424627) (lf 12819095703)) (node (lf 11879686315) (lf 6510338139) (lf 11879686315) (lf 11879686315)) (node (lf 101716973658265) (lf 8389500973) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 954862087519248530) (lf 7315497035) (lf 3309863) (lf 954862087519248530)) (node (lf 1351717) (lf 1540282755513368598) (lf 3359103) (lf 1351717)) (node (lf 12819243183) (lf 53332555800657) (lf 12819243183) (lf 12819243183)) (node (lf 68723570860077) (lf 1135037413527748780) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 10404368998033204142098) (lf 14027448523) (lf 3178833) (lf 10404368998033204142098)) (node (lf 1026915284316102818) (lf 999920078253801626) (lf 138549740404776) (lf 1026915284316102818)) (node (lf 3959840787) (lf 129757943210180) (lf 3959840787) (lf 3959840787)) (node (lf 1564735) (lf 25233784888) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1417373) (lf 117111747289283) (lf 17248944352) (lf 1417373)) (node (lf 12684861589) (lf 6107603027) (lf 3457383) (lf 12684861589)) (node (lf 8560118009301034107016) (lf 139103053766861) (lf 131956697071716) (lf 8560118009301034107016)) (node (lf 1515687) (lf 15638241449) (lf 1515687) (lf 1515687))) (node (node (lf 10182836931263069331474) (lf 972891882010476680) (lf 3326221) (lf 10182836931263069331474)) (node (lf 1318945) (lf 120960776315076) (lf 3424633) (lf 1318945)) (node (lf 11879686309) (lf 778331) (lf 11879686309) (lf 11879686309)) (node (lf 11584834534455804051498) (lf 68726792429645) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 10671546515) (lf 7315497029) (lf 3326257) (lf 10671546515)) (node (lf 55528894341157) (lf 794713) (lf 3473791) (lf 55528894341157)) (node (lf 8781505959783715651750) (lf 141302345490649) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 11658617006051033448476) (lf 1657386792527921232) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 120409073885339) (lf 14966972619) (lf 3359063) (lf 120409073885339)) (node (lf 3154436131) (lf 1810525) (lf 138550545711156) (lf 3154436131)) (node (lf 33538661834789) (lf 1062977070777794724) (lf 33538661834789) (lf 33538661834789)) (node (lf 12819325103) (lf 208915598770268) (lf 12819325103) (lf 12819325103)))) (node (node (node (lf 148439304618014) (lf 125908377247941) (lf 3219847) (lf 148439304618014)) (node (lf 6375858207) (lf 679955) (lf 3285391) (lf 6375858207)) (node (lf 102816082665643) (lf 123709890928797) (lf 102816082665643) (lf 102816082665643)) (node (lf 104465954029718) (lf 24294293546) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 117108257235091) (lf 1044953874766004360) (lf 3260687) (lf 117108257235091)) (node (lf 88521290514584) (lf 990910679573102740) (lf 3539321) (lf 88521290514584)) (node (lf 15906218149) (lf 123710025195727) (lf 15906218149) (lf 15906218149)) (node (lf 105015911211163) (lf 132507057823917) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 88520954912905) (lf 14832738501) (lf 3391803) (lf 88520954912905)) (node (lf 125905424130211) (lf 15101272277) (lf 125354526933016) (lf 125905424130211)) (node (lf 97318457409704) (lf 9445746397716005126304) (lf 97318457409704) (lf 97318457409704)) (node (lf 139100906021037) (lf 141303419314353) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 981871590655615122) (lf 16040845519) (lf 3391835) (lf 981871590655615122)) (node (lf 11745435815) (lf 68725718605853) (lf 1785946) (lf 11745435815)) (node (lf 11363464596172608782356) (lf 1908841) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5033746499) (lf 140754468831452) (lf 5033746499) (lf 5033746499))))) (node (node (node (node (lf 1335443) (lf 1613893) (lf 3129438) (lf 1335443)) (node (lf 10805813403) (lf 15101206735) (lf 3375461) (lf 10805813403)) (node (lf 31339370061863) (lf 105180088500219139439820828) (lf 123159530176596) (lf 31339370061863)) (node (lf 103366442524836) (lf 860201) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 3422724115) (lf 13893165251) (lf 3482023) (lf 3422724115)) (node (lf 10671579287) (lf 51132995624981) (lf 3482023) (lf 10671579287)) (node (lf 4094009381) (lf 9298167940976408625308) (lf 4094009381) (lf 4094009381)) (node (lf 12416622761) (lf 8389501029) (lf 12416622761) (lf 12416622761))) (node (node (lf 117110136348821) (lf 113263389532354) (lf 3227941) (lf 117110136348821)) (node (lf 11208532131) (lf 1540282755513466950) (lf 3416479) (lf 11208532131)) (node (lf 4228259887) (lf 1843297) (lf 4228259887) (lf 4228259887)) (node (lf 1548349) (lf 1135039063399366860) (lf 1548349) (lf 1548349))) (node (node (lf 7969822190145161576584) (lf 5302214727) (lf 3195211) (lf 7969822190145161576584)) (node (lf 125906229469349) (lf 51133398278171) (lf 116559507521576) (lf 125906229469349)) (node (lf 3557187619) (lf 1603338648727093284) (lf 3557187619) (lf 3557187619)) (node (lf 1135011022429913260) (lf 679987) (lf 1135011022429913260) (lf 1135011022429913260)))) (node (node (node (lf 11342651529) (lf 13758931139) (lf 141304224686305) (lf 11342651529)) (node (lf 10805813397) (lf 16175079633) (lf 3359079) (lf 10805813397)) (node (lf 8560118009301034123428) (lf 121510733455565) (lf 138553095848026) (lf 8560118009301034123428)) (node (lf 846777897163456660) (lf 7584161833) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 84672462880915) (lf 15638077637) (lf 3195149) (lf 84672462880915)) (node (lf 14966579351) (lf 12544182333624451366932) (lf 3252619) (lf 14966579351)) (node (lf 11611234469) (lf 794719) (lf 11611234469) (lf 11611234469)) (node (lf 1531963) (lf 68727060930661) (lf 1531963) (lf 1531963))) (node (node (lf 1237015) (lf 5436448837) (lf 3195179) (lf 1237015)) (node (lf 55528894275619) (lf 1777753) (lf 3383707) (lf 55528894275619)) (node (lf 12819226795) (lf 12986944728738332016672) (lf 12819226795) (lf 12819226795)) (node (lf 68723570860061) (lf 16108085454) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 87421711769747) (lf 14027448519) (lf 3342673) (lf 87421711769747)) (node (lf 1368103) (lf 122060556427418) (lf 1474612) (lf 1368103)) (node (lf 1482805) (lf 129757943210148) (lf 1482805) (lf 1482805)) (node (lf 4228341807) (lf 25233653816) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 1679517) (lf 14295867589) (lf 3162371) (lf 1679517)) (node (lf 14832345237) (lf 5704933443) (lf 3391851) (lf 14832345237)) (node (lf 1400875) (lf 139103053766813) (lf 138553766936676) (lf 1400875)) (node (lf 12819161239) (lf 16175145129) (lf 12819161239) (lf 12819161239))) (node (node (lf 10182981046451145187346) (lf 1044949476048404616) (lf 3162383) (lf 10182981046451145187346)) (node (lf 88521357631641) (lf 120960776315028) (lf 3449251) (lf 88521357631641)) (node (lf 12685025453) (lf 6376087583) (lf 12685025453) (lf 12685025453)) (node (lf 11584825526706189451290) (lf 68726792429613) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 86871620378770) (lf 7315628109) (lf 3391797) (lf 86871620378770)) (node (lf 10773348923201055662114) (lf 729113) (lf 1245208) (lf 10773348923201055662114)) (node (lf 1369121227842879528) (lf 141302345490593) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 103916399665325) (lf 1657386792527921200) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 120409073901723) (lf 16040714443) (lf 3408215) (lf 120409073901723)) (node (lf 1324083581899038754) (lf 53332555817045) (lf 1523770) (lf 1324083581899038754)) (node (lf 33538661834773) (lf 24025825350) (lf 33538661834773) (lf 33538661834773)) (node (lf 12819325087) (lf 208915598770236) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 1433759) (lf 1026937276964839618) (lf 3227907) (lf 1433759)) (node (lf 10805829787) (lf 6107586627) (lf 3375473) (lf 10805829787)) (node (lf 102815948431523) (lf 139103322218701) (lf 102815948431523) (lf 102815948431523)) (node (lf 1515577) (lf 24294015018) (lf 1515577) (lf 1515577))) (node (node (lf 117110136283283) (lf 12175256455500821782594) (lf 3293455) (lf 117110136283283)) (node (lf 123156108132508) (lf 6376071251) (lf 3187075) (lf 123156108132508)) (node (lf 15906349229) (lf 123710025195679) (lf 15906349229) (lf 15906349229)) (node (lf 104466222637226) (lf 139104396091597) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 101715631349909) (lf 15906480325) (lf 3277117) (lf 101715631349909)) (node (lf 99517413499043) (lf 123709622493337) (lf 131951596797976) (lf 99517413499043)) (node (lf 131953275027628) (lf 9445746397715736690848) (lf 131953275027628) (lf 131953275027628)) (node (lf 139100906021021) (lf 9445818464107210014928) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 981886983818403986) (lf 8781650092566125297862) (lf 3277149) (lf 981886983818403986)) (node (lf 11745419427) (lf 68725987057749) (lf 1835104) (lf 11745419427)) (node (lf 11363446580124630417428) (lf 7584161893) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 13356277955) (lf 140754468831420) (lf 13356277955) (lf 13356277955))))))
set_option maxRecDepth 524288 in
private def p2434438 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1172154c2a9081e12f42024481881e0f3427d438d871e179c240838d0a0a06840e384290a0205940d085cf061613f414a83870b760fb22e7c3b90a5b103c1fe438d8a0a14b4154c1a102ca034c1c683ed096605fe244845702fe0aa422e452d8a02103c1dc83fe8a1f0c2c27e4481871e179c2e784fb06520684240852d0b7e06840b284b308ae05f401885eb066a143a296c40f06360a3c1ac4481838e120225ec3b90a011206282840f0bb10e3e1c784e488330b6c01984190a5a05f21c7c38f0a06072c0d08481097a12ca2f5c309056d0e3e1c784e48ae315c42c3c55d080d07be0f78408878b0f0c1e2438f8bce14141c781a10b0e140a2ecc31b0801114e1d18362871f140c0d0838f07da12cc19481af066a114c27e84fb05ba1762229c16508a50ece18081cf07f107360e683b307ed040e2ac83af02060d922f4c1cd07ed179e2ef84ee8bcb0c4415b44bd898a12f22f1c06500ce023c05f45e185260b1a14bc29708b917762ee82ea8bbf13fc27285d709a6109416a85c68bbb02ac17845db8b460bc2024c089005601222ecc311056a0adc17782eb011200ac03d8247840209640108246839305940e445d78a9e13fa229c29308b907260e484528aaf07c40f785268127024c034447f8aae102a223c42b09850c1e183842108fd035e21884470ae6035a2eac21b06e9174e2e984c288eb0ce4203441b867211d42034299834205940e584b30962131422b858902fa0a9c2544297852e0a6420d45d38a861022101c2730406091a2e8c2930591173e0d085810b7d10a6069838d085205ea2e6c2750b450aa61548366883f0a5c14c841685430a8420f45cb83e2102a2e4c0f301e214a22e3c1a107dd17161dc83de8b870a4c2e0c5bb07d516fe1c383ec8b7b07c40f784388b77117425945b985a213fa2dbc16508b913ce14d82c889b713940d084ee898f09c413c823a871713941c5850289830f2400d821d06e512de13c8228895f02ac03d44ad874e0d8a1a1c3a5074e14521a0c34300420d02255c0af00ad127616a82d709b511f6003847c890b0b5427940eb819203aa240c38f07d911f601f847b8316062409d80ec81d704bc07540d181a20d92231c37f06ed004e2318012800b118c002445588c6115200ec481003911a6240846888431274210441f895e107a223c4af088d119e2608466889f130422743e9896e0fa222ec4c7095510fe263847c886b131c22e4433890a11ea1f4c4ad07d1007621f801c802710d400944318862004a210c433002500162108004883f107c002459f86fe167a2d1c2590b45129e007823a8937129c24d4459896e11622dac39d0966125e26384968b6708641ba4437886e00722d8c30103a60fe22d7c3330815114e041817c8837106c002441d82ae004c20e845280c3003c03045ad825e048a24fc12f037d045e08b8532891f127c24745ab844e084c11c45a9899a0faa2afc21906d90f261de855e878f0f1c00c83c88b4f0c94191801a863f0c7c190801a8b4b0b442bc44bf8316061c04a804a895712ac1f44137826e079221bc4bf086d168e1008246887b0ddc21e83628b4302542a9417b82ca05ea239c4b708e5122e25b848a8b3f0ebc1bb84cf07e916762c083ea8b37134c203453d87d2101c29e84ac8b3315fc20345978a960fb22cac4090a8b15141f644a5894e12922c9c3eb0b231584155458f89660fca21dc43b0039120e24284828b1b013c166458b874a0f5a2c4c1cb07f1133e29c84c2893f133c24f4587871e16162c083ec8b070b641f54581885612c22bfc4d3092712dc249457d838e0fe22bdc46109610646031819100d115e614982aa8aef0a4c156456b8ad60d92292c5250ae5040e08183d68a4b1494245457587020faa2b9c3a707ed15c61d1856f87120d8a224c0050892106e260841a887310e400e424d873e0e74126823e87cb0e5c1f2442d885a004a2b6c3f90a960fba20cc1a307dd105e20c841688b70e9c1fa41e98402096410f41e783d200540f343cd88020ffc192855284c3098400d832107990c5e12e821e862b0c5c18a442988b610a41f6456b8a5e0faa2b4c4d30acf10941f5456587420db22b1c21b0579158623884b28aaf150c26144798aae11d623c82c688c3133c23a443d8a72121a0f9c01d03e610f424e8460897b0e941fb444184ca101a214c4290979108e00e84230881157e1dd801a8abb150c243455b84360db22a9c3bf0aa515661bf83788aaf0cbc205455582a2009222bc4c708ad122626384888aa70f0400d45518a8e148a25ac2170569109621284b48a9f0cbc20344cd897212541bc4215842a0ad21e2c3c5003510ae21584cd080d15361fc854b8966131626384c488e3131c238454987e6151e20485458962150e26784cc8a830ddc29fc5390961112e257844a88f311e429ec4b709a512a621584a907d114b629684568a7705940e5817a8a73133c247453784ba006a29ac37106de097c1de801a8a670e8c1ce4531874e0e6a297c4890a5b131c2594495894e1252294c5290009123603c82ee884f109c2464315862a006a21cc439085f004c20ec41d085d105e20b80048a5700140098417097e10b2294c01d0836130421c452788720072292c4250991148e1c283ec8a430e141f5451f84360ad228ec381070a145228dc2d50a21141e16982d50a0d) (ReplayFast.packedGroup 6 0xd8404380bd00f61824015819300c900b600f8233046205340a9822f040e0f8c1cb837d03da0ca431c84130ac2102c1ab80cd09a610941f6819f005a019c23d802b097d00b60168057011201a21a1c51708a614620f5c34307ed042600b801903d501c603881090a92186231dc3430816134c245863786c61402038c1090a9201c40124549816202a431d4071803e01c41188007056e02242ed45398686152428b4071821201c429c83690c6e009403b80b10c77168c176463782a2155609080ca8a7301c408481e90a7202c430c45498746146229cc2ed00ee186213bc54906ce17d424385430a72102c161837680e3042431b83690b4609dc03880b10aa901c617680710aab00942aa814f019518de005821f03d2005c13b4485865212122b0c32906fa1524242c48506cd152628482d30c61121624384298a86102a13bc27705ff02c405482ec84ef001c03d82f082130424010802303f10226044807a84db08c415b41bd830e06340d4860a833315841f5404d80ca019c047804c82c30bfc2844109885206f408483690331042608483970c6e10a40dc816102120cf4138827d0806008c103837d02ba0064118848482c3042431b84290372100c03a81bd03da0df4175824304ee09b400d8231072e15241ac816101be18e626d85948a93006c1038485880607b415b841307c604d42a484db0a8e121428d83ed096612241b380d309c9151e2a386388a9301142e3849d033e152231bc109072218da31cc4db07e518de084800b043e07a400c825b072e0bc417581b9067a09f4011840302bb05742aec41307c5012e0c3818d0352012a084c109043607b41be855d0c6b0cf4319455d82120da42ae46338a0e18c62a383ea8abb0bbc0de81998332032a084c429037a06e42ae824300ea006c1cc80d902820424065455d885206e4201820705d60ca419e857103da0ca41be83430aba16041f580130a3518be2b4840a8c5b135425283d68abb1454205855d06c518ae20a83fc8c530cbc28842ff85fe14422b8c5190ae2145a285c5090ae2142a29fc38106f214fc1f6455b8722156a313c0f306f10f060f083c107fd176e21485da8c4b0e4c09f462382da12a2310c2110569187e07e819c8c3b014c0ce43db8226044409a815e878f0b7c18c82b685970b4c14982cb0c1d0586011801b07b605841e3814087b70f741ed814086e303741b845998b320de230dc40107fa0efc1c6461983ea009230bc1df03ba006a2dfc40f0b7d13a61c0838709d1185614985bb08bd184e1c083628c230c4c187801a8c1f0b4c1f545238b76148a1a4c1a9008a183a09fc0e706920dc412f813e8c1f10640c58099827602640f545838a9e160a306c2ff08b50c6618c831d0035159616885648c13029c304460b811e02f223cc29308f11826016807a883b07a417982eb011a0974193403382de00ca1d4c3a908390f46044801a879f0f3c01183d080670404019438f82de0e3a068c38301a109be11c826f0479159617f82930ac9181e0e583f68a9f12c42a1854e8c0b076c201445988b20fda224c44901ed17de1c485f68c0710240a583788c0312241b145ff874e15cc1b282c9838e03340c3409b8816026c16445fd8526164a2fdc30507f117e62a184748acb134c2688473098a0aac1fa82070ac9099613283d48bef0e8c2b5443d874610f22fac3eb0a5e0d9a2f9c3a706c917c62c085748bdf01e417845ed808a0ada114c23b045208f2226c01d089a03da2e7c1db037d04fe0c58187012a04fa2e3c1870763075c0ec801a827f04fc00d4147828e1022150c3f507f20ec40e7842c853f0a7c15045bf8b7e0c8418f855303ba0ffa2dfc40107fa077c2a9442988520bba045c08b00f515862b082ae8b5f0cd4203459f85fa0fe22c4c337081515de26285728acf0bfc2bc4559829a057a29dc09d03e514de17d83f88a570a5417d82ac8a5309ac1bb44bd84a60fd2165c57b059501ae03581c088bf0b4c1f741fb83f608fa0eac42108be0752031c2e100c5123e0f885ae89030214040857688b3159c26440a180d2019405080be8883082c104852a885309d4178441d81aa0d9220cc04503110ebe11182250a510e360f081e300350dfe1ff83fd03c2078c29b422983fe08a21bac133038504c60e0813103890d26073836e85330d641b080a50179093e0e883b707ed040e0b3845c80270ebc1bf8103080e093c1bb843d0b3e1244249825309121314251836507ee0f540428127002611041a4846f0505093e08184090532101c1bf83af049e128c250848b098a0d941b183f507ee094c04281270551093e081840704d6102414c809d06fe0ebc1ea843708da093c1b1842709960fd412883490505093e135824f065e0a0a081c37f075e134c26884d50916124c26284a506ca0d8c2ac810307ea0fdc1eb812704a60514042841c855310bc0d0429986fe0ebc0a581470ab2123c1eb41a184d602742934033855200cc0d082990b7d0aa62f382a905ba13ea154c03303960e3c2f381a109f610a428083910436147c17a831d0b120f24264837508b2033429d4033871e05942f3838d0552071c01981a105ba143420c82e309c100ce0d08165038e0b3c2e384b308ae05f4240803305c6135a240c1c7034210a428085cf063613ea154c50509020b3c0b285c709660aa418584fd052a)) (q (ReplayFast.packedGroup 6 0x125c1ce4079899a1482025c05b005a012c03c825d056618441d8849f04e901e61188078820b0e9c2804079805a016c02582b7007e011c10b83b1003604140df404b80b600b4025825d062e0ec41b481bf0382063403c83d1020b047c00640ff82c603fc0aa404b82a2016c016810506fa064c103821f002e06f4302820703ca17bc02581c7028214120f2c5070a2e05841a8419382a2016c0168105040e0df40c981bd819a14041b384870a860bac19484068327016c0168105032617bc175833d001a054e01280ff02a5064e03b833f05d9054e2aa802482a3016c01681050bde0da410c83b1038201d4025410584b207a41d88369037e070413a807907a2047c25f402b804200aa044c4710af1016e02d808905ea081c1be821b01a7158427d405b8112016c201839504320e441c684f7071e13ba02dc089072204140448369005a081c1be8231045e086c1ca841101a60d641b08329067a101c269842502a206f4048829900f6016c0d4803b02a606720a8c60f084d041604483910112086c208820706fa0414069c50701a504260d3818681a70fac2598471017f13ec282856709fd02a616982d709b1022604480a9017e00842d185dc817f022405480bf005a034c084833d0b460bc40a8821f004a005c00c83990c12100c0f28191834e187a0a8c15106aa0ff2084c089015202fc31540d981b2032a04bc5390325022605f802d040e0df40c8808905ea025c0464089821208c404441b98a021414009850282130df410f822f03d2005c11882eb05e217743048109067a009407e8411053206ac0ce41938a0e02341f584b309120d0c1b18160832302fc1cc40898112176c05582b6820b0cfc082418f839606da0c5c4db0b09057617580ab05e1054e00680ff004902fe05f80a90a5a02fc05480d304620df4054810902a3176c2f280ab815600aa084c329018f141c2ce40bf86fa02fc0638231072e025c19f855d012e0cfc19e85a3043e0bc400c8017065212bc015800701da04240a6c585033e063c26d40c7817e00b41be8231045e0e5c194814d02a2031c2f383490bd9031e2f3847d001a12ac0ce80c703160acc02384af0bb505460cf8584829b0c5c10f81e905e200640558345004609f40ae41418a4a12b2082c231045e0d6205fc0bf012e034e175808903d102fe20e839706fa179c04482f5069212741f584b3098a018c28240b181a613d2054c311062d025e184831681130bac123826c80c7116c280402d812e084c04b8211005a08bc044809703fe080403182f5040e0df405483cf03ea009413f83290ac2142a044c09704220224031802d062a0c2c117809703fe08040ee81f503ee009428381ed06fa0ffc1ec827f065218ba044c02d00c6025c10083970012081c1be8089083a0bcc18681b903da09dc31c80cd00950226117802d040e02c40f6837d0111025e0168097056608c4031837d04660c2418981ed03ee02fc0c88152815302c40544097805a018c12e837d062e0da41ca809703da18e204bc1930b8d018e031821b012e00b40318369040e0e541c881050616179c20a837e820b0ca40f6837d020a10a42a4410586520bd40f68193030e062c0e38031020a0504149850c828311fc2be409780c6084c031821b00c60da401681ed06fa08c411783950722025c1858507082a0dfc2a3409784ba0ac404b8327003610441af80a30c1607e40a8814f029a05040f3803b01960032158c25d03da18cc18682b10035109e27c838f09e10ac6208835f014602f40fc807b029e053423d4105820a1464286410587f2132423982b109f501ee0d4818a805f00bc006406380f608cc016837d0612041415981ed03f202b4051806302a712743184105805a01ec184822f06220bd4103837d029a054c20983e3011b14e404684b307d6146c1b1842709960fd416a8512811b14e404640a9804202a42d182f280f700b40f48317001201ec08282f3016207e418580b10a890d462fe8508820b00b411781ed040e0df42bf80b10113114c19481ed06fa0d4428b8571072e13b42cc8089020a12121a8c14d02a6008c058832905ea07b41a2835107c614e423f83f48aff00b418b81e9001201ec179456185261466169859286a7174c1fa408d891213141fa834280f70234054807a84eb0ec40c6426d84da0bba038c57f081100b6038802d06a6123428c81f50426003401282750bdd123624684bf05d5152626d83ec86a714640fc80230b4600b41b481ed06fa064c178802b03160d4c2ca4429885212c21a9c39509b500b6016835300e2176c03c8548897f08040064353805a14641a985db005608c42f243538a3207b40fc84bf06520d4c103837d0c7615c22a2c02306890d4e016851903f2054c0a684bf0a8a0d4c2aec5db005617aa1a9c35306aa0f8a2a4c21100191516117855c8a3300842a444bf805a008c00f85a305da09b6015826c88f7079c0a0440b85e20bfe03c800c805b00b417f435789a2102a17fc1e905fe07b41be835708a718d4012435783d20baa016c1f5005902262a2840a805b00b40f482ff03f1015e0458402805b007c0f4802d05d60ca40a68153004608bc0f6820706fa015c285840b09a601a6212860e80af0f8c2078344805b07a403882f105d600b402b402b8056022202bc01f004607a4178823304620bac1178411068a) (ReplayFast.packedGroup 6 0xb7c2bb800b0a010006262860703960fe412b8029025210d40b28421088a015c0f8803701ae00040364057805210d402b80c301af00a426286070252072c1fc825701ad002e00585ea810707240b28029098a072c1fc860704ae1174094834708ae05f41538307006f00a426286070252072c1fc8257031e074a014c16508ba115c0b281cb030213141fc860702f60eb401482a70106095c2108443034600da0c7c4c503960fe421a816508ba0b9c14f80c3031d002e0188181019a002a18ec2fd00690aa62cb83f482d705ac25441bf87560aa2026c04d037d02262f0808908ed0be627e82f90a090bee1c3845d0b1d0ace2a683ea81d3169c0f085a701d206342d380e9064a0f14159837283a70bf4218402785f6009a050c1ad0141019600781d3051e0b8c0fd823d03fe00ec028806485a306a420c42b1807a0192154c3ad080e1024154837684d30a3c1f2406b838e01aa04dc33b0135040e2948406819f0fac2a580d280ff033c03f810281b3117c25984c50606036413441e781da079c21c417f8666101a013c471004e14aa03fc3e702fd01be0d3820a80ab0154037802e807f0b44158400d807e0032037c06f001900e601c800c807b00f40064009801201fa03ec00900f9001e003807c85a7010c18e8562854b00c4027806480e701cc006426985a60a4c2c8845e82c70fd4152836280f7011403d40a1808a028205ec3cd0636058c0bb405580aa003200ec26902361144234801d066e02f210fc391043d024e0208092864301040d4818885230a440c343178356187218ac047063a0ada185c3a30a010bce16e851e85db0e1c272425585c6003c12a427f834e05342d3860483bf09fc1e2832103be100212fc2b5056e097c1e8414f829e032606485ac83a30eb40e883f685570c0c1d583f484ab0a3c1cb823a82ef0c6c15b412b85ba0c6c28f40818b02148201ac54d07d9009e2628471052a14dc1fa82ab0256020412a84210886009c01a817708b9009e013845c85630cbc23c42a18a0a0bec27d429181d2006a13fc3ff07fa077418f40af815e0d1213bc213046d074e06d80fb022105d624485f3019e0ea4262845b0ae603e40ba81d308ba10c414f830684e315d428041f589ca069426b41cd85a613ea0dbc28302ae1154237406d80da030c0db408b839a022c0fa426d87121702135c53501ca006a12ec38b0a01096e1c4850084b313a41f642318356003c1184249801e08a2123c39506e108e62ba852f0c25075e0ad8115027a0f82097c27503ae04bc0e1412382460712119c11f0385025e1cd80970811004e27084df00261372118c15901fa044a0a7c14f038508be11d823904b60a42038c07106ed005600a80e90a69087e1dd855e807700ec00641318762171c0c480e90082006a005c37300160dba091c1310245083e111837684170e5409f42018356187a0fdc2e3051e129a0fac1cd054107ae20783c1063e186a0f4c2250835079e1c08602831f05940c740bd849202f20f2c0e7021106f628185f70a0103e612980f8837702ec1ad40ad899e0de2051c0a3015a019a0dac06302c213ec30684fe8337125c299410d81f604320cac3eb032712c40c5c5430bad058e2d083fc82bb0b842f64155883e188c20b414f829e07020a9c165095105360eb80e3030d04b61db85e8812302441ae4121844a0dda08ec28d04c5042e1c6840281f3095c1b140ed898a12241da84bd0c25036612a83f481a7074c2fd40cb860a12041fc40c784160ed41b140bd84d207ea058c09f010e02f204bc49b09a9023619784fe81170c14181842c80a30144006406984ca09ac251849306ed015e0e58165036901360fb8618809715041f5400b8096002c17a820706fa034a025c00b06120c4417a820706fa012c10d808c8097084400583110436081c1be804b016100b61be859c8017013410082eb009a0804004802d00160bc42ee80568017013410082f1005a002425780870652081c1be821300161044118822f04220d8428585390b720fac02dc4b3091218da005c04d005a080410982f1001212bc00a85dd01160574194800b06fa0e5c076814c805b0134107804d04020bc403a8163005a0134194820706fa016c108850b00d2166a02dc213009900b602682010bba0bc402d8075018e06ec109802d041e0ec2016c37d040e0f741ec802d0826025c19e802501fa0552063c02d037e083c194837d003604741088025067a031a02dc04d04020bc42ee8075005a032c107801b076206fc08e812d00b60092065c04d0426081c1be80b1872e025a02dc27104fa0f8a026c04d072e016c025837d0315016e026805b0326012c016837d032a0e5c08f81bf0276152426680ef0195025e2a484b30912140425680b106cd0136026805b032600b41be80d90b9a0bc42ee8075012e100c1be802d00b601340c980d90b9a17741788075012e0f3c1cc81bb0c560cf401280f90216054a04bc329040e15c422381eb038e06fc08f81210036009410b833d012d03661cc8195023e03ec06c404d80b6064c02583950099065617582ef04b201d400d404d86d20df410d8219009a062e194818a809b08cc118800706fa0bbc03a801b019603bc0cd8195009a02a42d4419380b612342e6840a82c7006c0ee840282a318b420340cb823e032a058c0b109d9042e08581548283))) (q (q (ReplayFast.packedGroup 6 0x83206ec1cd0b8613ea034c3a500d100261728008800f0b94003407d85ca01f2061c2e5068102fe17884fc817b0bac27e40b785de13f205ac2ff09f901ce03984fc814b0c3c27e40a3862613f203ac07509f901de03b84fc81070c4427e4079848a13f2038c33d09f901ae18684fc80cf0c2427e4065848613f2030c2e10251015620780bc80170b74005403781d200da029c391018501460d48064807f0064097403985c20b4a018c1ad041500b6281802382860e14277802306ee124424a84b909aa1484038840708ea027415f85b703e5008e2778143070a008c29084b10a860894203840906760b140a981f28047136c277814302020b0c2cc822305820b0c29e816902ce1122010c0a1011a00b426d84ef0346135c0cf802301fa03ec010804f00a600940288227011a0284007803f051208dc0528213005f10cc28084bb0ae9008604680a1007e00c427784db004603ec14481a309ae003c0cf8021011a028402a800f0bc60b8427d808d014215d428080b7042608641358061007200ba02ac19f0042178c17084fb052612cc258847108c217841108237040e0abc0b984a88063008c26d80fd004a03bc05080310a060e1403c403f8102140a018c4db004603ec27781a309ae023427f819f0146141401f84b3000200c40fb84f6807f02842ba83eb0a02015403340318a0a131421f800109ee048c27e82f905360fe403582e8804713bc26d81a309ae02340cf8023046202d40ce81ed0062009405181f70a0a055c27b4031833e136c27781a309ae02d40ce8023001e04d4088808d0142008414485e305c202fc01f80dd07d613ec14984ff096612c42388461058e088411b8207042608642d282af0036060c018808309f902fe27781a309ae067c26d80b5001e00842f182e109f613fc28083810b0502d60118231001e0444050804f00a6009414480a5086612ec138800f01ba01441138276814b02342e881c903a5008e007813502260234050850307b615642908023040212c402784610ba20b3427d822105c208ba051c1a309ae13fc05084db033e027c17084fb014614042a785748147014c2eb84d3084a183c04f8055017e03ec0ce4061842600e4030409f872e08c400781f909fe028403380a5011a14042ba84b10976118424181d305020a241a78025016a014c051809f0165074e007839703a608ec01082210b1a178a0fcc3970462003c053828f03f6103c012827b04f20f7c2e281d704c20d620f8c38506f1074e1cb8248839716d412c41ab840e18020cbc57b0ae902fe1be838709ca06ac007803f00aa03ec06e8110807f0df41c384e50462003c0f682e305c20b3c012819709ee0a2427f808d09f60df401f8221046e103410384d308e602fc1dc837d044208dc20682070432134c30b847308060bd42d2419786fa08c40d781f880ab0df41c2850305c6023417084fb016e084c10c826b0072015205bc4ff06da0ee420385650a09019e0078231032e074c07d81cb0bc6019c01080b704520a3413541cb80a6072a0e9c00f0222067418b80dd039700942d58050832f08c400780a3004a178c144826f032e08ec0ff811101ba01420e4c2e109f5046e0748400810f021c08d418389f60bdc27f4037857600dc10e836b021503de1d781690305031607b80c5000609320dbc1a9071a0c84148418f829607ca092c6210249060e14e845c83030a3c1c883de82eb0e1c3138103081214ec203415780020d5a0a8c2150249022e0f784370115024e1708092828f0f242ad413f87da03960ba84b280230e4410d82dd051e02e411e80e5002102e616e83190a3d029e05c805300cd021e227852680b7016c050831b0805016e050831b059e0ad405080a70742021c103840f0a3a016c1f640a78bb20282043c12b014100be043802e81430b5427f4093801e06b40ae80930141027e04f80a700cd04a600781ab0252006c1378211026a03ec02882b0826b044409a81128253085c142823c814b131c0578345014a019a032c39700c9049600682b6823b085c1c6410786460efc10b811c81cf0e4c06bc1a7027d025e1c885d480d30e1404b8069080e134c2688493092e0ddc133839a812f0e140948147080e025c24c849b092e109426584a107d60fd41ea834b01ad025e1c280e7012e027421d844b0a4e0e6c1ce81250992132c2498425094a0de41f683d7018a041c07b412587ee0fd40428125049610ba0a3c38509a6134426a8425098a125c25283eb07ea0e6c1ea824b069a0a0a094c38501ce11b4237812908aa101c2c2859902a2134408384c5092e055c1fb8145824a0e7204bc38501ce10241a980710aa2025c26984d109aa092c1338493084a131424b84a506f20fac1fb839d07ae0f541a68125020e06da094c33b086d039e07384d50812051c0a481290b15039e252849507ae05141bc40c381ce069c06185c682fb0b5c26e417b810a0c1a0a0c4e90551048e03b801f024504ce17082bc825305042504115830a060c08a403b8076062206bc2510505030e1dd85b2810701cc017406d86fa0db428e40578042013201bc0e9057608741c6818c805304cc12f400b80360c6425a4001898a00a4080800b01a60002014c4c503960fe422b816f09b6020c2ef400b898a072c1fc86070742115c0b2810100020c040e482fd034613f426b84fb09fe) (ReplayFast.packedGroup 6 0x6c400e4027800613b427a84e904b212e425884950a86040c30185850812027401981f2804b0d1c27782a3027d0086042836501f2049c183401f800606e2003c0070042001c283800707de12cc26281b50011001e00384f1000a142400183810a1a0d1c09f40078a0213bc002800907020fb4259807f039a001a007c10303cd001e1f584b3098a093c24480cf018e10b420f85c102d2110400385f4801b0fac01384b28013000c282400782f20662001c00d000e141c00680030042013a001c003001a023420384d3084a01bc17683ea8007000c006800709f613fc28082d90be1000e0068009000e003c198833309f6140416c83810aea012c25984b90962125c24a854306f210240a581a103e6000c0d98119052d003e27f800d800e0734006800f0b7e103c1dc801f000e13ec14a81eb09ee13bc0b2800505f61394134815b02b20a3c0c0831f07a6101413e8091026d007e28783fc801f00340f58007001e13ec28084ef09ee00140e6838102ca0fc414985ba801f16fc006c00d001e007c002800700de07d40db83c3043201b428184fb039a13dc272860f052607a404084b90b82012c19d849502da088c2e481f0803f003c0068005033e076c0128189030e07d4020803901c2007c01d807d0055003e003800f09f6140c27b829308be12cc25c84b1092e12542a185f90b5e10242ab8467070a148c10781b30499003e006800709f6117c25885430b5e0f3c007402583b60792007c50f03be10240f680250c0a00b40ee861705160864131807900ca003c03b4023813a063a00cc2930812026c0c7400d801a001c281825b0a0213ec01780dd09ee183c0d9819b0965003600c8007004606bc28184fb0a020734277829304da06f41c4816701aa03ac24c84a309a6003200cc0070a0614040e6802f07120fac0f68019096500be2818501039a10241c48568805b143c2014025878a0fec012402b806e021a006c4070812099404e800c805302840274009865a13fa003c009000e008405083ef0962150c00385d6804b01d40e04007800e00b4003840f06360b74017400786360b7415a812b0012001c103802b0b5e134c245851d0189001e18d82dd056a084410b81770256185c2018047008600f401280950052001c09e8139050e01c405e835b0406017c02e823b021a0e62023c2b5042e0124012403780ea0f12014c40300520132017c28f05320d8404782b6804b185c04a83750805003602a8532801300341c68323021e009424e8009009d00ae01582b6804b00340f181e100150036168800d0106009402b8009093a00bc1f7400d804a015c24e8047001a002420183a10312069c15d820704b200dc258832b0855011e0128057001a100c02382bb074208440c680cd00b601cc06d84e90ad6140202dc0bf0b9a02da02bc31b05ba0ada003c11f0466015c00340258012009424e804f83260fba006c11b001a1052023c0470aa6100a023c41508010096004831b05ba0494023802b0256016c0f5802504ba0fcc017c4b10a8616ba015c02f00560ad2023c31b05ba0494023800b023e08cc02b804d0162001c1438088806f08e4288402581b6042200cc497022e173a00bc151003500361dc80e9021600dc2018017003206142604009801204440fa80fd064603fc00b81db04fe10042a984148013067c08881f501fe03f419180f5042e0ad403780170182006408e81ed009e06740c880fb001a00240838205082a057c115822d022a1002004c01700f2090400480c301660092027c017009e1824089802f00ca02bc05b411d893a023428083810c5d044e24e808d0a02065c279411181fa0c8c087c045042e04ca07fc0fd0032005c00540fd833e0e341688189030e011c00d80e303e903d60c4811d057503ae245842507d20d940b883ec81930cb42c240c58a02008c1b140958796006c2d382b7012a100a05cc397021d02ae03382f2814f088c20b4077838a01dc05a8025048e03fa04fc1a90261025e0b58154811301c41ad40878a1e1812030c379024203d406240558292021a01cc14f0385007e00f80c900ad000e2938467073e093400181fd06ee0dec1c1844c805f02f405580be805717342d1802b016d008e18585028023004401c81468023004405c83bd012d003e1b68373072a03aa002c02109b613bc0d184d7000a008c0cf8397001e0954171828f047a08a413d8227096e027c0eb820700aa00bc0448061063206ea044c1cd09f60a84044402f85c6003c11e80a700d6073427d801b0bc20864017405589ae0a3c171800f072e08f419a80a7039a01ac00d8055043202ee1c0850080d702ec035835a814f0b8c03080670375015626b8023009500b616f80548047088412a400589de068c26b84db0042067c002802d05c6003c05380250a060e140118207022203f410d81cd09f60b2c152819881fb140c1c280fc8223081c281838507ce037410d80fd887a1402011c287046a08f41138273096e0e542808503070a118c24a84b909aa0fac2d781cd00ce02f2002c02109de068c26b82e3033e136c00780a70a0608840028235050e008c0124005800a086c28082070a0603f416181110b0e15ba088c3a30a0503f61d18238800b140c002838501b900161c284ef039a0fac259847109f60a4c111816902ce05c40b98005055a066423282530bee)) (q (ReplayFast.packedGroup 5 0x1c01a800b03ea003c0e6800905da001c1f584b10a8607d4002805909f600340008391051e0b8c10f8015080e006c194806a800b13a41f584b30962150c23a84c508e213dc28084fb025a07bc00280ed019610e2007c001008a0b4403d813b078d002e0048007033e002c00b80310152001c0cf83eb096612e425884950a86006423884c5015213dc28084fb025a0014065800e802f000402880348017000407380bb000200d4073803b00160fac25984b90962131424a854309ee009c280400b8002001c0cf82cf005200e400b800b05ea061c0ad81c701720fe407780ac8077001c0cf8067006f000416e8125062a03ec06d8037001500e600082cf00520494005801701f600de0ad80b8806b00d417680a10329000e000800703ea0b4403d800302b900d6003819f01420654018c019017500a600082cf062a028200ec0010632043c00d40198c4a0002008c02d03a9001e004802f00520064008800109ee13ec00e8007070e13940f28031038e135c16d856c8023000400c80e7005213941c380c9002213fa015c00106fa0e1c1c280d709d500a6014838706fa006427280d7000100a61f684b10a8612e424a84b3092e13142388029080e11d41bb837908120cec27d820f0586052c21182ab019611ac0df823f073500a600c80ab00510066004850107020fb42588543097212542598489098a00b407684f7005600641d3838107da12cc24484c5005a12c415483f70c26073c0bd8209085a058c04b40178002038c06d8319002d00ce0b7800180120004017c0690a05001619d85ca800300140004027804e073c2cf4019898a0ecc247800e800f0fb41548035097212c40e784950a8607bc0df400189de00040d78007001213ec0e6829301b2117c0f484b3097212c430a84c5092a150c230816702d2034c0e88019085a029c1bd4001800e002427784f7000212cc0e683ee800f00a40088006804b139c1c383ed097212c424a854302e9008e204840700460de2001c0030131004e0018012803b000c15040078a02001c27780030a0a00741c083ed096613142d884fe803b13fc1c083ed09661314244802d0962150c25c849502fe003a003c01d000e0e04012402d876e0fdc093836480570e041f684b10a8612e424a84b3004e073c18e4027898a04b41c0810301da079c2de8588803b000c1c084f5003a04041f684b9096212542a1860307da12c42a184b9092a12cc1bb8585081202740d08467020610ec22584970b5e018407b401d804e0d1c00382a3003a13a40728258803b041427484e307da14fc2c281cb096612c407980f10912131424b85430c2603441fb85310812) (q (ReplayFast.packedGroup 4 0xc0d7814108b200b407c80850021003e082800500160b3c0fa801702f90016002800b015213ec006c105000606bc1f584590966131424b8063060a0c0c0a28010800b0414005800d001e004c00c82d70009003e0828003001a003c00a80a107d6001425885430c52101a00cc0690a29005e15483ed05ea12cc0d582b4802b0c6401b400b801201a400585028003014c000401180660752007c14d000100360d380008017002c0018001043e027a005c009001e005c0058003002213a402c81cd00190046000807b05a204ec0ec801c801f00640018015002e002c27483eb0966131403184e907d612cc2448347020a1164042800f0606140401984e9020a11641f584b30912131400181af0021006600180150399005e00580170032016427480a1001b003427d40198002000c16881c70762028408782f509d20aca00bc00b09d2000405081a9000600541f584b30912131403185ff02c10056000804505c2057415c80a3014a084400d827501be02d401f400b80160022007c0210a11002e00080510002024c2838195001e002c031400f87020582005c18b098500160008459059215aa001c00b000613ec0028503001200ac0e683eb010212cc258833b067213142a1808b09ed000e001800100de002e002801e800f139c0d284d8800b) (ReplayFast.packedGroup 2 0x1000e00ac0024001800a0bb400380010005001e05d80058012001c002800b03ea000c000802e800f0fb400181af0962150c25c849508ea008a002c009000a003c0e6800d0016000c0d780070049003e0078005001607d428083f1096612242628105000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434438 : (runProg 5 (evenMask 217) (s2434438,get4 s2434438 0) p2434438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h32 h53 h58 h59 h61 h64 h91 h96 h100 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u43 := (R (R (R Z4092 u32 32) u96 96) u107 107)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u60 := (R (R (R Z4099 u32 32) u96 96) u124 124)
  have u63 := (R (R (R Z4101 u32 32) u96 96) u127 127)
  have u49 := (R u57 (R u53 (R u51 Z2499 51) 53) 57)
  have u55 := (R u63 (R u53 (R u51 Z2817 51) 53) 63)
  have good : Claims4 f s2434438 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u65 Z1673 65),(R (R Z3207 u122 122) u125 125),(R u1 Z15 1)⟩,⟨(R u6 Z650 6),Z2011,Z3756,(R u6 Z650 6)⟩,⟨Z951,Z2345,(R (R Z4095 u32 32) u96 96),Z951⟩,⟨(R Z1294 u58 58),(R u60 (R u51 Z2649 51) 60),(R Z1294 u58 58),(R Z1294 u58 58)⟩⟩,⟨⟨(R u71 Z312 71),Z1746,Z3327,(R u71 Z312 71)⟩,⟨(R u71 Z717 71),(R u57 Z2083 57),Z3827,(R u71 Z717 71)⟩,⟨Z1041,Z2371,Z1041,Z1041⟩,⟨(R u60 Z1390 60),Z2753,(R u60 Z1390 60),(R u60 Z1390 60)⟩⟩,⟨⟨Z459,Z1879,Z3390,Z459⟩,⟨(R (R Z791 u72 72) u96 96),(R u43 Z2172 43),Z3868,(R (R Z791 u72 72) u96 96)⟩,⟨Z1105,(R (R Z2429 u107 107) u127 127),Z1105,Z1105⟩,⟨(R (R Z1477 u89 89) u125 125),Z2794,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨Z574,(R u70 Z1951 70),Z3610,Z574⟩,⟨Z880,(R u100 Z2264 100),Z4030,Z880⟩,⟨(R (R Z1214 u72 72) u96 96),Z2487,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,⟨Z1525,Z2908,Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1701,(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),(R u65 Z32 65)⟩,⟨(R u70 Z664 70),(R u100 Z2043 100),Z3776,(R u70 Z664 70)⟩,⟨Z984,Z2356,Z4116,Z984⟩,⟨(R (R Z1318 u89 89) u122 122),(R u60 Z2658 60),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z377 1),(R (R (R Z1798 u67 67) u107 107) u115 115),Z3339,(R u1 Z377 1)⟩,⟨(R u71 Z726 71),Z2126,Z3833,(R u71 Z726 71)⟩,⟨(R u6 Z1076 6),Z2382,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨(R u91 Z1404 91),(R u53 Z2760 53),(R u91 Z1404 91),(R u91 Z1404 91)⟩⟩,⟨⟨(R Z468 u66 66),(R u6 Z1912 6),Z3500,(R Z468 u66 66)⟩,⟨(R u65 Z824 65),(R (R u43 Z2193 43) u59 59),Z3876,(R u65 Z824 65)⟩,⟨(R u7 Z1124 7),Z2437,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨Z1487,(R Z2801 u117 117),Z1487,Z1487⟩⟩,⟨⟨Z579,(R u7 Z1973 7),Z3668,Z579⟩,⟨Z889,(R Z2299 u61 61),Z4041,Z889⟩,⟨(R u57 Z1226 57),Z2583,(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨(R Z1530 u96 96),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R Z1530 u96 96),(R Z1530 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u100 Z1721 100),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z673 70),(R Z2061 u72 72),Z3786,(R u70 Z673 70)⟩,⟨Z1001,Z2361,Z4140,Z1001⟩,⟨(R u91 Z1354 91),(R u100 Z2685 100),(R u91 Z1354 91),(R u91 Z1354 91)⟩⟩,⟨⟨Z421,(R u100 Z1839 100),Z3375,Z421⟩,⟨(R u71 Z732 71),(R Z2142 u58 58),Z3858,(R u71 Z732 71)⟩,⟨(R u70 Z1091 70),(R u63 Z2390 63),(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1430,Z2767,Z1430,Z1430⟩⟩,⟨⟨(R u91 Z503 91),(R u6 Z1920 6),Z3524,(R u91 Z503 91)⟩,⟨Z858,(R u43 Z2224 43),Z3882,Z858⟩,⟨(R u71 Z1153 71),Z2464,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1499,(R (R (R Z2854 u115 115) u117 117) u127 127),Z1499,Z1499⟩⟩,⟨⟨Z610,(R u71 Z1993 71),Z3708,Z610⟩,⟨(R u51 Z902 51),(R (R Z2327 u105 105) u125 125),Z4052,(R u51 Z902 51)⟩,⟨Z1271,(R (R Z2591 u113 113) u122 122),Z1271,Z1271⟩,⟨(R u63 Z1550 63),(R u60 (R (R Z3076 u58 58) u59 59) 60),(R u63 Z1550 63),(R u63 Z1550 63)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u100 Z1731 100),Z3318,(R u70 Z279 70)⟩,⟨(R u70 Z679 70),(R u57 Z2074 57),Z3805,(R u70 Z679 70)⟩,⟨(R u53 Z1022 53),Z2366,Z4163,(R u53 Z1022 53)⟩,⟨(R u123 (R u91 Z1366 91) 123),(R (R Z2695 u115 115) u124 124),(R u123 (R u91 Z1366 91) 123),(R u123 (R u91 Z1366 91) 123)⟩⟩,⟨⟨Z448,(R u100 Z1849 100),Z3384,Z448⟩,⟨Z772,(R (R Z2167 u105 105) u122 122),Z3862,Z772⟩,⟨(R u70 Z1099 70),(R u63 (R u43 Z2399 43) 63),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1457,Z2790,Z1457,Z1457⟩⟩,⟨⟨Z527,(R u70 Z1938 70),Z3566,Z527⟩,⟨Z872,(R u60 Z2235 60),Z4021,Z872⟩,⟨Z1196,Z2482,Z1196,Z1196⟩,⟨Z1513,Z2890,Z1513,Z1513⟩⟩,⟨⟨Z625,(R u71 Z2002 71),Z3719,Z625⟩,⟨Z925,Z2332,Z4079,Z925⟩,⟨Z1277,(R (R (R u51 (R Z2616 u49 49) 51) u55 55) u59 59),Z1277,Z1277⟩,⟨(R (R Z1584 u96 96) u127 127),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z1584 u96 96) u127 127),(R (R Z1584 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u65 Z1679 65),(R (R Z3209 u122 122) u125 125),(R u1 Z17 1)⟩,⟨(R u6 Z651 6),(R (R Z2033 u8 8) u36 36),Z3762,(R u6 Z651 6)⟩,⟨Z952,Z2346,(R (R Z4098 u32 32) u96 96),Z952⟩,⟨Z1307,(R u51 Z2651 51),Z1307,Z1307⟩⟩,⟨⟨(R u71 Z313 71),(R u51 (R u43 Z1760 43) 51),Z3328,(R u71 Z313 71)⟩,⟨(R u71 Z720 71),Z2117,Z3828,(R u71 Z720 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z2372,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,⟨(R u60 Z1391 60),(R u53 Z2754 53),(R u60 Z1391 60),(R u60 Z1391 60)⟩⟩,⟨⟨Z460,Z1880,Z3417,Z460⟩,⟨(R u1 Z798 1),(R u43 Z2175 43),Z3873,(R u1 Z798 1)⟩,⟨Z1110,(R (R Z2431 u107 107) u127 127),Z1110,Z1110⟩,⟨(R (R Z1479 u89 89) u125 125),Z2796,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨Z575,Z1952,Z3613,Z575⟩,⟨Z882,(R u100 Z2267 100),Z4032,Z882⟩,⟨(R (R Z1215 u72 72) u96 96),(R (R Z2562 u49 49) u58 58),(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,⟨Z1526,Z2909,Z1526,Z1526⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1710,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u65 Z33 65)⟩,⟨(R u70 Z667 70),(R u100 Z2048 100),Z3778,(R u70 Z667 70)⟩,⟨Z990,Z2358,Z4119,Z990⟩,⟨(R (R Z1319 u89 89) u122 122),Z2660,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z399 65),(R u100 Z1833 100),Z3341,(R u65 Z399 65)⟩,⟨(R u71 Z727 71),(R Z2138 u58 58),Z3835,(R u71 Z727 71)⟩,⟨(R u6 Z1077 6),(R u43 Z2383 43),(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R u91 Z1409 91),(R u53 Z2761 53),(R u91 Z1409 91),(R u91 Z1409 91)⟩⟩,⟨⟨(R Z469 u66 66),(R u6 Z1914 6),Z3501,(R Z469 u66 66)⟩,⟨(R (R Z840 u89 89) u113 113),(R (R u43 Z2194 43) u59 59),Z3877,(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1127 7),Z2440,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1488,(R Z2802 u117 117),Z1488,Z1488⟩⟩,⟨⟨Z580,(R u7 Z1976 7),Z3670,Z580⟩,⟨(R Z892 u66 66),(R (R Z2323 u105 105) u125 125),Z4044,(R Z892 u66 66)⟩,⟨(R u57 Z1234 57),Z2586,(R u57 Z1234 57),(R u57 Z1234 57)⟩,⟨(R Z1531 u96 96),(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64),(R Z1531 u96 96),(R Z1531 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u100 Z1722 100),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z674 70),(R u57 (R u43 Z2067 43) 57),Z3787,(R u70 Z674 70)⟩,⟨Z1002,Z2362,Z4145,Z1002⟩,⟨(R u123 (R u91 Z1355 91) 123),Z2686,(R u123 (R u91 Z1355 91) 123),(R u123 (R u91 Z1355 91) 123)⟩⟩,⟨⟨Z437,(R u100 Z1841 100),Z3376,Z437⟩,⟨Z735,Z2161,Z3859,Z735⟩,⟨(R u70 Z1093 70),(R u63 Z2392 63),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1439,Z2768,Z1439,Z1439⟩⟩,⟨⟨(R u91 Z506 91),(R u6 Z1923 6),Z3546,(R u91 Z506 91)⟩,⟨Z860,(R u60 (R u43 Z2226 43) 60),Z3883,Z860⟩,⟨(R u71 Z1156 71),Z2466,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1500,(R (R (R Z2858 u115 115) u117 117) u127 127),Z1500,Z1500⟩⟩,⟨⟨Z613,(R u71 Z1997 71),Z3710,Z613⟩,⟨(R u51 Z905 51),(R (R Z2328 u105 105) u125 125),Z4055,(R u51 Z905 51)⟩,⟨Z1272,(R (R Z2592 u113 113) u122 122),Z1272,Z1272⟩,⟨(R (R Z1555 u27 27) u32 32),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R Z1555 u27 27) u32 32),(R (R Z1555 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u100 Z1733 100),Z3319,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z703 7),(R u57 (R u43 Z2076 43) 57),Z3806,(R u7 Z703 7)⟩,⟨(R Z1025 u5 5),Z2367,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R u123 (R u91 Z1368 91) 123),(R (R (R u53 (R Z2721 u49 49) 53) u55 55) u61 61),(R u123 (R u91 Z1368 91) 123),(R u123 (R u91 Z1368 91) 123)⟩⟩,⟨⟨Z450,(R u100 Z1850 100),Z3385,Z450⟩,⟨Z778,(R (R Z2168 u105 105) u122 122),Z3863,Z778⟩,⟨(R u70 Z1100 70),(R u63 (R u43 Z2401 43) 63),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1462,Z2791,Z1462,Z1462⟩⟩,⟨⟨Z554,(R u70 Z1944 70),Z3570,Z554⟩,⟨Z873,(R u60 Z2239 60),Z4024,Z873⟩,⟨Z1202,Z2483,Z1202,Z1202⟩,⟨Z1514,Z2896,Z1514,Z1514⟩⟩,⟨⟨(R Z627 u69 69),(R u71 Z2003 71),Z3722,(R Z627 u69 69)⟩,⟨(R u91 Z926 91),Z2335,(R (R Z4091 u32 32) u96 96),(R u91 Z926 91)⟩,⟨(R Z1291 u58 58),(R (R (R u51 (R Z2620 u49 49) 51) u55 55) u59 59),(R Z1291 u58 58),(R Z1291 u58 58)⟩,⟨(R u1 Z1647 1),Z3199,(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1687 u105 105) u113 113),(R Z3210 u122 122),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z653 6),(R u100 Z2038 100),Z3763,(R u6 Z653 6)⟩,⟨Z953,Z2348,(R (R Z4100 u32 32) u96 96),Z953⟩,⟨Z1312,(R u60 (R u51 Z2652 51) 60),Z1312,Z1312⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u51 (R u43 Z1763 43) 51),Z3333,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z721 71),Z2122,Z3829,(R u71 Z721 71)⟩,⟨(R u6 Z1065 6),Z2374,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨(R u60 Z1395 60),(R u53 Z2755 53),(R u60 Z1395 60),(R u60 Z1395 60)⟩⟩,⟨⟨Z463,Z1883,Z3446,Z463⟩,⟨(R u1 Z804 1),(R u43 Z2181 43),Z3874,(R u1 Z804 1)⟩,⟨(R u7 Z1116 7),(R (R Z2433 u107 107) u127 127),(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2797,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨Z577,(R u7 Z1967 7),Z3641,Z577⟩,⟨Z884,Z2276,(R (R Z4035 u32 32) u96 96),Z884⟩,⟨(R u57 Z1223 57),(R (R Z2563 u49 49) u58 58),(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨(R Z1528 u96 96),Z2911,(R Z1528 u96 96),(R Z1528 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1716 u2 2) u36 36),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z668 70),(R u100 Z2049 100),Z3780,(R u70 Z668 70)⟩,⟨Z998,Z2359,Z4121,Z998⟩,⟨(R (R Z1320 u89 89) u122 122),(R u60 Z2662 60),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z405 65),(R u100 Z1834 100),Z3372,(R u65 Z405 65)⟩,⟨(R u71 Z729 71),(R Z2140 u58 58),Z3837,(R u71 Z729 71)⟩,⟨(R u70 Z1086 70),(R u63 Z2385 63),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1415,(R u53 Z2762 53),Z1415,Z1415⟩⟩,⟨⟨(R Z472 u66 66),(R u6 Z1915 6),Z3505,(R Z472 u66 66)⟩,⟨Z845,(R (R u43 Z2195 43) u59 59),Z3880,Z845⟩,⟨(R u71 Z1144 71),Z2446,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1490,(R Z2804 u117 117),Z1490,Z1490⟩⟩,⟨⟨(R Z602 u5 5),(R u71 Z1988 71),Z3689,(R Z602 u5 5)⟩,⟨(R Z894 u66 66),(R Z2324 u105 105),Z4046,(R Z894 u66 66)⟩,⟨(R u57 Z1235 57),(R (R Z2588 u113 113) u122 122),(R u57 Z1235 57),(R u57 Z1235 57)⟩,⟨Z1534,(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1724,(R (R (R Z3315 u96 96) u124 124) u127 127),(R u70 Z277 70)⟩,⟨(R u70 Z676 70),(R u57 Z2070 57),Z3789,(R u70 Z676 70)⟩,⟨Z1003,Z2363,Z4149,Z1003⟩,⟨(R u123 (R u91 Z1357 91) 123),(R u100 Z2689 100),(R u123 (R u91 Z1357 91) 123),(R u123 (R u91 Z1357 91) 123)⟩⟩,⟨⟨(R Z442 u2 2),(R u100 Z1847 100),Z3380,(R Z442 u2 2)⟩,⟨Z739,(R (R Z2164 u105 105) u122 122),Z3860,Z739⟩,⟨(R u70 Z1095 70),(R u63 (R u43 Z2394 43) 63),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R Z1450 u61 61),Z2770,(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩,⟨⟨(R u91 Z512 91),(R u6 Z1924 6),Z3551,(R u91 Z512 91)⟩,⟨Z863,(R u60 (R u43 Z2229 43) 60),Z3884,Z863⟩,⟨Z1158,Z2467,Z1158,Z1158⟩,⟨(R Z1502 u32 32),(R (R Z2880 u55 55) u64 64),(R Z1502 u32 32),(R Z1502 u32 32)⟩⟩,⟨⟨Z616,(R u71 Z1999 71),Z3716,Z616⟩,⟨(R u51 Z911 51),Z2329,Z4061,(R u51 Z911 51)⟩,⟨Z1274,(R Z2593 u122 122),Z1274,Z1274⟩,⟨(R u91 Z1571 91),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u91 Z1571 91),(R u91 Z1571 91)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1736,Z3320,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z706 7),(R u57 (R u43 Z2080 43) 57),Z3823,(R u7 Z706 7)⟩,⟨Z1032,Z2368,Z1032,Z1032⟩,⟨(R u91 (R Z1369 u89 89) 91),(R (R (R u53 (R Z2722 u49 49) 53) u55 55) u61 61),(R u91 (R Z1369 u89 89) 91),(R u91 (R Z1369 u89 89) 91)⟩⟩,⟨⟨Z451,(R u100 Z1851 100),Z3386,Z451⟩,⟨(R (R Z786 u72 72) u96 96),(R Z2169 u122 122),Z3864,(R (R Z786 u72 72) u96 96)⟩,⟨(R u70 Z1102 70),Z2410,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1468,Z2792,Z1468,Z1468⟩⟩,⟨⟨Z564,(R u70 Z1949 70),Z3591,Z564⟩,⟨Z875,(R u100 Z2260 100),Z4025,Z875⟩,⟨(R (R Z1210 u72 72) u96 96),Z2485,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,⟨Z1516,Z2903,Z1516,Z1516⟩⟩,⟨⟨(R Z628 u69 69),(R u71 Z2004 71),Z3735,(R Z628 u69 69)⟩,⟨(R u91 Z929 91),Z2339,(R (R Z4093 u32 32) u96 96),(R u91 Z929 91)⟩,⟨(R Z1292 u58 58),Z2647,(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨(R u1 Z1653 1),(R (R Z3205 u122 122) u125 125),(R u1 Z1653 1),(R u1 Z1653 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1693,(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R u65 Z31 65)⟩,⟨(R u70 Z661 70),(R u100 Z2042 100),Z3775,(R u70 Z661 70)⟩,⟨Z956,Z2351,Z4115,Z956⟩,⟨(R (R Z1317 u89 89) u122 122),(R u60 (R u51 Z2656 51) 60),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z376 1),(R u100 Z1773 100),Z3335,(R u1 Z376 1)⟩,⟨(R u71 Z723 71),Z2124,Z3830,(R u71 Z723 71)⟩,⟨(R u6 Z1074 6),Z2381,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R u91 Z1403 91),(R u53 Z2758 53),(R u91 Z1403 91),(R u91 Z1403 91)⟩⟩,⟨⟨Z466,(R (R Z1901 u69 69) u117 117),Z3491,Z466⟩,⟨(R u65 Z821 65),(R (R u43 Z2191 43) u59 59),Z3875,(R u65 Z821 65)⟩,⟨(R u7 Z1118 7),Z2435,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1481,(R Z2800 u117 117),Z1481,Z1481⟩⟩,⟨⟨Z578,(R u7 Z1971 7),Z3663,Z578⟩,⟨Z886,Z2283,Z4037,Z886⟩,⟨(R u57 Z1225 57),(R (R Z2565 u49 49) u58 58),(R u57 Z1225 57),(R u57 Z1225 57)⟩,⟨(R Z1529 u96 96),(R u57 Z2928 57),(R Z1529 u96 96),(R Z1529 u96 96)⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u100 Z1720 100),Z3304,(R u100 Z187 100)⟩,⟨(R u70 Z670 70),(R u100 Z2054 100),Z3784,(R u70 Z670 70)⟩,⟨Z999,Z2360,Z4138,Z999⟩,⟨(R Z1321 u122 122),(R u60 Z2665 60),(R Z1321 u122 122),(R Z1321 u122 122)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u100 Z1837 100),Z3373,(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z730 71),(R Z2141 u58 58),Z3854,(R u71 Z730 71)⟩,⟨(R u70 Z1089 70),(R u63 (R u43 Z2388 43) 63),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1428,Z2764,Z1428,Z1428⟩⟩,⟨⟨Z474,(R u6 Z1918 6),Z3519,Z474⟩,⟨Z854,Z2223,Z3881,Z854⟩,⟨(R u71 Z1150 71),(R Z2460 u64 64),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1491,(R (R (R Z2853 u115 115) u117 117) u127 127),Z1491,Z1491⟩⟩,⟨⟨Z607,(R u71 Z1991 71),Z3696,Z607⟩,⟨Z898,(R (R Z2325 u105 105) u125 125),(R (R Z4050 u32 32) u96 96),Z898⟩,⟨Z1269,(R (R Z2589 u113 113) u122 122),Z1269,Z1269⟩,⟨(R u63 Z1549 63),(R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64),(R u63 Z1549 63),(R u63 Z1549 63)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u100 Z1730 100),Z3317,(R u70 Z278 70)⟩,⟨(R u70 Z677 70),(R u57 Z2072 57),Z3803,(R u70 Z677 70)⟩,⟨Z1004,Z2365,Z4151,Z1004⟩,⟨(R u91 Z1365 91),(R u100 Z2692 100),(R u91 Z1365 91),(R u91 Z1365 91)⟩⟩,⟨⟨(R Z443 u2 2),(R u100 Z1848 100),Z3382,(R Z443 u2 2)⟩,⟨Z766,(R (R Z2166 u105 105) u122 122),Z3861,Z766⟩,⟨(R u70 Z1097 70),(R u63 Z2398 63),(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨(R Z1453 u61 61),Z2771,(R Z1453 u61 61),(R Z1453 u61 61)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u6 Z1925 6),Z3564,(R (R Z522 u67 67) u107 107)⟩,⟨(R Z868 u2 2),(R u60 (R u43 Z2233 43) 60),(R (R Z4019 u32 32) u96 96),(R Z868 u2 2)⟩,⟨(R (R Z1184 u8 8) u32 32),Z2471,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,⟨Z1512,(R (R Z2881 u55 55) u64 64),Z1512,Z1512⟩⟩,⟨⟨Z622,(R u71 Z2000 71),Z3718,Z622⟩,⟨(R (R Z919 u3 3) u27 27),Z2330,(R (R Z4077 u32 32) u96 96),(R (R Z919 u3 3) u27 27)⟩,⟨Z1275,(R (R (R u51 (R Z2615 u49 49) 51) u55 55) u59 59),Z1275,Z1275⟩,⟨(R u91 Z1572 91),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u91 Z1572 91),(R u91 Z1572 91)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1744 u66 66),Z3321,(R u71 Z311 71)⟩,⟨(R u71 Z714 71),(R u57 Z2081 57),Z3826,(R u71 Z714 71)⟩,⟨Z1035,Z2369,Z1035,Z1035⟩,⟨Z1375,(R (R (R u53 (R Z2726 u49 49) 53) u55 55) u61 61),Z1375,Z1375⟩⟩,⟨⟨Z457,(R Z1874 u5 5),Z3388,Z457⟩,⟨(R (R Z789 u72 72) u96 96),(R u43 Z2171 43),Z3866,(R (R Z789 u72 72) u96 96)⟩,⟨(R u70 Z1103 70),Z2412,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R (R Z1476 u89 89) u125 125),Z2793,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨Z565,(R u70 Z1950 70),Z3602,Z565⟩,⟨Z876,Z2262,Z4028,Z876⟩,⟨(R (R Z1213 u72 72) u96 96),Z2486,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,⟨Z1517,Z2906,Z1517,Z1517⟩⟩,⟨⟨(R Z631 u69 69),Z2005,Z3746,(R Z631 u69 69)⟩,⟨(R u91 Z935 91),Z2341,(R (R Z4094 u32 32) u96 96),(R u91 Z935 91)⟩,⟨(R Z1293 u58 58),(R u51 Z2648 51),(R Z1293 u58 58),(R Z1293 u58 58)⟩,⟨(R u65 Z1670 65),(R (R Z3206 u122 122) u125 125),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2434438 ok2434438)
