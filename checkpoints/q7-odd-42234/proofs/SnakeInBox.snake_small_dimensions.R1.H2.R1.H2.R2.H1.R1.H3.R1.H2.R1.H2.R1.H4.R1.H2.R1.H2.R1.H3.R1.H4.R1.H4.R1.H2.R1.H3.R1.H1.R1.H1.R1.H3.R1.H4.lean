import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2175833 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178801) (lf 286739) (lf 286739)) (node (lf 8560081976655523119240) (lf 139650191573046) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 6778806339)) (node (node (lf 270353) (lf 3457387) (lf 270353) (lf 270353)) (node (lf 132504104607917) (lf 126459138850916) (lf 132504104607917) (lf 132504104607917)) (lf 15906480325) (lf 136904835899593)) (node (node (lf 101715631349909) (lf 16643981317) (lf 101715631349909) (lf 101715631349909)) (lf 106115288719529) (lf 12617996333166656897094) (lf 140203907735727)) (node (node (lf 7084274890716363292816) (lf 15704662122) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405471) (lf 53332555767885) (lf 15839494332))) (node (node (node (lf 565253) (lf 3522875) (lf 565253) (lf 565253)) (node (lf 1053944579064430763) (lf 14631305280) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120453701) (lf 129757943210180)) (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (lf 11363446580124630417428) (lf 14966972615) (lf 109412288176132714901618730)) (node (node (lf 837756402579759250) (lf 12885426183) (lf 837756402579759250) (lf 837756402579759250)) (lf 7084382990303170461848) (lf 66526426882121) (lf 132507192107185)) (node (node (lf 29140078338083) (lf 123155503644696) (lf 29140078338083) (lf 29140078338083)) (lf 35738356260897) (lf 14832804045) (lf 8121098305))) (node (node (node (lf 79791760533807327459983364) (lf 3342673) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906218149) (lf 136352864600136) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769540) (lf 1908841)) (node (node (lf 117110136348821) (lf 1089553) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835947542) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 12684861589) (lf 15704580202) (lf 12684861589) (lf 12684861589)) (lf 33539064504365) (lf 119311441764505) (lf 1007667)) (node (node (lf 1368103) (lf 125355600674856) (lf 1368103) (lf 1368103)) (lf 869299194036617376) (lf 140202833862863) (lf 3178761))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 16040452267) (lf 131955757547606) (lf 16040452267) (lf 16040452267)) (lf 1053962173263995074) (lf 57731139051561)) (node (node (lf 118207768879251) (lf 14227767301) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136297) (lf 12544182333624451366932) (lf 69826572574823)) (node (node (lf 14966579355) (lf 12885426193) (lf 14966579355) (lf 14966579355)) (lf 12685058221) (lf 136903761928345) (lf 2039929)) (node (node (lf 8486322021408760414342) (lf 128654940913716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55530505150531) (lf 123710025212121) (lf 3277077)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (lf 56630687899719) (lf 6913024035)) (node (node (lf 1319057) (lf 3457393) (lf 1319057) (lf 1319057)) (node (lf 8855301943827363070096) (lf 139653278580836) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5436465223) (lf 136905372803241)) (node (node (lf 101715631349897) (lf 1187847) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297257) (lf 12617996332616565440534) (lf 140203773485263)) (node (node (lf 1335331) (lf 16644186232) (lf 1335331) (lf 1335331)) (lf 140200686117047) (lf 123709890977997) (lf 17114718431))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 4094009387) (lf 128655746220096) (lf 4094009387) (lf 4094009387)) (lf 99135754527527676485877768) (lf 1062977070777794724)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 1712209) (lf 130857723322538)) (node (node (lf 1286173) (lf 14227767303) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 66526963769429) (lf 132507057856721)) (node (node (lf 55528894308389) (lf 131951596797976) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421873) (lf 53332690001999) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 3473749) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449485359) (lf 123159530176596) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 7822230220957885309060) (lf 11274616837) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 105015642742935) (lf 8855446076609906966672) (lf 15906726061)) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (lf 11658630518499585654812) (lf 136903762043081) (lf 1666398938913718322)) (node (node (lf 56628003282983) (lf 136350717116456) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 140202699612367) (lf 3195149))) (node (node (node (lf 1302673) (lf 3457381) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 15302606948) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 66527500509225)) (node (node (lf 7895918115861830975622) (lf 1785861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023605) (lf 121510599237781) (lf 61030076833839)) (node (node (lf 8191210140627843104918) (lf 14228267092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244535) (lf 9150562459341049888920) (lf 16712016057)) (node (node (lf 22542605918217) (lf 102266795671606) (lf 22542605918217) (lf 22542605918217)) (lf 55531042054213) (lf 123710025113761) (lf 3490073)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 10994520702001000833058) (lf 126456320278586) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118210990497987) (lf 59930162274341)) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 139653412798566) (lf 3557187603) (lf 3557187603)) (lf 7449731143) (lf 9150666052579048063144)) (node (node (lf 7969822190145161576584) (lf 11274616839) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 1777753) (lf 9372026984762366017710)) (node (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (lf 7084410014100092207262) (lf 121510733455517) (lf 140203706269886))) (node (node (node (lf 581639) (lf 3375433) (lf 581639) (lf 581639)) (node (lf 11879686315) (lf 116561655005256) (lf 11879686315) (lf 11879686315)) (lf 128107668906183) (lf 61029808136231)) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366241058964) (lf 101553901350691461298487312) (lf 62129722712165)) (node (node (lf 6241624093) (lf 1785863) (lf 6241624093) (lf 6241624093)) (lf 105016045559963) (lf 66526426865689) (lf 1085498367919587536)) (node (node (lf 125906229436579) (lf 100066832859176) (lf 125906229436579) (lf 125906229436579)) (lf 106115691323553) (lf 69825364418591) (lf 3260675))) (node (node (node (lf 9887797121271134814212) (lf 3408215) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4228243495) (lf 131955623329876) (lf 4228243495) (lf 4228243495)) (lf 129206375243971) (lf 66527500755017)) (node (node (lf 30238650343447) (lf 12214255621) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 5839151171) (lf 16175177933)) (node (node (lf 6375596055) (lf 10201735192) (lf 6375596055) (lf 6375596055)) (lf 12685107381) (lf 136904298930389) (lf 2039991)) (node (node (lf 88858040197222780681601030) (lf 105565196386356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13356277955) (lf 9371954918371161194654) (lf 3162383))) (node (node (node (lf 1433735) (lf 3408231) (lf 1433735) (lf 1433735)) (node (lf 91882494582086001678942224) (lf 16644784248) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027432139) (lf 132506789404873)) (node (node (lf 1253401) (lf 15301640197) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 118761551593620) (lf 132507192090855)) (node (node (lf 87045020344130017658339344) (lf 1786001) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956087) (lf 121510733373595) (lf 8523833451)) (node (node (lf 89464347826477860678565896) (lf 117659958689846) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125907571876035) (lf 1013431976714764496) (lf 3359011)))) (node (node (node (node (lf 1089541) (lf 3506487) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 139650460008506) (lf 129205167055019) (lf 129205167055019)) (lf 7896134315035445444742) (lf 13134568224772871192612)) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 16040730831) (lf 1925227)) (node (node (lf 1270031589472165906) (lf 12214255623) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 106115288604825) (lf 48934106603545) (lf 1974385)) (node (node (lf 93469629776035) (lf 109961363914776) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588483047582) (lf 15101305045) (lf 8523751521))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 11879686309) (lf 125357748158536) (lf 11879686309) (lf 11879686309)) (lf 128107668906181) (lf 13208337187768711561254)) (node (node (lf 117110136283283) (lf 1105925) (lf 117110136283283) (lf 117110136283283)) (lf 34638441930775) (lf 132505178595529) (lf 62129722662957)) (node (node (lf 14832345243) (lf 15301640199) (lf 14832345243) (lf 14832345243)) (lf 103366643761306) (lf 66526426767385) (lf 1085498367650955440)) (node (node (lf 125906229502117) (lf 116559507521576) (lf 125906229502117) (lf 125906229502117)) (lf 7121298999747529801888) (lf 123710025195679) (lf 3482023))) (node (node (node (lf 1286277) (lf 3539287) (lf 1286277) (lf 1286277)) (node (lf 11879702695) (lf 123159664394326) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 62129454227529)) (node (node (lf 47832447049751) (lf 12885426181) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558569) (lf 48933972369429) (lf 8855504637150434525356)) (node (node (lf 12819112095) (lf 12080783412) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 136903762026649) (lf 1892567)) (node (node (lf 127004935774371) (lf 14631206964) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 1843297) (lf 3293455))) (node (node (node (lf 1695919) (lf 3539303) (lf 1695919) (lf 1695919)) (node (lf 132503030849705) (lf 128657893703776) (lf 132503030849705) (lf 132503030849705)) (lf 14027432133) (lf 128108608430249)) (node (node (lf 84628054252200188107194376) (lf 15704342533) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288719541) (lf 48934106587207) (lf 140203907735783)) (node (node (lf 106113677893785) (lf 15302008932) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705567) (lf 999920078253801626) (lf 1933532)) (node (node (lf 128104984289445) (lf 126456051843126) (lf 128104984289445) (lf 128104984289445)) (lf 7822338331541218279556) (lf 1013431976446263456) (lf 3457321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118005452542083208) (lf 105565599039546) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47833655337027) (lf 6778806307)) (node (node (lf 401425) (lf 3342701) (lf 401425) (lf 401425)) (node (lf 132504104607913) (lf 128658162139236) (lf 132504104607913) (lf 132504104607913)) (lf 15906611405) (lf 136904835899561)) (node (node (lf 119307817394325) (lf 16644087928) (lf 119307817394325) (lf 119307817394325)) (lf 106115288719513) (lf 12617996333166656897046) (lf 140203773485287)) (node (node (lf 8264866511433774596240) (lf 16107044881) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117051) (lf 53332555767837) (lf 2089087))) (node (node (node (lf 1122437) (lf 3178813) (lf 1122437) (lf 1122437)) (node (lf 1053944579064422562) (lf 123158187999296) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 40136939708425) (lf 129757943210148)) (node (node (lf 46730922074131) (lf 3473785) (lf 46730922074131) (lf 46730922074131)) (lf 11363464594523139899412) (lf 16040714439) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 12886007872) (lf 981871590655615122) (lf 981871590655615122)) (lf 9150449853405433594024) (lf 48934106505241) (lf 132507192074449)) (node (node (lf 55528894275619) (lf 125354526933016) (lf 55528894275619) (lf 55528894275619)) (lf 35738356162593) (lf 14832803997) (lf 8120967233))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906349229) (lf 139651399532616) (lf 15906349229) (lf 15906349229)) (lf 7969930299079227113608) (lf 62129454243941)) (node (node (lf 6641530511650192507012) (lf 1187973) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437233557518980268054) (lf 132506252353737) (lf 15906726117)) (node (node (lf 14832345237) (lf 16107044871) (lf 14832345237) (lf 14832345237)) (lf 33539064504349) (lf 123709622509769) (lf 811091)) (node (node (lf 30239321546787) (lf 126455112319016) (lf 30239321546787) (lf 30239321546787)) (lf 869298094524989600) (lf 140202833862815) (lf 3211529))) (node (node (node (lf 1679533) (lf 3375461) (lf 1679533) (lf 1679533)) (node (lf 12819226791) (lf 136353804124246) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 66528037642313)) (node (node (lf 100615985504407) (lf 14228168788) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136281) (lf 12544200348022960848916) (lf 62129856897071)) (node (node (lf 12819095703) (lf 12886089792) (lf 12819095703) (lf 12819095703)) (lf 12685058205) (lf 9150593986187843240136) (lf 8121032793)) (node (node (lf 8486322024707362447494) (lf 131953475846196) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55531042021443) (lf 123710025212113) (lf 3277079)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 14631256122) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 1876069)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 128658296356966) (lf 3691421747) (lf 3691421747)) (lf 6376005711) (lf 132506789159081)) (node (node (lf 6789122479188201341064) (lf 1187975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 14967054551) (lf 140203773485231)) (node (node (lf 2617548835) (lf 17046683665) (lf 2617548835) (lf 2617548835)) (lf 140200686117039) (lf 15101305051) (lf 17114718399))) (node (node (node (lf 73735) (lf 3440961) (lf 73735) (lf 73735)) (node (lf 3288703013) (lf 131954281152576) (lf 3288703013) (lf 3288703013)) (lf 99135754527527676485861384) (lf 1892455)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524836) (lf 62128917192777) (lf 129758144315562)) (node (node (lf 6241394717) (lf 14228185172) (lf 6241394717) (lf 6241394717)) (lf 67624193450027) (lf 53332287332377) (lf 132507057856689)) (node (node (lf 55528894341157) (lf 136349643374616) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 69825498701911) (lf 3195139))) (node (node (node (lf 7379454313395251101828) (lf 3490133) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443753096) (lf 66528037642343)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 12819292311) (lf 5839167571) (lf 16175177957)) (node (node (lf 4228128799) (lf 17046683655) (lf 4228128799) (lf 4228128799)) (lf 106115557187765) (lf 119311441666201) (lf 2089209)) (node (node (lf 56628540153895) (lf 139649252048936) (lf 56628540153895) (lf 56628540153895)) (lf 5570601027) (lf 140202699612319) (lf 3244301))) (node (node (node (lf 1433745) (lf 3506533) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 15436824678) (lf 1450033) (lf 1450033)) (lf 6241755205) (lf 132506789404901)) (node (node (lf 7896026202252887867526) (lf 1785989) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339638497305) (lf 121510330671253) (lf 69826438324303)) (node (node (lf 1318945) (lf 14362001425) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 9150593986187843141784) (lf 16711884985)) (node (node (lf 89464347826477860678582308) (lf 105565330604086) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55531042086981) (lf 123709890961617) (lf 3522841)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 128655343566906) (lf 129204361732267) (lf 129204361732267)) (lf 127007083520195) (lf 13134568226422340206660)) (node (node (lf 1812127763) (lf 3473779) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 131957099724906) (lf 3959873587) (lf 3959873587)) (lf 7449862223) (lf 8855486620552901755048)) (node (node (lf 7969822190145161560200) (lf 11275395112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 53332287348821) (lf 8855513644349823500462)) (node (node (lf 87650737709102135901454371) (lf 100065759117336) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9371810785588751548590) (lf 14832853197) (lf 8523817073))) (node (node (node (lf 1122439) (lf 3408201) (lf 1122439) (lf 1122439)) (node (lf 11611234469) (lf 117661166649416) (lf 11611234469) (lf 11611234469)) (lf 119311039013061) (lf 13208364209916567371846)) (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163456660) (lf 114912858317001) (lf 59930565189709)) (node (node (lf 10805813403) (lf 1785991) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 66526963769417) (lf 1085498367919587504)) (node (node (lf 99517413531813) (lf 102265856147496) (lf 99517413531813) (lf 99517413531813)) (lf 106115557171377) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 1286289) (lf 3424599) (lf 1286289) (lf 1286289)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 66527500754985)) (node (node (lf 47830836387863) (lf 12214902838) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813353) (lf 5839151123) (lf 16175177901)) (node (node (lf 6375858207) (lf 11274616849) (lf 6375858207) (lf 6375858207)) (lf 12685107373) (lf 123709622493337) (lf 2089191)) (node (node (lf 88859811084653856798556166) (lf 109963242962996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624713411) (lf 9371954918371161129118) (lf 3211535))) (node (node (node (lf 1695879) (lf 3424615) (lf 1695879) (lf 1695879)) (node (lf 97318524526761) (lf 17047437438) (lf 97318524526761) (lf 97318524526761)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 84628054252200188107210772) (lf 15301910628) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023593) (lf 120960574849172) (lf 140203907735787)) (node (node (lf 106113677910169) (lf 15033171985) (lf 106113677910169) (lf 106113677910169)) (lf 34638576148527) (lf 122060556427466) (lf 8523833403)) (node (node (lf 97318121824421) (lf 14631223350) (lf 97318121824421) (lf 97318121824421)) (lf 117111747322053) (lf 8302034753247350751392) (lf 3326245)))) (node (node (node (node (lf 73733) (lf 3522871) (lf 73733) (lf 73733)) (node (lf 129205167022243) (lf 109964048269376) (lf 129205167022243) (lf 129205167022243)) (lf 8486466157489772093574) (lf 13134568226422339960868)) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 139654083887216) (lf 29140480991253) (lf 29140480991253)) (lf 13893198023) (lf 67627415085163)) (node (node (lf 120409073885339) (lf 12214919222) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 53332287348809) (lf 7584211053)) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (lf 9371806279240076607646) (lf 123709890928797) (lf 8523751489))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (node (lf 12685025453) (lf 126457259802696) (lf 12685025453) (lf 12685025453)) (lf 128106595131529) (lf 13208364209916567142438)) (node (node (lf 99516339658901) (lf 1089543) (lf 99516339658901) (lf 99516339658901)) (lf 31339772698647) (lf 132506252353743) (lf 13429734148749316948012)) (node (node (lf 10805813397) (lf 15301927012) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 123709622509781) (lf 1085497268139327664)) (node (node (lf 6641602578041397330052) (lf 117659019165736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 869299194305118384) (lf 123710025162959) (lf 3514795))) (node (node (node (lf 1417349) (lf 3277149) (lf 1417349) (lf 1417349)) (node (lf 12819243183) (lf 125358687682646) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 62129454227497)) (node (node (lf 84022336846697872777953286) (lf 12885991488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953558553) (lf 46734814781461) (lf 1957999)) (node (node (lf 14966595743) (lf 12215001142) (lf 14966595743) (lf 14966595743)) (lf 12953559221) (lf 136904298930377) (lf 1892535)) (node (node (lf 100617059377319) (lf 123157382692916) (lf 100617059377319) (lf 100617059377319)) (lf 46734143692867) (lf 53332690051153) (lf 3326223))) (node (node (node (lf 927837191354318982) (lf 3359083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132504104607919) (lf 131956428636256) (lf 132504104607919) (lf 132504104607919)) (lf 14832771277) (lf 136905372803301)) (node (node (lf 88520954929301) (lf 15704563818) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974313) (lf 52232775720983) (lf 132507192058063)) (node (node (lf 123705863938201) (lf 15435874321) (lf 123705863938201) (lf 123705863938201)) (lf 96114251527134608856825886) (lf 120960977551514) (lf 1933500)) (node (node (lf 128104984289417) (lf 128655075131446) (lf 128104984289417) (lf 128104984289417)) (lf 8412634141899923931268) (lf 1013430876934635680) (lf 3522857))))) (node (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 109963645616186) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834058006599) (lf 7181492323)) (node (node (lf 663569) (lf 3285391) (lf 663569) (lf 663569)) (node (lf 7084346957107568115856) (lf 131956697071716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8707854109071898132676) (lf 128108474212521)) (node (node (lf 101715094446217) (lf 17046683653) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184567) (lf 12617969311018801217558) (lf 131407411994831)) (node (node (lf 8265006124671624773776) (lf 16107315312) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372719) (lf 1567305453124812828) (lf 8523735135))) (node (node (node (lf 1220741) (lf 3277117) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (lf 99135754527527676485877828) (lf 127558718357668)) (node (node (lf 46731190509587) (lf 3506553) (lf 46731190509587) (lf 46731190509587)) (lf 11363464596172608667668) (lf 16040845519) (lf 130307900137643)) (node (node (lf 981886983952629915) (lf 13422362631) (lf 981886983952629915) (lf 981886983952629915)) (lf 9150449853405433594008) (lf 66526426882073) (lf 132507192074417)) (node (node (lf 29140078370853) (lf 126454038577176) (lf 29140078370853) (lf 29140078370853)) (lf 96716463925156082222497824) (lf 8265136760400524181660) (lf 7584096321))) (node (node (node (lf 110512261243017) (lf 3391829) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488486564) (lf 117661971955796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560226109437932765320) (lf 66527500755045)) (node (node (lf 7822122132367603810436) (lf 10200743941) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437260579666835849238) (lf 8265082710607389065360) (lf 130307900350669)) (node (node (lf 14832607389) (lf 16107233392) (lf 14832607389) (lf 14832607389)) (lf 35738221977645) (lf 136904298930391) (lf 811059)) (node (node (lf 56627600613411) (lf 128654135607336) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 122610245099727) (lf 3227913))) (node (node (node (lf 918828892453732484) (lf 3391845) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 16040452263) (lf 139652339056726) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 66528037642281)) (node (node (lf 118208171548823) (lf 14362001413) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542185) (lf 12544200349672429617172) (lf 69826438324327)) (node (node (lf 14966579351) (lf 13422362641) (lf 14966579351) (lf 14966579351)) (lf 7084401006900703232156) (lf 8265118743802991411352) (lf 1693419987324829752)) (node (node (lf 8486322024707295297670) (lf 136351522422836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734412161093) (lf 123710025212065) (lf 3375385)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 123157785346106) (lf 58827831894059) (lf 58827831894059)) (lf 56630687948871) (lf 59930162520133)) (node (node (lf 1712273) (lf 3359091) (lf 1712273) (lf 1712273)) (node (lf 3959857203) (lf 131956831289446) (lf 3959857203) (lf 3959857203)) (lf 5302214727) (lf 136904835670185)) (node (node (lf 7969714099905612644488) (lf 10200743943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703145) (lf 122609976533143) (lf 140203773452463)) (node (node (lf 2885984291) (lf 17046839422) (lf 2885984291) (lf 2885984291)) (lf 140200686117023) (lf 123709890977949) (lf 17114587327))) (node (node (node (lf 188423) (lf 3522881) (lf 188423) (lf 188423)) (node (lf 4094042157) (lf 136352327729216) (lf 4094042157) (lf 4094042157)) (lf 128106595147973) (lf 61029942616103)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 103366442524820) (lf 101553310987325458780586000) (lf 130857655943338)) (node (node (lf 4093878293) (lf 14362001415) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665770) (lf 66526426865737) (lf 132507057660081)) (node (node (lf 88253503491431971867082756) (lf 139648178307096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691389105) (lf 53332690001951) (lf 3219847))) (node (node (node (lf 630789) (lf 3539285) (lf 630789) (lf 630789)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 62129454243913)) (node (node (lf 30238247673875) (lf 12080021509) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 5704933443) (lf 132507057823949)) (node (node (lf 2080595991) (lf 17046757502) (lf 2080595991) (lf 2080595991)) (lf 106115557187757) (lf 136903762043033) (lf 2040039)) (node (node (lf 56628540137507) (lf 100067638165556) (lf 56628540137507) (lf 56628540137507)) (lf 6644342851) (lf 9371954918371161194702) (lf 3260685))) (node (node (node (lf 1695889) (lf 3539301) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 15705260138) (lf 35737416605737) (lf 35737416605737)) (lf 7315497029) (lf 136904835916005)) (node (node (lf 7896026205551489900678) (lf 15033171973) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279119913) (lf 120960776315076) (lf 69826438291535)) (node (node (lf 35736342732825) (lf 14362484822) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211759) (lf 122610379350219) (lf 136904835801273)) (node (node (lf 89464347826474012186542088) (lf 109963377180726) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 112713432342723) (lf 123709890961569) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 131953878499386) (lf 129204227498147) (lf 129204227498147)) (lf 118211393167559) (lf 13134568226422340206628)) (node (node (lf 82814444134824463330082835) (lf 3506547) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691405331) (lf 136355146301546) (lf 3691405331) (lf 3691405331)) (lf 14027448523) (lf 9150634525732254580904)) (node (node (lf 1269787) (lf 12080021511) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 48934106603593) (lf 9372026984762097385646)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (lf 9371810785588751548574) (lf 14832853149) (lf 8523817057))) (node (node (node (lf 1237127) (lf 3457353) (lf 1237127) (lf 1237127)) (node (lf 12684992683) (lf 14631370824) (lf 12684992683) (lf 12684992683)) (lf 128107132035269) (lf 13208364209916567371814)) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 123709085573325) (lf 59930565189677)) (node (node (lf 10537361557) (lf 15033171975) (lf 10537361557) (lf 10537361557)) (lf 104466222637226) (lf 53332287234073) (lf 8892402629997261095088)) (node (node (lf 125905692598437) (lf 105564391079976) (lf 125905692598437) (lf 125905692598437)) (lf 106115557171361) (lf 123710025195727) (lf 3416479))) (node (node (node (lf 1417361) (lf 3473751) (lf 1417361) (lf 1417361)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (lf 120410416439491) (lf 57731273269289)) (node (node (lf 47832447000599) (lf 12482723845) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 1744981) (lf 15906676941)) (node (node (lf 10805829787) (lf 11275477032) (lf 10805829787) (lf 10805829787)) (lf 12685107357) (lf 136903762026697) (lf 2089175)) (node (node (lf 96218610196643) (lf 116560312827956) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 9371954918370892693662) (lf 3244303))) (node (node (node (lf 1433759) (lf 3457383) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 125359358771296) (lf 132503030849709) (lf 132503030849709)) (lf 14832738507) (lf 136904835915977)) (node (node (lf 84628054252196339615170568) (lf 15435874309) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524816023577) (lf 990910679573102740) (lf 132507192090831)) (node (node (lf 123705863954585) (lf 15033573472) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705591) (lf 999920078253801626) (lf 8255266875)) (node (node (lf 128104447402121) (lf 123157516910646) (lf 128104447402121) (lf 128104447402121)) (lf 125907840344261) (lf 1013431976714764448) (lf 3227943)))) (node (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (node (lf 837765199746654370) (lf 116561118134336) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489704943750) (lf 130307766132933)) (node (node (lf 84672462880915) (lf 3408249) (lf 84672462880915) (lf 84672462880915)) (node (lf 11363464596172608782372) (lf 139654620758136) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972619) (lf 109412288176133265261609034)) (node (node (lf 120409073901723) (lf 12482723847) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184537) (lf 66526963769431) (lf 111225344864161882050265136)) (node (node (lf 29139809902627) (lf 117657945423896) (lf 29139809902627) (lf 29139809902627)) (lf 1581121) (lf 15101305037) (lf 8523620417))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906250925) (lf 128656283091016) (lf 15906250925) (lf 15906250925)) (lf 128107668971721) (lf 131407143297191)) (node (node (lf 117108525703317) (lf 1106053) (lf 117108525703317) (lf 117108525703317)) (lf 34638307581975) (lf 123709085556937) (lf 16175177963)) (node (node (lf 12684894365) (lf 15435874311) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 119311441764553) (lf 1007715)) (node (node (lf 8412490009117514285188) (lf 14631108648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 869299194305118368) (lf 140202833862871) (lf 3547567))) (node (node (node (lf 1679493) (lf 3318163) (lf 1679493) (lf 1679493)) (node (lf 16040468655) (lf 126458199326806) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 66527500738633)) (node (node (lf 87421443301523) (lf 13422362629) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023607) (lf 12544200349672429731908) (lf 62129856929895)) (node (node (lf 10671579287) (lf 12482723857) (lf 10671579287) (lf 10671579287)) (lf 12953559213) (lf 123709622395033) (lf 1761463)) (node (node (lf 127005338443943) (lf 125356405981236) (lf 127005338443943) (lf 127005338443943)) (lf 55530236715075) (lf 6510338141) (lf 3490067))) (node (node (node (lf 1187857) (lf 3391851) (lf 1187857) (lf 1187857)) (node (lf 106114751766697) (lf 136354475212896) (lf 106114751766697) (lf 106114751766697)) (lf 15906513101) (lf 132506789388489)) (node (node (lf 119307280507029) (lf 16107044869) (lf 119307280507029) (lf 119307280507029)) (lf 101717107974297) (lf 52232641470535) (lf 132507192058031)) (node (node (lf 123708011454621) (lf 15436226662) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405495) (lf 122060489179290) (lf 1802428)) (node (node (lf 6789194545579406164104) (lf 131953610063926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172895966150788) (lf 6913040483) (lf 3195179))))) (node (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 116560715481146) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151028807) (lf 6913024067)) (node (node (lf 1187977) (lf 3309935) (lf 1187977) (lf 1187977)) (node (lf 8855234388183685070992) (lf 136354743648356) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1695823) (lf 136905372803273)) (node (node (lf 119309428007061) (lf 17046741118) (lf 119309428007061) (lf 119309428007061)) (lf 101717107875993) (lf 12617996333166656798742) (lf 131407411994799)) (node (node (lf 8265006124671490523280) (lf 16643981329) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691372703) (lf 123709890978005) (lf 14093884496544365527102))) (node (node (node (lf 1351813) (lf 3277119) (lf 1351813) (lf 1351813)) (node (lf 3020251173) (lf 126456722931776) (lf 3020251173) (lf 3020251173)) (lf 99135754527523827993837576) (lf 129757741613220)) (node (node (lf 46732801122323) (lf 3539321) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447573) (lf 8781650092566125297862) (lf 130857723322570)) (node (node (lf 981886983818403986) (lf 13422878792) (lf 981886983818403986) (lf 981886983818403986)) (lf 9150449853405433495704) (lf 53332287332425) (lf 132507191877809)) (node (node (lf 55528357437477) (lf 128653061865496) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421881) (lf 1826911) (lf 3162371))) (node (node (node (lf 6198790635083801870468) (lf 3424597) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1433647) (lf 14631469140) (lf 1433647) (lf 1433647)) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 7822230220957683957892) (lf 10201636888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437260579116744491030) (lf 8855378520966094717072) (lf 15906726093)) (node (node (lf 8117414157133615939732) (lf 16643981319) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 123709622509721) (lf 679987)) (node (node (lf 30239724216359) (lf 131952670539816) (lf 30239724216359) (lf 30239724216359)) (lf 4765294659) (lf 140202699612375) (lf 3178765))) (node (node (node (lf 9961593105864873607174) (lf 3424613) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040583343) (lf 15034171488) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 62129453998121)) (node (node (lf 118209782161559) (lf 14362386518) (lf 118209782161559) (lf 118209782161559)) (lf 35737953542169) (lf 121510599237829) (lf 61030076833871)) (node (node (lf 14966841503) (lf 13422960712) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 9150593986187843240088) (lf 16712016089)) (node (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (lf 55530505183301) (lf 123710025179297) (lf 3408153)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 125356808634426) (lf 58827831861283) (lf 58827831861283)) (lf 113812943986883) (lf 57731139018789)) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 136354877866086) (lf 3557187619) (lf 3557187619)) (lf 6375989319) (lf 9150666052579048063176)) (node (node (lf 7969822186296669536392) (lf 10201653272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 999917878962077846) (lf 9372026984762366017742)) (node (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 140200551866543) (lf 14832853205) (lf 140203773386943))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 7315365933) (lf 139650862661696) (lf 7315365933) (lf 7315365933)) (lf 128107132035271) (lf 61029808365639)) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (lf 101167217803412) (lf 101553901283135817486237712) (lf 1941613)) (node (node (lf 6241361941) (lf 14362402902) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550665754) (lf 48933972287513) (lf 132506789224625)) (node (node (lf 99517145063587) (lf 98967321215016) (lf 99517145063587) (lf 99517145063587)) (lf 106115691389089) (lf 69825364418639) (lf 3227907))) (node (node (node (lf 630829) (lf 3359063) (lf 630829) (lf 630829)) (node (lf 7449468971) (lf 128657088397396) (lf 7449468971) (lf 7449468971)) (lf 1486230763086635074) (lf 62129454243881)) (node (node (lf 47830433718291) (lf 12080685108) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 5704933395) (lf 132507057823917)) (node (node (lf 4228112407) (lf 10200743953) (lf 4228112407) (lf 4228112407)) (lf 12953559227) (lf 123709622493385) (lf 2040023)) (node (node (lf 56628540203047) (lf 102266661453876) (lf 56628540203047) (lf 56628540203047)) (lf 5570617411) (lf 8265145767599913156766) (lf 3326221))) (node (node (node (lf 1302663) (lf 3359079) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 16107913328) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315628109) (lf 136905372803303)) (node (node (lf 7896026205551422750854) (lf 15033475168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279119897) (lf 120960776315028) (lf 110621361578709332567638062)) (node (node (lf 53330676293657) (lf 1785873) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211743) (lf 122610379350171) (lf 136904768684216)) (node (node (lf 89464347826477860678582280) (lf 116560447045686) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111478853827) (lf 123709890896033) (lf 3178785)))) (node (node (node (node (lf 873787397950718084) (lf 3473719) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129205167038635) (lf 136351925076026) (lf 129205167038635) (lf 129205167038635)) (lf 127007486189767) (lf 13134550210374361710628)) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 139653681234026) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 9150666052579047833768)) (node (node (lf 32437539397651) (lf 12080701492) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280857) (lf 66526426882133) (lf 9372022478413690945710)) (node (node (lf 11476967587) (lf 105563317338136) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751483038) (lf 123709890928845) (lf 8523817025))) (node (node (node (lf 1368199) (lf 3490121) (lf 1368199) (lf 1368199)) (node (lf 15906218155) (lf 123158724870216) (lf 15906218155) (lf 15906218155)) (lf 114912455598217) (lf 108202919607636519910162470)) (node (node (lf 99516339626131) (lf 3473791) (lf 99516339626131) (lf 99516339626131)) (lf 31339772796951) (lf 123709085573321) (lf 62129722662989)) (node (node (lf 12684861595) (lf 15033491552) (lf 12684861595) (lf 12684861595)) (lf 104466222637210) (lf 66526963769369) (lf 1085498367919390896)) (node (node (lf 125906229469349) (lf 109962437656616) (lf 125906229469349) (lf 125906229469349)) (lf 106115557105825) (lf 140202833862875) (lf 3449251))) (node (node (node (lf 1679505) (lf 3490135) (lf 1679505) (lf 1679505)) (node (lf 11879702699) (lf 14631485526) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 66528037642341)) (node (node (lf 47832446984211) (lf 12483338298) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 48933972369477) (lf 15906676909)) (node (node (lf 10805829783) (lf 12080021521) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 119311307448473) (lf 2089143)) (node (node (lf 100616656707747) (lf 117659824472116) (lf 100616656707747) (lf 100616656707747)) (lf 111063963566275) (lf 9371950412022486253726) (lf 3260687))) (node (node (node (lf 1695903) (lf 3506535) (lf 1695903) (lf 1695903)) (node (lf 106114751783081) (lf 126458870415456) (lf 106114751783081) (lf 106114751783081)) (lf 15906480331) (lf 136904835915945)) (node (node (lf 84628054252200188107210760) (lf 15436128358) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279021593) (lf 1761367) (lf 132507192090799)) (node (node (lf 123708011454623) (lf 15301640209) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705583) (lf 122060556427418) (lf 15906611389)) (node (node (lf 97318121808009) (lf 125356540198966) (lf 97318121808009) (lf 97318121808009)) (lf 125908377215173) (lf 1013431976714698912) (lf 3408169)))) (node (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 1053937981860438178) (lf 117660629778496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 128108474179749)) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (lf 11363464596172608782356) (lf 16040714443) (lf 109412288176133265261609002)) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 53332287348761) (lf 132507192107217)) (node (node (lf 55528088969251) (lf 14630977560) (lf 55528088969251) (lf 55528088969251)) (lf 35738356260913) (lf 15101304989) (lf 8121098337))) (node (node (node (lf 79790579942186610048679940) (lf 3178833) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12684992677) (lf 131954818023496) (lf 12684992677) (lf 12684992677)) (lf 119311039013001) (lf 1071984270166769830)) (node (node (lf 117110136316053) (lf 1187845) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579666835947558) (lf 132505178579145) (lf 132507057873101)) (node (node (lf 14832378013) (lf 15436144742) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 136903762043093) (lf 1007699)) (node (node (lf 8412526040113556504708) (lf 123156577386536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 869299194305052832) (lf 123710025162911) (lf 3383707))) (node (node (node (lf 1417373) (lf 3440993) (lf 1417373) (lf 1417373)) (node (lf 12819226795) (lf 128657222615126) (lf 12819226795) (lf 12819226795)) (lf 1053962173398221003) (lf 66527500738601)) (node (node (lf 100615582834835) (lf 13422862408) (lf 100615582834835) (lf 100615582834835)) (lf 31339772715033) (lf 12544200349672429731860) (lf 69826572574827)) (node (node (lf 12819095707) (lf 12483436602) (lf 12819095707) (lf 12819095707)) (lf 12953559197) (lf 136904298930329) (lf 1144050660230742198)) (node (node (lf 127005875314855) (lf 126455917625396) (lf 127005875314855) (lf 127005875314855)) (lf 46734412128323) (lf 106389051217826615441096736) (lf 3522835))) (node (node (node (lf 139273) (lf 3441003) (lf 139273) (lf 139273)) (node (lf 132503030833321) (lf 139653010145376) (lf 132503030833321) (lf 132503030833321)) (lf 14832738501) (lf 132506789388457)) (node (node (lf 101715094462601) (lf 16107217008) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297269) (lf 47834326425623) (lf 140203907735759)) (node (node (lf 123708011454617) (lf 15704342545) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 1810525) (lf 15839494332)) (node (node (lf 8560118009301034123428) (lf 136351656640566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172896167501956) (lf 7181475939) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p2175833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd845d34b398c0a192c592c4090c651f6e4728b2517522e9448082ef16e2007c00e801b05160a8440387b50fce227407c876502d619043ac875511ea24143ed86450ca2192c3cb8795119223c446e88fd11b223b41418b38964b23945928ba98eba2342592cb71174a24044668b2511b20b8c47288bf003a006c00c87590eaa23d448287db1752232407c830d02d60d6c3bd877d07860ab4241827d0286019259fc30d167d2ea6010801d0fce1ed442287930f2a23f4476835b175223842728bab8afe1df25d4c8bf003214ec2cc84ef0f0203045c44ba78da20192589c34b05551f6e0e58b128f67019c3d987da974b2e5c06a8ba38ea223425d0c86f116220c2352c8d5117e008400f80190d4a1dec3be81390d5e120c03286190dae23c25bec8bf0042007c00e801909ca15fc3be8779067a0d6c1af835d0d5e233403282a50daa138440588f10e862d8e3dc88690c312d6e41987f70042007c00d864116c607b421588c909562d6a5b8cb7d16e12e661a8877e96f72dec58e4b7191ca2e645b888d8973f0d3c3be4b9d8d9a01925cdc35b0ef92e665cb8901164b2c9447247fb8f7a1fea5cbc74f11c92e5659a8af2963b008400f8b1c97270fdc3104b918da21cea5c7c6cd0e752e361ad8b8b8d961dea5c4c6d116d52e1e3708b858bfa18ca5c1c5fd0c712e065ab88e096ff17f437086430c692df606a88d10a4a1d444804b7b96da1fda5bcc26300f5208e411834896b3007c00d86410d1a2d625bbc8ad100d2d8e010801b0c822d8c2158b75895623f25b9c6510ec92dc65b8875512092dc628888bf00321d3c48085310a6e14e447088ed11ba1e4c47e8599098617ec276877d02fa0fcc59d4b6f89861a2c141873896db22b44324b6b8da601925b4c8610fd12d9e2cb83f309d92d963cd88fc96c719bc34488f516c3072c4644b5f8f3a23b25aec34f066d2d6e34488fc96b307b44644b57804200745a946a5917e00643524b558dfe12ec39b4b53899613823fcc7b90ff12d463a48b4f900a22c44464b4d8dae01925a5c28307812d262d08778968f007c00e828b05420afc5a2cabd10092d0e432863516831ed44384b138ca6007c00d8b1303d92cfe14183c2967b0cf41e1480f8f7a203a59dc35d00c92ce645f88b90032150c26187390bf217ec39d85bb0b7e1b34367807b00ca099c0a283be966f1eec4254b3589c22cce434888b10912cc61508b2f90962cb6430880c965720cc594c8ad10892c9e572880a964b1d543cb8904964722c44574b219602226a58fcaef0ec92c762fe861696371d9441a888b11451a963be83390ef6167c24186a48feb22643fa4b138ff21ee45894b19851a2c5e00f801d05412c561fb844a9627228c3b248378f7620da588c6c30ef5124e2068501092618ca587c2f9160d2c3637c873896171d94584caed100d2c1e1ad83c2960b0d6c3bd4b0385160b4c0e582a10c722014580c8b110dd2bf627784f1055a051457cc47f00c92bce1f4861695e317f430a4add88ea2be243dc5ff0d621a7a3c4c8b110f51a9611b806484331a943be8add0d4a299c2bb821914f22b743c4877114fe0cc43c84add843229e45338add02361dc453f89750d4a23bc579835300ca0d3c3bc8a230e961b445788a7c95bb086453c877114fe23bc4ba8a670d4a24dc56e838f15f92bfe36e8a7695fb0cdc3bc835506a6019457bc4770af51e2610c8a790ee229fc3c486a514ce25d44778af715e60d540328afb8ae62be623b877895ef0d4c579c77d0d4b299c2c9897511de1654032835315e61a9419a4af589ba10041ec83d695e7086453c8a670b2625d4477859500ca0d4c3b88a7f0706288c3a58a7d0ef61b4c578c7a114f52bbe4328aed915a2272575c0d901ae2aca574c81715cf222c43a4ab3839a073c3e9cab300051a9611b877a84331f4c10c86a5042e25d44778ae706aa019423a877895cf1f4c10c86a50efe1f4c10c821712ea23bc23a80650b2a299a572c7b910d12b8e06a82c095c31cfc1f4851509b92b7e0e582be95b3140c26f8ad595b2213a10cc7d30432085c4ba893711de2b54533811d023601ec55b80650d4e164c252857295ab1f4c10b8a6712ea23bc2bd8ad50b2a019256ec5cb0b9201ea56dc7b5100e0a7a56cc7bf10852b5e00181ab15812b562c9857a95a7164c0324acf86aa2ada3e9c7d312ea23bc569833906aa2b3a569c6ab156e0d5419c47d392ea23bc3e98137159e2adc3554ad18d521ab4121847700c91f4e3e988ef126e25d419a815f15a21aa4356847715a6005c533811b08ae019403d824104c60662569c45914cd2b460af8975126e23bc133807b093e1aac533811b156d2b3e4ba88ef14ce0d4c22980648fa7047c53347c98fa61eb602887ad0f912b3636e863495971e9c0014ac988b21aaa563c7a114452b160578ac380062b0602887a711521f1a55fc89b157b22c44084abb8cae185255cc86f0c652ade36486c700c92ad61f48a3688ab103c22a83d69567019c3d588ab0fa52ac63e98066955f2234458889a955b0f4c3534aab817e0aba554c2e913d52a9e5538a590a6628ca553c51d0a4228da552caa313d60ba44e64aa385ae0b744e84aa195422a1c547864315312a865508a810c962a12550c6450cae2a3254fca9f1542291428e8a48954314a428b8a58953f294c531851314f9) (ReplayFast.packedGroup 6 0x81c4c48967062a15542a4856112b225a44b6895101a302b45a940cd90ca066c4c085ff0116022430983d917ca259c1f489690c6e262406682cf01a22f9c4ac82ef05d225444b18553078225d41c48be98f2a26325f3c2cf055e0aac05f895105ea21d61ad896281a30b3c4ad82d705c625645558950819b26042ff819b07b22f944b383e912d218dc4c485110116021c3b2889b0f7e21bc06681fd038218d431c86e5081218c44c640cd8a2226042ff819b07b22f944b383e912d218dc4c48765114a1eec3f4889b0f7e21bc427881107ba0344372898d019a18e4373c4090c631d544b640cd8dca2634373819b0a221d5c4ad863106ce21d4186831912b2254414580cd058118c631886e5131a1b9c36d8909117e01f43c887550b4e25b4575850690eb01ac0348367072221d44ac83510efa13a4158487592b6242445f807d05320a2c19282c10a822bac4b640d18a2218cc31a84090846101c4b6853b0a8225d44a880d112b60c040a5c7a312c5034606680f7029605bc4ac830d12c5033648488bf00fa03340688ab282970a2c48488bf00fa0b0407b80f5029602845594637811a022c043853f0ab21a244b689510e72080410384090db607041678309062a18dc4ad895910ea0a2c06a87b9102e0b0a5f2c62b0a220234045808700da01ac485868b0e72080422282070db6070420082cf0c6e21bc3df889b0eca2624184854917c7079400a841c97c3162c4b84bdf851a257a5eec79712c52f6e3208657130a2f64586c08d01162c325ecc79713192f5e2e3897097ab1f1c0284bd38b4e17da5e8c1a915e52f3e2658bcd815a137a5e5c67905ee25525e4c65d178f0fa43094bc5966a184a5e1c08d01122f062fb85b712e12b2e3d48aca977f16cc4b84bbd881214025ddcbb312b52ed65da88a497731cec4c24bb78cae26125dacb3709bd2ece1c483c0976302b414f4ba98eca0b3c1e14ba587d2184c59984dc907322a441c4ba387a611cc1fe4b49972e2cec3688b48972f1df43bd85a317112cf615082a3059e2cf25c7c4c1171d2e0618081df04092cee1af8b3a96eb2dd45bec59d0daa1de25bacb4d16e92dee0be859f0be92dd63bc877b0b3e2cea5b5c48316bf167c0324b5b88fe0fe25abc47f07f92d1e52d864314b92b4e46886d50dae2b4a58ec9850f32263258cc641004e00a446f866115fb18944794aed91a21b4c3688ad391720194472c35f0ef923463bc877b06ba22e2464c8c9147619844e148c98c8e19244db48b98b2a2b4a457c31902fe04423edc55d0bf11a961ad82ac8d072bb43b24675827e120c5b5462f84f21ce20eac1d5040513ee4458834857708fc03242b78d4a231445f801912020adc3ed87510e96234448287730ee2235447488f90576233416888d9069e1df43bd8595156d0aee45f8019062e0d443be877b055a050c55b42b792020adc3ed42b99652139215bc2cf168e19043a8874f0e9a234447288f505760ae415b84fb119a0b4c46486830d1a2c6447844fb8e9624143a688f50e9e239435288c516ae190406588bf1172008400e801915fa2384265862f11da13ec2708b5f109223643dc817f10d2044433a8b1d16f6012a27dc51509f62374343867511fa218c37087bf115e1e1a317c4cb0042007428985ab09c2210c3df884f111a22bc28087490c5e1e1a5abc6410042006c28885590ac2157c2a688e111ba23b44728b7516ad2d1e16786a5118a1d3c3a6874b0ede239447a89050a2215642b0855f16fa238446e88ed1086132c20485ab0f7e213c2804b1991ba17f42048b1d16b218e233ac6410d0219d458c47db92021f6c46686a5118a007c00e874f11ca2d1c3a8874d11a223d414582a1100e202c40687b50f721eec3fb886910962df43b78641163a23c4340868311ba2d6c4644b75908a21243da87b9106621a45ba842a968f0c2c18e831f11a22364464874d0e9623d448281cb06e22d1a5bec5110ab22e025bdc68311e12dd65b18b7496c322c44314b5b803e006c0e5865503d9214e45088528fb72e5c35288c5062e007c00d8b6111b21f6c5bd864116b61d443a68afd11a223d44708b57108a21243da87b90fee21a458e88f10d0623240e581ec96b71a94462831716f615642b0855f11c223744768b5b16f92dee3b7874d0e9615642b0855f11ea241447088dd11da10242658b7d0b562dc656a850096cb22c44274b61972e2d845af874b12092d6e42287b516b62e8a5afc6a5118a0c5c5af879d11da157c57e88e116ae21243dc886916c62d925afc76f0e96157c5af890496c32e5c35288c50fb7144418b876f0ea21d3457e88d111ea238428a88dd0d1a2d843ed4afd917e006405f8afd055a08fc1574b599602218a3edc6410d0219d43ed8b5896c71904337867b16332c6447a47db91ea2dec47846a5974a24043ed80d511a21a9417788cd0eae2ea44824b19963a23c2352c7db01aa23445d2890116e2007c00e8757120a2ec446687930f2a23f44768b6311c22d5c424884b0f721eec434880d05420a9458c8745067a1a925d8cba50fb603544688757120a24045d4c7930f2a23f45d488ec975f19fc3114b6391da2ea44668021003e00742cc877d0ef20cf435786cb0d7a0a9447888f9101617fc5b14ba9917e00645d4859d0b3e01945d6c6d306c21dea5d4c8bf00321df43bc8ba786c6)) (q (ReplayFast.packedGroup 6 0x1fa404f83cb01aa256c17c8963007a259c2a787a312e90f2e16785110116022407a80f3007a07a44b3854f12ea05bc4b182f912b60b141b383be852f02a44aa81a912b2066c15580ab0a16023c4c480a912aa223c4c085110cbe066c0d489591556254417b8765114a1eec3f488a30f7220d42ff835112be1dd414b8bf512ea153c4b3803d055e027c07a80d512b60f2c204875b12f90f2e01e865f0a22109c214846707952fde06a8ac186d20b0229fc6af0ef10a5e26982970e910f2e17b81a912b2067c0d38511121222fc03e835b17ea258c4ba854f12ce00f41ee80f9000605b456040ab811e262428580a912aa197c0d48959033e069c4478865108a066c4c0851112d2132c3b680ab12ea0f2c15782ab013e137c1ad8bf712c50f2e4c08845111e02a44aa81a7033e06a44ac808f0a1621944c4865f12d217fc265819b0a2201b402b8053118614fc4a883cb0afe2ff415880c50026026422e857b12e10f2e3b683cb09be0f8c0514bfd9302211443280a912aa069c0cf81a912b2023c4c4865f0a16223c4b4876d01560d6c4b1897517ef15fc046808912e21e5c2fb85b7131902ae4c48969099613dc0cd85110bb2159c05584df013e0abc5f6c30f029502ae2ff84cb0a22242445f807d0b0601443e387a90f4e14fc5fb82ab07c60d44001895f052e02aa29fc10705fa0ac45f6895a8a1702a44aa808f131206a44ac896d0a7e142c2a3830f029625d2285c19b10ca02a44aa81a9034e067c047896d0a7e2ffc4b489511312197c4ac8845130217fc288806d00ae014c461850b054e0314009809908ba30044ba854312ce2f241f48bfc980325c42be85c717d12ff61e586af0afe1dfa285c865011e02a44aa819b0352069c0cf896d0a7e2ffc4b488450a162ff44ba450b92a225544c4865f1302144404680890a86259c1f483cb0afe142c2fb4bfd815225540d48959011e066c5fe4bff92da26244ac853b12ea2ffc193835b0efa13a45fe4bff92b20be40a54bfd93122fd41584bfb839618e25fcc4cd099e2b0a29fc0a912aa023c4c481a912b221140cd853f0a7625d41558bf586b6052a29fc1a912b2066c4b482ab06b6258c5fa853e8edb17fc35983eb0c2514fe288808d01121e8c4ba854312ce0fa4272857f177e17da1e5c5ff0c26139426e86b317f1023e0548955035225640cf81a7111e2194422819b130217fc288808f0eda0f2c4b685490a9a14fc4b3895112d2198430986af0d661de42bf84e509ba2fe626680a2879714445fb89690aaa259c33089810bfe184c35783ca97ef132c2708bf5813e0aba3b6c9810bfe1db417f895b1772184c33089670aaa15244b4896d09962fd25dcc08d01161abc3588bb897eb26042ff851109c2027c5f682b0811f02a44aa81a912b2067c0d3888f108a066c4c085ff0a22242445f807d00a6230c5f8896d17ea259c2aa855b0ac225a44ba895107d60f8c26580a309be160c02887c70f521e9c001808f018a0abc15882ff06a2256c4af829501571dd43a440a3921222fc03e80a301562b0a5facbf107b202a44aa81a912b20fa44b4855100da01a402989710b1e1df42798351017204842bb874b0ba92fce3ba874905262fbe3a8895a97db0d444af863d8eea0a4c3a4461182de258a1e5c971019b163c3bc40a9833626042ff860b0a22242445f808b010e01f402b8055019a25f430889890cee080410381c103be0b3c18d8315063e256c4b1895912a2068c0d5828b0c7a261436c86b117da0f645f8896d01aa2fbc16183cb0996134c408896900061efc2aa87a70fca259c3d480a907ce2f525f8c5490a7e259c1f4896897df2544288808d010e13dc06a82c310321eec4b888570ef214142c5858f080211142b24bed90ca211428886130cb2259c2aa854912d203444b6463d90fa26042ff808d01162c3439c873b131a1b6c357877106e21a7415f844d102a1edc45a87870b4e1e744b889750b1615ca308c0cd12fa223c432819b130217fc04580870c2218f410081df12b62f941038985161a26343b887970f2a258c4ba830d17ce2564309828b0cba1d244b385430a9e2fb25f3c08d01161abc39d4be58bfe1ac432b86128c7b17fc32086730c261ac44c24611819a25f40cd83d90c1e184431e47c98a0a108c07a40a982da02a407947ab91561eaa373c7c900cd18f643289810bfe1444046808b010e1b9c4c286730e7208041038b0d0382077c31e82cf131a256c22287970f2a259c3b2896312ea2f2444d830d063225a43df895912a214ec408828b12da035416146e78c16015c02a87190f3e1b645f240cd90ca066c4c085ff0c16015c02a862b019a261436c86b10c86184c37389890f3e2f964ba8be397c21de2373c3d90dce259c1f489690aa225d43a58b1c957322c455c46e7811a022c043806d00d6242c2a4868d0402081c222830917c518de14582c0819b18ac422819b130217fc288808d0116021c036806b0c6e033435786110e6e1cec36d87170d121a2c4c4877b0ef21b9c0fe81c10c6a21bc3df889b0eca2f945f5895906b6258c17a87a312a225d45f3854717db25a4265896c97d7022c04482e905ae2eec4b14be58afe211426e8b5312d11b9e4c488450c6e17fc28882cf0eca226c3df886f0dce18ca5a9c58f12e11b9e37389668c6f066c288808b010e190432286470c1e) (ReplayFast.packedGroup 6 0x132c0468089010e04440868319059e027c4aa882d108621143df87b5109e2274280876508021904334886e975301b4034874b16e3175456cc58b0bad14265b8882c85f71efc42787c681d3032c4b4896d0996169c2bf808d0116022404380e912b20bec4c485170a062e54427809f015a1efc4a888431136044c26e82cf07b21d94320844b12ce19a4331865112aa26144be83190e72258c37c8bd885f725a42bf85a701d22564065896d09960bec4a88519015a2b6217dc9590112021c02988c305f6037c18580c702250bee065896912da132c0468089010e01a448580571186256c077828b0026025c08982cf063e255417d88190f76215c28185090a2a10044b384490d020ff422142fb8586072c05440e98112021c034890b175203a44c4875101da0c5c08940e9819625b4265808d0112021c034890b0a2e140c42787bf1086226c26e83d901d203b408982cf06262f02074c3d912da145c074801301be254417d8bcb12ce0fa44bc82af036e255417b8b3c97970234043806d1216112c2218641083a2f2c3b242fb811a021c16782fb17831d944aa86410cd2112c4b340e98112021c034890b01d203bc17e81129753032c4b680691216027c04b80ef0ea2262428b8b9589962b625a7cb6511352cf63348764955f19944c24aab81aa140a437c44912cd21a63df884f0a0515362a6829e906b023404586f30d7a1cda3e3c8350a051ee626584dc8a9b2d9440244e9860a256a02ac08f130217fc288809f00aa2544274896910de15342b0896d12ce132c1f484e110921ee443486190f8e2bca437c981011e01544a884e912d2027c2ff8511131221bc4ba85470aba25b44b384cb0cba0fa45ca486f93122604047805512a213a44b4809f020e17fc2888aab12da152c4b3865d07d22bcc43288690f6a1ee444e884909ca15fc437895910eb1e8c43a877c955726244c0808f00aa25442748969013e041c2ff808b0112132c3ca87a3131a258c1e183c107060d6c1c4895f12b2256c146863d169e2cf2274c1070bfe14442ac8553017e155c274898912ea25644b3865d10de22743da88650a7e1852437c7650f2a2fac4c6482d8996137a0b6c89d0ec90326577861480ab03c4064816d0e9626244c085ff0a2201ac02a805311861df42748969018a004404c821f0672257c3ba87570eaa1d4c4ad896d12fa0a4c17184cb0f7b1914359c749155e1d920b6c971130217fc04780f1019205b4359809f0a2201b4034805700a6230c3be857f09d225a40628013013211742be85d5105a26245f8861916661392359c971054f162c3be416d81921abc3bd40c9813e14440b6898901921abc43782a9054e0d6c35989630f7a22743da88450f2e26343bc857f09d225a426f84cb0c6121be064816d13120cf404f808f0a22256417782a5100e1ed444e876513021f1e35889850c822f9a064c16d13120cf4078809f011e26042ff851100a6230c3e3895901920bbc152880b0f7221a430a86410c8a195c32e897d130a259c586854f105b26343f4c79512e91f1e4c085ff05520a9c359861510ca1ed444e87bd86b6258c17a87648d67022c04386410cbe081c4aa416d82da1d3c4b6416d93020234045816d0d5e1ac44c287670e7515263de882c82db03c43b384f70c160234043806d1216015c02988c302da259c2aa80c500260ff43a6841d088905b604789810bfe05b430a88630f7e21bc3a6874b12fa2634204850b8dca18ca0b6c64701531d344be408f930217fc0cd808f0f6a1f9c43880a91312142c3e3816d12aa06a44ac854906a20aaa2a4c5ff033605b44aa81a912b2258c288895f0fd2027c2a4896d0d6625442ac856112d2259c26583e909c2210c3df888d17e51ace4b189550fd2027c2a4896d05e21acc41ac0d517dd152628885450a9215344ba896712a205bc01e82f101f11fa60cd82ae8f8f02a43b589888d67144407a80f3007a05bc4b3855b12e9142e05489890a160c6c188895503522562285c981033617fc04787b510e202a44c4816d12aa06a44ac8b1307cf022c044806b00d20f043a8874b07350f2e06a8293058105b6045808703fa081c0e086410d1219dc4c28acd12f902a6288808f0f6a204c438889d0152258c0cd89810bfe022c043816d12fa19143b282cf05ea0bcc3d1895112aa25d40fe85470aba07044b6896703bf102431c416d97b61d9416782dd05e6256c4aa808b010e077c0fe40a98336260405489550bfe022c044808702da0b3c18683010eca25644ad86410c8a195c145820112fa26140e08b0d057e263414bc36706ea0efc1a7895e82db022c044808703fa081c0e086410eca0f0c1ad895905ae2fac4ad898d03be25f4055c6e50c6902a604580890352197c4ac835b1751023e0548955035225640b68875011e2624055808d01121e5c3d1898d12ea16645e0416d8152255405581a912b2066c0b68951017e0ac20b6c0a912aa06a44ac819b0562023c4c485110a1602a44aa865f052e0b3c3b288a50f761fa445187b9106a226c3df8811015606a44ac819f034e21944c085ff121222fc03e809f07960354067895b05f2258c55580f902de05b44ba854f12ce2fd400187a70f521f1c02886b307ce184a5fac3dd0806109a555c0a912aa06a44ac82970a16023c4c480ab0a22197c167876511361efc40888a50f76))) (q (q (ReplayFast.packedGroup 6 0x307602285610221306e0cd81c103fd30660e686090c692e761fa86208d9f1b3c5ce4c1780c2017c36c4c158b1e1df41cac5770ae6090c09b8add00c90e4e1ca80750725304e06a85230a0930462d185a100c92d7e2ce8b5e981f01840318364981b144c3dc4c0b805218925d2c5fd17492fbe16c8bc185260da415f488f911e1d225bcc03716f12ee613c87010e712ed6012802909e12ece499807a97530a3414589e890cb06a4432889e974f252403d4b038bfa17fc54548a9826e15ea31ec63d17522aaa3e8c8a90fa12196593829c909f0f4c22e48458c662d643094811804a05045c448078e922ea428047e391e62e9c4ee4567804a00a42794053895e26244b8858b12ea014c4be879508631d4c4c6405397fe25c42c78969099613dc257858b153e25d44c480910afe014c2b384310ac5036e03380db0fae22143f14431931225e432287a30f2a1e7c4b1898d130a05c440388350eca10c44c0808f113a2ee44568bb4900f25e42fe89890c8a18ac046808b0112021c0b88765113a226c45688b110ca2114403881109be213c26e809f07b21114348831907860f040858bb306b60d9c065895b0c6e2562427c835011e1854357877b067a0d6c1a7895912be0f2e146829c82e30b3c0b88bb312b5015e26e8b330c2d014e4bc864512d2132c0458089010e01a402988c300ae1e544c687a312c60f2c4a8884f16062f041fe8ba3002615f40908383069e0efa581cb0301961412427c851109e22b445888451136137c5f78764960717f40448087021a044404f8303061e0c644ad895916062552257c74b095d302657482be9657190c1f4842516561372257c9710b1625d458e874b12e2163c4b48beb12f22ffc2c589750a261d344be857f131a12bc2d586870f76259a5e0c08d010e10042048bc0980f190c3094c058e962632423c8a1108d219e450886698072aac4ad4bff92da2ffc4394b0383522c0a57ac5fd0c922bd2600c6050dca1efa5ffc96d0eaa26344b8858b0fd1206e417881a962b1914328897912ce14f458a4bfd87d213925fdc31907712fd63cf897497e714043198bf195ce215242fc08d010e242c036844908960fbc20e44e9811a022c36d86e50e6e1af44c044af811a022c035806d10be12bc39d4297811602241b3829709d20f0214bc08b01120a5a58ac6410ca22c544b34bef813e0b3c0894b15811a021c58a4889911622225f6c45b0d552fae3658b2d811a022c33d873a9097212c596829e8d071a0c42247c78a221f1a5f3c6b117ad2f7e06a82db15560dc45edcbbb05812c1e045808906222c1a5ecc33d0ef52f5e2ff861497970b0457582be82e30b3c5f5817112b11f563ea8066879703a4045808903121d944ac889b06b622c41df881106ce0e241c1895b0796257a17ac4090a0903a617a82e305de258c4ad80e912b121be046808b0c8221ba5e0c44312cd174e37c86f312fa18144c040918ba6024403680690b1e16642e745d397ae174a5dfc5fd17f5174e048806d00d2163c2cc85d2976b21945784bb3811602245d94b718dba2d86302863296830a2c14e4b0f813e0f64278489f83522bc23dbcb611021024602b805301221edc2de85c70b491ede04887b7113e25d257ac1a90c2d227e4c6879510e71d3c4c4485f811a022c39c48158d5e184a3f7c0ad05411efe0e586348f6f2efc04847b583961d2431a8b41111d1ea645a87a7914220522efc8a110e515be0d4829d164e2bca257c6bd0e2d062629880ad176a1d920b8c08b01120b3c16e8b0712c503a60458089161d0246036806916e225a44b684cb0b4e15fc036806901d225d42e78bd90a2615b42b7874b0eae1e344c485630ace256c048818911361efc4278503019605c20c4c08b011206241e0896305ba2aba0c4c2cf061e2abc4b141718a260224043889d0f6a2114416809f17da042a048c0f11312256c28984cb0b4e15fc48588c312b20b5c5e0889b113a05c43df87b5109e2114281882d0196027c04e801703120242244c79f13090f1e1678bea82e3132c44d889d0f7e1ed4427884515ea1402048c95b12b2107c4c485130996242445f807d1136227444f87bf0f6a1edc427884510be140c28084dd105a024406c83c7015e000c3d387a90fde20fc5e5839d02e2177c3cf8467091212ba5e5c14b13112f063d18bc112c52eee42b886110312ea642888ad111d2e5605682ff12b12b663d289848f77132c20483e90a022b5426e40e992d225b426585a70afe022404385e101d22ea43dd898912c6145c56c8aaf113622743df87b5109e2114416809f021a2f2c4a84aaf8f2e2abc4c64ad98112021c16782f502222542557c08d01161d9432087a1130a21be39c873b0df21b2c4be864512f11eee5ec896912da2ea44c4851701d2169c2bf808b011221bc4a88bdb15b22eec3b28aaf12b202b45ca882d01aa212c4ad87bb071220341df833d069e2f7c14f4aaf8c820234045808906b60f0c1df830d0f1e255439c8aae95b301b40348ad897b7145c265808b0112226c44e87bf0f6a213c4228aab105a256c0568b0f12b12f664b4896d1752262428b80e90996169c2bf806d00d225d42ea87a312c621bc4a88bbb1782226c3df884f17972aac3ab895a9777022c04482cf05c62eea5e0c08d011602243b286410f3e261439c873b0f1e1ddc1df486f8a2e) (ReplayFast.packedGroup 6 0x7c2129c3e90cc213743a18af28493092412981ea87bf13341ef84dc992b1b845134c9391e61b0c36588fb0dbe23fa648c5ff14bd323e2ca88e4991b1d3c4734c8b8996140a644c4cb0fb9321e1468343190b02bc14f4c8382b60efa640c66b0c4531fe0d4861a98f70d7c59d8add090215ec63d84f2872b1df41ca8778982b2adc3bd48a98b1e1df43bc82430ace305445486c30daa019409b81410af613cc63ec49d109d22a62c7877d0ef2090c2b38c15115205040328add0af631ee04c894c9153090c2c7856709de13cc2aa848107f601941e988a898f30fa44e94c758b0616043d64bcd851a31d226dc2a10e86136c30b4b45968a247a598c0ad16621aea441c4cd099e2b2a35dc52b1799014635d805111052c3e5b68b770c2e2c3c1504c778a8213b263ac34118e7069414e4c718d861de43bd862108fe31be0a285a498db31b45248515146d31b6289851b146131ae3028c6988122fca633c31d0edd31961698ade98c70dd416047e1955627f2058c0b100061f82630c46f17a9317e1b48a2e8b47315c2d185a1156e2cec3bd4c5d890e1f425d9c97117651c0e2fe85ff14d61c0c5364c5b851a20ba62cc77314e5315e3bc877d06be2ada62ac82f1165314e56e83d7090211fc3bc4c518b020fac26e4c4f8bfa29aa179cc4f05e60ba44d74c4f936a0bb44e84c4d989a0b8417689cc989b26bc16b89b0923f0cfc48f4c4b8ee6282a624ca7314ce16ac52b4c4785260afa605c49709421122060c0c106b20ab25dfc0d50a0d245e0ad81828d7f1afc35346ad80f21274356891704392e1e250841c815718140554b5d86d60dd44f54aff8dba1a724a6c1610241015602a8978929317fc3094945804e302a497ca8913962a445df8a008ba3009c01282ae8b9b174403b85cc924f24bc493494182ca03ba49fcaff14f124ee32d8665150d012e043804a85e30bc44d882db131d0bc617882d9132524de4cf80d513e524be4978a590a4a2682499c4f1028613b2118c2310d5124be28e8537133924ae450851d121502e600880b8924f29f4531851f1355248e4ed89d70a3a279227fc82f0c7213fc16141bb832e06ea05cc0b9055e0ab411f81bc923f0a34172891b83520a7248bc6a7046e1ab20ddc2330375244e0d38af090cb192443247bb8a2a1eea487c643170d12be2578778802f23fc00b490b91ce242a458c8e3116122b646d88ac9157234c45548a191de228244cc9031131225e4838896912b23ec44a489391be224a448c8cf1121223e463888e911b23dc446488591e62212430c8cb10c1217646b885c90af23ac42b48bd86fa2d7203dc8c300f520a646188288067008c019404b8046012a023c023008d01260118048808301fc020403f80fe00fa021c07f008501060158040807f00ac01f40438056010a03dc8bd00f5003e007807a801b003403d400b801601ea00bc945002d242e4978016916324ac00b48ad9246005a455c91b002d228649b80169133252400b4897929a005a44ac941002d224e49380169123245c00b488f921e005a446c93f002d221649d801690c3244c00b485d923e005a42bc933002d20a6485801680e301c400b406f80de005a01cc039002d00de01b8016806700cc00b407380e6005a01ac035002d01464148050900720a440147f390521fca033c85d00cd1f3644287cc8f6322143d84003910a000a3d7c8990f5d1f1644c87c4907722ac41d47fd91561ff23eec8a10fb920be456888e903b22b440e47d991621f620c9c8b1032502564178094904320bc41047eb905e1faa3e7c8610f9d1fc643088568e93225c3a447df912a1d223eec8910e911f6644687488faf224c3a441938fe2064a04ac7df01291f3e3ee809480cf1f6403347cd8fae019a028c7cf00a11f2e3e580508f631f3402840038f62000a3d7c7af00051f1e26587c68adf19842b748458bfa21125d2c64717492bae0168aea956700bc5594675811219d20c4c2ef03111f8e36587e296731b7459c4c21863e308260ec31f1839227e324889e84e3020c13840b1803a02c2137c08304dd06b600f81ac83a700bc0e941d1805e0742256c0850959010600d8040807f006c01f44b1810a12c2021c01b00852c4e1888b1296b700a45ad4b5780522d5a20ec0390839106601c8418883700e420d404b8066012a262c08d0989132604684c8898f023426340c3804a030a062c0250189031e01280c6850f022c143428581160a12144c08b051106060448180808f00cc02341878112061a024c0330091060e044818281db00d407640eb806a03aa0f1c03703c503be01a80ee87f300a41fc4185811206120f0c03703c1079601b81e487fb00a41fe43fb80520fea1ffc02907fd06fe01381be837b009c0de41bb804e06ea427c473109d2e8e0148ba2988b01140884c4388ae1aaa620c4b3088530fe1a78675078530f61a782a698771af43bd4c3982f20f0a61bc4a5092e1ce224cc73309321cea61ac0450891222e16a8ae29103222c4404c33808a044a404c8a1101121f6456887c986304cc1de46c58d8a1a9c2398620985f13042fb46758ef619d43be46bf8d7e1b0403247d18fa2019a616c237043d2d862048b6084ab095412982be98571ccc23e8738985305f41df47ab8f56000a613ca55184b1e645244c23869e1dea610c68d0ac21dba60fc0450215)) (q (ReplayFast.packedGroup 6 0x3de0e580d50812195401e8c1310aa21643fc87eb103607bc07b83a30589176e343844a87f3102c20687d287eb0d841b1806487431dec3bc836106c62be2020c74d15221d44500874f14ca1da43b582cf131a241c1458abf07b20e844d6831f1396072c69a8a550996010454483f914860fd42ed8a970c0a0aec5a686cb1536193c68f8871105e29cc655877506aa286215dc77b0ef2188c0a282ba8bb7327c3618b1118e21de4311823f16bd0fe652a83d9083e102432a85db0c7218ec30286db152e1b1436183f88bb71454265887110ee2ca441b87f10f721094280857f0952176c5f343a1957e1d44500874f14ca0b3c6508a2f01aa0f641458d3514aa132c28c80ad16861384421884d157a1fac16083a101e534d64c6890719d629ca698c35306aa34c2699c81b0e9134c6608806509021de2675c8a90b1e1df43bc835306aa12040324ca18e9e29943a88abf07b21d34167898d120e0c6c0208a8915a629ca62fc4cb0a3233aa5f3c5a70be229fa5a1c4cb0a3202b442584e095c30f4420e492f898617ea020ca910bfa182c500828b1316252c4e581cb03521924663886310da2c0455e87fb125e18d416181ed0812103412a80d901aa010255fc75114020a2c3a68a910e9e29943b4876b059e2f9c4e581cb1a622afc50c8ae10d5e2d0c62f8a8910ca227c19f8863145e2af418e82c301aa26b262fc98d120e32ac5394b438d5e072c145898d120e0cf414e8865100a2a2455e8b4d057e0d7c62f4ae1939634c45488a0103960a2c3bd8621067a2a2414e864910161fe457381ed1a6a24ba55fc76917ce272c698874d15221d4450081cb05160a643a78a65059e26344c5894b120e241455f877b0ef2308c310833d06a60d542bf8a2f06422a2414e88b916be304403280f10c92202c4068a7f1892295423187f9166e144c60687bb03d620b41f1826d19412afe5f389cb0ea22804145874d15220b3c4c689070d5e2afc19e835510ca2d345444abf97ce1dac3b482990e9a2a443a78a650ea20b3c4c689070efa2b8469c8a55151224cc5cb8abf182a2a6c5a18a9697cf1d34548875114021d3c53287690ed60b3c18d831f17ce28ba570c57f0d5e132c500828b05322a444c689071396072c6988d39151217f4324889f10c621ac4368b010fb22cdc3fd892f15c207b42008d329a7318945a681bb1a6f04e419c4d31833606a469c4be785160a644c68907135a03545f38d3d143235043f3881305820d9c6988a550a3234dc07983a1053d35064d68be7053226344838b2916ee0a7c19e877b0efa15fc55f8a551a7f14645e74abf89e2304455f8237067134f61458369067e34ee1608adb95b6204a69cc625151134de28c84cb100a20345b28b690a0a03d469ac401081234ce01d8447148534c627884ed157e304419b823506752f9e04f80ad09e229525a1c6dd0c8617fc18b831f0616279c4e58a0117ce072c5a14d2f8496063c1084c2d866e0ce412f8c2c9a0b17fc6828be69a5716643bc877d048634ac032847d0be217ec1da8d2d82b60602695c14119fd34a668286129a4f25d4006800b11412b5e0d18ad69a4b180c147882e9a4700c43d6848f02a62ac2128c2c104a20b0a690c0a105220a7a68fca9715222b363028acc9a3b169c2f84d1b801a003c01a4d1982fe044a68bc025005213d24b8cb27198d23ae2c5897111d534562cc859d0b1625c44718b3b143923ae4758b5e9a2713042fd4cbd85021cda584cb09053d231628b8c8a856f195c4e0401b803a006c15b8b17197a2312688cb370fbd2ec61738bb09a1f132c4dc4d0d84860d92685c65b17cd34263be858b11d5341e2cf877c99e317d42fd8497098d2f9e0d48be6965f2cbc27044af99e21b0c25749458ab60244340894516ea167c4724cfb98ae167c67d4d0595ca1f5a5a6c6d51699020e04181a912ed340e6788a6d11f62b4a67cc3e5084933c667886c3004e00a43134091812233e2680c0250052238c2cc84f48123022404680910bf533fe2cc84ee99fb17fc3ec4cfb98ae30541ae8b5e99f3022404685f899ef2dec00288eb0b1633cc2bb8177024133d6018802d0a0901063e887c1008133ce2c585b30be933c6588835f16e933be17682e5145933b648f8a6899d702b42704ce98a361024673c6330e861402672c1cb188d338e1e9847307f50fe655683f88a7b14f42764ce18b1e13ba66fc6230c4e1a041fc4cdd85d62ec266dc74d0ea227e266cc4cb0a01335e2fe87dc999f333c2b94cd58c4e06ec3554cd38cd61b2c3114cd1952a17fc5434ccf82c215ea55fc1350132030a1bccabf188d0dde1bc83771561318e1498c62999b0f942154ccb92b2002c007800d112133260a680930231331e2fe86490c2d331600688609987003444c4cc18dca2a3a65fc0e7021d32f64068b6901e932ee1fb84ec979b0f2c5e68cb9833a2b0a65bc4cf014e137a65acae70fad0f7e3e883df156131ee2c787790efa31ec1ca4cb38bfe2782658c9e30dc2277a657c57f195b0cf43be4cab8efa1dec36b88b899530fa421343df97aa0f7c3d54ca790762ac2652c6030c021eaa651c5ab1915328605780a717aa1f2c56581c58f8a071402081ec993f2c4436186810ef2188c11f88b8993b323c55b88d09937132c5324c99945e0da45004c97909620b20f8c7d910c61852041c07f0106) (ReplayFast.packedGroup 6 0x347c03d82471ada2d94145839d118222ec01480230012001c00c805d000a140c2808bbd01b2035c15e840d11260fe43e680671afa30643048827110e20bc1bd877506561bbc0c98719033a068c26488cb11e61a1422243b1800e00140048d9511220a2c2d388c11176008c00480070032001401387530eaa052444688e71a0a1d9444d8abd16ca0afc16081c1039e072c0e680d901ae0fe44658501063207f468f84d104ee01ec2438ab2814302844698025004600240038005004e1784448828b0f220d9c1c5838d0e961d5444c875311ce03bc6c68149111a0794682876511362af415f82c10396035446588c7063207f41d8810a957f144c64647cf81b2140a2f0c025004e0abc15883a70f21028646980250012001c00280270e96226405088cf0eaa239c3a981491b1a0abc1588d05111a0c34187834b10c2223c46b81cb01aa0a4c3b2889b157a0b0a050c009000e001405080eb8eaa242a050c009000e001446985e11b061d2c44c80750046009c07580a10c82117447f86f9111a0794329860791960a0c100445d8c8200a4013865715f905260048007000a1d4c55f888c8143001c00480050e96226427b892b05ae0a2c1c681490db6230445d8059003201743b2889d1146226c5948ae7157a2d9405088e308ba15fc2d28189196e172c46381730ea6223460c86071a2a05a2303cc1902e6052446088bb004a008c0048007003200140ae811d0216235c18c8861039618ec623837307f111760038009000a01dc3bc845d10ae172c2b9445d80120174351845c81431d2c0a486db176a02842b5c75311ed02860048007000a226416b84f712561d9444d8b6511462b9c47788c10032306405088c70aae237c67484090b521414319863b0c0e2baa050c8a516d2226c5b28abd000e0024002889909ee24ac47782d70516230445d801901e20354555856b04a20b0c28285a9083e072c1fc87d101421f0402180f481d7234c2f08d830012001c002874b11320b5c1c686db0b861d4c4468abf1a0a1d9444d8b6501d622c45da85530a9e223c46f8409182503ae46982d70eca228c5738c1911362d9455e88a502ee13dc1458149118222ec0048007003200146a98d69111e03ac06a80ad02d2094428281150f9e0fe26b4c0250046157446f84090a0a18ec06581cb1afe042a6a9c2d70eca226c5b28abd113a2ca414588c11176009401180190bea15fc0c48cb7118e043468ac0cb04a20fe42824d05805200940048007000a144428b8d70957f00a401386410c8a2bf232dc65b1a0923ee0128023063a042a2f0c8d31ad201e438082610e161c3468a88fb0012001400380170e96226402e845d1aa600a40128009000e001455f88b1176a13cc2f0879f11dd1ed632787b496731f6444d48fb80120014003888d11f6362c6c280170052017401387550c4a10743208b39098e1a146c04d159ad21c2c47d8009000a001c386888d0e02005c02e838b04c2016c47986d91b061d2c68a88989b17002400380050eea362c42e4abf8012001c00284cb157d35a602d800700f6129424f8709043e354a59cc009000e001400b888d1ad223ec6c28d8b11ae1dd459c4d698052008c0048007000a19043268d68967300240028007111a181400b86db0052009c3a587550c4a22644738d8f0d0a237c417887116713656012802706b60ac26c9c5110a5a14cc68088ee9b1b0b3c16b8d8c9b1f00240028007111a00a40118861039618d457388a31b1e1d2c44c86970886364628887649b1f0b3c1698d8d8ba2233a6c2c009000e00141498d85070621726a9c059000a354c0908d8b870636261a783349b0f1d2c4814d1591a6002400380050eaa239c0778d851a2a1dd4611885c9a2b190c302839d0012001c002882f0f3e21c44778b390ef61de4449835b1a2a15fc6be88910312223a6c2c009000e0014149828b10ba233c1a583349b0700a40128009000e00143aa8d6d11cd354e0048007000a354a6c0c8610f6b1b7430287b49aff0c644654d7d804a008c0bf855d021935ee28b882c9af3119c23487b89aef04c4096882c922f0c6448b4abf957e242a6bac27704d135ce0ed8385059935c627888b09adf0014003800910ad35b62658d4e9ad70dc415f4d69888a224a6afc65f1abd359e28685f88c1b2ca4417860d09b935962c388569ac734f43bc4d618d9623ca6afc2ed035217fc30a886310da2b943ec880f11460a8426c87649abb05fc1e04d578046009c6ab4d5b8986112a6acc7971131355e14182069aab1e5c46d4d538afa215a6a8c7010dfe01ea6a7c8b110ae35362c784f29a3f002400380051a3d352e3008603159535263ce8906965f0fa457982a10e862cba6a3c84b09c932fe0128023197d2b0e3008603158535162048b708a9b132c28c80ad0a9a2aaa6a1c79b002d350628c8bde9a7b162c42b4be78012001c00287bb11ee19bc5f34d3987d206a402b4d358f7623ca68fc5cb10ad32860e58860993f002400380050b92215a649ccb70356068c0578c7187d60f8c5614c6b8a26132c5558ad50d752f9e3cc80168cdb19040048007000a23cc649866d0d86223463588fa97af18145f9449d893a15ea57cc8c30012001c00280d5058220643f88c8b116222a442b4abf8b8e215a43bc1ab17ad1b160e586070586035c3d743a3817e0ab20f7cba10851)))) (q (q (q (ReplayFast.packedGroup 6 0x1e843cb88ff120e121c46f872302d605d46a8872706ce1d4c44681490eca227444d88a716ee2af42a482c1057e03640e780590efa1dec2bf86af0d962e94479405986ce0a6446d88c11176016c02c833d06ca0a741d2838f045609c403d8c5d10011c9e0048007000a1e443a981490b4e22343b28b4f17791c8e0128023000e0014013810d01de250403a81630ea617e43c881e50e461c9c100445d8012001c002845d0cba23fc24388928acf226c5b288a309f610245de84250b4e12a42f844878052008c3458d5a87f31ec442d858486f709444638009000e00142a98d651a2d0cae0128023000a043c089815782ae03ba128c05d11b6234c168828b0012001c002825111320cac2bf88db005200943cb8907195a1d540a484f311ce238c28b80ad06932c243b2432b8012001c0028857000a001c004805d11b6234c168828b04a222641a488e3065623bc3cb8907054e0cf425780ea86930024003800506910cae0048007000a094444c805d0f46236a128c009000e0014195837b11de002400380050c0e234c06a851f00ba236c0b7828b05a2230400c80ad099603cc3f387e516522ddc55e8b65179e0a7c1608251191614142c08583068a348a1bdc8d30516017446d82d10012001c002874f11ce03541bd80ad0a32121c2a684af053e159c2d3857f101a224c5b4855b07f1159e2658519015a2d0c14f8805101a2d945b487c8895f02b428c884b179d0fe6079816b0be9019e2978bfc80bb0024003800500ce0d3c2f08067000a001c004834f0ace240c3be80271626224402e890711a600a401284af07f2223c27888ef0afe0024003800511c6221c19544af91de3234288834f0efa15fc00380050012009c5898891118a231c2ac856111c612bc46f48c58012001c0028607110f16ac63548258d0e1dba3e9c1a90cc22cba377c1a50f5919b601480270c8218922b3c06700ba241c1a78d6f0efa162c2b3460f8fbe1d244178b37101e227427082a10c1e1d92303c8b10693215c01480251a990af61a487b11049019e469805d11ae019c15e88c7120e002400380051132365444882d70c0e1e54477817f004a008c377881b114e1f4c48585470226043418c88610cda00a40118009000e001441387651b26224c2618d670885209e01480230c82356c58c47d38052009c28b87650f26190447f862511e6197c46583191aad1bbe0bf8007000a00246ca889105ae1dcc1ba8293118222ec012802300320b0415f80cb021635f4086831911be14442a3886111ce2c640e181c70996036406b8765113a226c4178b2316ca1e4c47f86ef0f0e140424887cd88061f4a377c8c1117600240038019000a16bc42b8ab10b1632946b087788c0f241c1d885678f2a23ba1d8c0050012001c45885531a010af60048007000a22641d888b1057a23bc2cc85668763241c0028007001222641718d9511220dd41498029004e14c40568607057e1bbc1d888f30d963204314888d0cfe3282377c009000e001444c89070cdb1e4c00b46078012001c002881316ee0a7c19e879511de178615388568763008c01381c107620a845bb889d0eca190432f86068763070446088bb004600240038019000a009c0c581ab0352232c14182010c821a2c339876511be223444e83e90bfa2db45948b7709c213943098c871106318215ec795120d019e469805d120e00140038009057a23bc6ca889111ae1dcc14988c310ae22a44718abf00ce0b5416988c7191a232c1fc85ab099630842f04067800a001c00488d300ba241c15e88ef1186215c45488e3157e365444888d70ee60a4c03383b1015a231c64685610b56132c2f0c8df005200240038005004e1d343b38625111a23cc20485fd100d12be2d580290012001c00280270efa1dec2bf84af0e9a189469a888c895f132c2d58be70cd9019e00380050012234c02e8907057a23bc1fc888f0656235c1ba82930b56019a1fcc0250046001418e874f0226043c0b980ee876323bc55f8007000a00246ca88910526241c1d888c7191a158426588df07f2204c5948b7709be32bc14f43f9920e23bc18e8007000a00241ba82930046009c16082bf0196070447d83f9076e07f443083c983960f221fcc4cb0b562afc3be857f105a210c5b28bbd07910ec6003800500123654448837505260fe414f833d0efa15fc25786bb0762210a257c009000e0014265832a87f3001c002800906ea0a4c40283b1957a0b0406a832b8e9e242a15ec007000a00246ca889111ae1dcc1ba8293057a0dec1d8832b0a8a157c473888f10ae035405682a705820cf456d432b800e00140048d9511220dec15e832b111e02b41fc87d9100a0a7c243c33d1a110fe6003800500120fe444a84af11e617f41e443f98c0a0f263a688f686570c7419543b186f6002400380050996242c42b85450b6633da1bdc009000e001445885511a010cae01280231a310af60128023059e0b5416b88c71206157c68c41938792113a050c81b05850176469805d1b1a361a02ec0050012001c3a5805d1131019e28f8af880bb001c002800901421d5447385a711a601744478d0500ce1fc445281490ec9019e06a8029004a00240038005118a353a02ec007000a00246ca889111a602842d38783005200941d887530eaa05244468b8711ce25046828765113a228c44d8ae7193e) (ReplayFast.packedGroup 6 0x1784450416b991e215a079c13f030503ae09c812280b7000c4148aed10ad016615682b1062a06f2014c00319f5009e1f583e315ad0096282848f0a05008e0e482490c690066281816b01e5002626584e1035200141f182a1054a1d141488d770c2a1ebc11787ca800f06ac1fc400583460a3c1504003800a001c004805900060ec448380eb1132062c3cb88ff115a0064180836e8033001c00280090762241c075889900061e54477818b11fe130c011837b09ee218400c8029170e069200cc007000a00241d8890701d622643cb88ad1b2a224402d88f300462234322834505da1d9444e8b6d113e06a4663846d16ee2ca43ca88ef00060dec46080190a9e1574471888f015a0f8c15082a5064e35dc1178bd480471d6c02c40038012001c002860711be0dec27b834500b623cc02c8009000e001426a84cb07d203ac44c865d0eae1d6c483888d0f2e1e5445688ef1b2a22440118003111e15a417781890eca15fc2b34023800e001400480eb113201643ab89070f2e22b46ca889106f6132c1a2805b11e60b3c1818301111e0f744304003800e00140048d95112223bc0758899031623fc02d88f30cba0d14012802302fe042c013886105da2c7c001402780b2008c013828303fa0b241e0400380b623cc0048007000a03ac44c865d06f60fa42658345117600640d482ed18fe0cac579826d0eca1cf43a28603014e02bc44e80030c1a216c237858487bb02b413643b18eae01621bdc0050012001c1bd890a868b01640048007000a14441f288c701d622641ee890b197e0c0c46d87a30f2e23bc483834507610f760048007000a03ac44c851707ba22c21f2c05907ba238c298875112050f762888bb487931c7c2fb426d8cc20fa459a836c834f09b40d381ea8053016c01480230886111c2618690871f0cfc146886486f71d7402c436f8d16355a1b6c1a90fa61d14579432b87ba180430b432791760064148828f159505be0b780f2833b1f0401f41918996141202dc009000e001407588990052009c0c5805b11fd062e02c87930eae241a075c75100b101760c8818b0539016602c88f3071e23fc014802700b71b2c313405986de234c0048007000a0dec44c805b0a220cac02c88cf00ba236c01280270f461e5c15788ef120e0db446b80eb118e0c4c2ae8861033a1d9444d8753157a339444640eb91a601644678005000e00241bd889900ba236c1b688d705261e5c483836f00b61444195832711be19743b2889b157a03ac160432786f600940138059119e0abc02e80f1064e234c00280070012226446d836d11ae0a4c3d188ef071e23fc1b7805b0a220cac01480230a86130c2a7868b11ce111447180d50802132c1608bbb0a090a5614a84cf105d0e3e0048007000a0dec44c805d0f42236a1b7c009000e00141b7437b80b600940138059119e1dac157416b82d62f4a02dc059119e234c0048007000a016c149836d10b9016e0048007000a016c1b7c8d300ba236c1b4885d00b2233c1b6c025004e05261a882b080b7016c481805d11b60db4477879d02910db60048005000e016c481805d11b60db400b879b02910db602d890300b2233c0128027065600240028007055e0c5443088d30e9a209c44681cb057e205c573874b120e02ac44a86bd1ac50d1e28c8aaa80b701644678025004e0cac158805d11b6230c01487a30f2e1e84477890711fe34041a283470eca190402d88cb08ba23cc3f18628868f0cac02e88db000a001c0048797120e00940138059119e0abc469889b157a0b0415f8753111a072c4658313111e03ae06a80ea868b002400380050a2e03aa195c059119e0b3c2e8405b8cbe19b4479405980ba236c02c88ef00b63522138c34518e5016e02c88ef00ba236c3d18d8680b3017446d805b120e0014004800700b2242c3a78d5884a31fd40e941a59a7a17c202dc0050012001c075805980b2016c0a4c74b120d016e0048007000a215c02c805d11b6234c1b88009000e001412888c709ee157c195831f10c20a2c168805b07920afa02dc58b0ef232b40048007000a204c5bb829d035223cc3658d4280b30dec47188d304a2231c145805d11b60b440048007000a226428b80590aba0524483819d0eca226c55e81a100b60db415f81cf0ad5068614582d106de0364160405b80ba236c46982d105160dec4718009000e001444c851704a2231c02c855d033a1d9444e8b770456226c5b288a309f6237c2658299118222ec012802300b61f0c55884050a02141424580cb01ae109421483e507b600fc0f38323021617b40d08cad0539068646088bb0032069465c405b80ba236c46982d105160dec4718009000e001444c851704a2231c02c855d033a1d9444e8b770456226c5b288a309f6237c26588c11176006402d87c10f8a1f4420285010a0a122c06b842507ca0f6c3e587ab068a068414e422b868e321202dc5170eca227459488c10032016c19e83450f5a0f945d587b8833b237c01480270c82197457e405b8a2e1d9444e88a316ee13ec14f829d014e230445d801904561eac0ce81a1007e016a115c8c100320f6c20187b9084a109c23486ef007d05260048007000a226402e8d5480f716bc202850080b71eb46bc8ccc80b30a6402e8251118e13dc195832303ce0dec4718009000e001444c85170996234c14588db05a2)) (q (ReplayFast.packedGroup 6 0x1a603e897510ea01ac034806d19960f1c3b240558112263403e897500aa147431840558c5602244c68835130217fc305805301462544046808702962274451889b16da2b9c5b2805512ce067c4b487790d5e184c30a83d9011e110c225840107aa1a2c31c8955113e072c4ac895b01ce229a02ac089131a20d40a5889d16da26042ff860b00a61de4357861317920f6402a8968829702244c6807d12ea1d940b8814a81d31d2c4c440a381462b94451843112fa01f44ba87e7131214dc32280e90ec9028e05187e9130a10c44be85fd011226343058053106a1de4357819f12ce191c30983d900a9067e044898d0c16014c3bc86af106a25f40cf808f0aaa26243228af0833f067c044898d0c16014c3bc86af12fa17f404680870e96112c42f898907b22c54309419f8c16014c044898d106a1f1c3bc86af12fa17f4046808700da19045788613011e0f6429e84428147182c029807d12ea25a429587e9130a02244c6843112fa17f43f3898901d219143b288a516d2228c573883513021db4046808710d2259c29f8af10c26023c1ec83e30896110c345840112aa18e444f8913033e07a44ac80a301f22e6c308486992d210c44be85fd0fce262429f8bc88fd30f9c4c487e7811230121eac96d09961004035806900da25b420e850107aa230a3e3c3ef00a913a614582c280ab13b402a84f28863022421843e780fa2fd2044c08913120c1603e87e881530a2c4454089815202243c1829780fa2c744ba408980da01ac03487c712c62c1c665829709d2022c044830507860d3c1f34305859e0c1418d895b12aa22ac145864918121d123e3c07d0f3a25d23a2c5fd0c6919de2898ca28b631ae45ea44e98dc213a44c24545840e08140ca81be85f71af43bc42a5829e140a069c0d30b62140a048c37115c501f65f0808d0112021c04885f70a22169c5f186af05f6262446b898d00fa0b3c07489510a8e15742a9896d12ce25a42658793130a1b2c35e8979011e01541f4865d0216186c065886910c501f6046808917c217dc035806900da0a9403e88d0854b0bec4c488d7131a2f8c365854480fb2f8446b877d05f626244c6807d12b20d6c5ee407d85f626244bc8be111ae1df419e898d17c6024433b807d12d2153c152834f17b90a96288897912ce19743b2889d16ee257c15283ca8cef0cf4288880511361d94557865712c626141a786bd12be023c1e5407d89960bec4c4808d01122f842fb85a701221444045808716ca01f43b28aaf0c82191432e865f12c625f44b389550aba2e04601895080fb0bec4c488d7131a132c046808917c217dc2d380910a222d94281877d067a2f8c357889d16da01f41f4865d0c360a963c9808f0d7a261203ec8a516d222745bb8b2909961444484807d117e259c2ae8951019e02b45e784e1054a00141f1802703521eac09587c3008603e22a2c79313090bee3a580910aa225a42a2896d0996157c4a8855b12ce2f8c357808d01122f842fb85a70a22022c043806900da26342eb82a7067a1f9c4bc83e90f8e1af44c2865911b60bec309861b0bfa1d140cd897d12aa19dc10342fb89960bec4314745867a01ac034806d0e8a237c66582eb1685237e583879b12c5236e26582cf11b6184c3a28b4312b22c1c17f896317be256a46dc4cb10c621ac5b28b37155613845ca895a8f8f25e41f486af1302023c2ff861910c62d943e347e7931a259c4b68beb0d8626144c086df0152193430287e691af2f845e148d38d522602468c8cb12d914f629e841c919f047c19c48cb8b662eca463c52118d1230e2d388c2918b132c63447e58cb21f92461c5731765230608f857a91772bbc5e448b9905e204c57148ab8116021c0e081cb12aa0c6c3448204914f022404382fd022122860898111012e03ba44cc0bf09dd22462248ae10895223e1418732910f0d7c1a2486f86a20cd2430c6b10d3921764f48a191802284a42dc0130189212e15782ab0c4618940a0848104860192414c3370676051411a8064904f2c045b28ce690030c5418b80468fcf148c63447e58d622f1a3f1c483028a01923e9c7c50b3e121c22e87c986a61dea3e2c77d0ef20d5422e47b1868a0d8c3be473d92b60034005800f11551c9e141873a893b12742bb472392a20034007800b111d1bbe14582d1057d030e0a080c28d9f1afc15f82c1039603544d246bf94ba3394504467588722d6a1d0c86f176d000e00183a08cdb000c6754629800634c21fac00307e9181e0018d1a8c07000c5a64601800630522d1c0030b450aee00182ba8bdb000c695439580060e522f0c003195517460018c9c8b0b000c468456b800631ea2b4c00318ad01c600180708acf000c35f406f800601ba01ac003006901ce0018072806f000c01b4039800600e22a4c0030ce9150e0018c3e891f000c608448b80061b3a243c00316bd11ce0018b9688db000c5b5445d80062e22202c0031691100e0018ad287f7000c5ba43e580062cea1d8c00315d90dee00188b880cb000c032436f80062b421a2c003156d0cae0018ace864f1d943cf886f13090a8e19e82a2851f324c416424989020fea122c5570219088e239845a8393088c122418b8b321de20b5c2330439016e1ad877d00060d6c0c5882902d6305402d877b169a120c36c81a584820aaa0c5c35b00b6005c18888990f3e) (ReplayFast.packedGroup 6 0x244e3d180888f83287c3d18a5880871f04021462d8286090424180648b03050c06242bd84720a1a127c04b0221074e127818f0c5a074a0b7cc6b01aa1fbc18285830b0205bc0d582bc9213191416b8764920f132c40348ff890623fc1df813f00ca240e11b833491ff120c11e806502720cda47dc31b07760ef413e813f00c923de6bc8cf891e719cc39343278dca181419348ef81760ab21abc35906ae0192184c30b0612011a473c5990ef9238e2fd8d2d0be1237e3ba8a0a91a711cc469877b0ef216841fa48db86b60aac3bd8b9b0482120c36c48d78efa1de4469c6d107e9234648f85fd16a1231e023844291530ce40af8122910f1dfc425c35506a60192029c053110d1f8e02987e29003014c400482980a620a23e9c0530fa51f1602987c49047014c425402980a600a2001c053000519b6029866c8c53014c31443f580a60fd2301c0530c0520460298d028c03014c30045a380a6168a15dc053057517b602985ec872b014c1ca45e180a617822e8c0531151166e02985d08b0b014c2c2456b80a615aa2b4c0530ad10036029800c8017014c005400f80a6003a2a1c0530a85122e029848a8b2f014c408447380a611ca236c05308d91176029845c880b014c202440380a6100a1fdc05307f50f9602983e48763014c1d8437b80a60dea023c053008d0126029804880cb014c032436f80a60dba1a2c05306890cae029832a81d70ce419a815f01d508be32281ab15e208bc14e45418bfa1914309451b8a8213c217ac52105e9124611f81be891f014c1fa877b04820ac2217c053001e330a1cfc0530b92172c5d342c380a6123a116c42f0bf107ae05d830f0559053e02983450d5104b6029800f1989008e16981cb0c9217f40d4861710c621b45808abd0ff6203c3a28639057e0b0c01181eb053a0a84248814f045a0e7c09687d11045121e02985970b36019223ac51b1779086602987b1118611d436186bd0eee0d1436481390286167c24383390432086c02c856794e21e7c53744878ace1ec44618a0a88eb014c2b3877b06a21ec41b08487141a0d6c50188c3189628641fa84750d4e1bcc3d28a6e8acf014c3d888c318b2231c1ad836107ea0514510848708ea159c533478b8f161a9a2b3c0530f4a29bc3798566843b097c10e48c780a61ec44618c590ef6180435e859f14de299c3cf874b14e1230e02985930b2a0fd430047b180a61ec43bc48bf94521e5c54a48ad94061e5c50b462580a61b2c5ce82ba8a0f1a343b7415d80a60fdc65d86210c4a24cc241824100c9045e0e586550c710296204852302e22fc428340958f5a1eac05281170129026e0ae809a915714b432e83e90849229e37289e0911b1a2c1d0488b85c627320d6c1cb039a06b243cc17f0bf121de345873a84eb09d439b48758bfe1aca439c38d0716332a434c2810785218602987330e620a04260848707ca1e0242fc6af09521cc241ac31f18651fa61ba829317b50b1e1ba8293058d07660ec82028d6b0fa435a47e786ea1f9641787c791661e1a388c4a100f91c3e1f484090d6b191c42243af875e17e2356c4cb0a2a2e92330c9cf05262732318c2d11581184650781a91365182e16882e51361026e04d81208c0f191c3218a3e8ba7014c00586068a9b17f4603453d87b22bd229bc3e31795142e65a8b7082df02b4173816e89ef132c28988070e921034205881b1795006614584cb01aa02b428c82d515c6204c40c8b2916d21fc426f857f0031122656d8ae2886310741f3c447089211e41fe43d583522cc21e3c045040d0e86022820481ef148c07b409185b60242182c28b06090e3e35a887686db1c3c03c8710804f19841b6401f803e009a07bc2d901ed0c9e32888c6860b0b542a642978bfe2182138c2e5071d07a6172827083771294356419f8c0a142a0b8c64d1a8905ae2ff87e482970c046b940a18a7633fa020c74b0081023e0cb816a8117014c006800b001e2232044c053001a002c00788ac80fb2de4029c07d1312014c4bc8beb011d01f6044807d12ea022c244408d913a2ddc1e5408b811a022c05040898112259c029897900fa25d433e848881d30dd462340a181421cea051c2d116810226051808912c6014c4bc807d12ea2fac3d18988814701f44ba808915b2258a044c0890146028414b4089811203a4051829681d3014c596897881471d2c044c07d12ea26245f4807d12ea14cc04483d902e203a4051877881d301f44ba857f17fe2d4c1938969113a2ca460640a380fa25d4050848881130224029897900fa25d431080a1130a1e7c0748b1c811302244c4805312f219ec047c985180a01f43cc8974811301f44ba805312f202243358488811301f44ba8489011225b44be840900fa25d428d864100a625e433f80a10146256c182898d011e1e8c5828962811f255417081cb0142014c4bc876511462b9c3138639011e06ec30288d281470c143ab898c811302244c284f717fe1de4050c0530d9625e2047c6db0ba618d2044c3e710e5021e05682d5053d01b61b886ee80d7028443c4053811226343a5805280d3065c0de4053931202244c683a1131201f44ba8053091101561898557017e30ca029c07d12ea01544be8089131a2c3433889670a66022c04686f90e6e1abc41a89810bfe182c0298069113a2db43098bc90c2a0f644b4808f09d9))) (q (q (ReplayFast.packedGroup 6 0x100c3aa8bc692cf28dc52c8a7714f226fc4ed860512cd2fbe0e58bee98d316cc2b941df94322a5c54889cb140230c414981cb0c0a077c3eb496785da10244b34c618e5e0f0262ec5531131315e18682aa85670b3c1594c43993228620efcae703bd30fe1b88a029863326c52a4c1584fa0efa608c9e705d228ba604cc951455301653b8b25146d300e52e8aab13492ffe52f8aab134d2ff63da898e958f2b1c53d4bd397a6298c529851913552f4e5e98a450a4a266a58bcb1711992fd609b8c3097e32b9c08b4beb8812045a5f4ca0913e2287c1b486be97cf27b45de89f897c30a4c4034475949a2914524847514612e9e5d389ee97930a4c4ff4097812e00d25d3c36914392e5e35382610d552e5616b82ef13252d064fe89e305ae0a7a109c70b04261aa2583c1b305552c0e2658d2890f3280c1b889e890e715cc0b0857a8cc32ea4330478d86ea27ba0b0c1611605055e5518aa9139902e608980b902ae043a3c5c7790ceb163c5ab45c786d228922e2c5c50dc21b7c54545c5951a1b94549442d885a1de20ddc779085a06ea2c6c58517c515b634187c0886b27dc16b89dc885b1f241bd43979922296a10ac37b06a617820ddc779072e2c1c10a8015085a06ec0b3800e842b1de410a85870ad908563bc82151682162c21a456d842a2d043bc858f086b2d6c33e83af88062f8a10ac3970ef20ebc3a58214875f15b43c786a6842b0e5c5a0861f0ef211fc3aa842d0b8a16342c38b5b0cea10d40328b07075e1d5c5cb8b0706ce0e4410a88790f16115c439873d1216002c391801911610ebe3ab8b9707220d5c1d782aa8b8b1de41cb842d0b1e1d545a087790c822d6c342867d0afe2f22216c01308b22e9a1cbcb410ef210b42e3878d17c217142c58167072d171633d81670b8a16cc0078b95070a2f8e5f18be714f61e6c5114be78f321e745154be394fe2a6c3d28a2e97c31e345a0842d02ce1de45f0858b072f175403c8403072d2f863c68b410b8e10b40b385c50b66003c5a88b95070a2c2459a8bdd17bf2a643cc8a7c97bb1e5c3c98a2a97b7163403245c78ef2163c2e3478d8f1a10b22e3c42d0ef22d0430f847f0afe19045ad8cdf0d0a19f42e3858b172a1d745e44b9588060e4a2e3c57f0b8e16dc5e4442d8ef22e5421642fd85620aac17e80c497af294c50b8a9514c62a3c4f284cb0f7218141468d10979f294c50b89c91356279405682eb051a351a5dbc143028a0ac25dac077176d05c60b889e2885b1de42c78b410c3e1de423f857f0c822d6c33a8cdf085a1a1433e8bcf0b1616545da8bc897a714c428b899c979f11fc66f857f0eaa162c5e4c403178f2a7c1ec8003178e2f245e5ca7d15321e945164bc98f820bcc3414bc794a229243d28a1c8d071a0c3dc4215842a310c00642f185e60bc45164bc386ae0ab25dacbb50eba143c4278163176f01e41cd4bb58a1e026c2be4b418ef2163c5a04b9580260f4c5d34b418ef22e8c5ab8013172a15f43c681671682059c2c580790baa1d742c2839297571f043b2889d16da2ca430b87b914952e9e5ca857c972f05642fc4b958272057c0904b1594322a5c52a8a9b1396279c5488a6514020a3458a4b1993ae26ce4f189cf139a27844ea89af1632277a193c4cb064d2176508885d13652e4e290851714612e265c48a548d7f27c435f89ba9713290c28a8a64970f2a5c5218a9b14ca2a4420484cb0c0a1b745f94b0d949e29144f78a31149a266c5868a5096f30a3419f832e96eb1b943c346118c22273a56bc8670bbe184c56b4b738f262852453c8a713bd1ea63d4878696d7280416b89e6908b10244224b5f947227dc5418a8114b62c344d14b5386260ab25a8c43508f213125a6c00b002d2d262938a589687072c5664aa9955227fc1688a2c95532a8c5544b418b0a0e5a59dc79514f52cd654d8a7f0f3e2a72597c409120d2cb61d585fa96432c843b9877114252c8650c8775152d2c7e5448a9715362f9454e4b1d8996196a581c09916052c661498b1589961ed2589c43508f20ffa586c0d501492c2612d82670e6d2c1e133825f0d5126264c48a54960704d40904afd93b6279c3cc89e283bf299454881df148505c64ef89d713c205c44e94af9821e044409d80c695eb29442658a6095db293c3028a4c95c30d5c56dc2f905552b6650484cb140d2b5e5418a5b150228e4204819e87470c3c1d14ad399822a52011c28b00452b4654d8a610b5629ea567ca6115362a345498ac10dca2f5a560ca8d081228fa55fc75103c6066255bcb03150618145404ab385560ac418980c48a3f2acc55b899b0a3e292255bc5130a322682559ca59148a14ac4ce483795660afa212c4090996109441b87de955f06a417281ec931b19f45c949898a52145c53f85b314c90fee68383fa930b0bbc5b94897801a225a4c0c47908fe17ea285c6050a1525f613b8979870a0f0245ec37b06ba16542c588bd06fa04741dd83bf0606060a499c77912661df24bac58f0bc21de43618603026e050424ec49d0af6213c279496d8f42100c517493397360fd451786d1126525a63dc8a5683b306bc0ec49678c662c843b2496388fe0d5a3edc4c30fb5257e022855d0225256e0d982b28a3702fc28d49598ef21df41af860292ab0f943c048978016003c44b4951945e24ce3d08a9a9217003c005800d1215) (ReplayFast.packedGroup 6 0x230c3d843a38a36177c4b183a28b1304ec09e82ac8267162425e85f080130ec424e800916b61a2c521813315222a743208c9f131229542d387c90b6630445328765169e32525adc3b10012187c54e8133193e272c54486410f92279c1768ba30eca22745ad83b1145d2e8e2c58511131233842398b898b2e1de25adc7c913ce2ddc48f8b5b143122663c083c302f211722efc5571131002630f8009151e2a1c09983b10b4e190464f8a2d0b161f242d989e514c62d6c50b877306d60bec45f86e50f0e22d440485df123e2d844e4868b148120562c587790e531ca440a845c96b7162c3e24b5182ce320a599c28b0ee217f40d482d31802136c4384b0b84be0cda562c28d0fb12ab611a836e918f2ccc44f42c590360b12004c009093b163c23982fb0ef211742cb81370939002666183b100111f0e58583ca864f179c0bf88c6801304cc2d987c90b4e1f0c30f87970c82289450e8a271242258446c89d1143e17f428b84cb05f622fc19387710dca1a2c5f982f3136a102c3b2889d16da2ca45bb882f1a4a1db40044291913a2422004c38f05220022099c1331985284e26589ee92db1b4c1ae878082671f0c4b687790e5204cc22e496d8da61de24b3c1370aed240e0078d268f87162c66144db96da2ddc26d882e8573261405682b9113910a618681b303f900fe3e1803e810b283414689da80ff021403f896b081210a214dc29b09c116362c6844e8393139426e80af17f104ce0e485f7026615da01fc03f085522de18c884182fe0f0a40ac13d0bed1f6e1fa877c85230a4456246ed8dda1034319412d801604b221ec06502fa10f2242c6af0c2908ce22984848377153c0dd409b8c820f6440a809a80d308cc03447c98b16235a392c17f0fb51c56145882e8a7714ec27640ab951a02ac54946c58dca28a234bca110dca284a30fc61f153a25b42018a9b0ac6327a30fc403193e158c4a88bdc8c3b220445b45638d96158a304c9d305ae27b2258c9d505ae27ba213c7b31082109a233c6090d89109e213842908ce12c22c6c83b06ed161e30e809a869b0d34481457d99362a722b6c6ff0e6d158e2c5877888ab072c600828b15d235aa19dc33b04d20474006443d839210ba21cc45500e510be2fb843d0be90c8e005842e85e3132c17a4273801a003c005890b0a42224a0e4c58917b506ee2c384ec82ab328c2948c9882430cdc19c825f043d033604d875301361de423f858b0b1e03341ff86710b1903363bc858b013619ac1d7409b81361d2c674809b819a07245d1877908fe0ff4139857d06f6162c2ca80130afe06ec2b187550f92026c090807700ea05541788d01042a2b22178ca9f07fe10ec21c83fd07b21904675868b0ef62adc3ab8003067a0f94191811105e22f3c2b68bab193a292a2b1c0cd03922e8c3bc847f07fa09cc2be858b0b2a0dec00981bb085a04840aa85630d22327c1f28c148ac703340e48ba30ef211fc1fe82730afa004c2ca842d0242055403a80770b160dec0dd8563155a2b2439282351981158e5898717197a327a0e4c1c90e961de42c580cd039211fc5a8858c842b08d43bd41c9839208545ad81bb0ef215fc13980cd0b2a162c1e9857d0136004c09081550eaa100c6738a9f07e2158c00983d90c8219fc675877b00961d5c3c88003067a1b6c063810d179e2e243d18966839308545ad80130ef216541e982730afa048403a80770b160dec1f880150c3e11fc64f83b107ca1a5c38a827d039134165ae8c429a070fd40834d018e261e425c4ca1d143e27ac5c48682842b08543bc4cfb8bde0efa67cc9b9039627ba67bc5fd164933ae3798aac8c73181431c450f807200d4287427384e61d2c1398ce98ef211fc0668b510b1616325a8c67b0d0e0ffa563c2350d55245e54889cb152e28bc5008a1916862ba45f7478b940a26dc51d89ed17de286a139cb510ef2162c2ca837b0f1611fc0dd8ce704e61d4c2c642738d2209cc53e8a990f4a28b413e891684e72cec59a85c90b96003c1398ac7122f0f941df891707752cee3c98b3a99cf1de42c58ce5880633365e58ac7958e1e8c662c79f14552d463bc858b16a2330e1d88c9e96a31de42c5837b0f1617242e58b51001e1c0413a4cc1877e327a56bcab715ad32fe18882aa9973294453089fd060a26a24a4ccb91292278265cc94918fe27125faca3d138a297c4f08a4f134e132c65683dc929b2fd44a64cad8a2a14644cc4b2f9472292c52d8b2f1501219614588649957294c2658a62994728c42998a488b8f171c5074ca192a22a745eeca990f3628b24a8cbdd12a1327e64f8a9d145a1e7453e4c9f993e1e5c3ca8a22993f29fc3d18a2e864f22fc3cb8a1b143a287c1938a26993b27540d489b8993727fc1b88a2c993314b451b4c9589962ef25c4c2dd05c226d25c3cb89170d324e544879914e932464fd8a5f060a269a24bc497094a1cda646ca911396290c5328a01145e03dc4d64be797ce27c25afcb5f1509041e15881070555321608e85b90ae91c563538b970e291e2e5ad878a978f0dd44fa4b5b92ea2f1c3408b5b0ef12e1e5c38a5498f72a044e18a27123e277a4b8c1a912e2247a639ca2706d227e2636c805157a2fba5a4cc6d14662d2452240c585620aac18b80c4978f1e2c3bc858f0b162d6c33e83af0f161de42c78b5b0cfa1a142c5857f0c82)) (q (ReplayFast.packedGroup 6 0x18446534cc193ce290c4e58c311a71329e1f4805695732ae451b879d14352ae62fe83e90ade1ee43dd840910861e1455c41ad94aa29243ce8a1c8267146c0998c9b035a2f8a452ca910f3229da28dc58b054e1de41fa8477114904ce0668c9b0d26146c6518be30ab60a9c09983f49947326c18888da8cef293c52f867714f1326e5d6837b11ad326665a8b24991329845288a850d5a28fa641ca5514ca12bc4d64c618b8a1b7454b4b4d8aa213b2319c00d169907be0f7863281db03b404e48a787d2290a422c4cb07d2145467b884510e21ae435b88a698331d44066434980160d2205cc0bf062e156405c4b0f961e21c2162cc1301aa0b7c16288588adf26ec50f89d705ca0a342b74c058fe21f7a5e2c6870d12012c18e817f0abe04442fc88a102c6318201bc195006d284e2d587ba914f2ca445387b88f1b1e3450348a7990613823e4ca650dca297a3d9c8a713cd1a4651e86e5148514de52786e514a9033600380cd17560e42285c6c30ef10e460218391153229f43d2859b14590e4602187c90b3614da04ac2930bfa132c3eb87491a522b9c1f583e30c6618d460c840d039e2bac04a8ab08263145c52840cd82ae03340988bab19ca1a42098c0070eaa142c33e8ab70262055c285867d156e001c5d58755153e0334320875707620e543e0837b175a0bcc3308765113a2ddc2c3839118f5161e50687a314050e4644d8abd113a2f143ba8391142620ba285c157019a1a542c385e10d961de4644837a82af163c1ca40cd800e1904066868b0d0a2eac3aa8ab70256055c4808947130e285c5478a9514a6298c5438a9914fa1dd426586b10eae27fc14987d7105e142c6948ae711022144206840b07d62b3456281cf15d6064c281883d0b5a1eca0abc755175619fc3e4853702ae2a343cf8a768f931e843d18a7a8a6f331451141578c3e1dd455b87570daa055c29b879f14b11b564fe879f13e919fe50a879f1419055e30f877502ad187e549879f14f1055e55b85370f3e29e453a86b102ad14de21e8a85113a24244f181ad8f922e6a0abc29314f629e453a8a490dba132c3eb87d91a52142c5728ae71102226c1f5840d15e22b34562887b1212064c10581ac819b03345d58ce50d1d055636a85930ef1033600387550cfe2adc0668131942e2a3c5318a870c3e0ec429b40cd800e2eac0aa87570762033453b87a3144d03360038bab0eaa0ec43e08007175619fc55b8641072a04c41bd80cd175a1b6c0ab876511462b9c6028b250f46286a1c8c293113a0e44687882e991308fc3134c83825e0fe2634c2d313c9316e65a8116982b1d5c4ff47f3851a142a0d6c83d0fe606b25fcc7a715c52fce26f824b815e092a5eec0d7014e34ea5edcc8914c52f5e4e189c50c0a26e44dd89c5135e132c27f4bcf945627f45f789c6978b2a2c51489fb17de27125e1ca5f15c6269a5b4ca5b14c20a5c52e86dd14c12d4e09b806495ff27d44f789cd0d76264a389c07700ea1c4a233c4670f952b163028afe92c70c345e1443d95ea10f44fe493384fa0ee2452c4830ae5187e24e8a530996187c02188710eae2a544ff88858eea10f229bc0070eae27fc1b38755093a190402183950afe0dec5d689e5155214dc2c58a9e8a6f2a3c2fe8a6314a6132c50b8293152a1dd4417887110a2204c4c3894712022f5c249853680871af4021461f8c821e4436d8757164a18d44ff8a4103961a2c4e444ff8eea2b1221ec293105d0e4644d8abd11462b9c44e82e103960a4c27f407f92f601fc4b24349801a003c442421594722a045258c9514b506ee5088a09140a2b645de40cd86f61b4c066413180ee01e437f83910f2104ae3aa8a9e81f327045128bef13ed03460be85f6819b0dec2c9827f098a1cda021c04301370dec3bc404380be1bcc10a814e801302ec5a940078c82187c00486910d1e079c20f80cd131624144a58a91153a2a2454d85fd166a25443cf858b12c624cc4d6834913ce0bbc53285250eca22744528b6d16522ddc5b4809b0376295405680d11a7e00141f583e3000e2a5c1c783f9026204ac69080f91596010a119c33d069e0a7c1468a18800f190411986af068a185409480068497029c00f40cd8012187c0668a850f262a1a066c61f00121a3c34880cd151e2a643cd8799145a29f42c5854112c60d2453185fd0dc2162c5cd89e500522a5435887711356261c4a3864114a602b45e984cb178a0fac61e8a17051a25f43ee850b10a221c443f840d01a62dfc14b887b0326092c65343498b662eaa066c6410f26254459d8a8d12c6162c2fe89a91736278c21e80cd0d5e0d242a0cb9f0ad50d2654987710b8a0bbc54685fd1286260c52885310eca2274451889b16da21f45738b650a821db434f869d0156067c1f1824b089a12342278c69107a298457a80d30f6503362c58b9b13c60bbc32080cd0f0206ec19e834f14a228540568531051a0d2221ec58b1736278c17782330b461b1c3648ba314a210f450a80ad0a6216cc3b9828d15ea183a439c58f0efa1de41a883f5090211dc43984f28467162c066823312a92eae2c5839496b717f45ad4ba3868a1654195877c96b72bc400f861293130dec13e83ba92fb1dcc62d4963863201142c5817f0aba22bc2178cf30b6a16e4450897d0ba5230e13183ba8f930c341ad8b0706f508ce25e82328a37) (ReplayFast.packedGroup 6 0x17b2193c5e9064d259e5e28bf68e531a4c39444558d262622172c2e508a91a0e28b868291ff132c6a047778eee23fa247c063091d0bae29782ea92bb14b459e45398a722612318c28b0c61247628a8c94885309f421449178c563182452c6d31979205632287648fc70ca468242db873a0b6a3f0c5b717551e962c784ec8ddf0a6455442f985f21a920c9c4650325088e1e982228d27090c3f1467589fe182e2cd8a94878f0c641e345e1815e160c6bd45718d86188a1efc7a51531082e0828bca839b2a645478987128e2a8454386b116b5068608289e5151e2a543028775051a298c26587dd103e20bc40984ff100a210c19f8987128e24043ab8aa913fe08ac1b481a10dde18c427b80d7065a073c0e685a90bba082c1ef41598d961de2082c74b020a05642cd8bab17c5146e28f8af514c226a456887e08957300c4fc449b948a28744cd83dd13dd12265328a19135a28bc6188a01052634cc1ee43af88ee1b621cac49b0891066652a8489153505660cc875102b106662c5851b054e1de412188a512ce0d920acc3950e9604141d78593020a1d2c066819902b20c5c22b8d030edd0566590866117c60c743a781590ede2c545ae85610f322052244ca8914ca2a4453f8c310956290a0ccc1050e9606646518be283c72a243218916833315fc3a58105019a06640ac874f03c510fe6138a5082b30dec2c2823d0482164c1f2831b131205640ff41e396422c545ae8b190f32294453089a913fa2b4463541998e962f8c082c74b019a12246878751013903fe3ce8a18813b1af43bd82fb06f608d4564858b19f21d3c11d8499083a1ccc37b823f0cea10fc610856103c61dbc22380ff020a1aac0cc8571013a00ca21fc2fb0d7a1dec1bd8c9b0cc2162c67c874f047608fc19e857f076210fc5ee86930c16178221fc73b087e0b3c349443f8ede10fc10344898912162c153877912ce1172244c75109111a4e0d68bdd19061a4c3ce8a1f095e265a244c3b119361d2c0668489072a33e4687874f11ab30845ae8ab70ac21dbc16786611642322446a895d1422281c48e8a09140628644f485ab06e213da644c661164234146444cf98b2616541bd845d0ef608ec4a74c89956e30842b0876f035a2f74167804116ba1e7451388d912c2248450f89eb0b5613da5aecc8914ed12263a78488929f1cec24c84c48913326c330874b076203345ae8d051a1e147c1d88c9b0ec20e542bf859506f611743bd833d047608fc4a7873309321c5c13281ff059e06b45ee84891906132c606ca1f0f3a29625aeca07141a282456c8a03143226544f485ab1a81253e5ee85e10c16253c5ae8c8297bb276c4e8879d13cd253e0d6851f0bc2182c64184890f3a132c52c4489956e12244f789eb139a264c4fd833f17b9122655b8d07129e122450f8d09132d253e4eb899113c233e45714489956e006c19f8c0d0912253c4d24c0d867e297c4ce8bdd89fe20145d8494f89122f744d0894f121a269c4d1877509fe13dc42188050bba321c1e5801f1819341e52289d51336341c5274d0f82aa1b2c15d4d099452341e0548cf98eea34ca32accf90caa19344e34cf9947e193c4db4bf1904606dc103820304ee0792163c9f517de26fa162ca07149a291452a899b13de1e3451889b919f2035420482c7058a205c3a18bf0904706c441146cf8d9e263a244c0ad05aa122241ac561106934062af8b9699e706dc18a8822996b157c18b876e972f0c7c3b742db99d60b6c4c8423984721cea047cb97011e1aaa212c515099617f42124bf78abe319a1eec29305b62fda175c2eb07b9109665a842499d70b4416a899699cf28ec2b089a490bf0a4c41788130121109626585fd0fae2b941f4864719ee109430986db10bd329e5218c938bfa0fa46624a13940227b44f88a1313ed322653a8a4914fe276c4df8a7913ea30963248b329833120c23d873a968b0b4c27b4b2b86b2050c15641338caa2702066c0cd0ba204ca255c40909562caa57ec9df13aa27744eb86ad13a52bee6448a8c8d27296425789a08bc3289450f89eb143a26d451189970352132c1698b308af3271c50a8a8d150a278c5158b45179d04ce066874b0265115e2c9837b07ea09043bd41338266115c2c582a70ef2259c3014457819a04cc201867b17c510be2f0815507e904ce09986930b160a9c3bc87290486229460783650db204dc09e85790bee115c21784c6914b0a9c2c58afb07c91a4e066874f0d2505661e18bb502b201f2349cc190266198406686410d261a343448815114a198440a8afd1925205650a8a9b151a294454287730bfa3392349c133019a1a4c343881519ce324a40acca715191a4e349881507622a4453b879d144d2bf65f185fd0e32166c5908afd18c2309450c8a65148630c41468c98984b30943cc8ce991da25cc51b884514b1339e58e859b17c52c766138b21163a1e6450c89e7139630c454b828d0cb52c7604289bf13b6296458e8a7899cb28fc53d852714c22b44560890699c31e7453b4cc59a221372653c133019a20543438a1515362a144f189c715ea1dcc2fe828d0fb2218c402889f123e1abc2c28a2a902b1a4c6538815054d329e34981330c82329c1ca4cc3936e274c1388a1a994f0ec455c857f0b2a184422e8bd895732a24512879d14e918465a485fd035a330455c8ad9140a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a7c53e8a1714a60684021809d153a084e1d88799153102761468a630b4e0e7c20183b10c162a8454c8a87048e132c5478947130e24043ef87d9100e2cdc3f88863081a322c5648ab101b2305204dc6c30426026a021c01f14a629f45318a17145a06845478c9f07be28b41468947130e24042d3875713fe1bbc1b484f70eea010c54a401f8342007c193809c89a7162c28543278c0e0c9a263c31b0a0d0c9e2db858b0ef2134c1938a8d1522101e3cd8a26864f17f43028327098e17f420344d3957e0bec55b44c78d862a4c3cd8a28880f28943cd8a84864f2a243618a96813b068400f85b7013a293452e8a111522132c14687730fb2218c40284070b16100c2cd858507620a9c5408a8b151a090c1f2816b075e120423e83271475101e1468a4d0532289c19f8bb10f362694546855f157e31ec1dac689172d02760d0801f0b6e169c04e8a09140e28641da858b0806166c2c283b1054e283c34b86af04860f9438783af090211f41938a04879f1d4433043b59432281c14c8a030b161de43be824306ca04f41da8a05123a215457383cf142a1b8426943cf8d5e281c55f86bd141e1a5c38743b594321344138c79b142902760d0801f0b6e16d42dc85a7051a162c3bc877d0d5e090c04e84030b360ec41f28b2106da0ebc231848108fa09c419383b512d629944968a3314c2296c5a387c914be05ac1f486b510c634a41e7840716461e243c3858d16d10ed626580ff0fbe1f5c41789170fe22b9c44088b3123a28f4521853f1472196c43d878716fe26dc1048367038235d2193c5b50ab617ec59683b50ede1a34193857b083a004c4a642719642291452a853704e2156c2af8751161909c63a885fb13de1e340bf8787133622d416a8bf8813b162c3bc877d04860cf41468299181e0d9409e8141013a2c6413884c70bf614442af8b1d106a1dcc5218b1515712c765328ac1943e1e6c5304835851a132c40384091582286c3cd8a4284e32c642ad8271106a30c42658af50f36287a138c6af0ee62c8451786c3151209c44e5868d15a120d658c828d0fb21d244178805103622cc41a8b3d0ea21f8c58e8bce96871dbc3a88320967b28bc4e5875117de280241ac28d106a1d4455c87e319722c7637087869633287452a8ad78f362942269c64d164902762c5877d05321de41218365027a04a419e86af051a2afc35e8b21013a13442698a65143e28cc52d87c906d60fa4323878711c32b5c45a44d389961f7c41787f11166247450d8a430d220dac3c344d18ab624ba04ec28d143a2914470892914aa292c29b836b0f0e1d4445a89ef10121e9c3ee82d115c61344269809c95a301043b74ab9945e2ec44d6415b944a2ec44d1401f803e2ae453b860702b52ae6303874b17c61d2c2fe8abf1571181e201859b156d007e00f8a770c0e1d2c54883b10f322a32303ca7702b7289c3a5879d1521007e0d0801f07621d2c0ad843f94ca29643cc8a6082b71d2c1d8815b142a28343cc8a1882b710fc265874b0762169c14c828d15a2100c2cd858516421abc41787d710a22b9448e8b19163a1e6453a815b0c0d2c765448a4302b7056c58e4b1999ca2a140ad889f138d2b4614684cb0a3e166c59087dd105e22d442887510a36245c46a87870f322f1a21fc74b076210fa4a4c79914a9209618e85611049241e69f89ac91ab26b45558a008e3731b448f46078c8628dc674891d07d21c6c4288b6d180d03fe542860701fd007e00f88938e962f8a0adc561008a1a3460585d502ca056c60e461190a2322a29fc00b001e003444940ff950a28fc1f4891d0f7603fc42842a38eea13da058c305195e31aa051c2e71325027616880a3053e068c058401f803e280c3a5809c81ff2db4309857f0a7d027607f8a0c803f06842d38299051a2b443a58abf019e007c1518b49013a286c51784090ee6241a04ecb4909962afc14686110d121d4404e8b21100e1024521879d146d184619f829915722524464857f0c210a8e55f86870ea2027446a401f819e147c00f40cf981a299200fc28d09962c645178a23124225844cb8a250ee625f405687490fb2214440788430a06160c62f8d3f019e15fc00f82a30ef92c66265828d067e2bc41738bb1095e20142bf84ff0fb20bec3b98a9695e326843ce89ac8adf28cc19f856e9293232414c877905f62bc4357886319860fa44a44b15900a2d9448e4af185321de417d86af04e22f5a568c74b03592afe33d8d0e902332dc5ad44c988fa132233ac5fd0c0a2044543449391021f5a0d0cbab034107362ae84c3186906860828a8f039a17f45438403034107360828a9f14fa298c52984cb142e2a3c4c3890103422b4438c8799166a1d5c33a8abf08060e444ff8863108621444388aa1152a160c2498b71159a07342058aeb196e177428144bf897e2e42568c3b11531160e057858309bd2b26628820b0f5a31d405784de957f0a34417860b8eea182a105c6b903562bc20d0c2990416041450b8c9f145a2a7c53e8a53008606820b7c51302dd077e59081de851f145c147485f8ee6217a15cc52d057118963bb8c2286b319f431241eb86b207aa554c64719ed193e3278b42922f1c6448b4989975a23ac46b43fb87f62df41f248378582036406b883682df0b540b748458cb221124c2c74d157d0a3e010828e91ef145447b45ed8aa2) (ReplayFast.packedGroup 6 0x11060b98bfa8877247c5938d0a883717f4145811703522c3a07bc06b0e8e03da205cc7b1421101e33687a48187163c439877d0cda030c27943ff80d610243a18c1280d710240e582df01aa01ac08b43dd9412281c56c89e9068e26521eac4071439056e0ad89dc874316240c2436d95ba23021a4c47f07fd01a603483388667295454d8a97151205ac52143318e9a022a175ca6513ce280405489ac85b7042402342a787d228cc69f8998851329544838a6482b7292c0ad826993ba0a2c4fb41fb94aa290c4f389cb135a0bac544408b8e96022a051c2db014507d6346831f074107863488a3a83331a24680408b8e9e007e0588761003e02c461e80b10fa602c4045858b06a21df204ac6050d3d022e058808b0b161df43bc884b06622bda045c0950162102c04580790ea20f7405880950ab6162c3be87790332308419e835310961abc1b683af051212f4240833304d2078400a841d088219040fa8a91145e2a2450089e713960b4443241f5825a07d450e81fb144907d63cd83d4825b27ac3cd89fc81170254058840b0ea20f7404a80b1054e066461085b50b72332c44b808b001a002c1a4812d0c9207d2205c55b0b161df41aa884b097a238a1eec3dd0161101e50f89eb132e132c1a343dd8b16102a04ac0b10ec2025400f4133919204cc51c4333866615ea19dca5b14722a044fb8beb13810b965fa8a82812b02543e980b0826704cc54041fb944e26d44e88a29166627aa0fac12d0112003c045873d05ca225206cc04113cd027652a8a651402279c18289ac812b02c43b080d9003f007c04a83dd013a273a06cc0b10b162e7c06c4105863a05fc082413b82760f0a06cc0b10b16149c2d381990a560db43a8840b016216d420d877d0ef20d541a8884b0d5e11dc4608941018e03642af8c530af60cc419981f5087614dc2e28ab70a6a2b0428a84cb159e231420341f5863e1dbc08781fb03ea0cec01940d98b8a2c345af853515821c3c06c8a268a6f2b5c50e4535947e1e6c50d452b9522290c54d864d170d102e205877c8a4f0a9c058442d82fe157c2fa40878516021a153c58b054e10b45cf8355109611f456e85f70be232142af81808a172d64327450985aa1fba13cc27903b7076c10242c7941a0b1c51140b18e9e02c2283cb0b0671136639d873104ba0a120dfc1bf07bd134e2698a310a562662269c5270a6a266a244c2c118c630fa22ac4d9053d10fe50e843913a910ee32a8a8d1386199c51d42d185a20b644d7443985a218da1eaca8d13c6271c1728a9284e312041ff4199974610b2058c74b04e20ec4058843e8307344435d40b184e20ec413883dd0e9602c207fc38301e718945cf40b189a612241388761008616141a78b9f191e0dec11e88bd016229dc52488ed12e629d453d893f16ba211418d8455146e0f0c1c08c21030502c6058894914a102c6138876100862e7c2c2837b047a22f42bf8c8f09a6122426585130162279c5448a0103320a2c07982cf06360c744e583d5135903ce5cf858506f608f445e834f046e233c12083bb07860e041bf80ef01e6225c2b08c210ede2be44c2843b087102c62d580ff063a1e644f189fd016226a207fc34f156e0eec1e183670702060c3cc8a8d15261dc447e89431306278c2d5850701fe0a2c6108b45138d141e3cc89fc89a7166c138416f8516132c1a3885110b22ddc3f5816e8913100c138444f89961422217c6cd1739102e0aa884a84e309c4449437785160dc4168883684e31d8402182138f8a164c2ca884b08ba1dea0f1c24b053904162af88a0813b025420181050b6e279c3b989d513ae277c4ab88cd012a17644ee83b113c632c442289d30b36156c26387511365025604a89cf140604142db8a19193609c204ac095085e025408285b7013a289c5488c9b01b31e6c546409d812a04142db85a7013a326c2c587b1156e2c8406c85c50ea22b0426587e30f0e22cc21e87e30f0e22d43ee82930f3627aa06ccb21156e2a2454d8643170e1d440f18c210911027608285b7143a295464d8ad6812b274408285b713ce0dac3b989d713be169c04e858b0ac6134c3bc82a7012a278c4f086af0c061e1c09b88b310fa2b14226857a813b274408285b713ce27544ef89dd0b161de415386af181e090c032813d012a1c3c4e984d10f36278a04ac9e70f660bec6584043813a0ddc0218a9d042629f2021c377013a2a7c02189e514c6285c2018c15151e2a1c2fe8a53099629f44a3898712020a4c1d88b9b0b36161454c8aa106f62a5435782250eea1b7404a882f0b5a036430843df840e080c12c81e486ef027402189e519362f2a04ec043013a0ddc1eec4030b36328a1cfc56113450dde4ed83b113c61d2c3cc89e6813b010c04e8892864f268c4fb81a195562eec1ee409d8e96326c5ee409b8526301455540438342007c5298a8f142e010c04d86750b6e2a743b9828d14c6132c5478947130e169c4be8bdb0fb221c4459887f10c60fec54383b115322a84370890f0dda1e1c2058377107602740148a94813b0a5c3b6844e8137007c0d080430b6e285c5298a6309962a3c2d3809b0bfa181454384d31529026e54e8a2d06d61dcc4be88b30f0e1e6c372858b15320bec54a4043803e2a3c02185fd0136100c543409b803e2a3c0218605152a17f454381a1193e026c1cf4043803e)) (q (ReplayFast.packedGroup 6 0x1a20eccc310086041a0d9c367066a065662187e310f1052e49b8a56820f076c523410193ea1e744f540fd93a6286c4f68371087103ee3b88a6c81cf2c1c03240df8d6e16c205dc77d0d9223aa04bc4d3146e14bc4d0405b8ef61de41a988ea80ab01943018b9c806b02ec02a8065006a0c64022867903b20aa42e380b500b6104c1f6844480ab00d433c80de806b015401a83190d4a040c1ad8319055600de0fc83c2806b0d6c05d80550a96155c2b080350632011401b827d04ee01942e380b50206025c02d80fd020e07cc073875f070e0b32073c38d077900de1ad8319008a081401b82f91186039a01bc0bb078e06cc03281af06320114102835b00aa02d408180370b9203ec07ec3ed001e103c2e540fb83e603ec0f240bb806a0c6405d8179183d03ee1c3844081cf0c6402281950409037e0d9827d078d03762e780430ba9015602a8035008a0c6408780b5017e0bf404b805b0b1205cc207800f029609dc208841301ba0e2c03e81f50ebd037601a8589008a0c6408780b5017e0bf404b805b02e6103c007827706b6040202ac045063200d408780b5017e0bf404b805b06b622bc02a8065036610a413e8ae1078e19e40f28263020101561f6844708861a2c25984c908f61dfa01ac319008a03f406e80550d0a1a3400380df0746038417e835b012e00d420886a5055603ec0d981f900ca0ee41f680e70596110a091c4830b49039e06f80e501c2037402a868d000e03f417e812301ce0c640228755069609dc13181fd085206bc032803507da114420883d68697174c1cd841506960ce410b821b00ca00d41f68c4085fb0c6405d817918650b2e58983d708e2125422f42c995322a3c5668a9481bf0c6402a82c901be0f7c1f380bb01f60d6c17e81f905960ee21f3c2f905910f7e07e80bf09e2177c23f8962859303f418c80450592228407d86a4800f010c00342c9863205cc0b1835b07790aa623d847d04070d6c3bf41db8996295a04bc1af06b62aca02ac0dd01fa0c64022809700ee0394071817317e201540ed80150861076e07e8319012e05cc61980dd01c601140b183df05520ef204bc5c701ba03f418c8045017e02d405d80fb03ae025c1018447081e10442e980ef04ee076a0ebc015035e208c0ea800d03ae10541f34203812e0fb41ab806504fa0b2206ec0fd0632011433c85e101ba174c20b8203016a1d6c3ac80ee81bb19e418c804503b203f406e816302e601bc619841301761124223847906ae24cc03245e183ba09dc10245cb8966111207ec0fd0b8d0b262e4820507720b240f245c980f201d413b820500fa0ee2101c319008a30cc224844702f211e41ab895b00c9075e01a80ef035e075c10145c786321a922d5c38b07810576340855502b903de5218a2f135a28044e5874d0e9e2a446468a650e8603da2c3c28504ae096c19a426d8ef61de42ce83f480af06a402b826d014e02bc56145418d1a33ca21ec33114e5100e0a08602872335dc14f435996762cd21a6c58b0a810a8e50f851714390a4652a88a7151109d632c8a52846327ac5128997052619d2117c6c104621cca109c23d04860efa0dcc1b90c45055e007863282ab265404389ce825715742f840438fc21d2c02140cd89960b5c484889d11362db45948b7716ca08bc2f08c510b5216b4373404387221d543ab874b019a0ec406684030ea62adc1098157008604ac550861f0cfe05543ba88db059e1d9444e86110f3e10f20aac67f0c3e1dd436a8ab702aa1e7c54289e3087a0a44546415593b60b5c1a640cd82ae04ac1098ccd193605543a98043019a2a9468787c1156e0d343d18a1d1452289c2e38a2482ab333464d81570256084c2d385c90b961a44380875300860a8c0aa86cb06b21de4262827506f50a8e2c38aa50f822adc1a682a30f462e9c63985ab1452171e26588150c4a226a151c587154a1f043308ab7069a1e8c50e892111b228a44b08a27054627aa1a6ca77149229e453a89db0b8e226c40a4213869a055c198821319991a461918913120503165db80c48ceb287c5148ae30bfe34ca282c7f10a0910fe21f89ee858f0b1c53b41e396522ddc0f184dc8cb71b8c32d4195878e06540f2466d93e20b5c4eb466393fa0b5c4f146118c2229221a6c383069e1dec1a6837b173d16a620685a88c2329dc30286108cb7073c3a24191806200b40c8892c8b5316a466c461194b228344fa84cb1109171e52c8a0d14ea132c30845ab8b8e27da293c2b7153216ac54242b792760adc4e4447788ee2a64542865d147d11de29384771481196652083e9150d19565248ab514e918de5738b828a4f195c29345ad8b5a1f3a06dc02d01b5189650184ff13a115be2b789d6887727dc4e6843b136118462ff84fe8a6f1df429b87788c1729145288a311a8a2932303ca77149228dc48e8a5889170a7c4d74101877e04041dd43078916263213cc307008a09e2041c9570106254a2dbc0f9141d16ae32f89c68b371bbc55289e48b1b2e5444589908b130c646224535808e11120abc1570a6a168c2db85350e96163c17d8ccc8a6b14d40ab4585809208022b5c04b021514d624e8534840f09fc10382410e69158e5458a5f147a2fac4e2453592ea163c29a856b0ef21df44398537982e343229ac58f0e9616dc5cf8ccc8a5718a43be45278cc628e223bc659150d) (ReplayFast.packedGroup 6 0xfb6145889f0f6e2b7a1f3c2931a66311a1efc16700150f5e05e814509dd0e6642585a10f890cd6346833513ce0e6452a855515a10e6626a843c866b1a3418a80c50e9e2864532874d18421d443b78a91135a280428885550ab6076404585411892316454485fd0135057e19c833502be0e621eacb2907aa20b43578bd903c50f565b68b2910210d1e4ed8a59134234fc56a834686371d2c1988a7306620c6c1e9ca21079f1e74533431b86620c6c1a78c23090623ec2d28383027e0f0c1418a73078f299c3cc8a6e878b274c48e89d68727022c5354377851614221b8ca91145e28044e58bef14310d5e4dc8a4b149a17f432486148437086c19c425f871a0e2c005421d935214c452841bd91d617ea0dbc241037902de10e825f00e70e04005400980e606dc05b8009068906de1ad830d0506117459f813f1131039e03285a504fa22da05bc30d016e06dc46d40b786b6315a039c35b061a01cc35282ab016e06dc1a2845d11b501ce1ad830d055a01cc2c08b9a80e701cc2418b9a81831e4c53740718dbe2a62037c06f00e101ce18680c106ae039a038c07300e2002a1b7c48109e5002603083f500110d861ad80fc804f02b429781a905a60a2c3f78b27004d0cae0ec8a6505122b5446a42e78dfa1bec005425584aa1bac3ea41b187ca0ef2067c77314ca010c52b4041819e2ea40d88041133d06c6625810717521d24417880f10a20f7419f8217133d010647f8041072d033e6258107175227dc4f789eb132627a417380ad067e0a7c020880519fa324200dcc4b020e1e0c0ca8ba90ec2147c62481b1019e06b43a6810119d6006c195892112c2289c51185fd09ed0cae3c188ff15e10c9e0218a6e8647010c53842ff85fe0c440d8431f94120a4c4f8400f8aba011400740e1817e154c67f40bb88220382017cc0115d202ea016c02d005e13a448c42fd86322d2a139c6c302d31de4310847f0575010626a802902d21d34020808b144105a601480fd067a005c5d48217101a2cdc3a684d5011605a451a42179762021c4f5416987d202b4033857f05f61de435789f314de29ac0438b270a99010607e833d002e2ea45d88805157a03c426a82990052156c3a6808b00820bec35e8687098623ac5a1827f0e7501062ad874d05ce005c01481690d1a1dbc627804082d303c45d482990e961d3c0ca8be905d62b8c09640fd8efa167c30040a9944233b44de404181fa0b3c00b80290ea21d343a5874f032a085c045810702d20a640208ba9189602a42ce859f11d618041a282350d561aa424f845b0db60f143ec87dd105e201445a8813162e1e1c560812d0b5e25bc510837714d502a600b80fd0e9a085c04581690082312c3a88ba905321d3c08380290e9606543b5877d0ef2090c1b2813d0d8617d42d387dd105e22d44098787158204b460480a90f3626a418f8578842f1dac00b80290b3217b467f8c5d0efa1de405e8d0c82d31d3404581690f6227620b4c74d0116167c475860106c2276207ec2fb01fa162c2cc81278e9e041a07ec989002e0f3c35e82fb0b3a167c2c5877b11d608ec11a836f0dea1bdc00586f10e9608fc2cc8989059e005c01487510e9e1da406c86ab032a0e4c39d85711896116c26185e30bde20bc0098813024e05a406580fd091210fc4fb89f9084a27c20ebc7a70fba17f42db41b194b628941938a0e824b120427640ed80ee049407641a180f20e62090c3510672048402f8063046e16945cc40eb99c22a42062c3510efa03ac06280f58b1e0cc2075c3510ef61df424180f5002201643008065185a0264247405980be050c02c40c586a21dec3be848301ea03ac11b82c300ca03140a1819700b1055e1a888a910dd03d61a8877b0efa2c4430186d702722edc0d8812080d30c4450d8997143a14bc18a89b5007a0bfc4f582cf07aa287c42a885901aa1fe43f580f5013e055c1a88149033606845158b8b00d1068650d866703da072c3a68a2682af0f5442c881b132e27ac50f80d5143a132c5018c630e960bf2074ca051466266451881a113d902ee17081cb01d102263618cd48017002c1b840178176016a005c00b03ae0c8a007c4c30d161122006c3711766002c19187930762055a005c00f001a002c10b80170e9a09cc44b87990f36240c0448857069a022a05dc32b01750ee614688d086e309cc44b421786e2085a1d1c1cb05a60a2c06a83ff177613a21b8c49d17650d4e2cc82fa84e7010c5d942178e9a022c5d940e591ce1664121877880670034005800f0066005c19185110f261e7c3d08897120602243aa890b0a2e1494458872311ce16640bf83e500732604276403386461444019875906a500ce10b83230066003c006800b0a7e14cc48182730a22232c287403386461444006800f001600e40198449098624ac3aa80e486a70034007800b007200cc139892b098619c42244217800e2eca0a7c05f042e053a0ebc7930f2e055c04483b11765039648188970f2a0c8a070c54b008a0c4c07280e103ae00e21a5c8b50f0d0bf65008a6514aa26b45178a19034314640d04181912201dc60585f10bf204fc0c042cd8ab6131a165c693028a189c23f83d3158e0192154c04304c71d5c4f941f992de010c4c541f59402010c4f941f389020f920edc04314cd025e5248655012e1372034c7c506a21dec22e8bb70272))) (q (q (ReplayFast.packedGroup 6 0x17fc0c140e983522cc44cf40c591be29b200dc00308ba050c36982c306f6055c23686930afe1b44357874b0e9a1d443a78c49020e006c0628059062e0ab40108069002a011c3b583fd0bb5031600d87390db6000c36982c306f61d3c0ab86bd08da1d2c3a8874d08ba050c09f81390d2615fc36886af01d603b43a781070e9a2adc3a8874b0266031438b826704c2141c1df81b31642198407481de81d7041c6248157156e15fc18d8077164219845a487dd0fbe066445a87f10f0e2f9c1ba81ba8037000c36982c306f61d3c08381570d7a11b43a58c490e9a2adc3a8845d028604fc09c86930afe1b44357801b02062d24262807900d2031418d8199164219845da82210fba0efc0d988b5016103163a781070e9a2adc3a8874b026603141e181a110522c8433080eb03bd03163a6874f020e1d2c6248ab70ea20364062831d034220a4590866101d70654074cc55016103163a580d9059e1d3c3a8874d06420b941df8367176a0ce41048393012b1dc437287870c3a0252034cb49018a0c5c1568021058a0bfc03480eb174a03a2081c0030da60b0c1bd874f020e055c35e846d0e9631243a68ab70ea211740a181390d2615fc35784b900ee03b402c8317055a0054023876b083a111a076c74f020e1d2c62487510e9a026c19b833906ce082407683ff13cd03b607d874d156e1d443a580b1116a22cc43387dd10fa09a405b80ed0516227c4d840ed93c21ecc34f40b78e9a277c1458cda81631d2c3a78c490e9a1e1c53686e514d5026e55b8b210cc21f743ef87d90e9222d459b87f1100a206c04d8825032a102c1b882c70f0e1e74362409b9642147c57f83dd09562ffc195809186ea2dd203bc57f0636308419a8b210a3e008433087dd0fbe22d459b87f115fe0f74255837516ea2ffa010c3150559006e3a7810708da1d2c624874d156e1d440a1813f02721a4c2bf83d904e22d5c21984b9086e004c00a876f00b2036403b802106360ed400d89d880ef0efc41280b70a3e0ce43308b210292331404d4021956e0c8408680cb01de058c4148661032a2c8409a87df0fb222d43f888050f0e19dc372840a8007055c3bc877b067a05143a5874d0ea21d3c010800308fe01941f2884b046a08fc11d8661032a1cec39984990db601dc24e84e70b3213ac624822301621dbc4a786ab059e036421b8b210e2e1e1c1008075116a0c840c288090f4e09140b480cb091101de23f8349003e130c2d240218e9e1d443a6874b0ef21dec0a2857f02ae0244031846315ba30642ce85930b4211ec083873104ba008458280c509b20c543b78511033203b41d0818700ee040c38b808f055d066650c8335151229545488a0118b20a4c65340ed8ea21d2c3bc874f0b261d3453580c50ef2164c625859d18922c140ca86db0f0e22d42d0810702ae03b418f8cd714b503b64298847062a031458287790b42164c083859d18922b743bd81450afe140c28080cb0802314c076809f105a06b2076c25d055e023c0d781f70e2e01bc08580ec80431cc436d874f020e1d2c62487510e9a0cf42bf81570332308c1d98283076e1dbc288809d1896008204ec9cb15122954548809d0c9217f44128cc0804314443a886610e9e1d3401089df149a297466d8a8112f624f44e18a1105a6325c1ba81e30f8d00863a8802113ba270450789f705a6072c1ba87a9188d008628887510cc21d3c2fe87df0fb220bc59b87f1100a22cc3c3878d198a137c0c8802107c6027c0f289d7137625ac50489f105a6321c65b8bcc83cb14443a78cd90a06100406581d7104a14d20ebc56b0ac906660a284d906360d92048c74f0ea21d343a587790ef6051419e815700ca0fd41f2884b046a08fc11d86610e761ccc24c86db012216642c585eb0986041c3b782cf01b2312c058810114d229ac2fe8749105e206c438878b15522fa209ac6611012075c205410183321612058c13503ca1c5c00a8bec81231ccc36d87510cc21d2c0ca874f0e9a055c4a780b10b4a31242aa876f09e20b3c06c809f18961e1c45a88090f4e09646108101053e26444e8809113ad0966330840b02d22b7c2454169939a27dc48d89b081631d3424e80b082af1b2c33d81688137281c52289ef15da026a0a4c99b134e26943028cc4826b099412c873281330d440a48339013204d40ab44b393a605ac4ea442f8cfa10ba247c23d11d509ee13d85aa88bf3134247845e893f131c475424f82fe24bc127448f935e0bbc4c782f302fe3134167875713961e4c4e3848f093e002c25d84c711d612cc2fb44c786ba21a2259c5b51379125e3c083a9092d127e0bf8387036216743688778891f09ec4bc445f937e1e543ab89ca840705fc187835b078607ac140845d11d6080a21ec17f0aba17ea091c77d02461dea16fc35b0ad210f430042cb81aa0b7c3f48aaa81130224165445b84da10fc1b1860282770d6c22e872b02760ab2228c6bd160911163bc8c6f0ef511064758778887f1dec3be86d711d506e636b81b8885317042144317862e23ba143c3bd0786096c143443d86222caa165c6c316221de40a28065047e0b2c66f40898d8e1de456e847f011110c634080548853170c00544178a0a1f7a207c6f50dee002a0e2c6490f960714638432b8656279a0d0c07703410ffe5448a911402272c1f6c2d307d90f863d583e10f59) (ReplayFast.packedGroup 6 0xc32086890cde1a1c020805105161d2c00d8083169215fc04b808101da316404a8c3b088a0cf423d809d028a0dd404d82d3136e26ec35689c2813730ec19e828b00061a1c344804b0cde1afc16084af192e032c04f86cf063a042c1db8173081e1cda04bc6af0d7a03b4062809583be0dd4049c1030289020e02080030d0e19bc34481570fa62e7c611857f0d5e1af43958543059e0c7404b408180a2006c00186870cde1a24409881916da2ca43f880810fa62e7c6118b4908ea15fc357805709ba227c1f48a3a81030144001881316da2d8c40c87f1102e13ec5bb8b290cde1d2c145801b00821a1c344864102ae01a4014856918762d2423a86070afe0cf403f81bb00ae32dc0c8858318a2137404e897d05a60f345e64069956e03144174057936e26ec5de89c280a3055c0208a6880371d3c00d4023902e2b9c3fc881316da17f40e5811703522abc2118cc6803701040018687146a01040ab8a6900360044001866f0d12008c50489d7143e27c44dd871b14b9008e001866f008229ac02089f302ae000c34480410036004401184090bfa045c4de402390e22ddc4ec80a91415006e001866f00821a1c344864102ae041c03487d3003629145258a31137229344f784750396102431b8854803701a43e2857f00061a1c3e98b4906520104083801b01e219bc344864102ae1c6402b892511ba28e44e98a33136e259450d89ed147628dc14582d30396008c2fe83eb0102202c402880d15ca1fe457387d9166e227c0d387450d36160c028408187d606a40f4822b05420f5405387f70389015e03487c50afe000c34387d3169219bc344864102ae015c478893912ee277413489c114b627dc5128a81042a0b4c204885110aa21642278b2916ee13ec573881b015e23dc0f484670675015e03487c50afe000c34387d316920ca402081070cde1a2432083e912d2210c424884d16ca2b9427d880f03222f9c03f8057177a0f1401189ba80af000c5b183e9008219bc344864113be289c4e1828b18fe07a416886af00ae118c22240698082041c001866f0d0e1a240ab866100d202045038a09140a01dc5084081948e28d408380690cc229ac2fe80770ade287a03bc5150bfa10243dd88070afe0bec06240699496283c52d8a391502145407c8bbb17790106001866f093a022a00dc0030d121a1c0ab801b0e9603dc01083d3004f11cc2cc8b8919fd008601389f280371d9c0014011873211ca001c01b00061174008877d027a165c1af88d70f8a1af435781570e961d343a8874f16420654010849d09de15542a884f30ab204cc07b83d911c202c2010c7510cc21d3455b874b032a2c843a7801f016e041c3ee8749105e1f5c45a880f103621c4572840b06e202c426881330f160cec30a84251939006e001845d00221df409e859706be235c3e286d30d7a055c3a886610e961d343a78b21032a2adc034801f020e1f7445a801b066a1344058401b80061af400887c50e962c8446b87510cc2055c369877d0b2e01a43a68ab70e9e007c08387dd116a11741af8195003634040588a728037000c35e80110f8a1d2c59088d70ea219840ab86d30efa165c034874d156e1d3c00f81070e92206c40787dd116a11741af8195027a0cf4094815b00420bac24d80b10036144465685f513ae287c2d380408037041c330801b13b2028c10b899680d31d34277855509e61dac2ac8049049200540df402d85ce18bc005401b9642065400d86610d5e2c5c0ad802100d21f743a487df0fae207c40d87f115ca0cb4175849b032200b40cd818d044e01dc4e68217132501de3ee881f065a0cbc3a4881b1056079c35783e705822f0c0e0814d01260404135872d074a17dc04085a718e21f9469482550fea074a034c16902b617fc51489a71762293a016c619079631e2010c9e902aa281a00dc231140500463a5801b000611740a186d305860dec35e846d0d261d3c00882830ea20c6c0ca80c51892041c2bf81570e9a008455b866100ee1f745a488b501620662008c15700061af4369846d06f61d3c62482c3020e006c396872108ba050c09f81390d2615fc36886af0e9a1d4400882ad10020c443b5828500f222440344011956e3124083857f012a03a43b78011059e031404d882f0fae1f7c5a48afd02662cbc3fb881310a22b9459b802d1a5218540418bf308e903a605b8c4914e62adc08380fb105e21c407489dd13c226bc4ef89cd0c923002074c82f10a214440748a75149608540c1839e81d31f5c57280e9193a0d5a074c7df166e1f5c57285111a7e33141f480e9113e339a074c98f0ac226da05bca6513ae29144dd8a5b14ba27c46128a5e80232adc2e68c49020e15fc41485870a0e0ce41d68381043e1dbc0058011002a1444077846103ae129c2b0840101d203ec4038148812b198413483290b0e141c19b833906ce0eb41c08209043e1dbc00880b701de075c2b080e9012a23e44bf89fb13c229e452f89a702de293a0b4ccb313b905264eb8a4514b226741cb8182828b27543c68a4d14960fb44dc410d93f2284c4fa4103956e1f945978cc507d20782074c9e713962a2454888c70511025e0fd80fb02662adc3ef8b37012e29a43eb8ae50c2a03a464e40ed942228145d28a0681d7286414689e6804f291c4ec8a69133e28d401389bc81d3276407489c5131e)) (q (ReplayFast.packedGroup 6 0x41c0d340598006025c0ae86c3011601ac025c1070f3604b40258a26808f01d425e855b008e1f6c5a140478d26011c03a84b70ab61d345a1874f0212111c20e843f002a1a4c02c81b70562166442d410982121a4c00a83f107de01640db885b056104260d7845b16ad01d62ad81810e9a156c3b780750be217ec16d81ba80eb1d2c2ad876f196a1d3c0018097061606fc167869311d6162c2cc859f0c0210fc11b81070366069c0af807900ea06d42eb81090bf1069e55b806b0266069c1f389bd039629aa0dfc55b0ede06fc0e085f10bf20b6c225844907a2166415d8b56838306fc2ad876f0382011c40081090bf60c243a68003012e169c2ad876f0e961d3c02d858b0b3203646258107057604d609a879b181107062ad81ba837f156c3b781bf0896011c084859d0bf506fe030855b0ede11fc4c085f111c604240ddcc0b036b156c3a6874f112104d60ca813506950606023874d0e9e060209dc59902762d342958536835f16645a688e704da12041fa41ad8e9a17120d3c9fb087627aa0d0c08314e5026e3a685c50136068c02181a08347245c54841a194d61b74536409b8b8a026a0ccc7710dbe0a5a0c8c35b01520aaa0c6c4090a462efa0c3c409143506165748ade82df019424385f108f213b2087c1a9137902ee5268a4f1462193430540b5933e02b452340338822105402285110176043c08880b502ea06bc0ea803282d30a0c261887682cb16ec2df800a82b70e141c3800a82af10a43c840f785260b8405b40df84fe21da027cbd501be06ac30d40078cf2001a01fc04f08de11a407b8c7f007d05561818840829319cc447414582fe0bf209dc5990aa213b43be81f30ef104ce0418a0a8253068c07d8d24824f05fc18183c082031a2c5dc40c58202031207cc0f91405047e37982fb0b3e23ac55680fc822f05041a2410d8e8202bc1c8410b8506130c3458b6f0e761b4c22e846d001b03440be84a516a20efc133800c820b2e3c36583e519021e040da88ea82070c644af410180862c8207dc73f0e861d1c26d40f9873a22b43cd8003142903de65286150c26068c1f040cd8a2e033204ec003013903d63ba87f2805f194c01740f18a2616a2077c643041503b6321865a803f010c00f40e98ec20d62059c0430e0501be059806e816b02d403740c7823e01ba009c013018d035e0be8cf081530f0c05483bc819705fc2ae85f28187032c06189e281970a341458a1513fa02e61be834f173e02e43bd40c3819627f417c835b0185033e1ad8b9b0ef6050c22b8241090611b416185a481970a4c1458a1513c60d3c35280c397361dec31682aa8173120c1de83bb027e08f403240b78cbe21d2004c35b00121dea058cb9b09061dea054c25b0579022603582190111028e05e859109dd027616f88da81370c9c54d4097810629ba04ac28b035207c2049cce3109e1254022839481070cc403fc07f0ba101ae035804300fe2c82040ca290ee228ba03fc0f50662101c3be855910960db4061406b8e96015e07d8a7280a326bc3da89e08097274414589b50f6a28a2020c7090e16002a01ec9e309662772011c7bf137900864d38bfd1349006e52889b9149e29343da89ee80071d4402080030d0e28d4010803d00061a240ab86870096006c3a780b90cde0104320874b004500860108041080a291a00dc081003500f60108041148d006e010804100360044523401b8082000c3378a6b008227cc00180410d1226f40018687008228d43a780510bfa198400d899100d6275a00dc0030e9e01442fe86610036010432081a905a6267c0e5803d00d607b450480cf0ff61d22028c0030d0e19bc344815713ba270451c8a8113ee268c3a783a314b5008602080030d0e1a240ab84d50ea2020401080510ea201fc00186870d12012c3a7817f063a04142af8967093e0594127405181021d2c001866f0ea201fc26a801b00821a1c344815700a2024c3a7831d18922d240418c230ef61de4330833d0afe02740868c4b00ae277c64989d28127055c00186890d0e020426a875100820082040c00300fe0c4404040918b3a0f92041c6d10e560f942a483c2810304ec582407f8e9601040018687146a010403f8a73144226241e7407f8ea20104001866f0d1219040ab802394d226f44f98a6b14e628844ec828b03960b640118d6a8037010409387510022010400186870d12012c337864102ae101404085590e9e01fc05c801b14d228d44de89d913e629ac27e82d30835020620280110082000c343866f0d1219040ab80770e9e01fe50f8a5b146627c44dd8a5d14122fbc01188d313ad01de3a38743146a26f44cf89f300d629aa02bc01b080a000c337874b0516014400d80410d0e1a2432081570106015c0148ab7018a077c03487d710e222cc572885d0ac6024451d89c317a2293202bc01b05161d2c001866f0106020402880410d0e1a24320815700ee01fc2bf856900d2214402b847480ff055c001866f0d0e0104028828b0e96006c041807716920204344864100fe03b404a83ff18b215a40494077812e026c5218a6500ee2a4204dc3751415025e3c68a5480ff0a2c03f89b918ca293203fcb490516015c594860d12d2312c148405796920a2c419885100fe181c02b819105a62b7c35f82bf058223d451d8a910b5a01ec28081c70386035c3e6409582ae) (ReplayFast.packedGroup 6 0x13b2049ccbb09da14f453a404b8ec2001c0f380970a3a2a7c553851109ea0fdc53a804b0bfa17fc53b8a7900bf19c409f404b8ec2026c04b851d153e2a9c28884f507e6012c042884b08e5012e00387610136248c17680970a3a2a7c553851109ea0fdc53a83d90352197c30b886d101e0a7419e8472800f1d8404b851d124e2a7c5538511000e012c1f980650146299a025c761153e025c28e85110f4a299a003c0970a3a26fc2888aa70ec22a7c05d8cbb124e011407480070f4a017c049804b181615ca02fc05f068a1de2074c0970a3a299a05dc761012e147454f858f14cd026e3b08927154e00d454f88d31999025e3b08a9f012e10143e0409794b21e7c530408f94e228843cb875714e5021e17c89f281072cd40748bde80eb06fc3fa81d080e31b443c0406b82ce1c42028c1850c9d00fe0478626804712345624021813601c454a401f989a272463489fe802f29ac5de8a348007000c3a58083002e0f1c0d0401b8b420b0c1f286d70ef5005e041801f0e961d3c3a8874d007e041c0c0800300520fec035809b156e01d41668017010e1f5c00d805115ce025c0108bf70c82008c5354087800600fc0c08075059a1d2c00b8083026a007a028cab70e9201444078a69021e0dda03ac74d03020fec0148ab700d6000c3a78083007e041c00f80870afe23ac1ae877b0d5e090411e8afb02be2bf414587df0fae2cdc57380bb00ea29a44cf82a7015a138a03ac31d02fe22dc03a40878e9a06041fd8029156e000c04d806b0e9e020c01f8107003e1d2c0d087510efa2e7c5cd833d0266198403483750e921f94438880f0b4e291c0b8842d010d0606041874b03421d84510879b030106be0e78088827723a40f48a68826b0a2c4ec407780ee102409a83a318b618144d341358812263c4e280d50a46181420b403f800600fa092c487022f0494032403f807e154467f81af0b321de43be8117027500fe2a88cff0b3210fc2018778805700ac09a803e809f04d402740cd805604d406640db826a036a0f4c1351089079609a802b0495078e09a83f883c304d40158426839304d401581c883bf00ac6a541d7826a00ac14741d58056220a0e9c02b0f5d073e0158aca838f00ac09a8ab0837f00ac09a87d4835b04d401587d0811304d45ea407f826a2baa00fc74f0e9a022403f801e83230d4469b8122817f2f2450b4035806a010c05f4131838e073c4e1410b82622982070c7610eca0adc4e3815d150900d601a80bf076203a205fc035017e0d6c0f58122817f0c3c05f86a4806b157401a408b93e6010c3ca8a0080eb0f0c11e8286806b05fc01a830f035a0642015c02b03be248403a8935069a24c203ac1df124200ac0ea89470f3e10144a140318aa603942cc88e701c213b41eb862906c900ae0ea894700ea252c0f0892903aa251c018890d0a62074c48880751296022c49e87930f2a250c49a86730506042c49280491702246417181051272197458d802a820b0a0c33981048063074c4888075129607544a3808b127a1e4c3ca8797128624d44908283116e0f9436881be805707544a3852d005600c40eb41d380ea252c0ea894703a607863cb892083a7074c32081d5128e19a4492865f127219944a18075129610bc3ca89350d960f9426187810e760a0447541d380ea252c49481d5128e078449685170996074c3c987950f2e0bdc1768943126a248448682031229078604587591279077e03a894b03aa1e5c4a341d78cba32a2045c08b126104262cb8cfe8117022c4a3804312961e4c3cb894307622482045c62b03ae022c2a8810883af010c4a589350f32000c4a141d5810624c20e9c765169e33d2028c9e300a2277a0e2cb93146614b452241c38d16223a0c0ca6f000629c209ac181026a261a0e0c043087a167c0734181830207e20dfc4c111e506e614181b8821705a408581bb8da20f920c0c7970f2625840c0898283730c64446405b869e016c3bb877c836f19743b241b586b6152459f41b3898209ec1c68429001617dc241856c835b127c49741a786b62b6a0c0c3b112dd057e1ad8cbe82bb197c3b2413f8de21af435486a70e661cc4117825708e20a141f28c3a826b020c4b7412d84fa019207ec54f16cd03ce2a985471955037625d84990e7230dc34983c881b30a64176845f05ae27d44f581451729033e1418126810f021c4cf409d8ea629aa044c75113e501d6021893080b306844e582ed1539012e66780dd0ae5011e11f814100c9005e00b83110139005e00b804700b2005c041804b0d02068461180f3069e2e7c13980890ea21d3c36b860306ce15fc09f81ad020e31243c38287116a0c74423885315fe146c3cc83471491016600b8083034204cc02c87510e9e041c624851f00ea1e644fa89bf13420b2c52c4075938e26a44fe82cb14c1005e3408945002d0166340856100b22fdc00b405998ce011a025c681037210c41b1804b05560c4400b804680971a040dc843106c6012c18880cf0559012e22d804780062f8a00bc0030ab61d2c3b78075097a005c3a6875100b609b408482bb0af203643cd8a20802f000c023855b0ede0c2c65a82cf0e961d343a780d900b21d3c04b810901fa005c035813b00950426203808a81fb04cc3b9874f0e96025c08480fd068a1a4c0bd83d70bea041c2d3813482131d2c0ca874f0276)))) (q (q (q (ReplayFast.packedGroup 6 0x22040778be5158a064c232883d1072200c41f826f0e3a1084256408d81fe0312033c0290e25015e03180558272003600c80550e3e1c84368845d07ca167c0064055800629c404c89d900ae28d40b489bd05da130c033896d0f0210f419e834f06be267c2028a0b148e0a342988cdd16ee22743b2815d0c8201545344067800629c404c89d900ae28d40b489bd05da130c00c857f0b3223ac523835d05021cec320867d0ce229a453580670eca14c428b899f14ae05fc39280a5077d019e2fe809913b206a40018a7105da006436d889d114603ec57381890f7e267c0aa89f280af02644ec800314e20fec534865d011a29ac2fe80cf00ae26f40d480670b32291c5798aef12b9019e04c89d907f629a402b89bd03520234001841f0d2a033c538865d0f02255419e834f0982282c39d83cb076e2ddc689889d1b21015e1fd80cf14d2023453585fd000629c432e80190db602644ec80670f020cf41a78a0b00ae0a340a2899f0a7222744518b7715ce0a7c592809f016a028452b405787f629a40468a6b00ce1e041a789550506006413380d100ae02bc1d381b302ce0e6a033c09913b2000c538857f0b32019c523899f07d20ae202bc01904ce0fec0678a69013227640bb83ab081e002c3c08a6d0dfe015c06440d187f6033c5348019013227643ab815b06fa29cc37a84a5189629b40648781075602ba067c09913b2000c53882d705da0bbc4f989bd133e033c0bf806702b6125c057408d803202644ec800314e20b9c04682d705da0bbc4f989bd133e0e1c067408d80321bc453682e702ee1be402b83fb000629c4534865d01322764064878112aa0cf41a784c11a26282c4798511137a1d940d4808c8193000c538865d11d215fc2cc88eb148e089429683e90eca22745b68b2902521db40e440af985e2552052c26702c9018e3a98a7280b705fc4cf401980320fec53440198032016c537806301a202bc05285e90e5a0efa057c0d100b629bc00c800314e202644ec80af0f021abc35e845d14da05f42ff83bd077e17ec16782830a2226f40ae865f03520322068c05b14de000c538809913b20cf41a783e51416167426086d10e621cdc3208283076e26f42fd82ed035214443e1406380c60f942ce84c10da217dc1db873680c7018c052845d0e5a30a2052c4c110c225543978cfa80c702bc3c080d108b9016e00c805b005229b400c809913b2000c5388a0b0f2629cc3ab83fb0eaa1e440ab875313e629a42d38a6b156e029403189bd0a16342a031c2770632018a052ca5713e6000c538899f02961494052863d146a041c47380fd07c9018e2d3875514ae02644ec80a307760f040308063067a05fc2f38441133e04941828a4681832db46858a6881470f940d883bb02fa04b2028c79314e500660018a710132276400c82d705da0bbc4f989bd133e0e240ad8a7300a20302033c5990b3e23ac2ce835d01cd014614184bb0e6e06ec0514019803229cc0af8367000629c4028806714de1cdc39c80af0d7a1b2c368845d0c8229b402b8a6907ca05f406885fb0b4e144409a8765137a226c3398b2316ea29aa033c019027e29ca028c01914e60d9c0018a7100a2056c4f9806707ca13040604067827e29bc2028a4701322764145800314e2130c51a80e30a5a21843c086410afe1d9444e889b16da2ca455e813b14d62b7c4de80a300cd04ee0018a710a5a19ac3398a69137a06a4129407386fe01ca028c00314e212ec060401982be0d9c04c89d90bb20e241c1838d071610a44f98ba900160fec0148a690eaa1d4c5368a5714d605ac53786b100a21b744de8019096e12d451a83e50276239c52340198ea629ac3aa8a5707f629a41c489f306ce02644ec81710b3223ac2ce8a470e1e00641ae8a350382267a0b8c38b085217dc1d5877c82d712ec5aa8739015e1ca43be415f87521df4247877a827304fc5374135800629c404c89d90352197c05787810bf61abc35e851114da05742ff80c882431d5452b4099800629c41b0835b14da0fec5348135034e04e432b8b9b11ce2c142bf88eb148e08dc0908099141603140af8a3502d60fa44358ae5166e228c2728765013e0aca0afca470242000c538865713e600d44cf81a505c60c343b289bd114603dc57381070c9e1d64535413f80061e4c5384139931229ba09acb9b160a09044754123897a10f2090c00314e214b42988a35006a267a08bc75514e50446088804314ce0fec510411194fe0fec517410f8df230aa008c8d300221982082c351024606445db8139032e0482074c323193d019e141899f05de02d452384c3146a14b425d84c107ca038c4aa857f0bde0efc0ad89f301d20a2c033889c81d30bbc3b285390cba29ac0828a6880cf28d45238b2916ee019c3f78a6903362eba071c52d0d5e1af43658a6d14d219742ff88bb0ec902f61c5838d00160ea4349856c81770c6461c40af914a23aa051c283116d026e0ba80e3022100f601e89e0812f074c3ff40938ffa071a042c0a7015e06ba02fc5990282090c08b404b94361e5c5214007812e1474003876103b6020a003c0bb0136025c28e80070f8a0212003c0070ec2026c49180970a3a2a9c54f8927009602f41838a7503521d8c04f82ed03ce1444150880b15ca028c53c805f012629da051c0070ec2026c49181a9153e14442ff861707b2) (ReplayFast.packedGroup 6 0x601880db1062000458080750c7504b65178ae7033e0bec514412789962874013c553004d0136200875d001e061c50f402b809a00aa003c57b000d04962b98006824315dc003411f8b2a001a08dc11b000d047608e80068233164c00341178b72001a088c5b5000d04262d98006820f162c003410588b2001a07bc453000d00ae235802a80670c4c01940d79682018a042c77501ed018603080d6803b007404240d985d20362025c04b00bd040610e806281ff19b402d40fd854601da07dc60900bd03ce21a804081e312c402b40ed96d60032074cc110019039e22f808681cb00644a840e38eb6033206fc575000d034600c809c81371d5c04e868b04f2011404d84c3039a002c25184a10e62081c23685f08007000c56940cf800603a2066c0030b35007e001801e8193000c29340bf800602fa063c00301e503060018ca0816b000c6684033800600ca059c00308ed02c600182c88153000c13a40a580062f6a050c0030af902760018c9e8107000c041409980062c7a049c00317a5023e00188be811b000c67740878006272203fc00314f901de0018a2c80d3000c54a4067800627fa031c0031531017e0018a4080b7000c53140578006294a02ac00313c9014600189aa8093000c547404380061a3a020c003150d00fe0018aa0806f00dc05440238126084200dc00d0033010c0034017818e001a008c133142d00360d08a9c800f000c538800d14ce00440038a6b001a299c0018a710f2a018a003c00314e20034533800701fe008a003c0070032291a003c00d14ce000c53880170a66006c534800713b2014400d8a69002e0fa444d8b65113a2ca40068a67000629c4299804914ae25a42ee891c802f000c538800d14ce1e7c0018a71000e2764505828d003629a40068a67002e291c2948049008229cc52b803f14da28d431588e914de0aa435e86f305ae033448481c306e604c41bc4017807e005c536403f807e00662028018807f1a6400d8a69000629c400389d914160a34315800d14ce291c294803f00d22274028c7951212098c539403f8092041a00dc00713b2282c146800314e2003453388e90036291c29487950f3e29cc53789590d961d542bf877b14ae041c1f28add08fe11ec01f8a6d018a18143ef882f198a060c59b87f110e2227465b80f100aa28d4028867d0eca1c9c17689bc80ab19445b0840905e224741ed86e90c72054403f80da80a3000c53886410c96194c53789bd0d960a0c3bd84bf07c9006e00d8958800f001c536800d14ce000c538879f08a229ba003c00700aa29a2003c00314e2003402480070d32299c3cf8a6f06b62e6c02888d3036a02c42d28a0b018a041c4de814301ee021a02ac00d14ce000c538879f171a29ba028cb9f080a0412024c00d14ce000c5388795022d01060018a71001a1e5453340238f2a29ca00cc00d14ce000c2b34017801a299c0018a710f46168c51040118f462882006c00314e2003451087a100060034008808f13e500465378055000629c40068a2105ba29bc00888e90f2e29cc3a98a6b0fa6282c08f8a6d018a181400b80190a2e048200cc75314d6000c538800d14420b743b28909003219445348a350d96130c06f8440802f0da419f828b113a226c5bb881d157a08ac3188bc1053e017419780a7029a046441787ed099a074a008c00d1442000c5388041148e008c53988e701ca062c2cc800300a2276402f8a35002e00343e287570ea60564008835308ba1d54394810913e629ac062813d14ae154c2fb8049064a01dc396854480a3291c0068a21000629c43d088d314dd00c60d6819d03c1005e0068a21000629c4028805714ae0034510800314e2019c4f982dd00b628d429080170eca194404e401791362d940018a7100ae295c02d8a350a42019c4f985a7001a1d4c5358017031a00c44cf405b80ce27cc0018a71001a288416e805b0852130c0808753137a29ac0e5808d11362af45e087d3141502360018a710852016c261875314d604044de8653001a288403389f305ba015c52b87650a2e017e02f8a4680cf0034001808e80bf239c0c5854f00be33fa02dc00314e200340208a2080af0034510800314e216f402840318062041a02ac98913b101463cb8a7280831e845374023801a2884001879714e100664de800d000629c432086690cbe194c51a8a6914d6130c3658cd304721362006c00314e2003453780510046169c0068a6f00321b6c0018a71013227642ec87830f1e16f42148a57048e0974386870b14d629b4325804100aa267c2928765113a228c44d8b6d104e103402b83bf0bca1df202bc00314e20e74088834f14d2237c68580a080ab006401184290e1a29ac3858a6d0c0a0034537800314e2192c12e878f0f061b6c04c89d9073a17640bf8127078227cc18c89bd0f7e21c408880c080830064011842904ba1e3c04c89d9000629c416782ef00b60f02011c09913b2000c538805514e6008c16b82628047015c02a8a73001a00640338041011a006402a8a73001a015c0018a7114de019c0208a6d07f629a4059809913b21d5c4f9828b14d6192c36d839d0bb2008c4388ae716da20bc4518be50eca135c2888a4716f603940b740238d620a2c0018a710c9603b45c287bf014a220401180a0814b000c53888a30fae1d9427c812081431ac43258ae51112)) (q (ReplayFast.packedGroup 6 0x1e40628989143219142ff890501d203ac4f38815113a2db45bb882f02521db41c78c8703aa0222000c0c10096041c01c80c1131200cc55b800700f203143cb8a1d144a289c4e88a030002287c07e8645051a1d942658b3880671d6c016c0c100fa03040838159005a01a40038057001a01dc06080b5006601240018079008a02fc0088771020e019c265885f009a00ec02885a7098604aa022c08500b500ce0168041016a003403480a1000e015c03b80c10c5601e4019875900b500ce05f80110ee2019c265882f0fb21d2440988051042262402a8013067e10e40368c87123e2de4196805d1992083412887ec805b0214016400f800e29540608a890102205452185110a62130c34589ad001e0114208803308960ff45ab8070810b041c01cc1090071020629681b680e3303c038407f8bfe1c52016c02d018201f608382fa805b0304016804b8d960342016c0c1000e00b455b8079018a012c5178a55151207645328a0114322a4428b82dd05261ef2025c0070f2e03e450e8a25143e03f44f58a270526132c4c48645105e004c0b6402d8182012c26180070ce201e40ca80c5005a28bc52a8a8903b229945008a97143217fc28b82dd0526021445c89cb135a1574022800f089610042098be116ae3472016c6710986001c3cb808f01f228745128a1f01fa27ac2658085136a041c3be877908ba04f407185f7022e00b203cc7d30181012e2ec800700f2004c0e2804b00fa24145178a5515120a445328a01152e279c32e868305161d9444e8b6d16ee0e3c3b6822b03c501f60098797011e28740408a25143e27ac4e884cb0cba17fc14586b280f32624060406b80ae016c265809300d501962ff8aba803f078c0eb401796da2ca4417829b15e5002e083801700ca045c088814f003e002c1aa811b0a0d0196383870500ca045c0054017820e01940a7801680cb1c1c382800b023a037c07b86a3110d007e1a2801e802f041c07280f7020a212c03280170236086a037c10901c901ae0698050800f006400380c106a60272003c019013a062c04e80c108ba16644738141026e001c279406181562a6a003c00718fa0482029c153054901360338011017e1f9a01dc05f0082191c3b886e50136181464c8d2900b60f6429d80a880731de43be8243024a048456e8b52806f018c03f87990035009e0138091087a12f41f24013819a004c04640318aa600e200fc01f0d4d009e45b878104fa23aa00fc0f700c9005608387808027004c00f80cd002a0a0c05d40138026163406d8054802b00640768027009a02cc00a801300aa0a2c07986af003e033401d8083006205fc01b88eb0aa6031c0548d290ad202d2026c019003e009c06680830aba011e014804382fe010a01dc7710ee601a4008834500a605e408f803a808700c436c847d037900ee08d821b028e01bc0828006806f23ac0de806108fa0192013c019004d00c613e8243116d009e36580270bb2020a013c0ed0d96009c3c98662804f01fc1fd80cc8027004c01b89fd019a1b2c046401380ce004c00ac0270cc5004e0fa80670b1a0b3c00980cd003e0a0c420879513e9004e03389cd0b1a033400989fd002a27d406c817f00620f941af834f08ba02442608bb516120f7c05740318b1a03340bf80310852097c25d80bd0bed00560458066802700540098719008e010a00ac067002a198c01bc067004f006401b401581e600544fc85fd002603ec033865d0b1a033400f82cf050604c41f2835d095211e423d84c1185615144fa86db007614cc0f7840901fe31dc07883e9085620cc4188b6d16022bcc60d8634802b019c2c6801f019a00540bf817302f227d409682e708ba052200ac067003e033400a89f5025a0a0c3ca83e5021e280200ac01300ce007c06682cf009a09dc0ee81ff09220054013807904ce18fc3ac8418809b019c00f80cd059e01ac026828301ba002c0b3849f0bee13041f2406b80d6019a023c04700cd01ae33180478f261d4c50040378f2603b2009c0670b1a004c4fa80190f2a03b2009c01f019a019c01b82cf00d6004c25e80a2806f16340358013003e0334167855d02fe0f0413e81bc80271574167801f008a03340bf8113115e058c4508133008e110c00985bb02ca01f413b8981006d011e00f80cd059e12f425b800b04ee01f401bc20503fa011c01b40138aba011406584490886050c275868500262d5a099c01f008a157416780cd02fe22bc0b188a1082a1434005807d04ee08b4102406b8b1a007c066804d0e4a003c03581b882630a0c39380bb8da211741f280ba825b176409340e785320bb407341278032020a08cc1a3153503960838124802f005c09040e3897604442fb40978e86133c2668125089a1a84697818f012d036e16a80508137026c35780d1820e1de204dc6af0135008e1268022819f047c08c80648137033c046c77b0ef204641f2407b824a0584003404d8b1a051400f4031803e0e2c13b8027859e35742c64001819a00043ae8a1e8003034406682f313a20bbc4cb80e5059e000450d855d0135000600c80d1019a2a8c4e8808d05de038c51380e505e6265c0268a2f024e148432887190bb2041c0138a1d025a21545de82f500f6169c0a887850002091c01881750bee12a406d81591449036e5548ba1115500c6083800b097617dc0bd845d0ef1) (ReplayFast.packedGroup 5 0x10f436c84b700e6084a005c00107f6002a00bc9fd15262a3401789c6801700cc00b875d0015005e00b8a8915362a5c3588657000e2954000800f0026279c3b2889d16da2ddc04c806503ca08cc083877c802f1e4c01585c5156e00fc0058007000223f45288a8513fa2a345498771001e004c4f188150516227445184db002e2db45bb887d052a04a457381ab099a1db40e78061003a02240838109012e0d0c06b402b8eb2002a00bca850bfe1dc40158016803f00040838b9e80170004014800b007e001c00085d9156e00b452a8a9b14ca07645448a9102322a5c358870f1486003c4f3801f0072205402c82ef007626b201cca9b0002227444d8b6d09fe342c50c89cb060202e200fc9e715122a6c54b86b1120a2804009828b121222745b68b2916ee20bc04c876d00ca03bc00f402d8016001c016800f0f26171455b803f00022a1457a8a6113c62a34549877100720b3c07382ef018626a464c8a3f007715740218026805b002c01f8007001e004c3b2889d0f2600b44f1400b8eb6002a01cc00114a2278c54985ff0072005c2bf802b01860c0c18089a90192062201cc0010ee217fc00b802b01860a341808a15019203844e3834f113a06a43c08b6d0909005e0598a3f0eca0fa400b889c801700cc005800f0026001c2ec8793120a295454b8a0114ca076454489e70bfe1ac432b828b0eca22745b68b2916ee20bc04c80650eda0e3c00fc10d003d002e005800f0026001c0008a9b14a22a144fe8af513c60a2c0158a93006700a4000402b8ee202dc2ff89c70c1e027c05689a902fe040a005c00f0026001c2ec80b30eca22744518b6d165213ec005890514aa2a6c53281d91512279c1488a430f72138462f812f014e00ac02781df0c261ae40f1400b8066003c0038793002602cc3b288a309f622745bb8b2916da294454289fd15ea29844f18a3f05160fa43dc84e118be04bc053802b11fa176400581e3142a06ac1a0829c8067003c009800701661d9444e8b6d0666003c003801301661d9444e8b6d007a1e4c016ca9b150a2a4c4fe8af50ee201fa007c10717360002003c0010b322e7c2d1808d07f6239c12183af07ca01ec1b7400180320002001c4930d3d000604e80c100fa000400680c1000e015c03b802d00f2004401980690006041c04d898900aa1d7414680490c0a0dac3b8805b014a132c40f887f0fca2de434e85a7022a113406f4001818201f4060804b00022a5c0038a55145e030454485ff00662a4401c851714ca1f4c0628a19131203a407589e7067e00ec44e800f139625c426b83b880772ddc22a882e80730004544803315222a5c0038a550182))) (q (q (ReplayFast.packedGroup 4 0x2e40088107001e10f402a828d12fa03d4001885110e21034107820d00d601d405840058016006c3c180050027001c04140058f06020c005801700b6008c04d804100c6002402480690dba015c387805f0bfa0074034809b002e003c033805500260012011c00b0036007e3c180330105002600580370eb6008c004801d8aba0072004c0230016002402a806705161d4c006801700b602cc019809b00d202d43b880250aa6007a012c04100ae02a458140238016019c00480130ea6003402a8041002e00cc04d8069016a008400380058ee2016c02880d50516015c04980ad099620bc3a488b900062144407805306ea0094002829f0452008a013c4050001005e000801700330234369845d019e2392004c0090001005e0428126801700640058082802b00041be8d88801700041fd80170016001c52a851714ca1d740008029002e002c288800714aa14c44d6852d148600744e58001006a279c500828b15122a6c54b86b11abe0054062401d8002011c013401780020fec00b80070eba0072015c001060212dc25e815b0145007e2cc800102fe010c0188954802f00cc016802b003e2dcc3c98016805b002c00387930a22000452881010a5a010c0138a3e803b0074005402b8eb2002c003801d8f26042a00ac001069e05fc08380150246) (ReplayFast.packedGroup 2 0x16a006c003010e342c431809509fe019c00a80108013001409340038006001600c80008007002c00d800100061e0c1fd80828007002c00280030eae0032001c0030f06004a001c7830106002c00b805b00ae0104031800900921b8400f809b0e1e017c0348771099600040028301056a17f401f81e70056)) (q (ReplayFast.packedGroup 1 0xc019800880070014005804100ae015400180c9016a006c00580630006021c0348d0b10c61e2404d80090ee200840cc887b089a082400684cb00de) (ReplayFast.packedGroup 0 0x100120fec004800f0012000c01380068007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2175833 : (runProg 6 (evenMask 217) (s2175833,get4 s2175833 0) p2175833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h45 h58 h59 h64 h122 h123 h126
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2175833 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1000,Z4076,Z1000,Z1000⟩,Z1746,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3806,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1204,Z4147,Z1204,Z1204⟩,(R u70 Z1950 70),Z2687⟩,⟨⟨Z565,Z3933,Z565,Z565⟩,Z1406,(R Z2191 u59 59),Z2841⟩,⟨⟨Z786,Z4006,Z786,Z786⟩,Z1563,Z2340,(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3596,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1054 u69 69),(R Z4093 u45 45),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1800,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z424,Z3861,Z424,Z424⟩,(R Z1293 u58 58),(R u71 Z2002 71),Z2726⟩,⟨⟨(R Z627 u69 69),Z3953,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1422,Z2231,Z2889⟩,⟨⟨Z850,Z4024,Z850,Z850⟩,Z1590,(R u126 Z2372 126),(R u64 Z3282 64)⟩⟩,⟨⟨⟨Z163,Z3696,Z163,Z163⟩,⟨(R u70 Z1102 70),Z4110,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1846,Z2647⟩,⟨⟨Z466,Z3901,Z466,Z466⟩,(R Z1345 u59 59),Z2051,Z2783⟩,⟨⟨(R u70 Z676 70),Z3970,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1486,Z2253,(R u57 Z2925 57)⟩,⟨⟨Z898,Z4041,Z898,Z898⟩,(R Z1638 u128 128),Z2416,Z3351⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3763,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1152 71),Z4128,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1903 u69 69),Z2663⟩,⟨⟨Z504,Z3917,Z504,Z504⟩,Z1384,(R Z2141 u58 58),Z2811⟩,⟨⟨(R u71 Z727 71),Z3989,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1525 126),Z2269,Z3052⟩,⟨⟨Z948,Z4058,Z948,Z948⟩,Z1699,Z2462,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z4080,Z1004,Z1004⟩,Z1754,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3829,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1215,Z4152,Z1215,Z1215⟩,(R u7 Z1965 7),Z2691⟩,⟨⟨Z570,Z3940,Z570,Z570⟩,Z1410,(R Z2196 u59 59),Z2846⟩,⟨⟨Z792,Z4010,Z792,Z792⟩,Z1567,Z2357,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1065 6),Z4097,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1824,(R Z2593 u122 122)⟩,⟨⟨Z433,Z3866,Z433,Z433⟩,Z1312,Z2011,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z633,Z3957,Z633,Z633⟩,Z1428,Z2235,Z2897⟩,⟨⟨Z860,Z4028,Z860,Z860⟩,Z1615,Z2387,Z3318⟩⟩,⟨⟨⟨Z189,Z3712,Z189,Z189⟩,⟨(R u7 Z1120 7),Z4115,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1850,Z2651⟩,⟨⟨Z473,Z3905,Z473,Z473⟩,Z1365,Z2061,(R u126 Z2788 126)⟩,⟨⟨Z686,Z3974,Z686,Z686⟩,(R Z1505 u62 62),Z2257,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z905,Z4045,Z905,Z905⟩,(R u1 Z1647 1),Z2422,Z3373⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3780,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1158,(R Z4133 u45 45),Z1158,Z1158⟩,(R u6 Z1920 6),Z2667⟩,⟨⟨Z522,(R Z3921 u45 45),Z522,Z522⟩,Z1388,Z2156,Z2819⟩,⟨⟨Z735,Z3994,Z735,Z735⟩,Z1535,Z2273,(R u123 Z3087 123)⟩,⟨⟨Z954,Z4063,Z954,Z954⟩,Z1707,Z2470,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1025 u5 5),Z4084,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1774,Z2560⟩,⟨⟨(R u1 Z370 1),Z3837,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1226 57),Z4157,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1977 7),Z2695⟩,⟨⟨Z578,Z3945,Z578,Z578⟩,Z1414,Z2223,Z2854⟩,⟨⟨(R u1 Z806 1),Z4016,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1581,Z2362,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3652,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1086 70),Z4102,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1833,Z2613⟩,⟨⟨Z443,Z3881,Z443,Z443⟩,(R (R Z1320 u89 89) u122 122),Z2035,Z2754⟩,⟨⟨(R u6 Z653 6),(R Z3961 u45 45),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1457,Z2239,(R Z2906 u128 128)⟩,⟨⟨Z880,Z4033,Z880,Z880⟩,Z1621,Z2401,Z3323⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3718,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1127 7),Z4119,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1884,Z2655⟩,⟨⟨Z480,Z3909,Z480,Z480⟩,Z1376,(R u57 Z2078 57),(R u126 Z2793 126)⟩,⟨⟨(R u7 Z704 7),Z3980,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u126 Z1514 126),Z2261,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z919,Z4050,Z919,Z919⟩,(R u65 Z1670 65),Z2431,Z3382⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3786,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1186,(R Z4137 u45 45),Z1186,Z1186⟩,(R u70 Z1935 70),Z2679⟩,⟨⟨Z527,Z3925,Z527,Z527⟩,Z1392,(R (R Z2167 u105 105) u122 122),Z2833⟩,⟨⟨Z760,(R Z3998 u45 45),Z760,Z760⟩,Z1541,Z2311,(R u57 Z3116 57)⟩,⟨⟨Z977,Z4067,Z977,Z977⟩,Z1722,(R Z2482 u128 128),Z3477⟩⟩⟩,⟨⟨⟨⟨Z35,Z3578,Z35,Z35⟩,⟨Z1045,Z4089,Z1045,Z1045⟩,Z1794,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z399 65),Z3854,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1269,Z4162,Z1269,Z1269⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3949,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1418,Z2227,Z2859⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4020,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1585,(R u126 Z2367 126),(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1095 70),Z4106,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1839,(R Z2618 u59 59)⟩,⟨⟨Z457,Z3896,Z457,Z457⟩,Z1328,Z2043,Z2766⟩,⟨⟨(R u70 Z668 70),Z3965,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1479 u89 89) u125 125),Z2243,(R Z2910 u128 128)⟩,⟨⟨Z889,Z4037,Z889,Z889⟩,Z1634,Z2412,Z3335⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3724,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1142 71),Z4124,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2659⟩,⟨⟨Z493,Z3913,Z493,Z493⟩,Z1380,Z2121,Z2802⟩,⟨⟨(R u71 Z720 71),Z3984,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1519,Z2265,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z928,(R Z4054 u45 45),Z928,Z928⟩,Z1693,Z2435,Z3388⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3792,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1196,Z4142,Z1196,Z1196⟩,(R u70 Z1944 70),Z2683⟩,⟨⟨Z553,Z3929,Z553,Z553⟩,Z1402,Z2172,Z2837⟩,⟨⟨Z777,Z4002,Z777,Z777⟩,Z1550,(R Z2326 u125 125),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z990,Z4071,Z990,Z990⟩,Z1741,(R Z2486 u128 128),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3551,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,Z4077,Z1001,Z1001⟩,Z1748,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3817,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1207,Z4148,Z1207,Z1207⟩,(R u70 Z1951 70),Z2688⟩,⟨⟨Z566,Z3934,Z566,Z566⟩,Z1407,(R Z2193 u59 59),Z2843⟩,⟨⟨Z787,Z4007,Z787,Z787⟩,Z1564,Z2342,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3598,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1056 u69 69),Z4094,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1803,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z425,Z3862,Z425,Z425⟩,(R Z1294 u58 58),(R u71 Z2003 71),Z2729⟩,⟨⟨(R Z628 u69 69),Z3954,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1423,Z2232,Z2891⟩,⟨⟨Z854,Z4025,Z854,Z854⟩,Z1595,(R u126 Z2374 126),(R u64 Z3283 64)⟩⟩,⟨⟨⟨Z164,Z3707,Z164,Z164⟩,⟨(R u70 Z1103 70),Z4112,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1847,Z2648⟩,⟨⟨Z468,Z3902,Z468,Z468⟩,(R Z1346 u59 59),Z2054,(R u126 Z2784 126)⟩,⟨⟨(R u70 Z677 70),Z3971,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1487,Z2254,(R u57 Z2926 57)⟩,⟨⟨Z900,Z4042,Z900,Z900⟩,(R Z1639 u128 128),Z2418,Z3352⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3775,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1153 71),Z4129,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,Z2664⟩,⟨⟨Z506,Z3918,Z506,Z506⟩,Z1385,(R Z2142 u58 58),Z2813⟩,⟨⟨(R u71 Z729 71),Z3990,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u126 Z1526 126),Z2270,(R u64 Z3069 64)⟩,⟨⟨Z949,Z4059,Z949,Z949⟩,Z1701,Z2463,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1013,(R Z4081 u45 45),Z1013,Z1013⟩,Z1760,Z2541⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3830,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1220 57),Z4153,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1967 7),Z2692⟩,⟨⟨Z574,Z3942,Z574,Z574⟩,Z1411,(R u123 Z2202 123),Z2847⟩,⟨⟨(R u1 Z795 1),Z4013,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1569,(R u126 Z2358 126),(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3616,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1069 6),Z4098,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1825,Z2594⟩,⟨⟨Z434,Z3868,Z434,Z434⟩,(R (R Z1317 u89 89) u122 122),Z2028,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z648 6),Z3958,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1443,Z2236,Z2898⟩,⟨⟨Z863,Z4029,Z863,Z863⟩,Z1616,Z2388,Z3319⟩⟩,⟨⟨⟨Z190,Z3713,Z190,Z190⟩,⟨(R u7 Z1122 7),Z4116,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1851,Z2652⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,(R u123 Z1367 123),(R u57 Z2067 57),(R u126 Z2790 126)⟩,⟨⟨(R u7 Z694 7),Z3977,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1508,Z2258,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z907,Z4047,Z907,Z907⟩,(R u1 Z1649 1),Z2424,Z3375⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3782,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1163,(R Z4134 u45 45),Z1163,Z1163⟩,(R u6 Z1923 6),Z2674⟩,⟨⟨Z524,(R Z3922 u45 45),Z524,Z524⟩,Z1389,Z2161,Z2820⟩,⟨⟨Z739,Z3995,Z739,Z739⟩,Z1538,Z2274,(R u123 Z3088 123)⟩,⟨⟨Z973,Z4064,Z973,Z973⟩,Z1710,Z2472,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z4085,Z1034,Z1034⟩,Z1775,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3839,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1229 57),Z4158,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1978 7),Z2696⟩,⟨⟨Z579,Z3946,Z579,Z579⟩,Z1415,Z2224,Z2855⟩,⟨⟨Z814,Z4017,Z814,Z814⟩,Z1582,(R u126 Z2363 126),(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3653,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1089 70),Z4103,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1836,(R Z2615 u59 59)⟩,⟨⟨Z448,Z3882,Z448,Z448⟩,(R Z1321 u122 122),Z2038,Z2759⟩,⟨⟨(R u70 Z661 70),(R Z3962 u45 45),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,Z2240,(R Z2907 u128 128)⟩,⟨⟨Z882,Z4034,Z882,Z882⟩,Z1624,Z2409,Z3328⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3719,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1129 7),Z4120,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,Z2656⟩,⟨⟨Z481,Z3910,Z481,Z481⟩,Z1377,(R u57 Z2080 57),(R u126 Z2794 126)⟩,⟨⟨(R u7 Z706 7),Z3981,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u126 Z1516 126),Z2262,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z921,Z4051,Z921,Z921⟩,(R u65 Z1673 65),Z2432,Z3384⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3787,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1190,(R Z4139 u45 45),Z1190,Z1190⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨Z550,Z3926,Z550,Z550⟩,Z1393,(R (R Z2168 u105 105) u122 122),Z2834⟩,⟨⟨Z771,Z3999,Z771,Z771⟩,Z1545,(R (R Z2323 u105 105) u125 125),(R u57 Z3118 57)⟩,⟨⟨Z978,(R Z4068 u45 45),Z978,Z978⟩,Z1730,Z2483,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3579,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1048,Z4090,Z1048,Z1048⟩,Z1797,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z405 65),Z3858,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1277,Z4164,Z1277,Z1277⟩,(R u71 Z1997 71),Z2702⟩,⟨⟨Z616,Z3950,Z616,Z616⟩,Z1419,Z2228,(R u64 Z2861 64)⟩,⟨⟨Z845,Z4021,Z845,Z845⟩,Z1586,Z2368,(R u64 Z3273 64)⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,⟨(R u70 Z1097 70),Z4107,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1841,(R Z2619 u59 59)⟩,⟨⟨Z459,Z3897,Z459,Z459⟩,Z1330,Z2045,(R Z2777 u62 62)⟩,⟨⟨(R u70 Z670 70),Z3966,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),Z2250,(R Z2911 u128 128)⟩,⟨⟨Z892,Z4038,Z892,Z892⟩,(R Z1635 u128 128),Z2413,Z3337⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3746,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1144 71),Z4125,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),Z2660⟩,⟨⟨Z495,Z3914,Z495,Z495⟩,Z1381,Z2126,Z2806⟩,⟨⟨(R u71 Z721 71),Z3986,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u126 Z1520 126),Z2266,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z929,Z4055,Z929,Z929⟩,Z1695,Z2437,Z3390⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3801,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1198,Z4143,Z1198,Z1198⟩,(R u70 Z1946 70),Z2684⟩,⟨⟨Z554,Z3930,Z554,Z554⟩,Z1403,Z2177,Z2838⟩,⟨⟨Z778,Z4003,Z778,Z778⟩,Z1558,(R (R Z2327 u105 105) u125 125),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z996,Z4072,Z996,Z996⟩,Z1742,(R Z2487 u128 128),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z4078,Z1002,Z1002⟩,Z1751,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3823,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1210,Z4149,Z1210,Z1210⟩,Z1952,Z2689⟩,⟨⟨Z567,Z3937,Z567,Z567⟩,Z1408,(R Z2194 u59 59),Z2844⟩,⟨⟨Z789,Z4008,Z789,Z789⟩,Z1565,(R (R Z2353 u45 45) u62 62),(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3602,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1057,Z4095,Z1057,Z1057⟩,Z1820,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z428,Z3863,Z428,Z428⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z2736⟩,⟨⟨(R Z630 u69 69),Z3955,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1424,Z2233,Z2892⟩,⟨⟨Z856,Z4026,Z856,Z856⟩,Z1608,Z2377,(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z187,Z3708,Z187,Z187⟩,⟨Z1105,Z4113,Z1105,Z1105⟩,Z1848,Z2649⟩,⟨⟨Z469,Z3903,Z469,Z469⟩,(R Z1347 u59 59),Z2059,Z2785⟩,⟨⟨(R u70 Z679 70),Z3972,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1492,Z2255,(R u57 Z2927 57)⟩,⟨⟨Z902,Z4043,Z902,Z902⟩,Z1640,Z2419,Z3353⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3776,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1155 71),Z4131,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),Z2665⟩,⟨⟨Z507,Z3919,Z507,Z507⟩,Z1386,(R Z2143 u58 58),Z2817⟩,⟨⟨(R u71 Z730 71),Z3991,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1528,Z2271,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z950,Z4060,Z950,Z950⟩,Z1704,Z2465,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,Z4082,Z1019,Z1019⟩,Z1763,Z2547⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3833,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1223 57),Z4154,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1971 7),Z2693⟩,⟨⟨Z575,Z3943,Z575,Z575⟩,Z1412,Z2214,Z2850⟩,⟨⟨(R u1 Z798 1),Z4014,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1570,Z2359,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1071 6),Z4099,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1828,Z2601⟩,⟨⟨Z437,Z3875,Z437,Z437⟩,(R (R Z1318 u89 89) u122 122),Z2033,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3959,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1450,Z2237,Z2901⟩,⟨⟨Z866,Z4031,Z866,Z866⟩,Z1618,Z2389,Z3320⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3715,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u7 Z1124 7),Z4117,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,Z2653⟩,⟨⟨Z477,Z3907,Z477,Z477⟩,(R Z1369 u89 89),(R u57 Z2072 57),Z2791⟩,⟨⟨(R u7 Z697 7),Z3978,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1509,Z2259,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z913,Z4048,Z913,Z913⟩,(R u1 Z1650 1),Z2429,Z3376⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3783,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1174,(R Z4135 u45 45),Z1174,Z1174⟩,(R u6 Z1924 6),Z2675⟩,⟨⟨Z525,Z3923,Z525,Z525⟩,Z1390,(R (R Z2164 u105 105) u122 122),Z2823⟩,⟨⟨Z751,Z3996,Z751,Z751⟩,Z1539,Z2304,Z3098⟩,⟨⟨Z975,Z4065,Z975,Z975⟩,Z1720,Z2474,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1037,Z4086,Z1037,Z1037⟩,Z1777,(R Z2563 u58 58)⟩,⟨⟨Z391,Z3840,Z391,Z391⟩,⟨(R u57 Z1232 57),Z4159,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1988 71),Z2697⟩,⟨⟨Z580,Z3947,Z580,Z580⟩,Z1416,Z2225,Z2857⟩,⟨⟨(R u65 Z821 65),Z4018,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1583,(R u126 Z2365 126),(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3656,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1091 70),(R Z4104 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1837,(R Z2616 u59 59)⟩,⟨⟨Z450,Z3883,Z450,Z450⟩,Z1322,Z2039,Z2760⟩,⟨⟨(R u70 Z664 70),Z3963,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1476 u89 89) u125 125),Z2241,Z2908⟩,⟨⟨Z884,Z4035,Z884,Z884⟩,Z1625,Z2410,Z3331⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3721,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1130 7),Z4122,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1889,Z2657⟩,⟨⟨Z484,Z3911,Z484,Z484⟩,Z1378,Z2117,(R u126 Z2796 126)⟩,⟨⟨(R u71 Z714 71),Z3982,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1517 126),Z2263,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z925,Z4052,Z925,Z925⟩,(R u65 Z1679 65),Z2433,Z3385⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3789,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1193,Z4140,Z1193,Z1193⟩,(R u70 Z1940 70),Z2681⟩,⟨⟨Z551,Z3927,Z551,Z551⟩,Z1394,(R Z2169 u122 122),Z2835⟩,⟨⟨Z772,Z4000,Z772,Z772⟩,Z1547,(R Z2324 u105 105),(R u57 Z3123 57)⟩,⟨⟨Z987,Z4069,Z987,Z987⟩,Z1731,(R Z2484 u128 128),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3591,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1051 u69 69),Z4091,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1798,Z2579⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3859,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1291 u58 58),Z4166,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1999 71),Z2721⟩,⟨⟨Z622,Z3951,Z622,Z622⟩,Z1420,Z2229,Z2882⟩,⟨⟨Z847,Z4022,Z847,Z847⟩,Z1587,(R u126 Z2369 126),(R u64 Z3274 64)⟩⟩,⟨⟨⟨Z161,Z3670,Z161,Z161⟩,⟨(R u70 Z1099 70),Z4108,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1842,Z2639⟩,⟨⟨Z460,Z3898,Z460,Z460⟩,Z1339,Z2048,(R u126 Z2781 126)⟩,⟨⟨(R u70 Z673 70),Z3967,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2251,(R u57 Z2923 57)⟩,⟨⟨Z894,(R Z4039 u45 45),Z894,Z894⟩,(R Z1636 u128 128),Z2414,Z3339⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3756,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1146 71),Z4126,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2661⟩,⟨⟨Z501,Z3915,Z501,Z501⟩,Z1382,(R Z2138 u58 58),Z2807⟩,⟨⟨(R u71 Z723 71),Z3987,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u126 Z1522 126),Z2267,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z931,Z4056,Z931,Z931⟩,Z1696,(R u64 Z2438 64),Z3408⟩⟩,⟨⟨⟨Z315,Z3803,Z315,Z315⟩,⟨Z1200,Z4144,Z1200,Z1200⟩,(R u70 Z1947 70),Z2685⟩,⟨⟨Z557,Z3931,Z557,Z557⟩,Z1404,Z2181,Z2839⟩,⟨⟨Z781,Z4004,Z781,Z781⟩,Z1561,(R (R Z2328 u105 105) u125 125),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z998,Z4073,Z998,Z998⟩,Z1744,(R u57 Z2490 57),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z4079,Z1003,Z1003⟩,Z1752,(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3824,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1212,Z4150,Z1212,Z1212⟩,Z1958,Z2690⟩,⟨⟨Z569,Z3938,Z569,Z569⟩,Z1409,(R Z2195 u59 59),Z2845⟩,⟨⟨Z791,Z4009,Z791,Z791⟩,Z1566,Z2356,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3610,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1063 6),Z4096,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1823,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z431,Z3864,Z431,Z431⟩,Z1307,Z2005,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z631 u69 69),Z3956,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1426,Z2234,Z2895⟩,⟨⟨Z858,Z4027,Z858,Z858⟩,Z1614,Z2382,Z3317⟩⟩,⟨⟨⟨Z188,Z3710,Z188,Z188⟩,⟨Z1110,(R Z4114 u45 45),Z1110,Z1110⟩,Z1849,Z2650⟩,⟨⟨Z472,Z3904,Z472,Z472⟩,(R Z1348 u59 59),Z2060,(R u126 Z2787 126)⟩,⟨⟨Z682,Z3973,Z682,Z682⟩,Z1493,Z2256,(R u57 Z2928 57)⟩,⟨⟨Z903,Z4044,Z903,Z903⟩,(R u1 Z1644 1),Z2420,Z3372⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3778,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1156 71),(R Z4132 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),Z2666⟩,⟨⟨Z510,Z3920,Z510,Z510⟩,Z1387,Z2154,Z2818⟩,⟨⟨(R u71 Z732 71),Z3992,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,Z2272,(R u123 Z3086 123)⟩,⟨⟨Z951,Z4062,Z951,Z951⟩,Z1705,Z2468,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,Z4083,Z1022,Z1022⟩,Z1773,Z2557⟩,⟨⟨Z368,Z3835,Z368,Z368⟩,⟨(R u57 Z1225 57),Z4155,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1976 7),Z2694⟩,⟨⟨Z577,Z3944,Z577,Z577⟩,Z1413,(R Z2218 u105 105),Z2853⟩,⟨⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1575,(R u126 Z2361 126),Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1077 6),Z4101,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1831,Z2606⟩,⟨⟨Z440,Z3880,Z440,Z440⟩,(R (R Z1319 u89 89) u122 122),Z2034,Z2753⟩,⟨⟨(R u6 Z651 6),Z3960,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1451,Z2238,Z2904⟩,⟨⟨Z873,Z4032,Z873,Z873⟩,Z1619,Z2399,Z3321⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3716,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1126 7),Z4118,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1874 u5 5) u45 45),Z2654⟩,⟨⟨Z478,Z3908,Z478,Z478⟩,Z1375,(R u57 Z2074 57),Z2792⟩,⟨⟨(R u7 Z703 7),Z3979,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1511 126),Z2260,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z916,Z4049,Z916,Z916⟩,(R u1 Z1655 1),Z2430,Z3380⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3784,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1184,(R Z4136 u45 45),Z1184,Z1184⟩,(R u6 Z1925 6),Z2678⟩,⟨⟨Z526,Z3924,Z526,Z526⟩,Z1391,(R (R Z2166 u105 105) u122 122),Z2830⟩,⟨⟨Z758,(R Z3997 u45 45),Z758,Z758⟩,Z1540,Z2306,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z976,Z4066,Z976,Z976⟩,Z1721,Z2476,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3577,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1039,Z4087,Z1039,Z1039⟩,Z1778,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z396 65),Z3841,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1235 57),Z4161,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),Z2698⟩,⟨⟨Z586,Z3948,Z586,Z586⟩,Z1417,Z2226,Z2858⟩,⟨⟨(R u65 Z824 65),Z4019,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1584,Z2366,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1093 70),Z4105,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1838,Z2617⟩,⟨⟨Z453,Z3884,Z453,Z453⟩,Z1325,Z2042,Z2765⟩,⟨⟨(R u70 Z667 70),Z3964,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1477 u89 89) u125 125),Z2242,(R Z2909 u128 128)⟩,⟨⟨Z886,Z4036,Z886,Z886⟩,Z1627,Z2411,Z3333⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3722,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1139 71),(R Z4123 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,Z2658⟩,⟨⟨Z490,Z3912,Z490,Z490⟩,Z1379,Z2119,(R u126 Z2797 126)⟩,⟨⟨(R u71 Z717 71),Z3983,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1518,Z2264,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z926,Z4053,Z926,Z926⟩,(R (R Z1687 u105 105) u113 113),Z2434,Z3386⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3791,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1194,Z4141,Z1194,Z1194⟩,(R u70 Z1941 70),Z2682⟩,⟨⟨Z552,Z3928,Z552,Z552⟩,Z1395,Z2170,Z2836⟩,⟨⟨Z775,Z4001,Z775,Z775⟩,Z1549,(R (R Z2325 u105 105) u125 125),(R u126 Z3204 126)⟩,⟨⟨Z989,Z4070,Z989,Z989⟩,Z1733,(R Z2485 u128 128),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3593,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1053 u69 69),Z4092,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,Z2583⟩,⟨⟨Z421,Z3860,Z421,Z421⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z2722⟩,⟨⟨Z625,Z3952,Z625,Z625⟩,Z1421,Z2230,Z2888⟩,⟨⟨Z849,(R Z4023 u45 45),Z849,Z849⟩,Z1589,(R u126 Z2371 126),(R u64 Z3281 64)⟩⟩,⟨⟨⟨Z162,Z3689,Z162,Z162⟩,⟨(R u70 Z1100 70),Z4109,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1843,(R Z2643 u113 113)⟩,⟨⟨Z463,Z3900,Z463,Z463⟩,(R Z1344 u59 59),Z2049,Z2782⟩,⟨⟨(R u70 Z674 70),Z3968,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,Z2252,(R u57 Z2924 57)⟩,⟨⟨Z896,Z4040,Z896,Z896⟩,(R Z1637 u128 128),Z2415,Z3341⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3760,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1150 71),Z4127,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1902 u69 69),Z2662⟩,⟨⟨Z503,Z3916,Z503,Z503⟩,Z1383,(R Z2140 u58 58),Z2808⟩,⟨⟨(R u71 Z726 71),Z3988,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1523 126),Z2268,(R u123 Z3050 123)⟩,⟨⟨Z933,Z4057,Z933,Z933⟩,Z1698,Z2457,Z3410⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3805,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1202,Z4146,Z1202,Z1202⟩,(R u70 Z1949 70),Z2686⟩,⟨⟨Z561,Z3932,Z561,Z561⟩,Z1405,Z2185,Z2840⟩,⟨⟨Z784,Z4005,Z784,Z784⟩,Z1562,Z2329,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z999,Z4074,Z999,Z999⟩,Z1745,(R u57 Z2493 57),Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2175833 ok2175833)
