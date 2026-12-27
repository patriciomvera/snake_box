import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2434713 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 8855504637150434525356) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 3277117) (lf 12013887651) (lf 12013887651)) (node (lf 68723839311901) (lf 123159530176596) (lf 68723839311901) (lf 68723839311901)) (lf 16577519767)) (node (node (lf 1433745) (lf 1007699) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 3457393) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1441187619047702576) (lf 123709890928845)) (node (node (lf 12282175639) (lf 1153060609204256956) (lf 12282175639) (lf 12282175639)) (node (lf 16040452263) (lf 11274616839) (lf 16040452263) (lf 16040452263)) (lf 15638143173) (lf 9445746397716005191840)) (node (node (lf 12684861595) (lf 3260687) (lf 12684861595) (lf 12684861595)) (node (lf 11437512784544503578646) (lf 119856968712216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16040845519) (lf 16175145189))) (node (node (node (lf 1089541) (lf 140203907735787) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 3457357) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472877) (lf 128657893703776) (lf 139101174472877) (lf 139101174472877)) (lf 1843417)) (node (node (lf 1712273) (lf 1108019663920054450) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 3506557) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545776) (lf 53332690034719)) (node (node (lf 84122774184073) (lf 141304358756543) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 15301640199) (lf 106114751766697) (lf 106114751766697)) (lf 113813212455107) (lf 15369789635)) (node (node (lf 6375596055) (lf 3162395) (lf 6375596055) (lf 6375596055)) (node (lf 101717107974313) (lf 11275124776) (lf 101717107974313) (lf 101717107974313)) (lf 1728595) (lf 131407546245323))) (node (node (node (lf 1630343) (lf 62129454063665) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 3277149) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956087) (lf 138554572243056) (lf 69823350956087) (lf 69823350956087)) (lf 122610379350171)) (node (node (lf 7748434236364146507923) (lf 17114783927) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315365933) (lf 10201636888) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 17114587355)) (node (node (lf 7969822190145161560200) (lf 141303419248833) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840787) (lf 12080021521) (lf 3959840787) (lf 3959840787)) (lf 6241787981) (lf 130307497681061)) (node (node (lf 53330676293661) (lf 3227943) (lf 53330676293661) (lf 53330676293661)) (node (lf 94905178124558541550665754) (lf 139650057355316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1744981) (lf 68727060930667))) (node (node (node (lf 1286277) (lf 132507057856689) (lf 1286277) (lf 1286277)) (node (lf 10920940888539839889416) (lf 3359079) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 140200686117039) (lf 68725718605853)) (node (node (lf 117108525703317) (lf 8255135803) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 15033475168) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 12986944728738600452128)) (node (node (lf 837756402579759250) (lf 3514795) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1387137825643986964) (lf 835601) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1695823) (lf 61029808136231)) (node (node (lf 1335331) (lf 3309873) (lf 1335331) (lf 1335331)) (node (lf 846779546229620890) (lf 125356808634426) (lf 846779546229620890) (lf 846779546229620890)) (lf 9003002018649834406084) (lf 132507057873101)))) (node (node (node (node (lf 548899) (lf 1957999) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3408193) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187765) (lf 131955623329876) (lf 106115557187765) (lf 106115557187765)) (lf 1108004269683425430)) (node (node (lf 1695879) (lf 679987) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 3424627) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744829) (lf 139103322218653)) (node (node (lf 6715326495144419672198) (lf 9445872510601273245884) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416622121) (lf 12214255623) (lf 35737416622121) (lf 35737416622121)) (lf 1044949476048404616) (lf 1859683)) (node (node (lf 14832378013) (lf 3178773) (lf 14832378013) (lf 14832378013)) (node (lf 105015777091763) (lf 128653061865496) (lf 105015777091763) (lf 105015777091763)) (lf 62128917192783) (lf 131957033566376))) (node (node (node (lf 565253) (lf 140203907735727) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 3227987) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7084401006900703232156) (lf 15301656676) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 123709622493337)) (node (node (lf 3422724115) (lf 16443547861) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 3408255) (lf 129205167022243) (lf 129205167022243)) (lf 9445602263833815416992) (lf 69825364451359)) (node (node (lf 119307817394327) (lf 1153061708849987774) (lf 119307817394327) (lf 119307817394327)) (node (lf 7084346957107568115856) (lf 15704342535) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206375243971) (lf 1053967672365564066)) (node (node (lf 14966595743) (lf 3178785) (lf 14966595743) (lf 14966595743)) (node (lf 101717107875993) (lf 139649252048936) (lf 101717107875993) (lf 101717107875993)) (lf 6107586627) (lf 130307900137643))) (node (node (node (lf 11342651529) (lf 13577312605488242360368) (lf 11342651529) (lf 11342651529)) (node (lf 783718705347707014) (lf 3408225) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823216705583) (lf 999920078253867210)) (node (node (lf 46732801122323) (lf 966744) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 12080685108) (lf 12684992683) (lf 12684992683)) (lf 11953940565911115702276) (lf 17114587343)) (node (node (lf 50031738707987) (lf 1157564758318907584) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170899) (lf 12482723857) (lf 12148170899) (lf 12148170899)) (lf 100344827939109294114947140) (lf 134706081079461)) (node (node (lf 106113677910169) (lf 3424553) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559979) (lf 119858981978166) (lf 105016045559979) (lf 105016045559979)) (lf 51133264076821) (lf 59930565189709))) (node (node (node (lf 1679517) (lf 132506789224625) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 3539303) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866551) (lf 68725718556749)) (node (node (lf 7822122132367603810436) (lf 1711436586065690684) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 1089638) (lf 7449468971) (lf 7449468971)) (lf 1630403) (lf 123710025212113)) (node (node (lf 981886983952621714) (lf 3211529) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447589) (lf 16107044881) (lf 103916265447589) (lf 103916265447589)) (lf 7449731147) (lf 108203214782563847118569510)) (node (node (lf 2886000675) (lf 3473717) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026797) (lf 138550948364346) (lf 35738222026797) (lf 35738222026797)) (lf 9003002017000365523092) (lf 130307900350637)))) (node (node (node (node (lf 1597573) (lf 69826572574799) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3547567) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665325) (lf 125358956118106) (lf 103916399665325) (lf 103916399665325)) (lf 6510288981)) (node (node (lf 927837191354318982) (lf 2007251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 3449251) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744817) (lf 8265136760400524181660)) (node (node (lf 48930482233365) (lf 14093884496544902398014) (lf 48930482233365) (lf 48930482233365)) (node (lf 62126769446953) (lf 12885426183) (lf 62126769446953) (lf 62126769446953)) (lf 1663051) (lf 6778806307)) (node (node (lf 8117414157133615939732) (lf 3293461) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 135801968320663) (lf 98967321215016) (lf 135801968320663) (lf 135801968320663)) (lf 15101206735) (lf 59930565173323))) (node (node (node (lf 1613957) (lf 1144046262788374702) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 3424597) (lf 30239321546787) (lf 30239321546787)) (node (lf 9298010295745849426076) (lf 139653278580836) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 51133398278219)) (node (node (lf 82814444134824463330082835) (lf 2023543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 3539327) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 140202833862875)) (node (node (lf 101715094446217) (lf 141304359002337) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466419) (lf 16912449543) (lf 1466419) (lf 1466419)) (lf 129207314800843) (lf 59930162520101)) (node (node (lf 12819095703) (lf 3359011) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 116560312827956) (lf 106115288604825) (lf 106115288604825)) (lf 14698586323) (lf 129207851638955))) (node (node (node (lf 630801) (lf 132507192107217) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 3539297) (lf 1384489) (lf 1384489)) (lf 96114251527134608856825886) (lf 999919527894007962)) (node (node (lf 83418980732527781374738436) (lf 8389615723) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 12483338298) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 53332690051161)) (node (node (lf 120407194837147) (lf 3195139) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824099) (lf 14227767313) (lf 12550824099) (lf 12550824099)) (lf 15906480331) (lf 8707908163813707907236)) (node (node (lf 123705863938201) (lf 3195179) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911276715) (lf 128655075131446) (lf 105015911276715) (lf 105015911276715)) (lf 12544182333624451366932) (lf 68727060930661))) (node (node (node (lf 385041) (lf 9445818464107209818288) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 3506539) (lf 101716168335497) (lf 101716168335497)) (lf 140200551833759) (lf 123709890977997)) (node (node (lf 30238247673875) (lf 141304224719085) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 16107217008) (lf 11879702699) (lf 11879702699)) (lf 14564253893) (lf 141302345490641)) (node (node (lf 6241361947) (lf 3195149) (lf 6241361947) (lf 6241361947)) (node (lf 9002857885867424759972) (lf 17046683665) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14027448519) (lf 7047274597)) (node (node (lf 87650737709102135901454371) (lf 3408183) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504349) (lf 123158187999296) (lf 33539064504349) (lf 33539064504349)) (lf 16577716441) (lf 132507057823949)))) (node (node (node (node (lf 1335443) (lf 69826438291535) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 3178821) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021021) (lf 138553095848026) (lf 139100906021021) (lf 139100906021021)) (lf 1549291054346960920)) (node (node (lf 663569) (lf 2023603) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 3391869) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728433) (lf 9298167940976408625308)) (node (node (lf 10330573011789929414664) (lf 141304358953199) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 132503030849709) (lf 14630469639) (lf 132503030849709) (lf 132503030849709)) (lf 50033081278531) (lf 7181459523)) (node (node (lf 4228128799) (lf 3408153) (lf 4228128799) (lf 4228128799)) (node (lf 9076626847213796245654) (lf 116559507521576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16174948557) (lf 109412288176133265261609034))) (node (node (node (lf 581639) (lf 1144045712696787118) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 3227993) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244527) (lf 17046683750) (lf 35738356244527) (lf 35738356244527)) (lf 104576584825608357357961242)) (node (node (lf 10403111059) (lf 8523800679) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 1106053) (lf 3288703013) (lf 3288703013)) (lf 15235342531) (lf 15101321375)) (node (node (lf 7969714099905612644488) (lf 141304358772929) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187603) (lf 10200743953) (lf 3557187603) (lf 3557187603)) (lf 1053962173398221003) (lf 13134568226422340206660)) (node (node (lf 1318945) (lf 3227941) (lf 1318945) (lf 1318945)) (node (lf 864792845495894168) (lf 12080431156) (lf 864792845495894168) (lf 864792845495894168)) (lf 1728707) (lf 1062978719843958954))) (node (node (node (lf 9887797121271134814212) (lf 132507192074417) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128485) (lf 3391845) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117051) (lf 68725987057755)) (node (node (lf 99516339626131) (lf 8523833435) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 14228168788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15369609413) (lf 53332555800609)) (node (node (lf 102815008776339) (lf 3350935) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834789) (lf 15033171985) (lf 33538661834789) (lf 33538661834789)) (lf 14832738501) (lf 61029942616163)) (node (node (lf 8264866511433774596240) (lf 3440941) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7010609527555859234970) (lf 105565599039546) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 134705007239381) (lf 68726792429613))) (node (node (node (lf 385055) (lf 974947) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 3309935) (lf 101716168319113) (lf 101716168319113)) (lf 9371810785588483047582) (lf 139103053766869)) (node (node (lf 100615582834835) (lf 141304224522429) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 17046741118) (lf 11745452199) (lf 11745452199)) (lf 15638143175) (lf 123709890896033)) (node (node (lf 4093878293) (lf 3326221) (lf 4093878293) (lf 4093878293)) (node (lf 9002857885867424645268) (lf 100065759117336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14966972619) (lf 7047274537)) (node (node (lf 15235063971) (lf 3359035) (lf 15235063971) (lf 15235063971)) (node (lf 35738221977645) (lf 131954281152576) (lf 35738221977645) (lf 35738221977645)) (lf 14967005335) (lf 139104127590605))))) (node (node (node (node (node (lf 286727) (lf 9298240007368015970476) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 3162431) (lf 15235113123) (lf 15235113123)) (node (lf 68723570810925) (lf 125358553464916) (lf 68723570810925) (lf 68723570810925)) (lf 1108007568621060294)) (node (node (lf 1695889) (lf 1007667) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 3482023) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1441187619047702560) (lf 139103322218709)) (node (node (lf 10671546515) (lf 1153060609204125884) (lf 10671546515) (lf 10671546515)) (node (lf 16040583343) (lf 11275395112) (lf 16040583343) (lf 16040583343)) (lf 14564335753) (lf 9445746397716005126304)) (node (node (lf 14832345243) (lf 3293455) (lf 14832345243) (lf 14832345243)) (node (lf 11437512780695877238806) (lf 123155503644696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 8781650092566125297862) (lf 132506789388457))) (node (node (node (lf 73733) (lf 132507192090831) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 3490127) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472861) (lf 131956428636256) (lf 139101174472861) (lf 139101174472861)) (lf 15101272217)) (node (node (lf 1204243) (lf 16980549861) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 3539325) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545760) (lf 69825498701903)) (node (node (lf 101715094462613) (lf 140203773386943) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 15301927012) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 15369789603)) (node (node (lf 10805829787) (lf 3195163) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 128654135607336) (lf 101717107974297) (lf 101717107974297)) (lf 6107603027) (lf 131407546245291))) (node (node (node (lf 1122313) (lf 13577312605488510992464) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 3318163) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956079) (lf 139654083887216) (lf 69823350956079) (lf 69823350956079)) (lf 121510733439131)) (node (node (lf 1220629) (lf 2023607) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 11274616837) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042086981) (lf 14967070879)) (node (node (lf 1269787) (lf 1157564759124345056) (lf 1269787) (lf 1269787)) (node (lf 12282405043) (lf 12080783412) (lf 12282405043) (lf 12282405043)) (lf 6241755205) (lf 125909316706469)) (node (node (lf 53330676293657) (lf 3326247) (lf 53330676293657) (lf 53330676293657)) (node (lf 94905178124558541550600218) (lf 102266795671606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 48933972369429) (lf 62129722712141))) (node (node (node (lf 1417349) (lf 141303419347153) (lf 1417349) (lf 1417349)) (node (lf 10920940892388331929608) (lf 3408231) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 140200686117023) (lf 68725987057749)) (node (node (lf 117110136316053) (lf 2072701) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 15301640197) (lf 7449485359) (lf 7449485359)) (lf 56630151012419) (lf 12986944728738332016672)) (node (node (lf 981871590655615122) (lf 3547567) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464594523139899412) (lf 1187942) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376005711) (lf 108203214782563847118798918)) (node (node (lf 2617548835) (lf 3375413) (lf 2617548835) (lf 2617548835)) (node (lf 855786745484361882) (lf 12483084346) (lf 855786745484361882) (lf 855786745484361882)) (lf 8117540287063797563540) (lf 132507057873069)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856929895) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 3440961) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557187757) (lf 138552693194836) (lf 106115557187757) (lf 106115557187757)) (lf 1108007568620961942)) (node (node (lf 1433759) (lf 13651140118577370775602) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 3506547) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 139103053717709)) (node (node (lf 1253401) (lf 2089087) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 12214919222) (lf 35737416605737) (lf 35737416605737)) (lf 1044953874094915720) (lf 6913040483)) (node (node (lf 12684861589) (lf 3195157) (lf 12684861589) (lf 12684861589)) (node (lf 105015777091735) (lf 131951596797976) (lf 105015777091735) (lf 105015777091735)) (lf 62128917192781) (lf 1925227))) (node (node (node (lf 1122437) (lf 140203773485263) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 3277139) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401697964) (lf 128658162139236) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14564368537)) (node (node (lf 5570207763) (lf 16443547829) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 3441023) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 12913153249393756454942)) (node (node (lf 119309428007063) (lf 1153061708313116862) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855234388183685070992) (lf 15704580202) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314784459) (lf 1876069)) (node (node (lf 10671579287) (lf 3211553) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703145) (lf 100067638165556) (lf 106115288703145) (lf 106115288703145)) (lf 6107586579) (lf 131407411962059))) (node (node (node (lf 6198790635083801870468) (lf 13577312604388730732592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 819747502366670982) (lf 3440993) (lf 819747502366670982) (lf 819747502366670982)) (lf 69823216705567) (lf 999920078253867162)) (node (node (lf 29139004497941) (lf 7919698008) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 12214255621) (lf 15906218155) (lf 15906218155)) (lf 13758931139) (lf 17114587295)) (node (node (lf 10404224882845128286226) (lf 1157563658807279808) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550856883) (lf 12483436602) (lf 12550856883) (lf 12550856883)) (lf 14027432139) (lf 130307497435301)) (node (node (lf 123705863954585) (lf 3457321) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559963) (lf 123157516910646) (lf 105016045559963) (lf 105016045559963)) (lf 48933972254741) (lf 59930565189677))) (node (node (node (lf 1679533) (lf 9445818464107210014928) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 3391851) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866543) (lf 68725718556701)) (node (node (lf 7822230218758660702340) (lf 1711436586065559612) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243495) (lf 15704342533) (lf 4228243495) (lf 4228243495)) (lf 1695943) (lf 141302345490653)) (node (node (lf 1286173) (lf 3227913) (lf 1286173) (lf 1286173)) (node (lf 134702859493557) (lf 16107315312) (lf 134702859493557) (lf 134702859493557)) (lf 7449862223) (lf 108203214782563297027211302)) (node (node (lf 3422871587) (lf 3506485) (lf 3422871587) (lf 3422871587)) (node (lf 35738222026781) (lf 139650460008506) (lf 35738222026781) (lf 35738222026781)) (lf 9003002018649834291348) (lf 139104127639757)))) (node (node (node (node (lf 1204359) (lf 69826438324327) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 3424579) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399665309) (lf 14630568026) (lf 103916399665309) (lf 103916399665309)) (lf 53332287332377)) (node (node (lf 139273) (lf 2007219) (lf 139273) (lf 139273)) (node (lf 58827831861283) (lf 3187075) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171377) (lf 9298167940976811344028)) (node (node (lf 48929945329673) (lf 14093884496544365527102) (lf 48929945329673) (lf 48929945329673)) (node (lf 91882494582086001678942224) (lf 12886007872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 50033081294923) (lf 7181492323)) (node (node (lf 1302559) (lf 3162391) (lf 1302559) (lf 1302559)) (node (lf 7010591510958326464662) (lf 100066832859176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16174948559) (lf 59930565173291))) (node (node (node (lf 73735) (lf 1080995317913600174) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 3490133) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298023808193998979228) (lf 15704342630) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 51133398278171)) (node (node (lf 10134659219) (lf 1040503) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 57349) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 119307280490633) (lf 141304359002305) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691421747) (lf 16912539772) (lf 3691421747) (lf 3691421747)) (lf 129207314768067) (lf 59930430971973)) (node (node (lf 14966579351) (lf 3522851) (lf 14966579351) (lf 14966579351)) (node (lf 864792845495992488) (lf 119858847760436) (lf 864792845495992488) (lf 864792845495992488)) (lf 14295916739) (lf 1071986469458690250))) (node (node (node (lf 368669) (lf 132507192107185) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 3309923) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405495) (lf 1810525)) (node (node (lf 86321931657363) (lf 8389615707) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 12885426181) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 53332690018385)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 14228267092) (lf 12550824083) (lf 12550824083)) (lf 14027432133) (lf 9003056068993060733092)) (node (node (lf 123708011454621) (lf 3244331) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911276699) (lf 131953610063926) (lf 105015911276699) (lf 105015911276699)) (lf 12544200348022960848916) (lf 68727060930637))) (node (node (node (lf 647185) (lf 9445818464106941382832) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 3309933) (lf 128105521160359) (lf 128105521160359)) (lf 7084410014100092207262) (lf 139103322218715)) (node (node (lf 30238650327059) (lf 141304224719069) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879702695) (lf 16912449541) (lf 11879702695) (lf 11879702695)) (lf 15637995717) (lf 123710025113761)) (node (node (lf 2214830101) (lf 3244301) (lf 2214830101) (lf 2214830101)) (node (lf 9002857885867424759956) (lf 17046839422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14966989007) (lf 57731273498665)) (node (node (lf 11208532131) (lf 3424567) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 125357211287616) (lf 68723570860085) (lf 68723570860085)) (lf 14967054487) (lf 132507057823917)))) (node (node (node (node (lf 1597587) (lf 69826438291503) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 3293509) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557138605) (lf 139652607492186) (lf 106115557138605) (lf 106115557138605)) (lf 15101272277)) (node (node (lf 1187977) (lf 1859795) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 3416479) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728417) (lf 1826911)) (node (node (lf 10330573015638421454856) (lf 141304358953151) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106114751783081) (lf 14630838362) (lf 106114751783081) (lf 106114751783081)) (lf 58829174300739) (lf 7181459491)) (node (node (lf 6375612447) (lf 3424537) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651826838) (lf 119858042454056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 132506252353741) (lf 109412288176133265261609002))) (node (node (node (lf 1122439) (lf 1974385) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 3277145) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244511) (lf 131957099724906) (lf 35738356244511) (lf 35738356244511)) (lf 104576584816600607743361050)) (node (node (lf 12013723795) (lf 8523800631) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 1089553) (lf 7315267629) (lf 7315267629)) (lf 15235375299) (lf 140202833862863)) (node (node (lf 7969822190145161576596) (lf 141304224686305) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959873587) (lf 10201735192) (lf 3959873587) (lf 3959873587)) (lf 1053962173263995074) (lf 13134568226422340206628)) (node (node (lf 35736342749209) (lf 3309861) (lf 35736342749209) (lf 35736342749209)) (node (lf 864792845361676440) (lf 128654940913716) (lf 864792845361676440) (lf 864792845361676440)) (lf 1728659) (lf 1071985919098699946))) (node (node (node (lf 1286289) (lf 141303419363537) (lf 1286289) (lf 1286289)) (node (lf 57727649128457) (lf 3424613) (lf 57727649128457) (lf 57727649128457)) (lf 106115691372719) (lf 53332555816989)) (node (node (lf 117108525670547) (lf 8523833403) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 14630469637) (lf 1433647) (lf 1433647)) (lf 15369674949) (lf 53332287299617)) (node (node (lf 120407194820755) (lf 3416479) (lf 120407194820755) (lf 120407194820755)) (node (lf 29140480991253) (lf 15033573472) (lf 29140480991253) (lf 29140480991253)) (lf 15906480325) (lf 57731273482279)) (node (node (lf 8265006124671624773776) (lf 3178801) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855787295844221098) (lf 116560715481146) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510599237781) (lf 110016382146554406048989228))) (node (node (node (lf 647199) (lf 974931) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 3342703) (lf 128105521160357) (lf 128105521160357)) (lf 9371806279240076607646) (lf 121510733455517)) (node (node (lf 10268893331) (lf 139104664527069) (lf 10268893331) (lf 10268893331)) (node (lf 12819226795) (lf 1187975) (lf 12819226795) (lf 12819226795)) (lf 15637995657) (lf 141302345441441)) (node (node (lf 6241361941) (lf 3162383) (lf 6241361941) (lf 6241361941)) (node (lf 1499191) (lf 102264782405656) (lf 1499191) (lf 1499191)) (lf 16040714443) (lf 7584161893)) (node (node (lf 11476983971) (lf 3391803) (lf 11476983971) (lf 11476983971)) (node (lf 35738221977629) (lf 138551351017536) (lf 35738221977629) (lf 35738221977629)) (lf 14161600663) (lf 139104127590573))))) (node (node (node (node (node (lf 286739) (lf 9298226494919463764140) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 3350935) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570810909) (lf 14227914836) (lf 68723570810909) (lf 68723570810909)) (lf 999917878626533526)) (node (node (lf 1302663) (lf 811091) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 3359091) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1441187619047604256) (lf 123709890928797)) (node (node (lf 12282159251) (lf 1153060608667254972) (lf 12282159251) (lf 12282159251)) (node (lf 8781505959783715651750) (lf 12080021511) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044953874766020804) (lf 9445746397715736690848)) (node (node (lf 10805813397) (lf 3326223) (lf 10805813397) (lf 10805813397)) (node (lf 11437512784544503480342) (lf 125354526933016) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1712209) (lf 15638241449))) (node (node (node (lf 172037) (lf 132507192090799) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 3178833) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971885) (lf 138553498501216) (lf 139100905971885) (lf 139100905971885)) (lf 1777817)) (node (node (lf 1543675923) (lf 16980549845) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 3359103) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595480224) (lf 69825498701855)) (node (node (lf 88520954929289) (lf 1153061708850118878) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607917) (lf 835591) (lf 132504104607917) (lf 132504104607917)) (lf 129206509478091) (lf 15772442819)) (node (node (lf 10805829783) (lf 3244315) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719529) (lf 131952670539816) (lf 106115288719529) (lf 106115288719529)) (lf 5704933443) (lf 130307900334283))) (node (node (node (lf 9739988966106397196292) (lf 13577312605488510992432) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 3342687) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956063) (lf 139654889193596) (lf 69823350956063) (lf 69823350956063)) (lf 121510733373595)) (node (node (lf 29138736029715) (lf 7919698008) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 11275378728) (lf 11879686315) (lf 11879686315)) (lf 11953868503918561476612) (lf 140202699612367)) (node (node (lf 50031738724379) (lf 1157564759124345024) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550840499) (lf 12214255633) (lf 12550840499) (lf 12550840499)) (lf 7315497029) (lf 128108474179749)) (node (node (lf 87045020344130017658339344) (lf 3375401) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 94905178115550791936065562) (lf 105565330604086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 51132995624981) (lf 62129722712109))) (node (node (node (lf 1679493) (lf 141303419347121) (lf 1679493) (lf 1679493)) (node (lf 10920940892388331913224) (lf 3424615) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 105015911309487) (lf 68725987057741)) (node (node (lf 117110136348821) (lf 68726792364093) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 15301910628) (lf 3154468903) (lf 3154468903)) (lf 1468229558381068294) (lf 12986944727638820388896)) (node (node (lf 981886983952629915) (lf 3383707) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1387141674136010772) (lf 15704342545) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7449747535) (lf 108203214782563847118798886)) (node (node (lf 2885984291) (lf 3391797) (lf 2885984291) (lf 2885984291)) (node (lf 1548349) (lf 128655343566906) (lf 1548349) (lf 1548349)) (lf 9003002018649834406036) (lf 139104127639781)))) (node (node (node (node (lf 1204357) (lf 69826572574827) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 3506497) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187741) (lf 139652204838996) (lf 106115557187741) (lf 106115557187741)) (lf 1108007568218308758)) (node (node (lf 1695903) (lf 2023669) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 3539315) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 139103053717661)) (node (node (lf 18143619768341) (lf 14093884496544902529118) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695672361) (lf 12482723847) (lf 62125695672361) (lf 62125695672361)) (lf 1044953874766020744) (lf 7181475939)) (node (node (lf 14832345237) (lf 3227925) (lf 14832345237) (lf 14832345237)) (node (lf 135802102669479) (lf 138548666662936) (lf 135802102669479) (lf 135802102669479)) (lf 12396716465226540220432) (lf 61030211084363))) (node (node (node (lf 1220741) (lf 140203773485231) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 3375445) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808194401697948) (lf 131956697071716) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15101272217)) (node (node (lf 3422773267) (lf 16443416757) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 3473791) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 15101321435)) (node (node (lf 88520954912905) (lf 1148553160883421374) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497320592) (lf 16107044871) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416439491) (lf 59930430972003)) (node (node (lf 12819095707) (lf 3244321) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703129) (lf 102266661453876) (lf 106115288703129) (lf 106115288703129)) (lf 12470404363979179180050) (lf 131407411962027))) (node (node (node (lf 237585) (lf 132507192107241) (lf 237585) (lf 237585)) (node (lf 819750800968704134) (lf 3490145) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823216672815) (lf 999920078253801626)) (node (node (lf 46732801155093) (lf 852056) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 12214902838) (lf 11879686309) (lf 11879686309)) (lf 14295802051) (lf 9371954918371161129118)) (node (node (lf 10404368998033204142098) (lf 3162371) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282388643) (lf 12885426193) (lf 12282388643) (lf 12282388643)) (lf 13758980293) (lf 9003074085041039229124)) (node (node (lf 123708011454623) (lf 3522857) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399648939) (lf 125356540198966) (lf 103916399648939) (lf 103916399648939)) (lf 12544200349672429731908) (lf 68726792478797))) (node (node (node (lf 918828892453732484) (lf 9445818464107210014896) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 3441003) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866527) (lf 105180088500219139439820828)) (node (node (lf 7822230220957683957892) (lf 14020088513050138345532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 15704563818) (lf 7449468967) (lf 7449468967)) (lf 13893165251) (lf 123710025212065)) (node (node (lf 2214830107) (lf 3293449) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 16912449553) (lf 103915996881045) (lf 103915996881045)) (lf 100949364644900102929465414) (lf 1908841)) (node (node (lf 6644097059) (lf 3522869) (lf 6644097059) (lf 6644097059)) (node (lf 68723839311931) (lf 116561118134336) (lf 68723839311931) (lf 68723839311931)) (lf 14967054547) (lf 139104127639725)))) (node (node (node (node (lf 1335431) (lf 69826438324303) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 3490115) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021045) (lf 128657491050586) (lf 139100906021045) (lf 139100906021045)) (lf 5973385241)) (node (node (lf 270353) (lf 2023651) (lf 270353) (lf 270353)) (node (lf 10994520702001000833058) (lf 3219847) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 9298167940976811278492)) (node (node (lf 10330320810210796666888) (lf 14093884494345342271550) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 91882494649641645491191824) (lf 14227767303) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 50032947060803) (lf 6913024067)) (node (node (lf 2214846491) (lf 3211543) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925158) (lf 102265856147496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 132506252353743) (lf 61030076801067))) (node (node (node (lf 188423) (lf 9372026984762365821102) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 3539285) (lf 56628540153895) (lf 56628540153895)) (node (lf 1564735) (lf 16107044966) (lf 1564735) (lf 1564735)) (lf 52232909905995)) (node (node (lf 10403094675) (lf 974951) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 1105925) (lf 3020251173) (lf 3020251173)) (lf 15235326147) (lf 15101321423)) (node (node (lf 119309428007061) (lf 141304358904033) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959857203) (lf 17046683655) (lf 3959857203) (lf 3959857203)) (lf 981897982156300482) (lf 59930430971941)) (node (node (lf 14966841503) (lf 3178789) (lf 14966841503) (lf 14966841503)) (node (lf 864792845495992472) (lf 123157382692916) (lf 864792845495992472) (lf 864792845495992472)) (lf 14295916691) (lf 1071986469458690218))) (node (node (node (lf 630813) (lf 141303419363561) (lf 630813) (lf 630813)) (node (lf 57727112241189) (lf 3342691) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405487) (lf 53332555817045)) (node (node (lf 99516071190675) (lf 8389615675) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 12885991488) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 53332690018337)) (node (node (lf 120407060603027) (lf 3227907) (lf 120407060603027) (lf 120407060603027)) (node (lf 6863008549520194945170) (lf 14630469649) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14832771277) (lf 9003074083391570215076)) (node (node (lf 123708011454617) (lf 3260715) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911211163) (lf 138550679928886) (lf 105015911211163) (lf 105015911211163)) (lf 121510330785941) (lf 68727060930605))) (node (node (node (lf 253959) (lf 9445818463007429755056) (lf 253959) (lf 253959)) (node (lf 128104447402121) (lf 3342701) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588751548590) (lf 123709890977949)) (node (node (lf 10256524826167014998022) (lf 141304224653533) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819243183) (lf 16912523388) (lf 12819243183) (lf 12819243183)) (lf 13356277897) (lf 141302345490593)) (node (node (lf 4093911069) (lf 3260685) (lf 4093911069) (lf 4093911069)) (node (lf 9002839869819446395028) (lf 92369177608216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16040730831) (lf 7584161895)) (node (node (lf 11476967587) (lf 3473719) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 12885737536) (lf 68723570860077) (lf 68723570860077)) (lf 14564253847) (lf 139104396091597)))) (node (node (node (node (lf 1597603) (lf 110620845065368920025317422) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 3342661) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557138589) (lf 125359358771296) (lf 106115557138589) (lf 106115557138589)) (lf 1777877)) (node (node (lf 1319057) (lf 1859763) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 3441021) (lf 102815948431523) (lf 102815948431523)) (lf 141300197630113) (lf 53332690034767)) (node (node (lf 10330573015638421438472) (lf 141304358887647) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 132503030849705) (lf 15033171975) (lf 132503030849705) (lf 132503030849705)) (lf 58829979639883) (lf 106993846205060452603936802)) (node (node (lf 4228112411) (lf 3490073) (lf 4228112411) (lf 4228112411)) (node (lf 9076653868811560468630) (lf 123156577386536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175079633) (lf 109412288167125515646877738))) (node (node (node (lf 1237127) (lf 62129856946281) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 3359067) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956091) (lf 138554169589866) (lf 69823350956091) (lf 69823350956091)) (lf 104576584825607806998102042)) (node (node (lf 12013756563) (lf 7986798647) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 1187973) (lf 4094009381) (lf 4094009381)) (lf 8338874188302428700867) (lf 140202833862815)) (node (node (lf 7969822186296669536392) (lf 141304224686273) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405347) (lf 11274616849) (lf 3691405347) (lf 3691405347)) (lf 1053962173398212802) (lf 13134550210374361710628)) (node (node (lf 53330676293663) (lf 3162407) (lf 53330676293663) (lf 53330676293663)) (node (lf 1531963) (lf 131953475846196) (lf 1531963) (lf 1531963)) (lf 14698569923) (lf 1941613))) (node (node (node (lf 1417361) (lf 132507191877809) (lf 1417361) (lf 1417361)) (node (lf 10920688686960707141640) (lf 3457381) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691372703) (lf 68725718605909)) (node (node (lf 117110136283283) (lf 8255266907) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 14630821978) (lf 3288719403) (lf 3288719403)) (lf 125908377247941) (lf 12986944728738600517712)) (node (node (lf 120409073901723) (lf 3449251) (lf 120409073901723) (lf 120409073901723)) (node (lf 1387141674136125476) (lf 15301640209) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 15906611405) (lf 61029942616103)) (node (node (lf 8265006124671624741008) (lf 3211569) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844221082) (lf 119859250413626) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330671253) (lf 132507057873125))) (node (node (node (lf 9961593105864873607174) (lf 974899) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222793) (lf 3408241) (lf 101716705222793) (lf 101716705222793)) (lf 1581121) (lf 139103053766861)) (node (node (lf 100615985504407) (lf 139104127525053) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 10200743943) (lf 16040452267) (lf 16040452267)) (lf 14564335813) (lf 9445746397716005191888)) (node (node (lf 10805813403) (lf 3211535) (lf 10805813403) (lf 10805813403)) (node (lf 30239992635415) (lf 105563317338136) (lf 30239992635415) (lf 30239992635415)) (lf 14966972615) (lf 7047258153)) (node (node (lf 12013854883) (lf 3440955) (lf 12013854883) (lf 12013854883)) (node (lf 68723839311925) (lf 139650862661696) (lf 68723839311925) (lf 68723839311925)) (lf 16577716423) (lf 9298240007368016167116))))) (node (node (node (node (node (lf 548883) (lf 9298240007367613317292) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3375425) (lf 1351717) (lf 1351717)) (node (lf 95509714830349899919622172) (lf 128657088397396) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1108007568621060246)) (node (node (lf 1433735) (lf 811059) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 3391859) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1441187618913386528) (lf 139103322218701)) (node (node (lf 12282224791) (lf 1139544861982818492) (lf 12282224791) (lf 12282224791)) (node (lf 1450033) (lf 12080701492) (lf 1450033) (lf 1450033)) (lf 972891882010476680) (lf 9445746396616225063072)) (node (node (lf 12684894365) (lf 3490067) (lf 12684894365) (lf 12684894365)) (node (lf 93696104730988573316399126) (lf 10201382936) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 53331750412365) (lf 16175145129))) (node (node (node (lf 303109) (lf 140203907735759) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 3211601) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971869) (lf 139653010145376) (lf 139100905971869) (lf 139100905971869)) (lf 15101272277)) (node (node (lf 1812111379) (lf 16980549813) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 3383707) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933327044768) (lf 69825364451407)) (node (node (lf 101715631349911) (lf 1153061708850118846) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607913) (lf 1106022) (lf 132504104607913) (lf 132504104607913)) (lf 120410282221763) (lf 15772442787)) (node (node (lf 12819112095) (lf 3277083) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719513) (lf 138549740404776) (lf 106115288719513) (lf 106115288719513)) (lf 5704933395) (lf 130307900334251))) (node (node (node (lf 9740061023700435124228) (lf 13577312605488510795824) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617059360931) (lf 3375457) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 120410684874907)) (node (node (lf 29139004465171) (lf 966760) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 12080021509) (lf 11611234469) (lf 11611234469)) (lf 11953940565910645915652) (lf 140202699612319)) (node (node (lf 50031738740763) (lf 1157564759124213952) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170915) (lf 12215001142) (lf 12148170915) (lf 12148170915)) (lf 7315628109) (lf 134706081079493)) (node (node (lf 87046200935750735069642768) (lf 3408169) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 94905178124557991190806554) (lf 116560447045686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 46734814781461) (lf 68726792478821))) (node (node (node (lf 1417373) (lf 132507057660081) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 3457383) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309471) (lf 68725987057693)) (node (node (lf 6641530511650192507012) (lf 1711436586065690716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 835589) (lf 4228243499) (lf 4228243499)) (lf 13893165251) (lf 123710025212121)) (node (node (lf 981886983818403986) (lf 3178761) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 99517816152213) (lf 15704662122) (lf 99517816152213) (lf 99517816152213)) (lf 6375989323) (lf 108203214755541699262988326)) (node (node (lf 6644080675) (lf 3424565) (lf 6644080675) (lf 6644080675)) (node (lf 35738222026805) (lf 131953878499386) (lf 35738222026805) (lf 35738222026805)) (lf 9002984002601856041108) (lf 130307900350669)))) (node (node (node (node (lf 1335429) (lf 69826572574823) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3522881) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472891) (lf 123159932829786) (lf 139101174472891) (lf 139101174472891)) (lf 1777753)) (node (node (lf 1695919) (lf 2007267) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 3252619) (lf 58827831877675) (lf 58827831877675)) (lf 106115691323553) (lf 9298167940976811344076)) (node (node (lf 48930482233367) (lf 14093884496544902529086) (lf 48930482233367) (lf 48930482233367)) (node (lf 62126769446957) (lf 12483354682) (lf 62126769446957) (lf 62126769446957)) (lf 1044953874766004360) (lf 6778806339)) (node (node (lf 14832607389) (lf 3277077) (lf 14832607389) (lf 14832607389)) (node (lf 105015642742935) (lf 139648178307096) (lf 105015642742935) (lf 105015642742935)) (lf 14027448525) (lf 61030211084331))) (node (node (node (lf 1351813) (lf 1144046262788374734) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 3391829) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401632412) (lf 138553766936676) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1794139)) (node (node (lf 5570256915) (lf 1135041811574325428) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064430763) (lf 3506559) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97322144410151951708749891) (lf 123710025195727)) (node (node (lf 119307817394325) (lf 141304359002353) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497287824) (lf 16107233392) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129206509461699) (lf 57731139264549)) (node (node (lf 14966579355) (lf 3277089) (lf 14966579355) (lf 14966579355)) (node (lf 101716973658265) (lf 105565196386356) (lf 101716973658265) (lf 101716973658265)) (lf 1745107) (lf 131407411765419))) (node (node (node (lf 368657) (lf 141303419363565) (lf 368657) (lf 368657)) (node (lf 819750800901554310) (lf 3514795) (lf 819750800901554310) (lf 819750800901554310)) (lf 69823216672799) (lf 990912328639266970)) (node (node (lf 46732801187861) (lf 8523849851) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 12482723845) (lf 12685025453) (lf 12685025453)) (lf 15369543875) (lf 1843297)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282388627) (lf 12886089792) (lf 12282388627) (lf 12282388627)) (lf 14832738507) (lf 9003074085041039229092)) (node (node (lf 106113677893785) (lf 3162411) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399583387) (lf 12214648886) (lf 103916399583387) (lf 103916399583387)) (lf 12544200349672429731860) (lf 68726792478765))) (node (node (node (lf 253969) (lf 8892402629997261095088) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 3457387) (lf 97318121824393) (lf 97318121824393)) (lf 140200551833775) (lf 123709890978005)) (node (node (lf 1237015) (lf 1711436585126035516) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 16107044869) (lf 7449600047) (lf 7449600047)) (lf 14027382981) (lf 123710025179297)) (node (node (lf 1946378261) (lf 3178765) (lf 1946378261) (lf 1946378261)) (node (lf 6936804533563976614036) (lf 16912621692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14027448523) (lf 62129454243941)) (node (node (lf 6644129827) (lf 3359031) (lf 6644129827) (lf 6644129827)) (node (lf 33539064504365) (lf 119859653066816) (lf 33539064504365) (lf 33539064504365)) (lf 14564352151) (lf 139104396091621)))) (node (node (node (node (lf 1597575) (lf 69826438324271) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 3539267) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021037) (lf 131956025983066) (lf 139100906021037) (lf 139100906021037)) (lf 6510288921)) (node (node (lf 401425) (lf 2023635) (lf 401425) (lf 401425)) (node (lf 10994736874783114616866) (lf 3375485) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 9298154428528259072156)) (node (node (lf 10330573015638421454868) (lf 115457101795695841518534718) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106114751783085) (lf 14228185172) (lf 106114751783085) (lf 106114751783085)) (lf 58829979623499) (lf 6913024035)) (node (node (lf 2214846487) (lf 3227927) (lf 2214846487) (lf 2214846487)) (node (lf 9076653869361651925142) (lf 105564391079976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101206733) (lf 58830516477995))) (node (node (node (lf 319495) (lf 1144046262788145326) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 3178841) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356244535) (lf 16912449638) (lf 35738356244535) (lf 35738356244535)) (lf 104576584825608357357961290)) (node (node (lf 14161191059) (lf 974903) (lf 14161191059) (lf 14161191059)) (node (lf 7315234859) (lf 1089543) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 17114603743)) (node (node (lf 6789122479188201341064) (lf 141304358904001) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 17046757502) (lf 3557187619) (lf 3557187619)) (lf 1053955576194228418) (lf 57731139018789)) (node (node (lf 8191210140627843104918) (lf 3195173) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 833265998702641304) (lf 125356405981236) (lf 833265998702641304) (lf 833265998702641304)) (lf 1794259) (lf 1071986469458493610))) (node (node (node (lf 630829) (lf 132507192074449) (lf 630829) (lf 630829)) (node (lf 57727649128487) (lf 3375461) (lf 57727649128487) (lf 57727649128487)) (lf 106115691405471) (lf 53332555817037)) (node (node (lf 117108257235091) (lf 8523833451) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 14227767301) (lf 15906349229) (lf 15906349229)) (lf 14295867589) (lf 53332555800657)) (node (node (lf 120409073885339) (lf 3260675) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 14630920282) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 9003074085041038983332)) (node (node (lf 7084274890716363292816) (lf 3309867) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 102816351084699) (lf 139650191573046) (lf 102816351084699) (lf 102816351084699)) (lf 121510599237829) (lf 68726792429645))) (node (node (node (lf 385031) (lf 1007735) (lf 385031) (lf 385031)) (node (lf 97318121808009) (lf 3285391) (lf 97318121808009) (lf 97318121808009)) (lf 9371810785588751548574) (lf 121510733455565)) (node (node (lf 10256632915856606773254) (lf 141304224653501) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16040468655) (lf 17046683653) (lf 16040468655) (lf 16040468655)) (lf 14027382921) (lf 141302345474265)) (node (node (lf 6241394717) (lf 3293453) (lf 6241394717) (lf 6241394717)) (node (lf 9002857884217955877012) (lf 98966247473176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 13893198023) (lf 62129454243881)) (node (node (lf 12013838499) (lf 3522871) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860061) (lf 128655746220096) (lf 68723570860061) (lf 68723570860061)) (lf 16577667223) (lf 139104396091565)))) (node (node (node (node (lf 873787397950718084) (lf 110621361574202983892762670) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 3211591) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472885) (lf 15033221216) (lf 139101174472885) (lf 139101174472885)) (lf 14564368537)) (node (node (lf 1450129) (lf 1728691) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 3473789) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 69825498701915)) (node (node (lf 88520954929301) (lf 141304358887615) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607919) (lf 15033491552) (lf 132504104607919) (lf 132504104607919)) (lf 58829979607107) (lf 15772459235)) (node (node (lf 6375596059) (lf 3522841) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719541) (lf 125355600674856) (lf 106115288719541) (lf 106115288719541)) (lf 8855446076609906966672) (lf 109412288176132714901618730))) (node (node (node (lf 1368199) (lf 62129722695729) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 3391835) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211743) (lf 139653681234026) (lf 35738356211743) (lf 35738356211743)) (lf 122610379350219)) (node (node (lf 14161240211) (lf 2089207) (lf 14161240211) (lf 14161240211)) (node (lf 7315234853) (lf 10200743941) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 14967070927)) (node (node (lf 7969822190145161576584) (lf 141304224555201) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405331) (lf 11275477032) (lf 3691405331) (lf 3691405331)) (lf 7315497035) (lf 13134568224772871192612)) (node (node (lf 35736342732825) (lf 3211559) (lf 35736342732825) (lf 35736342732825)) (node (lf 94905178124558541550665770) (lf 138550545711156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14698569875) (lf 62129722712165))) (node (node (node (lf 1679505) (lf 141303419347177) (lf 1679505) (lf 1679505)) (node (lf 10920940892388331929636) (lf 3539301) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 140200686117047) (lf 68725718605901)) (node (node (lf 99516339658901) (lf 8255266875) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 15033171973) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 12986944728738600517664)) (node (node (lf 120409073868947) (lf 3482023) (lf 120409073868947) (lf 120409073868947)) (node (lf 1387141674136125460) (lf 15302008932) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 8707854109071898132676) (lf 61029808365607)) (node (node (lf 8265006124671490523280) (lf 3244337) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855787295844155546) (lf 123157785346106) (lf 855787295844155546) (lf 855787295844155546)) (lf 134705007206549) (lf 139104396091627))) (node (node (node (lf 1302673) (lf 1007715) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 3441009) (lf 128105521225897) (lf 128105521225897)) (lf 35738221944865) (lf 139103053766813)) (node (node (lf 10671562903) (lf 1153060609204256988) (lf 10671562903) (lf 10671562903)) (node (lf 12819226791) (lf 10201653272) (lf 12819226791) (lf 12819226791)) (lf 14027366537) (lf 8302034753247350751392)) (node (node (lf 10537361557) (lf 3244303) (lf 10537361557) (lf 10537361557)) (node (lf 11437512784544503578662) (lf 116558433779736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16040714439) (lf 7584161833)) (node (node (lf 15235080355) (lf 3522875) (lf 15235080355) (lf 15235080355)) (node (lf 68723839311917) (lf 119860995244116) (lf 68723839311917) (lf 68723839311917)) (lf 14966907031) (lf 9298240007368016167084))))))
set_option maxRecDepth 524288 in
private def p2434713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c4964c87993230941eb8c85054e0aa41508b5b163e2b8446c8c9b181e14cc298852b190e007c048806d02be0d4c33f8c9e99330f5c64282a705520a845ad8b1f15c2233c4698c27181e14cc298852b190e007c048806d1932057c1a9846d031e0f7264fc3dd036a192a64cc3d7190a0a9c1548b5b163e2b8446788d3184e303c2998cb3003e323e0af864a98eb115c1ee43d7990a0aa458f8ae118ce0f5a52ec95f14b923c611a837e87af321415382a116b62c7c5708c9f07ae309c46788d9184a303c0ae815f02ae024464787eb00da1ecc33e85810c910f5e64f8c85054e0a845ad8b1f15c20f5c61288d3181e05740af815719663264647806d0c921eb62ae87b287af321464f83d5194a0f5c3d688f1120e1f7c62d48f1911a23c449347ad87ae321465287a318be24121ebcc85193e0f541eb8ca516b62c7c57081830fd632dc3d68c99035e32ec4468c749977240448c88a0996f32145ad8ae103060f543f582a7163e1ecc44a8c8f125a05643648090993f32946428b5b163e327c3288c0f11b2234c6138c25196e32ec65f888d11e6249265fccbb163e2d6c6428ca5193e194460788d9184e234c6128cb7197e23d4660c8bf124932fe6528c9f0ca2303c46c8c2711a6309462e8900997b318c6114cbb993e194460788d9184e208462d4cb98c1e180a65bccb707ba224c44c89070f4624b265bc3d108da326465a891b11e2241c3d388a091e3223c47887b2996b240c4468924993f321415082a9054e327c60788d3184a329446c8c27196a32dc3d987df18461f9460e887718b132de3d18923123a0f744498900996b223c44e87a7120224841ee4cb187ba22644934c9f96b62c7c570864f1966309c4678c25193e19fc0364ca5990a0a9c1548b5b163e2b841e78ca5184e32c461288d3181e321c3288cb38d8e1b140484cb1994a309c64283c916b62b846538ca3125e20844938cad912a1eca652cc85079e0aa41508b5b163e2b8446788d9184a303c20c806d193f19f43278c878b7e16f400f4c8596b62b846428c87113622741f08c9f194a309c46788d9184a303c20c84170c9e32a633e806c994b327c6428c87113a0f841f1889b16b62c7c570846d08d6326404887b7194e30944698c0f0d8a194264fcc85190e22741f083e316b62c7c5708c9b184e11b423580910a4a14c464f4c87990a2d6c58f8ae1190e309c6568c990f7632941f083df06a20d4c654801e994b2c7c5ad8c87184e32b464c87bb0f6a32145708ca7194a30944698c0f0a6202442358c9d07c532b66438c27190a2d6c58f8ae108da0f7c1f1889f06a20d4c00f8ca50f72329c61288d3181e1b1c3284ca788321faa652cb5b15c214cc2948c9f981e234c6128419082e01b2643cc8516b62c7c57088cf11b230946078c870a66326c1f08c9d86a20d4c00f4c9b919e309420c8c9e990f1ee43f584190cfe0f8444f864e990b2d6c58f8ae1190e0604642815d02be323c64a8c99184e233c64f8c250fd6327264ac7b50f760b5c2a8806c990b321c0c08b5b15c2303c64288d31929321e5ad8b1f15c2321c0af80b906a602fc0a98159181e0f6c46c88d3194a309c612846b0fd6024464e87b50aee15e444a860c990f2d6c58f8ae1191e321c0ae81571936007c1a883db194a1ed43dd87eb0a62309404888cf194d321e5708b1f191e21dc60788d3184a32b400f835107b6329464387b4995b32b40b18183181e234c6128ae1163e323c65883db194a32a43dd4cb190ee224c4838c878fbe1f946434caf98b23072656cc0f11a6309446c8c2715c22c7c647887716b6053c3f587b51042315e62b8c2299372d6c58f8ae102ba055c64885330fd61eec61288cf193532ae17f820499532d6c58f85330a5e303c04888d9194f11ac6134ca5835a2d6c58f8ae106060244415857b184e327446788d9184a303c0ab87ea990b303c4698c2511b2309c64e8b5b163e2b840c0841700da14a42a78525190a056400f87270f6a2084651cc23183e21dc650c775118d321660788d3184a2364613887716b62c7c048882d0f6a223c38f88ff183a24bc6424c9f96b62b8446788d9184a303c20b852b00d932765ad8b1f15c21ee43db87250e4e007c0af8159181e236464dcc27193320b44158090992f25f44a9c05912a625c264ac7eb1849324e4058764929b25340054c918e4a14cc3dc4c8f8e4a1c9c00f4c8d801601644a68a9312dd322e55389ee99131dec39d4a25944a25ea641c87702ae2d6c5708c830aa201b43fd87f7190f3074642cc591845320e46b8c270d821922512ca9314491fae3f687eb00d9320629886c50c9131fe452890698fb0d1420483dc98f722ec223890e98f30ff44744c77914630744638771183d139e273852d097931ce448888d11ae23746138c0f0d8a31cc2bd86510c920f5463ac8f3125131ce448888d124a24b447983d50c9531c6005807d12a22a544be4c6f92fa01f2636c95d153931ae45b88c898d30ea409f4c678b7216ec00f4c6582021822631c77518c322d44634c5f926231764978c5b9846315c45a8c1e98b31dec4634c5798a6231a1b3c21f06920d9c00f84d50bcd315607185e698a71dd460f4c518eea2312627cbb90eea2ef2626cc050eea3022625c4db0bc131266248c290eea30b2624c7710ef630d2623c02d016a05fc0b0807f00d9) (q (ReplayFast.packedGroup 6 0x36b645a8ce09b570cd41f3835c92df25bc02c4da998d62d1a6d3cd2b16e5253e06685ce929b253c4a64da58c421a626d1c3fd11d533ee066835e94f316dc67d481d80fa20744c18a4314f1368614782930c7218dc0a281490a3e145c646442d8966153426f442b885a019c2154d9f8b62192a67bc8a5127a367466a87f519ed3676452890312021a3469a4d378b3634da05dc0bb021133562118cd49b370e941ca4d959b2a366634387f911fd365667c8d949b2f074c34487009b2b23fc480868919a9364e64185349b232494494846307ad363e2ae806d0d1220126c6c55909bd36266c487f70fea32a40368d8b8846240a6c4c8ff12021084654c67f1951361e413859310e5361622f89289b070ec40ea813e9b0318b43824d7f883e0dca679c61f19e5347e0c4855d1a3d35f626787529af723646ac4d7984820a1a6bbc243073135d635a84eb0c1535ce30788cc9ae31db44634d6f916e231a6b6caeb0f8e2b8a6b5c8b51ad31dc44634d6785a601b26b2c60f1191358e3be88c69ac31dfc4634d5f91ce35766668a969ab72a9c52b4d59917611044884d57912a223411287830e9d355638f87b49aa71c7c4504d51916623122b2c8ab044a1e0c38f87dd0e9d158e2b1856499bf0eac66f4985868a10241b8495980fa25644c24d4f87e60f026a6c89d0f6934862db8d20945f28bc54d8a48903322e440c890c9a971fc40364d498ef2231a6a3c41f120527364b189cc9a8b1dc46a1c8b3118d35063ee886e93932a444e44d3f86ca34f663688ea9a77136c3a64d398fea21d269bc7f110e934d63fa8d1e9a67230422f8cec98db31b44f34d3198da28c2697c70b0ecd340e2298d029a5b0d2c23483dc99eb009c0128cf49a5722cc4644d29921a33345234d2785fe0242692c9e5141115962b2890c93cb2a6c4f24d238c42181a690c6ad0c0d296654d8a589a3f1fdc036499d949e267268ec8130ed5346e3408d1989ae178268bc9ef154e281a68acd1118b9344e4ed89a195262682688c75d118d343e0da84789a1b24442b5890e9a1722ec4644d0980fa05344be89a3952a268a683c327094d341620a83dc9a070d2c1cb4d0189ba01b267fc77f1199272e1f688ea92bf257c4e54cfd9116278c5538a8499f71afc298865089a313442f04cf98ff601b2673c8bf19cd338e45a8ce299ef1a2c47f4a9995362a6267ac33506c133ce2d7860892b7256c5314cf18d3e2442677c69b0c0d33b61a1839f072d33ae3108ce98b3a1c12673c5af0c361adc3034ce5916a2322671c779119533863b888ca99bf0c9c2544cdd90ee232266dc3e7077d3366299865099af258c4f64cd5884201b2519c34307420e624b0c9611465334e1b08a33149e27aa668ca9b145d333e52e89e8999b2a9c5524ccb8d821832664c65911d52ad655a8021069e0d3400f49c1951e2702663c3bf13f325944fc4cc5926623fa661c781197f136c2874cbb8fca240265cc5af0c3a182265bc5a315ad32d64538933083e24024eaca7713a932ce19a83f306b929865538a60995f15640364ca38e161cea641c54f195d04361998aa5155625944ae89e3140e27cc1af8483021a0e02639c7530e9e156c3f9806c87af15fc1eb4c5f85521eea62ec8b3121d246638687c70f310f5e181809087a70f5c61088d111ae309461383d3123231746398c5f196931ce62e891907a60f5c61088d7184e234461288dd181e2d6c58f8ae10832105c0368c830c96193444b852318e624b2641c3d7184223446128c5d1232235c61383cb125624bc6514c5d87ae308446b8c2711ba1b0460749c594c22a9c4e2491987ae308446b8c2712322c7c5ad88dd181e32cc4148ca292330f4c1eb8c2111ae309c4688c2511ba303c5ad8b1f1232247c639857b0c92193444883cb120524661e983d71842237460789190af6314e2db864892330f4c1eb8c2111ae309c4688c2511ba303c5ad8ae11906314c20c806d18ba223444b89190c9232be2a888fe98bb0f5c61088d7184e23446128c5d1251315e2db864a98a70f5c61088dd181e2d6c58f8c5307b60f7417e8c5699070f5c61088d1184a23746078b5b163e105c62983db07ba0a6462bc15d0121314e1e983d71842234461288dd181e224c44f89071906192a1e9c3d71842235c61388d1184a23746078b5b163e2b8433e867f00da105c629889907a631cc6578c57125132be659864105320f7a639c46d08d6024262bc3d71842234461288d718be309a1e9cc5306a62c7c5708351003e227c44c83d71842237460788d1184a235c61386c50a5a19441e98c5f1251314e1eb8c2111a2309446e8c0f0cfa2d6c570867f00da105c46b8c2710ee2c7c62b83db07ba0b2c14c864302ba19040488c73120224bc61188bf125a15fc6298cb91189315e1eb8c2111a2309446e8c0f0cfa2d6c570867f00da105c46b8c27163e11b42358091196622fc62b4ca59146326639188a098ef209c497892498af234461288dd181e19f45ad8ae10cfe01b446b8c2710ee315c4928827184631dc43b89010ff632ba643c37f0eca32164fa8a679506299a62bc92f18ad23ce103875487af32646128c87184e32141eb87af0f620a9c15482a116b62c7c57088bf18ce326c04885770a5e15e4306801f125a249405d80fb08b2228429280b301720f240ee88f3032201b264dc8bf08da) (ReplayFast.packedGroup 6 0x32845b580a1013e016c02f8afb16961a644a08b4f1a2a2a5c5538aa5118e31746da876d0ee220245b38d4116bd345646788b30ca6239c6d187bd1686231c3b8877916be355c59f4b4b96c637945b988b31b5d2bee1b385b70dce36ec30349f796c62d1c6f28b7316de233c4598ca116d60d9c2db86e7010201fc3298da91cc62d3c23c89470dee181c68a88b3168e397c5a588cf0142027c47388eb1b461ef41f28b4315f639941c289f714222ac44638c5d0eda3772732cb63013e026c1178235167e0ebc3c382889cc737945b988b319422dac02d805f1cc136a66f28b73116632845b5805b00be36a4730c9410d3236be6d288c69b5336a43078b471bca2dcc5b788cf11660d9c040807f0ca62d3c23c89470cde2d4c30a8b3b1cbe2d2c6d783e511d6345654e8a9715222a9c4f98aa51a2a0e1272fc9cb0676390654e8ded070136be44c888d112a37945b988cf11660d9c050809d0136016c55e865307ba057c463876d0ee21de42868b5f167e18046d780ed0271384e50889f69c1337941b3867316b619e47048b529bcb32845b583671c2619cc33c892f1bca39045ad4e139c2632845b586e70142027449a8e5d8c421c12709c05b00be1a647058e129cb7006c05c8dd69c172d8c6d2c77116be18747054ca1994218746d24e5991ae243a72bc0bd02c136961b38da50ce62d6c5a98b6318a322d46284e55874a12a2729c76d11993696650805b00be3692726c34311562282650c3670b6e1b9c69d8ca11186181c0808b3b16c622d47268df916a539361b3866f16b6185c4624ca1968e22dc6504e419c5a2d4a57dc07f15f6042405d8e3981720f72716c6111199378e1aa88a086cf384c1b38de29c27384c46343679c820d9c02d805f0d2e384c71c4daf813e026c112874f05160a143de83a1045e239c5a38a9d1bda36ba705c76d197d381621a8441087a382a1b3c3671c5a2dac3c08e049a771dd45b14cbf8142026c65f4a8195062a021b3cd3b1c9a020404183670fca20ca726c08101061c7c41943679a76390437380a1013a020402d808300be20dc1b3869112621c121b3c0831a76020441b8e4106cd37ae45f860286cf228c55e8afb117e16bc26d88a10e9a1d541b387851bd534ee4518e410dce028404e805b00be1fbc726871f1ca21a443c08d3a9ca324ec3824e4f967e0ebc5a14e4d8fde028404f8081010620e44978e449c9716bc3014e418c423902724c43d121d391e1f3833506bd39163c088749c871c3439d497f92fe01f2720c05b00be18743484e3f8fde37526f2c0a1013e1db46f24e3d92663612526ca4f149938ee46887c111cd38c600d815f1bad25764ae80c313ce0d7a715c37306ee08941dc4e238c2e31aa70cc8bf0c0d385646a83f311d5272e46a89ca8dcf38647158e151c462dbc5b986e70d36194c30e8e3116d6316471c8b5e9c6335c446780a1013e38c271cc0a10136231c3b68cbe9c6f0d141ee4e199c2a1bac5ad8e2b1c461b9c4a38e191192231c307861716760ec459f8e358142026c3b6877d0a1e136c5af4e199c563862719cd5d11d538c643a88730f7a20244738e2f9aba2432716cc6316c532866508b629c5738544598b729c531b7c4758e2795322922711c6e7010601fc33c86830d9938567098e149c33388c373861d0142027404d8e189c2b35c470a4e2590161c4c3b14e239c2e2cea70ace1516d61b9c050809b0c3a143c26d8c5916bd3886199835c9c3f10d44934ddb89c2376a70ec0dd06ed385602d805f0d6e1b0434a80a1013e24bc70a88751c2635c270dc10119e538567098e149c3304fc0a085ff0bba141a70bc6171191385602d805f0d6e1b0434a87ef16be35a45b14e13916a2d8a708c4bf0bcd383e6f488a09ab7083c65149ef9ab627ba373c05f00b61b9c35b86c10d211b9e5a986e71c122d6a706c6111189382e5a58b4706960f72704cb731c0f22cc7004e058142027c43988f510dd380e45d8e018c222322628c61118a137fe066836092b708d4445876512b62a1a6fec37f1bf72aac6f6ca9113e52996555896595222992373cb5316e61b9c6f68b4f1bf62cec4598dfd118d172e4458a8512ca278c52b83610b961cf26fec0a101361db428685ff16c6360c3bc8b3e9bf722cc6f94df782020e9c09f4ded91661ab45ab88d916a6168c37586e71bda1a6c32980a1013e37dc4b28a3d154a18e46ac890d1222050c5a38809086a10f45a5834b07ba23f44388b6b101e2d8a6fcc615119537de6f88a2d0142027404d88c70eda143428785ff097e04e406185d29beb040409f4df38c2a23226f8c8c90c2a2cea6f7c05b157a040408280e89bdb017c02d86990d5a1a5a6f5c05d157a07dc1144de98032006c3944de7897212d42844de590ea1fbc6f1cb630ee22d7a6f0c31104c5377e05f81629bbb20244374ddb90121d8a6ecc77b1199375e29b86509bab24bc4804ccb917e332a6e9c92f11fd374639488a09b9f2ac4507c48312c7258c5074dcd90261d8a6e5c33b0701372640987649b8f0e7c2544dc58efa23326e1c6530bd1370621b83809b7f23443e388e89b7b1c343e484c30e7136ee45b8d649b5f0e141c18441066636ba4a8ca9512a136e60e18486992f325c03e42bd857a0ae42434db786660e026dac8d71026110462e4db381960d7a6d8c3e7090536be5a183ab169d))) (q (ReplayFast.packedGroup 6 0x24464e8941180238e63c385931b5a183c30b84eb16fe32ee024850c99633174488880910261a6c34f8c0709d62ffc2988582993b30146318c0898cf318c6024a6f8ee2300a4f6ca8314dd25f64518cba92e301240a047579d4a1db45a98ad9180a1d5c4b8840d081601b46268771064e16647428c0292e31d5c6338bc7180a22f4752876d16a62b646268771064e300c25084a507622dfc7468cb08eaf319c5e38c05117a25f44b88ea50eda2d4c56c8c4d0ee224dc49e8941109e300c6068c0b1802233c3ab83e5081210342058bb100da0ccc26c8751040e0d744f68a1115462ac44758c6b0da224323abcc051d4a1dc4601897d189a213c3b68b1716a62b643ab8895111a32723abcea5189a250449b8c67178e301445e8771180625f4427885b064e1db458b8b5315b21d5c7318c9d113a1c8c38f872107b6007c17e8e3910723a0e2c08e828eaf3004752876d16a62b644498ee50ead3a0e2bf860c8eaf127c74e80490eae088c1454c9d8e9a1d3c64e84d9044601b24bece831d2e102c5a98ad9081a01b44be8ea50eda39fc76d4e979d0625f47528c67178e22dc252876d180a31343b88e8910da300c74b8c009d7b1d3c26c880292fb25f4741c3271db532763a6874f099e086464e8e83003d25f67528b5315b225f4206840b1d7a01b276eca9113cd3af63b68b5315b2301462687710b32300c3ff886e9963385c600497d98ce2f1c45b8ea5189a25046008ee518ce2f1c7528c050ee2300c24f8c01189a22dc3b68b1716a62b6474b886f0b3225f46588223113a01b40e78e9c9d2f2d4c56c87ff039e3b8a535ca9b14d532c624f886f12fa088c03681cf1d3a3af444984ff0e9925f614584ff0ea125c67528971064e31324b8cea512e220243b6897d081a2d4c56c840b00da39fc626497d9d4a20244b884a1076225f460688090eda301462688130ee221b460387dd180525f6252876d16a632c47458e89189925c6752876d16a62b6476e8c09064e24dc6068e97081a102c036880916a62b642cc886f1dae3b9a177c8cf1d9a205403e897d152a25c417787cf0f9a0162773cc071026301274bcc051dba302449b8c0d064e3a943b687711d2e300a772c3b11dc7232430b8b7e9dc3133c25e4edf89b21d4276ec83b1db731347524ed9835e0f7268fc9011a3e240a76bc7e10fc601b276ac2a107b53b4e453890092f725ec03e4ed185960ab2767c8bf0d6e24a2766c6671d97101447542ef91d2239c20284030cca0162176c2ef05da0dfa764c0cb080a0d7a763c17b06bd25de02c8a4312ed3b160c686fe9d872344760c7c111d13afe32c8bfe9cff21b42ab8872908739fc4214ebd9d3a127c14483511d16093c17c83de9d77074c2524eb9919e23a275bc70b180525464a8800a9437290c50d4eb58ca6192274bc809162e2d4c56c8813180e1c7c3ee87b5054221bc15385990b2601b4048814f1d2e0f726a6cd4d07b53ace15383da9b2b228c6ca4eb1881e2402757c0b502fe03b2756c1f5045907f60fe81fb07b53aae469865911cd3aa6024850e9d4f203c6024ea598ce3a1e6b78bc68eaf1e143128049039e3a1c28747518ea2223c3ab4ea38b2e1bfa6efcd211bbe181a24ec625009204f409f80c3093a0d84103828a9d43204c4864a258b1a289403e4e9f85520f6a302c8970c093a761ee8e8b093d3a6e1a283da9d330f94103835c9d2f224c64e8e95899e1d324c2c2251156261271cc3531c713a4e27486029d231b044964e8f8b6e2282633c8c318cd3a362ce81d31d093a2e0d1817d03b13a1e26c806c98cf0e941a58395048609146818e870c1e2c5c5a98ad918ce0404083810516fe024400f861709da300435a86029d1325042ce88729d0f33946024e858ffe21d2741c15307b93a064228e7f91d239f654c8a7c9cf713643a64d4b87c60f6c0c08c948fff1fcc6a547fd8ffa01ac3ff4e0f817e383a3b2c70b1172203c3b24e798676111c1e04e7798f6243c73ac43d178911de0348067100111d632482d70302320c036439b88ee022c23a4393873622641c94e738d1a1a2c0364e718d0e1a24036427b84f609e42874e6f892a12241ca4e6d80d201ac2144e6b86ea0dc40c580e89cd3117407e83969ccf2f941f68bf69ccb00c43a94e6391361d343a780310432319a730c33b086e0dfa543ca871115345610c874e990f08d46434763917a08d468a87629a4f00fc6934e5f905211ac4934e41863a20a44394e0b805a00c42f34e09859e10a26f2c33506662f0a6adc20f1bca356a6f8c70b0e1a30ca4bdca9312f53796667835c9bbb12cc29b4daf805a062c69a4da9805a00c42f44da5925a249422c894a9a830cd41ae4d3188d20e7268acc8506fd328646887c711cd2d9e46788e690970c444254b4b91ce34c42e64a31952228c257dc34b1141296e5488a5a93372a444cd4aa58906345c1c049f7866639046d1405f80b6017c6f28b73116638244fb8aa5118a2bec705869895f71b9c050809d1cba0d9c3378b53118637945b988b30b6e1b9c37b8607020237c2552c8c306ce16dc373860f0c0e040459d86170c2a2d6c3378b5293ef37945b988b30dce028404e805b00be27dc5b188c71192369430787050d3127de5a38de516e622cc6508b6b00b6017c5b189f7088239845a749f793ee03bc5b18b471bca2dcc5b788cf1166) (q (ReplayFast.packedGroup 6 0xf9c5534f1791b623645ee4f1591b639d2773c33b06fd39d673a8ee69e270a6c3db4f118d921b2c00b4f0f8ae615f428644b99de212e4304458b886e0fb424045898552352a280c58b0b12325a27ec4fd0a0221ba786c8ad01ca10741b94f0b8966193a784cbd10f8e2f32783c1af02c53c16618877d17513c0e0d481d89e031ffc0368eff89ba1d5277ec2fd0602081277dc2a91dae1ed277cced70f653bde3dd8a9305553bd646a88d117c93bce2be857909793bc6020803d0c113bbe46988d11829372638988b91b913bb621e8447178939d64888ee51ce93bae61f87c718613ba60d781609dcf2f646ac8bc296672ccc61d87c7185939960178e649dcb22ec22389109dc72f8c5e7833b088e0efa76dc7271d2f0d1c4504e6991aa233c5f54e5b8b661c944504d9589ae141a6adc347114207e41b84b3786e60de41a3822a96671f043e88c2a86ab00340078354965f307430b8b849657307432c8c10964f2c7c34a85e0964700c426a8b06963f179c0c685e096370d242da88a0962f04141cb4b1391a623545ee4b0f805a00c42f14b0b87e623543e88aff18da23a2583c355007a00fc1c94b03805e00b41bc48078f662a4c4034a9183ea2a4257fc20f19652ae61ba837305a608aa553c3351537083c1ae4a95886e1202549c7b305961eea547c8bd151d2a461638228951f0cec21b823506fe345c2404a8d8ee6356a545c93f1b292a263ba88cc8edf22e43b7401f95e2007a542cad915092a0e56a8a8294ef2b3453b4a5595ea2952529cae114a5293e57c8a4e94872bb45214a3f959228fa51ecac1147928e65748a3894572b945154a29958a28a2511cad11445281656e8a0481232af4048403b805600ea543c02f1d2d027e178809e809700ac02540238126008a023c093008d008e0198022808f00cc02340919572024200bc0170121005600a80908027004c048401f965e007a542cb17003d2a0e589801e94ef2c2c00f4a559666007a529cb1f003d293e59b801e94872cac00f4a3f960e007a51ecaff003d28e6593801e94572c8c00f4a299606007a511cb0f003d281658d801e810f021c00f4085810a007a020c041003d00fe01f801e807700ec00f40898112007a01ec03d003d01665028058938728144e1407d948601f24b6ca4312d92646521899092eb29dc4ba495794ee255a005ca770015261e547898692ab2a3c4aa4a21951e28e24dcca8f1371265e5478996931b2a3c4c6496b951e25aa4e8ca9513a126de54a89b693172a544c54a039526280a4e7ca93139d26f654989bc93272a4c4c949d9952227624c1ca911305285e54d8a86942b2a6c51f49fb953627ea4d9caa7136525e6553897894232a9c51e41f1942207c24ffca1113fd267e508899e8adb293c2b64981949e2602058ca4f01611526541854891172a344454a139516222a4ecca89111526ce542888a8e3b295438e49b194a61c722d6ca2b0b59261e51485ac8adb288c2b6454994421522257ca17095d260e50984ae9303285425742c393b20b0a0f8c9b303e125e64d881f08163261c058407d930601f24bac98100f901664bc805892e725cc02c495792ea0162005c957001525564aa800a9c1f1dd45b58af10eda22b43bc8ba5044a136c3a9889b0e422cbc391801f01ba17a444e8377031e1d4416b855d00d9317e3938c5e9b43237c6d04d1f813a347a05ec0bd1c1d38c62df8e5a9b2316fc7184d898082364268ec93d1b111dbe3898d1c8ecb1dbc3b24d47914e351a6cbc3a71cd134161a28d0498f724fc6cb40f5806a03d218ac09706290c4e04b8312838b02540e241c7812a071a068c02501a1139646d8c7a8427009c10940f7806a03da11ec037047908ee01b823a847f00dc11f44c780721392262c0290989011601484c68047008c022458d81321632023c023008d132601484c89d5f233c63c4ead919e317248cc8d112313a5e1638eac813f027c74b49858756261271ec8c11c7936360188d8c817700f405d459f8142167a073c02d01cd03ae01680ea81d300b407440ed805a03b2195c09f06550ca604f8328865f027c19741d7813a075a0eec09d03b9012e01d804a83bf02740ef41d9813a07621ebc04107ad042601e8108849b00fc126432d813e0cb20edc09d03b5092e01f824a849f00fc1274249807e092226fc03109bd08b6017822c845700bc1154229805e08a2745c09d1d153a960168eae9bbb15346ee442d806210b274ec21704420ab274bc2c506593a360e184829c7301ac2194757809204fa24ec5310c91122e64e8c05093a1d5c2298bc708b2303445d8b1716a6115422b80911c7230042ca8e8d0916232430786b50e093a3658b8b530eae115422b8091064e114c5e38459181a22ec74688c716a62b643b6877113e61ffc6014e8d881a074c2544e398eae114c5e38459181a22ec7728e389d0b1f7c4804e39993a0c9c602849d0eae114c5e38459181a22ec58b8b5308aa115c0488ad91c72300c3c188c913e6185c3ff8b7f081a398e0e784a8996316042b9887293e721b42ba887493cf185c466449d8eae12342298bc708b2303458b8b5308aa115c0488435180a398c601898517623a143c1893d1816233c4a08c01066622ec2c98cb115562a444f389f3070223240778617093a2dfa742c8bb189a231a731c757180a2c5c5a9845508ae) (ReplayFast.packedGroup 6 0xd7c1e08911014e1a940a689a5131a385c068407b8c5e0cd41f98e1511d2194c33289871022270c4888aab15522abc76e89fb149a3d146a0835f07820efc4a9896f12ae082405385ad144e273c4c7807900f6065406882970f82185c2c686e2938738544dfc6d1119126c67668a9d152e3b744fc8f8e930f0cd4663495f9eea350a2b1cfb30ac6257a4b6caa112d7293436f495f8b0e2e623cbc61f0a911e463c0874e8daf1a6c1774587888e2e4c21e84351c2e15b65cb8ac5077a2dd41d388c3020233cc7ce83968ac732fc1de8e691f6600222a4c8c302020e5c679839311260d341a785e1096200fa0e2c793052d00260048d430ef22d82004c3f3066a002454e8edd06be35041048f4b1e8a2a845268a97199a27e42248447089618bc4648d43000e1de43bf80550cce031c0b9816f078a2c9403ec07d0dc2158c512407d8c2e183c34d86a300fa25fc4eb8955052e1c644ec85a1038a2f3c1778b86898f136c3a842ef91863d920e2cbc71ec62dfa022c1010279001e6a18779164a0fcc54e8edd1a82082457f833506be3d2c7a28aa1149a2a5c66689f9153e112422580070cca1b442d6895312de24341e28c6f139e205414b40078c2e10f4224844b000e254c4d58c6f038a1a8c2b186e0800f185c21e844908960cd41f98007121a01142c388150dc23e3478c404592ea31bc4c78f8d01a202ac05389d90f2a0f12003c6170892112c19a83f30d461b4c4ba895918de263c50e8f8d01a21f3400380ab014e01144ec83c50f2e1522004c44908960cd41f98e151d9a23a432986651022002476e8f451a823d2c1af8aff0412254c4bb8957143e263c46486d10dae185c0688007015627640008c6f1a861de426389b105de1e44486856d155d20465a88d630b621c745ae40099c2e3854329800916fe358c2d88b850e3b232412fc60f04bb22a4625423f9a823d2c1048c8c80133854329843d088e10d41de85b7047e00245888b151612358c1d3861f11860404590839711520d341a78b230bc108fe56b8ad31596358c30f83a711860404571839711522ad40f6c4d50bc1002655589fd1c2a19941f988e91d9a1124225862f066a002446486d1121a0bbc0f683c5056e254c4bb8c6f13ae29cc40882970fb607bc67e8afe83db243421e8449088e112c19a83f30b5a27a44f1895f1366097c10687d9057607b40a68005000e25ac40c89b10e3a25b44e1823f04b925ae03e897f136225ac3af825c83db26944d3896b138225d440c825d03da08fa12fc95312ee255c4df89dd18de29cc4d388191022053418a87db000a083c396823f04bd16b619a8f4b06be255c05389a7029900264648aab13fa385433283f311d23b34224844b066a1b4448682ef130e0f1415b897712ae275c14b8005001216b24c3c449088e112c057814d134a269c4b589c1130e25d44ab8009103208347a582bb047e27a44af825d804609727d9cfb31c02309a7d9ce011f61331e7a582b7198e278a7d8cb9d1efb3df46a14faf8b4e03242e744c192f613046374fad920624043fd8ca8898325bc26089508e1f1c443878950948b204c61046ab92b229143554fab8e3e1d3a7d4c1fb05553e9e4f88aa9070224440778cee9f4b2ff421b8bd69f4726cc52b873a9f43230c0808f9f8c4a181a7cec34d069e13a45834f9b8286192a260c5a50982173236ac4830daa2322790c38105da3c8407a4f6391863d8a692cd2506bd3e66393829f0f6906f61f381bd09053e5e19a83f11f2b033c1af4f93835212927c8c017002600fa7c7c35f02de0f027c6c9a313a20a5c1e280a702993e2e3bc8c369f13358c6014f879dba0d7c46480c30c1e179279dcab112c62aa44fd8aab1dba0cd421e83e71e7534261748d0888eb240c47f84750c953e163f589009f0715e46ee4f819ef20f0265fccbf1eb13dfe7be8b9c9eb33d645ce4f7d8ef2307a7bdc71b12a231bc224881718b93de64ff8ab09eef307c4078c22997f32fc7b64f4b866a3d2a7b6ce011ed9171e1b088850b8e1cf27b6cf6d118e3dd63bc8c049ee70d3c4504f718c12181c27686cd01160922669c0cd19a6253a7b7c5a50b4e25327b6ce011731253e309894e9ed316ac4aa4f2b914a3caa65fccbf1ed22e7c4638771174131964618c649ed332fc7b44f6b96c22c9464b4f69918e1df47b3c77918513d962d7861f1ec704043034f618e323d7e2d48a169ebb187c2f04f5b840e36aa7accd49183d32fe65f8f57974e352461b4e1b9186386a65fcd71197d3d563fd8900997f22a42d788c90c1e382c26d8cbf0bc239cc3fd875105a624027a9c3e71742231c6d58f5184b212027a7c7530e9a0b541144f4d82020e5a7a5c3ef1e9308341ae4f4791521f947a38e7311fd372611a8dc89e8f1fec454871f12020b4c16487550f6a1ee426a857b1b253d16012802706c13d0e32a85ce9e83258c5584f3f9bda3b9a79ec31109013cee1af83c11d1a120c0b680a7032a0534068898d13493ce622383809e6f1c4c4098a171552243279ac80910d53cce2d984d509793cc6068800b131d3cbe0a48c8c9e5b26344b94f2b9e461a3434587eb19aa24025abcb57002e004c00a8a04951f0c445474f29866a285a793cda10f353c9646d88e118353c8e47f890308461faa790c99712fd3c7e1a682489e3b3b9478dca1715513c664d581c4954f)))) (q (q (ReplayFast.packedGroup 6 0x223444886029f731a0c481426584ca098416f83149f6f1c4c50b4fb588462a2a7d9cf4112213ec62d7825c9f5f1ef44834f9d8ef230d27c7c6270cde16c412e4f39869a3ce21fac3f50fab1f544744f8d857e23a27c3c4db11521d325a1cb4317213dce0e1848494e729cc5c88b43118d3dc64528f569edb10f47464e279c4e1b827acc71912a929ce0038a729eaf136c7a9c5af1e7f18742f04f3d814a03d279dc61f0bc93ba62d8867904b907be7b881c6838b07bc0e24ebf9dba0d7a636cc6d1c29291e636835e944b2a647d349b1804a009c1b14501813214023cbca11148d1c761f38f3c8b1b10f448845878ae2167a2b6c5770a6d0f0e774864880f722a426d878100131f743a640079f621e5c1f988db1c02001c5558aa91dba2a646598d4311d2081c39a876d0f7a00245cc84c7173d0026700895f0f2e001c5548a991c2a1964004400787861e5c471894708fa236c003807b17361a7c38e8ee5086a15b203dce011732236c2d88587121e244434d88c91c2e350c30786d116ea3d8c70a8b9317422a743ae8f3e800f38044af8797000e1a7c004ca250b82236c004858d0b82236c004807a800f17041f98d6311b60cd44888009000e196470a8a9d1dba26c41af47979eb21e5c7b64c718eaa2a443dc44c19f5e1302623c5bf1ee5289e32d8c4693230f9c74647979eae1e5c6388e170b820f0c5138b9b132238d66318ba093232ac44b18aa913f62aac76e88db066a2e9449e8b97087a0f9c6d583c1077e12041af82b9028a052416e831301a226444f04a278f2e2aac70b8ab112c63b741e188c9118e183c3bc877f144e2f3c61a8447127a3d4c5fa4a27914a16bc7058aab1c6a2ac44b18edd077a3d8c461810119e615f436681b5144e0e9c5fa843d1ea538d65ba88c70ef22e1a638cf570f2e0f0c33c85b10c5e170446d8e1718e22dd430f88c71e762e5c49e825d189131c65558e170b62229433c8da90c5e170446d833511923cec7c388c70c1e0f943be877f0bca178463f8c7101c2136c71a8d3518591e5e3cb8f589b670d34688c7271141311e0a286388f2f236c6238ee51b660f0c688894712862f5470b8b8d074e0bbc5c688db1dca2f5457a8911086a0ef475f8b8d11b63b945ea8b6f15ea24344048911086a16c446181010f2e0e5c33d863f186e227477c88131879344646d8c47121a244421e83c31a222e5c49e8ba5101e2e82774c1af0c9d34466b08d109d7f187c5134d11878636cc6238ebf1c2e229446d8911087a10d477283bd18e2344477485af0c3e382c51383a71efb35245fa4f7192ea26ba774c8db1dca244421e8d11114a0ef42d886791b52232430785e10bca133407080d70d7e230c7788ee9069a193c45087271bb9150637185410dbd3afe46d8c47122236cc1e18e171ac23afa7b2cf63170d3ce612383949e3305fc05a80e6988f385c6234ec7915230ba688cbc5127a2f4a623cdb311923d5c307869f0d360cd41e183bd188e2e6c5ba8f1905de278c5c98ba11916111c2728d1106fd311e34d88db118e1de43bf8ebf1826229419a83bd0b6219e478c8da91b3e19242f085e513c6050c2a6817f191627e41e08c4707ca0f9c02e8c7f1a6a3b1a75fc43d1d7d3c6645285b10cf236a42f085e51b3e1924061817f016a0584259854d06be023403f83e50a6e1fac63f4ebf888e31c475f893d05de3bb21f8c33507e13b1e75f8ee7046a30d275fcc7105de2f4a6d9cf6d1eb1342645187e5120d0fc61f88ec6998f151c4a94cbf866a0fc46d94c71971a2df449e8b8a9897112c2248c6e96470cec79c4563887a2ad21e1c56316462f021a0c3bf07860d040a64b438ef22ee2591cb9117722b763bc8d42956b0fb47464aaf9686004c00b8015147d158e2b18a739752231c3bc8c38944f16bc461810107260e5c1a6834f1ee22c1a2d6c6631d7d158e2b18cbf077a39a42d68b9d17361c7421a8447087a15b62b68b92895b168c06489d90c6e079c256456d973a38044648b990c2e15b22d6cf7d0ac60ef465f8e690b5a1c74512cd43143f1de460945ad8b5a0cd41f980070cb2385454e8edd06be2bfc4d8c0c31361270e0c48140936323246a187790b5e183c614866791521a92063c3a700fb04044618396800f1124223844b0b820cd41f98adb16322d544d88a9d152e2a8476e89f9199a29346a08f4b06be23246a18209000e1de43bf80550cce05cc063816f00fa0f124d8c43d17de111c5e48add086a385432988c90c1e185c5c085af074e152238ec6590d3e38546ae89108ccb30144078c088b5b38044af44ad8ad212b463845639f66158c60685b1175232fc606833507e6358c61888a90e3a358c61885ad1819158e7d98cbf0ac62e7460085b10cc9261e76e89fc902319b44ab8a408ccb300419a83f31ac6307445486650e3b2a7476e835f1192030c30786a589b6179a332cc011ac630742d6ce150ca61c722b1cfb30c5e32fc1de8e690ac616b433246a3802a28a2332cac3167a0cd41f9858d0d4624445558aa91dba2a644fd8d4106be38541e083bf056a0794053866512e625dc4ab89b913ae269c109814d1b7e01e414b46a38b1a2c0459e833507e61a9435189c3153a2a5c76e89f9199a0d7c1e083bf121e029c68445ad877a39a403d858d866a0fcc4d8407b8c5e0cd41f9807b153a2a5c76e89f9199a) (q (ReplayFast.packedGroup 6 0x1fa43f3806c9fef01a403388049feb1094213806c995f240447f8425084e32ba6b3c90111fe1d3c0c78d669fe70e047f7ce1311153fae0c183e09fa722641ee83e3059210ca7e4c3dd05920f8a547c3ed151d3ef617281e905293ee671b83e105f63b427dac8ab044a1d3a424c3110efe21227c4ca5b1dba1cec443c88706b93df60d481d69ef711a41ed4f3591263ac21e9c3d311c22f7a77bc3d317bd38be5ad80150026294a680c8910c9619440c7854f00d9330e20187d911d11c463888337142d324e49c8ece989706ac08440c5818a0ce41af4b0f8bca179c0c78d0093631e144afc0490a1517ae3898c928a93227477b41319aca04c2256c015002e00f2098cd63095a38d453983bd0a92238c098842b1282111c21a8bcd12be3fbc2f5495f895a0ef42a488e3026210ac71a8a731be63dec6018891161d12b62568549026238d453983bd11c610ac4a088db0b3a1e046258a97199a350c3bc8b8703aa1c1c382818f0d3610c448687f31e6912b66f984ac90331a9c40c44ad877a15244718131085638d453989410dce042c0258cc312bd04c66b28131087a111c21a8e3514e612b46f98d6317e625047dc44ad826238bc21e84ad1a861de45fa44ad8a920fcc2248447089610d471a88db066a29cc4a08c4b153a2a5c76e8a11199a26c4659835f1a8623247ed87790b86276438484ad1efa3ef45e74f7d92821b9c5608fd2895b081c4a086e70f0216743a78e651f6a1ffc0c4867509461c1434d890d1efa0e9c5848b45095a2f227becafd167212b45c04c4b94e638d44a086e70b3a0fcc46d8e1511d2194c3de870703aa2b040258c4a9c5f37cc0984c4b9c5e3df2098cd65026117ae6b18b848263152421e84351c6a29cc6258eed15aa2d3c5f68d6317e63e245be87811986136c09886530d0a38543ff8a9d0ea23b741038cb28263136c454825d0bd6225c44f813102420e5a7c4c43d1ac62fcc5f68b4f1fd5312e2a488e3087a111c21a8e3514e6250462588911fe622bc7c48b0f92821b9c085804b0216250437383f311b616747e48a9d1556385447486530f7a1bf43838b0f0d36074c0e6890d101221c418f832500da135c6ca85e30afa004c0734ff392821b9c223843511522b645e38fbd1fa7012c717c9410dce236c2ce87810a1e1d1c26c886b10ea2024192806d03a61c1c38286530d3638bc70a4c4b98963dea7c4cd631f713dee5398e350a923e247bd8fc90ca62a7470a4fc99dba2bfc7b38d429ef716744a083f311b61bf434d8f7b13c6335c6668aa3121a23a440487bd1fa621aa7bdc3f3066a0d7c0618fc2989738d45398941088e10d46258f7b1f913fc601680310bd53f267e48bc69ef71e042ce89410dce330c015804b1ef6075443a8707064a1a14340806c989729cc71a89410dce042c0258c4b19862b62625ca731c6a2504373810b009615241f988db1896335c5518e1511d2194c3de8f7d92821b9c2ce87810a1a1c1c43a886b1efa15fc0e6831f064a00541144c4b94e638d44a086e70216012c2a483f3066a32cc4d8835f040e08240628c4a9ef7250437387ff0d0a3ed2625c9410dce112c21a88db0b3a1e04661850d16a22c547be87bd0fba1ffc7da8c4b11d2301c33a81d30ca62a7454b8bff0e0a27645088ccd0d361c6431b890d0ad23dea7bec87510d61d3c18f857f0e3e20e2625cb1516a22504373843511b61ef43ee87ff1f6a23a4603867503a62a5c5ff8705199a16a434d8951121a205462545499aca15226fcc6a71219152671a8a730a9210f42238435077a37e46f98f7d17aa2fec5c689411fdf07541d384a7059e10c40c7859d0e0d3df66f98d63087a111c7f788a31ef93fbe49d86e717e62b945c284211fde07547388fed8b361c1a7bec93b0dce37cc21e84471fda1a1c7be8fef99aa00ac0168acd158207541d381409fdb1fbc7f3c93b11fd3ee65f98bcd1f7a2e126fcc43d088e10d46fc8df31fdd3ed64a08fb90ffd37e6223843d1ac610d449d86e71f6a228c5f98ae5179a3f9c47d8e71064a128425283a70df22e1443a876d1bf13f9e49d86e7120a34d47dcc1d31fcd3ed64638779185224ec3f7890095eb168c31c49098166039a2a4c43d086a38d45398d630a92302c5a98ad917da300c3f788a31f6a24ec4848e71064a129437c8d7110e915266b1843d088e10d471a8a73077a3b1c7dc8fed15ea2f545fd89411fe22e340ea83a7094e0b3c21886850a913fc66b18c2f16de3fae0858fea9fdb24ec3418fc70dce23fc67b87ef17e53ee66b18ec7087a111c21a8fed1f723fbe5ea8bfb171a25047de4fed9ac63b1c0858fb916de30bc7f5c04b198716746614fb992763ee27f4c8a51f713f9e25288670e0d3f9649d89029d8f22947634e359faa38d27f1c1e5056a0a5a7f0c77b173d38d671a8ba49fbf079c10945498b5e15227eec71513b13f6e1af85c911913f566b08fd49fb327fc5514fd7829205140684fd59f3a350a7e9c76d1a853f462d8866f0bc93efe34489029e473c8c3448fbe9f9f1ae435a8f909f9b083c1304fcb813a028402f870299f31fe467c4fc996fe3ef60ea83a709451b9e3738fbc9f8f00b40188ad90d0617aa373c09d01421b9c3834fc5914a1a0c7e1c5af0bc93f060ea86231bed3efe7918f85084239c2058c5a3066a03240a480b09f7b027405087049f77) (ReplayFast.packedGroup 6 0x7c6318ae8942700c401787830ea11cde509888b12c2335c2e883610e6e232a500c5b10bd1011e023811c880f101c4ab8a00941b0ec4506502b8b5e382a80dc60f006200b4008800f001a194c2e48a851fe33fc444885e2a01340ac804800d001e004456688b7205a406c45f8926a057406c56688bf20562492817c897124940ae007800d002224dc00f88b72055406e5668011001e003480d88b708c622fc3658929205b24dc00f902ba056231a814c15d20521942815c77515d140a63d783e2a04f1af44945025916e3802811c6210e01406e80d882920311136008800f001a168c2265021917a358280fc40f07b5407645f8928a037024441390198022003c00690179472318c00f495b90161c4c4ad501185ee0caa0dec43b037939964998d8882eb12140ba84809b8724c44924b039132227c58143cd879a0aaa226c6c114090d56008800f001a0d5444f844d15c223347328d430c1e370c45b8af9158229dc35b8f62a01724fc4814dc38022003c006889f112600c4016860f0c2a370a27cc24508b60e4a1aac011001e00341aa801f112622743b6877b09f12c0e31186068ec708441fc835c86ab1134570835515f21d8c4648d430eda1674581444d8ec6402c46442ed889a0bb462e500b8022003c006889f112600c4016860f0c22370e2f38a8487130a9c3da435586aa00340078011126a2b843b1889f1126380480843558022003c006889906aa370c73288b3116e2be453b8389124d3ffe220837e9ccb224c44e88c70eda399480b8ae49c93236c7244dc38022003c0068893113a00c40178a39116a370c3aa8d6915c9370e008800d001e28e445a8893113a21344288e6515ca1dc44658b03806200ac307850e8e1f1df480d44f99cca2b921aac00f002200343878a8506aa13e457c4aa5919e368a27cc8b31126227c805435589f222645528b0306aa226441386c912492a96016800d0022003c44c802b124e24a47ff8829104e2b8451c8091116a06a40d981371c2e28f2387c76320322be4552870f1b86232a80dc20f0e1a1cec52b8a5f1366335c1b085c3119540664599018941b00ac0178a0c9b87224c44e802b005e1db47328ae50efa370a80cc03100562324463860f0c221db45708a3f8b3a143a387c011001e003427c8a3f11262b5438783e507fa0f9c52a8a2312020d2c3f78acd15ca22dc46390178ee22ba280ac1b5035e0f7a1aac0911cbe11bc1aa50138d7631da806c02d0056072c0d881369fff226449389291052209c35e8090960711b423883548e1f003c00680110e1e28f46f98763916a2ba2387cad50ec62be444c8061005a00ac3878623160604dc7fe8fff03b52c0e44c85f301fe403c492470f95aa0184016802b028204f40d281db06623b3c8038435159a22dc3874aa591322af4018802d0056183c30a861115822b842ce81411d9e1adc28381cb07ae24923b1c011001e00344598df315821d8c53b8d2b0c1e401a3b1c8b3066211046b2870f805a00ac55244f98662224c0318061005a00ac1a2834316062b341f288b7201a13e457c870f15aa10bc3b1901315b231ac307861515822a960a0813d037203bc5525013913e224c018802d0022003c00685e90cf21a0c502869f15c11c3e008800f001a0d0c56688b71126227c3879011950a402e6b28e0a9b872b14506c32705151c3e008800f001a0d0c56688b709f22be4806834515a2236c4498b03083e29541f28a0d1b862aa46868ee518ba0cc455d8ab700c201942e0870f0ca61a5c34c88eb0c5e1b3c54b89f91cf20efc0cf82e90d551c3e008800f001a0d0c56688b709f22be4806834515a2236c4498b03083e29541f28a0d1b862aa46868ee518ba0cc444f889d15762adc0188021005e402c4758a9713f239e41df8143033e0ba43258c6f140a05242d189b30e1e1e545728a430fba1d52805d00d09f22be4008800f001a0d1456888db11262c0c20f8a5506862b341f28a0d1b862aa462e8809113e2274031806100ca198c32e8ae1140a192c3248161011a022c0e681ad0a6e0aac253870310ce1ed26e1c011001e003446d889f11262a644fd88eb1cf2194c0a18da90c962b6432e8a04941b0d1456888db0022003c0068343159a224c58183e5113e1a6c3b1841f14aa3b945548a9911d6194c6d48ad90cc6197457086ad14091d8e008800f001a2b3445b8ad1066200b4015802f15aa3c545558ab11bda258c77383810906120411780ef03720c1c09b8281147a28a40878257119913e68068343159a22dc4498b0307ca2264030802d005613e434d86c90d6e1b2c57080911052249c2308ad51ffa1d8c56081370be6402a3b1c011001e003444f8893006200b430b81c3090628345268df30dbe370c54244f9a01a0d0c5668011001e003444c8331113e224c44e802b005e24a449288091052209c4108a39049e024457681b10e26181c30684e109f239941438ae514521dc43b1500f9052209c048500d86862b341a28ad1113210d42238af9124e24a441488270d960242805c061005a00ac8024e81919e203c74050098d961b242308090a00f00b40158044952b0c4454a5005828204f40d281da8b0f142c2c3850e945f28bc36f500393662a5a800c5790c9d1bbe0d6847283bf077c0eb86ef1fff069c4944ffd8352076a7fdc61b1f85390e1088e429ff3))) (q (ReplayFast.packedGroup 6 0x411e083839ca08b10140658364a07b008430f9006a0770c1c437503388d2249a80bc445192d0d564978928805f0d54016802f115a0dd2018c011001e00340189016a03719242c087b2a03306640cd8910a01b24b442a8928806300c47f9c011001e00346728a389fe30e9c0808d0285d704043118d20806300c445482eb15b13f6e0eb87049c070bfc1244d0b819a045a646c8e9159b2a64504403195d20044007800d006228a48198c609427235447442eb8c222b843c08d0a85bf24dc22f89268063003c0068011147222d401088c90c1e00c41d48a3d0c2a380a018c00f001a004451c88b51192183c018802b005e406450987830516219c287409185d602420f5c1eb03c60d72048c2df090101960528c8c80432b346dd802080c30d5403080650d2a190436386c520860242010cacd116e0082705c8d11f6d00861aa802d005e00845648fdb06ea0044007800d118e40cc56283af1c1628f27edc8ad115623244638ad915ca18443bd877d15c22bc47a4ca3f1589382e6f98e03a0562a1256ac65d11a623aa55dc5a30cba173a506c0ef207927de1fc8f4883bf11ac1ed406387f20d7415c84808043018c0ef8ac101fe283401085ed15762b622f6c061006200b4015861f0b5e04e42f38ffd089b223430340638042077c5608a0d15aa2b340308031005a00ac008800f001a076c0318af9117611042268a850c3e16bc70585e30272295432980ef119e27da226cacd00c62be40108e0315c1018e22681df15822834010806103b6018c2f686c11fe23f6c56c4ff180c200c401680650c3e229434a85e29fb7008455dcae1204a2b32226cacd1b760d540ef8ac1141a008403081db00c617b445f88a1159a00c4016802b0272179c0778ad9116e0034008800f00c61b04502802115c2195422687090d9202440308f07159a283456a835515763f6c51190430e513f6e199843711c23fca576c2a707c52aee0068011001e018c3608a05159a0ccc5068ad51fb61c7c54e8aed11ba368c55d8a548bdb00b401585ed0bf204e27edc011001e0034384871f14722bb445e88dd13b12aee55d8acc9c17187c55b4abd9372084a031cacd00c62aee45b802115c20044007800d1192183c3088a85156f16bc4528e0a80c722fc506802100c2076c566835700c60044007800d14aa10cc55e8dbb141a2b541fe802115c2077c5608acd066600b40158011001e003409c80ef116e0e044f88ded15322794505835d0906380463588c7150a1b642d78e0b11de22a439a8ae48043018c0308357141a4034219802115f222fc35b81df15822aec55e8acd116e2ada55eca0d15aa2b341aa80630022003c0068435086e288c1ed8ff112592aee311802d0056072c07f8138956f0034008800f00422be435b88bf141a2b548068a5507fa077c5608623159a0ccc55e8ab711a628142db8d211bd603bc07f838113e237b454c89e514160d7c2408abb11de3f6c66083d71d9d3f6e008800f001a24d400f883f118d2aee566901b18d52ade5668333141a2b54006800f0022403452a83fd03be2b04311802115f22adc077838113ee27c432989e51c463f6c56c4ab7917e0ff4311802d00560044007800d0272339c69081b915b22814241865d14122a646d14021941a2b54006800f0022403452a83fd03be2b043118acd06662aec55b802d005622ec22088cf00420e0407781390372120c5058a071dba33341af890f1a1a113c0528f208043233c1fe8abb156e00844f88ded153227945058aab1d5e2a941ae903f090624444878d0d057e151c0bb82e30336325a806cacd201a2be445d800d0022003c51c88c718c61db46858af0a01f0c0c23c500d83be2b0431188bf0d6e24c4492892906064034807812701fe40ec382500f8c462af4016802b0272182c0e583d6a01b077c560800d0022003c806900f202d410e153846b07c54106129903f87fa12027cac3fb1f2940f60dc81389b6310dc6d84ff185fa024441582ac9f8f203472c4a3f806200ac3c38a3e9c4700c40168ff083bf2b34008800f001a22dc7118ae103be194c6f98a85006200b430d8da98b5e178a512c9111a1a1aaa0efcacd116e077c6f98ad883bf388c5708011001e003456688b7006200b40ef8a050b6219bc6b285e283bf388c570835703be28945068ad5159a110457c800d0022003c21b8a23086a042c1aa806300c200b43078ce71f8a312c21983dc944b31ac56641df9c462b845128da915f21adc0ef4da98b82388c5708011001e003456688b7141a2b5446c8d59021a0ff44648a550c1e22947e34a259c462b845668011001e003445b8333141a2b54016869b03be2be446c861b0b5e3f147058a55111a289455241df9c462b845668011001e003445b810b06ae283456a81df14aa234c4fb80ef19cd077e2e0806300c222943418fc7126236a44818897205e10a40ef89290e0611ac236903b8aea0242711ce23159922061fe80cd0cc6184c1af89eb1dba258454e85cf1102368a81cc2fd07c540de0dc8700a013291c4744a0d8022003c0068a0d145240cc8048d4315f140d640a897aa0671de457450318efa350a227c8bb089e0e040d089108fab100c3ea4d0b806200ac2ce86210a1d28368048af9159a00ac007802f20320c9c5068ae10f0e0a147448301049d283680c8d0b0c2e2b043c38a0ca05b) (q (ReplayFast.packedGroup 6 0x2d6e312850e80b7016c6728b5aa11723541f99008a107038c1d783749f970fcc4744e4f88823d22702c34b1aa5152625b85489bdf189409f4dd983ea08aa6e5c8a7082a241a6d3c2a90f6935ee07188ad06ed332e2db8cca9acb18446ec4d4784860e52685c01901d92dce21b8dca96df0ebc31580e312e10b86241848705c20c4a5b5c6171b592d5e00c8b5696c724cc6a34b5783e633da5a7c01d09bd25661998382903f256440f4b3f88be366a59dc6171bb12bee00d80e6907b38cc48746e78cc62d9a1b3c1c31a150286145828903e608b204ec69f1af501fe3ef88fe80b7016c5a9862700fe16bc841408387fa0ccc1af408191862bea03fc05b16a619bc1b3405b80b62cec050809d010201fc04185a300be2d5c04dc623211d016e59d862d16c6016c5a78da716e62cec6b28b6f0142027404d808100fe020c373894116d6017c37f90910d362d5c32e883d0b9e030c0a083b11a861dfc59f483d9166233c5168a31199a2a7448688c5107a2d9a5b1c05b169e369c5b9860f0dce25048454b478802017633588ea80b72cec3168da716e622cc6b28b6f08fa233c59d85c10142027404d808100fe017402d808300be424437f8b570d3619742d18def16c635644888b4702020e8c09c84331d4a38125b1cd6516de2cec6d38b73119e0274050805f0dfe01fc040808321222d5c32e85a31bde22cc5548a99118e368c5b187791c9d37be34d85c10142027404d8141027e030c6f785ff168e35645558507146212fc2e94f1f872e3c7c1c94da79676188c050809d00be1adc37f4d8591823612647c5bf191d34ee10f837696772cec30a8d3b1f96369a69dcb3b0c2a34ec5b589351b4d34ee59d86151a76233284bc8d507da23a284ac89f0b7603a41bb508d87fe12026b2cd65126224ec84650938a6619226b2cfcb16e622cc6b286e6a123028404e908f8d5a1bfa846cb7321172dac69d8d42a1130dd40598cf6a10f0aec2404273873a09cc1cb508582be0f82841c25d16be42066b58b62a0ff1f1c39d4ce58c2233945b14b4b8f822d2a83ecacd090541ee25a84dea0f3057c3274fcb8d6e3f2a83bc3fd201141d645680e30bc941ce3f384d30f6615fc25e5071864e21b2837c4230fd541b620a8e9aa0d70e647018396a0d322e472c5067803603a2832c2a90f7129ee1ba8371031629ea831c34506e24186208841300d9417e45583470e460dd41b8874f0ea6062c2ad8a7b85ae01b24acc95914f532ae39387a105aa32ac69a505d86a20d4c53b47d3912a1ed21fbc8e711d61f4c1fb896ea0b722641ee83e3031e0b240364f07913a0f6c1f181811e0d41663918754a0af16fc361815b0c9541562ae818f00d93da62d48f68a0a741243448d4b194e414620b8900a093240c47f8419194d40f63f58427120540b62f4874b06ed40ae2ce86270df9401e2318928a00311844934ff9968e0054009801714ed3fd649e8ff3864e21d24dfc66f1ff51b5636a89bf11d51b5655189630da90de64878d0d20320b8c637436f86f2224c1b74fe781c622b41b94fcf8b3a250438345458a8a3eb602c8a750fb53e4639888869f0b16c48008d9e947b2cec00a8017002628f27a4c33306fd3d1e4708a16995f0dd405b8cf6801b00346574d01801a3402795c00d1fe93c8e0068fce895b00342564cf9801a33e2780c00d1ff13bee0068f849df300347954d67801a359a587c00d161d11d600684749de300347d64ed7801a3e42739c00d1e0139c60068f469cd7003477d4589801a1622043c00d010d388e0068ef8810b0034042403d801a00f2583c00d160d02260068088807f003401f4d9d801a3bc2020c00d008112e600684b89a3f003468f4d8f801a39ca3ffc00d0ffd352e0068e709a6b00346a54d1d801a3b5a67bc00d1cd533560068d9c995300346c74ca7801a34d264ac00d19ed2a2e0068a8a98e7003466a4c61801a347257cc00d19512bc60068c7280db00340364ae9801a32523f5c00d0fd52b960068ca695c3063c0c183de95b3154429b4ad18c56039a564c62b02712b162a68534879b0b241e6432d859e0cb2560c30705092ade0c08160947f003444c803d008232e2514c6831fcd281616382aa91df1dfc4f345ed83120762030c8b718b100be006802e808b24c447f403187fa23ba017c93f1e4500b6105833706c100ae22f8021874a0e4a008c107072d003e22f8c92801b0084008800f001a3fcc3078031159200ac1d18a3d0c2a2a14456902a805700c45648ff30c1e0084016802b005e2b6430a8045158100c6574803115ca0044007800d1fe6018430a8ac10042183c80383a914521df46304061801a003c0088ff3150a2adc52a860f1c4617b43378a0511a6194c0188ae500c2239c54e8a5b15a22b1451f902c95a3083c3be873b10f2231a51fc5ed0c1e28fa030cff3001a00440078a850bda2adc52a860f00622b943e88af100c2083c7a44061801a00440078a851fe6183c711905114862adc52a806115f222cc0188ae50fa22bc42f690491e9117b60108ae10c2e2b0481e8101074e17b255bc60f156d0186329803115ca238c3e88af100c22b44636cc6d196501864108021118211a4493892d126a0182828c60f00622b94008800f001a1f1c55b8a54a09f24bc493504d90a21c0a825c8a511410fe61fc821106c941260188d6315c9) (ReplayFast.packedGroup 6 0xdba8a5cacd212d452606f83ad166d451e02d87eb0f694516301860d0c4a0422826c84f20991a8e02d80170d4543de02d8f2b0fde39ea793c60f151220ec471914518721884793894b21ed45163078d2aa1ef183c5448c6b179e230c87b892908e211bc8404f27a1ee183c5448c6b179e230c5b08b2515ce20ec471869b0d961b0435b85f32102304c60f894b08de234c32c90c7124e30cc40490af0f8238ec1ce8a9f152e0d2c4f68a1111922f8c43c887b1e4d43de31286c90c1e2a246358bcf118620ec471862109d6252c4948cc108d243dc8a1c57b228316dc3288ccb0c9244fe0c190d6a1ef10d43078c6b18c62e1c5e78bf508d218743108be321a6307c87b8ab4a27b44ec30385af0b7603a289dc0b3021144e623583db05fa24b276cc1b51db144de02d86810d0a01b289ac6770c9d44ce8988c4511a6306a898c8cf11b23062897cc41119e310a862c8bf218944b63dc87b305fa0aaa895cbc320422e52511c05b002a004c00b8a22a2531ecc89487b69317262c4ca51298e4e0bec155503d80b640f447f512780b61fbc73d8d66a24b016c26d825d0e9a1d4c58f855d05aa01b2891c577096e14d2890c01d0a5e0ab288fc05b0a5601b433a81510c954476082839ca237086477e51198ee218446a850d78356435a88bc70110c61bfa884c18503ad44060da9100a20b19745b35101835a192a48fc15707c11d1e48f8bc111664414463874716ee18545d888a9168744245db47479686247c5e088b3220a231c3b6860f1772313c3bc877117222edc02488a9176218445da859d0a1e1d1c880830305ea21ba880c891111a2abc88081b10c0d2d0e882860f168642ea88ac4eb0c052d0e882891f178222cc463876d0c1e3c3c0248b42a223204c5dd50b18f0e42c2882c91f1a562f0287cd0cd027d43c62ce86fe923f247c364891f124606d44479111155e2eac17d88b721e22eec3da88c722122edc3ee8c4ea1e344445d588b721e22efc4518bb72212231a878d111175622dc46390f9177a247c0da8aaf08d62eb446f911117560cec45b82f5220a2ebc49089230eda44244368bb717721ef44548713212e2ec454e90f113b1247e48f88a322272edc6b58bb8937b26f44da511188e211bc557510f83aa1c1248fc91f221b2ef487ccc631771247e87c8303104e247c55781a708e22eac8868bb518d6183c674510d8d9e443c63550f9977e22344928935126e43e4887910d08e231ac5d5510d977e22344928935126e43e48868aaea21f2ed4448888d0c1e185c3038b771bd603fc2758aaea1f32ebc5da843511222234237846b17562eb445b833b21f227c41c088c901de183c30350f987da23544488a9913f6272c1e086530cb2050c87c510da21a231c3b6910d17721dc43bc8bb7172222a42c98bb11be62ddc02484eb0c4a1432886c8b51771442e35d8827124944263b88bb8a20f1e1c43a510588c611845575103864a12a2880c6b50d722aba87fc05b10da21ac192859b1a9631cc48250fd8206021287dc1b1018109f602d827d009543e63258bb2a1ef2b344e550f595521392814c893112240a21c3c44706760e1a879c05b0de6074c68e8870815b02b40a550f18b461b045d950ef9c92357484b50ed942e2aa448b50eb8afa349a874c2d307b532ae02d85330a56055c0af806d1956021a873d09721cb35742c650e3975a0cec5d550e18a9e14da86fd00311cd437644890db8ca219240c18160a1b3019c34c50d78172058285ac05b125242d449250d580b6004c25650d38b5a300432e8c0ea1a303ec0768140945f15bc2a5859e8c27184c0e18a2f129d433e1228394a19b076c0ee8185009204f2865c05b1126223c1538d34a193062c21950c788de4302862c6c9218720ac49250c1905a249a85fc303106542f636490bb89d63eea52ac05b002a005c0098a54a173142c286855309bd42de17a8288a16b06c41eb50b380920a2a858c049051142be1808ed6a12b041c3034ed780b63b5a79bc05b0d963c4400a80131ff200fc01e839c82630d5c098495b8eee256a003c357000d390e45c8f368a431c942904dcd8b5e42523e5c7cb1c852c5e45c8dcc8973225425c4831869e2c5a417c05b02fe01b2349c82f011e20c2347c68f00d21a4a098c2510261256e45e895a969723445a540079216001a79bc8d71e6d41ce30b8dc48a431484839509591224252856c8ad12053dae5738f6a9e2b0ef478a4e7791b639da834c8b31219163646d858c9fff22ec7ff43f591aa0fd2513c8e1144d3d8646e8f609b9b1c4c6e644b9913612e27e5c8d51f95419640990689033236440c4ee591b63b9258dc8ad16352c5e4618b169cf3236c73c4fc58e4e4192175c8c305d513e61d284f89ef7186c7e242b786963dea0e2c2b703893cce3908f329f530be47d443cd84020f32502c1f51409312e05c8c4aa157142c2b8850ea103016c00a8013002e28e2541c05b002a004c00b8a829a4f016c6934ed7802a3b5a5afc2290ea92d4e4618e8e80bf103c481405ba1022d7c02d8b531152017a7abc33b0705017e02f90811eae2d7a854c4471dcd429e4558019043e33da852c3fd1c41428e3c18fb4a1430d44450509f917e16bc450509d91820d2c2348394a1370d0c461810107460e6284cc01901cd42461a18cf721120064835508f914623fa672c01b02c1))))) (q (q (q (ReplayFast.packedGroup 6 0x3dcc86a91a5174223bc61a8b4b1d22304c884904f186d3dce23e832d116a211460f8133170e0414077834311621b2485e8c3511de2e841d08f73114e252c4944f73986a070c30b91411416120c7b983e517420dc411291a9967630a28a0cc351336045c46680c318921dfc1ba8225174142f64588b4b12590cb645a8845183e04cc5c3810501de0d0c43e88b110ee10d4234846f08be0e2c1c78be3095a2fd436490bd065a31dc61b83ed156a44245048c13153227ec2db8f9b93960f043298f9a865b307c5fa81c30c2e30d44a5832d114e0dcc1b880c3022e266c5058f73119a2e841128c48a17b22d45fa81c3095a1b245f1861701de22c485e90b5124a15ec8a08c13221230dc453832d06e60dc44818901031a0b542ae806c865b30d45fa83e5065a120c505899b02362334021876d0efe0a245d0510987da442455a50bd8d9242f2884ca0915323322422c1050d6e211449a90bd9696330273ed1090e0a1c0c30d818d01d12d2e41488270959211631088b5186a1adc0998b87020a0d0c458884509d642f42c88deb1c9616e40448b4b071633dc85382170f12012c2864b4b916a1adc45884eb1c96301430a8deb0b6e304c2c8887b2332469c61b8c330cba2d2c25f8e530a09211645a8c350d6e0d0c45890d508de46648d28c3717421dfc8d58bf5062224b4404882d18661f048d48e7d108946b686a846f215e24b28d5c343073e24e41ca90af125546a6458887711d2425c1f2913917c5469e415892ca34b0d0c1d090cea34701b426e85e0a34333dc07480670455447e30a88cc9bdf18a489b85e49aff22ac10f837494f7229c6bf45719296249213ac8ab044e29ec3aa426f9e2216e4306413384de44941d18343116a22c47a6909b020211bc22f847121021b2413a88910b7200fc0f9837501be15c409986fa8ae31b242b886230df713ac302457183b637ba13ac8b5224a0e8c1a188b11e9a11c423790810d923e82137d125223e0e8c1a188b1003203e406a8d3307320e5c2388d2720d616ec36480c11ec6183431185710afe1bec13a826b04de0dbc1ba8181114e33044a5842f229a21ba37dc13d026e05f40ed86fb1249449645a88b31871447e45a88b3116230e41d1834308d23d32694c46912590b96359911e856b209418e886e847b22a489241e383c60b9415a823c8dc334a43705035902e40d247ec3a71a05182e45388fd0c15467e06f83728c170dcc06f8ca68c0b18143054d758c5a0d0c461909b02023d346cb8d751a4d467620e841b00d926f64de864a998f16c46cf89bd8c92055c295806c81230ff4048848106ba018c129823d847a26f41094065919e110445d875f0e2a019215dc3fd119e282c54e8aab207e120c7578da305760de40bb8cc6a33718442d78c049dab105c76a519992623b3a8cbc8b5116e2f3a8cac3a1068629ea7bec7071efa1bf28c9c8df11ba2f728c3ccd5114a461c8c7519187ca0f9c6968be2a31f240447f868b1e5501961fe8333121e2aac5548ab11dba37b454c896306fe0e046d18c7900c60d7c0f5817b0a8e0192157c2c9055d463610c8752a3171a1468e4f7386223dca8c4c90311fe461e3fa8f2a99fb2a9c3858cfca30b087c3aa5027926e225c8c28829104e00542319026854b0a9400a5185912e40bc49381b50d76118400a5183913e224410d842506ed46060dc8b6e9dff460421284271dfd460644f889106ee46042ea8cf9120d460644f889101ca0dda8bfc40d081601b28bec419082e01b28bdc90311fe106467c51798a2e325a77fc891113601b467c8efea2ef105c6c75049925e4122829c93b20a520764598c5d1a1a2072843c2c1210d08c619e82311ffd41be0b1806d035a105c14e83da999318bc5898cc89ecf41bc7b38b9ea0df1dc43be8ba080b7016c837505580b6415282dc05b20b529ee02d8a7aa0c7016c831505380b6414a824c05b2091417e02d905e9ccb016c732402f80b600ba006c05b0019340602d8d009e57016c7954f2380b63c8a256c05b095933e602d8cf89e03016c7804efb80b63bea77cc05b1df1359e02d8d66961f016c587447580b611d2778c05b1de139ce02d8e729ce3016c7384e6b80b639aa2c4c05b0b11388e02d8e22802b016c00a401380b6004a00bc05b002d3c4602d8f109b1f016c6c747ff80b61ffa6a5c05b1a9534d602d8d349a3b016c68e4daf80b636ba66ac05b19a932a602d8ca8994f016c6534c9580b63252545c05b1515362602d8d8898e7016c6394c6180b6318257cc05b15f12bc602d8af08097016c02543d780b60f5a036c05b00d92ba602d8ae88fd7016c3f54ae580b62b926a4c8b51a9145d602d893308b2249c4828f3507b60f7449482fd0b023b64320801302c5328e3b8821119460b041ae51738e161dc439c4df5875237d28b8c7df0f6d45be02d867b0cee01b28b6c5af0c3e179a8b5c8ad113e16cc2da8375042e00f283fc70d20fd45a6169822c953721f454d51678b5e0d2c45f8ce70d6e186c0828107125a180c2bf90d522720bf48b2c3e322c706040b1516187523d328afc9351d9d457616a8376a2b7249c857839ca2b3016c11288ab1f6a1d4c2ad8a7aa2af310c2208bf8a2ab2f2c11a8c1ea2a7225444b9124a2a3016c35b8ecf198211b41eb8deb0c1616ec084506180b641828a7c2d3031e10ba8a6c2d705aa) (q (ReplayFast.packedGroup 6 0x13a400d85af023a2ee44588877186e0ff42e7869b0d6e1b0460f8c130c2e070c4b545cf8c1a24b44948e4b020e186c5a5894a8a0309141ce436788de11c400b40e78bce2c7c073428182020bbc1d48f1104df09141c941178d76370a023c5af10f2233439c860f1c2100ae08e88b51772449445a887d005603bc0808107020a2e1c30a8117008e30dc1408c1f11022fd422f83a50a0209bc61a4281916a44940158101170e18540778107022e011c61b80cd020a21f443d88b110ee003c5fa83fd06be40244f587bd12c2173c2e88abb119a194c25f873318261db461485b70c921d4431082190c0612dc01e426f819a185445a887d10f622c433185cf19a628d45188207133e2a7408c88cd1c76010c3b68c33125a0a1c8d390ae822f033443e887b0d6e1b243608c1f2102304c12286550b9e334c51a8207133e0d9c08c8bf500860e9407bc31b0501011e45a8101170e033430a810701de449443e887b116238f45fa804717c60f9c1af89eb12c226742e78367022e194c60f81b92332370c498846f0e0615d486a4047916a449471e8bf5019a185443e887b11620d2c234919906aa307c1b3899919a227944a785d106be37fc46686530caa12fc1f282070eda31246099139056e228c3a88d0916a6080c768402b916a449443e887b116209bc0238a39069a090c0158e9d073a0e645fa846908de0ea45f18015170e0f9c36484eb0c2a03341af8605199627ac3108c1312c23d0c60f4047916a449445885bb1f163ebc36586070c42307c23888b503260d3c0518251116e21ec458916110622e1c1d2861517ea070c02386530caa415c6094047819a253c51a899f022e011c07b899312cd3ebe00984eb1d693e2e1a7846f048a4472137c8b5224a21ec45885b909d21824306826f19961894310869b09f2304c5c38c1f17ea19543094f7390fa21dc3e090769d6b12b436480129d3b11c48234d3387fa120a55ac2f510e1047645a88b3023a30e253fc013002e293a477c581036a0c0c00a4845a23e3032256c1050b76183212dc45d1a4e0d0c1cf845b21aa0e62099cf051199047645a825b020e34cc5fa83431162096c2388107072e0e8469986cb026622d408e84ad1252252c6738b87174230d4602877f223d1b964dc8972895b0d0c2388107072e0e843659199170e12b460f411d84b611c44588343020e0e5c1d088b5174222c412d8471020e1b2c45a915f023a183c303919b183d047645a86e5023a307a372c25b08e21b2c4588343020e0e5c1d0839d011634a4494884f10aa09240ff81fd03e60dac3a7832c823b04cc45a8b87116222d412d808b08e20d0c083839d072e0e84372811d18251b962db824903fe3934196cf671199047612d84710d9622c41aa811d1f16233208ec8b5116e047212dc6e504b611bc19686b7116a420427586210c091e5e0c381d68dcb096c2378469086a0cb46998133116a22c45c38bf5183e2f8c84086c90dca30dc55a91091412304c54c85b71996272c2bb8eb48dcb1b2460f8b8718ee30d44778ba11466090c275826f0c1a16ec51c425b868622c41968397074204cc12d88b5170e2e846738c050c2a457c714425b868622c4196839707420e746998133116a096c34d8b8717ea2e8460f86c90d823b5c8578c1305f2070c30b88b5116e22c449386e5186e047453f83da8dcb24bc1f444398d923b5a12dc34311620cb41cb83a1073a34cc09988b511622e1c60f84ad0dc9047632c861703862d845928be307da4424664843b08722a745508aa3133629344b188cd0dbe121c34e825b12fe046c08e8997014a03da372c929125a252c41390ae895b2e841aa83e991de30d2196c133116a22c40828b87108a307c30b832d07d212b45fa81c30dca0e845d087971a522d2c714ccff18691e5e34d85f30bf21b046098a7f1c6e050c0b1817f03061e5c32c8655186e301445385e48f2f21ec43b86df0f2e18e253fc87707ca105461b896b8cb238a2372c10506860e5437286c90d82435417c83e322c60ada372c343072a24a46948b4b215e0c044a591a7114e41b420a837103ea3a7412444ad820a0d0c1cf8c7d08120e5474583db03fa127c17c82c5007a12b41568f11234d140649b8b4b12550fa61968845020a04cc1a188b511620fa45fa839f072a140449b8b4b12561b2486a82f30942129c20e81d88a0322d461a8133108a0fa45fa839f170e307c30b85010caf33fc5d04501916a22c41a1832d072a04cc5c38845183e185c0828243007a23343b68c490e4245621f5c6c912510fa645a8be3065a04cc5c38845183e185c5928ae7020a03bc458847d03863dcc21d8439235630d432b8c130d823a4449488091296229c8a091a91416292c53f848707ca0fa41f585010dca211c3298fae8caf22d44228c1f02662e1c30b81c3020a0cb45f18f73087610e48d58c35164a2b9c077896b114e45045058a4b2352121c1f483eb0a021b8c372869d0cae3daa8d4c8b502662e1c4228c1f186a0cb4082834311620c445d083a1072a090c01e85b911421c848d45141986a0d0c8a088cd074246be3bf8ba092d711f445a8be3183e22c461b894b07da332432c892915421a6c4b551ab838622d430b88b116963a4460990bd97c622c449689270d3624bc61b83ed199219644b64f73916a2f8c1968845183e04cc5c381051162) (ReplayFast.packedGroup 6 0x10d4234846f08e20fbc5fa83d717c612ac8408b871d6a0f9c61a85750e3a39f45058f7b0619010e45a820d183e011c08e8bb900562e84892887d116221dc25a8c350efe233430784c1170e04041f78b0312722fd41fe8da306222a7455189c91dba258c1af8481090e030c21a81b9073a04e4117804304c51306466860f021618546028ce71c9613a42758107020a28e484091ad069a11bc1ca800f077512d6023811d116a2ee40158ba1224a21f443b8935001e2fd41fe8da3153a3b7454d8c2907de2e1c67d8c050b5e22a4673861b020a136c07343ef8202188c3028ecf198211c41eb430d9dba33ec602420d808e22d40158ba1224a22c4161820d0d421a741f7830d17ea117c466877f09e630d2186c8b5224a011c161811d177200ac5d08b61164a2b9c43e88b110ee0ff46d18a9d154628c476e896313ee0d74466820904b2121c6dc81c1170e0bbc1868c0505b613021f7c8b5224a011c161802b174222c461b83ef08de0d5471443ef916a011c8928c37058600ac5d088b1095638a2106c8b5008e0b0c08e8bb900562e8489288b1041a0fbc5c388cd0efe30d42558c37096a292436f81c317ea117c279c937125112ae1aa8c7708e242021f7c20d116a011c161802b224a22c4466830d82022e843b6877f1ece30d431286051ec613a4275889b1122227c2dd8a3921023a7423881f3125a24a4427874e8587183c30b919b1ec90836023811d116a2ee40158ba1224a22c4237820d142a29242798b8705de301430888cd0efe30d4414892c841b11bc16d8b61164a2b9c43d88b110ee18e431b814309562f8c5138147125a20b44148c33186a14746d085171ed60fbc1068f4b061a1f1476e82c2895711bc1a590391a51011e08e88b5177200ac5d0912510fa21ec45888770d361adc36586c90d82307c8408c1305b611bc0238c370cb212d45048a4909e62e1c08084ab17ea0ff46d18a9d152e3b7450889f706be0d7431c8637014e05bc10481430a262f8c1a583e987d20f8a289cb61164a2b9c0de85150a32144c11f451596c22c94573897f1ed614544aa44ab8202196416d8b61164a2b9c5dc887d10f622c443b88fd074e2f8c7a688311e720fcc70a8c6d160e2a7454b820909563b74508835f0c7218dc51380a7028e08fc4aa851312fd13ce30b86df0dba23340e185850eda1dfc5fa8c35105224dc18f8872896b21ec43b8a99142a23ac70a863907ca2f8c0a18d2c808f449445a86c90d96420423786b7183e00ac5d088b1019630d43bf80471266249c857811b13ce2e1a187ccc51206108c67c411b82020e9c1c94047805622d45d088b1224a1b24365908108de032c61a877f0d82304c35b8c1f023a2ee443c8bf5008e2e1c08084b5061e194c32a8c050b5e229430f85e1097e136c08d8c2913d2083c52e873c861f22c445a811d1772449436486cb210211bc5fa8047170e040425a802b1742032c61a83110d6e307c3bf82db0d82304c34d8b61164a22cc43d88771c5a30144528cff061e282453e8481090e046c0cc86db13c621244258a110c6e1e342b4881e896b0f941f38be306960f6c1f4c2f90739046e43e811a861f1b04609869b10fa21ec43b89e5142a18e40a1919102370d7c54d80c31852136c8b640cb9052413a023c8b5224a1adc60f8bf50d921b2c840846f0d3600ac5d0811d177221ec458810b077620c479c8a39008e41cc30989e7185230143b688a909aa1c847a74047a24a22d436486cb210211bc41888b11e7228e435b8c1f0386185c3608c1300562e843298655180a16bc45280470696032c1c98301217a0fa2065c5f30bc213541964047914a0e5c82585f3096a1782015d125023a22d4458825100562ee45738b61180a16bc08d80470d361adc36586c90d82307c8408c1308de09147c58a39069a458459f839d170e2fd40658c37209632941018f0713ce46ac62440cb90ee0ff432c80cb11d5011e08d88b5005630142d7811d1772449445882ef061e187414086030c0e041c0829081235a28e41a68b3f17ea13cc61b892d07fa22d443e8877105a20a46198c351d821f047b98a9d0186296c76e835d040e3bf444787231852312402344f3914a412c49680e703f20bdc27a84f305090c3e45a802b180a16bc89288b108de11c484082818c3a445208dc8b50056301489288b109d2046c2378f110579046e45a912502362fd408e802b180a0a0400d85af11620c3c788824509f22cfc2f98893099a039a187c8b5116200ac60284e90579046e45a91250056301414084e91162173c8cc8c1f02360af630e8e4a823722d40158c05114a13a400d85af023a2ee489286cb0d823c44122811b23223c640b4816301021a3425a85e8823722d45c381c30c2e21f445882bd149629444cd8edd12c60d744668487040e1db418382850086046c0778cb8857b22d43608c131e221a6c0e18617114a16bc128887d0a821b7c37186530cb616142e8830f13ca0d7c1ae80c304220af42f4430f9412121c466830f0eda30d44978e408ba322d45b08ae712de25dc4f085d113ca282424382e1108223322e8c4ab0b5e22d45928ae710fa0d7c062835d018625342f4820b057b135461440cb8386185c43e8a9d15422a8c76e8a4d12c60d7c1ae88cd0a821b8c15e8487019625dc42089e105c1173e23e88b5224a00ac6028281170e))) (q (ReplayFast.packedGroup 6 0x21c28dfc01302c146f60468ddca3772f848dccd6b17c546de21b8bf2a36b41e44758ca11ccd20368da880f101a30ca8dacc35102630ea8d9c2fb05ea0b628d8c7c117f146b615087b8a0af06d482b51ab8d82264c1eb8cc093271b044c95047868a411a8d4c1b121a9444646a9101222238528d3ca7317d5467e33a806ca32f22641a383491b39461e60391871819464670a8e3b977a38ec5dd5187a0ca30128b1c18d031e0dda839c08d20e5392e1d08e4aa2ab38ec5f2496b868625aa8a0ce351819443e49c910ea24b30dc6318c40a2233f641df510187e60fb45d750bd97c635245ca5093986e35245d3507997c2272c5f95077a33a0dca55ac303156941ce047847aa0af02340d68ddd0ca1353e1928d4ea09f060c0d68160a08f41841bb5039807a181224ec5bf093a004a7f6c01321aa3efe0208cca9f5f30e47c5cc6318853e161818f1322513dce20b84191ecb13640364f51991e39f43244f4f8b7e41e2629cc8f1cfa314a7a6c1eb012138761a48e1c89830cd42604f43a33a0dda797c34321120e62788c33507ce0f021c5c1390716050267accf5159d3c1e5fb906517e93bc66068df3171d3ad604784729d3b204c48b4e7d9bba12cc0444e4b86860dd2700c61b1c0138a68888bb89c23183c464c02b1191380646186071c96435408284ed008137fe61e8813186d37c61d783729b73004c00f4c59805631622f5c2350bd536861a18a7a9b0316f42df80889ac72f6c6aace0717bd353e49e887099ff33fc46d88d717c933fe5f588df187d272605a89c899a73bd45f488df1879331605c8c4b13920502652cb3311d12d4e0158c0b1c1a3092585d025184d2c1e034806b085d2aee5f983fd176d28d651a8bd7117a30e254dca5b0e792a2e6b78bd694ff0a8c1024a7d88d611b400a4a5d973e30a46158bcd20ca29946e44961918e2582528ce6911b62fa2526c30305f61ed2525cba91493352461c496192c2311251ac8b911762f3a513c94110e127de40f8c0c93d706d40d6864c93cf11c42378014939305fc0b049bf866a353a4cfc8a1040a23041264991983e2f8c5fa8bb913222e1a4cecc070e2630124ccd155173915c6460845f0ae1264e2db8dea92d746744b3c39f06e1258646788d71879253e4568370923f0eb47f348fd9856204c61448e59be230ac3898c28918f233c4688c3e918b30bc5d388b78056358a45acd6b183d22ce3b6878c916300ac6208c59185d22060ab818b07c121f6036852b1c4521ee830891e90f306c40d583e2870f22ec1c3484b986e197460948499282443a420c7811f0d207e30886ad184d1e3601588c68e6716f4849471d927e3efc54546e38056380236fc01514fd1b764a08fec8db700ac46246a1884a1fdc769469d8b623e146ee864e8cb719e42d888a91de2423c3f28cf90302062c7c2864f1bba17a232bc4cb0a12152c25e461380da46748cf45d18ab246722e7c59d1b0115a62ce87028a831e0c8ac4519911e22741ba45158b5e144e30f907489e708841b7402b8056465a186c8ad061910e67168bc6861b038c8b642c3828a3cba106c8ad213d04763658438808f24bc8c34043835e0d2c1f18ed905920ab2015c8b5041a30d41868c370086011c0159125023a22c4161915f125a24a460f8829104e24dc3319081180a041c17783bb1e3d0b0e02380430ca622d4892830d186e083461a8513182616dc3258143023a2ee445882c3186613cc472864900562e8443e8877086a11a4237845f08e22f8c5fa9081078215dc4fe89fb0c063b74504860f06ba3d4446645138cb2197460f8c05126a457c6738cc108e204145a544f390f222c443b85b70c92192c288814309e624b44948809126e1e645fa89ed153e31e2279c87d10ee10d42348be309830fcc7e584ab9fb20f02161c653104224b4492846f08e224d48408c1f0cb2304c2db8c80841b22d4023802b174244943bf82c317ea003c1064311869a0212161c8b5224a04745dc802b17420c3461b84ab1076010c0238b6115ce22c443b847d07fa0c441618a0b153a12042438ec118f21f540cc81771866151c8d38953125a24a44d5882d129642043678107038e3c7c08583ba8587047445a8bb9061a30dc1fe802b17421dfc0218653008e21f476e835f153623340618c290b920b0c6028c1f096b22a47fd44ab90fa21dc21a846908de117c2388be317ea42041f9871d161628246148a9913f63b0463c83bf18661ef4146882b1aa90c360218047023a22d45dc802b1742449443e88b11c7a2fd41868c350efe12ac21a846917c60f9c38e8a0b1dba0d7c46680c30b920b0c6028f7b183d12ae45a8047224a00ac5d088b1061a30d43bf9199041b307c16188cc8087011c89288b51162010c61b820d186a0c361aa846f0955083645a8047041a307c161802b0cad010e45a9125008e083460f82c300562e840218bf51b0a24dc7144043916a011c1068c1f0586010c60985b7023a2ee40158ba110fa21dc1fe8da3153a2a8c76e896306ba233412c8db91f422e1a106d125116a010c6098047023a2ee40158ba110fa22c443b82eb001e2e1c5fa820d186e0ff46d18a9d1dba2a6c1af8cfb1852030c60288a9137d08362db91990ce6370c880846f0c9215ec8404043916a083460f8047023a2ee40158ba1224a21f44588043186e46644988e3d1b86) (q (ReplayFast.packedGroup 6 0xf9c240532d914a17826a3c34d1a8d4cae8bf92fea653223c1b853118fc64c42993c8ad082208841a28370a64b07ac11d53238e4e4aac00a882523cd4c863348faca63f0ec40ea84a8a63b1c942998a92a6372f8c4e58bf4a63314ac7e253178a564ace0c6806ca1f70d4c95990fb00254c5643d852b0f714c4e4048eac90f70d1443d806ca623104419182a104420b62987c8a51ea5162639383510b114c367e28e9f261714ac8bf530986a64aca80bc443202d331e8b78cc6a55f1c9429992ae9fe3230c7f853078c2e2ce2982c7e10a56166426b86770abd4c0e04a809709091a8e00986a2a603229c7958906a5ff0f741ed815725f53bde46d8ef6a3af0e7c1a188c309d613a412d883123ad4bf62a38738a5f70a8403652f9807200dc3b3508d95f226f2185c30b21190176202805c9bb30b1c6ec5017968e405a62ac8ad18a94bde4a081d50b9d4bd62078904a5e724ec48252f1834605f40eb52ef8b3a188437e52ed940218ac78c52eb9f7a1e7a974c66f20554b9e274804084eb01ac13a5195a32a2c1c91a52e597c6204c5f252e398c630e2970d2e1044e2be468452e185a61f9438f821f1e5614ac89652df844e2be448352dd97b639245f652db8cd619a44b74c558c56315207cc0f900794b665d292d79a9230d262ac5b118a94b560c1865091e7279454c8fcb19661ef447952d398c62f8a968c5b7259f230c72652b98b62039495c52cd87e60cd41df52cb88160b2c1ed52c9a2de367a963c46d08d6004c235846d2102352435152c59bda3d22961c82710e14b06413892aa57f119c2328014a10b0d4c84252bd9b96089c57c52bba0c20f726afcd5f121d4ae68b785e8a56f48642f352b58b7a192c32481570a4e01b2959c15f191e3f241ee865122de467c0c7854f0d3134064498fc91a01139e2738088a563102c0fe92709a03224c68083dca55f13a425e4613875a184a82ec34b20b90e2641283889d672934759519f8ce2467a956ca4d219543a68748228a197209486552ab8a62208c3d9528b88aa4a2a951c345115216c400c815f191e03749518677044e411a952c8c3095a4a92954cfc922dd25e61048337046625e2953c52d002d436603590d8a54b225494e860ca54719442a79061254338dc1f082fb05594a7e1698432a53b1c84391803ca53316f400b815d0ca14a0e94182489ddb3bb47d251b18df2129271dc8eb11ce38ec94c83fd23614a6e5cc8235178d4a6661f8bbb154a2fda94bc7c717e540e602090388bd728d461c8ba9187e2ff45eb8beb0bd632149285295a2fe0f7a006c8a700194a0e17c9282a5270d0c450529186a20a741f148358b0220d2947c34511414a361ed82f1094148e68bf923900d94a2e18f84a4a51310cc1ed5287864e0e9424f51b7a36e2f828e3d1c712194a165d8820f17314a0e17982d8a4730a6491c528197e635645e6527f848a0c1293ec5730b0221c293dc5bd0786406c90880169d3f0d4474f526d86a249b293cc241060949de5d08813174547064148937238149d6324864b0a9a055c036527397a211045fb5271853a08128abd15717a549be5fa8441179d496692c8c089d8323445fa8c3507fa3b02936c2a907c529765e68bf308822972935cbf30f8e2fda934c4dd208d499e00a824714ff29fc00a52658f66484441b52639ad62f82547ca8f188949864078768a4bf16c48ef869d1bba497604689c8951f2fac61c8c4317522ff45478bd6954f30a45d08bf5154e2ee292dcbf5086e2f3a909d2131809496662086631845484e9098c36a1cb43944e55257913e465a92ac9cb1aba3922929ce6911d644045f58bad154a2f62928c2351cc1493e88092271759493647588e71cce1f045f389cb17f1486e2db921aa49735245d45249872a048c1ce52478c5241d28e3c911238e204c91f5245988630e45d4902117ad490e05c803c9f4b3e945f5524197d22f7c3318bdaa47f2f8c21e8bf4a47b11045ec501b8a62406a91dc29b24730c5c16c5237854a0812010c03d007e008291ac34307420dc2919c2cf086148c629886af0c9148be1e2922d877e48ae0ce814c852f0f141e082e7052d48a60a8806ca3d723548f5499f8f0a267a8ffd1ff00d9489e1fe8bd8a44b208449552239ade3fe2910cf45158d487e44f8897048e0e7290ecbf9086e2f4a90bd217178d486e3568648a43302cc01e5217886e2fb290ac3b91571484e3318c1ea4231ecc17e87b8a41f2f842728bcca41b2f8c7728bce9e2720b4789520b84820812904c35f176d481e10a8204a40b2b2409e83b103b5480e0458836a4032f9c70a8bbca3ff20b414d87b486230d3c18851fd925a47cc32451fb8442253a8fccd6b179947de7e58bb49c1b00ac70691f5916a30728f9c57b1bb947c65ec8441178547be410892f1ba6223449351ed894a12841d685eca3d70fcc1e251e98c1202cc6ce51e78e4e0a943da438d868e0e328f2cd4317d50e3610d820506ea0e3412651e38e4e0a7c3dc51dd82a2056c8ee806c94cb299472451e19186473c45081050e4e00f28efc64923a6193a8eecf990109438e6f290e2a3b730c48eccd6b1871475e1cb8395007a091c86a51d5888e2f1a8e9c1af139147460ea8fcea39f230c30451cd918614028e5cbe1087a2fca8e4cbe9087a2fea8e3cbe5087a2fda8e2cc2f238735ac61b51c1863e) (ReplayFast.packedGroup 6 0x220e1c1c312d909be1d4826ea7ab01947ff53d397ca288c860c46121814f462e2835e9e6338841af820b1e614f3e38f87dd14994f361908223216532ee316859d19754f2e4b7894d279303241af53bd88763c4269cc5991a710fde1fa83f6a40b0124902438d911a0e32884c3bd22111b5601586d4a2230d5c88841678032059a976c8a525d94d2e36793c8808706d402151278f02449a87bc78121ed3cde45f8f36a29310748a451ef8fbe47ba678c02b19e144761a7911c9ce3196c7384d99914e24ec3508d4b23111c76451893f0e3a36646395017919e405a7d3c8bb1f4d0fde46a83f68e6f00ac39b45c7917a171a87dc15f21f548163159204871b22541c64065806e01921bcc09706f1493645c93bca36b00ec9a55111866a444277acef5249941be77a91b482cf41bc0b3515b9182456a387c02b0e1d04c648581309ef3236c7bc52ed8cf24bb2946c45525194a861a292a0a5630d449584cc583563312700c5af1c014f2601580068087022c0214ce1917a3382655c7a91955449e4519126a1ef229c87b4f378d923cda8a8c8bf22a1452603391489f730d147dc4d679146359a879c6f521e54b5636292d4a6e324bc9b844e79b02139a92fc5dd24bd499e1a6926694ff0d4453f4cf191b233c26bac3a31ae943fe4a090fea2cf11a48b35175881e45d2845c335211535860158d60961f22a45874e73915239ca749c89f1d2517462d785d0a78f00ac6db4ea191723a8274bc8ab1d2d44064169100a7131af49c452af8b7a4aba4bcc71712f14a9644d92a49a9f1fdc6a751eb866a47aa928c8bd24a126fe46a89be8e3b228c38e42818b5e0a028c7c8a7231d0fbe35b83ee967f230459f511b8e46446a8b0c8c322c144d62d89134a2a722348a9503d914e40f288ec8c322392c8e45d8b229c2f00ac70b4e6b8e4e39aa6f9c02b1be53bb61de8eeca70324dc9c0539f8e464e7a70ec8ad1c394d76453935c9b430e7c6d044ad918612b26bfc3471afd4486047912094a3242c5284ac589662b1282ac2d720a942ce1d890b2a78b025404b84869f571f944518faaa5571f749554f79887a39247bc8f108bd730e42f587771751078e0f18ee291ef23dc76f8f2aa7870d7c46f89e28ac7272c5668562a783417c112828b050e0c6c12753bf844a48d282fc21f20bd4ef64098e0b155239629ddcc39186630d440687c121dd4ee69088a050f7143764488013002e43749ce80690a9e058432553b79ad6300a75fc9d9057505fe75f82ba81d302d40bf80e8a76b15742aa8874a76702f400d85bf273a19429d8ca9711d94ebe71a8c42a75b0bfc1275203811a480a74bc7231d2d4eae0428089010e375a9a5c04101124d2a907d20f186136e600a8db8a14f0d1c85353a9859a0b3c1bb537380264dca8ead1d517b54e9e2bb913ea74b38a45e053a391fa30c29d0cc0710263032900d21b240244fe324913f0ca127f64fe83c0900f1eb440344ab867623541f69097086e12aa949c8c125254e7e45187fb043a1d529cec57b0a6d4e6e61a8bf917a649445d25399844a392a75ac08d1d694e5e460846f12594e56046801b0a5a0584328532d9a12192c169818100d94bb6976932ca727040c86a52fd8a864bf29c8cbb70e162ee2541ca83086e3fe29c7c57f0af612f4044538d811a022c419538b927236129c4c939200d480637b8d209c6302e471886510a9e192a8a1c57f228546462758992a2ab46448aa9200952714c45494571918215c4496442f95d20b242175077875641da3d6c52b0f594e1e419892ca70b367c4e48e678c3a178a405ca9914d623a4733879910162f9c84b8bf8a70722fc14044c191aa13029c0c82908c224aa9bfc46d010a4c262df9308a5571c7c955537d834605f48df537b8a9e19429bccbdb25363b9c5e352cd91aa4b32999cd9f1392280296ac53126664b5464053478a624d1a999cd1d25553a4645f8e9091bf237c9995377905243529bac43512550b7e46082dea6e7005400b8a2aa5531904954437d8ece0df44d94d29918234a29b8cc7711824dbe046808f104e11cc4954dd7a37e005c6eb536da54e14da9b5c46f124d4da60e98702a20311ac2c48086a18f23048634a13a202284a9b3c5b1124a192c44689c90bd1344e0a68d13062549ee392853324f54ae6456806725714d96446889906e54d8e23186c712554d8607d803ca6bf038479d535385424d4c6488a4ea6bb19e42d8890311fe1054795855b0aa2477c500535b98c630b26e7cdcf20c94d6630b861518014d5e5bf861117054d565da861716ed4d4e1509084a6a30be40fd824ea69f057c0444f2991b63ca279dc5b11e754d363128970a697167c2835349844201b29a3ca93198d4d1661286171719465e60f8617170d1746312830d0ba213348cb45d1861a144c2e8891ea687300c30a8b8481ef090407b53418552081299fc72704094cf60c2818706e53a4e44c8e93232d4cee5bd8b7d13962e3299cc0ab01a14ab644792aca4e30d44938533786a20f82667c73d199e38827c9c1b51f25171e19988d70e16083c6e485c714c54cd617d83dca6670cd44d950f3863e20948794daf85320f6a34ec679114a335403f88ff194e36bc0c0869d140138be00b8e2e8b8f29644f285c7142d4cc600c80e8a65b16c49964ea191ae3a82010c8c3074a351c4188020a65f)))) (q (q (ReplayFast.packedGroup 6 0x16c4324864b1402057413e806b0822525c273936c84fb057441785230aa209f413fc21f20b109f695a8a77010e28e400f94470f0a4084351426d8cf233e46e541df95a222b4360827d099a135c13f87fd03be45bc2eb85dd268e411c0af821b2071077e26b9061099a0d1445685b10c923d4493a81df0a6e15ec14e821b1b4a0f6c16c9063112a1164136832e84ff09f426b84cd0d8216c433c8649270614da13ecad1068a22b462a943d0ffa50ac8b78677292609f451e815f28bd09f61a28411292e22b414e821b002a0f6c16c9063208e1164197827d0bb609fc8554a3d95a20d14a15916f0822525ca4986c118aa16c49c180171c5e28f49b98b3b003d525e2358daea8572b44903c8ad1ea509b6136920683bf50ac0ef543d8cf24c3a9c7c4db115216c44608571069611a4450938f10664c24a1f4ad18d82523445484db15a245bc2d8861d0bce50f4273815f01ae194451785770a0a141c3c2804aa87b1874a46943d1166454aa4ac017236950f62d886c11b221874a4688a909b62b4433b916f214246d4390899f91665072273c08f09b622a42d8943d09ce507410e829d06a2267a568c5b10c96323c0ab8ad0a92711b40ae8fc880c33104617806117a952466318c36a91f35bc5ea548ba7063772a43d30108ee200472b948aa6bb19e4452935d11fe240ca4382d710015236624878ca9174c04795915ca913035c31585e295a316c42f08ad11401521e2d884d70aa24bb43274cc7a8a2331aa42c7330c92192c29581511a3a4772a41ce911982118c4a554818e3e5072a3fcc3715123102362c82b0a62317c362547d8b62192c78c8a009df324cc77c522f851a48ba915d22b078912ae5fa8c3717c612ac5e7547b8f6e0b144374d3188d234c2a3cc32304420a2aa3bcc6b179d48ce70e93aa9a630dec460834b1a523f24414882702ba34c209ac9370d3a16c4325892b1252209c446937d21ba28042f081511e3204d491954758e4608743a7547399f201b448382d30e9d51c61a58e6f056d51be62486daa8db230464c546b86460a2c16a886e94fb0d4400a82a314fa0f6aa34c3af22b148ce2519233094d519e0ad90e0a8cb31043bd8c2ea1bb437499954638b621924047808b1bba4ccaa30c92508c2252a34ec92f0d3947de8fb8bdea8bf03749a35049914a412251fc351147d48266178abb2411517689f853721c201a486b541b8382120a9a3c345208e104416383e099330d3464c4a4787fa506a018c3fd00620ccc5234a0d81862832362c5b10d8a20ac29893470ca21c949a7545b8026005c01d545983b606140c485e4a8af1c7c11e4a839506288a85bceb508e6349c85b4de381ae179a491c473124606b432890e10036007425d8de2954f2a9c5f151a1a3422ae2a2ac08b010a0d4c9f04e33919e38cc486545397f611045ea53e1a7c20f8a1adca5b0e7e0d6c4ec545185421f8c3da4d9182be36446474e3980d238e29bdc29d07c136469bd8d90a89f4cd487d544d802e0054a0a544b811e02342de92a70c9151265db83331799511e64786491ea2010401d8a2f0a114e3e2bd90a10ca2057ca1e938ea88b05740d88d00a88715dc28254419a3a1edaa17d00f285e11e2842d335210a0d440434f1b86663c6aa1fc7210e46021a760cbb91d8230caa1ec7210e460222a1dcebb0ffd50e646789111aba3ae294bc899112a0a9c69a52739e1249cc2209296907b233c41e543785aa08b2a1ad19f256950ce44b905b0c9550c6045808f05fa42bc1f183db050a055c94f542f85ea21caa16c7dd0e3e0e22a15cc8f05460a6495a8086a853061425454278e3e0a8478087b8a84b50743a6855100d9508e4678d5ea8430ccc67d49bda33e26f29ecd3d917e9507e80c8482a83b1d4c16a874ca3f347e45e7541b86664fb294cc08b011a4a62a0cc4591251171e3b985c6a7434e846024c9795d62ca45b28c96a82f2b8c5908b5d192d200e2ae8802a82b010401e860ca8270c741228288a4a32f7c5f88bcb24a22e72a08cbe917f62e9c9288bd4a1431c8c8505335a66a0f826cec6070c0603ec274929d21423672a07c87510d60bdc194540d8cfe329aa05c7c71775502608390d4a80f0ccc1fe84411f4e2a644f28a1727a223aa688c3511a214fee116896ca7ef16dc301860727ee13ac9fd54058ffe1d32a01c50d0a16154c2cf539ba7362f9aa00cbf3179a49445cf523d87022c8c91e53ff936a084a9fecdb717614fee62590e18ca2438432553f983fe0e72867c34b08ca433a9fbc5b70c06181c25b93f5989619429f9c2d7086535de0808d76a7e30b4c75953ef807a00fc1cc44d389a61d326fecdfd121d4fb652388eaa7d714c46c0864ea7d3081c39f537fa202005453e937ea76f4edc60253e78fe239ea9f2c71f068a087c9a053e380ce089c5784f4fa0c201b40ab92a0949f3d3c52752bd868a41848318373044e037c036487b8fce21ea82ec71f0fca4af47fcc8b30e9d34c676b801721aa3fe482e8d30a7c33f2415653d586664f5475f46c78d8e37a62368928988f37a462353df88da4dfa880d10106a6057c821537f82ba49b404586c726fe4a662999298a20320b415391010e4a14cc3dd4ebf919e0ccc2208ebea7bb14cc1548084a7b7235446d8c44a7b335ac5f94f1d91b60cec78e53d7844a417c4b6c28b050e0bcc12740098e3e) (q (ReplayFast.packedGroup 6 0x12a2efc10918aa177a281c10918aa04d48b786c1017a34c47df41358b621b04324948b240e042636080bd11661a742d8810909b6135c09a9381126e09b418886490ca219ec8b783251b0e46fc82b901c862324dc8f98ddd0b26361c4358325100909b605e893708b2407209ac10909ae133426d86c1017a16c4136925f026a47cc41488270c92194489f937d0cf646fc7a8857120ae4eac1c585df11820c44273c24307390e2e0248ac8826b09b408484d70d8216c409a867b0716177c4609397125a415c42d438b821204d42eb867b04da497c26684db0d8216c4273892d20ae076c281838b00923d42281c5b11d6a517456c44e78212175c33d826d24be133426d86c1017a22cc2d888c11ea20124273808d0b262b649d3850c89cf16c4870945d15b2068c564426d82121b0405e85b104da47cc41488270c9219446c885d702ba38c2136c10909ae1b0469481350cf617746ca90590b623a44235938321a904d636084e702131b0405e88b30b620424281826d126e248c41381350cf619dc6eb8463203904d605e88270b62192c09a81ad21b9248e05e89370b624d8c9b3867b22de19dc1928d871bad15c6a338dd684db15c413686770cf6140c08486c1017a16c42ef88c1124624b455bc8271bae187484a49238a0609b42b885df0cee19ec08486c10b6211c442dd3831bad177e3608fbe8ae309b433b916f0cf6140c36080bd116616c42b888a90ffe51d4a0e8ab70e424eaa2b8c6c105de18ac13686770cf6140c08486c1017a22cc2d88571104e3d446eb895f0092143c42d88bf125242d449181a70bbe2b222b8c26d0cee19ec28181090d8222cc2d885711ea2257c74881ad0bc7148c32845718c5602f42d884731bae24b41da888d156e436a136c5030d8216c4325826d111a15c478c8e668ae318ac2f180e10ae1140e05e86c10a0645bc698905b1f7d42de15682b68a0702f445986c102123844281505b82121b0405e88b30b6218ac2818677237a42dc0ae846d1b2a194482d89290a46216c28251bd9b22057c1da8650a16f1b04084862b0b624e0c718c017002a40e26cac15d08da416c49645038b6219243258c8f02ba4a9c1da80150a6e0104a2d85991b290ed62c99442821302f436085b1011e022c4149381076a19ec28193970212006c71890e11392416656c8fbf917e18749fb4ad983b618ac82c41098a060ed433b867b0116023c36088b30b62436c29b84bb021222a4a124109817a22cc41483b501161b042d8850321b619ec0b08523272e3d444af81091995257e315895e8a0702f4414846b1d210ed636080bd270220a4045808f11661a742d886490c9609b444688a9125a0bd4237846b1392178c31583b51ea23efc85b81610a06006c56c886ea36b0124142518d844e1d4210ac3190f0e090410a8282a2bb23042378247069a0e72841c3a90092504a82cd205076604ea7dfc31d00ce3fdc437850327f609041444f8fa89248227a8cf670f19077e18e927e817b077c05e4de3a8022f8259dc8ad210529f600a8fbe9473085c1dc4a018efa2e923abd229259102f650080bd0b621d5c8b78a39115a2cec06e85e70c1e29f26d2d05522b92cee51c88ad0d8202f42d888bf0c3a4abc76d903894fb22cca40946e947328e4454948c94731b043ab8a7d0b6228e445f93830c3a4e4c3034b1b8d8a4f7c0094ab78c56378a51cc0bd0eae45bc45994810b6228e4073860f28dd28e6360875714fa02f433c86770b6218ac55b8ad10b3e28e2568c08d0a62436a55bc0bd0d8a4dfc9ef949494fb02f433c882d14ef22fca30892c947b0ed41414a39916616c431585e70a1e048470c4757a40e16c4360864b0eae3c642f1860f04da22a4a37475784da22342d8864b25da192405e852b0e66320431594890bc646d4070937f0ae3435c30345019126223c91b448d8f0a4632244c46f0a01113632d935c817b02f40efcf8f291902f622688ad03be1b042d8857109b6135c51c88bf0eae136c26b8a39115a16c405e867b091247cc9c693b321b502f626d88ad0b621924325946323fa47cc19780bd08e6249473e8ab7091a356a51cd25f115a16c433c864b0c9246f4a434571889a22b40ef86c10b6250f453b8a3d118215c41a188a11472311c9c6867721b612ec9ce4a77a57222b42d888b314ee2254a12941d22de192253bc8b3257222b42d88e9714ee45bc33b8227283a1d443909055246529de2d8864b065e4cca51ec8bf147219dca1e81df089a4ae445686c10b6212249c693b321b605842919144891322b42d88925125a252c246848908c2118c6ad8dd7272a02243948b1a9473481c226c44d1403136ca4647578ae2311c9c691f321b5139e2d8948b0c911136360844d115209b433b916f03be22cca0e87230cf616c439093ab09ce4e0c87044e7915202d470885e6889b139c36085b1189222cc2268a2f0c8a148c6b985048a4715dc25b90e0889b077c36085b10ca244fc29180b508991a8e2ec8606889b31246b9844d0bcd148e2d881df0d82139c33c90db271a520a273c6c104da22342d8864b03be312419789c91ae6178a197d38d035a24b213ec3b10ead09b62d88f5d28f9077e3608ad103be4a8c13684db068a22b48b78677044e1044a49949709ce411c53e80170bb646d2136c6c103be2b4426d92b904da4e3c9518345115a) (ReplayFast.packedGroup 6 0x44942b884ab18a915c601588bf0b6e0abc5f38bf917a60cec2b889f11b8231ac07787c18c1e34822b8cbe7243a2a644fd85708957334c01587c109561c4c3ba880b14c6389479384e11325202e1578a9910163bd42888653243512ae2db82af0d6251dc255860f0286178c4c94c819c2234822b8c2af0d622f9c5fc857117a531566318c32988f0abc49a893912621ac42359309117e16dc6238c3517a635bc3b68c490ef250fc5d28501007a30242358e9105ee22fc2db82af0d6237cc5c586231b3a224c0249430988f318c1578935127224c401e86b108d64c248928e9106020bdc45f85b7180a2f3c623834522721044a1a80871ade3a5c6244c4797ea2ee476083fd1be62a745c38edd1c4235bc6b082070eda46d45d04b6f911a22547fc4b1b978e31346b74ad99052040a568c15d21c11b063f9886e87ef37cc5c542af8d8216dc45f83f709d60aba557d3fd178d0abe36082af0b6e22fc52a803d155e2b264648ab7a6b24d5a557c8bf0b6e2a4e07f8f9e9323496c4c84a83a4a2307a53ece110c0d29de2db81b1035a178c6654a55802651321fbce110c050aae2988895112e2a4c3dd8ad100320aaa1fac3f525b60fda51cc9372449280685981f3049d0d9e460847106ce004c9f749ef91564e62491c2c705591a768db8bcc893b12745008c2c893b1dfc7f04475803611d2157c6c1007a12744169397055e3a449e7869d10b71d1c3088c1f17961ca460e4747980a2f1c60187298ee235ba2b8c33b0ae11b165ed861117bd1a7624e82af105a1b049cb8e91279e0ed22efca9913f615c2157c6c1093a20b41578a768ae30fb47cd4523811e51748ae80868a07338c5d244c198121b8c611449d811e1b0424e84c1119113fe7ad8bb8898322fc2db860f1326181c274945c893b11ac24e88291d211276157846b0116023c36088bf1d2224a485782fd129651c401e84c1093a30248128bd2893b130415786c108d600f424e88bf1252252c62884fe8a0322ac94744ff978e122c8108b98898332f424ec03d0863127460242af898210c436082af0dc632f2260c431093b1b8c60f447589d24512218c03d0d820abc64e43b99be62e1a1dac6db071b51dc3b88c6b17990c6660f877518450c46578822300d90abe41488b3125e0abc492902f05ea2234436940d08e90abe414892f125509b62de84b721b505864598faa82131284253917f233a0b5c0c38430820723049b540bd97b2237c5d740b9916e2e6201ec0bd007a1ac449a92e8807b02f408488211166058433d916f1a3a00f449b82ae807b05848b780bd0212208433d8d1d1f324c7405c86c1260a1a742d88103007a09b404291dd0692037406081b1125a225421787b5140a3872136c0bd02122084459816122de19ec68e83191f324c7405c8fec807b040c05e8109104222cc0b0916f0cf6347418c8f99263a02e436093050d3a4f7c58d803d28b601042ee85db0a15040e0b0916f017a0424410867b1a3a3e6498e86c10b6209b404288bf0c3a040c303426d821202f445986c101720584136882122de19ec68e83191f324c7432985b10622004ca0a43198b2614c4a3d4311817a208434e85b1112a230496a87b515062abc5118a55051a4442136d16f017a208433d8d1d1f321a743628cc727be0a8444a889d1dae516c3db892d0c8a4b1c1f08323253e0a120b0c5b10212320405c86c1017a2084a4290d5093a1ccc53e40b98d8202f44598109260a20842d8808b017219ec8b78d1d02c24c7418c9323111e2254437861d1bd6181c27792b681731b0405e810910424e5c9c0910101164c142d887330c96272405c88ad0a264ccc2f2826d02aa06040438edb068e4d9451c837681730424880808b0b621b0432589c902861ccc05e8821272e22cc0159381011e1a748718311097e136c45f861d1bd63a4430385e509de10d417f82f50e8e03bc05c886f010e1ef428084ab040e0e342608bc317c20e044f79172871b30bc5f48bfb17aa1c2c3b883e7199d0c460849101011616c43609384855f0c94436426d9a3a01b418c84fc82c334748ff413590ca0bc43da4109817a1a742d888b30d82042409a9381126e058426d84cd09ae09b48ce83110c92194433d916f064a361c2b8937d209e12920adc5ed094904d608488ad0d8202f445985b1026a19ec8b7867702c2136c26685dd007a056c4608343252636949d482af23e6209c394913f13ce4fe2157c8c1017a16c49cb892d10de415c2c98dd682b71b047df86c1021204d433d916f0cee058426685dd007a02f426d85b102b647cc41488270ca24df45b78f5082b71b0408481350cf645bc33b8161099a177401e88ad017a22cc0ad85931d6a24b444c8da5275221ba0adc6c1021204d433d916f0cee058426685dd007a22b405e88b30b6243841da808b20ae056c0d18085125a2dbc1a3821b071a0abc1bb43b58b621334a2e90e10bba19dc8b7867b115a076c72b8dd71592369418c84ff10dd00f645680bd068a41846989047268e524c1b982210436057c0ed83b9007600f45644161826a45bc33d8109017a22cc0b087ff231905862818109026a19dc33d86c1017a22cc2d885df118205844148ab682c3230433b867b115a02f42d89397125a11c46eb8c470cf616c49ca859318aa19dc8b788ad21b605849d58523076a086c28485db1c96))) (q (q (ReplayFast.packedGroup 6 0x1e1c286507f864e1e1c7444f4180262322717c90f1e8240fa67ec33519f92a162d189b28ae31104199817e8027004c3c64041914a1a0c2f2403b8b3a141a009c60f002a005c009804100761db484087710eea15c49b9850b0a1a136c2ce8a850c2238ba6e9c7ef1ba541e6313868304b941de03382a1228d3a1649e8e84a0b7178431f84bca0b3063c34b45538aa615643814ea38d023a8a6ddcca701ca3dea07dc62500920ebc07f80fb1b760102827c34322b141068a5858aa073012c287502f91120d7a816c899112e22ac072902ca03b107c3f7893d1da53fb62ac837722c617743484fe191324aea7dfc6fd0e0a06240eb4fa5a0aa063c39287550ab212cc03682c90f713e7e2d988a909aa17a482a875483db22a40f64f9b87564c9a527d27b149d3e665aa803d16e13d6e4698bd7007a2f2255ccc450d3e30620e1cbf3170a070c83c40b3957202cc8d04f2787c20f6c0d6900e9ddb3e9477691f09e133c245ea4eeb9dd63112774cc1118321f1c60a4ed7979211045f74ecf97f619745f64ec19dda3b9a1ecc41307b13a4635b86fc9a4b0ccc1f38d249ccf091459f4e57a116489c8044e319f9243241ee41db830e068c0ed4e2597fa2f045eb8083188934966928db0947f45f451f83dc9c4339dc8f8890e9b830d449bd4d83a3f601b26b2c22700d928fe1a98a3e94a7296c8b986db097e183c2d785e084db309c30b826c8cab434c60c8c250caa302a515c8c31122224c7b18399072e1ae435a8d268df71ad437d4417920223fc20b8d4a94031c4419b87db12db1c6c50b417f87fa05fa25cd055231d0e469e68f64826f228c0368cf91cf503de44e889f0979007e312801e807f0ec40248a010511007e09b83b1009204f413e80d50392007c07b803f0c0a13a481c40f7803e04dc37d401f826e01241d8813d01c6360c00f8f0f0eda1e141c8401f826e09f40e48049076204f406a803f25ce01241d8813704fa072401f813d01aa370425c801e807f085c07b8014803f01241d88137027a03540718d83150a294c01f909b12da1e143c38a2b1aca007a4b6d3c1217112e600e80170b7212e427c88b312da195c9a44e1d8aba1a426ebc6c91bd537061d880df0bef073c4b84137916604da1c8ce0d276d04de07f86250bee0e4409b84eb21a904de3128391026e0c6c859821701f613a42fd85ff282917de31283b10092038c06f811f1b7648642fb84e90a1536ee00e821720be35e400a84eb217117de90c84cb233a01b419084f30512127c1c7824e89e7023c045831b0512349c24f4391876201244b8850d0a16073c2a9919d09e601b2133c21704860a1a09bc3b126ca012409b8289092e4d3209bc1370762223444c837504ce085c9b290770092075424d83910c4a04f21c8c04902520e44127808f060239fc3009402826f0ec402481370bee25c21acca5920fe082c3e58a990e1a32846df92fd06b2101450b8db992e63da44084d9591fe155c3834d918aea16043824d318d0e3caa52ac60701fe2952667c5af28ad1ac61fe8441154a0aec5518edd1bda258c1ae90411ffd07be6f682ba833352340f7819918821c7461186b1033252346208ccf11910666356819899a71b8c605419999a6066421cc8c90632184462641999ade10e20cbc199032e0e02669d491291a334c3ba8bcf1b763ba2669c6db199f183c7744ccb984e26f67168c0c8d631b8c604465b852a1e72136c515171d07be0f7865b18822f4c635860f1dd209b232dc1ef29221e343ba86ad007a252418c865b0dc630120f7c0610d5a31240f7844d087310e45e5444d989235ba157cc0d05571b8c613426d98121b8c3568c2283df00f44a4844c807b00f415786b103de26f4047882b04da0aac4924c8185a20b5c25249bd83de0abc35885b7117e3b3c2558a55036232020f7c03d055e1ac40f7808f105614c413682ab055e1ac42db920084db14c441582af0d62317c6c089bd0ca24c749a741ef807a09b40f74571802e36e2136c2af0d6209b446085b70ae2041c52a4a779f6a2d022efc14d052d09b6416939683df0abc4988939126a00f40f7826d0bbe318c5e745df855e24e42ef86c798c62fd22efc2af126215c407785b70056524436388d5067610dc6e085df13e11b1e1578935126207bc9694571917e3204157426d97ce310446a857083df44049bf93df002e004c840801f0eea488a0b6c19502da07ba01ec2af0d6209b4363803d2286330201ec26d007a0abc35885b7117e3b3c53b8a54997b19d48cf8c5584462bc22efc2af0d62177a363c26d007a0abc35886c7148616dc45f8ecf198229541eb91ab0af6332c31193f4988f1f343e7897294872304234892884db00f413688bf0b6e0abc49a86b1065e2954310919093271dd4712480b802e004c00a8a428def071c24246c7855e1ac4236815d0d8e50cc44b86710c95148e10f874e807b0abc358803d09573b3c1818cc084db22fc2db82af0d62192c2f186f70c0500f62db803d055e24c449c893501161ac425582eb08de4e5c180911d1016148c13683f713260abc35885b7117e3c9c3014993855e1ac42db88bf0c06183ca3f480b89560abc175803d126a202c1fbc3f71811202e157893509561ac4237939706020d2c88e88c90c1e264c2748c630f1a35840208c4922362e82255c2af126224e449a8c4719a6) (ReplayFast.packedGroup 6 0x4e3e0719004948b307c5228c269cfb2ebc2208bc081cf16c49c786511cfa039a9c7c5bf00360234a3345ed895212840d385ec9ffb181c7fe8138a70b062c169836d08514db6777936d18794dfe1f09335055941468bd8d8f0ff641429bec2ff04994dee35b8cc08d630ccc45d86b0a283303460288b922814dce364882719814db646e8c18a58f4adc15292c6a6d720ac4168f40a2f3053c1f14835823a20d228ec51d22f14da63438c7286cf279c1b35367886e35729b1cb9b0b462e628ead1d518194d764729193142d450e16482cf22854d5e046808b1071404e80980cb15b2452a9a7cbef087a2f72060c0c10109032e0658cdf06a94d3649381b512492b8623184a48403060c57083dd04020ab29a4cbeb066a2f028c9d19317ca238460a4e9d89be14126f1c4471d392a9e8718edd1bc62a9a6b3cd67211d4cf618082f310d94cde0ea894109514cce3c093e6a5db2b64976449990de12644354c8f8aba41546475309904e34a2881d1031a95474631691d0a207108488152ed918236149c492eca60b07543168706a5e71a0c97952fd927e241270ec9031c3a240223bc42708ed4bb635d8f409387037c4e14b3797e2309c7248bde90c3107c65387f710c250a459b52e98e4608a2973c32910dd0d261a383490109434e8698425084e33e496d50d39262434a89cc0df22714b6e6a58044a2730e8c1b951199fda241a869ced3120642163fd8d4a81b303640424cdf8d76337a826cd6506e13b9e25184a905ea0caa638cc830ab231c266fc6bd1e81321e842933504020d4e1a9808495731d0c2f44a8d904620947a04a5385ca0f0a509c4e918c927ae0469138909b1e1c51e41ad8fba1f7c0d691c48f47183c282426d868a0f820d6c8210fbe34743ee87a1104a208c7a0826d142628d40d3884f10121ef421a89eb186230e45eb870b035a0e6c5f5833b0f46337c5d48773190d1e8e5f58435178239a496d8fca835b1f7c3ee88250f462134429882110463d040d68d1d0f4209b45098c3918621ef422b908d07c22ff41278331068a50dc5e083fd151a28f45d449eb90421f7c68e87dd0f4220944118f4104da284c51a81ad0f4620243de8435119e294c4f5839b07c20d144878aa9153223a46b58aba93d7202421a845713d6498c55c87bd1ad63f2c5db49eb919e20243de843513d6357a6aec33b1fde3b9a4f5c1a7036a06b4329819113d64134072865494a7069c0d6884f10121ef421a8c2914a6115c55c8d5d19be40c45d04d5d97c61ef47e58bb895732a5c6668eac94a7233c51a843507362fd41f08345121e2ae45dc4a13805647145298a1323b5294e2338e6908ba20243de843517b22fac529890f175a2ae65548a991d5d284e2338e6908ba20243de843514a6243c6ae8a1294a7119c73481a7036a06b440487bd086a357c329819113d6413407290d284db069c0da88090f7a10d41f2905513d6413489992e708ba119c215802b04da23a46228c25185e30dc487877115722aac88c88ad14a509b60158a97199a243c6188c2718721dc471686db04da303296dca35152e333448792db241d4b9e51a913307ca10d48e288e9152e33344878c3125b730e43b88a8aa5ab226c965c7b50af61ee2963c89b0b7216dc95dc7b50f76154429a4f1b9e36356295bc5bb0b72021295ac1b51e814a9e78c83dc9a070e946814aed88ca2bb2951c0e1031e1792950c3e107b606b423c447788ee2402949c46d08d63d02647c3dd2596060c03640db81b60212399c733191e021287dd33d03b133662de8cd8a11b0aa499b487d8e3e4aac3ee942d28a21ecc3da8f4110fa4f742df8c8f211a063487d44499036112462e527f92824da27afc7151ebd49d623184611e81442e49a8897221549462da85b3010a224444d923789b61232919c4cd0a09468e89b91a2a45322b407286850bc9489e5c586151811489616a822a995f224444f8caea447223444c8370a43b115c1ed520788ae3d02902c5bf0b7a0212900cb8b1c2e308a6c1cb2f1191021e78b890c810b0214043408987563c348ce8d82810f02240438f40a3ff226444f889d007a24cc29c8ef3124947f63718c0ca3e7054432751f1a2fe115c25251dd83aa18b413e51ab912222348d551198caa38cc6128c37185e446460541c3983a070c6174a3da36a28f28dfc3a300f93f6e7488ce70d6e1a140838fdaa37b189c12e51b797ea1de45cb50e1926a1adc49550818c5a01248404dc98b46437a07dc4e901f532166e48c8521c143361d780490f0a4f5a6fac0491ec604046fa81a9219946ae0da8a92a3431b2c3648f40a32300d401b89591611341e1d88d06a1873d0435d90c2a31b105c67c86890832240a8acc71f0fca423c3a68d678ab2359a8a5c4711e81451648186891df5450e3db8ae910e212ec2ca85349bc737b44ec870b1bc53ad602287b50f6e1a1c392853487d73ad41f545d59b1e17548c145eb8bd6310a89fc55b0bc144e60478478922b17842f2855b105d244e48a8877122544767879402a2230d1420a8ed3120625f467c87fb0306458c10f92a089571adc2555101884a3b4a334c7cf08063ae2203c6690f9a2d9a0bcc36106ba05e41608406a1c300ac11a90a8a1bb24c40228d3112013ede46e8fb698e3228c3f2871f18e1436e1058f69142d435601582baa1931fac48350818b3a)) (q (ReplayFast.packedGroup 6 0x3a643448d4b0d0e47bc8a19144a3df404c74c8d4b10421f7c447888d0f6a032c9a6829b08e53a6641087df00fe47bc447888d149a4d342394cff8ee22f8a0b0c1611d323422528c8db1e2e29444858cff12762f9c92c9256a4c7236c528893b237d496633981610d5a4cb292bcc5917c14906453802e8ad715ac171897aa47b0d241bb5213a56e426c76c82451e4547de193859d0f0e41fc43a87df0fde1fdc6538ca924fe074c2c091e99f2612941818f40a3c3088c6a54eff9dfe087c07551bf98b22f9a809c8c12025405e5a3840712de405c81a8c5ca2cf22a49315141a2822f6c45491baa2cb385c5ef51418dc62f7a89cc03d19fd430e3718bdaa0d30ea43128df4a0b7337c4945023a7a620ac08b4fd99f963c767ec92cc9e37187411e4f019a8e041276cc6231ec53b3e45e93d486fb22f41be4ec791763c6a4c8c99117c515c645d8570949f00f45274ec18b7a416a6fec8bb1bf93ae601e93529d4f03748f04de391ae378a747c8bb24793a061bd8ec0865f06bc1974d7791763c72224c8db089132163bc8c8491e322f4478413585ee04d223ac5b908e90d361a68d7699ef0564a2a4aeda56e47a2102c347040928be1a1913887b30d141ec49f78b5e4e0a418c03d13ed207e01e881e8b6b00f48b344ad86962bb21b3c343237d07b62d981ec869f06cca2240eb8b660d3a06ec34d01d5021606e808482a7054c042415982b20212082c1050109034e069808481af035c04240d581aa02120afc15f010902fe05f8084816f02dc042434f8b6a021205ac0b5010903ae1a780848147028c042401b803603aa076c01b01d9058e00d816282d3006c0b440198032058a12fcd81214e0d0c12f88c3095a1adc36586c91a4e0d9c1cb8831009617cc2ff8085253a133c2858507097a1e0451744ad895a33dc1a188c3072e097c418929d1c9933de2388d2686cf0d0c4558225048a42241b38396895b360485383431156023c27584ad19ee08941244e7d973619745cc4e699d9e2fba6c0c343237e040484d847108de349c08e89e789d61894302425f913e230c12f839707324adc8ae811d13ce13ac70886049abf4b645a5cc630b7735845d0425fa56e16ec44f803d020e097c234909d03f645940fe425f820e16ec08085f9256e16bc461825f125a351c5a58cc51aa9097e95b85af118610d422f89e704be2e1c6af910b18c62e2a6afcb7f0dc62e0a12fcdf3007a327463b910b04bd35561dc8c0499a722fc30286090d961b249634ccb83721bfa662cc630f1a1de45d24c698fca1f748924c578b2213ac2824c518d6e252a59bc02b07092c3e6a18c448d0b0384342862909b636a254ac04918d12a3e1a98d52921f514c62248439cfa2eaa3d4cbcf17422fd454a8be2890f06e424346d3a18e11c486144c1886e4422102c21f0409097e6058bff17b62dfc5f691091801005612f871f25a2097c455803d0fca1f7400a832b05ca1fa478087e70f7a1c7c01584c11166232430786d311321ea44738a9d152e37b46668843156e51a4309939b151e2a0c71086111d4d210e8b788428f53183c45586530f52210e0728fc28f53484c63192588da7183c455871f1d1e495c26792ae89831f9400a8c2519a6097c78084db2571097e01e87e50fba005419587e91e021f9c12f84c1159210c43ba8ccb0f521dd44a1802b05ca1ef43698843086a2c3c1d88a731aaa4502421c80f0056243c6af8aa924822a645448fcb23ee18445d846d3901e1dd4015924f11d2210c54b8ccd151224343698b36961f1ef40e7810909460c1c1f28e808f531dd45a9425f915245bc12f87a894a7385c5bd425f8b6222a49af888104be2a22440cc1f1c2e2e1a3d4cc231c2e4d7c5c54749918620c46a380848b7f467c52940158fd2467c78085b724361ab400a864b0a6605560aa808485cb4f6c7348be8802b1fa48cf832b007a3c043f287dd0e3e16dc90d86ad24620b943d4864b002a05f481189450b7e1d2444c85f110f7086490545f1805617c23a4c5b70d5a192c01e802b1a46312c31186030dfe13dc66283b10be34ebc71a92e28b7f1c7c1a68247118608143a48e8e865716fc35687dd1e021fa443d85bf0d361f9401e8943110217c41958b0f1886309c6288c38961f350c7038318865700ac0ab803d0f7a30245d88c0d119e2c3c62b843506563ae454b8ccd1d4e41a2195c15707ca0ff41ef83dd17da0a9c44f848b0c9e0cac0c484a498af00f46068bb1005650e41fe8bed09161e343bf8b98961f1ef429987a906a60f8c1f0843507ca50e22f8c5bf1e02055c3f488a90be122063f285bf1e02055c3f4872b184a1b8c6058ec70be316c48b7864f0a661ea41a983e11102354c2f88b0e8b7f3c040ab85bf211a063c62b45bf9e02055c66c83530fd21f943998d81010a41540c685bf289d21ee78081570fd21f9c830887b211a1ea476c865119b216fc0424ed99e02055c3f39061068a4cd476c8a7994f23d0243dc71f10f64c526c0c7331b0214c4328818302be01b4290808486a70d441a946fb8c421bea9ccc55d094612840c4939785a201b28c7cb630aba3b4a0ffc895113a0e640ff906aa25f038c5b183ad231e45346c74a2b820228aa7e6cc4111a644bc01e8c168ee708d43b98fcca72b277c17041ef83de3d229c9c9030d1a3bea7d1c333041e3e8a69ecd3d06b9) (ReplayFast.packedGroup 6 0x16bc307935f0ee223f45ae8c2b0ef23d9c3b6890b0352238c0eb8947165e13241d48df489931f3c48581a924d64d7c6b687d716661ef44718f0924e636d40bb8ab112a6258c4ee84c927060c1c81f848523024c52264c1a924d62ccc41d87bd05b60c7499e8313216240fc1d79314895f183c43588750a1a4d5c2bf82f70025075e307935f0ee230ac3bc8f670eda242c0d4926b16661ef4471859d23ca12bc91484c91e1249cc6da8ab112c6075c9ab86b910de0c1c1918485226e332a0ebc1a924d64d7c3b88c2b11c63c246da8aa915321db43078b330b3a138c1a4890b03ae146c23c8f410d6a1bec9a986ff1d46312c3298fe120dd146e6b6935f0ee22d743eb8c2b0f9e06a493588fd24e605dc4a989dd11c63c246da8ab112c61de47b3876d12162ccc41d87bd05b60c74189886f0902162c17e83e51e4e1f1a264c59d0c1e230c84a935300260c748d2830310dd12be3078b330b3a479496984e30d9e30ac3e788fd16ba2c842e081a924d64d7c6b687d70f7a4c5455d8db9118642549a9801305b60c74122886f06060bf486a8445087a472c1a5839d095e132410381051dfa223c1ed83e31e3206047e8801889c713a491944c9a5a62ccc2ce86cf0f9e233c0d4935f1ada1f5c1ae8d3d136a278c40887d9199a2062257d2d31666167461587cf11fa2d7459088cf035249ac9af88e51ada1f5c41d8889066e0ce42578213136a1f644b78059139e253450e82950a36138c264879f130229c24dac8cf02d641140eb89e31dba333454e8ea111d61a6c32986fe895f26d44dd89b912f6253450d897713be146c27184c9037e0b844b184aea1ab43546e781771dba04444b9835f06ca26e419b8212a6a71ad4140509591861ae484a51e5966616743678c2b0b8206a4024850f099a135c8f28abb1b720ea49d780e101ae01b41218323216136e60d48abb262a30ac3e788fd16ba2c84935802b26be23946b687d711c63c2493993531d7e20f40bb82371b714ebe5998cbb0092167448581a924d64d7c4b881b903a2373c036927328d6420c93cc57f1071479607188ad075e51e46f75169888a507a83ec81b23c93f9e1d18fe69fe741f447541a99fe64d7c9e9877127462ccc7b383270eda231c4718eeb275e4d340d48f091b0600fc31290b3003e01241d886e3011e022c543944905124cb469390af24f208bc8b48dfd088e1f1c1ef895f24864f5606b813c92bf13a4266895e835306a44644df7874a230c3128049069a420c6fb92b703923d8c7878f4083534d7c9e987711ece1db49d7934d1666183c3088b2f265a012417790831bee3c3c0d48012a7a7238c7f98d431dd53fce59989370f7a4f4c7f9878ca7a722fc59993d3126e164c93a8928a7a72ccc49b87bd23420c7c414886d0f0e3d429d5c94127554ebe9d78f50a78322cc43553b3a26e40aa9d7cb3312821ef49d5c327220f16748834ecb8cc23b2a961c595258547c649a8e5f141f337c4924177880200ac756883d156205dc5074c7d8b3a21d242ec1cd128221742cd91f097cb057463e47c797ca1f1c5f047d78fae1f3461553a98afa15dc32452c3926e4b0a9d3c6c30d7e3d029c1c86d13e620e29afcc290f8e30ca7f9c76d1fe63d9a9a9cbf311c63c245ae8ae3164249cc0f7496d867a25b29a6d34d18391f669a98c2b0fb2325a9a9c7cf0f8e505a9a6c7c718414cb660387c71805116e22d845d1e814c56a058bb6a5a72e243e38b84a5a30c9403652c799be24aa95cd2b90356006295cd2430356058a570c1cd15c14abe42491c119bd4a761919106a4b31fcc42051e588863172515c6231455459e3118c64a2870ccc22742ed80560bb28a0c44121a90196459806496cf1aa4222891080cb2f8c8b38be32282045c310925916ce01943948be080cb2fac5ec837b112222340158acf169222a445588a317b62eb45f4914300ca501a5b3d25906f618845f1914117d6479445488ab1146438c5f4929d1532350c3ba877917ce2e544a0859d064e21d43de87ff16ce074c3298fcea53b2f6c310811722822fac448888d1f4e1e346f992d3086a1de45bd8be7172a341e0ea89411a0d47968f28be2a4c718546d6525997c62f0c92c91e597c21dc48a091e4a4b318845f188a924b22f6a515c3a7145549663c68df30ef22dec5ca9257875228aa918c3fd15a94506448888d2282459c35b8fbb0c0e42d449a8c6317cd459e8b391ef8d8a23228a0c621228146fe93a91a11251464e928823c9db73b6c042514397d62f0c5678b49161a2f6477681eea273413c4f7905f20471c8404244b9a72612e481e4eb583aa0e9c2534a518f0e390208bc5bf022e288e89c91928b7f2fa4172803d1625045e5118beb126200f42df8eb514a2352c343902317c21c7c451897d022e0b24169882b0f723e9429a502394462fac49885bf1d3246fa528ca2317d624c42df8e9917ce3ad4847925694473c5c3398eb50b7e288c811890714a22eb4980852b2435294678b83571cda16dc52850239446228c9318be094473ad478b8673211e46ea2dfceb5005e24fc447889120462fac78b86732462241463984210a5616fc9088a22a04700bc446893f0f164e248114eb58fca2f843ef91be822f00f45898be91d32045c3f291bf17c1045e8a2803d11fe4b6c34482c91d6a451c44a81169d3300f43ef90131042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31f654c83f3077a33245ac89a516a222a44f28a9907e60cd41af80c313ab3fec3298e14934b2a6470a89e507e60cd49e889d5066a0fcc32e89e5279200ac46a8335142e2a647e5807100de01344fd8c7d134a274c0a681c523d531f601588d5066a285c02789e507e626e46a087318e623f7a4eaca990cba3e647e5802b00e201bc02689fb13ca23541f9833502620d7c96689bf019217140a68a17134e27540e24c559152136c31385e71b52226c3298df90ea908fe1f980c5197e08fc36d8779164925e6149897894930c7c4a081d5266e129c82a8ab480fb0d0c84d8e0300f9231e1b9836f115608aa33dc4cd15f6179a155c67b007a19bc60682ab05d6207e6f98b8e8cf7207c01e88b3184e19ec463916f146b088c26348c7807a47f233dc03d1f5e309c3ff867b23f9207e01e8ba9007a2922155c03d11660aac86a8c44855700f415587230e42226c44a888f1192183c40f8c270dc6185c6068b8f09b63e3240fc60f007a19bc6068615171e4d8469044b18c2a2e3a155c2ab007a30e401e8f8a855700f41558bc111564f8c8cf916f055d0aae2588357007a28d463e82ab181a22a462a9119234d0aae01e84b118fa0aaa258c03d17ae30e43298bfd07fa45ec6068df30dc62e3c613919f0fe632f44468891103e081c3a886ad0c463eec69084b126c203fc99190bb1e8251743c68a1b0ef22ea240fc7f3066600f46368d3d17d6231c66e92ad2556514440f8f41235640a265ec03d18722f5c65e8ba90ef235ba8bdd25922dd31568b7867b18a931f68cf8941064a1fcc63e5119a2de19eca0e87f308162bc426a9475058e057c87cc35307c1435601e8679181a19cc1554c53a40a314c7c1864ea1334364a254c7582ba31d2842c89f1a764ada837c8c3197138d6075861d061a3d4c2f38b1f0096021403684e91c6935fe6bf9360a0971154908852b265541164598f868973229c25c502d95ca45dc9c94ae591fe2b944815023914645ea7f0d205031e062c8f9853301813f46337815d0d66367a7cfc623256e42527c6c0d70bcd3cb600e87271ba13c9e169818b00d93c7646183a509f20e5c9d3845b27521832784c4771c393bae60a865d180d3ba62cb84d90a1d3afe27a81389d471c7c7d587e527721d3456284d9099e023c5028dd09c6b15542834e2f949e46b48b74df98f7a23b24d6c9ad038d37463da87b90af614d26dccefd106d35e61ed846708ca3d026b6c06b0aba503a64fc08506e52b061038ac083af22f40eb4b5f9b1e415416885ec96672fbc32c8bfa957303640604a718ee230e250eca1d266a192c32785791e8128760ae8c9e9437023c1208a7e8807100c7c688868deb224c44f85e086130c2422188171c5d1a965b3897b206a37e211acbf50e461c8444d88a9046a1db43bc8775172e2fe426d825d0bce2c7c06b87ff16fa28743a84235978a1a945fa87230e42227444d88950e1222a426d85e10bce2c7c06b9219016a2df437a822f046a2e5c50d8a1d844644dc70b8bf094371e1451e87510aba4e5a352c8a9136a1a9237acbc5175e0ccc5be80c3117a1bd4270876714c629a44f28e1306be0dfc36d83e5086a185c1ee8bf119ce3bb24c0c8a906ea26041b749dd9146240c84289008d4b226c3524981913a3e7c1a444259b1e10944c049b58e46408a4c0c8ad0d1a363c67c822713020ddc44e834909aa1d524c0cd8f044e1a3467c88ad0bba260247ec8ad20a20d1447e8d8f0cf223d4113911906ee26063aa939f204523f61a288ad1dfe372c67c87f901ca40b48238ab920951f6603587f916bd1f5e66f8de91e811f1e5c88d4917711bd657d909915d918061a692128bf719844b9451b817e3742264c303235112be493892508d6337a0ebc23526cd07060158e3483533c7470a40b79ea2070447180b71dd600f4774936d035249ac9af88e51ada1f5c599878703ae4d3432c88c90c1e185c30892d3265a16bc4af8487095e0ebc98a84c921063c22264cda3153a0ff40158333148e1e344ec8d3d01561dc415f80d116ba3cb2257c31d01160124858824126c243e2243c8bf234227dc5498f4083af2ccc3c388e3016e3bac3de859d126a390494e8cdf27664cb4243862d03ad121e47180b71dd62ccc3c389350b3a390466f87bd10d6209c7a0929d27664cb438281cb03af37cc96941c191c602dc775803d1dd24db40d4926b16661ef4200866111d62a8c4b18f510f0e232430781c10b3a24d4720910719be0c1c2438704838306a493588e3016e3bac01e936d08023ba433088eb153a2324307935f0f1a1dc45998f510f0e094455189631dba05ac029883b269a2cbc37181c1009222fc99682e10b5e257c4ee89b701f64c540eb83a91e1242945238213018607849b08ffc83af01248028df501863e3a07dc3af271d02de5998f510f0e075c99688c9035249ac6f992d300564d7c4728d6d11c61e343b88b2116ba02dc1d483af1e124c5475f85c30ae102de0eb8b33265a2324308934d0b3a183c6f992d30092143c65d84e909be01ac03487bd121612bc009931501f604f409f8d0b016e1bd476c93fa81f7075c99688c90c1e06a49358df325a6233c01588e511c6040430085fb280e3c22009c4e909d6012430780fb027a04fc06a81cb042e35e400942678092099c2ce862d1976143c25880d501f204f20ebc8c91a86) (q (ReplayFast.packedGroup 6 0x3f8c966471b982e2b54604405993ca0cd454c80ab08c612d47a288d507e623ac1f887571f96151c65982bf00b229d44b9802b0d9e1704408871b165a2fe41618cbd0fb51c6e54c88d507e623ac4f280ab07e21d5c19a8f451f96151c65982bf0d9e1704408897713ae26ec01589fb1d8618a435ec6330d77285c6b087308c5323541f98335078247ac1738fe28a7f1b9450b44b5815612d429f8939117e43149c48f408a7f02ac4f283f3066a235454c84630a7e0d7c0618cb3040e00f465288eb18aa3baa25ac9e507e60cd446a8a990156118c29f835f018600f43148ca511d6194c25a8eea8c53023c4f283f3066a235454c80ab08c60d7c49c803d11c620b48608895111a225c47586290cba17244258a89182d18a6231803d13f62a6446a83f3066a3f2c47587bd0ca637e45628f3f11e630243e88c028a7f00f423183f315323b0c60b8b2d15de00ac4f28cb305871d5c54c88d507e63f2c47586610586311a231c03d0eae279454c88d507e60cd441d8fcb11d61ef42a386bb08c61f3c0158f4519660d7c1f88c4700b229d429f86290d7a2c6456a8b148d7b235419a82c317fe17140648f59142d18a63e7854711aa000c50082c30b8a2ffa29fc0ab15323f2c3de86bb08c614fc11fca991f961e2c05b88a90b8200ac3e783f31b7e235447586530a8e1b3c3ab89e5066a3d14659835f07e220440618c471ec217944dc860f0c520b0c0018afd047e084a161c5470eae27ec46a83f3066a0b0c4d28a168d771aec3e98a9911aa0fcc4758fcb0a8e20ec3ab89fb13ca0cd40158dab142e3d141af83f108063e440f389731f5a382c38c8793078a029c59289548d771f4c54c88d507e623ac7e585470f7a02ac49a803d0eae27ec19a8ad316222fbc0158a170e12215c1618bf70f6a0a3435d9375077d1aee19a83f311aa27ec055893515323f2c3de87d30056215c3ab88eb0a8e2b4c588803d17de285c1618bf71bf2238c73486530d76337c35e885923ce249c56280eb111a3cfa161c8d50e361f3c16148598e121ef421a92cd149a1e4c5fb485790422fdc7058bf48fa72a6446a83f311d6194c0558935007a27ec47183350fa639a45f7863307821adc30d8ce7086a3a4438090e10b2a06949bb47d3953223541f988eb1f96151c05586cf0eae27ec4f283350fa636ac7a2835f07e20afc2e2881112e62c544d247d38b4202ac49a86b7117e186c6738655a16a37aa29fd02701d5118e01e875713f6279454c88d507e60cd41de84630a7e02dc60a8b2915d630ac01588ed1966197c330821112e626949ae453f815624d44fd88210a7e1954963453f886a11849668cdf051a1f4c492446393ca0fcc29f8463040e35022a9c71f10421ed229fc72b015624d441d803d0eae28544f28a9911aa0fcc4548a0f25da3bac60a8aeb17a2301c47685a31f2e50846598b89057e07547d6853f0c6e1a6c2e74463815624d42a9846308c23d042ca882710171e044354553815624d4471898d270228e4495882710162cac2a9874f0baf22544944553926a07342a9803d10b2215c57087030e0a175c82c4b2b8eaa1d4444a900c931b02ac66f86558b3a470216fc78320e102ae01e875713ca2a6446a83f311c60cd47e588eb0caa00ac5998adb181e3b3416f8c47131a0d7c6098e0b181e17040558e1701a10b7e54c88d5007a2ccc6078ecd07e623ac16f8b2b11c6195460a8c7d0e3e2b6c4548a9911aa0fcc4758fcb0a8e1ef43ab89fb13ca0cd4659835f11e60afc05584dd09aa25bc6e889a1245d31f616f803d153223541f988eb1666303c7668adb00563f2c2a3875713ca0cd450b8cb308061b946b08fac966700f454c88d507e623ac16f8b2b11c619541f983bd1532332456f8b1d11aa23ac330802b11523f2c2a387bd0eae27ec4f283351966081c15f8973134a285c3848ff8858727ec7b08793058526963198f6903ca47aa2d6cd4918250b7e01e89e5153223541f988e318fa0b7c6078fcb11d616b449b89a5166516b601e8c7d0e562a6416f8c0f1f9602dc41088d507e623ac2d686530f7a27ec19a8df91c3e10d4966828d0f6a223c44d90c51c05387e01e89271256223444b85791c072b1479f4df98f6e1ecc14688951c3e0efa161c2c307890b7e01e8c7d0e561d5c4f28a9911aa0fcc1de8fcb11d6330c66480b70a8e198458e8adf10422bfc4b98b9d197a2fc449b82de997b00ac4f288d507e60cd465e8daa85bf1ef416f9071179633763b68d6e997b3e4486d4c7d95320fcc1de8fcb0fa2308c6648c168dcb0afc372873093ab01e40a6475793ca0fcc19a875713aa030c1af475780a201340388073009e01bc63e941713ca2a647e58757169a26966d587350f191d5e028804d00e201cc027806f18fa505c54c833511aa26945a88fcb0fa22da41f988eb0ca602dc3de88931122223444789e515fe2cf44fd93ab16b219645aa8f9920361d5c7a08a8d149a1ed414682f9077e366c2238b448eaf0fcc1e1852b01160ef49d387570c96019c0a190d71cf23c745a24a0f911a4e2454690c1141d27561de83f3153232f45aa8cc916b226944ea8b50997b26945a88a9911aa0fcc2d888eb0ca632fa63ec9a516a2279454c88d507e60cd41de88a918fa2d542d88fcb11d61ef432988b3197a32fe70885e4997b22a40618363040e3fe43a8871f24bd) (ReplayFast.packedGroup 6 0x4c1c080916120de0bbc2be845a86eb0dd446447198dc62d42231c3a10f0a44e21bac3430bf62cf41d08093012a183c2318b390c2e18545ac8b51115a16bc84a88c326a63d0486791a5048a10d422d8a33169a03bc9818a0b133604540618fc300820dd48a783728df31c6437c44638c1e17ec59e83a10dbe230c1a68b59256e118c6fa4793919e025404c869f0cb2389c47547318f0634da2a4c54901b91c6e3c2904e8e332cec10b80ea8df3038c4568b3b044237ba36fc8c30c011af606e84cd0de919b63bc8d508c530d0c453841f12cd17ee0378071009e01cc02680511a923daa2efc3fd278914fe26685e0896b32349e244638c22185c5a885d11671106e7d5841b11463a8a20dc8a320ba4b821e2cc5916d102be1648d4a80f313342f34005815e10ec93d8005111e225444d871f0e4e30c461c8079171e0f146d68b6b0c1e309c2f292191a410f1603c8b8f000a1c7c6188a71108901e60028727113a226c4478a4b015e10ec93d8079181a4d8478e8bd723ba2c2a03cc0d71e75001652580af000a476c10c88b307ea30346f98b8f21660c9c7d74005815e001403c8b8f1be630343c683f5052f29c46184079887602bc902901b149649ec03c8c3114e22a2c06e845b22c101e6057843b24f64d84002920514963fe45b783f51126303478e8bd7204a23243e08c26800b3ebc0028a4b00f2088c8ed4079845a01e412dc2971191001652580af087649ec0028463240a096c1128221277230c429583f100da055432588310411096e7d7843b015e118c902901b14960eac93d88b3064e0a0c1e2841b2476488c16c825b049d0f160578a4b214630c461c877108c610ec93d8005078a44b2231ca4b075602bc21d927b042e3ebc459832721460a0c61c8c3103f61dc43dc83c58a560fc41e2425b86920e7c12d8ced06de0e540fd921888971c7c11388ab0e9d10ee15591da87e30d2404443c5852e1b6a161c1cd0df22a345134297981a20c43088615184e4bdc5c7423f984e18446064005800a02be00a91da800b00141a88727261a3f1482584570a621b7a002c0af181a0014613823f1f5d00161619205052e467c1a9815f000a4c2c50e42c388163ae214bc7250a6649ec8d6919e847f08fc6188a711c5908fe15592ab285a49ec00286df06a614ac22b932a841329c436d4171875610241a2894e815f02bc392872702be05c4002913522de45fc75c41718e4a1c9c0af889d0f6214ac8bf83e0815f02bc82581710a5614c48bf8c751e8105c67e28e2e815f0d4c1a885331c5d01e638f8015208901663138897111a346a003c06d226e3462002cfc5149d000e1ab8059000200ac0018a730d9e27941f9833506be12d45d482091e962bfc59a802702e21d5c54c88d51f9623ac2a3817b12ae3eb452082c3000e19b438c93ca80070944057823f015e094402c8001005612d4013875713f62a6446a83f3066a0ef46138cc91f9623ac15f854712ae1b944d38a1700f2000c00281e52455067625f8da88263189c7e740af93ca2a6446a83f307e223aa03cca9911aa0fcc47584b513f64b344df81e50c66000a003c4b5004e2a647e588d507e623ac2a382bf0eae25bc02c833506ae0b0c50b8a731ede118a000c9e5153223541f988eb07e22a647e588d507e623ac2a384b5057e00ac013875713f60cd44ab897312ee269c4dc89d70262001c12886e5142e000421d8003000a07941df83c508960532001c4b515323f2c15f88d507e623ac2a38757004e25dc4eb89731372255c4d389fb066a084c6df8297015e053403c819d0e61000646a83bd000201d40018b1d042633246df85de82631b3c098823f8056235419a8757096a009c54c83f311d63f2c2a386e5142e168415f897713ae1b3c4fd89e506be1714408843b0c66000c58a823f052d04c625a8a991f960afc46a83f311d6151c015802702e21d5c4fd89e5066a2bfc09889bf06be0fc47d6853f0b8a18a221dc4b515323f2c15f88d507e623ac2a380270eae10ec2fd46bb9eca1d42314c633102114fe54c8fcb13f6235419a8a1702621e4c96641c5864e250475a417193ca0fcc6a0802b02e227ec54c83f31d8623543ea88eb1f96151c3ab8661004e25dc4eb86290c6626ec19a86ba82e307142e08a9911aa0fcc02c88eb1f96151c3ea875713ca0d5c01584b5004e05c41288a7307e2118e367881082e312d454c8fcb0fa223541f988eb00561f5476189fb02e10fd638f88a91ff107162318a9900b220ec7e587d111aa1f541f98ec311d627ec01584b5038a30347ea817187ea05c48f5862903ca2af44e943f5804e2a647e587d111aa0fcc47585470faa3b0c3ab89fb066a255c4bb86e5134e26ec4eb8a17042618a4057853e838b12d4013802b15320fcc761875713f6279419a83f51342273c31481c506bd14fe0f2922c838b2a6446a805d07e623ac7e589fb066a17140648a17029a06740e244b587e627946a041c5a59a26fc4ea81c488c72a6446a83f300b220ec4758fcb0a8e1f543ab89e515aa19846068ad7162a25cc0158fd51a8210ee54c88d507e623ac3308fcb0a8e1d5c4fd8335134a14fa02cc75713f6279454c88d507e6238c19a803d08c612d47e588eb0a8e00ac7a28cb306be0fc415f895712ee269c4dd89d700b239a438d8ec30c52029c21d86bd029910ee03c843b0e63))) (q (ReplayFast.packedGroup 6 0x2144425ce110e0d20b64a085fb167a0c9c049822f00022d1483889f310ea2024857885d16920cec2238dfc822b1fbc63992f2819702642fd8b3d0f06024c000807300e201bc028804d009e232430a8b391ed61b845a680cb219a2d0408a8719812608bc0008b4500561f4c22092c514151b86193907f023b0c0401f409996b21c644548b5901322d3408e8b710bf62cf43c18001168a16bc45f86e1086e2d2485088c9115217ec59e860f0c2e2ce426d895f1f191b86049822f00022d1401585fb167a025c04a8485141637b47a4837f11922d041988617044a2cec59c411d812608bc0008b45005617ec59e87d30882282c6f68f491ffe1b8c5a0833116a208944648b3b260d02665ac85fb167a1e0c015807300e201bc0288095009a0264027811d126e24f45b88b6d119e1b8c5a888a90b5e187466784db1e36454c12e85e7192e1c8c3908f6b0ca648644098cef0dc104762fd8b3d16b204743ff86e316a21f6e454861d09b6494458f411d96b217ec59e83270fb62db43c18093000227cc838933d215e0474422882d112a22343a78219049d211644d8891256e1e4e0f9874e823b04749d38f9316e22d541f28792905b2a4c70b8b388fb717ec59e87830fde228c7fa87db0aaa23fa3edcc7312011f5e2ca8cb10df91f5645190528fa700045a28097012a110424247d1884a17a426e84d51e5648f2049c09316c1177e464860f0d721c121cac7870b3a390466f907f27560c9c4138f41039a2b8482a87028127024c2fd8b3d072a0bac3c380cb16b217ec59e86e311921e345a8860f0c2e1dc459c85af16ba257c11e84db1152162e3918f8c819717ec59e82eb0f0e2d340008b450b3a162c5b6893b01962dc422093030bbe281c3b88ccd16ba36d4451915916c9032e5a682eb0bf62cf43c3859d0b162db449d8001019639043e0847319be069c3108e508b1717ec59e858b141628245038ded15323334464878d0c1e1f445b889351c821f0466f8b490dfa194c4e547d18ee22d740008b45005617ec59e84411b6a3ab45b2875d0fba1c7c7a48a768f8324d48f88e5f104e1f5a2c5c001168a025c04a84850b1610d42208b4916e224d472f905a878b494412e439585d617ec59e82ef167223243c6860f078a18543b88b5916a22d749d585af0fe644dc12e42ef864e0bba0e2c785044a0dc444e8d7d0691024e08a81c5169201bc038804f00e601340288f6b00022d14015844701262d3498185df1416281c6f68ccd1cc21d74272409380de01c40278073009a01447b5809316a2318c5b485fb167a0c9c46486150729024e2fd8b3d00e601c40378051009a013c30e80928eaf4eac8fb87f518e5071646481c5086a22340008b45005617ec59e807300e201bc028804d009e183c3ab8b510c2218545ac8b39117e3dac5b88c6316d2414c3c3859d19762db42fe8849169a4c0c2ef8a0b140e1dc46f68ccd16ba3ab4866875d1e922d023abc07300e201bc028804d009e3dac30785fb167a01cc038806f00a201340278041282e1dc42efc0011ade2d121e2c5fb167a0c9c30b839596720bbe1d890b0838b225401585fb167a025c039807100de014404a804d009e07147b588c9022a318c5b483c514162aac2429065169a2d941778b51192a2db44678ead1222202434d907f198e0e545ac42ef812a025c1e28a0b090a2d34308861516b20bbc59c43c58c1e17ec59e8115111a318c5b4878700022d1404a8edd0f1a1dc45ae915316a2184430a8b591672414c86682ef16da2d045a688cf07fa020c2e48ff2872b33c45aa405f881e2264446805f06eb323c48042ef8bf62cf468382ea838b07140008b45119204542208b4d0bf62cf4039807100de0144026804f16a2184430a8b591672341c7b582eb98c62da20e2c04f00a201bc0388073009a17ec59e88c90c1e0104a0b8d6b1ed5045645f8b70812701046b5941680831e148a9400f82a601b2000c8c90c1e003c0008b4d06ea2d042fd8b3d012601cc038806f00a20254026804f1186071459c861516a216bc9a990951e8209141758b49069611942da839d16e203bc0208a0b1412266c54c81150f1a030c7bd8b6d154a194c8de94170ee23daa020cb41278a177c1f28b6d254e0102175c00f00022d341ba8b4107ce4f1419a8a0b14123b743ab835f16da030c02041c59186003c0008b4d005617ec59e83a902020bac1a68b55256e3e7c76c869b0d6e1ad45b88f4111b209bc21a8fb32605003e00085fb167a2d64464860f0c2e184459c8b51075216bc6fa400180022d6446483c505dd0006000800f1a562dc2000c06f00e2013c039804d00a217ec59e83a51ed61f045b68001078a0e52000c1c506ea2d042fd8b3d086a114c22f845b16922dc40008c6315522da48328783064e25044f987dd16c91f0638e81c580e601c40378051009a013ca0b81c5078a1f023d8c77116c10f1606e889f11260dd43078a130c1e2ce430a8b51099a2c7c33d41c5809e0144037807100e60134a0b87b116b21f443e981c507890e562fd8b3d118645841cb83951a8e2ce408382451e4618547008b50838b183c2fd8b3d074a071459c861516a21e1c2ce88c309c63c041cb47d3809e0144037807100e60134a0b845f16e235147b547d1809e0144037807100e60134a0b87c19b5a2d823d8c8c905df17ec59e861116a2) (q (ReplayFast.packedGroup 6 0xd401c90e110121dac5348e1325da3d5c584442f9c2e2c72201c6c925810e1e45f8821218a49d449342c1917e10241a29419251a4682065c0cb0263318c59640cb81962c241608afd02622c7425a8d45164200ac01b80350072100c594876f14d2299c7098aad070e25646da8b0d160a261458844038c421e0c6678df316290b061608b1d026304c401b8d6b1642032c584802b006a1e0c201838512b211042178b04880700e401b8d6b164227d4533876f11922ca430887dd0e3e3e1c58a42c181962c24015805d006e00d401c859d1a861db43bc877116022c84160838513ea37b45338aab0ede2ca43ee809710d64c4c59842c1886a11046838b108197032c20181010c4a0b0437d8ce316022a540e585291e810b06065840305824adc1a68ce316010d3646183a906990b06201862518ca13a427580dd05822c041d4916108b637d2160cce30197100c461860f0582032c58e8611162a16bc4548e1b09b613a464c8f8c8197100c30781011186017437d85451e8242540e586b9113e2a542e78d9716022cb40658b108a8b100c294c78d0eda1dd43bc8b2d21062c02201c403096b2b74580440395fa230c01b8039080635ac4648b210c1e185c30a8b1d162a1e142d787db26a641e4667823d1152136c12e9095234619ec5988b29113a1c8c3298f4104461dbc082875114c613e48e687f31532119477a440388062322217c1191621100e30a8b1508c60b066b58b2080bb01743c641c591561d4c3a8889d0e461c843ff80d906ed046645583ab038a1e0c11282c080bb046402e8b050eda1dd43bc8771165a2c045908225075622ac0e282c1a33a05863f88ede823301745828161166235ac59081190eda1dd43bc8b2d16021fbc49d8225098e2c743718b14823304646b78b08823304c46b58b2100ba2c140b08b31114e2c440158225246a10545868119163a24c449d8b35165a203c53284b4823301745828d6b1642058459888a7044a48d41608afd082a2c341f289ef01862c4401980350c2e04644cd8a0b1eda37cc4668b35162a24bc70742c193de0e84461834d256e03543908e4c82c335ac0b08b1508060b043c644039642100c584816111c6251c3c6805d160a0d0c46188ab0eda1de45808621044a0e8436f905f1e5e32bc84482451e46181a201c161162a238c588805d160a00dc01a80390f1a1db43bc82c116022cd44a388cf0882188459b89f51bda299c555876f1ab237cc594869b15fa1c7c749946885831dd459689350a5105866b58b2100ba2c1445685af0f1a23243b6860f047a136c4da85e680bb017459a878d0eea1dc45968b21126a2c744648611162a22a4217405d8f1a01745348e1302c200ac3bc877116022c844548b151be614a457e862124ae464202ec161121600ac01b8ab300721dbc25a8b29165a162c54c89e500ba1dc459088a311522cc458a8003161a0b04588894707fa100c56a876b16322024356887c85832cb44a0852880bb00042c589e51532334425a8b2d007200dc3b7816100562acc69792f9164221fc44288a311522cc458a805d08062c444a08b1d0c22198c37388eb0b9a0b042a24403800221fc02e8aa518f2100c990458b8f1a27c425a8b2d007200dc3b78b2902c22244015876d0ef21dc45808b210fba22a458a8df315fa18942948cbb0b3a13ac15a8f41212a4642294c6e3163912d6015803700721dd4930416182c22c446318b2d12822c74217cd6b1642385c464878d0dc62bf4307876d0ef22c5458085af05d708f426d895f0b150586485802b006e00e46b58b2102c22c741758c63165a24ec598842f16521dbc4098a6314ce2a640018aad154a2c34464878d1cb2194c1a5860f0ef210d4580916115fa37cc7d88b14885f11f44a28d6b16421f7438f88c90f1a183c3b6877900121d3c58082190b3a133c95b82b5020a425437d8f4085d7058458e8039006e35ac590802b161246444f889f513ca299c3b78d6f18c62ca43b68b2d0e3e1f7449d874f1662081c8524161807200dc6b58b2108fa242c01586cf128e0bac5849191066627c44fa8ded13ca299c555876f013a1b8c5948b19162a19e40b042eb88fa242c36789491ad62c8446186e3162a16bc098878305d62ca46a9800909aa0372175c03700721dbc5338aad1c2e3a8436b8afc82633524580411595d20aa421740cb917200dc0198039101e1ddc3b489c51bc10036112800d0ea1026626382231b1d025e4519158812b1c8c3908f8c8127188c88740739626238460c40718eda1d34624406f85520a840ac814f0a5201b2028c08b011a35e4950404f883e3b4a026c78720e10006027805100de01c4039804d0002505c3d8878c80032d841758001168a17ec59e809700e601c40378051009a013c0658b51115204545a680930f7a1f743f787f10ffe325c5b688d1096a41041fe8b49168208940729046812704545a680cb16a222a404c85fb167a1e0c049822f00022d140158097012a1c645b88131086a12145058ded1cc23d245a48b411aae1f0238cc115169a17ec59e878300022d14039807100de0144026804f0e321f4c5a08a071f6a333438f8f6b1b6a325a098c935267a337c2eb8793049d04562fd8b3d0132250408a839516e1045604c80cb16a217ec59e878312820c9c69b811516da233c41687f30ffe44dc0e9813090af) (ReplayFast.packedGroup 6 0x47c312801f075a3a4c7dd8371044e184a08fc1f9116609840848625003e0eb427484eb05d60e140e7806d023e181c9b282632445047e08f936104360dba1c2c3ad09690bae1d686cd0bfe07240da813b0946127c06f92d11285098631285d1075a22fc13086c923421b2c23082eb039e01b418b84a1126e167c1c284e90bfe0d24a4b8165070e04b406a850f20be137a1c3c34906de086c06043858c4a1824092911c85d7468423086c90c4a174400f83ad0946127c49b83170b3e01b406f813b06de17fc28282750573417c267842c84eb2d3c1154261917e18942e8801f075a37ac54984750c0e13ac9b08f4120be4e0423084df0b3e143c092849f062e4044496425ba57218220fcc8b30c4a042401e82b903f24674217850b0b6e174417583ad0056098421685291e820e1417282750662226474986090d360e1c077831f093e10d41c08ded1556244412d4275875a0ae40fc919d0c4a0424217850b04c210b42948f41070a16dc2e8801f070e0c7c24f830304ea12ee03680df118d09d603390d9263a33943278ddd097609d47a845298c4a174435f8e931f7642643094261803e0eb4130450b81fe1b0c302442f8c4a007c1d6842e896b098421641f9857207e41c3442f89d23d4421688b320bd10b606a9361027507e62cc88b30c4a007c1d681f9027610b428284e91afe3d42216c01f09b23d420fcc8b31ea201ac03488ab0ffe4ccc26c81f90ea10ae6084801f075a0e1c459842d09d20ae40e7801f075a10bc8ce806d06de089e1138f50885f07242758f41063e13a41a488b3039e007c1d68599085e0dcc24dc8ab1ea110be24d88750ffe3d42216c8b3096a07242db8625075a10bc18f842d0b3214342828125025a156c304887509364d92216c1cf0b6e18942e883ad233a1a64036842d06de4d9410d8609024a435c9b08f0b0a1510b62db8625025a047c2858609112a22349f1842d23bd12d60e485b7096a14a4217d3a71e82164c2174529868a102400f83ad08aa4cd474d8299054e0a8c7a788c702be16640968de70cad12d61a2840909d213ac7a08455266a3a6c151815e885f189430288b3024a14321c3c5d108721e3215cc0d504c3417c7a841098c4a007c1d688a7083e04242db82b9070e073c130812d116610bc74984b506e110be312911d09d217f46ad80d484c30ae42db841f114e238c1b7936514f609846ad83491d2637649128c9103310e1e15c88e30c4a007c1d6852914f63a4c0cc83870cfe10ba294c01f01be0e1c20f83ad114e18947498371003e037c25ac2611ea10e1e15c841f11c60eb40cc93a7085e1fac1c28af90c7e0c5c7c2849e8213107c2e8801f070e007c20f8625075a04240e784b5113e22641a38349026213a467c8609244a047c1b744b58212107c4538625003e0eb453d8371025a047c25a84eb13ce3c3c2b985070e8a1e2225ac109075a29ec08f841f114e0dc40e4801f0ba212d431286cd0c0a13a42e680d48213042429445cd843e3d42084c3ad003e04242e884b5083e189447a842f0b9a227444f8899068a0d2474984e90c1203fc3668ef320e6156c267849f05a220022e6c01f075a29ec06f8cf91ea114a600f85d1083e229c1d68907026229ec1b880df0d2201ac2ac81f90a5115165ce8c1f2042308a0fcc1f901aa1c841154529914e01c6038878c826304c43c64109883e3b9c0849100896b107c45383ad12660e1c70e8901039e0422228c0d5118d10be20f88a7219234248a44387927a229c80e91491c390e1622a8e9b05e2127a175c2eb0f190c564678f5a85d7007c160cb930ef22f3a15cc8a718c1098e10d80d484c3229c67c92de80f30d2444f88930c5601e2098c349112622743b68e951ecd042625482d11dcd01de31681d500ee3f3a03cc0e300f1032e3788e92813722ac95e40778b3a212452480758d6a1ae47a0405d9156467400f841f174e10245ca88d5083a0f945c9805d153a2a5c66686db00ea1ffc5d28775174101d636d876d09b20cec015874d17421c2454489d9174a4d8c2cc803d09322ea440484e480bb2e6447586530cc639f45ce81d50b2e026a01cd13b01760dda01bd3811e8100ce0198b24806b249c6608a4d234100ce015805d006e00e40658b35026220ec2178afd05d611f41c38b290e2612d4584803316020ec4193803513ea299c3b5876710121db43b8907110e639fc59087ef0b2649d408440359612017401b803523220e0c582833b05822c32019c02b00ee00dc0198075006a1de497c8a69139a384c131826105720c544ed8a03070a0e0c19d8450896b361421bcad923410bae2178afd086e2c746b58b210dc623243c68b150c1e1db43bc85af11520bac5804437962210bc57e813101962cd445f802b00ba00dc01a80390d6e0fbc3e08b09161a10dc59b852913ea2cc45338544885f385c58e80cb166a04c48af84b5162201740658b350262042c01e8b19117e10d42178b0908e211a42378b0d23423d0463b8b3122122c742ca858b9c223efa217c42f006a00ac02e80cb166a04c401b838513ea299c25a88bf00721adc3e08b0d0a522cc42a2cdc31d32202459487130ed514a601a802b006e0e146f68a0b13e22a6458889cb18d60fb4329860f206e120a25ac05d01962cd4098802b085e12d49b99274896b22fc3e08b0d00ba0e1c5948713006e)))) (q (q (ReplayFast.packedGroup 6 0x23ae63992fc91ab36ec97948cd8fea2412463c291051e147243ec57d227921760da90ea90b30374082906a9093119479c438f834a10ac0c38433003249c41c79290905b03741ce40998f0a026240ec7851ee202663ed8cf9013117562ea80ea90231b244fb41ff8e4203e40ff43f5802a0fd2407c3431fcd1fc61a183a123f51f4e04285e48f9b107c80547b1a36636ba3c9cda90bce363c9cf80ea8a27038c1d7862b0092144c8b5813c8bdb329c4828d8f064a17b23c4c0e3075e08944c045d989ba17623bfc09d1bf63ffa13dc4db0aba155413d84c68eef4d8409c476b8f060e8489c47699aca25aa3b3c46f22951d1630d8fda8e33226c8c280ea8dcb4e143aa46d78f02131a355c1b301751a8e26b930e8bc71c9c3dc40d58e421c8c06a41238696048c7a04161915608941d0816120c517663f8875087872bdc573881315d505c610b8170869f22b430784e91d810af66d68d8283332f54073cc2f0e5230da021c5b101160574351801d069e1764021834527c206d40d88d9f2592178c33b93470bb61812021c5d9069e1a8c00e815d0b62039c47186790786367c62985270086066436b917d0fee31fa073c03d0bb2039c7e886ab0d4600740ae808b0b62251c9d392c90bc60af444c935711661c641f08ed1058a1b9238cc5d90d56039c01e8fd102ba022c9d388b326ae4b244a382cf05ae1b96436948c857b022c9d382bc8bb31a8c2d892990a661c941e1916f054246b416b90148247119c9f040e7869e1a8c00e815d08ae2f942ec86c302460724073412388ae2f940ae86c31b3e19dc94a92c9058a176404685b10ca2377420586a3003a0d3c0db849f0246039e70880e6824704ac09185e68bb3115c351815d0b6214cc1e1913522de0a8494a434f8d4600740ae808b0b62224c1a785d908ae340437293e08bb322941a788ad11262234351801d02ba16c436f81b51b3e33642f185d90c051b9e05b88e68dbf05740458fc907ba4f847f084328d4705742d883530dce367c9648fc903621b7c44686a2876704ec09c827107651b7e0ae86e71b3e19e435592c9007a0d4c7e484570dbe0a84028905507ca10d4329802b0e3222543da880923b620f48e2471982ba1b9c6cf835325923f2436f81b10b62344406085db0c0d1b9e36f83530b6206d40d986e5a5521b941e146df8b6202343618ad08d57057404685b111521aac36f83530d623f241f1889522de4b241e181b30dca14dc67b855103ea3fe2372c15d07ba3f24295926d1fc201b236fc6df0656324493d82a122dd1b7e26a8721003a1aac454815d01164f841a2899f25921b5e00e808b0b6245bc15683c30bd24054293917d031645fc21946b1a1422a3c67b46ab82ba06d496488a90b621ac4355815d036a4b240d888a90b6222cc82b84d506560d4ca3a80c08d6305740da8d9f259222a42d885dd0d5722cc046941d29021c8456846a585524cfa32bd20502be193a31fc7cf0f9a06b2309d3610c0d17f6499845900bd0fee1fd941a8bf73adc60245d18d16363c6398f548b9b0aec6f684b48b7f0dc40d6459f858e06b2000c0010dc915e60008fac806700cc00091408ae300cc0008a248ad700cc00086a48a3b0004019851c8a7b0004019856a83df00cc00081ee8a5300cc00086b08a1700cc00090168a0f00cc000857082ff00cc000817e86b30004019835882f300040bc416d806600040b644cb8002311a25dc0331e6112d601980011d9d126e00080330d551146000803310390aee0008033057510be0198001206910b60198f6886f300cc1bc441d800220421d6c03300023c82005c03300150e1e0198950870b00cc4aa4371806625321b7c033000231ba175c033000225fa163c001006625ea15cc033000225d2131c00112ad09860008976844f00044b941f98002254a0d6c00112dd04c644c88950f721eec68e81ad22f22a32096d1371ff5049645384151fd63872090d20d1871047e3c3850482131eec2bc92ba819700f4453841f12663c2202ec05d075a01dc02e811f02121e348ce81d50c4a007c1d6876d1ece417c455842d099e1c84a0e8ee7019612ea084c05d03aa189400f83ad0f1a1db47b382b90211047e02e81d5003e0eb42cb878d1ece1364084c6250eda3d9c82f850509d210b202ec78d023e467400f85d1021207e420e8f5109b2048434786250eda01742cc87ff00124ccc282855f0e4213ac29e407380e616fa02ec01f0ba2047c7a88319189a184402e877f1f39048600f849a823f007c1d6812d023e13a41a4849b06e1047e1d6812d24460dbc092811f0ba218940158609024204c41a48371115635c485c41318996141c2a584bd01ee4ca2096c125023e01ac00f83ad025a08ac45584d9026213a439084bd26661544038413186921142096c21f003e3d42092c01f075a224444f92b70b9a0dc201bc93726e600da08fc3ad023e224444f92b706e2086c309411f83f218941d688b304c2047c113813103921b347878125025a4d943044131844e047c0fc88b304c218941d681310276182406f8899244601b416682c70436127c21681b502c6098c3664131844e047c0fc88b304c204242e8868f0c4a007c1d680ff0d9a3c3c2b981210a0a0dbc098806d04ea064482f84cf248504c61d6836f03f2007c03382cd229a0b1c95c849f0262098e1f09072844f) (q (ReplayFast.packedGroup 6 0x83c7c48a9d11d11bce0b68c171282123c43588710eda0c7c96387cc893305b460b849918221fbc3c090fe8933123c0b68c171662250424c8b3310d21bcc43384a4966712640b68c171282123c5138905194e074c2528707064e183c6e28b9a893305b460b894118e61a1c2cd87f5093221c43b684971ae61c1a598c941166231cc343859b0fea1c0c24b8870966325040378869194e219c75d48698b36250487f88eb10d246c2037c941144e241493f8ca6801f0a9c150806f1e821494890800e8f9b350c60d448f8f9a2cc4247849096632504248448f891e22cc4394b298b2e31ca590c455240d123e24787cd8b3a12460b68c16891f123c17a8074891f123c2488e5c872b0e542d6c5ad17350e560b68c1712821f341ca8c1a8f9b350c58e816d182e304c08c8b208bef1ffc592458f927e4904453804f0f9a0b546544393873e0d0c22d849f21f60694045898d0725144e2cb930489a322b407584d10fa5007e00f80fb8c5603ec28942898c5617dc2c785af051112be3158787095d163e0e4858e93371e141128519209e43324bacc1b0ddf24d430545d799be252a174cd7500b909563c2871f232505be4bd83da829b05340b6cc6318250536015825518360ef44ba847d269e096472483e70b1a3434053848302da2322053c3e7066a282c5048edd13f60d7c1df8f1105d2067c053816f029905b6015825518360ef423e934f12ea09646868e4907ce4064594816d14121204171857082db0f9c19a89e513f60d7c1df8f1102220ba40b6425987ce0cd45558aa915623b744fd89631b560d7c3c683bf1e22120c031848104b205cc16e8195014e344a12ac25516521adc6074255982e09540dc88c90c1e2ca4607893519d1095612a8b3117fe37cc3718b81181e0d5e49a83ee84ab1e343b683bd06ae11f40158bc91b6234944cd8a0b1412030c0778edd1bda000c6d58e611832081c1178255125e2e6c609877118221fbc3a89127109a133c44d889d0e46175c18e86ef01812cc65988b29181d2cc623e802b126a186c67380ef13362f24080859d1fb52cb66f98b809653232470b878d0dc6183c5c0876d17fe16bc6098771134a3042592cc1116271dc4609435591820d549b8876688d711ac58946e18c46238c2e08adb11921e343b6804918261dd43b88c171822167465d8ee909d62c9460d8b291e82420c5e48b2b17de1b841774b2b80663b746f680830b8612d2594c6230d7203fc0e586ff0272063434b4b258b3a24d435b8a510b9e072c7a046018f1a1db430085ad173601241d78c1327ae2c863b88c108c03230c1d18601163b287c5cd4b19982200f46184b1586a24d02588cdf316f12c362d78f1a96173c6479383e0961345945bd4b0591521c8c91b4b01914a432257fc0eb0bc2179426b80db00d91f4e07588ad0fa52bf61538f4095e32bc466a407b8e3e01ea4b3c62b12cd2be693e937095e345dc824460b917e4dcc72f8f41234237a2092c8a7231200f48888415068a375470e860b024a458c1d78dd895d332dc216446b91c644cc7778935104211aa568c4cf0691146606a8518957b110436c8d590da31b4446446d99562258c46486d909052ace60f861714722e1a54ac88d0f812a3e49a831f10a64b1a53dc59d0c4e470466f93b30e0a0c940e692c31e8129de3c084db0c4e167453a850f0446012a3c9ccf901c21e4a53ac78109b6189c2ce9137078a40e2532ce17183d12be25790831e81293e45580df01aa2bc2524d17d1a1247847d54a418762398a51cd06914670d3495b4a279a9e352a251c49f10ca128a512c61d1f61284e4a08783064e50ec8384a0f97423a845d142358b5e08d478d49a7934e1eda0ddc1bb088a373a501c3fd119e2a745558aa511d2279c330863e94032f1c94d89f7888207ba4f3c8b916ce206416349d788822f1a052c0a5070127567a086b51f7d27460e580fd027d03b60769360938b0ccc2208fa6849b092c126937d060216224dfc00b131d00a601480250ba505360a689a306dd26ee1c289d293731ad485d415982b20f72352c2430d49269e2988f408afb15f41cc81b51a4d269626d80950479267e4f7906a933736c468b8b72931b07cc12445b988d21622280c7210b7222fc280454d8ab2153432449818e4212cc3a6434791560d1c69d497f93a20dba4bdc181257125de06480cf0b7d25d67928f1717d525ce06b9361027917de07085f692df22cc3a6479391521e4a4b5c68d194d059e3458d8f0cf245f40b38dc092cf136c4208957913602524aac68b1b1e19e414f8f2c92a7229447f4951911e226c2f2494f8f0e166428745f7876217da4a6c13902fa0302166cc59184503ee02483af138603ea04ac8a901290a2602483a9095e3d041228289059a0c6c17a806d200a135c28785550d7a178444692488b1f03f454a44af80920ea4257806d21561334166824301f24f52166c287059a0a22257c4d70b1e143a133c78704cd11ae899936d095e11ac94b92c6822b1c9c08a4945830212b24a1c457151923ce25b88f283ff1c8c0ff41ef917607ba48dca9121d123ce276926488d7238c899936d162611b42358f411056234c2348bc9112a246c6098d4917361ca460888f31257318c7e648f38fba1e0c3d9856f10d503de07b8352884f229c0c6842706e523b681e8d311df508ee17589c10475) (ReplayFast.packedGroup 6 0xaa43938c5f0bc62a343de855d20aa0054620806d25fe30bca3282d524e20f5c1178d270aea30dc459876514c6296439c86db097e1e8a290c15d02ae16f429987250656509c908806d0a423d0256dc03d188a184490d8ef6955f0a9c9d349d1854e11940ef4403a1c2100c4148f40895f01243c383a9007a16743168cdf13a21c1437e850f03121564257869692df2fd46318bf881f31dc407c8bb691fb105447e45dd914a038467c8c7f0bba02544b74a9586763fbc5b94a8f884a42b2081c9250206468245cc69f11724392463c03d010d1aae1a48e9309d21aac65c479b8f36231c3cc497f848e01d2491c1f512450a564bf829493170ccc25d40a597da2ec455783fb014a3a34068898b01e929ee2c085750dfd096e15083db07be22741a991ad192212dc12d4a358aba44fa519c535158a153c2f44a2fa6d6403a50fc067030242da219c18f0865284e9c681b31a5127f60fd86e103f926de3938b14934b16bc1a58e5b1a2204121e5c3cb0181267e19a814713b227f21b2c025004e0d924bdc9b506f116fe28f85170b7d25d66c7849081af257c1a980d726c20e2c06081a328b124a6452902c8fa33acc3dc87b5254215ec6bc42d986460b6236cc8a51e7d11fe1a1839916ae41aa1bcc8a70bd21f4426e874b26010d060158c5d0db220f2054c7271b4d029605480a4856710f41bc847f134607e4159834092270e8c1a188a71e5628bc82646d1887a00ac36c86d10b191d0e4da88ab0e8649a2474c61d0ccd03e6315866681ab1c8c44a80d501f20e8c4cf4125925e0492434c4eb1e81215e45680e31be1214e4978af090a3228c6a9484b920e35341508d8e907f249c6418cac901724bc30547f586720e12043c7f5010e303c6098d6b182223243c68e170b5e183c3b689a517011fd60438c0f0dc62ffa2e8c8bf218a43048df43ab914624cc2e8830f914624cc187437388ea4d82115c409068a0ddc1b983ab045500de45f8937006e46844149000806f24dc45f9007006d1bce20f88a71d091b4e95b82a925a91a4e15b8d290c030a9c8d041678d1a059a2d6c1810031118e1508d4a810f1e343798086829b41dc6a54087982e05345e48087183624d423183ef1659021e6a18c130ef22e6c0a68bc908c6021c596858b94663b622a1c8c10da624a21ecc59d0b1505360a68bb31192118c30a83d88a7f2a54829414d982e05343498c1882db22444468d22829b05b45f7814d17ba305c2318adb18d625d45958c12842726dc109449181d614fc57f446388c6124220ed219083a41aa282c7851469118e5ff86270b3a212c608878109b6143c3c68a1f17360f14024913714ee1fcc263441d81ae02141dd440181d622b429f87d282fb0a9c38f8d34810f1adc60d84630b5a306435b8c1b226205b45f78075010e1a6c282876d02fa2f2476b8d5915562aa45588a5b1532258c3fa840107fe0ff45d98601170237cc50f8b9b083a0c743de87cc883b2ffc3678adb11ce194c20e8a250a8630448b98c128feb23a424087bd060e1f3643686f110dd05f62d68c1902da2fbc35b8c1b02fa1a6c367802b15b61f345ee934f0b1a05341f690e521ce2ac45d9854712c60d9c4648483210e2e0430a81bf08391f36282807502fa0d2c3e691cd16391f3628286b500ea05f42ff85f30dd62c4c1518c11182604143bc8b9b0b3a133c08f46eb869635e4370c97b07c51a4e0b686e117dd16b62d6816d17de1a4c5d986e1829a2f743ea884b18211a4e6cc85ad8fea141635b87cc88c71fd46a1417d892201d40be89210b3a29442d6417d80ea0bfc0b68bef0f1a2c4c608817d17ba0e6c0a68bb32136304c5c087791be62e6c2318bfe82fb00ac21a8c1b02da2fbc34d8075036a1e340be913112222aa454c8c1908ca1db417a80870b3a50bc43786eb0f7a28947578bff176637cc1ecc601170105f63ea8b24810f160440580870d6e306a043c5ad02da2fbc37088090d3600ac0be8bdd010e4d3c558896307b230646a183ed21de12043de8307107e441c60b43d982da2fbc0be8bdd029a2ecc6cc849082fb2144370850517921a6c404816d1dae244c5548a990b0205f20f7c3fd03de0ccc7a6417d9216304c349883905ee0bf46b7816d17de2024015877118221f548838c190f7a1ffca118eaf0ca62ecc42b817d07b11416485858106961e343b688c90c1e21443498c1310721dc460891cd223616742ff8105099e1412428cc1318c6305c4128074909735ac60946e1923a306c2488d43164a24ec60c88c9123a306c6a186eb18261de45cd8a2517fe18545c086010dc22eca405c30325691fd63798c1682db05b42484731a5f63742379c775182517de428885312821fd46538c730d12074c252870309330c0c0da85811e8105b60b6849910a2214c4a0878d1192183c2fb87071b221c1482a91e88bef12640e985f689334eac5cd8a1f0b3a25046a186db1836183c53d92af17fe18545c0446b864e1cc21cac33305d905b60b68c1708d625041ca848f8b3a202a1cac48f02da305c1ca846b14262e6c50f848f02da305c4a0839508d61ffc0e984a5151e1f32235cc1102da305c83f8b9b02da305c247903121c2306a1cac16d182e16741f2816d182e250437987bd20aa0e5460887ff03a6212a1cac16d182e0e5483f8b9a872b05b460b8499183211ac1ca8bb30efa))) (q (ReplayFast.packedGroup 6 0xe74857915b1a521254628412b869611a41f181811182005c1ce87ff0276056412491a103e640343a888450255056600b813b03021ffc460834b08d20e5c1ce915d06020bcc95b81590f0221bc3a884fd09de473a0acc369123504ee0c087ff11820d2c2348397073a1224139824304d21d4446091a1256e04ae30384f10c19005e234834b007a005c37083da802f005c234834b118200f407e808f05fa0be469480e702560f7473781050a0217e42ff87211c7214e4770412b807a0d2c234801701fa0bf4694808f24864ae439080690a7217e42ff8ee081fb4f8415680672571005e234834b007a01cc151801680e721e40214017918201cc3e08a13069600f423489fd213a005c1d188c11d2e22ac0398cdf271634a43e081f5053a1c8c7a085b50bde03f43cb906114f61564401875481fb34b40748346802f01cc66f938b1a520a741a5803d08d227f484e813b01fa049c09580171e8104ee46080730f82337c9c58d2903ea0a741a5803d08d227f484e83bb0e4620cc2bf88c90c1e3eec3c28ebd091901ce1a5872302020054564404387b616b41f1401794f610cc10080191a590056454909e800b00149b6803d12c1003e1a98158800b003c002808711a644cc61b88211255003e002913300e6005c021800f0e4a18043da400f801e005c002807322660d4c82191a0801f005c002808711a604ec6178043002a01cc899800f111e226c39280b5186e1dc436491a10d6e0a9c3db8a3316a5003e3da800f0f65005e002808711a604ec6178073226634a400b413b80860054002807322661c7c3da87b3054e4adc64d8f410aee38446eb406181a60302021c005010e234c634800500e644cc02180611a52039c6288005226601cc1a5808711a6231473391a080c3001404388d30086018208ac9270bae24b2073c8c12065010e002808711a601cc899804306f60d2c2348d29118a274479b4043800a021c4698c2f000a021c4698017986e1dc4a474015800a021c4698073226616e45ea80a918d2001404388d301cd001601e82e5002a0574002835302be0aa439380170f7634d40548cab0a622c8495f8478802f00f4172801502ba2a3400b8015007a0b94002815f06a605740ab83d700860cac7e286470275010e00a83d7007a0b940ae8a8d1f9a00140af872706a6055c317888310fe0454a3285b702761ef43d0864911de160474f8db907ca0b5c103806d19121b6c2ad8a5f0c1e010c66b89151b5222b40618363222504ee3939319203601b47a093f11df9001601e82e5002a18bc2908115027629c40d980050db506ce01e813b05ca00540ab864124f634747d7413b919e00f417280150a42055c1eb927b1a3a22c208acc2f119e2c62021c831276e233c56d4005807a0b9400a815d000a4c7454685330b7a19241eb8017919e3eba002c5bd0a661c9401e82e5002a05740ab806d000a19242a6855d0f5a12f454688f2800b00f4172801502ae01b430785210b7a14cc392801d02ba190493d855b1de6005c15387bb1166126485782f7000a233c56d8c0b0dea0d3c6d483db27e608b44628f1907620a0a002c7250a6616f4036927b0ab63bcc00b82a70f76126401e860f1062001437a834f2511005601e82e5002a14cc2de8cd90eca193c467811522de20c4021411599b214cc3224043807a00543b288cf0b7a14cc32782ab041230c200ac03d05ca0d4c00a8c8707ba0f8484682a1240a287453c9205036a06c4328931701810056021803d05ca04ec4678279002a104483084130a56045432b9055233e15544a393c11f5d005601e82e5008604ec46781b30152093c00a8315186229c46b741b3807a0b94021813b119e09e471c835307661ccc9f583f5095a3d040da81b30dbd0fd69f58733240a00f44678bc107ca0d4c317888310ee0c54205806d0316030407781b31e820a9c1f184351b6e27c44f2835d11922a2c103883114e20fd458c440b807a233c15082d70f6a1c7c8ed43b38276233c21d4279807a001209dc03d0766010c172813b08224184209852b022a09e21d9c043007a0b94205917f0a56317c13cc6570e72232209dc043007a0b941a9813b095a093c90282790182062c71893f30792119c4d34279807a0b940218105049f317c9368531257d04ee5fd8bbf07ca010c01e82e506a6243c5ea824f027602a400a80e6827704ec01e82e506a621dc90280c101de36dc6f68a0b090623240889361171904ee01e82e506a6220c43b878d06be278c4f28c8b14120dfc9e384810906232411780ef04ae06e4087860f174e2e3409d813904f226dc90280c0849f38e40c58f271c621e3403681150eda0b3c9d68a3d2125010e01e82e506a6178c29585310f561ebc3d083e307c2293459084c9093241847a08043034e119c2db864b031e10cc94f82cf076610ec4678837049e2134849443b807a10ea1d9c03d05ca342c93883b3119e10ea1d9cc0b1be62e3470883b28bc700f417287a30ca2193490282a90bc6415484647a3807a0b941a98499155e0f8a3b2c03d05ca14cc2de8cd90c9e232439c86458c8a4c7239cd19f22de30943088c0a8c8b160439282a1235a0b5c1ef90150606005a1ebc03d05ca055c32283d702be1c9429087391c46201a39cc03d05ca0f5c0af852102ba2a34a328b0e87af191401e82e502ba055c622887f06a2) (q (ReplayFast.packedGroup 6 0x54e464813b94722ada095c13b0256307209dc47d1c2e04ac51c8b84825711f4464813b0f19042606d88211a5227448d040f989d618946f540db802a3d42055ca99007a021c9278cc917be02ac5da40bf817e34743f187e10f7a00d40218073002a208406d812b007a232430780f90202334c89187bb1f5222fc27584e90ece20b207cc85b02d6001401e808701c206640848a9d152e03e45e18be10e522f8a07ccedd005611f41f6815302b2438c55389b30f1a03e49c88c290e5e221a0a9c15302b301e41064153807a021c2d485ab11120fb42e0810b08fa48843c68f5101f230a45e784bb177103e63b685af007a1dc407c881112be1a747ec828d257504ae00a8043023f2324597878d01fb1dc48cb40db9a3a010c393872501fa036c0698ac881fb208445f80fd124a1a6c021803500e602fc44d87270e4a223c00a811f26c217cc564847d0bca194c440812b1ad62cba095cdad0385047e3928727113a226c4478d1d008603040c1811f197e2b2208fcd1d113a1c94393889b104222fc07e8927124a468417a862519a6253427b84fb10e503f6410889b0e4e1c9408f87a510c603f436484eb0b05047e45f90fd0d9629f207ec7a7006a00544108f4101fa30bc61b8771291e11bc0ef88c481fb3d04431886510be1e9c05f87e11a3a00d40218073002a208407e846f03be3d4207ec47d01fa0ed2084d0971d562f7a07ecf410e4a1c9c44d888f0e1222fc3de80050c1e03f469389210c0e37ac9b0913b165e2adc4a885e70ca612fc27a88e71ea22a741428a5b27d103f630787a70e4a1c9c45f803d125a0c14125810901b603f40c189508213183c83d8ea9156d03f6393824b0c1e1c9444e889b111e1ef40028b2701b603044a893610bfe194c82a8b2f0a1a239c3c6826b15461dc47f68963132102fe3f08d1d002a208464d860b017e217c4328863076a04249498f4101fa1624153889d0e4a054c1f14109993622fc36482810c1e13ac23a8e9c81fb183c4108c9b117e00f49498f41125a0a9c18281090f76093425b84b3023d039e2169394817f34a43498945234100d6410880b125e1f7c01a807f1baa039c21080bf18e5039e497803500fe039c3ef880b104200f40c78429059e0b2457c91470e4a364c8b840358fbe24bc410888f111a00d2073c7df125e202c41086a11da640f44538f2b017f20fc2a7912880e700dc00a93d8808724d4410937a802b005449a88210fba123a00dc0c30271005638f88210fba1ecc02180730fba208438f88bf006a24bc01b87b3008600f400d892d279e02fc234846d01520f541e483d11e82077495b80150a5e15dc292860d0d1e1cc489d8190817f22fc410801b125a4f3c3ee871f008628143c888a91591006e3ee88210e3e22fc01a892f006e1ecc021803d0d96468436481dd054e04d414d8ac50f02210443780090d1e152c455853500da10ac00d8169032101ce3c0803d006e1894039854b0ade448c29a8ac5130226c43a888ab152101ce312886f05e20b1419480490a1a143c2758ac480871f742a94017869600f4234816f017e03f44fe801701ce010c00b8073025622bc23480bf01ce230408a88330b0216d44a58a4280872cfc021412b869600f4234816f017e03f44fe909d002e039c1d08042817f00f40b78469011e1bac17c82fd1a5202fc00b80e706961adc4a58b3f1ea1039e0b78073002e11a401e812b02b2023c37582f901ce42720acc469069600f407e89fd213a0dac69681ab23424c247a0412b82de005c0ac812b104e5022095c16f002e04ac0acc8c10f8211a401e808f017e1bac49b82f9213a04040ac83ba82df23041a58469073a005c0b782431ea105be0b7801711820d2c234839d049206cca46416f802e23041a584891ea101ce00b84690696230401e8073011605bc1ce915d05f20f6c1f1851b0302058a0b7c073011e005c234834b007a1bac17e8d2902021adc7a88e6702b1039e1d08f50817f022c0478469069600f4073915b05fa1baa039c34b007a11a40da80fd118201cc10188a1017e00f40b78d2d03e64ae20b7c4691182351c2fc8a431a520e841a5803d13fa366c039820303ea0a741c78433020e05ba0f9c4691182351c1d485f9148634a41a5803d13fa366c039820303ea06ac978818302df29fc2f7882714f6252a07ed3e101fa05ba0dac01708d20d2c460803d073a02fc12193e103660cbc28d8a1f02c506ce4608d030f820d2c23483970752005c0acc8c90f1a2cbc09dc771156504ae8d08d28817f005c7a84043893a1e3200bc4690696230400b839d008607f415b82f90492005c1a5846911820e7402181fd056e0be476882ad00d6019c16280bf0256248c69682731a060cbc3a781151e82226c741412b869611a4460839d049209cc188889b0e421ac47a088271a5215cc43740bf80860adc1a584691182005c1ce82f903fa0e5c45480bf0f8209241d48ac8817f010c15b834b08d2230400b839d03fa0be415689231da234b41cb832f25063d041398d0304e204542bf85751c221432021c34b08d2230400b839d008607ec17c83cf27c1010e095834b08d20f8c0c088c1002e0e7401e80430912340c121832f022a058c7a085810afe02fc30640438256005c1a5846907c623041ce803d02b2010c09d808f04910566460832e827723041a58469072e) (ReplayFast.packedGroup 6 0xa3418183e289a7228c2d9815f120e1c84269917c8a6f228c3c182e70a6e055c0af872113021d3418885590b9914de3c188a30b7a067c2da8589130214dc9ce806d0ade13b619186c0824713f41a588c30102428427693350246149427592a48cfb408c480858922f90b9e3918d14852b0b9c14a467b91521c8426a874c8cf316bc7ae4677844a428c3a18750894316d4250446f8b5e22a430e84db1ea609fc58f842508de01ac2f9467581c622a484f874322d90dce95b8f630c0e2a4c1b946738b7e268401a46718f8a1f0c0d6466fa6620d1a13fc8ab04fd195e45587188b63183c7d88ab689db057c2d88721114112862c4806c83b309b499a892280bf183c7b1404f927a013c79a840f0afe194480f805f07ba16d42c4888f150e05742d9806d24724ac41928f4102be128425284ed03b2049c306457f927a4bd2292c57f0a4a3d02328c90111fe162463941af835e0592327c5cd23a6021a326cf831bba49742de46478c56346221bc8a721b90d563718bb0859f22fc45285af102207cc30e8d11252645f41aa87ed109505be0b79112833324bc21b819882df2ee488686470c9a0b3c0b78bb105f30be434287ff12cd0be653b8a750fe61b5a0b7c641177e493c00a8bbb0e26231c46e802b0c761e348718779172237cc0b78b76859f193449a8bad002a2eec38988c711ba19045d781b511461fbc0fe92db17560be41678bb10b46075c8838b908c9b2ed43c6877911921b8c5c8935502b22ec2325c33f0b7e00d2324c1911191191e8868bb90f1a1de45c888c90c8e2ec437186ef1769191e307815900821f049aa4645a56e1b4c9498e9e8a87150c8638cde8c871d343aa87851521190601b910c83232ed49aa861103210dd619890e3081e0dd231dc5a320062b521b3c33527850bfe84d82ff06cd18de10686008c5f07442a686fe8c0301d42c544bb914e12ea01ac889006917f61f7874489131874244427b8f0a09ea23ac68308e90de677f837881ab1c8406a42c592660b122fcc067284d17ce31786948bdf18bc36645e38c5e1a5a2ebc62f0d210066317801882c718bc0b1453b8c5e14ea29cc62f0a7114d6317853482cb18bc0b240878c9e021a2e6c649010d16f6325808682bf057c043415582aa021a296c52d010d16de33b80868b6b19fc043415182a2021a2d9c641010d055e0ab808682bb057404345b18c86021a2d6c679010d149e29380868b1319f4043457f8d86021a2b9c6b3010d15ae35780868aa71ab4043454d8cea021a299c673010d14c633880868a5f19bc043452b8a62021a292c6bf010d148629980868a3714ac0434501a40a021a27ec5b7010d13ee2d8808689ef238c0028da289e320ec624435991a20d62271c8dd0f350d064678340899311042e64013875e004a25dc85f10c10df6530837c896718946ce4035910600d211ac61d046912be46b856a893b12cc8ff449980564eea24aca23238d123632c88b8891301e43554487915a3b6a23bc8d913cd09ee13d83c488eb23d45af446f915a38d2225c5b30cf510ee45187d88857229c23b44298d0e3652205c02b1c410fd6015939a87af228ca3943d5805639d2030d2b700c1001e313800686231e0c1884379884a0de21e8c8c310b10f3e012897682c31e040b043c981d63e3203ec3a300f9014690e8050876b15546b643b391b22d9a133c3a304cd0e663c38df6872322f46f1438f927e440a1c5c78507210dae035934686d300ac78a4363805639da07cc6c901f1040e45f810286ab22944ba40d5869203521a8c3510d490d3e4558768865f229c476432b87421c6a194c89121090c5645d8e4e860b22ec8544001804e000217dc08b14350be64528a2885eb16bc24342f192722b82172c61d09c50b1620f918e856f41549cc42ab869a484a13cc72310f509ce3108c5684e30c0441a426f91464142135c93f0ead09a6499912e84bb0e84827424f926e4bb2125c785279909264539188845b2304244420d8f0e420a104c7230919081645593e2840717f48ba41999c7a0662100c5af11d107f64518e3e83f70ebc4cd41f58c4226e20f9c68b0d45059e1a8816683bf228c6e941dd8fd2112a0e1c723040906d649790128367229c86941ab914646320cfc651010d06664978a4306a904ae080834d256e3b648b38075048a09bc09582fb0606227406e84b70f7506464b38bb082df1e1c8418935095d05664b384db0c5622a49288b1f0ffd04ae461810107520e62084c7210e46041204ac78d11920c6430786170c22313426d825d012a194c99d40db90de21ac18f8946817f22b40728cbe80c34d8403040ad8f1a01ce3b88880807b085c90540358c6e18ec0cf80ac802b208405f803501524adc08480db008601cc23e80150f1a23243b6860f10b604ac3b8803d1b0504ae00a804300e611f441080db006a0424464885b0c1e1e343b680bf01524adc440803d81ae4ab4243403581b600d40218073002a04ac0ac91c508fa47d40158005007a021c92780ab0cb233244f88a09153a232476e860f10b605a45f18bcf177222045b98a471b620124506416988fa0014927878d21c600ac3b88be10d3a2f346c1920916e63fcc06180ef03720e2a0acc015008600d403980db025600f404381591ad6307c70b86e3170e007c6024159985e2f8460e8bcd09822e141da801f10b5))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9a05fc8a509f60dac2f24047914a011c25c811f01c618ac06088c7017e363c34585d511ea179c26680f905ea14d478940c1823e01e402380e3114a0ddc315880f097202fc34185ad1b1e1a3434585d51292086c2f38163099a4d8406081af02ca18140d18ebe823f02fc212811f0d56363a08fc0bf084a363c4528379008e02fc25c88f512aa22940428725023e22fc244909e817f011c05f8b0086f3154444c8488808f19341bc80468c9b229408f80e3101e18ac03c864d10ae35ec3278dd9040e1abc2d685d50bce12fc3598f670d5a476c7b388e519e2297454d8aaa8d6710d48368eec8d5f145408f46a5810e3e0c2de464d914a1a0c313864d080217946d4918309ae36644008c7e823f1a94327811e8d47229448186a318fd1aae3f88f508d4b2354326948c8c9f2a3c35589488c9b3bfc83c436b914a13ec327864d0bc1058e1a28ed505420dac02889eb02c614d4352455186ee086c2a846ad9ade2f2a2a8c3770442485229dc5510a751346268806c817f16bc05f46558caa386226ec811292e4a4c8d09386808f011ca464379884a3bfc45281b306f225ec47e80e519f24c0463f84dd0dc91aae3f784251dfe4c041bc897b18fe01a4035836d1ce51a9654691708d47329c4a44697836a30fa34ac33306c10236046887c8d272004452806d1b1e17940c589068d2320a4497896b10d91a3e29585cc8d0f22ac9df42838f0e0a0a342c8ad113a1c9c3928c9e878f27ec7b0865f0b5618cc113838505260f1a33fc65d1b91169e0ab824b1cd6057a125c5210e4a1eca0e7c00321e903b63c3824b02b201b40e780ec839307242d3467784aa0252338c18d04f917a644e872502be0f8213ec6250092434413e4321927e0c849b48b29260910b62168fdd070916ce31184a28b4b48447e28f410a0215cc2e642038a5617e47e2820289e713cc3d94321927e4c7c48283211a95155e3d9945109e7146c03644a380ea2952211c11d00990e2e49f853312090c6e21180ec85170c9c653893d07150286024878701420b54145405b927e1fac02d8a4118f60c6c03a42d783aa1ff449f82d71002155c2d241418ffe073c20684a281db1894024827d0b4e05047a080ed031613ca2d3c0ff04fb189413e455580921e145ad42d786420b5c98f442380921e142c8862d12e23c3c762438b88462902101c46f0a0214ac2b585cc825f146c2e640ed9a1603b208ec2ef0f0e0c9c08e41299266073c463804904961e14451830f071633e4036813705ce155428785090406225444d889d0e4204bc0948d89035e03022d2c93f1a961c1a2aec157010d127e29784fb237908b6928861d00822c141008785161a1c8490c860715da13ac40e84db12ae22a47a98653018600143ed88c724ea339c8d085f31e060c6c2ae827b0ea2127c10383e51a7d025640e8785161a08044da861d09b6255c58280410e422bb4270912511523d4c329889d016a13ac92892190c0e1a6c04a822d000a1f6c2d28bbd1886231c93a8ce7234217cc8e68f030636157413d8bd30ea2127c199820707ca34f22d2cc6318722e1c6738a64845b0014406802b121a2aac5548965153208b461e8c3713263102116ce3322aa0f9459083dc812b494430e8041160a08043c28b0d0e424864303869b103a26d445484db1ea6194c002809512162034015890d15522a6471d9124812b2074928861d00822c141008785161a1c8490c860715da138405a84db136a22744548f5301861f6c04a822d19ce3eba116c0050f0a3ebc463816f234217cc116806b0aba38e4015937f0ea2438c10383611cae27a461e8c371882299c4c94095903a494430e8041160a08043c28b0d0e42486430389b5016a227406188a909b63d4c3de85050ea244dc21982071f5e05bc9bf91a1045a438c1b08edd153a02522b7c6210a6d15b64618609073a18144bf92b68ad308941d08f2e8a6f230c3c282e7256e18240848e950209148e3b391988a231c8c29144d582be16f2269d0a30b3a1e04102940e854724ec4a941c3913e225c95b82a3243e091c79c810103850e8e44b893522162b643b3905a81370e8c04d44b7811a1bec08083d880cf01ac03385e28387070c13c83ba88df14c42a6806c88d725044828d4b0dda1ba451383250b02116c252445f928211aa225c31f05fa21c21e7c1630169094e298854d25a225044f98875164246c20f4c9410ae607342b440f38b2a15ac38140f18b4222142d385a50b9a14443cf8fbd03d226ea000cfc71562258c2d188dd155225b45558ded1dba1f0c3e28333062a36dc50b8f611f2a0f3c33881f906c20dc44d5800104a603cc07886f6883b4a2c7a043c98b3a39121c8c4b70ad90a4615f839105221a9c3e482c727fd0c3638981d685230f041df8147028a1e3c14881ad122e1a9c16342d98f0619da14cc0dd083909c626d88c70b5e1874237946d163e09c41dd844b07a109c630e8e1b09d20f2208dcc7f270a17a2081c9331c7a117c08182710235087e18684d5069216bc30f830d20ea15642f991630306087c03042298746417c03e41f78e9e1d345488d670ab223e42eb8067030608a40fb83e0851b13f438988d71216228c33e89490f060b9c29b869b0a4a3a8418e8aa914d6134c14685b50b1223e4036822305320b62146c8a3120e021c8be85111302152c3cf835310de) (q (ReplayFast.packedGroup 6 0x7e66cc8000835f39b446640238056000449d800f20a61f546cc888d112206bc57b8bfd181a30c45eb8c3f17821c3419980d71872168c46e87711f6e26cc4e38a5713c633846518dbd1f2a167431081f50c2a07e45c789690946008c3b98ba90f0e0124840831d0a1e13a469c84de835f00046cc9053112222343ea800f01ae00ac0d78bf31ad22fd20d7d1f911b2239401588c90e8e1e3430785a316860ccc50b89c481af24ec299855325dd01f616992cb0f723e9429a40018002357a006c91300fa1fe426c827e800306bc000948d1146003c3c2800d01821f9438f80d71f5615bc16793b909d213ac73685348183030497186210412318c0604209901a00ac5fa8be31772392410483e7066a2aac08083a90092257409e40c198862fe460480c104de2ef20d7c5f104b60004a4681af0e3e1f9431088a3001e1e1417382cf1f56025c3a68e6d11f24e1426783d7030e0824138c0490eed096ea468001035e078e459841a835f0004776948d0e56003c12d8251035e3ebc8718a23101a31745558aa91dba27ec3c68c4d189e09bc6318bf5179e2f8c6fe8dab07ce078a137c80d14463174554802b17f230ec5f38c350e2609642d18f2884b73bb42f58a23101a31745558ded07ea33142dd41afa91a003c04cc1fb04110006a4688a300021f9438f81af04e2480c04c8a2f149a0204369883681330a7c04c87e50c4209bc6848e9f1a961a2495b8ed51132096a137c71f22fa106426c843b003249b2000cd5f0002003c078820987ee318c6aa40f1869645842328600813f230c27e8553010204243034001800249140008b4b01e100067d780f10d8e03c4406809f291a003c58d8c630f0a06ac01586210d9e003c6198bcf15ce2ee493788d7066631746fe8aab155a08bc76e8ded150236dc6f980ef170e0124774917d041200042d189d90e120b3c13782850de20d4c2678554859f228c48391e10e9d0a160d58cf904de074403a81391d4a4cd2104c553012a0e4430240f1901a027c1de802b001e2fe45778c3b1812455c5e98c35177a235c3898c5d06662aac5548ab11bfa3b744ec8a6b12c6018c2d185330aa603c204fc621291a357c1a284151146003c3c281fb044a38ac0748d0504da4cd44f58d0f013e4d447a082850362181427a82091f721d42006c78513de0894343818b11ee33e4006429f8e3e1f9445187851cf629220e0c59709b20702138c71f0fca228c83b87b51a96190c7b98d0884df33e447a81d102721bfc06185850d2a2b0442341f383e62e1a101c4fd0aa6180a0f9c12b174107962c8850c8383146c2af41af868a10546e584630fa1059e0158e6081af230c27e80950a42035a0b1c5731e8105460aa85bc823f1fac27940998e3e1f9445182030a6602642d2851b22f902662998906812b154c29984fd0b99011e28084d4801f003c04c804702ce25ba023c099001e229426d8167023e003c04c816702a2011c0b78163114a02540d78201144a030c6c787fb04e2438c0e083e706be1e344f2877514121ea20e0d12b17c506be04a92d882cf077c0fe87ef1b1e0b4c36b41518b5e003c04c826f008e0544346868b11f2080430e8811252617740d74151801e136c36c411b89b618ac3c940d781ba214204cc02b001e058c02380d70fde054426d884112ce1b5c44d811b013229cc584411b914a046a0a8c00f01ae1fbc023884112ce1b5c44e820103e620745488b0a81ef0cdc3fa40d782c6003c7d789491ce202540e040b591c2051c9de400f816a03dc05a800f03325232007c0b50b82058c02388c702de003c06b88bf11ca2fcc5f083e718523074571802b114a1a745e68d49173e002c4f88a0916e612043c68d8301de0c1c3b68c4905ea33cc348892f1c8213bc33c400b87ce0cd4470802b13ca27ec7af8a171b560d7c78883bf0b5605140f28e170016263c99c40f7802a523206bc163016a16bc45288c90f1a3d44056860f0eda31244978cd505ea4a8c414831d194e21b2007c5af016a22fc45281f30c3a20448be929301ae24a41678d11123a4dac6f584e9001d035e0f9917d1022187445f8853118e1a4c29c84dd06a6133427480f6817f22942f0868b0b0d02d68ed85af27b2011c0b180d7016a444c46c802b0b8247d405f8aab15522ac476e89fb12c633d43c68e1701c20cd421e83e71b563c44997835f077e07940a482dd1fae26244e783711ec23f8a05fc16301ae02d405f88d9005624442c691b9239502fe34f91f4816b035c05a88db237502d605a861d114a16b42f2802b01ae02fc5558edd0f1a05445f9877117e90546023878d0186035c5a18e4701c333fc5f040bf8a4a1a6c2d6930f099a187445285e5017e24441ea843511863a9c35e8db30bfe473414c40b58b5a4c3c266861d114a179406b80bf03e6011c0b185bd0286272478c80b5105e05447b18727053e1a8c8718eed228e0f9440491bb11b63e041b140d78b5e0dac464861702c61e343b68f5101ae02b45c240d78c3a2294070816701ad0dae0b191f481c3229431586470bca45f407086a2854736cc2a488a0835f3c6457d8a3e810f146c04381658b4e0574546416382c63dec341816505460384653416592761a0c452862702c9045e470811682cb16747be8707030e3f920b1c683144a523208fc71f0fca01c2023c04703e63caa060cc43087a) (ReplayFast.packedGroup 6 0xac04382090fbe000400788c90c1e2adc9ac825b03221e049998fab0e9a081c267809d0c22307c6a48b9d05ce0c440698271030e0624684409d8666110446c8ad718020274602877f15562aa45588f5f253608dc76e896305ce1a541fd80a3137e034209bc137001604bc1de81e2826f002c097871f114608243ef8001001e232455b86c50f0243dc1378dcb0fa207743a681370552133c0c18060825f000400780dd90b62322043c209001608e404380dd09fa230c42840dd851e1c7c3ef80dd0496148441287b927720f347d5885512f9021e0078001028a003c104800b0fbe08e4043828d000200ac1488a730f063eac45182e70a02088c38f874d099e4ccc1888155025e1a6c77682af1076236c1b482590c910a46000800f23dd0a363c0841a810f082400587df010e002c10487df02ca45f4846850105220a3468782a70bd22932146d17d07ba0f7c44982a1051a241a148c7df02ca45f4097819f0542148487c428f8fbe059414780878b12146c0438fc50a010a3e256834b22fa42341ee83e10a02119c1508f4100da14ac2da855c825f04bc2de828d8b6a01b212dcbc70c222f2a005c001001e002c464813b00461844057cb9d1a92307a011cb991a923012005c023041208e43f78001001e232455b823f050a096c56b8c0117da30144ce8bc7013a02bc642844115522e6400581fb1761096e46c802b0c22168c5f88bcb148a307c2208d6f18ba1c4c3bc8aab173a27640fd8333032102be11f88d9156e0a1456b8c0117da4e84602899d178e027434f8d6f0ef211045558aa915622e6476e8ded14d6258c0fd8191062a0ccc76383fb00c608dc2d58ae90b7e274c975409d98022fb404e8bc6804700ac10482390002003c4648ab70f0202bc09d82290046048e53986c4815f003c00088c9047e0a1446b820904722adc41d81230d8a3bb4057861117e22f2c60f8db5190a09645ce81fb176902be5f68c05178e02bc642825a850b301c3088c208247082411c87ef0002232409186111796291460f8d6f051a09fe3bc8b9c8247082411c87ef0002003c9d08c05178e35bc14687791731011e3718c068047228c27e88c319320d2c04087210212057c01180470a4a11941f440238046228c47c812284df227474a835284b707ec5cc42398472003c37193b6847300048fa412f8b1204ba109c7e5114623fc4be818f0e3e1ed43d982c9190601b208fc11f111e2b942da858922fa3bea08fd07709fa047c2da841902ae2b942de8893266a1492104c00f000205240fcc78d0dc631320a4cc23183e0c646b78a891a9205245e541f397da18445f8414982762e720a2cbed0dc62fc203ec4151da5008e45190230cfa16d467c40018002008c0a281491192185403e8f5104a21e340f9812b0ee22e120f5d23f17c62ee42288c5d05c64cba0a4c07d001e4eda03ec7df127601f40a44145800224ec0a287ef00461e343b6859d091e21d49ab82f71e8201d425b41498a66423a0a2c0230002003c9db878d1ece232430a80d70ee218dc5c240d78c6e2e1a057ca2300562f6c5d893a1087a096496e40a9902a0eb2011c02b0002003c0118d9901ae01f40548bfd181a30e45e08c310b4602bc5f588e119fa05145d440af98621dc460686db0c2a05245c7407d9b321f7c49d88a30faa1c7c4be908f015e39b403e8d4a835f1ee429a82d31f4902a600080d711b2008c6cc87df005624ec00780a917da2fcc5e28bf5175e168c38587710666285c4f8859d0db618545be81491dda23c45cb8787253a0ad46a5807525dd052631087df20a64ab4446889101c307d425140a98002035c46c80231b321f7c3c5802b127620ec00780a91dda438c0708147179a2f1c5e7870b150903865038f510f1a2d0c070932f060e441a0a3c8d9199a322c05e840b1a1a0ecc83e8e8f06fe0bac11b87610ebe1d74574837c815347e482987df255a01d4448888d01ae23646cc800f08821d1c3c688c91be6168c5a1860f066627143038a1701de0e046f68aab18ba20243ac80a906e62e1a057c93b00fe02bc8a240bd999a322c1d980b585da1142011c02b0002003c0118eed1446035c05e8bfd181a2f5c61f8beb1872168c19d830d0e2626cc4458ba91aba2a544f189ff046e05143958d9917820f9c6d580b519f60d9c1df8f3d051e084c4ca4145801e3034000893b186236b430786150b3a1e1c5c79081009213a4009850f09be36340d740bd8002035c0118a231dda00ac00780bd178e2f445e785a30e26419455589d91b32438a05ec0010412035c0118a231dda00ac49d800f028a2b4c5f68bf717b22fd42d18d9913ba0cec64288130e263edc05e8baf07ca222c4ec8d5d1552278c7cb899f06ba07ac4ff8a6d04720a442714145800208243f788a301ae008c5118eed005624ec367800f03f2438c3c6876d028a168c0a38dfd08162aac76e89d90e121d6c3a784ff17c5051e404848e828b288c56b8c0717b630145d893a1230e0f9c7bc810d1bfa2aac6e78145028e052411b842d135908268fc88e50002035c0118a231dda00ac00781f921c608245698bed17ee2fcc5ec8baf17ea168c46f88130ee2357452b89e321da1f2c6de82391f2e1a9c354859e8413438c4728a231dda00ac3a3878d1be6168c5a180e1142e26cc76383e713e22aa44f186a70d520d7c20580c90759))) (q (ReplayFast.packedGroup 6 0x7fc893411b9d620002081c001001a024c0818ff1192a2adc19641038002003464a8199012602fc063ca73175902fe05f8c31175208fc6e240bf817e4d2c5f08b950d8a371202fc8c30c1e2adc02f8c6502020e9c2be80c6817f29cc5ef4097800224f405f40938002003449e811701261fbc3c18097020604a408d4103800224f43c180970fde040c16f40938002003464a800d000224f4049828b02530254211409381262adc05682bd1851046e00083270f0e24f469c8c73009a4e0c48293570606056a08bc0370001040e0008327127a17dc9c18ff50606166c63991b111d503760e6845d094d032e3718c1c817f19443fb8ca70942362a049c00d04d60002022cb21094900e6448862101b9003600080bf001e107c0228cb516c6352c16882f10e3a163c3148689126600344538c93117e1adc9bd8e65217e15d40498dcd0072183205fc00f000201144998b63058a231c05f85d7031a107c65a88a7117e17440658329022e22845688102822f22743a091628207000402289330ba222fc00782c5114e231c450834909d212f424e857b0a7102fe0078001008a02fc1cf8cb516c6363c16a82d10baa09a477c82c5083e229c49988bf0206330473286550c1a4e342ed80bb1e85040e8d086cb08c247b205fc001196a2d8c1348474801f011405f8001291a1c741d5810318463024308800e8207000402289330ba2523438e83ab022e040c56441178002011449985d1017e523418788a30e3a0eac463811b02521b8c08b412997962e7460f83d3180230842d1895a8237000449990e308b20dd205fc045291a2324000830f0e3a0eac3078ab7076204a4338897080e313f47d0404580e207e40228c5a80e302fca4688a30236136c315895700e102fe02280bf1591045e0978bc6817f16bc08b804b291a011426d861d116602fa08bc04515922074a4640d385fe263484d40d18002114c80f4095820202540e484f910d102561a68625256e319202dc4fd0a4a1a3c2de815d1e810116000871d01a2310c4648001186201146068615171e0ba45e0805b1fe23f045159349009200bc5d48c3f14461efc387405b81a223240228c0d000218545c782e9178207546218c310ef6183c49f802b17ae016c04a802f111e223444881f50946034c9b48d4b11f60c5c52684a481a700040ea80d3175224fc289870111d6154c3de81170b463e8c3858c38812b0344464860f008a303430a8b8f00b62ea400082e917822f5c1998c31188630fc3df870f11ba0254511405b80020c8402d82d681a3000438e80d0824b224430780dda12a07d47a040d3800200bc447893f00161ad46c8814d0e0103466248d42812b000420781d5127e14cc1c58513260a20042c88b211901002e000802f112624fc5908ed5203e352c0054087800224fc29980950aa6080c37e854b072101164648683114a183c000893f1fd223fc63985af1469003e2818c3480172bf4000840f08ae24141ee814f0fd5000604380d1000201140fe81df031e002c463800f0bae202c736408781a2000402281fd03be063c3f7892f1146002c8298e0907910116464800f024a011404388c8808b2324007812501ba0344451800b0002231c49889dd1cda011406e8001126222fc8cc80d326f50376464800f01ba049662d8611193903760688001126206aa022c7e50e3e084c02292db10560b240d740d1824a003c06e80d11191037600780dd024b000409281b51892021c36d4125800224c446381250c1e04fc45f86b723324dec8628655145e224495b81a70852451400e87010a6a352c82a91e2827f04943078001126204fc45f86b723324dec25583eb217e11cc0d38ce8827f183c0008931118e14fc45f86b723324dec04e91510caa4a4c44892b70aea364420b8e9103a2352c82a80191b8104960008125002a51ba09ec5fb1e8e2f6a092c001126222fc35b919926f612ac09283eb08e642fc0d38cea824b0004405946e813b4e3464d400b8002003c464800b010e360455b40878c1e0004498919907de148c25584710b222752005c8c90002003c005808704b604943f2871f013a337420d4125801e2324000800b010e096c00a844c810f24c4006400b919200ac00088c7001e002c0d98ab704b607ec09280230b46184404389f1150504de6a48b98824b2324007800103662adc0fd8125025e18442a2412f980a2e648108c0880172324307802b114e0004463800f00162adc14281f304b62374472812f0d8a04dc2d18611152a4d9c60e80ef045e26641668787075e01244978287027a04fc1b68d1e826f23240078ab70c1e0004602844d1a9224bc5cc82490d420ebc02489c300da15644a7412f9192002c007825b156e1134092c001001e049205cc0b91805002e00088bf126236648cc937b0856002c069c3eb217d028e46083a1044a097c84d8f2e813b22fc45384150c8a4a3a043cc211796307c5ef833b1f6d01f612488a7082a0d1403e8ca722c6060c0ec400d865e1a2481e400b886e24c445388c7082a0d144818d4b05963694836826d08da00641e74001801a0274043820900161f7c000800f0056232409d8a730d8a0344451871f0f0207dc05140d182763d42051cd090e3e228c999917c801b0274000800f11922adc09d800d1ea10276000800f055e00040078145026e002c097871f1146) (q (ReplayFast.packedGroup 6 0x24d40b7802b223e1b6c30786b70c164bbc3828067195201141f792f703964dbc2018ab51e8101160028b89008a2dea04bc0050002167402788c7126a00540b7802b186e30f43b886b70c42182c977870517d2062419a911f0bc6040c5c68559174e01244a7406f82ae34740b2404f800201bc6178c3118522b8c027859d1a861db47b38621119218545c280492102143c2748d8d09be47442ad8bf3012e27c431b8bcd096a02ce2e18506812f00045f98c2f1532000c006923117c20ad402d408389fa154c310859d25de1bfc2de894125e101be002804f00561674037810b0c5a024c3c6876d1ece1dc43be80492102035c61c8ae7012e143c2748bcf1dba12fc6c688c923a22fd485280830e6a1cbc2e1835a812f18b4085859d17421e1c024908101ae143c2748bcf1b1a00cc8e88bf4812700048e14087a5ee4204177885d1a0d01be0378d430ee20ee203ec6210b3a4bbc38390f300e901be61c9263171d013e5e08b431a8501161f988df2761010e2a984fd0c0d00ee6f98b84805f37cc5bb400f881a0112006c001000a2fcc61780b718f1002e0ae81e91f9211ba002c005000300ac005804f0e3a0002005c04f00163664006400b8016003c64a800080170034000804f127e024c01d87df005e223c44688910086002c5cc807d26d2352c88f832500de2dd203ec07d009d002e000804f127e00ec021802f1122223444787df0016300c04393691a96447c1928b8500df0b0c2528a4d00dd021e027804300fb35cc03e404381263d9a005c03b0002013c017800b111e1f7c021893f0126021a005c001005e223c3ef857f0016352c4119076810f3714307807d26d2352c19282c309521294526808708f60edc7c992f6810f000449f846b0e0a165422d407d8fbe000449f890511d6166c36e86fd039a43cc24b927d1e8100ee027809300760cb404b888d0c1e021a01dc093007602cc03e8117175102ce01d8117186101f601d807d016602e408b8c3e81730ccc46e8103022e3032059c04f017202cc34b8bd081730004606824f178d02ce46e877d009e000436d8615016602e429f905314562f5a059cb79036a2e3a03ec16f178100ee000804f127e024c48588d9007601f45cf8ba317222e6438683330b4616740598b7503aa474431693690d12352c5138ca7064a364441c8ab5094902ce30a80cd0e6d01f601d8001009e24fc45b8c2b180601f45f0840f20a6223444880b303aa4a2c03740b3812602cc5c2407d990a30a2037c00103aa24fc31185b300ea16546c8806e8077013c049800100760754063807d1725031e027800100760754063807d1799031e02780010076075449f877d018e103c829928b0db62244446860f01c1031e027800100760754063807d17a1031e01d88d90173013c00081d50172031c03e8bc6818f040c87180bf874e01da05cc00103aa2eac03ec3a7071e474201dc09300762e7c5cc8b750c2a36b45d0403b807630ac60380b9171100ee027807d11b200ec5bf8b77170a2dec19a81028077013c03e80930076300c059c615017d00ee049804b1076013c000847d0efa3714307861515ae2ec45ed9285180a0cd405985ab0b5200ec52b8a5f12f2273466b8ae91e960d844ef811304c900ee19a870d0e7a1cec25f87c9007613142708a19162e0dc45348293046607c2059cbdb066a301438688d9027a26cc5318a57162e1cf427084bf007501f682988930002103c49f80b3170a2de43be80d10db604942ce807c816702cc5e68bc701731df488f40b3812602cc6018f67223d02ce829889301a20004207893f0b3a3714092807da516112c0e98ca6809f013c0008c950019013e006811700020034027901d000202cc027807f001a01f437988a7012e024c05c8b9f173a2ea45d18b9317322e5434f870d0b4635da05ccdc5017101fe02e8ab680fb0004379893d00f9013e000800f192a0004007893d009e228c3f7811b00fe02cc04980c704b6064414286c5022e08fc0978b9d190a307a063c001001e24f402788a30fde046c04980c7001e013c00088a30fde024c08f830f03fa31cc21085591ca61d349748750823f047c007813f009d047e0498b9d19c6307a027c00f0002325402740b99a5630c2027c00f0172231c0598093025208fc12d811f009e048a08fc093050a047c30893b6823f30745ce8bb51802171c60f404f800224f408f8943009d04a605c88c7012634ac099404f8002103c04b88931122013c1ee8157194d02fe7b388ca8173024c05f81290c2202e2094c0bf001e045c0498d2b1e0a26f205fc0bf183d040e2d1820f0efa1c342e586da817f30042d18bb501662f2c1998c1d01262e74107877d001e045c1e98adf000211f4471870b13663e8c05f8a5713c60ef439e84c302f102ce0068103068600041cf8129203a02ca094c001083e24f448f8f0d0bd902ce000800d020624f41a1839f118618a46d0841f114e024c069804b08fe041c05990fb2662086c6e38069084e09d448284bb10ce475c28440c782de031a081c001001a24f408188a30fde046c0498199018e04a40068001020632540cc813f800224f445187ef0236024c097407f9146000449e809312fa01fc6388c72825f04bc5d48c39047e338a097d34b172a1b143368be2825300040068103192a000449e8093173a307c6718ab7074e) (ReplayFast.packedGroup 6 0x144454165800a285a0adc0051dc5055e00283d482ab001462e414d800a243209fc0050c7104f6002863c826700141e0412f800230f2094c001128d04960008bd481ef00045fd40e780022efa067c001171902ee0008c0a816b000462040ad800230da04bc0011849016e0008c44809b000434c404580022012018c001185d00b60008ba6804300045f4400d805a30a49ad8001000a00b45db8c2f005601140068015012e02dc0108bf3157631e480488c9153a030c76e8ded06ba1e34103876d117e00c449a8ce70b3a1f042fe80ef17c22dcc5e64031800a00044638015176e30bc05b8bf318f22a7402288111ea237b476e860f18523074597865905ea257c51c831d02d22134949835326a209041f183db03b609c2010c037001b0004002802d185e008455d8bf300621b3c6188c29176e2b8c015804d2746239461580b7001a2a7c54b8aa313da33344b1879920fa3a8408b856705d6126c28f863501ee26ca026c001000a01142d7802d185e008455d8bf300621b3c6188c29176e2b8c01585c1009a28245548d43119241f408b805b08ee28dc30c80ad024a2f3422089f70eba3172056c00117e630bc5718be123960cd403ec17f022234ca02dc0050b5e1b3c29785530ae216f403791ca809b00043c580450b5e00b40108bf3006230c441d8bb7185e2b8c54c89e5000613dc7578be10a8e04945e68f8f214a05ec15f85788043000402d8031128200b46178c3118522edc571802b008a186c02693a311ca30ac6a1876d1ece41fc9d580cf0b3a4d5c7fb82e500fa2aa48328ea1086a1a6c010902b2766483c3409055059602ea03ec005016e2a645358ecb0dce19a43cc865f044e147c31880f7142d01360188045009a01f47b3405b806201144a08128806300040168c2f18622edc60e80ad17e62aec0188659154a1e3454c80b51ecd00c6000802d185e02b455d8bb717e6307461880311ece02d454c805b001902d6000800517e630746178aa91a562cbc51c8bcd2502110436a405b800200146178a99000613dc5f08653157a016c5e640ad805a30c4022804d0eda3d9c05080a7965e34aa050c61d064e01241d882ef0512257c053404d805a00c66a18c30805b0004002802b008a170401680ad118e05bc6b58c37183e2b9c32c8c59186a005447286e7016e2a745518a65116e3d4476e8963170e0bd4414820d179e0ccc86f85ab0b5201345fa83fd0ec600c4852898b02e6082c073404d926e028402640ada91a0004002802d016a35ac61b8c1f177230e45fa83fd0f1a3d9c0978aa9015a28e45e7926f0daa3562097c001000a30dc1fe8a99000613dc7578be30ca6196455e80b700b62f3a05acd6b0169016e02d806f095902d601680451872350c3b68f67064e1874056809507620bbc4af8049014f00fc12089728127000419a833317d22f542a18016805b0114016948d126a3d44464860f0f1a1db42ce8a5119be4ecc38283231b0e3d040d28ce6805b52346b580a701263d440228bb918722fd40978a091192183c2ce802d0a5e154c37f81b91a6649bc2c58082805b00140538093187204bc0158bf514122ee41fe8aa9022e23244f8883b1ea2094402285af005a1e2c0f58125179e49bc19980b4805b183c1fe86cf0b8202dc619802d1d5d04be5dc8bf507fa2a646df8c3300062f8c75789e5008a16bc3c68735024a42945e740a7814e3d4403e8044814f35ac4a08045025200146198c3917722b9c022861b1ea20c9c4a080930056170405389f115521e343b68e892756033c4048b87121a317434d86a9086a40ac9d98653056e0ac465083a5153a2a7c5e78edd13da0ccc17689191d921472053c00511ca2504367802b153229ac1ac86e70eda194c74487d7101220e448c82db0c62001405b8a9914d6000c3888a1719861b9c76583390cbe029a094c52f0aa640aa03ec94100fa462c9d5411b92822a34435886d0b2a046a092c0010c360d2c461909526a62a347a084ad08ca0a9c86583db134a396c71c8181008614d4a2040a7800a06b42df89cf0cb5018e002833519b5015e6668005088200ac6ac8c5d1a1a06841d64053800200145fd8af300562fa48e4833507ce0964724858d1a1a029c997811709060b8c29e89db0626014c02b8063130e0aca02ac44103dd00b60168a9d14b63b74094402d800a00ac63c8a97199a0ecc1fe8a9d1dba0d945518963153e27b438681231352276c09282e100aa145c0e389190f3a044440b8815211600b41898295207d04a6158821107f244dc44380c3033a1cfa092c9db146e06b417081bf0c31048e01583b3095e10bc2218eac823f4d54464400f83a6003a08dc31f1e81045e0029168808b0114a46411397063fc45ef410387322ada022d3b7008a032c02288c901c3184445a40dd800a17242e1900309ed02ee1ed9295113202ec6ef40d1864e41fc4a083a501ba0a0c4618245048642bc03a92b72229033e9d580a1864e0ec405040c7800a25049d587bd0cfe437c2a9865325dd02e600284050cd6033c9f6404f8ca619742a98071010501169db8001000a00ac02788c7002a23940228c2f016e19fc04bc00102de512419a801717c10116002804f002a239446385a302de00ac04b865d016e01147b3877121be2324199861501ae2f3a022c001009e005404b80b7118e19742ce88e50b46)))) (q (q (ReplayFast.packedGroup 6 0x2f12038c00d05f200845f18acf17b62f642d1878d09921de45e18637172901be310859d12823f3c37e81d300ea1ffc18f83c880cb1a6c66540539282153420680f30839013e02980ed004600340328c39181a044c5e08023001a154c27e804f13e223243c68df31a92183c3b68b8f17521674038862f210201245eb87ff09d63ba40368323044621bc426822f060242bc7a485b302ba10d40bd404f89fa154c02d8bc117fa2a6427b86530b7a01bc61f804f13ca2f0402d8bd703b60ccc2e28e0a80cb01940738bb901da2ec40298023001a154c27e811b175e045c7148bbb1a8623246f98d490eda183c5bb8b910b3a01c431790810092155442187ff09d613a47748ddd02820d4c036819f07ca088c0ae87b11e81019608d80ed004600343958065180a2fd40568ae70aa623246f98b8700e249bc5e782bb0a0e3b742e48055159a13da032c1ef023603b404f80bb0356008c2a9800d0b3a1e043108df31a92033c01680710c5e01240f181251dd20ccc0368065035d027e006802301da014c08d81ef013e154c367859d0f0218846a188c91be61de40f983fd03e2020c5c48b750ca615342378813028238cc3ff8323044610d42208443088a126c437875116f215849ab90af10720bf4267834b11860e7413c810483e30ff431087810b3a13f42a980710c5e02cc4098141088207c45c940b395d602cc5e841f38c421e042ce84fd0aa62df45cb862f03e34204024855509d613a47748ddd00da067c111815d02be3d0439182fa813f2fb49d08c0707fa13f42a9859d0c4205042208bc7118601c484a809f0406010c041888f03ea13a42378105043a499a0a0c141107907be08d80530046003408bc7dd00de1c7c2a984fd0b7a067c32985310a9a11bc290855705420d4c4048a8d10f21f441f18d2307ca10d4446883d06220692029c0ed004600340298c3900b62f045f5800313e216743c081131de22ff46a4862d1752154c03880490c5e2f5c774806d1cc201961118323045e46d2029c83b02360194073805304a20692032c0230c42167408d855301da493c0328bb117722ebc5d6843d022e38a45dd92550283373c08fc6531995045e0118117023b35245c84117801a1f7438f86210f02167427e8553056a37cc5bb90810aaa18bc27584d90622223425140658236493c27e80230aa603b4367811700ca1e3485e800303e228245548c3317422fd491f81ef023d019608b811b249e008c07686cf001a1e3403280031552125408e8003155227c419a8eed02822f3c0bc81fd03f2126a08ec62109fa154c31b88c30106080c30385310a9a0e4486b819e80cb188427e855317b601946f988950e421c8c3098b7a822f046c92784fd0046154c076883b0f161e3408e90bd0006282455481f117ea045c00241f183d61de45c98b991db206166f98b74823b046c076878d001a1c7c3c5924f0046188427e85530d9e20ec032800313e22824554811d1dda05045e78bf503f200120a0c003155228240f58449178a047e08b81f0823b16743c087dd056a1c7c31088c3007214dc84a8a8d054501962ce8bdb00ca37cc9998b7b0c5e0c4208dc023001a044e4a0855325de044c2a687fe822725042a992ef07920c9423740ed8046036e17c800c815f1ffc0c2911680831f7408d40238056008a01fc20903f210bc16386a70299008e01f80af008200fc3718022807f01041578041007e036c60f8bb511922fc456f8097180204ec5e580b38166132206dc041007e023e464861103e604ec5d880bb15ae30141fe8bc7088227dc1a0875d0f1900fe020811f09160ef4193800d0f061b8c4648df3156e023c0898455007d023e24583bd064e1e0c30a8ab702260ec401f811d0282023c06d859901d9047e020811f183e2ed404b8bdf0f1a23240f581031795047e02083552186047c124c6e30175047e3718c050f1a23240f58103178d010602080af008200343c688c90eda185c26d808d16ea35245c34041808204a4006878309b6187451287db0ffe1414263806d129e09dc9da4041808200340ac811e808301040068783012e136c04682399c2e033a046c5af1152187c4ab8b1f28090106006823904922c1492881590f0622a430e8b0d144a1f6c10080410e421ffc4848aed0a0a181c046806d164216dc35885ee8493379492881590c3a08fc1f98b088473003411c834b08a60e943c188a9118616bc7f88749219e351c6a9867b1da21ffc20692871d160f7a11cc239048b0cd41f988c90c1e16bc11fc667078a030c32981c884731e0c5ef828914a507ae00189f1039e1d741824005800a07aa05ec005017908ce002867e80cf001421640018002019a113c005078d087e000821e843700147654213800a18ea108c0010be5083e00085e281b7000406d420d80024d1200bc001002d04560008114841700042194209800a0e520ffc00512d907f600282ec83f300148a141d7800a075a0fbc0051fe507c6002857083df001418441e9800a34f20f1c001121d077e002850a83b7000471241d9800a102a0e4c00527d906fe0008e38836b0004a0841b3800a291a0d7c0051bf906b60009194835700046ff41a58002424a0d0c001239106760008b06833300145a34191800a1b520c7c005089d061e0028af482ff001463c417b80023f4a0bcc0051a1905ce00289d882d3) (q (ReplayFast.packedGroup 6 0xbe460692311be61e344648a9d171e1de476e8ba9004a18dc61f8bd703b61c4c19980dc8037006c5dc811d0046003417c801b1762003c5dc8025274a2eec0178713009e008c00682f91762168c073865d175e2b1c2ce8637210215545d5884309c212fc6da924d107a05dca118aab067e0cf41ff84cb070a16fc4c1401b8046188400682f90f0216740078003009e006c6aa80270776012c28684eb09d23d0401f81a50046003417c806580ca37cc6a180678ef22dd2032cbed15ae280201fc8c310920f42013c2f9004e02ec01ccdf3019d009e01282510c4200fc32e85a31be62df45c48abf07fa48c440984c9153a2a5c41e8b791dba25946668435088611144618027038600e201fc02505f22fb45bf8c0707fa00fc5e38441021a36d201fc2f90c422fb446483fd16fe009460381bb15ae09441de883b06f6230c01382db08ca070c5018edd12ca031401c8aa915622a6450a8963043613dc0bf86690cbe18fc28e826113420b1c4f0814b0d4e0b8409e8111205d00e640c8ea105d61a6c4e0860309c24c943b740278c421e042ce8f4100ea275401c84eb04e614dc267884f0a76160a012c6210f02167438f87dd01a22a3415a87b310de3d042bb82770a19006e0118621001a0be43c0800f0006013c00d802515ce02b46028bf5174219742d192310a522a5c5e78a110696230c08086fb1e8211940e1856d073a3d8c2748301048e0bcc34d87cd027e1ffc0a18060804b0034011804f001e006c0d2800d0046013c007801b0c420be400181370b46350c3bc8b97158648c42648a97172633341a588c302021bec7a0846503860e747b183010d3605f4507401b82160be43c0859d0d9e094431b908109c213ac7a082db003600946198ae7015a30145fa926f179e19741fe82bb0666141c0fb883d1bda03240cb80a8804b009405d81e3024a04bc2d1906506661c4c0b98aaa804b2324013865d007e009456581b315a500fe2d1803f246202cc2648a9d152e1c4c4b28173199a1dbc19b8819076608ea01fc5a317ee2f143898333017205cc0b482331556384c01f863e804f2fb456b8bc70c3213244fb8a370b5616a411b837080371f7415a400f80460034001804f000b018c3c0894100de0014007804b00ee006c8bf84932769003e037862105f21e042ce89410a1a3ba4275820f1e820c7c007401b92824bdc0ea928b00e90016037862105f2250422f832720fe083c0e98d91001d000e013804f0046003403280031872016c5e09349249e23246a4860f17520be46068ef10cba072c07f804900360722001c00300ca02b40138023001a0be405d8df3019e1ae431081cb01fe1e343bc802d0b1601241cd81391d4a06da001c07100ca013c011924f00062ebc21e800d0b3a1e0417c8bb10cba2b5492a8aa3101238a44b187dd20761202001c07100ca009c0c9804f004634ac92786cf001a20ec17c807d00ce000c5548a09066a493c6028bf5247e001432e82131c921e540d4406780062aa469583350892206415c8a3b0c32197456a81c9153a2a84012806680e301940278023175a003417c807080cb009c0118063839a25042ce85de804f008c00682f900ca194c02780271872016c5e08beb269230341f98c6d0426081c38980d1187d009e0118621001a0be43c08065009e009c07380ad004202ec19a85a300c603dc0d083e701da120c2408df303720c1c067878d0ef200b4840804909d613a47748f41041e06341388241043246d2031c2f90176168c19a80ad0f0201040d5812f1f6e2aa43c68df309ca1de404f80ce804f008c00682f900ca194c027802717722eb45d885a300c62ebc929878d24aa2a743bc875902e62e446f990e30c6e2dda031c00d05f22ec42d18781128201045dd87131a861de45c8845f064e4eac063820f20aa438c0e98e54804f003417c86cf010e0cd4695800307e6385463681c915521e3454e8a971542081c01389f9017e034424a86a900fa1a9c0338c0518662fd491f821324aa1e54031406780062aa4224806705d501f6085861500f9019e510899707e60cd479e86190162084c38b806681a31e042ce871f0fba2a343a7848f10de07d409a8f40817f000c554800d05f203446aa92f7017e1a6c90640d18c421de40f5809f01e60344082c185173103ce5888bc6813f02fc03b83b11725021e00682f9010e01c60388104810f0be45ed8be31a8637cc3bc8b7b010e2e52032c023001a0be42ce804f0c4201bc04f8bc101ce2eb45d88baf249e197421e90e500ca07da04fc00d004601bc31082f9009e027c778800d05f2041419a80f3249e35546a188c900fa197430a821316fa1d6492a407d8006282419a8bed15ae2dfc21e807c820b2f6c6f98b7a813f0034011806f05f2013c04f8c3900b62fac9a48c0d249e000c109878d13e21d6c3bc8e81175218dc5eb409f801a008c037862105f2013c038833501e6493c001809f15521c2438f821327424b72079c33505f21e042ce80ad01ee068405d83e70b4603b49978483060e06e437f869b1c8604bc3ee8a8d0f9903b65058a0702e633343c687591c91027e011804f001a01bc038833505f2493c0018aa91a86027c34d858d029a2fd45f687590425027e03786210f02167437f81b903a21ffc04f88c31ec60dcc4489475266601b204fc00314123bb42418bf503d6) (ReplayFast.packedGroup 6 0x21200ec001002e16bc29792470f1a020c624401780223d4400b91bb0f1a000400f8d830ee230e41f68c1f170e1b442b14017a7b21e343b68c49014201cc0538c30802302b46b58030801b37cc5be4001800200440458033004a005c006802b004e05bc463800107fa011c61a8c05179e3554918865d06662a743c681b3119207a41098ded0eda030c3078611040e1c245a58149009222fc35b8373009e2f8c17d801d013a3d0427581e4803b00741a9802702de0ccc01589b7045e0dfc4ac843501de00fc936813903464daa027c025002e009c0b78047179e0ccc01983fd118e022c602865d03d200ac10981e724622a8c4b18a9d1bda3b74006872b24b602440b3404798c600cc045802702de0ff400b802b118e00045778c0917a648c432e8df306662a743c681b3042637b406487150e2e1d6c1c3837f12b2265421f80f4807f0094000817d0229005e0138017004a011c0278d55007e2d2a027cc63008f009c00b8025000230d46048df31716331401fca390d6e162a00bc001002200940068001002e00fc4648b4b010e2aca01fcc63002f009c0b7800d002e00045f3824525b100ce012800112dd005e1a58025002e11a446088c71152396c02780eb0b723a7c936882b037e060429a8046804f00047d78093012a024c01f808f004a0234013800d0e5600ac6318ae7180a2f3c93783330066141c6f98edd1bda032402a8db700ae281a04ac0250d8d024e01f808f004a0234013802b000230d45778bf918122f4c26485070b862322047c0951696025401f808f00021e346318c4d01260ee204ac03f011e000461a88c9244e3314049c025000203c409580c0807f00fc047800d0002021a047c001004a022c0a480011f5e0094045808f007d02360008010811700fc006800100bd01f629887e7038101c627e85531db1009603e8b4b001a01f4012800118c62324307867700e2355203ec07d1191021e313867680fb000461a8cc50c1e0094000800d0cee00040348071876207543c2831b04f901a63078677244d017e30e8676809f23047028016804b013c0128c631101013e01280012401011e2fc806c804b009401fc03f0b760004662403f80024b62012c001002200940008c5b1192190400680010c1e184401f867718cd00fe1168c08804b000462d8095004a232400680010c1e184433b848a804b000401380250021009e000910c804b00047d780251eee2f7c0e78bca804b00047d78d2b00023ebc006860f0c2219dc12d86c50cca073a008c0ad0007318c05a40018056000c0b78011004e03dc01289350c1600841f38093002a04bc35b88c7001a02b4389803f0176168c46f836713c603341ae80cf0f024bbc2e7820700020744032403f81b60092013c003004a24d435b8011004e00e62ce83d90bbe069c8af40278006009449a860b0022493c35b816f118e00341f790e301b61e0497785cf0ca600040e881e9040e0192012c025004e08344644027804a2b240128003118e0034013804b0f02187410084db144a063428785990421009e0128011001a000c013800d0f0616bc4548003117e05bc00a88c70c3a08d41008a250fb60ff478c87ff042208fc28281bf007d009e2d788bf118e23243c6860f0b621db4100823d1022063444e87210e4604243b38211072e09ec14c4025808e069402380270022000c0b78015118e00e4012804f028a0ccc1fe843100b71c4c1098136807300343c08038808f0034023809702b20922023c0270022000c0b7800d008e2f3c60f8bf506660ff4464860f2336184411f8c04808f009c008800302de005402380250e26013c02d814500921894001816f066600343c188bf0022005446383fd04262b5c600865909ee07240f48a9d0186081c6f681730b4203e4949805f111e224c03487ff1ffa4014032875101fe049c7e484cf003209c2034c5a90b5616840618625021601a40b585392672006c4c4837103c22534921806080cb1ffc35d405f80921894001816f066622fc008800d096642848d0831d109a08bc1c180ef0c123ff427483531299016e0278333118e493c05591ef042627c4504921717da30040de8659014a0722027c25b1191011e0ac800c807f0cc46f290a126fd009e0088a39001a1e343b68027007210c2013c76d0ef22e74013803989b60232017c43104fe009e3718136804b011c610402380be232200dc4e91dc1004601b80038056000a007c78b0af1002623380108007013c011800d0036000c61c859d0f020be4606878d1be61de45c7803f1751000e00d800f0006013c011800d0b3a1e0417c80251aaa00fc00440258046003417c87810b3a006c0278025034a02ec01f8038804b008c00682f90f02167400d804f004a1f1c5d8803f005d0096011800d05f21e042ce801b001e000c027802700b600241dd80650116230c08384671e3d002631082f90f02167435c808b039603fc58186ff0c0a05b4000820b004a014427a8a9100121d4c39182ac80b7188417c87810b3a00fc02d8d4300e2168c6f98abf09922de2038c3fd16fe2b5c5e389f708821d740868eac80b70d2c4619095020e119c27392b6807f188435c81cb01fe012437f80010049009e31086b917da37cc5be81cb01fe1bfc0008025009235245cb40259dd24acc09c401b801e006c61c805b17822ff40278023001a))) (q (q (ReplayFast.packedGroup 6 0x940d2400d801a3ebc000800d0036003c00e8c35007623245a581fb010e012200ec00100660036000801d0036003c015800d18722fac5fe83ed00622f5c19d8d491752159461f8713042630343c48b8f09820be46134031807e1e343b687791752012c464400d9076007400d800f00560034776803117c62fd45e7803b07da0cec17c8c050cba2b541099255152e27e405e879502b500c600d800d1dda0074007802b0062010402783ed00aa350c0268a97140e2b5484b89cb15ae2f1c6039187210e198419d8aa9044e493202ac00100820fb441d802b0f1615946a48b9317320cec56a8147152d013e007800d006242f4128804e808300045ec8bc517da0cec2d18d49249a2e5c2b28bf68063000400d800d1dda003c4558031008201ec6a188c90eda01343078a97212e272c3de86530cf614443e94041801e009485e40318036003c6a48b97004b1e0c013400d8002006c007800d00760be4602878d1a561db430a804b04522e1a006c01d0036003c0158031008200340128d43119235243b6804b24ee2e6432e9254809700043078343115608941d0868713de097409d818b149e419c44a889b0ad242243a490950df6349a012c001001e01045ed90bd044a27bc3c18a4f004a34aa006c00117da350c3bc8b9703f60032020c001003a003c3b58041217a12346a482f917390106000800f0ed6006c56e8b968063000400788ab0e3e1f742b280311a8635243b68b990e9e37cc0698b74806301ec007401d80623ebc00080310036003c00e896f00822f8c61a94770932183c5a58255219a012660280478c2a2e1a00ec0310036003c0208be317ea007424c4041800200c4019c00f18c64b646a18e0f013100c6000800f006201040198c39181a011c6a48ba91be643345c74047981a01c440f40338036011c5fa8be307da012c77680410d9e154c0198a97140e4c6c24188c90ca606e430790f0808f006c0258eed008200c42a980491a861de40268a97140e006c4648eed001e18842ce804f00aa0fb402389ca80ab00045f68b970c2a43345be404f80022f6c5ca8df3219a2dea026cccd191607648328f070eba4b940b38bd08093000402085530036012c7768031001e00ac38f87dd0aca01345558ded0092350c464876d0ef2183c30a81dd0b3a01f45ba862f00d901362a984fd0d9e07640ab81791012206c12587b50f66126c28d852b03263d04152829b08de0544036404b808200c40258c0500e20ee2025c0410036003c0158d430ef2000400e88c30aa618842ce804302120cac5cb8b95174649dc1f6843d0281010601882af003600c401d80411a861de40258b991c0e2e72025c001001e43345644041803600ec018800f09fa00746a1876d0ef2358c020800104522dd45cc8b97173a198c2b14041800222ac112868713de07ec0d68751033a062c074804d0d4900c6007849f0002003c0188c39184e385c6a48b8f0f122ea201fc0010ed6492a01dc02b17c62fd491f8c1f07da1b440c890e48063003c6a1801f8eda009a00ec4fd0e3e007200dc01b18723e2c000801b001e0464525401b8002003c6a1876d0036009c00f82e900760004310839f20be4adc84a91d7003a04248e7401f9a86006c3b6800f004e10e200dc0010036350c3b6800f11560464013801f00ba012c018862100de16740208ee90a1e013c10784cf0e9606341a48f42806300c4000401f8002350c3b6800f0232009c01f82291591006e0008d430eda003c00d8027003e017401dc8c900761dd491340239f3a2e9200fc001001e009c27e8343003e008a00dc0011a861db40078113003600c4013c001161a26d4100401b8002044c08c80270035013e4a087810c4216741e4848f0a1a0c7c93c4049980a47549bc40418f02018c020403f80020464455834311860e7c03b90a708fe4adc08488a0803700041cf88c3023213f445587810452417c025909108fe0f4408484cf09d2006c999874d0a1214b48ce88670725009e000834311860e7c786905f069e0f4483585b703da149c2fa8f32804b18545bd401da59e0002007c00f003a30a46018c630f1a30b43b68f670dc630740008c03119237cc0248b84803b4764000801d002200fc776800f237635ac5e78bf50f1a1db46248f67086218842ce8027004a34ac024c0132101009e3678bf507da154c0138a97140e4c6c023c11f090500fe00e800f007e300c00088c90c2a01745c24027888e0cec0158ccd1916009c772403f803a003c6b588c900770004602861500ba2e1a019cbe3179e111c19d802b199a322c090802783fa05e4013403180fe2322013c18f09350076000801d001e009c601878d1ece0aac01d4027803a003c6b58c050f1a31247b38df301ad007e00084fd1186188484a91d7040500767a8800f02a6003c3c68c4902062322007cf51001e004200bc0010442085c89b84d0801f000400f85af002e186c8dd801d245222b43c6876d1892001c2ce82b100d60b941a483f10df23bb414b84f127b200946148bcd001e2a7454b8ded199a0c143ae81d8801f2b8c4e590970cc2197c00780b6804b0fb40158771179e2e1c19d88c9004a27c45048b23021e120a012c3ed153227ec4e5909702661cb43198164803f00042d780170c3648a445688c3212a0e843c6876d1892001c2ce935304420b947a08e4b042a) (ReplayFast.packedGroup 6 0x25c0238005006e1e343b6800100aa1674006805701d24cd4030801113d611bc41c84ec80230004041400d8f1a1db4001804f009a0192005c08b00050016007878d000e000c031801300120014001804b0f1a1db40008055001600543ff800d0022094c280815f003900560e980528013003c00440118e420042007c01b000f2324003878d003e1dc4011400980022b22003c0410f1a3d9c624876d0002000c02a8007002a1f0449a859d0c4e0164720807119be3efc382846d25e20f72003c00f008200d43c68f6718921db400185af0c3a002400a859d00fe0b94003801700d601cc0428003053a013c00080551b824a840288c4b007a006444a8042802b1e3400088c901fa360a004c61d0b5e00d43c6876d0006015401d88c3001201dc00a90cf1e8204a42c982810b0221ac51a8044801f01043c68f671892000c03c803500aa16bc00780270e4e3444154803d02624a8403884d70a9e3d4a013c61d0b5e00d43c6876d00060154248803900e201b40c18b1f266a018426684790362009a01cc61d0b5e00d426b85990072179a020c0350f1a3d9c624876d0006015403d808f00fa02442cc803985ca0212018c001170e2e246da8b78805f00dc0238783013a17643ff805d00e5002e22b800a803b015499a801d0b7900a600084b11819008e0008048803f00049a14015a26e007a007c5af006a015401d80410102230c4d2872501320e5c04983ca8003003c000878d012a004e0188022801f5234000c0030026003c00a8039005224d43e08895006e18b42ce800126661ffc038805b03a20234383818300dd00a60018013001e015404d8029005e1e32000c4d30001027616c8000813719d400040998d0a000201ec03d0001025e2b28000812b07ec0004093890e0002048c22b0001023e0b88000811b0d1c000408b82c20002044c1c50001021e06c8000810b0214000407fa452000203ec089000101ee7cd800080f34c440004077a64e0002039d047000101c6830800080df3ee40004063930a0002030ce3700010176072800080b7037c000405786ee000202ac3450001013e2088000809b104c000404b88120002023c225000100ee1d08000806f22ac0004035915a0002007c001001e000c1a2801300520692019c9d717d900a600083af044a1464019400f8002004c0fd8a4b00021e34023803b0b3a1b3c00981fb0072000c01b800f02160ef48db803f0b46197402582c1006a2aac5548ab1146237b454c8a1512c600a48828199210e1ef4026804f0ef208c461984070c7e098c4d089af00aa121412b864b1ffd01560e3819b032a061a027ca1500060ef40158ba11746382c0ff863f067e19ca026c001006e1e040fd88ab068a1c7c0ee824d009a4ccc00893e5151a01b40a78060806b000400981fb000600dc3c682c10072012c023800f007e19748db803b0b3a1b3c3c0810b077a00ac1d9817902aa2024026927707861de46198123102e26a41b789a3009e2a8c4b1830b00aa00d454b405582d605d43ff903a806b284464581c70a3a121401a82571ffd013e01583b3220a1f3c0ef404d80021f7438f838903ba4b9a025d1b7088249bc3bc8b92808f000c009803b0002167431687811156154c27e862f09662254999820500d900ee009800f055e00043c6801303f6003c01d803f9eea2e6201dc0010f1a004c0fd8e071efd00de00088ab01aa4ccc04d40139ea200040018345006e1be401d80130db500ee0008267008e0e3201bc03b007e00dc06580e1071900fe706803e808f000400183450df2004a020c001042e0d4201bc001007203ec01b403f800200e407d8e86807728e401cc00100063fc402e4025804a2ada01bca6f180900c63ba91ae804f2ae40004013800242043c3801280432fb430a8b7c803f00042d788ad0c4e10049148243042e001c1918282803b15ac0b14011800222ac3c08e94801b19bc00040038002000c006801d003e0fdc00888ab0042028c58d88c918c6011a010c01d020a2d2c00692d6803f000400881fb001a357a00ec0110037007c3c64011801a5232007c00109b6038c31586671b5203ac32b9055068d0036001800f003a009400d80ad002200b43bc801d001e03dc0018015025e1c4c01088c706ae04940da81d713ea168c533800d0175004600e800f00060044012401d803a006c0d2401d8036025c11c8011800207ec008801b8006003c00e8025003a1e343b6801b004e2b2200ec0010006006c007878d00621db40fd82f9003900c63c6800f0036000c00a80011156000c463821f006210c40fd802b0ef22e545cb8ba317260fb419d805a8067150400040319b02000200ec62d0b3a24d446386b71d22173c1da8189041d006e0008003002a02dc007801b126a1e343b68f670b3a390466f80310ee22f8c5fa909707da2a8c46489630c1e1c140dc8483003a496a018c0010b3a24d400a80b717c22fcc84b83ed154623244b1860f0e0a06e4241869d003b0e8c133801c804b1adc49a8038803b0f643109094801b000403c859d01c622b449a802b0b5e145417a812d001a369455a401b80021e347b3801b0ee2307c46486110c2e301407d8b868037000460e88c90c222cbc07d8c02801f00dc001400d8d6e186c8708ddb1bd5000e00680ad00060004006800f003602ec0d28df303f6033a00dc00d001e)) (q (ReplayFast.packedGroup 3 0x1dd43bc80b5005a00bc6f980ba800b003c002800b91921e3400980070002008c3ba8068800b003c002800991921e3401f80010046185403340058016001c04b8047000a003c01b878d0eda000400180550116003402b8089018612fc00a80090b4623242e98021005218545168ccd0061002600a80070006022c0048005012e003c01b878d0eda00ac60693a10066508c3de82e700210056003803700060154023800d00ae00243c6876d0ca61884008872305ce0bec03a80ae8023001c023878d0eda003404484cf0b3a00dc001805500ae025c04392190ffe019437d83230f6220e4360400b800e003c00580090006) (ReplayFast.packedGroup 1 0x2003c00440018002002c02f800680030014003800300c60004017802511910016003878d0002000c00280cf015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434713 : (runProg 6 (evenMask 217) (s2434713,get4 s2434713 0) p2434713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h58 h60 h64 h100 h107 h115 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2434713 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2802,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z835 65),Z3602,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1497,Z4115,Z1497,Z1497⟩,(R u107 Z2216 107)⟩,⟨⟨(R u71 Z302 71),(R u57 Z2924 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z3829,Z998,Z998⟩,(R (R Z1609 u28 28) u64 64),Z2366⟩,⟨⟨(R u107 Z510 107),(R Z3206 u125 125),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1155 71),Z3945,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1839 100),Z2484⟩,⟨⟨(R u70 Z667 70),Z3386,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1345 u28 28),Z4023,(R Z1345 u28 28),(R Z1345 u28 28)⟩,(R u71 Z2004 71),(R u100 Z2685 100)⟩⟩,⟨⟨⟨Z35,Z2834,Z35,Z35⟩,⟨Z882,Z3675,Z882,Z882⟩,⟨Z1522,Z4142,Z1522,Z1522⟩,(R u107 (R u100 Z2254 100) 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R u121 Z2945 121) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3878,Z1039,Z1039⟩,Z1635,Z2386⟩,⟨⟨Z555,Z3247,Z555,Z555⟩,⟨Z1200,Z3965,Z1200,Z1200⟩,Z1879,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z704 7),Z3441,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1403,(R Z4042 u115 115),Z1403,Z1403⟩,Z2064,Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3746,Z925,Z925⟩,⟨Z1541,Z4163,Z1541,Z1541⟩,Z2306⟩,⟨⟨Z417,(R u121 Z3038 121),Z417,Z417⟩,⟨(R u6 Z1077 6),Z3904,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,(R u107 Z2420 107)⟩,⟨⟨Z579,Z3310,Z579,Z579⟩,⟨(R u57 Z1235 57),Z3983,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1920 6),Z2574⟩,⟨⟨Z755,Z3501,Z755,Z755⟩,⟨Z1451,Z4062,Z1451,Z1451⟩,Z2117,Z2755⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2898,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z975 u28 28),Z3784,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1569,Z2339⟩,⟨⟨Z460,(R u57 Z3124 57),Z460,Z460⟩,⟨(R u7 Z1118 7),Z3924,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,(R Z2459 u64 64)⟩,⟨⟨(R Z627 u69 69),Z3337,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1293 u28 28) u58 58),(R Z4003 u115 115),(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z1958,Z2613⟩,⟨⟨Z792,Z3550,Z792,Z792⟩,⟨(R Z1479 u125 125),Z4083,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2164,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3615,Z847,Z847⟩,⟨Z1508,Z4119,Z1508,Z1508⟩,(R u107 Z2220 107)⟩,⟨⟨(R u71 Z310 71),(R u57 Z2928 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z3837,Z1002,Z1002⟩,Z1617,Z2371⟩,⟨⟨Z521,Z3210,Z521,Z521⟩,⟨Z1168,Z3949,Z1168,Z1168⟩,(R u100 Z1848 100),Z2488⟩,⟨⟨(R u70 Z674 70),Z3412,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1349,Z4027,Z1349,Z1349⟩,Z2019,(R (R Z2695 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2841,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3701,Z892,Z892⟩,⟨Z1528,(R Z4147 u115 115),Z1528,Z1528⟩,Z2262⟩,⟨⟨(R u1 Z376 1),(R u121 Z2980 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z3882,Z1048,Z1048⟩,Z1639,Z2398⟩,⟨⟨Z560,(R Z3260 u125 125),Z560,Z560⟩,⟨Z1210,Z3969,Z1210,Z1210⟩,Z1884,(R Z2537 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3469,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1409,Z4047,Z1409,Z1409⟩,(R u57 Z2081 57),Z2736⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z2884 u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z947 u115 115),Z3759,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1549,(R Z2323 u125 125)⟩,⟨⟨Z431,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),Z431,Z431⟩,⟨(R u70 Z1091 70),Z3908,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1719 u36 36),(R u107 Z2425 107)⟩,⟨⟨Z599,(R Z3315 u124 124),Z599,Z599⟩,⟨(R u121 Z1252 121),Z3987,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1926,Z2585⟩,⟨⟨Z771,Z3510,Z771,Z771⟩,⟨Z1456,Z4068,Z1456,Z1456⟩,Z2130,Z2759⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2904,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z3792,Z979,Z979⟩,Z1573,Z2346⟩,⟨⟨Z469,(R (R Z3180 u58 58) u64 64),Z469,Z469⟩,⟨(R u7 Z1126 7),(R Z3928 u115 115),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 (R u100 Z1774 100) 107),Z2463⟩,⟨⟨(R Z632 u69 69),Z3352,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1306,Z4007,Z1306,Z1306⟩,(R u7 Z1974 7),Z2619⟩,⟨⟨(R u1 Z804 1),Z3568,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1483,Z4088,Z1483,Z1483⟩,Z2168,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2814,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3620,Z863,Z863⟩,⟨Z1512,Z4133,Z1512,Z1512⟩,(R u60 Z2235 60)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2933 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z3861,Z1019,Z1019⟩,Z1622,Z2377⟩,⟨⟨Z540,(R Z3234 u64 64),Z540,Z540⟩,⟨Z1181,Z3953,Z1181,Z1181⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨Z682,Z3418,Z682,Z682⟩,⟨Z1368,Z4032,Z1368,Z1368⟩,(R u100 Z2042 100),Z2706⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2854 u115 115),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z3710,Z900,Z900⟩,⟨Z1532,Z4152,Z1532,Z1532⟩,Z2281⟩,⟨⟨Z391,Z2999,Z391,Z391⟩,⟨Z1057,Z3886,Z1057,Z1057⟩,(R u65 Z1670 65),Z2411⟩,⟨⟨Z567,Z3293,Z567,Z567⟩,⟨Z1216,Z3975,Z1216,Z1216⟩,Z1892,Z2548⟩,⟨⟨(R u71 Z729 71),Z3477,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,Z4052,Z1418,Z1418⟩,(R u121 Z2096 121),Z2745⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2888,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3764,Z951,Z951⟩,Z1558,(R Z2328 u125 125)⟩,⟨⟨Z443,(R u57 Z3110 57),Z443,Z443⟩,⟨(R u70 Z1099 70),Z3912,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,Z2436⟩,⟨⟨Z610,Z3319,Z610,Z610⟩,⟨(R u121 Z1260 121),Z3993,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1941 70),Z2590⟩,⟨⟨Z778,Z3519,Z778,Z778⟩,⟨Z1465,Z4072,Z1465,Z1465⟩,(R Z2141 u58 58),Z2764⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2909,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z985,Z3808,Z985,Z985⟩,Z1579,Z2357⟩,⟨⟨Z477,Z3195,Z477,Z477⟩,⟨(R u71 Z1139 71),Z3932,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1827 100),Z2469⟩,⟨⟨(R u6 Z642 6),Z3373,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1317,Z4013,Z1317,Z1317⟩,(R u71 Z1991 71),(R u60 Z2649 60)⟩,⟨⟨Z814,Z3574,Z814,Z814⟩,⟨Z1487,Z4094,Z1487,Z1487⟩,(R u107 Z2202 107),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3632,Z875,Z875⟩,⟨Z1517,Z4138,Z1517,Z1517⟩,(R (R Z2245 u36 36) u43 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2938 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z3874,Z1032,Z1032⟩,Z1628,Z2381⟩,⟨⟨(R Z551 u28 28),Z3242,(R Z551 u28 28),(R Z551 u28 28)⟩,⟨Z1193,Z3961,Z1193,Z1193⟩,Z1863,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z694 7),Z3433,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1372,Z4037,Z1372,Z1372⟩,(R u100 Z2049 100),Z2721⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2858 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3727,Z916,Z916⟩,⟨Z1536,(R Z4157 u115 115),Z1536,Z1536⟩,Z2299⟩,⟨⟨(R u65 Z405 65),(R u57 Z3010 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3898,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1682 65),(R u107 Z2415 107)⟩,⟨⟨Z575,Z3300,Z575,Z575⟩,⟨(R u57 Z1226 57),Z3979,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1902 u69 69),(R Z2562 u58 58)⟩,⟨⟨Z739,Z3491,Z739,Z739⟩,⟨(R Z1426 u124 124),(R Z4057 u115 115),(R Z1426 u124 124),(R Z1426 u124 124)⟩,(R u121 (R u107 Z2104 107) 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2892,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z964,Z3776,Z964,Z964⟩,Z1564,Z2332⟩,⟨⟨Z453,(R u57 Z3117 57),Z453,Z453⟩,⟨Z1105,Z3918,Z1105,Z1105⟩,(R u100 Z1731 100),Z2448⟩,⟨⟨Z618,Z3328,Z618,Z618⟩,⟨Z1274,Z3999,Z1274,Z1274⟩,(R u70 Z1949 70),Z2595⟩,⟨⟨Z787,Z3530,Z787,Z787⟩,⟨Z1475,Z4077,Z1475,Z1475⟩,Z2155,Z2771⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z2920 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,Z3824,Z991,Z991⟩,Z1585,Z2361⟩,⟨⟨Z503,Z3200,Z503,Z503⟩,⟨(R u71 Z1148 71),Z3938,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1833 100),Z2476⟩,⟨⟨(R u6 Z650 6),Z3380,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1321,Z4017,Z1321,Z1321⟩,(R u71 Z1999 71),(R u60 Z2656 60)⟩,⟨⟨(R u65 Z828 65),Z3589,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1492,Z4098,Z1492,Z1492⟩,(R u107 Z2209 107),Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2803,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z837 65),Z3606,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1499,Z4116,Z1499,Z1499⟩,(R u107 Z2217 107)⟩,⟨⟨(R u71 Z303 71),(R u57 Z2925 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z3830,Z999,Z999⟩,(R (R Z1610 u28 28) u64 64),Z2367⟩,⟨⟨(R u107 Z513 107),(R Z3207 u125 125),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1156 71),Z3946,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1843 100),Z2485⟩,⟨⟨(R u70 Z668 70),Z3388,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1346 u28 28),Z4024,(R Z1346 u28 28),(R Z1346 u28 28)⟩,Z2005,Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2835,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3686,Z884,Z884⟩,⟨Z1523,Z4143,Z1523,Z1523⟩,(R u107 Z2256 107)⟩,⟨⟨Z368,(R u121 Z2977 121),Z368,Z368⟩,⟨Z1041,Z3879,Z1041,Z1041⟩,Z1636,Z2390⟩,⟨⟨Z556,Z3257,Z556,Z556⟩,⟨Z1202,Z3966,Z1202,Z1202⟩,Z1880,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z714 71),Z3443,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1404,Z4043,Z1404,Z1404⟩,(R u57 Z2070 57),Z2730⟩⟩,⟨⟨⟨Z141,(R Z2880 u64 64),Z141,Z141⟩,⟨Z926,Z3756,Z926,Z926⟩,⟨Z1543,Z4164,Z1543,Z1543⟩,Z2309⟩,⟨⟨Z421,(R u121 (R u107 Z3041 107) 121),Z421,Z421⟩,⟨Z1079,Z3905,Z1079,Z1079⟩,Z1710,(R u107 Z2421 107)⟩,⟨⟨Z580,(R Z3311 u124 124),Z580,Z580⟩,⟨(R u121 Z1246 121),Z3984,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1923 6),Z2577⟩,⟨⟨Z758,Z3506,Z758,Z758⟩,⟨Z1452,Z4063,Z1452,Z1452⟩,Z2121,Z2756⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2899,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z976 u28 28),Z3786,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1570,Z2341⟩,⟨⟨Z463,Z3158,Z463,Z463⟩,⟨(R u7 Z1120 7),Z3925,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1758,(R Z2460 u64 64)⟩,⟨⟨(R Z628 u69 69),Z3339,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1294 u58 58),(R Z4004 u115 115),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1967 7),Z2615⟩,⟨⟨(R u1 Z795 1),Z3563,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1480 u125 125),(R Z4084 u115 115),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2165,Z2783⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2807,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3616,Z854,Z854⟩,⟨Z1509,Z4121,Z1509,Z1509⟩,(R u107 Z2221 107)⟩,⟨⟨(R u71 Z311 71),(R (R u57 Z2929 57) u58 58),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z3840,Z1003,Z1003⟩,Z1619,Z2372⟩,⟨⟨Z527,Z3211,Z527,Z527⟩,⟨Z1174,Z3950,Z1174,Z1174⟩,(R u100 Z1849 100),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z676 70),Z3413,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1354,Z4028,Z1354,Z1354⟩,Z2025,Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2846,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3703,Z894,Z894⟩,⟨Z1529,Z4148,Z1529,Z1529⟩,(R u100 Z2264 100)⟩,⟨⟨(R u1 Z377 1),(R u121 Z2981 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z3883,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,(R Z2404 u43 43)⟩,⟨⟨Z563,(R Z3261 u125 125),Z563,Z563⟩,⟨Z1212,Z3970,Z1212,Z1212⟩,Z1886,Z2541⟩,⟨⟨(R u71 Z723 71),Z3470,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1412,Z4048,Z1412,Z1412⟩,(R u57 Z2083 57),Z2738⟩⟩,⟨⟨⟨Z188,(R Z2885 u64 64),Z188,Z188⟩,⟨(R Z948 u115 115),Z3760,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1550,(R Z2325 u125 125)⟩,⟨⟨Z433,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z433,Z433⟩,⟨(R u70 Z1093 70),Z3909,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1720 100),(R u107 Z2427 107)⟩,⟨⟨(R Z601 u5 5),(R Z3316 u124 124),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1255 121),Z3988,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1935 70),Z2586⟩,⟨⟨Z772,Z3512,Z772,Z772⟩,⟨Z1457,Z4069,Z1457,Z1457⟩,Z2132,Z2760⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2906,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z3803,Z980,Z980⟩,Z1575,Z2348⟩,⟨⟨Z471,(R (R Z3181 u58 58) u64 64),Z471,Z471⟩,⟨(R u7 Z1127 7),Z3929,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u107 (R u100 Z1777 100) 107),Z2464⟩,⟨⟨Z633,Z3353,Z633,Z633⟩,⟨Z1308,Z4008,Z1308,Z1308⟩,(R u7 Z1978 7),Z2620⟩,⟨⟨(R u1 Z806 1),Z3569,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1484,Z4089,Z1484,Z1484⟩,Z2169,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3625,Z868,Z868⟩,⟨Z1513,(R Z4134 u115 115),Z1513,Z1513⟩,Z2236⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2934 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1022,Z3866,Z1022,Z1022⟩,Z1624,Z2378⟩,⟨⟨Z542,(R Z3235 u64 64),Z542,Z542⟩,⟨Z1186,Z3954,Z1186,Z1186⟩,Z1854,(R u57 Z2499 57)⟩,⟨⟨Z686,Z3422,Z686,Z686⟩,⟨Z1369,Z4033,Z1369,Z1369⟩,(R u100 Z2043 100),Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2855 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3713,Z902,Z902⟩,⟨Z1533,(R Z4153 u115 115),Z1533,Z1533⟩,Z2283⟩,⟨⟨(R u65 Z396 65),(R u60 (R u57 Z3000 57) 60),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z3895,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨Z568,Z3294,Z568,Z568⟩,⟨(R u57 Z1220 57),Z3976,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1895,Z2553⟩,⟨⟨(R u71 Z730 71),Z3486,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1423 u124 124),Z4054,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R u121 Z2098 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2889,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3773,Z952,Z952⟩,Z1561,Z2329⟩,⟨⟨Z448,(R u57 Z3111 57),Z448,Z448⟩,⟨(R u70 Z1100 70),Z3913,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,Z2440⟩,⟨⟨Z612,Z3320,Z612,Z612⟩,⟨(R u121 Z1261 121),Z3994,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1944 70),Z2591⟩,⟨⟨Z781,Z3521,Z781,Z781⟩,⟨Z1466,Z4073,Z1466,Z1466⟩,(R Z2142 u58 58),Z2767⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2910,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z3816,Z986,Z986⟩,Z1581,Z2358⟩,⟨⟨Z486,Z3196,Z486,Z486⟩,⟨(R u71 Z1142 71),Z3935,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1828 100),Z2470⟩,⟨⟨(R u6 Z644 6),Z3375,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1318,Z4014,Z1318,Z1318⟩,(R u71 Z1993 71),Z2651⟩,⟨⟨(R u65 Z821 65),Z3575,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1488,Z4095,Z1488,Z1488⟩,(R u107 Z2203 107),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3639,Z876,Z876⟩,⟨Z1518,Z4139,Z1518,Z1518⟩,(R u107 Z2250 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2942 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3875,Z1034,Z1034⟩,Z1629,Z2382⟩,⟨⟨(R Z552 u28 28),Z3244,(R Z552 u28 28),(R Z552 u28 28)⟩,⟨Z1194,Z3962,Z1194,Z1194⟩,Z1864,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z695 7),Z3434,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1373,Z4039,Z1373,Z1373⟩,Z2051,Z2722⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3729,Z919,Z919⟩,⟨Z1537,Z4158,Z1537,Z1537⟩,Z2301⟩,⟨⟨(R u65 Z408 65),(R u57 Z3012 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z3901,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1685 65),Z2416⟩,⟨⟨Z576,Z3304,Z576,Z576⟩,⟨(R u57 Z1229 57),Z3980,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1903 u69 69),(R Z2563 u58 58)⟩,⟨⟨Z745,Z3495,Z745,Z745⟩,⟨(R Z1427 u124 124),Z4058,(R Z1427 u124 124),(R Z1427 u124 124)⟩,(R u121 (R u107 Z2106 107) 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2893,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z970,Z3778,Z970,Z970⟩,Z1565,Z2333⟩,⟨⟨Z454,(R u57 Z3118 57),Z454,Z454⟩,⟨Z1110,Z3921,Z1110,Z1110⟩,(R u100 Z1733 100),Z2453⟩,⟨⟨Z619,Z3331,Z619,Z619⟩,⟨Z1277,Z4000,Z1277,Z1277⟩,(R u70 Z1950 70),Z2598⟩,⟨⟨Z789,Z3545,Z789,Z789⟩,⟨(R Z1476 u125 125),Z4079,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2156,Z2776⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2921 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z3825,Z992,Z992⟩,Z1586,Z2362⟩,⟨⟨(R u107 Z504 107),Z3201,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1150 71),Z3942,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1835 100),Z2480⟩,⟨⟨(R u6 Z651 6),Z3382,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1322,Z4018,Z1322,Z1322⟩,(R u71 Z2000 71),(R u60 Z2658 60)⟩,⟨⟨(R u65 Z830 65),Z3591,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1493,Z4100,Z1493,Z1493⟩,(R u107 Z2211 107),Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2804,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z3613,Z840,Z840⟩,⟨Z1500,(R Z4117 u115 115),Z1500,Z1500⟩,(R u107 Z2218 107)⟩,⟨⟨(R u71 Z308 71),(R u57 Z2926 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z3833,Z1000,Z1000⟩,(R (R Z1612 u28 28) u64 64),Z2368⟩,⟨⟨(R u107 Z516 107),(R Z3208 u125 125),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1158,Z3947,Z1158,Z1158⟩,(R u100 Z1846 100),Z2486⟩,⟨⟨(R u70 Z670 70),Z3390,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1347 u28 28),Z4025,(R Z1347 u28 28),(R Z1347 u28 28)⟩,Z2011,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2836,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3689,Z886,Z886⟩,⟨Z1525,Z4145,Z1525,Z1525⟩,(R u107 (R u100 Z2258 100) 107)⟩,⟨⟨(R u1 Z370 1),(R u121 Z2978 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z3880,Z1043,Z1043⟩,Z1637,Z2392⟩,⟨⟨Z558,(R Z3258 u125 125),Z558,Z558⟩,⟨Z1204,(R Z3967 u115 115),Z1204,Z1204⟩,Z1881,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z717 71),Z3445,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1406,Z4044,Z1406,Z1406⟩,(R u57 Z2072 57),Z2732⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z2881 u64 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z929,Z3757,Z929,Z929⟩,⟨Z1544,Z4167,Z1544,Z1544⟩,Z2311⟩,⟨⟨Z424,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z424,Z424⟩,⟨(R u70 Z1086 70),Z3906,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1715 u36 36),Z2422⟩,⟨⟨Z590,(R Z3312 u124 124),Z590,Z590⟩,⟨(R u121 Z1249 121),Z3985,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1924 6),Z2583⟩,⟨⟨Z760,Z3508,Z760,Z760⟩,⟨Z1453,Z4064,Z1453,Z1453⟩,Z2124,Z2757⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2900,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z977 u28 28),Z3787,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1571,Z2343⟩,⟨⟨Z466,Z3178,Z466,Z466⟩,⟨(R u7 Z1122 7),Z3926,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1770 u36 36) u43 43),(R Z2461 u64 64)⟩,⟨⟨(R Z630 u69 69),Z3341,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4005,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u7 Z1968 7),Z2616⟩,⟨⟨(R u1 Z798 1),Z3564,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1481,Z4085,Z1481,Z1481⟩,Z2166,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3618,Z856,Z856⟩,⟨Z1510,Z4122,Z1510,Z1510⟩,(R u107 Z2222 107)⟩,⟨⟨(R u71 Z312 71),(R u121 Z2930 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z3841,Z1004,Z1004⟩,Z1620,Z2374⟩,⟨⟨Z528,(R Z3232 u64 64),Z528,Z528⟩,⟨Z1176,Z3951,Z1176,Z1176⟩,(R u100 Z1850 100),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z677 70),Z3415,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1357,Z4030,Z1357,Z1357⟩,(R Z2034 u36 36),Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2847,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z3707,Z896,Z896⟩,⟨Z1530,Z4149,Z1530,Z1530⟩,(R u100 Z2267 100)⟩,⟨⟨(R u1 Z385 1),(R u121 Z2982 121),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z3884,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),(R u107 Z2409 107)⟩,⟨⟨Z564,(R Z3263 u125 125),Z564,Z564⟩,⟨Z1213,Z3971,Z1213,Z1213⟩,Z1889,Z2542⟩,⟨⟨(R u71 Z726 71),Z3471,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1413,Z4049,Z1413,Z1413⟩,(R Z2086 u43 43),Z2739⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2886,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z949 u115 115),Z3762,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1552,(R Z2326 u125 125)⟩,⟨⟨Z437,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),Z437,Z437⟩,⟨(R u70 Z1095 70),Z3910,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1721 100),Z2432⟩,⟨⟨(R Z602 u5 5),Z3317,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1257 121),Z3989,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1938 70),Z2588⟩,⟨⟨Z775,Z3515,Z775,Z775⟩,⟨Z1459,Z4070,Z1459,Z1459⟩,(R Z2138 u58 58),Z2761⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2907,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z3805,Z982,Z982⟩,Z1576,Z2351⟩,⟨⟨Z472,(R Z3183 u58 58),Z472,Z472⟩,⟨(R u7 Z1129 7),Z3930,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 Z1783 107),Z2465⟩,⟨⟨(R u6 Z635 6),Z3357,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,Z4011,Z1312,Z1312⟩,Z1979,Z2647⟩,⟨⟨(R u1 Z808 1),Z3570,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1485,Z4091,Z1485,Z1485⟩,(R u107 Z2197 107),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3629,Z872,Z872⟩,⟨Z1514,Z4135,Z1514,Z1514⟩,(R u60 Z2239 60)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2936 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1025 u5 5),Z3868,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,Z2379⟩,⟨⟨(R Z548 u28 28),(R Z3236 u64 64),(R Z548 u28 28),(R Z548 u28 28)⟩,⟨Z1187,Z3957,Z1187,Z1187⟩,Z1857,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z688 7),Z3424,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1370,Z4034,Z1370,Z1370⟩,Z2045,Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2856,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3715,Z907,Z907⟩,⟨Z1534,(R Z4154 u115 115),Z1534,Z1534⟩,Z2287⟩,⟨⟨(R u65 Z399 65),(R u60 (R u57 Z3001 57) 60),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z3896,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1676 65),(R u107 Z2413 107)⟩,⟨⟨Z569,Z3298,Z569,Z569⟩,⟨(R u57 Z1223 57),Z3977,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1900 u69 69),Z2554⟩,⟨⟨(R u71 Z732 71),Z3488,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1424 u124 124),Z4055,(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R u121 Z2100 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2890,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z955,Z3774,Z955,Z955⟩,Z1562,Z2330⟩,⟨⟨Z450,(R u57 Z3112 57),Z450,Z450⟩,⟨(R u70 Z1102 70),Z3914,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,Z2442⟩,⟨⟨Z613,Z3321,Z613,Z613⟩,⟨Z1263,Z3997,Z1263,Z1263⟩,(R u70 Z1946 70),Z2592⟩,⟨⟨Z784,Z3522,Z784,Z784⟩,⟨Z1468,Z4075,Z1468,Z1468⟩,Z2150,Z2768⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2911,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z987,Z3817,Z987,Z987⟩,Z1582,Z2359⟩,⟨⟨(R Z496 u43 43),Z3198,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1144 71),Z3936,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1829 100),Z2471⟩,⟨⟨(R u6 Z647 6),Z3376,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1319,Z4015,Z1319,Z1319⟩,(R u71 Z1994 71),(R u60 Z2652 60)⟩,⟨⟨(R u65 Z824 65),Z3577,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1490,(R Z4096 u115 115),Z1490,Z1490⟩,(R u107 Z2205 107),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3641,Z878,Z878⟩,⟨Z1519,Z4140,Z1519,Z1519⟩,(R u107 (R u100 Z2251 100) 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2943 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3876,Z1035,Z1035⟩,Z1633,Z2384⟩,⟨⟨(R Z553 u28 28),Z3245,(R Z553 u28 28),(R Z553 u28 28)⟩,⟨Z1196,Z3963,Z1196,Z1196⟩,Z1866,Z2511⟩,⟨⟨(R u7 Z700 7),Z3437,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1374,Z4040,Z1374,Z1374⟩,(R u100 Z2054 100),Z2725⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3733,Z921,Z921⟩,⟨Z1538,Z4160,Z1538,Z1538⟩,Z2302⟩,⟨⟨(R u65 Z411 65),(R u57 Z3014 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),Z3902,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1687,Z2418⟩,⟨⟨Z577,Z3305,Z577,Z577⟩,⟨(R u57 Z1231 57),Z3981,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1904 u69 69),(R Z2565 u58 58)⟩,⟨⟨Z749,Z3498,Z749,Z749⟩,⟨Z1428,Z4059,Z1428,Z1428⟩,(R u121 Z2107 121),Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2895,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z972 u28 28),Z3780,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1566,Z2335⟩,⟨⟨Z457,(R u57 Z3122 57),Z457,Z457⟩,⟨(R u7 Z1113 7),Z3922,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1736,(R Z2456 u64 64)⟩,⟨⟨Z622,Z3333,Z622,Z622⟩,⟨(R (R Z1291 u28 28) u58 58),Z4001,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u70 Z1951 70),Z2601⟩,⟨⟨Z790,Z3546,Z790,Z790⟩,⟨(R Z1477 u125 125),Z4081,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2161,Z2780⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2922 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z994,Z3827,Z994,Z994⟩,Z1587,Z2363⟩,⟨⟨Z506,Z3204,Z506,Z506⟩,⟨(R u71 Z1152 71),Z3943,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1836 100),Z2482⟩,⟨⟨(R u70 Z661 70),Z3384,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1336,Z4019,Z1336,Z1336⟩,(R u71 Z2002 71),(R u60 Z2662 60)⟩,⟨⟨(R u65 Z832 65),Z3593,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1494,Z4101,Z1494,Z1494⟩,(R u107 Z2213 107),Z2800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2805,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3614,Z845,Z845⟩,⟨Z1505,Z4118,Z1505,Z1505⟩,(R u107 Z2219 107)⟩,⟨⟨(R u71 Z309 71),(R u57 Z2927 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z3835,Z1001,Z1001⟩,(R (R Z1613 u28 28) u64 64),Z2369⟩,⟨⟨(R u107 Z519 107),(R Z3209 u125 125),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1163,Z3948,Z1163,Z1163⟩,(R u100 Z1847 100),Z2487⟩,⟨⟨(R u70 Z673 70),Z3408,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1348,(R Z4026 u115 115),Z1348,Z1348⟩,Z2013,(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2840,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3690,Z889,Z889⟩,⟨Z1526,Z4146,Z1526,Z1526⟩,(R u100 Z2260 100)⟩,⟨⟨(R u1 Z373 1),(R u121 Z2979 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z3881,Z1045,Z1045⟩,Z1638,Z2396⟩,⟨⟨Z559,(R Z3259 u125 125),Z559,Z559⟩,⟨Z1207,(R Z3968 u115 115),Z1207,Z1207⟩,Z1883,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z720 71),Z3446,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1407,Z4046,Z1407,Z1407⟩,(R u57 Z2074 57),Z2733⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z2883 u64 64),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z935,Z3758,Z935,Z935⟩,Z1547,Z2320⟩,⟨⟨Z427,(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z427,Z427⟩,⟨(R u70 Z1089 70),Z3907,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1717 u36 36),Z2424⟩,⟨⟨Z596,(R Z3313 u124 124),Z596,Z596⟩,⟨(R u121 Z1251 121),Z3986,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1925 6),Z2584⟩,⟨⟨Z761,Z3509,Z761,Z761⟩,⟨Z1454,Z4066,Z1454,Z1454⟩,Z2126,Z2758⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2901,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3789,Z978,Z978⟩,Z1572,Z2345⟩,⟨⟨Z468,(R (R Z3179 u58 58) u64 64),Z468,Z468⟩,⟨(R u7 Z1124 7),(R Z3927 u115 115),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1773 100),Z2462⟩,⟨⟨(R Z631 u69 69),Z3351,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1303,Z4006,Z1303,Z1303⟩,(R u7 Z1973 7),Z2618⟩,⟨⟨(R u1 Z802 1),Z3566,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1482,Z4086,Z1482,Z1482⟩,Z2167,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3619,Z860,Z860⟩,⟨Z1511,Z4132,Z1511,Z1511⟩,Z2223⟩,⟨⟨(R u71 Z313 71),(R u121 Z2932 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z3854,Z1013,Z1013⟩,Z1621,Z2376⟩,⟨⟨Z534,(R Z3233 u64 64),Z534,Z534⟩,⟨Z1178,Z3952,Z1178,Z1178⟩,(R u100 Z1851 100),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z679 70),Z3417,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1365,Z4031,Z1365,Z1365⟩,(R u100 Z2038 100),Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2853 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3708,Z898,Z898⟩,⟨Z1531,Z4151,Z1531,Z1531⟩,Z2276⟩,⟨⟨(R u1 Z386 1),(R Z2998 u124 124),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1054 u69 69),Z3885,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1661,Z2410⟩,⟨⟨Z566,Z3292,Z566,Z566⟩,⟨Z1214,Z3972,Z1214,Z1214⟩,Z1890,Z2545⟩,⟨⟨(R u71 Z727 71),Z3472,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1415,Z4050,Z1415,Z1415⟩,(R u121 (R u107 Z2093 107) 121),Z2742⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2887,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z950 u115 115),Z3763,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1553,(R Z2327 u125 125)⟩,⟨⟨Z440,(R u57 Z3106 57),Z440,Z440⟩,⟨(R u70 Z1097 70),Z3911,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1722 100),Z2435⟩,⟨⟨Z609,Z3318,Z609,Z609⟩,⟨(R u121 Z1258 121),Z3990,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1940 70),Z2589⟩,⟨⟨Z777,Z3517,Z777,Z777⟩,⟨Z1462,(R Z4071 u115 115),Z1462,Z1462⟩,(R Z2140 u58 58),Z2762⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2908,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,Z3806,Z983,Z983⟩,Z1578,Z2356⟩,⟨⟨Z474,(R (R Z3184 u58 58) u64 64),Z474,Z474⟩,⟨(R u7 Z1130 7),Z3931,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1826 100),Z2468⟩,⟨⟨(R u6 Z638 6),Z3372,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1316,Z4012,Z1316,Z1316⟩,(R u71 Z1988 71),Z2648⟩,⟨⟨(R u1 Z811 1),Z3572,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1486,Z4093,Z1486,Z1486⟩,(R u107 Z2200 107),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3631,Z873,Z873⟩,⟨Z1516,Z4136,Z1516,Z1516⟩,(R u60 Z2242 60)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2937 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1027 u5 5),Z3873,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,Z2380⟩,⟨⟨(R Z550 u28 28),Z3237,(R Z550 u28 28),(R Z550 u28 28)⟩,⟨Z1191,Z3958,Z1191,Z1191⟩,Z1860,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z691 7),Z3425,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1371,Z4035,Z1371,Z1371⟩,(R u100 Z2048 100),Z2719⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2857 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3725,Z913,Z913⟩,⟨Z1535,(R Z4156 u115 115),Z1535,Z1535⟩,Z2297⟩,⟨⟨(R u65 Z403 65),(R u60 (R u57 Z3003 57) 60),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1067 6),Z3897,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),(R u107 Z2414 107)⟩,⟨⟨Z574,Z3299,Z574,Z574⟩,⟨(R u57 Z1225 57),Z3978,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1901 u69 69),Z2557⟩,⟨⟨Z735,Z3489,Z735,Z735⟩,⟨(R Z1425 u124 124),Z4056,(R Z1425 u124 124),(R Z1425 u124 124)⟩,(R u121 (R u107 Z2102 107) 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2891,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z958,Z3775,Z958,Z958⟩,Z1563,Z2331⟩,⟨⟨Z451,(R u57 Z3116 57),Z451,Z451⟩,⟨(R u70 Z1103 70),Z3917,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1730 100),Z2446⟩,⟨⟨Z616,Z3323,Z616,Z616⟩,⟨Z1269,Z3998,Z1269,Z1269⟩,(R u70 Z1947 70),Z2593⟩,⟨⟨Z786,Z3524,Z786,Z786⟩,⟨Z1471,Z4076,Z1471,Z1471⟩,Z2154,Z2770⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u57 Z2919 57),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z989,Z3823,Z989,Z989⟩,Z1583,Z2360⟩,⟨⟨(R Z500 u43 43),Z3199,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u71 Z1146 71),Z3937,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1832 100),Z2473⟩,⟨⟨(R u6 Z648 6),Z3378,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1320,Z4016,Z1320,Z1320⟩,(R u71 Z1997 71),Z2654⟩,⟨⟨(R u65 Z826 65),Z3579,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1491,Z4097,Z1491,Z1491⟩,(R u107 Z2206 107),Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2832,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3644,Z880,Z880⟩,⟨Z1520,(R Z4141 u115 115),Z1520,Z1520⟩,(R u107 Z2253 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3877,Z1037,Z1037⟩,Z1634,Z2385⟩,⟨⟨Z554,Z3246,Z554,Z554⟩,⟨Z1198,Z3964,Z1198,Z1198⟩,Z1869,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z701 7),Z3439,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1402,Z4041,Z1402,Z1402⟩,Z2061,Z2726⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2872,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z3735,Z924,Z924⟩,⟨Z1540,Z4161,Z1540,Z1540⟩,Z2304⟩,⟨⟨(R u65 Z412 65),(R u121 (R u107 Z3037 107) 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1076 6),Z3903,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,(R u107 Z2419 107)⟩,⟨⟨Z578,Z3306,Z578,Z578⟩,⟨(R u57 Z1232 57),Z3982,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1915 6),(R Z2566 u58 58)⟩,⟨⟨Z751,Z3500,Z751,Z751⟩,⟨Z1450,Z4061,Z1450,Z1450⟩,(R u121 Z2109 121),Z2754⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2896,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z973 u28 28),Z3783,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1567,Z2337⟩,⟨⟨Z459,(R u57 Z3123 57),Z459,Z459⟩,⟨(R u7 Z1116 7),Z3923,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,(R Z2458 u64 64)⟩,⟨⟨Z625,Z3335,Z625,Z625⟩,⟨(R (R Z1292 u28 28) u58 58),Z4002,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,Z1952,Z2607⟩,⟨⟨Z791,Z3547,Z791,Z791⟩,⟨(R Z1478 u125 125),Z4082,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2162,Z2781⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z2923 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z3828,Z995,Z995⟩,Z1601,Z2365⟩,⟨⟨(R u107 Z507 107),(R Z3205 u125 125),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1153 71),Z3944,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1838 100),Z2483⟩,⟨⟨(R u70 Z664 70),Z3385,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1344 u28 28),Z4021,(R Z1344 u28 28),(R Z1344 u28 28)⟩,(R u71 Z2003 71),(R u60 Z2665 60)⟩,⟨⟨(R u65 Z834 65),Z3596,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1496,Z4114,Z1496,Z1496⟩,(R u107 Z2214 107),Z2801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434713 ok2434713)
