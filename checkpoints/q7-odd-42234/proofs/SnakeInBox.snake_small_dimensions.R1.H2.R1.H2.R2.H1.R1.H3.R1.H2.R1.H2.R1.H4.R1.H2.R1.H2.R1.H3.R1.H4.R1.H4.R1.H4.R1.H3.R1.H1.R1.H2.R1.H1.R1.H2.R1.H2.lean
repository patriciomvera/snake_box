import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2175752 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7449960491) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 3539287) (lf 12013854883) (lf 12013854883)) (node (lf 12685107357) (lf 123159664394326) (lf 12685107357) (lf 12685107357)) (lf 990910679573217428)) (node (node (lf 1302673) (lf 991317) (lf 1302673) (lf 1302673)) (node (lf 128104447385737) (lf 10200743941) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728441) (lf 9150593986187843141784)) (node (node (lf 118209782161559) (lf 3187075) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452267) (lf 16644104312) (lf 16040452267) (lf 16040452267)) (lf 7896134315035445444742) (lf 69825364451359)) (node (node (lf 6241394717) (lf 3424553) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542185) (lf 12214255668) (lf 35737953542185) (lf 35737953542185)) (lf 14832738507) (lf 128108474425509))) (node (node (node (lf 172037) (lf 827469) (lf 172037) (lf 172037)) (node (lf 774711505958748292) (lf 3490145) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216705591) (lf 139653010145376) (lf 69823216705591) (lf 69823216705591)) (lf 122609976533143)) (node (node (lf 1319057) (lf 140754200363192) (lf 1319057) (lf 1319057)) (node (lf 10994520702001000833058) (lf 14362001413) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161600707) (lf 121510733439131)) (node (node (lf 84628054252200188107210760) (lf 3227913) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751766697) (lf 13422960712) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 140202699612367)) (node (node (lf 2214846487) (lf 3424567) (lf 2214846487) (lf 2214846487)) (node (lf 106115288604825) (lf 116560447045686) (lf 106115288604825) (lf 106115288604825)) (lf 14027448523) (lf 128108608643271))) (node (node (node (lf 1122313) (lf 69826438324303) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 3441009) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 66526426882073)) (node (node (lf 1220629) (lf 14093889002892771967038) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 1187847) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747322053) (lf 12839352759550854397980)) (node (node (lf 7969714099905612644488) (lf 3227925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772698647) (lf 16644186232) (lf 31339772698647) (lf 31339772698647)) (lf 1663051) (lf 106390194929471084095537232)) (node (node (lf 14966579351) (lf 3440961) (lf 14966579351) (lf 14966579351)) (node (lf 1414163272302936090) (lf 126456320278586) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 6510223433) (lf 8121032807))) (node (node (node (lf 1286289) (lf 1144045712428351662) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 3416479) (lf 57727649128487) (lf 57727649128487)) (lf 70922862567457) (lf 123709622509721)) (node (node (lf 17044108140563) (lf 70927023611969) (lf 17044108140563) (lf 17044108140563)) (node (lf 846773498580123812) (lf 13422878792) (lf 846773498580123812) (lf 846773498580123812)) (lf 56630151012419) (lf 14832803997)) (node (node (lf 10404368998033204142098) (lf 3408159) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855785096552530086) (lf 136349643374616) (lf 855785096552530086) (lf 855785096552530086)) (lf 981897982156300482) (lf 9445746397716005126304)) (node (node (lf 123705863954585) (lf 3490121) (lf 123705863954585) (lf 123705863954585)) (node (lf 855786745484361882) (lf 119860189937736) (lf 855786745484361882) (lf 855786745484361882)) (lf 14698569875) (lf 128108608659657)))) (node (node (node (node (lf 1204357) (lf 131407411962059) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 3473755) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 136353804124246) (lf 1564735) (lf 1564735)) (lf 1761367)) (node (node (lf 1433735) (lf 696373) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 425989) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 52233044189211)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781505959783715651750) (lf 10201735192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489704943750) (lf 123710025195735)) (node (node (lf 10537361557) (lf 3195179) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119913) (lf 14227767348) (lf 66524279119913) (lf 66524279119913)) (lf 990906280989769924) (lf 127558718603428))) (node (node (node (lf 1220741) (lf 7449960551) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 3408231) (lf 1368103) (lf 1368103)) (node (lf 96114251522628260181950494) (lf 139653278580836) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 999917878962077846)) (node (node (lf 1812127763) (lf 17248788669) (lf 1812127763) (lf 1812127763)) (node (lf 129204361732267) (lf 15033171973) (lf 129204361732267) (lf 129204361732267)) (lf 8338874188302428700867) (lf 999920078253867210)) (node (node (lf 101715094462613) (lf 3260685) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550856883) (lf 14362484822) (lf 12550856883) (lf 12550856883)) (lf 119310502125705) (lf 9371954918371161194702)) (node (node (lf 4228112411) (lf 3359035) (lf 4228112411) (lf 4228112411)) (node (lf 864792845495894168) (lf 125356540198966) (lf 864792845495894168) (lf 864792845495894168)) (lf 13893198023) (lf 128108608413863))) (node (node (node (lf 79791760605864921497911300) (lf 110621361574202983892762670) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 3539313) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833759) (lf 48933972287513)) (node (node (lf 29139004497941) (lf 141304358756543) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 10201653272) (lf 3288703013) (lf 3288703013)) (lf 7822338331541218279556) (lf 123709890977949)) (node (node (lf 7969822190145161560200) (lf 3277079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1396146674501730326) (lf 10200973336) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 12175256455500821782594) (lf 106390194929471083827036192)) (node (node (lf 53328528793629) (lf 3547567) (lf 53328528793629) (lf 53328528793629)) (node (lf 105016045559963) (lf 109964048269376) (lf 105016045559963) (lf 105016045559963)) (lf 941365585509941392) (lf 66527500754985))) (node (node (node (lf 1417349) (lf 7449944113) (lf 1417349) (lf 1417349)) (node (lf 89464347826474012186542088) (lf 3441023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96718788228421268288176160) (lf 123709622493385)) (node (node (lf 47830836387863) (lf 8657838145) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 14362402902) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 53332690034767)) (node (node (lf 120409073885339) (lf 3277089) (lf 120409073885339) (lf 120409073885339)) (node (lf 855784546461073558) (lf 102265856147496) (lf 855784546461073558) (lf 855784546461073558)) (lf 1053962173398212802) (lf 15772459235)) (node (node (lf 8265006124671624773776) (lf 3342667) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738222026781) (lf 128656283091016) (lf 35738222026781) (lf 35738222026781)) (lf 5704818709) (lf 128108608430249)))) (node (node (node (node (lf 1335431) (lf 130857656139978) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 3277149) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823350956091) (lf 126458467762266) (lf 69823350956091) (lf 69823350956091)) (lf 1540279456911376406)) (node (node (lf 1695919) (lf 8121032761) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 12482723845) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 1558297154291458074)) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362477615) (lf 1187892) (lf 4362477615) (lf 4362477615)) (lf 99135754527527676485877828) (lf 123710025162959)) (node (node (lf 12684894365) (lf 3309873) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023577) (lf 15301640244) (lf 66524816023577) (lf 66524816023577)) (lf 7449747535) (lf 1892455))) (node (node (node (lf 73735) (lf 8523735143) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 3539303) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200686117051) (lf 136355146301546) (lf 140200686117051) (lf 140200686117051)) (lf 48934106603593)) (node (node (lf 12013707411) (lf 1802428) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 15435874309) (lf 102816082649251) (lf 102816082649251)) (lf 55530505183301) (lf 999919527894007962)) (node (node (lf 119307280507017) (lf 3211535) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 15033573472) (lf 12550824083) (lf 12550824083)) (lf 128106595131529) (lf 9371954918370892693662)) (node (node (lf 10805829787) (lf 3522875) (lf 10805829787) (lf 10805829787)) (node (lf 1116998273120665752) (lf 139650191573046) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16040714439) (lf 1071984270166999206))) (node (node (node (lf 7379454313395251101828) (lf 140203773485263) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875298467) (lf 3408249) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751483038) (lf 66526963769369)) (node (node (lf 117108257235091) (lf 140754602934462) (lf 117108257235091) (lf 117108257235091)) (node (lf 368677) (lf 1105972) (lf 368677) (lf 368677)) (lf 8412670172896167501956) (lf 14832853197)) (node (node (lf 50029859676187) (lf 3473689) (lf 50029859676187) (lf 50029859676187)) (node (lf 101717107957911) (lf 109961363914776) (lf 101717107957911) (lf 101717107957911)) (lf 129206509478091) (lf 123710025179345)) (node (node (lf 35736342732825) (lf 3342661) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911276715) (lf 123158187999296) (lf 105015911276715) (lf 105015911276715)) (lf 14430150867) (lf 7047258153))) (node (node (node (lf 1679533) (lf 663601) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 57349) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421873) (lf 119311307448473)) (node (node (lf 47832447049751) (lf 141304358969569) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468967) (lf 15033491552) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 69825498701911)) (node (node (lf 120409073868947) (lf 3309861) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813337) (lf 117659019165736) (lf 31339772813337) (lf 31339772813337)) (lf 630859) (lf 15504007363)) (node (node (lf 2617548835) (lf 3391829) (lf 2617548835) (lf 2617548835)) (node (lf 35738221977629) (lf 119860995244116) (lf 35738221977629) (lf 35738221977629)) (lf 121510330785989) (lf 136904835670185)))) (node (node (node (node (lf 1597603) (lf 1071985919098699946) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 3375457) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823350956079) (lf 125359358771296) (lf 69823350956079) (lf 69823350956079)) (lf 122610110881991)) (node (node (lf 270353) (lf 141303956185273) (lf 270353) (lf 270353)) (node (lf 32438613270563) (lf 13422362629) (lf 32438613270563) (lf 32438613270563)) (lf 13624713411) (lf 122610379350227)) (node (node (lf 48930482233367) (lf 3547567) (lf 48930482233367) (lf 48930482233367)) (node (lf 91880723694654925561987088) (lf 12483436602) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527527676485877768) (lf 140202833862815)) (node (node (lf 14832607389) (lf 3473717) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184567) (lf 17046683700) (lf 136902151184567) (lf 136902151184567)) (lf 6375989319) (lf 1612345848116068390))) (node (node (node (lf 1122439) (lf 8523735087) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 3285391) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117039) (lf 66526963769431)) (node (node (lf 14161207443) (lf 1720445434923434078) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654370) (lf 16643981317) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 53332555816989)) (node (node (lf 101715094446217) (lf 3326223) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557072917) (lf 15436226662) (lf 3557072917) (lf 3557072917)) (lf 8560226109437932765320) (lf 70925010329633)) (node (node (lf 10671579287) (lf 3309887) (lf 10671579287) (lf 10671579287)) (node (lf 34638576050203) (lf 117660227125306) (lf 34638576050203) (lf 34638576050203)) (lf 53331750412361) (lf 1908841))) (node (node (node (lf 237573) (lf 1144045712696983758) (lf 237573) (lf 237573)) (node (lf 8486322021408760414342) (lf 3506553) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356260913) (lf 136903762043093)) (node (node (lf 7822122132367603810436) (lf 70927023808609) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992683) (lf 12483354682) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 123709890928797)) (node (node (lf 50029859659795) (lf 3195163) (lf 50029859659795) (lf 50029859659795)) (node (lf 105015642841255) (lf 123155503644696) (lf 105015642841255) (lf 105015642841255)) (lf 120410416439491) (lf 141302345441441)) (node (node (lf 87045020344130017658339344) (lf 3375433) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 855787295844221098) (lf 136352327729216) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698602707) (lf 8121032745))) (node (node (node (lf 647185) (lf 1859763) (lf 647185) (lf 647185)) (node (lf 128104447402121) (lf 139269) (lf 128104447402121) (lf 128104447402121)) (lf 106115691323553) (lf 136904298930329)) (node (node (lf 100615582834835) (lf 17248821441) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819243183) (lf 15436144742) (lf 12819243183) (lf 12819243183)) (lf 118211393151171) (lf 52232909938767)) (node (node (lf 1286173) (lf 3260711) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 126455112319016) (lf 66524816023607) (lf 66524816023607)) (lf 630853) (lf 8634112179769926238370)) (node (node (lf 11476967587) (lf 3408215) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187757) (lf 128657088397396) (lf 106115557187757) (lf 106115557187757)) (lf 121510599237781) (lf 1117020816129196200))))) (node (node (node (node (node (lf 286725) (lf 7181262891) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 3359067) (lf 15235080355) (lf 15235080355)) (node (lf 12953559213) (lf 125358687682646) (lf 12953559213) (lf 12953559213)) (lf 972894631594852500)) (node (node (lf 1433745) (lf 991285) (lf 1433745) (lf 1433745)) (node (lf 101716705222793) (lf 10201636888) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728433) (lf 9150593986187708924056)) (node (node (lf 100615985488019) (lf 3195139) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226791) (lf 17046683655) (lf 12819226791) (lf 12819226791)) (lf 8486430125394151096454) (lf 69825364418639)) (node (node (lf 4093878293) (lf 3457321) (lf 4093878293) (lf 4093878293)) (node (lf 35737953542169) (lf 12482723892) (lf 35737953542169) (lf 35737953542169)) (lf 14027432133) (lf 125909316706469))) (node (node (node (lf 303109) (lf 827437) (lf 303109) (lf 303109)) (node (lf 1026913085091496068) (lf 3514795) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823216705583) (lf 126459138850916) (lf 69823216705583) (lf 69823216705583)) (lf 999917878962176198)) (node (node (lf 1450129) (lf 140754200232120) (lf 1450129) (lf 1450129)) (node (lf 10994736874783114616866) (lf 14362386518) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235342531) (lf 121510733373595)) (node (node (lf 84628054252200188107194376) (lf 3178765) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 864788446912544912) (lf 14227767313) (lf 864788446912544912) (lf 864788446912544912)) (lf 110514274869385) (lf 140202699612319)) (node (node (lf 4228128799) (lf 3473719) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184553) (lf 117659958689846) (lf 136902151184553) (lf 136902151184553)) (lf 14027448519) (lf 128108608643239))) (node (node (node (lf 40134926082057) (lf 69826438324271) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 3457393) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 53332287332425)) (node (node (lf 29138736029715) (lf 1720444884026638398) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 1105937) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 123709890978005)) (node (node (lf 7969822190145161576596) (lf 3162391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638307581975) (lf 17046683665) (lf 34638307581975) (lf 34638307581975)) (lf 58829979623499) (lf 106389051217826615441096736)) (node (node (lf 14966841503) (lf 3473729) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371814563866) (lf 128655343566906) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 114912858317001) (lf 7047274569))) (node (node (node (lf 1417361) (lf 1056879) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 3359103) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96716463925156082222497824) (lf 136903762043081)) (node (node (lf 30238247673875) (lf 8658034785) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 14227767303) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 8265136760400524181660)) (node (node (lf 120407194837147) (lf 3522847) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552530070) (lf 139648178307096) (lf 855785096552530070) (lf 855785096552530070)) (lf 1053955576194228418) (lf 9445746397715736690848)) (node (node (lf 123708011454623) (lf 3539273) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548349) (lf 123158724870216) (lf 1548349) (lf 1548349)) (lf 8043744303020015894674) (lf 128108608659625)))) (node (node (node (node (lf 1335429) (lf 131407411962027) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3490139) (lf 1351717) (lf 1351717)) (node (lf 35738356244535) (lf 139652339056726) (lf 35738356244535) (lf 35738356244535)) (lf 1540282755513507910)) (node (node (lf 1695879) (lf 1675405038791065652) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 1089588) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 51133398212635)) (node (node (lf 6715326495144419672198) (lf 3285391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450033) (lf 11274616849) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 123710025195727)) (node (node (lf 12684861595) (lf 3260715) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119897) (lf 14362001460) (lf 66524279119897) (lf 66524279119897)) (lf 1695823) (lf 1044961022799544484))) (node (node (node (lf 1351813) (lf 8523735147) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 3424615) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115691405495) (lf 128658296356966) (lf 106115691405495) (lf 106115691405495)) (lf 999917328870719638)) (node (node (lf 1234000593027235859) (lf 2097372) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 102815948431523) (lf 15033475168) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 999920078253867162)) (node (node (lf 101715631349911) (lf 3293453) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282388643) (lf 14630469649) (lf 12282388643) (lf 12282388643)) (lf 128106595147913) (lf 8265145767599913156766)) (node (node (lf 4228112407) (lf 3391803) (lf 4228112407) (lf 4228112407)) (node (lf 1116998273120780456) (lf 126456051843126) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 14966972619) (lf 127008828350631))) (node (node (node (lf 110512261243017) (lf 140203773485287) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 3277173) (lf 127005875314855) (lf 127005875314855)) (lf 7084410014100092207262) (lf 66526426865689)) (node (node (lf 46731190542357) (lf 140203773386943) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094042157) (lf 11274616839) (lf 4094042157) (lf 4094042157)) (lf 8412634141899923931268) (lf 121510733455565)) (node (node (lf 1269787) (lf 3375385) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835849238) (lf 100065759117336) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 12175328513094859710530) (lf 106390194929469984315408416)) (node (node (lf 35736342749209) (lf 3424579) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399648939) (lf 116561118134336) (lf 103916399648939) (lf 103916399648939)) (lf 1008921229322190992) (lf 57731273269289))) (node (node (node (lf 1679493) (lf 860209) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678582280) (lf 3473791) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96718788228421268019740704) (lf 136904298930389)) (node (node (lf 47832447000599) (lf 17249067257) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 14630469639) (lf 3154468903) (lf 3154468903)) (lf 98531217821735768159698950) (lf 69825498701915)) (node (node (lf 102815008776339) (lf 3457315) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 105564391079976) (lf 1515577) (lf 1515577)) (lf 1679437) (lf 15369789635)) (node (node (lf 8265006124671624741008) (lf 3440975) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 33539064504365) (lf 136352864600136) (lf 33539064504365) (lf 33539064504365)) (lf 12544200349672429617172) (lf 136904835899593)))) (node (node (node (node (lf 1597575) (lf 130857656139946) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 3342685) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356211759) (lf 128657491050586) (lf 35738356211759) (lf 35738356211759)) (lf 12617996333166656798742)) (node (node (lf 927837191354318982) (lf 8120901689) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 12483338298) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 12765570287955624935450)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 12214255633) (lf 35737416605737) (lf 35737416605737)) (lf 99135164195684672269221896) (lf 140202833862871)) (node (node (lf 14832378013) (lf 3375413) (lf 14832378013) (lf 14832378013)) (node (lf 66524279021593) (lf 15435874356) (lf 66524279021593) (lf 66524279021593)) (lf 5302214727) (lf 61029808136231))) (node (node (node (lf 188423) (lf 7449927759) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 3391851) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691372719) (lf 139653681234026) (lf 106115691372719) (lf 106115691372719)) (lf 66526426882133)) (node (node (lf 14161191059) (lf 17181671612) (lf 14161191059) (lf 14161191059)) (node (lf 129204361715875) (lf 15436128358) (lf 129204361715875) (lf 129204361715875)) (lf 55531042054213) (lf 1810525)) (node (node (lf 119309428007063) (lf 3244303) (lf 119309428007063) (lf 119309428007063)) (node (lf 837769598262853778) (lf 15301640209) (lf 837769598262853778) (lf 837769598262853778)) (lf 128107668971721) (lf 1843297)) (node (node (lf 10805829783) (lf 3178813) (lf 10805829783) (lf 10805829783)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (lf 16040845519) (lf 1044962122311188646))) (node (node (node (lf 237585) (lf 140203773485231) (lf 237585) (lf 237585)) (node (lf 127005875364007) (lf 3424633) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588483047582) (lf 66526426767385)) (node (node (lf 117108525670547) (lf 140203706269886) (lf 117108525670547) (lf 117108525670547)) (node (lf 499757) (lf 12214255623) (lf 499757) (lf 499757)) (lf 1630279) (lf 14832853149)) (node (node (lf 32437539397651) (lf 3490073) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015777091751) (lf 116558433779736) (lf 105015777091751) (lf 105015777091751)) (lf 120410282221763) (lf 141302345490649)) (node (node (lf 53328528777241) (lf 3227975) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911276699) (lf 125357211287616) (lf 105015911276699) (lf 105015911276699)) (lf 14698586323) (lf 66527500738601))) (node (node (node (lf 918828892453732484) (lf 7047094321) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 1105925) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 136903762026649)) (node (node (lf 84022336846697872777953286) (lf 141304358969537) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449600047) (lf 15301640199) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 53332690001951)) (node (node (lf 837756402579759250) (lf 3162407) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136309) (lf 119858042454056) (lf 66524279136309) (lf 66524279136309)) (lf 5436448837) (lf 15504007331)) (node (node (lf 2886000675) (lf 3424597) (lf 2886000675) (lf 2886000675)) (node (lf 11658630518499585654812) (lf 123159530176596) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 121510330785941) (lf 1117020816129425608)))) (node (node (node (node (lf 873787397950718084) (lf 876645) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 3408225) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823350956063) (lf 126458870415456) (lf 69823350956063) (lf 69823350956063)) (lf 122610110881943)) (node (node (lf 401425) (lf 141303956054201) (lf 401425) (lf 401425)) (node (lf 58827831877675) (lf 13422862408) (lf 58827831877675) (lf 58827831877675)) (lf 14161584323) (lf 122610379350219)) (node (node (lf 48932092846103) (lf 3383707) (lf 48932092846103) (lf 48932092846103)) (node (lf 97318524526761) (lf 12885426193) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485861384) (lf 122610245099727)) (node (node (lf 8117414157133615939732) (lf 3506485) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107875993) (lf 102266795671606) (lf 101717107875993) (lf 101717107875993)) (lf 7449731143) (lf 13208364209916567142438))) (node (node (node (lf 1237127) (lf 69826438324327) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 3342703) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117023) (lf 53332287348761)) (node (node (lf 12013756563) (lf 1720445434923434046) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981860438178) (lf 16644087928) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 51133398294557)) (node (node (lf 119307280490633) (lf 3358995) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608667668) (lf 15704342545) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262138234951729288) (lf 53332555800657)) (node (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455803985946) (lf 119859250413626) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6510223439) (lf 7047274597))) (node (node (node (lf 368645) (lf 1144045712696983726) (lf 368645) (lf 368645)) (node (lf 8486322024707295297670) (lf 3539321) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356260897) (lf 119311441764505)) (node (node (lf 954848892909928580) (lf 70927023808577) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879686309) (lf 12885426183) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 15101305037)) (node (node (lf 50031738740763) (lf 3244315) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 125354526933016) (lf 105015642841239) (lf 105015642841239)) (lf 129206509461699) (lf 9445746397716005191888)) (node (node (lf 87046200935750735069642768) (lf 3408201) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 855787295844221082) (lf 139650862661696) (lf 855787295844221082) (lf 855787295844221082)) (lf 14430134467) (lf 7047028777))) (node (node (node (lf 385055) (lf 1728691) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 1187845) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744817) (lf 136903761928345)) (node (node (lf 118207768879251) (lf 141303956119745) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040468655) (lf 15704342535) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 69825364451415)) (node (node (lf 2214830107) (lf 3309863) (lf 2214830107) (lf 2214830107)) (node (lf 31339772715033) (lf 128654135607336) (lf 31339772715033) (lf 31339772715033)) (lf 761933) (lf 1876069)) (node (node (lf 12013838499) (lf 3424599) (lf 12013838499) (lf 12013838499)) (node (lf 106115557187741) (lf 136353669906516) (lf 106115557187741) (lf 106115557187741)) (lf 119311307415701) (lf 1117020815994978472))))) (node (node (node (node (node (lf 548869) (lf 61030076604459) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 3391835) (lf 12013887651) (lf 12013887651)) (node (lf 12953559197) (lf 126458199326806) (lf 12953559197) (lf 12953559197)) (lf 990909030104334484)) (node (node (lf 1695889) (lf 827477) (lf 1695889) (lf 1695889)) (node (lf 128105521225897) (lf 11274616837) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728417) (lf 1794139)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 17046757502) (lf 16040452263) (lf 16040452263)) (lf 8486466154191170060422) (lf 69825364418591)) (node (node (lf 85837127663781805736280084) (lf 3506473) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524816023605) (lf 12885426228) (lf 66524816023605) (lf 66524816023605)) (lf 14832771277) (lf 128108474179749))) (node (node (node (lf 565253) (lf 1639368545190641708) (lf 565253) (lf 565253)) (node (lf 1026915284114751620) (lf 3539297) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823216705567) (lf 128658162139236) (lf 69823216705567) (lf 69823216705567)) (lf 999917878962176150)) (node (node (lf 1712273) (lf 136904768684216) (lf 1712273) (lf 1712273)) (node (lf 96218878664867) (lf 14630469637) (lf 96218878664867) (lf 96218878664867)) (lf 14161633475) (lf 122610245066907)) (node (node (lf 88520954929301) (lf 3195149) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912512144) (lf 14228267092) (lf 864788446912512144) (lf 864788446912512144)) (lf 128107132035271) (lf 140202699579599)) (node (node (lf 6375612447) (lf 3506487) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184537) (lf 119858981978166) (lf 136902151184537) (lf 136902151184537)) (lf 14966989007) (lf 131407277777095))) (node (node (node (lf 79790579942186610048679940) (lf 69826438291535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 3482023) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 66526963769429)) (node (node (lf 29139004465171) (lf 141304358887647) (lf 29139004465171) (lf 29139004465171)) (node (lf 3020251173) (lf 1187975) (lf 3020251173) (lf 3020251173)) (lf 125908377215173) (lf 123709890977997)) (node (node (lf 7969822186296669536392) (lf 3211543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396149973103861798) (lf 17046839422) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 58829979639883) (lf 106390194929471084095537184)) (node (node (lf 8191210140627843104918) (lf 3506497) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559987) (lf 136351925076026) (lf 105016045559987) (lf 105016045559987)) (lf 123709085573321) (lf 7047274537))) (node (node (node (lf 1679505) (lf 909393) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 3383707) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96718788228421268288241712) (lf 119311441666201)) (node (node (lf 47830433718291) (lf 8658034753) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719399) (lf 14228185172) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 1826911)) (node (node (lf 102814874558611) (lf 3178785) (lf 102814874558611) (lf 102814874558611)) (node (lf 828762948696850582) (lf 11274715176) (lf 828762948696850582) (lf 828762948696850582)) (lf 1053962173398221003) (lf 9445746396616225063072)) (node (node (lf 7084274890716363292816) (lf 3162443) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738222026805) (lf 125357748158536) (lf 35738222026805) (lf 35738222026805)) (lf 1744981) (lf 136904835915977)))) (node (node (node (node (lf 1597573) (lf 131407411765419) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3539291) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738356244527) (lf 123159932829786) (lf 35738356244527) (lf 35738356244527)) (lf 12617996333166656798742)) (node (node (lf 1433759) (lf 2039929) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 12214255621) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 52232909840411)) (node (node (lf 7895918115861830975622) (lf 3326211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 11275477032) (lf 35737416622121) (lf 35737416622121)) (lf 40136939708425) (lf 140202833862875)) (node (node (lf 14832345243) (lf 3178801) (lf 14832345243) (lf 14832345243)) (node (lf 35737953443865) (lf 14630469684) (lf 35737953443865) (lf 35737953443865)) (lf 5436465227) (lf 125909249589412))) (node (node (node (lf 1613957) (lf 7449960527) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 3457383) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115691405487) (lf 136354877866086) (lf 106115691405487) (lf 106115691405487)) (lf 1777753)) (node (node (lf 10134659219) (lf 2097340) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 15301640197) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 999920078253801626)) (node (node (lf 119307817394327) (lf 3326221) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282388627) (lf 14630920282) (lf 12282388627) (lf 12282388627)) (lf 128107132035269) (lf 9371954918371161194654)) (node (node (lf 6375596055) (lf 3440955) (lf 6375596055) (lf 6375596055)) (node (lf 1116998273120780440) (lf 128655075131446) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16040714443) (lf 131407143297191))) (node (node (node (lf 6198790635083801870468) (lf 131407411994831) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 3252619) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751548590) (lf 66526963769417)) (node (node (lf 46732801155093) (lf 140754603065566) (lf 46732801155093) (lf 46732801155093)) (node (lf 401453) (lf 11275395112) (lf 401453) (lf 401453)) (lf 8412670170696942895236) (lf 14832853205)) (node (node (lf 17044376608787) (lf 3408153) (lf 17044376608787) (lf 17044376608787)) (node (lf 1396149973036613654) (lf 102264782405656) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 113813212455107) (lf 141302345490653)) (node (node (lf 53328528793625) (lf 3178821) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399648923) (lf 117660629778496) (lf 103916399648923) (lf 103916399648923)) (lf 1008921229322158224) (lf 8121032805))) (node (node (node (lf 1417373) (lf 1056849) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678565896) (lf 3506559) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96718788228420168508112928) (lf 123709622493337)) (node (node (lf 47830836371475) (lf 17249067233) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243499) (lf 14630838362) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 53332690034719)) (node (node (lf 120407194820755) (lf 3178789) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558581) (lf 109962437656616) (lf 35737953558581) (lf 35737953558581)) (lf 5436448843) (lf 15369789603)) (node (node (lf 8265006124671490523280) (lf 3457359) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 33539064504349) (lf 139651399532616) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237843) (lf 136904835899561)))) (node (node (node (node (lf 1335443) (lf 130857655943338) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3318163) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211743) (lf 136354072559706) (lf 35738356211743) (lf 35738356211743)) (lf 1540282755446259734)) (node (node (lf 1187857) (lf 13872528070709319761976) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 12885426181) (lf 1400875) (lf 1400875)) (lf 1450199766641705027) (lf 1558296054712582170)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362477613) (lf 12215001142) (lf 4362477613) (lf 4362477613)) (lf 99135754491495030974873608) (lf 123710025162911)) (node (node (lf 12684861589) (lf 3391797) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719529) (lf 15704342580) (lf 106115288719529) (lf 106115288719529)) (lf 6375989323) (lf 1612349146718330950))) (node (node (node (lf 319495) (lf 7449927727) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 3309933) (lf 56628003266595) (lf 56628003266595)) (node (lf 106115691372703) (lf 139654620758136) (lf 106115691372703) (lf 106115691372703)) (lf 48934106603545)) (node (node (lf 10403111059) (lf 2089087) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 15704342533) (lf 129205167055019) (lf 129205167055019)) (lf 97926681115943859833552900) (lf 53332555817045)) (node (node (lf 88520954912905) (lf 3260687) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661720085) (lf 15302008932) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443769540) (lf 53332690051105)) (node (node (lf 12819112095) (lf 3277117) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399003) (lf 109963645616186) (lf 34638710399003) (lf 34638710399003)) (lf 8781650092566125297862) (lf 1071984270166769830))) (node (node (node (lf 368657) (lf 140203773452495) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 3449251) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371806279240076607646) (lf 123709622509781)) (node (node (lf 117108525703317) (lf 2105473) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686315) (lf 12214919222) (lf 11879686315) (lf 11879686315)) (lf 47833655337027) (lf 123709890928845)) (node (node (lf 50031738724379) (lf 3522841) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091735) (lf 117657945423896) (lf 105015777091735) (lf 105015777091735)) (lf 129206375243971) (lf 141302345490641)) (node (node (lf 53330676293661) (lf 3260743) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911211163) (lf 126456722931776) (lf 105015911211163) (lf 105015911211163)) (lf 14295916739) (lf 57731139051561))) (node (node (node (lf 253969) (lf 13577380159482652917808) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 1089543) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744829) (lf 136904298930377)) (node (node (lf 84023517546408279781031942) (lf 17249018081) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702699) (lf 15301927012) (lf 11879702699) (lf 11879702699)) (lf 127007486189767) (lf 69825498701903)) (node (node (lf 981871590655615122) (lf 3211559) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558569) (lf 123156577386536) (lf 35737953558569) (lf 35737953558569)) (lf 6241787981) (lf 15772442819)) (node (node (lf 1306066984232058915) (lf 3490133) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 11658617006051033448476) (lf 125358553464916) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 117112149942421) (lf 1117020816129425576)))) (node (node (node (node (lf 1089541) (lf 876621) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 3440993) (lf 125905692565667) (lf 125905692565667)) (node (lf 34638576148527) (lf 128657893703776) (lf 34638576148527) (lf 34638576148527)) (lf 119311441649815)) (node (node (lf 663569) (lf 136904835801273) (lf 663569) (lf 663569)) (node (lf 58827831894059) (lf 14227767301) (lf 58827831894059) (lf 58827831894059)) (lf 15235326147) (lf 122610379350171)) (node (node (lf 84628054252200188107210772) (lf 3178761) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783085) (lf 12886089792) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614661) (lf 140202699612375)) (node (node (lf 1302559) (lf 3359031) (lf 1302559) (lf 1302559)) (node (lf 136901614297257) (lf 105565330604086) (lf 136901614297257) (lf 136901614297257)) (lf 7449862223) (lf 1612349146650951718))) (node (node (node (lf 1368199) (lf 61030076833871) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 3375473) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309487) (lf 66526426882121)) (node (node (lf 14161240211) (lf 1720445434923302974) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064430763) (lf 17046683653) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 53332555767885)) (node (node (lf 119309428007061) (lf 3424531) (lf 119309428007061) (lf 119309428007061)) (node (lf 1499191) (lf 15704662122) (lf 1499191) (lf 1499191)) (lf 8560262142083443769480) (lf 53332555800609)) (node (node (lf 14966579355) (lf 3375425) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371881812010) (lf 123157785346106) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 53331750395977) (lf 57731273498697))) (node (node (node (lf 630789) (lf 1076488969238724782) (lf 630789) (lf 630789)) (node (lf 1384489) (lf 3187075) (lf 1384489) (lf 1384489)) (lf 35738356162593) (lf 123709622509769)) (node (node (lf 954848893111279748) (lf 8658083937) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12685025453) (lf 12886007872) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 15101304989)) (node (node (lf 50031738707987) (lf 3277083) (lf 50031738707987) (lf 50031738707987)) (node (lf 100617327796375) (lf 126454038577176) (lf 100617327796375) (lf 100617327796375)) (lf 129207314800843) (lf 8302034753247350751392)) (node (node (lf 87046201075363972919820304) (lf 3424585) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 855787295844155546) (lf 116561655005256) (lf 855787295844155546) (lf 855787295844155546)) (lf 14430134419) (lf 66527500509225))) (node (node (node (lf 647215) (lf 15168323762) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 1089553) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744801) (lf 8265118743802991411352)) (node (node (lf 100615985504407) (lf 1157564758855778496) (lf 100615985504407) (lf 100615985504407)) (node (lf 11745452199) (lf 15704580202) (lf 11745452199) (lf 11745452199)) (lf 127008023044291) (lf 52232909938719)) (node (node (lf 6241361947) (lf 3375401) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136297) (lf 136350717116456) (lf 66524279136297) (lf 66524279136297)) (lf 14027432139) (lf 6778560549)) (node (node (lf 15235063971) (lf 3473751) (lf 15235063971) (lf 15235063971)) (node (lf 12953559227) (lf 139652204838996) (lf 12953559227) (lf 12953559227)) (lf 121510330671253) (lf 1925227))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1630363545428901930) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 3440987) (lf 15235113123) (lf 15235113123)) (node (lf 864795044787617948) (lf 128657222615126) (lf 864795044787617948) (lf 864795044787617948)) (lf 990910679573102740)) (node (node (lf 1302663) (lf 827445) (lf 1302663) (lf 1302663)) (node (lf 128104984289417) (lf 11275378728) (lf 128104984289417) (lf 128104984289417)) (lf 7121298999747529801888) (lf 52233044189259)) (node (node (lf 118209782145171) (lf 3227907) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040583343) (lf 10200743953) (lf 16040583343) (lf 16040583343)) (lf 8486466157489772093574) (lf 105784551419033653416149022)) (node (node (lf 10805813403) (lf 3522857) (lf 10805813403) (lf 10805813403)) (node (lf 31339638497305) (lf 13422362676) (lf 31339638497305) (lf 31339638497305)) (lf 14832738501) (lf 127558718603460))) (node (node (node (lf 1122437) (lf 1957999) (lf 1122437) (lf 1122437)) (node (lf 1026915284316102788) (lf 3359079) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 69823216672799) (lf 136354743648356) (lf 69823216672799) (lf 69823216672799)) (lf 972895731106496662)) (node (node (lf 1204243) (lf 1153058409375531192) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 14630821978) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 122610245001371)) (node (node (lf 84122774184073) (lf 3244301) (lf 84122774184073) (lf 84122774184073)) (node (lf 864788446778294416) (lf 14362001425) (lf 864788446778294416) (lf 864788446778294416)) (lf 128107668906183) (lf 140202699579551)) (node (node (lf 2080595991) (lf 3522871) (lf 2080595991) (lf 2080595991)) (node (lf 136901614182553) (lf 123157516910646) (lf 136901614182553) (lf 136901614182553)) (lf 16040730831) (lf 131407277777063))) (node (node (node (lf 79791760533807327459983364) (lf 69826438291503) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 3506545) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 53332287332377)) (node (node (lf 46731190509587) (lf 141304358887615) (lf 46731190509587) (lf 46731190509587)) (node (lf 368683) (lf 10200743943) (lf 368683) (lf 368683)) (lf 125908377247941) (lf 15101305051)) (node (node (lf 7969822190145161576584) (lf 3227927) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1396149973103861782) (lf 92369177608216) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 58829979607107) (lf 106390194929471084095471648)) (node (node (lf 1318945) (lf 3522881) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 139650460008506) (lf 105016045559979) (lf 105016045559979)) (lf 123709085556937) (lf 66527500755017))) (node (node (node (lf 1286277) (lf 909361) (lf 1286277) (lf 1286277)) (node (lf 89464347790445215167578120) (lf 3408255) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96718788228421268288241696) (lf 136903762043033)) (node (node (lf 30238650343447) (lf 70926620958785) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228259887) (lf 14362001415) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 53332690034775)) (node (node (lf 120407060603027) (lf 3211553) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 100066832859176) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053962173263995074) (lf 15504023779)) (node (node (lf 8264866511433774596240) (lf 3195211) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738222026797) (lf 126457259802696) (lf 35738222026797) (lf 35738222026797)) (lf 6241820693) (lf 136904835915945)))) (node (node (node (node (lf 1204359) (lf 129207851638955) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3178845) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356244511) (lf 125358956118106) (lf 35738356244511) (lf 35738356244511)) (lf 1540282755513507862)) (node (node (lf 1695903) (lf 8658034777) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 12214902838) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 1558297154291458122)) (node (node (lf 7896026202252887867526) (lf 3350935) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3288719401) (lf 426001) (lf 3288719401) (lf 3288719401)) (lf 57729259986953) (lf 123710025195679)) (node (node (lf 10805813397) (lf 3211569) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023593) (lf 15033172020) (lf 66524816023593) (lf 66524816023593)) (lf 5436465223) (lf 127558718357668))) (node (node (node (lf 1105927) (lf 7449960495) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 3506535) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405471) (lf 139653412798566) (lf 106115691405471) (lf 106115691405471)) (lf 53332287348821)) (node (node (lf 10403094675) (lf 17181671612) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 15301910628) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 990912328639266970)) (node (node (lf 101715094462601) (lf 3162383) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824099) (lf 15033171985) (lf 12550824099) (lf 12550824099)) (lf 128107668906181) (lf 9371954918371161129118)) (node (node (lf 86441664369572614550798358) (lf 3506491) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1116994424628641944) (lf 136351656640566) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 14966972615) (lf 1071984270166999238))) (node (node (node (lf 7379382255801213173892) (lf 131407411994799) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 3375481) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751548574) (lf 53332287234073)) (node (node (lf 83418980732527781374738436) (lf 140754603065534) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009381) (lf 425991) (lf 4094009381) (lf 4094009381)) (lf 8412670172895966150788) (lf 121510733455517)) (node (node (lf 32437673631771) (lf 3424537) (lf 32437673631771) (lf 32437673631771)) (node (lf 101717107957927) (lf 105563317338136) (lf 101717107957927) (lf 101717107957927)) (lf 120410416455883) (lf 123710025212065)) (node (node (lf 53330676293663) (lf 3260741) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399583387) (lf 119859653066816) (lf 103916399583387) (lf 103916399583387)) (lf 1008921229187940496) (lf 7047258185))) (node (node (node (lf 1679517) (lf 1056817) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 3539327) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 136903762026697)) (node (node (lf 47832446984211) (lf 17249067201) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243495) (lf 15033171975) (lf 4228243495) (lf 4228243495)) (lf 118210990497987) (lf 53332690001999)) (node (node (lf 120409073901723) (lf 3227941) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813353) (lf 116559507521576) (lf 31339772813353) (lf 31339772813353)) (lf 6241755211) (lf 15772475619)) (node (node (lf 1335331) (lf 3490127) (lf 1335331) (lf 1335331)) (node (lf 35738221977645) (lf 117661971955796) (lf 35738221977645) (lf 35738221977645)) (lf 119311307530437) (lf 128108474212521)))) (node (node (node (node (lf 1597587) (lf 129207784521898) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 3342687) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823350956087) (lf 139652607492186) (lf 69823350956087) (lf 69823350956087)) (lf 119311441748119)) (node (node (lf 139273) (lf 141303956185305) (lf 139273) (lf 139273)) (node (lf 32438747504683) (lf 12885991488) (lf 32438747504683) (lf 32438747504683)) (lf 13356277955) (lf 1558297154224209946)) (node (node (lf 31338296188951) (lf 3514795) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362477609) (lf 12482723857) (lf 4362477609) (lf 4362477609)) (lf 99135754527523827993837576) (lf 140202833862863)) (node (node (lf 14832345237) (lf 3424565) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719513) (lf 16643981364) (lf 106115288719513) (lf 106115288719513)) (lf 7449731147) (lf 1612349146718330918))) (node (node (node (lf 581639) (lf 8523735119) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 3342701) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117047) (lf 53332287348809)) (node (node (lf 12013723795) (lf 69826438225983) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 15704563818) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 53332555817037)) (node (node (lf 101715631349909) (lf 3293455) (lf 101715631349909) (lf 101715631349909)) (node (lf 4094074917) (lf 15435874321) (lf 4094074917) (lf 4094074917)) (lf 7969930299079227113608) (lf 53332690018385)) (node (node (lf 14966595743) (lf 3309885) (lf 14966595743) (lf 14966595743)) (node (lf 33539064422427) (lf 116560715481146) (lf 33539064422427) (lf 33539064422427)) (lf 1712209) (lf 1071983720075411622))) (node (node (node (lf 630801) (lf 140203773452463) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 3473785) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581121) (lf 119311441764553)) (node (node (lf 702645114753925252) (lf 8658083961) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11611234469) (lf 12482723847) (lf 11611234469) (lf 11611234469)) (lf 56629748359235) (lf 15101305045)) (node (node (lf 32437673615379) (lf 3162395) (lf 32437673615379) (lf 32437673615379)) (node (lf 101717107859607) (lf 119856968712216) (lf 101717107859607) (lf 101717107859607)) (lf 129207314784459) (lf 141302345441489)) (node (node (lf 53330676293657) (lf 3342663) (lf 53330676293657) (lf 53330676293657)) (node (lf 102816351084699) (lf 128655746220096) (lf 102816351084699) (lf 102816351084699)) (lf 14295916691) (lf 8121032777))) (node (node (node (lf 385041) (lf 1859795) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 1106053) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744825) (lf 123709622395033)) (node (node (lf 87421443301523) (lf 17249018049) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702695) (lf 15435874311) (lf 11879702695) (lf 11879702695)) (lf 127008023060679) (lf 69825498701855)) (node (node (lf 981886983818403986) (lf 3227943) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35737953558553) (lf 125355600674856) (lf 35737953558553) (lf 35737953558553)) (lf 663629) (lf 15772442787)) (node (node (lf 11208532131) (lf 3359063) (lf 11208532131) (lf 11208532131)) (node (lf 11658630518499183001628) (lf 126458065109076) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 121510599237829) (lf 1049465172316979368)))) (node (node (node (node (lf 73733) (lf 876589) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 3473761) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576148511) (lf 136354475212896) (lf 34638576148511) (lf 34638576148511)) (lf 122609976631447)) (node (node (lf 1187977) (lf 140754200363224) (lf 1187977) (lf 1187977)) (node (lf 58827831861283) (lf 14228168788) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 121510733439179)) (node (node (lf 84628054252196339615170568) (lf 3211529) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751783081) (lf 13422362641) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125765) (lf 122610245099679)) (node (node (lf 2214846491) (lf 3408183) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297241) (lf 109963377180726) (lf 136901614297241) (lf 136901614297241)) (lf 100949364644900102929465414) (lf 131407277777123))) (node (node (node (lf 1630343) (lf 61030076833839) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 3408241) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309471) (lf 48934106505241)) (node (node (lf 7748434236364146507923) (lf 14093889002892771967038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944578930204834) (lf 17046741118) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377182403) (lf 53332555767837)) (node (node (lf 6789122479188201341064) (lf 3522835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638441930775) (lf 16643981329) (lf 34638441930775) (lf 34638441930775)) (lf 8560262142083443753096) (lf 53332555735073)) (node (node (lf 12819095703) (lf 3408193) (lf 12819095703) (lf 12819095703)) (node (lf 1414164371881811994) (lf 125356808634426) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 6510223437) (lf 57731273498665))) (node (node (node (lf 9887797121271134814212) (lf 1144045712696787118) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 3219847) (lf 26940786663433) (lf 26940786663433)) (lf 35738221944865) (lf 136904298930391)) (node (node (lf 1237015) (lf 8658083905) (lf 1237015) (lf 1237015)) (node (lf 12684992677) (lf 13422362631) (lf 12684992677) (lf 12684992677)) (lf 47834057990211) (lf 14832804045)) (node (node (lf 10404224882845128286226) (lf 3391773) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015642742935) (lf 128653061865496) (lf 105015642742935) (lf 105015642742935)) (lf 129207314768067) (lf 9445746397716005191840)) (node (node (lf 106113677910169) (lf 3457353) (lf 106113677910169) (lf 106113677910169)) (node (lf 846779546229620890) (lf 117661166649416) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698569923) (lf 136904835916005))) (node (node (node (lf 9961593105864873607174) (lf 991333) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 1187973) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171361) (lf 9150593986187843240088)) (node (node (lf 118208171548823) (lf 3162371) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226795) (lf 16643981319) (lf 12819226795) (lf 12819226795)) (lf 127008023109831) (lf 69825364451407)) (node (node (lf 4093911069) (lf 3408169) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136281) (lf 139649252048936) (lf 66524279136281) (lf 66524279136281)) (lf 13758980293) (lf 128108474425541)) (node (node (lf 11476983971) (lf 3490135) (lf 11476983971) (lf 11476983971)) (node (lf 12685107373) (lf 119861129461846) (lf 12685107373) (lf 12685107373)) (lf 990910679573217476) (lf 7449960523))))))
set_option maxRecDepth 524288 in
private def p2175752 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2564499897902be33ec4c9891b135201f403f82ef077a0f9454a8d0591ee33f61cc88a080fb000c538807d0f8a08fa668c22908be2ae406f823319a22ac2672c89f198f1964230cccd1511117e3e48cc715610a8e1308229022e069c06f805914f2008c010801f000229c415180eb151a332455c8a8908be09b44be897f12362444531899519aa2a440af832919fe25641b283690b1624141cc8409088224c454a8abd00fe0bc419d846111753356544802300420cec246c3e307ca2a5447b88ac88bf08a4546848d05ca016453c800114e2339403f8931120a25640af845f19fa3352681c91b135133962c58cff19ca2a4267fc32919fe0da2680ca7b14e60e641b384350866024a67fca7b14e610fc21e809299fb246c4d483bc99e723bc45542a384c2045c0d380df00b2008c00f800114e22a841518a8d01ea25144a3890512122564499815f19922ae45448cfb132a24444bf8cf304d933ee0118021067622241f28a9d152a33e632c8cf791ee33d61cc88a299e708a453c8a7105ca01fc672c45f19aa246c672848d881211741b383991529117e18581c707c6117c54a839911ee1232672c30b038e26a453183bd07c6117c54a839919ca1232678ca9d19df2a64676c4f7198133ae262853e99d3145c4e9c2a113090a8e55082610452046408b81a701be0d0c119822f15620a8c6648ab919762a645508ab100b229e4012801f000a00045388ceb00fe24c44998905121225644e9815f09d6145c4ec891b13520ef422f8a951512222444388f719d133ae0118021131627644ed891b1222298c4ca8cb908be2a546728a891112221c674ca9d155a1964673c7df113d339646a88f3157a333e41b88ba997b145c150c91713c109861758261199e1f1415043b78cde227a150c1a705420edc08b8cbc99c71b5c4554cdb89ca182c2ce8794999f09840d382eb05420edc1148119022e016453c80230042000c0008a711562336c11f897512ee25e4482890912162564499894902c201fc07a86f9197a1ee4544833b1326246c4fb8cce99c3230c66fc9fb14aa29a265ec0230042007c1368cbd12fd336e55882290232045c06f80eb15420a8c6638ab919a332ec3ed8a988e7322ec46188d50e72227c32f8aa8998f1ee43e987dd155a2a643b38cbf89ee1eca151caa1156229e40128023003e0014538826d130a245c4f082a31532262c28b807f09d624cc4aeca4d13a50a8e27b8cbb1982331c55c4261834e0bac15083b7022629cc53d801d04ba013408c811700b200940118021003e0004130895d02c232fc1518aa119a2335448d89f719922ae4544833b1112221c4ca8a9d155a24444ed8cdb19bb2a6426e851699b7131433787eb0a76227c26988f50c161b9c5544cd9907622ea66bc6f909ca182a66ac0230042264c65c4cd185d608a453c80230042000c5388ab1047e25dc484893300fe1be46648ab915120cec4c98995123624444fb89db19a21f946674cd38ece312a667c60b09a61ecc3b38989910e2ab2151c2eb01be016c53c80230042000c0008a710c1203d44a2894712922414484890b131224cc4bc82a300fe08fc41e8a890676264c4ca891b1222289c4ed8ccf19a3262c54c4ccf999e134c3ca4ccf998233364448a9c997f069c17582610452046408b80df01d608cc65f8ccb957233264418a88998f220454e4cc18ba2195c3134cbf95422ac415083b714f200940118021003e00145388cbb1532330403f89331212274c2758cbf0a2d331601280210dca1cd46588cc38bd62a72660c0230042262c65fc9db197b24444ca8cb986762a224c5c025003e32f24aec26105d6016c53c800314e225644ae8905121624c44a28975131601fc1518a890452046408b80df004a008c010801f0676264c4ca891b1222289c4ed8cb901d608cc5508ab111062ae465d8a99197b145c2c7851a997713dc3f286630f6621dc3134cb98006000453880f5047e139441e87948543016c02c80030002057c150895d1472262a65bca65144d32d64788679114532ce2c088aa9963174432c8624995316c46544caf90ae16c40494cad856e2062655c2450fce1eca654c3070125329e4148c1a994b0994651ca27194329944be4c9f90f60f343554c9d854e0f7264dc76d10f9326607880ef18b9325e1a28797192b268c649ca451459324640d8c18991f111439388d2990b248c6424c8d87b6070c3554c8b82e21aaa644c0eb068d321e1198344990b208c02f4c838ede21f2640c78d0f0e1fb41104c7f8da201ca63ec32f0662006a63dc8eb11a131e64988c7780be2496482892498eb20a43cb4c739036307247fc8ff000d31c63ba855f102d31be003805f11fe29744914c6d949e31ae532899c98d30ffc4584c678aba1c843544c6590f23142631c4211175318627b862289db13b462fc5590951317611b823918b7001c03f890314be24c262cc93100fd315e24e8499102131562ed85dd0035314e080862698a3092c3d94c4f84161e32626c4bf0f19312e262878698931f045c94c47870a2e72622c62d187617fc2628c43988630043268bde988718e431e8be2988330fc5ce8385170130fe1b98379170930f661e8c270f7630b261ec7cd0f82308a61dcc3b187a2fbc31c8bf2987b19143198c0098772fec604862f183d30e643f888117e930de0b9800900e5) (ReplayFast.packedGroup 6 0x1646d846b000a22ea6b6c8d10dca1c4c55488e908d621c43a44d6791aa11ac1728869157a355e4758cca90d3235402c8a79000229c445e88bb0b3a01fc498890512b205843758aa911ea2ae4002c8691129000e08b8119000600140758d571acd35ae19483fd07b5359e54a8a8d1ace2aa46648ab907320094011801f11ee228445187b9151222244438a9d155a19bc3f68a99150a170413489d30a3535a62af86ae9acf2a545468cc915720e6447d8a891a12228a6b2c91b14c622f26b1c39d04c62a126b0c32906c5357e1348a849abb24544e14d5b90ce11926acca5719261e5a6abc1d71552332455c8a8911122a746aac8f519c5354e26380729aa324544c14d4d91022a74699c6d7129323b445540059542037c0028cc91572252454a8d4d157a353c5488421151a0e6454488891a65353e47b83fd1159353653d8a73003a23cc544888711122ab454e8d41196219642e8840508061c9444f862700e61fac3ef85030dbe12ec2ff4d4191de22b269fc7e71a6f0e8c4504d2b91aa275641b88b892932a840e380df14f629cc0eb8aa90e722af46a085248e73069c02c800114e2104420b815f01ea256452f894489cf1b7c45540059542000c08b81a700b200045388cc91572001455884e7150a1ce41a28a8d01ea2514482895902be252454a83991512221c4448d3e92cb1d9c3ef87ae9293008c00f831704c625fc485ca891222265467d473989ce2a14011801f133a268448d891312fa29a413182690f72242c55e88690e71242e2738a850046007c1318317152a09a43dc88f319c9219632f88fb113d139e3f38d1d1552075c54a81dd8746343a002ccc915722a840018119022e069c06f8059000229c43c88865151a03d469b8943128a251c4a48abd12022414484890b12ca256449989d502be05840ee8a8509ce00145544d219a1a264a273c023003e197c5448cfb132a244447a897f113e1ee413441dd95421e4469b8abd00b229e469081dd000b1bac00288451186298c48d899319f62a22002ca79000a29c403f8847118629a44898a2b0f2e1e743e184e69a430e740eb8aa90cbe34d44524d1f8fda2622432c023003e0d144ce891b12fa219454287c504d121961a289a3122a28b44ce891b13b2009400f8d2b0f2e347c54a83a31a421fc454c88650a35347e69a8d1e9a9319644524d379a6e35226a5c659114532866508a629a93071c53985251552075c54a839911e610dc1b1836709160cac17b82568a4b197c47887130ec6189431485db0b46227c29285029a8f23546a2c8311175350e62a87150c4934de1ce81c714e634dc55481d7152a23cc21b8367091609d44504d418cbe23c438987630c521d7c2d184f70b0a172269fca9d155a196469ec7df114934ee2e886269a73198c44f4d378cbe23c438987630c4a18a42d185db113e1fc42814d2391b226a637588bc92f31b9431249778ba219543898624891b09a44be807d923626741a2400381be01f44bc80eb00062a34542822908120d9c1ce8cca8007037c0d38117023201f44bc80eb12ee1ee45468a850452008c0108cc915720e741b38365151221e419488a115222354246833b0006264c558891b0f62298c41388c711762af24bbca8d150a08a4011802119922ae41ce836506ce2a2419484091522123419d89951222276c4bb8003156125de6838025003e1f9c63284d309e2145c54c400380b229e4011802100060004538833b1326246c4d489f7077a0bac11d897512ee241448489591266058466b807e92f325e4550807d150a052c06f8cc915721ee41148d2b156232ec54c8d230f9e2ab2691c11314e629ec00e8cbb009e071c68f8a9507460a4418f8d229a571ee468f8a950746229433187c31531331620088b093eb100c0394979954201f454282290232045c0d380df00b229e4001800114e234ac54680f5128625144a48901120a242c4b2895912f2057c11d82ef05d62a244418ab9073a33ec1b389931336246c48b89a914c627d41de83e5152a077421b8cc5157a237445e4d2b954201f454282290232052c06f834319922ae46958d358fda34a2699ca9d1a631964697c8f7114534b626986269a57071c0898a7b14e6007468f8a95074634845588cbb009e0a4418f8d231a532ab44438a889a4f221454e4d2594c227c2691ca7b14e61d9c45288a10f6611ec27f8619038a024a690c025003e2294450865f0cc623cc5548a99157a1704418851b0e7234344ec4d1f83ae2aa468ec65f1a3723d444f4d19897e17fa68bc5d11a2b131436b85fe9a27235c4188895117634465278d0d94ca298a685c71d0c550a8e26d879484c321fc556407d8452045c0d380df04c20a8c3dc807d01d62a343ec8ab91a1a162c1148a8900b229e40118021000229c46858a9102be0ca44ac836506d224141cc8409088224c454a8abd00fe075c1788aa91a22298c48d899306760f8c47a88ac9a23237c45d4d0b951233544c9891b1352341454a81d707ca342c5544d0f91ee2282686ca891a0233fc54a8a9103ae0f9466a8aa91326246c4d48d0b877a2a242088abd11e2227c684c66b1999341e539801d065a0cac00d4cd194f2000c538807f047e24cc22fca4d12ed01f615187b904c208a408b81a700b229e40008a711542117c55c8cd1151a03d44a2894712922a2448289091216)) (q (ReplayFast.packedGroup 6 0x57c550800300b60fcc1b58957198e228a683c303012533ee4f9874b1367244c50e495787e6242e47b886f952a118e1c18a8887e7008400f81231216253202dcab900b2069c0008a71000a0cf407a8945120a25640b0868502be2a8400180df0c5a046c02d8399114601f61cc88fb11e624c428e8a99153a33042778cb10b5e341c397843506c5016e55c8aa1152a2a2467d83e5132a24444df846710de118a002caa10006069c5468005152a01f419f83431b1e332c54a80250046008400f805b0246254448a898313be33943dc8d9304d22a64542851b0746228c32f85c11551016e54a802300422a246af897f1222265419d83b500b60164000815f12ae24044d983f29abf18b4011801f1b422a643278aa910ca228c3dc83a31abd368644f8d938046007c3dc87f11abd34a644f87eb1a51363e47b8cca868329844ca407d8006069c06f8021003e364c03e83411ace048c4a589511236245453189df1b1e2af46658025003e363454c8ce50f72368428b8aa909a61c4c32f86289b43009400f87b91b3f170428d4d8f9b1e332a6cec7090c49363e6c68a991b1e355c32f88dd1551363e012801f1b3a22f455486e50cbe219431487b909a6145a6c6c6631b1d359e6b382611571359e3168d579146227c1d18a89150a08cc55887df1311149631685250c5a17444bb8627155213dc6c6407d9b26000c6ab807d06d60dec1bf8a851572349e45088a30fda19646938aac9aaf364c06f862d0236123455c864b153a359c6ab8abc9acf18b42468ab9111e17446b3448d8046007c451889f07461ee42468a849b2b31ac4be4d938006069c06f8021003e23546ca83411b26048c4a5891b14c623e45548d9f1b3b016453c800114e222f445d86f50dd60bc46bb4d938a3a2a744988a990c5a364c6b9ccc109ee2ac41198a851ae60e8c4524d95800636546ce4d9f91de2af24a9ca2312a5367603e8371151132f645e8a99197a29b203ec021003e048c03e894a9b2b037c08d8d95157a23cc6ab8ab89b2b147454e85d10c5a23546b3451d8c96191c28e4d939572194447c8aa89acf364c31249318c9e194c28ecaa911f62ae2002ca8d1542000c0d3814b01be29ec539805914f200740008a71000a359c28e84090e72104c2058abd1522057c4ac8905126201fc2c5859d119e234438987271552024c327864706022a6454e83e1198213bc63e4d7b996e286228eca8d1542365428e4525953a191c3248aa915321c4c6cc451d8c5a0ddc53d8a731af6147455e8d571aba2ae454e86470c92227c5548a990fca1c4c2928629036a32a44664d45913e1f946c88d45156135ee1bb851d157a357454e86471af535766ab8ab90c5a008c00f8977113e2aa43dc864f15321fc454288e904d20c5c4c18d5d08d5147622b8d9d0a3a2ae26cec62d06ee366c54e86491532237c6c888bd11761b9431484f710622ac26cdccb10dca364446f88bc9b2b2a346ca8aa099e3193c3238cf09b3313dc3144d9790761e726cac37704c22ae446a859d11ea2af45548647153a32c46c9c6e5117a3646534891313420d126c5c4c10bfd35fe4ce8d7d94ca26f26b3caa1000a2a3400180df0686359c6be8d8b1afe2ae269accb1113e1b946b28d349a9b18b46a64d8f9ae6227a6c6c64f153135fe3168d7f157a353644f8d731532193c3248d4c9ae708a465d8d729b17115c28e4d899226294a6becaa1029635f26c3c45305fe0f7a6c2ca5d12ad35f646a8a8d06ee115c539801d0b3a2af41308ab911ea2aa4327864715322a746608cb109de1b940e188bd089e114c5318c7d05fe246c1ef89bd07c6119a6b3cd671afa35fc55e4d8394a6360652a89c09aff08a4316837708ae147455c889f1a6a246c53188df117a22ec372883119622ac454e8cbb0c922a6269ac97d1a691476316811314f6192c3288653153a2aa454c85d10dae17fc30085d11982189428e87150eca063c0f24d7d9aae2ae43168a7b14e6233c468889f0b661c4c3938aa90126193c42b8a991ae72ac43f882331509359e0a582611572167455e88d506ee29cc00e88f51552193c3238a99153a330465884ef0dca22f4531891b137a2a2423383e507c62a4463e83da84c318b432586510ca62a745548a990ba21b5c2ff84c504c1355e32586511a9b2a744bb8aa88b3b23b44758aa90ca22ae2002ca8d06ee000c010801f0246252c48d899d0b3a10241a28409034e254c48b8a59129e244c4e0894d122227c44a5891b14c6052c01280211ace353455e8005157235cc32f865915522a7447085eb08ce1acc1f188ae9a9b253c48989c1129a24444f880250042353455c8d730cbe19645548a9d0bd61acc35a8aa50bb21c743554d4d9aae239c6a68aa89aaf119c434c3e3115916764a9891714b2253c4898a1d1382253448889951296246c531899d034e16744348d57157a35b620b83449aaf052c53d8a73004600846b688cf11a2102c39387251522024c18083dd07c632e2434c8d51aae2af420b88bb08d60ba4434459d834e0d0c2ce4d7b955235e638988d08b3b254c48b8a59129e244c50e89c11296246c531805914f200045388d671ada2af40028ab91ae6197c55488e108d622f445d82e50b3a1bac6bbc07f02c224c46baca5f12b135ce4a889151306227c69acd711a6a2a126b8c7b90046007c6b7c31704d9) (ReplayFast.packedGroup 6 0x12360eb8da688c721e44094459803e00840918951122a260c4a78913143a252c48d8a6311aa2a3422c8a9511e60e6455e88a51aee1bc454888bd0e9222e469584230b8220c46688d931531116600f80210246254448a8983129e244c50e894b1236298c46a8a8d00462a2439c83e5152223ac1948abd0de222f43a488b90812106422c85bb10620d8c6688d6288b717646ce4001954200044858cc707e70dac451400599f617aa000caa1198e0004550805b01be001454a8cf515122a341f98343199a0094011801f0ba234a431388a3113e2a6426983a30f722a14674826887e733d45468d570919001606f805b1542000423080230042007c2e88cb10c4e1b941f9891512a2266409181d7155225dc55e800508b632e21f9c89f0f72174431384d3004a007c4ef851707e5001626988df0009098e24b8502800b227c3dc8025003e34a465e400181be118c000889b1b4e10244758abd0822105c5488d61151900066d382e908c606ac20488d51542037c5398a79003a00045388411082e10645488a8d01ea0ca41b1894706d22a241ce890904522a14499826300fe246c0028a630a3a2ac41288c550c4e1e763d5887c8a3b211445c44639b4e2354550805b01be0094010801f08c6197c32c866315522a7454c81d7024625344a789511222244c48a89f1143a277c2f586b5154a17642e087490a261b94269862a88c70ba4550805b01be118c54e88d510de0094010801f03ae048c4a5894d1236244453189f10bd61ad455285d90c4a1b9445e44639542016c06f8cb10dca2354010801f117a298c48d894b0246075c437405b92b2016a08dc17107c1016e08d805b15710ed648c898682372a8408d862d01be008c01083b5152a118c5448cf5151a14741a18d5f12fa25fc48d8911144e2654672833b07c622244438a9d155a17443ef8d410c4e2ac455e84d30a4b20c43ce451d8c5a037c08d84631ace1232231c62d11aa23ec47989310a3a2aa455e8a99153a33c466084f319622ac426986e5106222e45318a691236244c4be8a2b08c62a346b9879b1b261f1445283a31509118e1cc8d01114a08a46c943b59542046c08c862d01be29e40008a7108c62a341da8cff1552149455e8cdd081206ac20c841101ea2a444a3832912120da4499807f0b16350c53d8a73003a094c1288d348a4b14946a14cdd91be18b4451839d150a18b444f8023003e1ee418b846b19ba09b24c0ca551301350e67f8aa90c5a044c539801d1a522a643248a9d0ba232c431387110a06005c24b86030bfe1b6406b4cff8c5a193c1f9cd2915310ed62318a8d1542046c08c80df000229c41da81ab01ea251c484893307e6102454488d50c5a29e45388419082201fc548858b065233fc1b18229073a2a14131891b14c600144ea4d359a86024a002c6e50dfe001431242638046008400f897d1326098c22c833a876b0fcc69a8a85076a2ac4678886e9a6b18b41ce88a50fe22a64327886e88c72a8431680df08c634d42048343082e2af429288d115621c4c554864f0c8e2a6454e8cc109a6227c6a387f1150934d608d81190c5a037c69a8abd1a9a14946ae8ab1153a191c3248aa91532227c38987f10c522a142698d469a6b237c08d862d01be35146c68d351b0135163168d451b36360654c86491539118e550800301be118c20b83f29a8f008c00f87c5062e099c651879888c7118c1f94cdd9b022602231c8d51512118c437c8f51551118e316864f0c8e2a6454e85d119621b9445e8a67122228144438aad098a17fc35986cd0d222a921dac8d51a8e298c48d8317137a11aa02cc6f5118100162ec8aa48007332c001800512b203ac54680df00b210245448463152a0e646bb8367152223dc1da88a10e720e1c66e8a851236289c6d444638812052c1c1873907c60ed4548832907b5016600280eb151a000c4ac81a701be01641b58da5157a21bc2318a95086e33741b3891b1512289c1c388a11b522a12437c05911e621ba6d2c1a7000600144ac805906d636942318a9519ba246c5138a89070e2a144508d3f0f721fc45588a9909ba36ae41887949b531ee4114824b0fe22ac454c84dd0f3133761b589d915120e1c54288a10f72009400f8d3f0fe233745584da59b4a369e47b8a949b4b118c02c4da390621eec3cb4da189ba182a6bbc42b1ac1349e12587b084c30ca422083da80b3007c01081231296246c531894f1226270402c88ad07c6098202cc8d500b22a5447d88f315522af4664c6f11179016646a846b00b20ba64758abc80b3016453c800114e222f445d87030df60ba46bb49598c5a190431d863f15722aa454c88f51a512516392890590aa2332002ccc90009098639c8a8880fb13dc3d7405b84c22a82002c059034e00045388005067a03d44a2890512b2057c55080031572016c1da8a8900fa1ce41b5838707062a1454a88f71a4d363e45c89579a1a286239cc0230042007c091833b0682253203ec0df000a2ae402d8a89000201640d38a71067a03d44a2890512b2057c1da8aa10046008400f862d02360cec4ca891112fe01f4451839d07322a1454a8739157a1494558859d8f8a35ba03ec00100b2069c5388005067a03d44a2890512b2016c06f8ab902c21a14550807d152a1ce41f9c59d1579016e55c8059034e00045388005067a03d44a2890512b2))) (q (q (ReplayFast.packedGroup 6 0x1d126dcc36b074a36e41a34e338fbe38c63b387889c5f23cc05180a1086e0e642454e2d92622862715c2330691245648a8ddd010a020436686d70e55298e5318e2994ca28f26ecc8611021245648a8dd89c4f0e7c0a34dd99bba021404086cd0dae1cba4cec8290f29246e47185c10c9a1d0248ac7131bba2cc42e886e50d6638845a088eb0cb2228c44f8e1d0f720dac47587df0fd61fb459c8b21161a17045888915163a0e641d28b15161208cc3278043133a246c4a5897d13b209a428c833909a6047c06f8626922b17041b588eb11d20c5c6ec8a3d1486246c48a8a1f0e82193c584839f162a08cc4ce4dd991d621d441388291bb22cf24cec99d144e0d143cb8e258812209c4674e23968238864418b109c3f04046684e1d966a386e4438b109c33294c43e4e17945a24544d183449c2b202c1f049139456244c53488b89c27020c03180190eea206443e83290571384619582b89c1f13dc3f286630a79383633188a49c17191c704c1d70e89381e5868e0584661e5a701c6431c0317043a04dff91be105c6c889589bfb29a44d0ca55134137ee5348df994aa28aa6fbc83110562ce459e8df58ede20426f9c101028d37c60318a7f03f608826f7c9ff1bdb288c4d24a53802a005c3bc49b39366294a6f5c213067537a618b826a9bcf134c29b4de591122c926f1c3991639378605e81749bbf03ac3074ddd964a376e4448b109bb302140418063119e233445688ab1bb20f1c15c8205040e35cc4084dd9810a019440a88130d36129c2b04dd7904e1e526eac39d1aad374e41588b8930723844c14dd18d9a1aa26e7c3cd02e537361ce83649b970f8c4584dc984a21eda6e3c2510f65371636388ae9b87075c02d4dc18ac61ac24d4c4111351271e5378467123324644e34dbf89ba36f641d87949b771bc445c4db981d62c226dbc83b0f2d12be25784d50a2d36d60758db388160d1a6d8c6b3095618126d7c2330f3131b663683469b5b2674532894a9b5323ac4554da78d9a22aa064c1d101920472481ca5f120536960ea8c7998f201fa6cfc0eb069136760018510931720ec4c54d9b839e10542354d9383ae1d226c6c3e508cd360611487969247248c02f49018dca1bac3548b2c91ff240447f4d7390fa12946a2869f115535c614d829f0d221a3c0aa815d0a8e150c6374d6791be104445f49e594ba27926b1c4990afe133a6b0c5d30d55357e45684e713e9357605b810a9aaf092c14849f5880a27d26a6c24f0f61351e6a386db1155351e45588ad0dba27d26a2ccb30ac1350e2c384c89a77161c2674d359a562db43e88be49a571f6c3e78b769a5334a45668b6d01261f0c42a8b789a531f6c57080930f8a21545f34d1f97da1f546144d0991ba2d12680c7b9005600b454d87cb0faa2acc5578cff8ece1e2a67dc405115d33c645588ad080631fa677c3870086048a674cc0b0cb22ff263fc6d318fd339621b88d099bb13d43d74cd590ee180a668c65b1a75333610d8ccb8eda1e22663c8770f11330e121836493bf29144ef4cbd8ece1e1a65cc25106c9315625f878694f313143034a7184520d1250bc421199127c616f80729317105c45d47ab8ede1eba230cab90f56262c1b580011502118445149e184520d924ccc91b13ee182a4c5c7ab1572262c5448887155a1fb447b8a8507022a524c5c36b00022a0445284618ce611823d5cab900022a0454487ab1112221c54e8aad0ce6262c451499599461e5a4c5c001150219cc06f839f074a0e9c5468a95150a2654550889f0f721fac3ef8d7115322ac44be84dd131526562e8889f0c4e1ee43ef8d7109a62ac44be898b8466261e48d8a270f311eae55c8a8900022a0446a8889110e2a74556867311d623d447b8abd15522a543d58aa10de2261c45287eb0fda1f7c54c8a85156218dc26e859d0c1624c44be498791aa008c00f839f074e22645468a8513060c5c531891b12fa09b42ce87db1562334c54c47ab952a0004540867301be29ec539801d19621eac45287eb0fda01440a38145031e06dc0f447ab81be32c437280011502008c00f839f074e2a345428959062e298c48d897d04da16743ed87aa93071bc44acc417117925363788cc9128f337c305493994aa27ea498ca6513ed1676011801f0b39245e0e38146922308a43cd490f8f82242e26e879492131da443e40018002332a437c7690f111eae6778ab0891b009400f87d71b3d116650b82e980fe243c49c400180020dac4858a89070e2a1468f88a080b717043a44003944e29944ec400180b6037c00080eb151a000c07482e908b2123454a8a890f56342455447ab873222843dc8d771522009400f8889153a19bc54c85c10a36276c488899519a9123624681d7155219ac230448d804a008400f81231296253448d8911140627c4544873907c622bc35985eb153a19ac3668aa9154a1b9c3484459951a116424681d71552071c01280230042007c451889f1a520e743dc8a99150a0c5c136897f130a244448b89f113c2146c2db87650d661b5c6614459951a1164246ccf51529116600f80210246254448a89df13062a3401280231146227c694839d0f722a64542898b0a2e09a4136830d09ba3342174c86f151a116444d848d1b4e007c01081231296246c53182e906c62a24194873907ca2a42174c8d508123324174445988b2) (ReplayFast.packedGroup 6 0x133e01684ce899700b426544d1805a1342112c02b0449088e0158222844300ac1104edb81423b6a77fc0291dfd3a4e2bf8e929ac700b46b14f358fda2292799c2d506453cc61948eca9e5f075c1c184669e5b15743544f2b89fe1eda794c55d10213c9e2ae876f109a2042792c76f0f6d3c8e1b88c889e43125c3d94f1f92ae1d2278ec22909a61eca4cbca55132d3c6e10f8788946729845194489830e122278cc8111e2f15fc3c34f15837a0f6a789c2af07b124be497807e9e2316dc3a44f0f8a32146c24884b49e1b0bcc17883449e171bdc45e492b80be28544954f098df6182a783c78709561442780c7491487290c5228a1e9df303ac1b883491bde184a768cef907463b42481c903000d249618c805f124a263a231c46307b13be677c8f011c523b42782c7f11e0719ec4534f019d422e2277fc0af0312036a77ec1f904493bee35988b09df323dc7684ef789a614f277ac20103fe0f62779c7b30a3e1e1a778c4d30f5d3bbe025867b028d3bb635987449dd703ac5a94ee999be377a773c67b11493b9611b87969dc720ec45c4ee1861608a41484e75866239d276fc71d11a53b762ec887c9db706c40c381e69db3206c5fc4ed19da22fea714c7ed1141289e7148a269daf1fc47064a2b94d220c43dd8a2a9dab1fc44524ed38ab612a2768c88317113b3e26187869d9b01fc497891c9c3302f470c4ecb84960d82515ca5514561e5a764c421077d3b1e63188bb1d8b10445ce4e1184a20da26bec0eb1c223b0a227c1bf038632c2226c44f011a11324fbc37703ae377c2338d7d13ed371e3b98dc69d8703ac31f86109d8328b445d4ebf9456295475eca6911753786194887d07b20f7c21f8de09d771b8436f80728dbb1b6c36e807284fb09fc13e853e9d73120423a83609d6f01bc03884069d6b070c2284eb3886a03f41b14eb1805a1e2a757c3751d5b102c1a24eab84361e22754c88517113a9e51787949c2f08cc70b87949a0f00f46834ea58886233a751c029005a180a750c889110e2fd274fc5d10cb2180274ec4490e4e234274dcb0101253a660df862a9d2f005c74ac0191cdd129635586ad094a158a497ca5d125d3a4e24c85629d2330543378be09d1f00a401686049d1b11041b44e8b91d62332744c2b7102d31f63378c7c93e729544f94e878abe2042742c84b11993a0e194887c929f29544a74a2d945a29aa740c5ed0d9a37724eeca5513b9390632b8e409cff20ec70249a79392269a73ec017016a370273dc80f07c139e605d81729cef0e842434e75816a0f6a739cc9313f939c62518e6f866621f2736ce63138517b62f68e1c9cd71eec6d58dfb1179380631b8e009bef209c6fb4e699b122252703c8271021378e20483609ae71f7c3d84d098ca6225263ec7eb18f91e063c0887c99d707ec3c645ed8bda388a63ec0a5013e33aa4fdc4d30c1517b663e85ed165a245405280a11ae62cf44fd87b90fd61f7c3f68b2116722c344148e5f1662170473488a3119a1fac59085c10fda2c343ef8b390f722d1468486eb117229a45358a55148a28ac5218e0710ea2c5418b8de29cd3235447588f7168a2c7437588b9062e399e5358e6590ea398e5228a429cbf23d43b149fb98fa35cc59e85ed165a2454031806114fe019435988a5113e235447588f5168a2cc437186eb13f617c472f87670f621e2443e826f0402088272fc4c5158a021459c82630c46374c72f8b2893f7227c47a8b3111d6029404f8a7f158a02143c3853f10ee1d9c3b5876d1642180c281801b0c4603445948b090c6e27ea730c7c31215381e3dc87ed1c0d397e53484ab098a295459089dd1cbb1f0c72dc6371cb3137472ac5c10a2135ce0318a7f010a01943b488110ac2006424c8c8098fb17b448a808300c6018453f8ac5010a019472b8e21168239646b988610fbe1e1c3c4889f1caa23d437184bf0be2158443e881718fa0ae26b9c06300c2021447588ad114623442378407078e0f146b988169cb3020c042885f10ba23ac6734e57810602143b4876710b939560428065003207e42b088169c8b17443114743882222ea2f6c743168217b43358ddc9c6f20c426e8e2f928e22e2709c0eb06ee377c20b8e119bde0d1a58cc0150032178a3a1c7430bd928863f18786926724cc03f474391021b5c59245ed965a018403286e31c8a2cc42f6862d122a1acc5848e21168219bc32c8b2116521b9c3a189fb968a1b9c041806314fe2b1468485c10e82287450d8a2114aa298451189fb140a29b46ef860b0d1e22e46e98b1509ba15044138b3d16721dbc709887d103231f470847438cb22ca43378b210c5a23ac46688d1104e39543a18b19167237b626e8db98c1627f4516ca45145a1e5258cc8eb11421f7c70e474388121964594862d0e862c747178b151bbe27fc6f68db88e870dac3378b210b82102432c8b290c5a075c47487431c6e288458a8a230882271458c8d8d1621395632c8b290cde2c8431687b90f861f6c4508b39161a34fc1ce8b1d162a23a471b4e538fba2252728c7691021393e4ab87449c9b108445e8dfd068d392e50e874a9c93075c4738745136726cc44a4e4791de3392722c6731c45390e5118a209c8317446304e3f802e05c46e04e3d90f6157c35883d718e138ee3c387a5095138e643c88109c6f19cc3358b09166238d60eb8ddf1c5a)) (q (ReplayFast.packedGroup 6 0x207c63b4fbd861e21d27ddc425084631e27dcc87906c53ede3398fb5873e228a7d9c15d18dd3e8e3398fa29f63170428c4faf8fca227a7d6c09d01321d227d5c9f511593ea660c8c030dce303a596cb2d0026003c00889e69f4f0c5c5624fa5800e27427d1c3a511453e860d080a902f6057a7cfc39f11413e762b8854a9f3732cc254858711553e6635988aa9f2f076448689689f2b00dc2c984b51f27001c4eb4f91971a1b9c5c54d759aea31627c7cc591362152a7c6cf8d071e0e145b24f8d96d60e245c2437d9f1a0df41c48b809f1b2d941b98b669f133e247c58c0d0df630027c5c6eb0de22ffa7c4cc2118161b9c60b4f87855220527c2c7250e4e004a7c1c5a50b5e14f27c0cf6d0946189a7bfc7d116d53df62df85bb18f13dee07586129ef33de45b3839316953de61bf837d168d3dde0de81749eeb0c0418282089ee7093c3db4f71856e204a7b7c5ab10213db601f803b0c4d3dae2d285cc9ed3075c3a34f678b5e14227aecec51eb93d96208842117393b1645e8f591d893d8e7ac8dd317593d860de81729ebf021404087309ebb2ecc4ac8b9a9eb702343974eb180563ac27acc42111793d5e2e080430a3136be5bf8c2f1b5e2ec27aac7290b661cbc04681c110c21e943134f538b662184396c08d0e611ca6396808f0e513d4604580870e613d3e2ea877510f93d360e0810c9e9737bc1a44efd9dfa3d2c326865316b13d2e5f1865116a13bf660f8b610c9e2faa6d5cefd1b553d260e081109e8f1dc43d74ca7994e3072028c09f00a13d167a18b6706ee2d1a7a1c38d06ea2d2a7a0c7691d0d3cfe004800b06653cf65ab80eb17493bf677e8c010c822d6279dc019040a158440c4f398c06065c2ff4f33820e0d8a77ec6390ca22d526d5cc1f181218ec5b04d6b971e2e2c31c8b969a8f0ccc01d803d06cd344e0378172960b00fc01e87b696031e34564c1f915912bf65a4839f17012be63dd8b7895eb2ea41cf8b5a95e31a6c4084aed8ba6157c2ab869b099617fa574c66f15cb1f944524ae188160dd42324add973e0cac1968a0a95b3157c2544ad58cde2b463f588a4959b075c1c6846c95930b5c1104ac588160dd41198345158735fc2324aa786ea08cc13580470c76377a53bc8f91a8d29ce3e08d1294cb1eec6d5401b9546006a52aca9f14a9293654b8a4c94972a3c5254a459556291251ccabb1471288e55f8a22942b2adc50a4a0b9536282a502ca8b1409280e5418a0293ff2acc4ff49ef955e27ba4f6ca8713d927ae54989ea93cf2a9c4f34a61885635aa049ca7f0125273e53f89ce939729f44e54039804e00e2017ca75005d26ee00e89ba94bf00ac77e4a5d85ea3cca028c02700a10136013804c809f009c0274047812e011a022c0970089012604b8048808f00c4023404580620112024c0310091024e53b80928027004c04940118022024a007c00f0125006e574801a94ab2b9400d4a4d95ba006a525cad500352916578801a94732c0400d4a23960a006a50acafd0035282e570801a940b2b4400d4a039592006a4ffcaf9003527be57a801a93db2b3400d49eb95b2006a4f3caed0035273e562801a93972b0c00d40898112006a043c087003500fe01f801a807b00f400d40398072006a017c02f003526ee539801a8117022c00d403b8076006a02fc9bb00bd001e4dd800680ff285403f4929947224a2486ca391219272651c89ce920f2934483496f949a25ba4a0ca4d1281248652689209363297c4f3497394ba25ca4a1ca5d1285125652a849481572954055418594c206124d5ca61140925ae53089aa925b2994496496394ca280a0d7c9c9035d24d64e4893492c327244d849559392255249eca231279257e5118a0a927f288c4ff459f948a167a0faca4503e9222e525888a8b3f27b42cf493d93de167a49dc9eb0b3d12564e5849483eb25ac0fa41af92c606ba49bc961035d06164af8184815724f40554935927e02aa496c93b015501fe49b807e925324d403f405f925a017a493c92700bd2436494805e800f24340034907920e001a78cc4c50f1d32b63bb8cac9c771dc471d4c998066326262ec03518b9386605d8e189cfb178473e4e3f8bc238fa622c88d18893c163b48f1881930e0c064498b91b6262a487c829121d3bbe1d38f049a6f1fb469b4e1186563842759c3a71ddd32be1cb8eb2891b193424644eb807e32ba0ecc09903b1076e04c81da819f0084067431981360c6210bc023042d0856011821481eb00cc07a40f3806603ca11ec035047908ee01a823a847f00d411f44e9806e13aa25ac03709d1009601284b499571dcc6554047803e011a022c01f0089012600f80489e6f1fac7064efd85ae3bf2799c0a31e65098e01f82629a8700b46a14d3b805a34ea6aec03b1ab9173605285cc8a1300fc2844501807e1402282c03f0a09141e01f85068a0700fc28144cd805a1332028c03900a1173e05285ce8b9702942e545c9814a172206bc02901ad036601480d881b700a406d432581460c92193c0a3064d079605081e483d702840f5404d807201320f6c0a103d9013e01c804e83cf02840f34ca9807e32a2085c03b0215043601d810c821f00ec0874255807a0952088c03b0221132601684c881bb00a406e432381460c8a113c02b044d07a605081e884b300f412c425b807a096a12bc03d04ad) (ReplayFast.packedGroup 6 0x10c76189fd140235444aa89a704d6048422e834aa34712842d18508a343138c2728c5aa33f22245fe49f1915a22ac3c4819913e13fc61ff8ff0a33b10241ed519b910e222461484c517f9466624b8508a32f0f6c16c83e0a32b0c5c3ec8874a3270d1c8c18415125d46462e991550d86425c3558aed0d5d463e0db81e4a31b11041ec518b966200440078a44a3131c9442a88d2a30f06e408551858ee21dcc50a5183868e0bbc1a4518189aa18428bfc24b073a0a3a6a9c6010c0606646a9517d8fde45ee025853aa2f31e142c45177898243f28bac011002600ea8b9c4c520d2181c43d8139024e0d8a8b8c6270b5e098a8b7c6530c7e30228b6c5b104c545ae3358cf4a2d3027404b851b163d1b6e36b86db0d8e17b454f89f51795459e05680d69c5f20dc26c8e2ea2cb23ec7d1516392aa28028b0c8fb19e9457e0ae8155019d45762089128a2b73a7c30186d522b314848abc497099545562e986c30c01454e40d8c068e0f242c54d445988b21c1a8a8c49f0b521402897c381225d453e6fc890aa29b22e46e988311855452e47d91498cea41028a3c81b16f54516018803515e6084c1345143813a026c43a44238846450641c88baa27f412c1098b32a27b1b1c455513b94ee44e63b49130a26f00a40168a9f0dae181a89ac6d7226717443005131805600b43c64fc38ece3f0a847c767211d44be2089129225b3f4445e512b87120e045ec512987ca3fe268bc65d1a2d449e2e89068a24b19a436185d320d113a632784e8a1330cac84c51238ed2312a890c6b31b95447e1c681d708d544762108a72a23708b43cb51198ede1f8485f8812a22f126488ac57f0995444e4118c76a223425c302507f882241fa669c7e119a5335633787eb098a33543c5510f89ba1442886c921124d442e236910992322892883c5c109ba182c872d0e50a2144160a586b0a20713543055101898a43f287fc81b186543f62e886570bfd43ee3b387f8a1f31b3445850f78cb6180287ac2e704d543ce2e986cd0c0124a62e986cd20d1076e49481daa1e319ec56850ef8afe1aba876c7890f1a1fac264506ba0d62fc2516c5d10ba63e2228ec84509b628b428e50eb898a180a874c9390c293df604e8f7ca1cf184c872c93113b1438e0a28147031e07a2870c7e500f92b9633d8ae49c4f04043338e26a1bf0cb41958a4c98c3198c63050dd81be245a86dc9631431436620890d787ca3f3286ac82710561ec43b78bd6a1a727ec3d950d1882222f2867c1cd18f143362d185caa19717048174f619ec21aba864c66f20d1431e74f90c5a12e358284ed09d0d51430e3c690c19592205a85fcac90f1142f62f090bb865a21f285cca351049109621283bea16f134c70f50a78d72429a85ac81b186142ce20890b187ca3cba857c5af0e5d42b631b85c11c0206043a450ab865642a63bb887ca14f055434850a58d2215bc34b50a393561a5a850c0430a2d427e84b86aea13b06f4357496983b224a649489688aeb1d242ba8744a137094c3db5099849a0d8284bc189015e035a84ac1890c09424e1df909192d626fa274c0430a3213a428d4fb1806e00c47d88adea11f1f8403e5019a0323162846d0870779422e12f879aa113011428c5087852a204a842c8391f79420e2dc84d90a31420633890688fa71ee43e987c90fba2e445c98cd3170d41fe0eb846696232c4400780130022281283ec5d10c0541ee0d581a3024141e600889eca0ef277c2885075802228e2839c96b077d41be32d906ea0e316e43a4506f82020d8c668836706560cb42ff8497007941b632c867316a90006010801f0002047a835cba116a641945f75069898a17fa637c20d18dd419e054860ea0cb17643339004a0c71c0c4a3851ca0c320c45c9505f90562e5282ec0cb0245416e378860ea0b320ac60e40f5815203d282bc2331b23364445d505583fe0ae24bcc99f14ce0d1c45e80df12f1414e33d9040a0a32f6c2058bb0a09f199c7da504d8cca13dc313504b812e026c13650498cc63eba823c83117a941164158c24a08720ac5eb50418fd6227a80fc3a5203d40fe74088aaa07b19ec7d7503b8cc614fa81cc777055a204a81bc3e5039e119a81ac013001e00f2819cac9102540c63b4878ca05f010c28d502d80be284c360502b8b563a4a814d021077d409e16f8220a04b1f7c3c350239056318a810c96114dd407e33388a2a03b20c460d501b8956313a80cc6bf0d7a31da80bc83118c540563ef8cfe9ffb1af47fe501397a61f7c5ea50118b82193c3a0500f8dca037c65844e9892213a2806c659113d402e59b8af718f140260eb8120a00f174432d900582021892801c231045a316a800c65b0bfd3ffe35b8ffd8b7a1d02783c9df1e0d3fee25587869ff30c5c2324ff7836e1cba7fac10106c53fce18b8acc9fd73fac7f8cebb11553fbe2e08bc907322e7a7f6c5c117d13fae3b488ad05be0b643c68813102e12fc2d68d449fd3390c3a04fe7935a281c6b883bc9fcb12ac1058cfe9fc71da445588ad0f0e161c7f0c1990dc53f7e12a8fdd83ee1e227edc60b1fb338b47004fd79fae2fcc3188be29faf18bc31b8bdc9fab337c45c4fd399923cbc7e8c91914dd3f3e2108c869f9b0c5c1c084649f970e944534fc988420d1a7e3ca6711713f162d885009f871f843c34fc18baa12fc2544fbf98b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1812543c6eb117a1a44204814b07b526d648689b48127003400580090126472253ec009001a002c52a866d226d024e004800b001a024c55f8a8f140a29f45558a8706e22a4c8e3c01b111229548dac6591d4717447514a878012002c0068a0511ee2a0c5438c978ce63402549ca9308421bc48da4a878052009c00483a5203e05240a281df022129f60058009001a281436dc889001a002c0048a550cd644da23cc2291e9511c64d38348812711c447788cf238e00242388a7d1e922a3c04991e11576002c0068a0506e22a0c36d88ef192e2a1c69f836b004e00ac21c825b08f20a22049ca8f08e2471c53e80091e92003400580932393477c51c409394fa2a8c47786e500ce01ac4678409087210ec04987210e2e2aac8da8a831f461b6c3718473115d46d631d91b494fb23bc53e51c788e200340058009140a3a2c866513181e2183a238c47115151c1e635834888e32a3c006800b001211c438390cc95671374761470788760034005800911e6234437287190e4e07040db8aab15461b6c501863b1bbe27f45008c93134e03ac4798827004e00340058009005628141b8834904522acc5438d3f07460a3c4ff87b90fe21c1a559c02d005608cc559884b156e472467f91c68db700a401383a5027d11c6238809108724774477913110ee234400680090016115c8ef8abb115a22ac502888914aa1b6c7518da70cb21caa8efc00d001600248e651dd88e2214c8ee4471951e002c04985b310aa096c8ef800d001600244ff882711de11c28f0c3731515325e1b78a8a88e300b4013800d00160024015878f0f7222b44688a05081211c4237828913da08cc1b78c96a3bf024c42891dda38e2ada81bc40f206d016641b8058a3b71b9c70051d988d605fc23251d791da23328eacdcb08c9474e1e582b89c5f1c0c71751d18e1a23428e7c6e7235547364418a04a397220451c51c59496104419489eaa3870ad4409401d801a002c004801d147221e4016802b10fe470a8dbc1c3037a0f728d8d1af236207a2866c8831471007600e8a8a9f1f0a844e24e8f8cce2abe1d388a294ff0c5c1324a7d919e1c9c39284390125007600e91b71a0112be18b8ae0803b007447a84af115529d626e899c922318d470944af803a1b5c488401d90f621e401680290056007430190cd153d01a60a48145036607a200ec879003a01a454f43599b4238b4701401d8c5a471400e8abf15462aac004800b001a29fc74786b30d9a19bc33989e71536280c1ac84af13fe13746d089f913fa24e44d58c9314d21a3c2a08a7d14ea23544504a7590f2003400580090f7236e46de882714e929f643c800d0016002445c8827107629d64088a14895f29fc53e8a75001a002c00491cb0f721f7c3f38aaf13da23742e08e011c5e010c50e8a1b1432277449c89ab1a1a40bc257860f0d1e332445c8dd3096203a41798f8ea39729fc43c88a10f5e235441388b91d63255c70043598012003400588790a0214142d485b1140a38e455b91c91d620d628e4c7df238f206c55751c58012002c006887b10f22444751889d1d6246fe55791ad910e2812866c78d23593cfe29d90cd0a7d244654f887900d347148d6401d8012002c0068a051a0224441b58aa3003a0ca45478e8f0012002c006806911d62aac53f887b10f23a8c33786730c5a227454d8a031d6203ac6ef8aaf1402269c1a483470452102446788270b6614043d991c713fd2446551801d06522a3c004800b001a28144758aab14fe228445187b90c5a24444ff91bf0cde19cc54d8a0309ba36841b880eb1402269c1a38409119e209c6dc4d0191122a7a488c0090016003447588a1140a1f7c1acc887155d00765518e8f001a01a4475887b00ce01ac00e88cf0b660d6442b80930e4607043718ea30cde140479f891111421e9c1b3491190f20d3c44e87b286b30024005800d11d60074467882715463a3c0348aab14fe21ec033806b13fe0d6439181c10dc63a8c3378f3f0c5a2a6c6d089fd1926137468088a106ce1ee44884d0195361374316800d001600241ce89ed1a0236e21accaa3001a00240058e8f00d223ac00e88cf0b661cac36691bd153d00765518e8f0012002c0068069155629fc46581c323920d644ff801d0126111c79f401d952e232c2048a930d6621ec43c8a7d14ea019c006800b003a01ac00487211ede279c3718ab71d4619bc502862d15360f946d089391fcd0d660e18879239602442d7844b06b21eda8e5c879001a024c18187b10f6e30de3f2850080d323ac74588d1060e30dc03488550126112479f4069986e23ac46891c9152e2aac53f86b310f6019c006800b00d600244ff80690dc63a8c337862d1536368449c8a1d235530de47588d1078a22b253fc87b001a002c00486e50de21b9c55f89e711d63a2c468830700d211141e991cb012501a674588eb11a20c1c43d8a7f00d2019c0358f3f0892024c61b91cb8b5a1ac28e4c431086e3cfa8e3c7bd1bd94716006806b005643b28e1c78d155d470643d81e9036246bc3554e8f90f63a3c8dfca9f001a002c00491bd911228128ddc8f7115546e62d586aea36f21ec32c8ea2a36b03ac1a389a5127e377a8d9d10908cd46c60da88d0a35f06dc0f451ad910a2aba8d5c8e91c0144ce32a9132a35318448d3ce730f31000e0018518a34b08cc07584dd0f96) (ReplayFast.packedGroup 6 0x21a01dc0090075351e0048d4681170024045403d801200f27b6c0091ed900fe004803e960b00245824f8180123e0275dc0091d751b7600486dc99e3002467849f5801227d263fc00918fd32060048c8080e70024039491590f61abc48a86b0a3fb06640c683dca3d320a46f651c59b3a26727d5c6fb1171279e33880d6917f009c45f86d7148a1b7c4e78fab149a327c47489e70035327e004887b23f9279e00488bf0dc2021c36b89cf0dbe3eac0f48a4d148a022c2e586cd13ce1acc01d803f00721b9c64f8a0b238e19bc29e87f113da0c5c0a08a0303ae18ec1c68745144a2464236911f07c6471445688eb14453eae00488f71f55327e00488bf0d9a279c36b8a450dce1acc43c803d007e273c31b85c11c02287450f89391cc636844ff87b30f6e1ee43f3882710ea27b418b8a4d11ee357a45fc00910f621e401d803f115622c446a91e9149a327c4f3802711d623d45119203148a45ac8e2862b0dd622fc00d8a6914da24e4721920b141618dc904860aa41721ec86491ada35a27ba904c00911aa21e401e803b007e00e426e85c113fe1d243d981c703ae225c44c81471405481e2bf8560a3a70b648e9520585ba0c8a64fc8ab193e23d40134c9f8012021c4588c9f115647a490188eb004d480e004887b010e022c47e873123fb19647b651e9801211d424083fd1a8d327e43d86ab193e477e0c58172a38b105c8e251c7832e1b8c2fe85f90a6d470e16b82b8a2d700248b551bf910a27ba8dac88114a945fe3b7884b0f6d45ae4138831160a27fa53bc00914ed44e63788740a25318442cc860ea19b0e541b3501581d604727a4c675113d3a8e33a8fae9cbf23ec8b54cef8ede213c8e14c979096233a55fc1b902192aee37d8dd2956f1374108c6e70c150076281862a801b03a437e860e80170c4c108826480130024006800b003a46fa555c10906d12a8e171825693c3037c4f04a9f8df6183a54dc1d702392a5e33588f111451b6e37d88bc89171b9c30741e791e62282035c7e722fd019e35485b3102100b617c832280570e5c0808d76803b00340058009003a009e8e68a38803b00ac013800d00160024502801d073200b200ec00d001600240359139140a00ac00e802d952e23a4245401d804e235400e86db1556237455f8e47086e233c1b083050b662172015c02d00561e3c8ef8abb00d644e455b800d0012002c4ff8829140a009c3dc87ed0fd627b454d806707322a5c18b81e710ea1704245c6db1555019e00591df157601ac03387ed03661fac54d800d001227b43dc9139156e27fc4148027003a0d940df8a9f1556170424588f7152e0c5c0f388748917037c451862d0916199c55184dd133a39cc308448b837e003400580090916281254fc8f51146197c33c810c83cf002c004800d23be2aec502838100d6019c2049139156e27fc4148027147a29246868919225227ac22088bb157d06ce181825680d700b4015901480cf00b4015878f22722adc0068009001627fc03391df15762814013801d00d61ee43f687eb13da2a6c0f3825706c20da444e839f1406010c54f808f038204240d985c91cbe2a8c555863b09ba1704001899c953f002424541e7952e002c004800d140a2a6c3dc8027003a02340f3836106d20e7c245d1e90219079e0058009001a28141c08317004e08a4182848b03ce0e7c501804304d625f465b8db7119e2afa0f3c027003a079c1b1448b905223d44758aab157e17046db8a2710e9079e06f88a30c5a079c55184dd2351079e316800b001200345028381004e413c8da865f14062a7c5558043019a075c135812d99de254c4c24067804e477c55d801d00ce002c004839911ee0d841b18e29114622843ef8257011a0bdc245812d021a197c0f342ef85de0b942324a8f98d6321a545cdef0c212a0e06f8229069529f6438846c812718d46ef40279516024c54b8a8f14fa2aac7a48abf11c2105c5418c971d4629bc48c80269d472a3c7518aa301262a5c7a48abf14fa260c5554c979d462a8c53e8aab1e922afc0498a9723fa2a3a541c00d0016002486691c7192e2a0a8fec9a114d2260a8d8c3170053170443a4027951e29f48e38a8301262a5c1b680670052009c1a380df23620502164c2c908c946c60e381e9036a06c48fe4f49a38e2a0c006800b0012222452a8f490ce643327a4c009001a002c8668ea314fa471c541809300ce00a4013800911d646c40a081111e9206fc468520191d622b28fec093152e2a3c1b6801d001a002c00484671b1a0f8c8fe507d8cb641f2751d1c715060034005800911123a8c52a51ff856a0f82886d10d00893a8e32d8ea292df25bc10a51fd87b627aa8fdc30708a547e615a844307c147de47a913ca3eb0db420a80f1068d31be1078c6ea3e7360c2334d018e0613643054a7d94fa34028f8c1c7028136361b6840b1b1947be41588ba94fb471c54185e514f947b637288cca3d71f9c45251c7801a002c00491c7219947263779070a38f003400580092392471a8f4d1b51a0147260498a970db62aac0eb8a8f001a002c004863b01d6222452a91c913ce1b9c709860f157e24e44758a1d115623a477651e79146227c3f683a88127024c8ef8d4f1575479608f8dad0691478e26e8ef8a3c309543db51dd908224ba213c42701ce0d1a8e4c02d005244de3668a938ba6)) (q (ReplayFast.packedGroup 6 0x28443e81fb080e0cc44e740a18ba20282584c0650ec22d142f68b310b82027c2558b390f8620c458485d116522c7631b8b2496131d845a28b3910621f0c042850b013e098c2f68ddd1c362cd40328ddb115623f445884bf166217042558b09164a2ca432c8b1d1d3d2c9626e8511247e276258ec09500c60184313887d015a49cc2034b099c362cd404f84bf1bba17b4598809500c60184316864f0c022c2406889cf080e2456197887c80cb027c032850b0992126424d80170bda2cc459286430ec22d146ee8b1d11d2170404a8083010202146fb8df1165a388c43e808100c2373c48a4e239d0222c26f8c6eb0d6a363c3a047619c421d845a04da5839e3692487c7d7121e13746ce4ddd9c463a048dd4dd78bde21f259ec5d110f92c36021838d04d9028604a80850bae175428089cf03ee1eca04fc09f1c362cd404a8786813f38845a08ddd1652386c59a80950f1a1ee470d8b350fda1f7c59c84dd012a2b2404f8cb714ea2cf46eb8812813f17b459886371c362cd43ef8b3909ba1ee43f68b0d010a020c0408df11d024a8c0318221002a2b242e080950142027c03089d90a32010c584908b145e24fc30586110dce037c596887d0ba6036c09f889d0281422e2f68b310c6e13742e089d90a3228f404a8a75167a204c413908b10e94aee3788dd2a5730ca42208360a56f18dc6d052b5802a035a6eece811c422d0491a8ddca567222458852b18dea20dc92352af89de14da956ce9f015a32c2955c41724350b2e16782cb04c94aa61008254936b23cc7d143f5936a0fd2953cecd00894a9633886009a1717646854a3b84860d82424ca3b10914a8e46a88aaa54320dc43a529f8c0e18042ea84ca9b2b0d246ca8268a53b005c06b529b9bf623023bec7d500860e340eb83170b821d2450e898113ba09b43be902ea53325d411f5297859a0b4c23652958af615dc3a550718dea41c2949c6eb11714a462ec8e82a0b718bc82d528f904224bc8ec8c84a51b0dd43df82330f2e4a2e51889a71ad94a26149829103ee0892943c8e10dd62562942c49f0a054a0e2ee887ca50328643a4527fa29e29a293ec6fb1b4149ee43088129fe30c447f852798fbe22824ccc4dd1332276293bc45303fe0f8293ac5df10f91c1607487050c1d322e2f08c8a9adf1f6c021838d1add49ce19789cea4e320ac3a145ed8bda23d4711526f8abe1aa2628c7e318a149b618b846ca4d7126c43e45ed8bda22aa932c4171911431686286048bdb1b1c2f64a7d94fa1d2292ec4a30a05494605a86aaa07f128c2844f5f859a119272bc86723a93876114828c812b02547114ddb8d9a17b239fd195062e1cfc2364ac182e20f7a53dc605015e1aaa480c879072a0d8a052c0d10d01028e31e8dec812b3a046ed80951642198c33a80a31b523d7a051c9011c362cd43b38b390ed22cf404a8b210fd6029404f876b010a376c33185090a7220a472b87831d0219d4598867b161240fc0518e8b115622c45a2889b11ee0f8c45c8293163a29bc58689191fe524066ed8095164219d45988663165201940428e1b166a1da43b585631d0221dc04180810dca1b9c9324095812a2d143b0ce811b5102563b08b310b82386c59a876716721da459e88290f860194042876b0ac6376c3168e81207e2b0404a8a7b120222e428e8a6914d629b46fc8e631c8629d46db881d10ea1d043a48b29103e0b940c08667115623dc63b8b09163a072c62c47619c362cd43b38b390ed22cf441487c300ca02143b585631bb618b474088770106020432f8b290ec213746dc875311e21aa492e8b448ec318b474080a50142197c3b08b290dca37b26edce1d10ee3a046ed8b250bfe127430080a50142020c040808500ca1d9c3b4876d21922ce42818b3d0ac6273c59087c3105202bc06880ad0d5e2c243138b2d165248e437286e724a149a60eb8e4ea4cf1274267490190ee2402932c6a91659498e0b886aea4c31274265503f91aa40fa92fc7c32471497637d8b2ca4b73bd412a5259817202dc43e525791062c4292ac9311a01494e0a48147015a0442928c75d1661493e4988da0a49b14f48cc853ea49712f440885b1095149261ce88a0a48f235c45c511598ae4452922cb9b178e39fc5e141b386ca06cc1b140d9832e350c00b80d895c3102c5709243a1220ef251dc2e9147549061978331149545061739140a47f32dc3ca523d91122e0291dc95f14d948e631f8deca46b174491a52378eda1e3291ac6590bfd48ce2f085df14951b7645586dd24630ffc456522f84921ec2916c8ef128a48ac58a872708762342915c8ef2453215c21c88cea44f23cc69f4b15962a00440078013149548967208ced0382042a911c555102d48863d887af09e2094401f51b98ba646e46b0521f81723d3290ecb090022004c0078a02a4370db41a246bd8b7e1af489c521983aa1afc3a2521790f60d841b281bf0219468e29f91a30a7548560ca80d6a4272e1c5c587c309ba36e4908c8291729483e5dc8c01179a23a486b520da4160d141a3823301d62d72562cb6517262e045c28b83171e0c5c4748ac4a417321c60252098a5e350a901c28d113a0a227f8c31518f100260048ff0a2eb00248ba4d5f8012357a4f8c00913e1354e0048d52a0df00248375035801240d27f5c0091fd5022600480889ea300247a840878012) (ReplayFast.packedGroup 6 0x3c4e1ff8f12a6bf23b46bc518f8fe219bc1ce88a48eb71d948c7875aa6bb485c121803ca6b70b6415e5359888e4b728aec8e922b94d4e10d878aa25b17442e9933f1812175c2ea801b10f621dc45a912d081210442108bcd1746397c1cc83611f1208a40ff81f7048609445b88c0526a6244c6038813104e4a6e94d88b8922720ec4898db6a6a71ee43df8789180544b62e89353179a22d42e9933f181244b4316866b0cde41b46008f8917be075c45e935594da483e721805aa25b44b42e89353116a174c1d9933f1812229445188f51f1222f453789191716483c9ac8b70a2bb0c5c88f512d8ba22e2c1b585d126a62f3445a85d3267e30241f2915d26aa19ac8368c011f1244b47ca515d87ca0dac45a88f518023e2445e8a6f123245747ca8b71074e2d529aac36b0ba24d4c5e688b50ba64cfc604935517460e745b88ce322ba3e2489653558ba24cfc604889f26a62f349aa93598fda4d5e4438c02a6ab0f945b88fa7110e30146738c02a6a7174499f8c0926a323dc6af4fc58f623f143d9534f809a14da159c2b300214d3675d88b0a6970a541045349916211d4455534783fe0af40488f75268b1edc3d887e10a014d0e42b88cea683094412187f8a67f17441fdc88317150fe61fd83f900e54cf643b878d098e17c499dc8b12673100499bc3ff00e54cd62a18c78a66721dc4095331915a3d7e1ff8eba859f0b4c7af42c9859e0b22997c375045635b2764ca6712d63b22996c17500e606ec952c3ff05560f6236ec0d12549018603086dc801301840044d5f80c2357a89dc061227527c603089f09aa701846a94feb80c23faa008c0610021003e030800e802701840094f8580c23e1275dc0611d7534a60308d2899e301846784a7780c229da4fac06113e931fe0308c7e89d70184275404d80c20132027c061009d32a60308ca880e70184039532b89ea1ed2994c0610142003c0098011007e1ed26f9c39b1be54c9e03086cf0d9601ca992c3910c822252991c927029e24ca990c2df04494c7e1cd8ff4a63b1dac3b68a38a0eb018400990749d37018439087231d354c6603093190e4e1c94007531b8dca234298cc0610e4e1c940088f8514714c5e467907f06d14c565d3823318354c4e20b83469d8320c43e18ec08ebf1d7c3b185850b914c464ce8c95068d4c3e03087e50a7214d433d804ca61b01842ef807318fe154c354530b80c210041ff83c900e631fc2ab86aca0f301840099078a10701841b287b321061ec2984c5ad260f17643588d0b0d524c160c6924aa60702b40854f1583863c522dcc4db0b721462980c8790f663d1c97fc30504a94bf603086d50db201ca94dcdfb0f2d368e418929b1b454bee46f92f9882e230297bc6f11c250ae640b881106020ae297ac0610022003c00989eaa5e7204440a877705fe0ae2978c06111ee33c2977c0611d9e27c2976c3a31a5d4bae517893f0c6e1bc46d052e984661f2c3cc52e789ba18fc6f28e730c254b963c3878f0a7e1db40258220926b16a424f856082a701842ab80730d92058c35540c798ee240c0638153126932fe3f48cbea5c7041c1b452e184363dd296fc331065e281296ec85711a5492e0dc924aa5b7063c0f252d9838606ec35552d7855e204a96ac4f30c454b4e41d8b94a5a30dfc5c052cf92ae3322966c6b5171125b64b9896ca59711242238b10a593206c5c852c7970e18f45c552c5887610e4588428380c20a0c026434d88420d3207bc0f7010d4b0e2088b84a583073c7be52bf8cc62d1295ec65f0c454aee2c08562a50b18bc3738740a4e70db46d9526586da0e045b3524b816a05ca908c06111a2420c4664e558f9e12cc3218e54a2eb01840079174a3a72fdc8e4c8891725470e9088b928b4316842be85caa34b071c75951a1848e0d8254dc0cd07062a6a0f5c1e903d6063c0258144a32b0bfc409518d888e46128c3c72510a223328c2c853119d439631787bb09ba12cc2e090e51b4145ce183885ca26b0db431780eb019a075c6448dad023942ce29d853d0b06133a845c2f90521420e0df8ca8a0ff0c14050506f82121892050c061014140d631f90348a9b1dd42a6505586ee4992724c6511c913cce46e92ba9caf0cb4799485b80c20624039485990b2024442d4a7d91d229f2431c8631cad27de31d89f6a06b0dd48d2500b806e4682801c0352005243e31e890e81471f1c0514ffd9052497a2a6c54d24953f0633891729f2b238483f4969813225a279dc8791e753e06558900a9c930e447244f738c6e472202cc8dd00b13bde47291949d1317448374e8191c242ca711c6431ff9388631b90829c37124c7ca4df78b663dba6f8c8771f0137963e18a749bbb1dcc7b94ddb8eee3a226e7c6552269341e194918c81eb069c07a4cdd8ed63f0263ec2fd20a92d162d49284968308148e94b3983f2470a59ac0b5230d2cc63b7918496530184008800f002627fa590c0610022003c0098a4c961333744e74abf816a2afa4e7c061001e004c0088b048ec32df41258c2c8bdb018468340a1802240d2042c2210f19020e77b860a81030e7c8784061810a020c0408b111c362cd40308b211c422d0463e8de4813f0ff44574095898a1812032c4210689018e24d85d10991018670d8b35013e019425f87611bba142c2f6809500c601846ed88b1115623f458487df0f12))) (q (q (ReplayFast.packedGroup 6 0x4654008946928de510c226547186fa2252a37c43528db23f4455546b917a22ec4189402a8d346540089453087622c41f19467958a220ca32c88917f5518e4448bb6a32b0c1c8ca5461a8aa51840e180110bda0bfc104887b28761abaa30c6ad02c600442f682ff041221ec354545f857a00642678d6328ae01bc00a81730d5a517c35785d90e6222c445588f91d6d517e00a817328bb1ab4a2dc8c91155516600c84cd09921db43c2806f0afe5156a2a9457838606ec3565455802a00442f6817305fe1abc43d8208a8a711242238010a8a306240b9544f97262e2c5c78b99170e4baca1c4c4398862fac6048637183d4fae3b6832b10f90af615e93eb011e0054a1e91b8a89714bc300490f8b82243aa1ccb9317162e546f28b869877080443e42bda7d6024404780190f7250e43b68785057a153c2d4855d0b5643b4264852f0a621f843f78c3b2886114261dd43f129230eaa23cb7917822f5486b8b92987700542048c3b116222ac67988d508960cac9ad820904520d7c1a9944d28962feca239432a89b05140a3818f01b5512ea239433289322245cb544794ae296c6498919288a31d45eb8b9516f6435c5e1544598362f045ea8b9321622d7298ad31516e950fe2ec8622857b4fac048808f287e11448dd82bca8832fe44898bf6857b4faca1c808f012250fc22a84510f0a1db4a2085b310220af4261944393ea22c215ec32b003213249a082bca883023c00a943d0d590af61048071057950fe9f5808f002a50dca1ec1732877062c4585439a7d602440478d63002a0064267806f02e650dc9a48450a86f1c843565435984a300c6118dbf17c950ce7c68894a84f22045fe541f91022fda9f5d41f27d5505e1198912a823300c6118de517c95036a0b8c02a807306c3788c04a7d75034a08832f0032005420487b927d61db43f587850fbe1fb4264940300a201bc2bf86e50e361c2c6ed8d4f116222ac8d780db078e235444b889902920824114942f284e20c44608a691bf236dc3cd8be9286313746035427a84e302aa17cc2f17aa306c6028b7918562d74799942d9fa24572a15d2eb1bc9509e5f68c33185e3ff45b153eba81a5044197801908121ee42678d63099a01c42c18ddb0a421f943f8885928461b94a0a8877116222ac11383c711aa082411493eb284e50a661289131845509e6d19425903630aaa11cddb10b216d2a01d4230f0a1db4a08832f00321324a01857f1bb61ab442c83d50f4e0822a11c76d065e3b72a10cc090de2307aa0fd409237150763b9887ca81b5044a06941b8e16506645888ab07fa23f2a0bc6f118315056a0486ae98e731cc60c4ed99db22fd2a09cb5f10362d6aa08c7212819503ea07941116a618ec5f954118c5e18d45ac540f98022fbc3238b54a81b502c2a7933aa8171ab4a04c3c91161501e2e9887ca80b22045c454038f0a1db41978019099215fc2c186ad0b6a0f5428287a904114b269648b94a803100403953ff8e1e06d43ae53fda67e41a28b5d16b106220ac59889fea7f731741a253f9911229529fbc55710214fd60df81b907c104460dc80b502214fce0a48f3500a149be109838104d1107e2ef926e883b107420f8c58a7e321dc3b386270c4a16bc92e53ef846220fc3cb539b80224e6a9f6c5830b0e1d929f5cc291ac6204487f53e98ba646e474986aea7cf0ab440b53e58dce18e430553e39096234a9f0c7670f5e1edc3f18254a7bf1d9c3f18eaaa21b188c31284ff01fe45d24dcc1d503ae4432214c9b908514b06960846aa7bb1edc3da87670ff54f6e3b387e30f613ece0aa8fb2871f23941c78ff8a7b32eb440d8ba8a6ff13dc9bf53d781f20ec29eac32d065622fa9e9c1bd06520f8478a82d905754e9e393872527a6094c9d3887906564eb43db53a784a60da49d386211bb94f4e196800f04a64b8a9e8c88713dd4f3e1958086a79b1f7468453cb897e1dac3c353c9893a17fa96ac65725a94f1e1238368a78b111c2248012a787180c79c80d6a7830404803839b277f3e149dec24706cd4ede3a993b6a7771fa42788c64a7730e6c9d753b78e9a17fa9dac7e926554ece8a98c02a763206c601532b90aa4caa9d7c44901fa0d9a9d6c4fd007d4de60849378a75727bc9d4c81b14294e9e555836925c64de49c093a300752aae2248aaa98a31d9c62853a59c861d229d1c4fd0f6d4e8621583daa73f27d4459539d9f3627d4456539b801e004c51143138b66070c183801085930b24189826ca0bb074482e5399a72a30ca9cbc1070bba18aa9cac81b18514e4e427884d22e94e464728bdaa6ef1c9c0848449011a38443d693770c561774043538f8abe0ae20f2c4fd09fe003c01f4191832207929c6c013001e004400d538ba652273c3d088770c5524761f48f7c8093247402453758ca21f649ba915ca7130a4414782db06454e1e42888d2a70b01cc26385fea70701bc0c785c90eb94e063b9877100754dfe3f487b4a6fb168c280537b8cda4bf4300537990aa215c8ba53779f0a176c31553759b0622529b9c7250c550b1622088d282a71c3c0a9421583e20bac1628214a6e3363c3a351dd908647729b7c43b119d4db641d80a2a6d7092c1b2496d92da1aaa9b4c5d31ac225b635481690aae01ca10ac23d12da08529b3c5df0bc227fa9b2c6eb0c76384a9b1c39f073a01329b0c6591c89) (ReplayFast.packedGroup 6 0x22f44ab8e02a9cb43bca6e84bf29b51b2636480729e5b070c38d85ed00260c1c3db447ba1de537400c8017290e061c34c877f1e591156226845519e227d423d82ff05c1532e04494caa90f061ca6e80170bbe521aa71c4dd1d8153862f687b6a9bb061c36694dca9bf0c1c46654dda1de1e143bf81870b0e43b4a6dd44929b3220ca0254d791de33c2a6acc1f11d22f62a68cbf311d22f2aa24d44917f54dd61c89374a4cf16cc00950efa1de061ca68869b2692070c36685871a76499c6fb8012a9a3061c36694d0a9a702fc04354d19ac634ec00b85df0579529e00b8019066543be0c386cd21dd521e24c82bca9030cac196808a857b0af43585461811e06ec74986b0a1df061c2c38d631ec234ec93384d1002e177c29782bd0d8e1ac40e190ef28c2515c398809108a233dc22a54578c4e21f41ad8d5d089a50f647b901ea1df177c00c80171e5b1c849e28e6e8dbb509461142bd831a06ec0b94187830e1b7415e877f1b0722c41ff8401078e01cc2bf8816857b1b7415e85d311620ffc20083c921de01ca15ec6dd030e0af46b1945724c6360c796943d119616cc00984cd0116472ca25c7e510c150f6408881510ee0f543574f2d860e315c0444d838d521ab443b83d5102d1b760c386dd0efe46546c19481098e512c8ca8d611e5a50f26c1c1870dba1dfc8ca82bd1b06070c6fb80131a261faca43544b9156510ca2554878386532aa2dc5d9294d360e0c386dd0efe465415e84090f72107c689852f0a421fbc26187eb28163cb452a803b13da28e4314801b0c6622c4455944307c6235452694331b060e3a796c5e11e5a003aa05c1bb010e17843554d13a982502c26446dd830e0af468994810dba22c4455911508ea512e4648450a22b174c35486ab222e5144a2546dd857a061c68994810ba6024418382ff05f24d2462b91150aae022429785210a5a1b743009451015a034c6b08cc100e6516c39894bb0fe2088c170948711ea1d6aa43c8fb290d52eea3e94b3984e50564438b969a27358ca2b93491a2652243548df70b66499c03892f29a27358c68980130d5e133c43b940b80e20ae29a4c3071f0e4bca0c3c2bd282a1e14a598187297622ac45883c907fe10041e283fd27d201cc2bf84c3097a498ca05803d00761b94464845306ca22649a454cf87a621f2a66cdfb19b1532e009800f2395532664594af0d5152ee04882ff05f251dc74992630d5e02241e48169097a52eaa63c00f0b56498a9a4c77f252253049318a390116530c9a452638bc2498a9a4ca2300362854505936d13fd061e9a48186a98b18ac3118667166949165e0924516d1530e42f89cea97352e45fe505fa0be2e62a60c57f09321322a4cc625293250faa5fc8311781482e5d1920b16e142ee60d8c1d174e524c5ba4187a96650543bf82bd030e1134228809128ee3a4c45886af031642ec0b954bd877e2f12a5dc2e100e552e65f68631181547a66198bed181647a461754b7986a30c45f58c09185a336426e8dfb1b7951be0008a80830f50543bf82bd030e174ca3788c91b4d061ea2d8186a96b2f345e48de517a9472e8e58a54a967023c7499456a9630f941df4187857a061ca5885df0bc251dc043844aa9631aac35481bb1d2652b6048844a830f50543c2877f057a1124a37887b0bbe178401e8039007652bc1b286ad28a205cc0378187099243b429787ef02820ec2a37c87d0d561aa405d94aea82b5054a3794aca95f3a4c24c808aa95b5054a4088b127d222aca28818b08ea43cc0b9852f002e3adc26554a38caa528aa54c5d329521ab2969d2d3172552ae5d88373173152a6a288600a94f1c6c009800f1ed9529688b86a8a947189472291752933041c27c803ea9231484a2ac4970a01505615e8d6328aa502c45588c9292223d4a0a5491a8aa358ca4882bd293252861fe88b0a933502c45588c928ae23f43859498a82b52842ef9414a943358c266852f293e17642f08f50a93f1abc0b8949d9eda3d428f0c7e723c1526e3218c00a933004ca4bc00f2755525640d89eea92708cc63a5491a8aa358c15e94772829311e6238baf06da2f62623cc3f188d51765e58379174151566b19457057a5154a2e845123765182a47cc2111c630d2a46cbc310362efaa2ecd6328ae522c689945ca9171c8435494898bbe17840454d138026003c68984cea90f11cc3b254559ac60af4a3b86af011a5154a3087e51c333864a1e5461a8c23b62a42c18b249550eea1d924aa8a302bca2854778bbe17840445455899a134400b8d129ec3148424b84cc857b0af47b09481002251dca2a8f6128df50249f45455857a3d84a40801105fe0c1ca37876d0f0a204c74993e928765152a41c6190a0152060e181bb1ac151fe18b8bd2a8fb21fc4418b90a8f730d4a3cc883173151bea3794778eee4652a37c08d1ec2174c00c801527d205cca28806f2896132a7b0c2bd00323d84a37876d0f0a51cca3b801102de070c3568e930aae0adc26488130fc22182a3bc32f060651d61588208a8e7110c2228010a8df3d846b18ddb28d33a849645461910242d685a8c26a8bf2ddc6118c251752516666c8dfb1cfd4ffe5fc8ba117962fd45fb8b6f10564a327b0c019002a4ffc43b877f099e358c0378f610d514ffe15e94590a5a14bca2f87850fc21fbc26187eb28c23a4c8ca801127fe)) (q (ReplayFast.packedGroup 6 0x12bc57089bd052a343440988271d8d4f569ea887c9a273c9ca6084c91a265484aab881100de160c00a870f104e54b4316942728ce2204a2e8894a8cf293c52d8d0d12323b1c5b48bb31736105c1c75347a9760fec45588b12b3e23543bf94670ba6131c03389f50a0623f49a395a9178a2fac6168c3517b2302420894e2ab53174c45588b113ea23f40338503268e2354a3c95a711062e1420894e4ab4f220c5c155a5a1a2411c45c55a3973256865c190d11709567e26294daab3b1d0c5c2559b86de2e5aa84c36102520da28b7d50922de19045ef5599976a10445e45595917a56549335597814245d41b355959076561aac9c6252b2316bc281558f8e121954a548e930b5239127b1cf631ba62f0aac6ce6914d1533e5e294cf28b1562e05a803aab130a845235051a0a22f1aa5bcbc5296e10445ec5587978210445ea557f838255faac2c4171765560ea108c34ab0306e4315557f83721ab2abec90b1811551e06a860080cf1574033431d863a0b82a9ac03b007a4332a90cf272982344caab881706563844a9081c10d5954be5de86f11771545e5cc838517b55376a8b9450a90b408463153478e1219549a35467a98213246898811102e551403780152a8e023c4304e79831639e29a3c5d90d56521431443fba9761dfc0c388b129ba0fec9a389db031639e443e543194ae324c883c8832871342e6158be91fda50c428849db8d561abc3908e9287f75374a5d88b107c622ac46a894929ae1dfc0c384ab0f72319c4ed86e50e461c74462949110fa548c409952f16820224196946718860fec5f58c1f185a441c60449dba9ba319ca5d88b107c622ac46a894929ae1dfc0c384ab0f721aac9f186a90296062c2bf924b00e654d434c887d279e519c2818d0b07f6310c5e28beb183e30b46048bd9175e170426e840b0a22276c4b594bc87f7310c61f889507f6295c4ef88831cb155ee60d890b17c539665c38b8f1cb22e4aabcc04f075a0a22a33c4c50fde519aabbcc051bbe2d72abac883171d55ce46995290d5955c675b84c8859b0b3443a556f96a62dbc7f98bcaaadb2f549368b78aad7310c5f58c1f185a30242e084dd2ad336743cd53478e46023404787850efe3a4c354887b0ba617642f088d3010e21743f087a7099208240389346a21f2e7c5d38ba30b82443aab3c32d072a351a244c18b0911559664992e8aac70eac09f556189ba4ba2aafcb9f1b422eaa887cb9f221e2eaaaaec87b049a0da2aadcbf717de2fcc95b8bdc9eeb21ec7ba9476aab32fdc5d08e2b16dd3eb67d68b2eaaaf530468995450021532e39094ca875f05041d75555a8c62e0aaa6d54d174151fea3f8b76aaa7273c6ee8b04aaa308e4077900aaa9f02b401d554d88162f2aaa5d50f0ea622aaaa4c81b1759551e0b982b30b661ab2aa2c8110602205aaa1c37307162d2aaa0cbbf18c62ea2a9fc8312a7b2f047ac8baaaa77214c7c3553984820822a8bc08d10c2545aa8cc6a90aba180488a95192a6f0234430553590a60aa4409553382da021a9e7c32d279d54bea9793e2aa6340e4039552f8ede3c9c64b8723118a45fc40982fd139d54b6356875d036205caa95c85704921eda22ac45527d2543430055298b5a3a4aa93cbb3082e2e6aa92c627015a3db2a91c7770566204a9f3c77727cd545e0b1816d2a2e01caa90c1b902da0da40ff8086aa3f4a3458a53d786d20d849eb803aaa3b189c43e81070eee00eaa8dc6a92a1a1abaa8cc6ab222a216c0579517a072021aa8aceb71161544e6038c1d24ce3322a88c4211741543e9f490f32a1b06f4a28550996aa18f45a850998e361c7c3138e5722ea42647b654fb983e2d843238bfa987f30fc6238b80a99f10845d75461977e10445e95457a22e132c2c386a8a4cf2f0c2088bd68d33003c0b944558d5244540478e92830f061c22a94570d32177c24c849d24ce5184a7d87851d06533c63f95091a9e114aa85c831105630aaa84c3ff05f153ee0c386cd08aa1a6493385df28c2127424c9457030e161c26887f10bbe533ca7d8c7eaa0b1c2c2da54fb9d06353c1ff845305f253ec43e54cf8bbe5414a674699830e161ca2b95090efe1e1434c5509830e541e2c386cd099d0be617f82f905c1499e24e84990bbe205c8ca8c5707aa1ac40e19266aa0b110c3908012a99f533c358550397520dcc5c85501855e205a61ccc39289153fe60386f1183951860e19460a9fb21f4198832f1ed953ee1978222a9a721e43bb94d2a9f31c74a1f54f7a32a0abc40988170aba2182a7ac1bf22e9516661a8c3116fa30b4a2c8baea46348c463f54f387a20f1417054e597322e4c5c394e31715478e5de8b9b16d22f1c5c18bb517822ee45a682330de218dc8f154dd8ba6536aa43c69b102216cc43052098bee4822a2bc187236b1b34a6d50ef8b822c92865c8d519e253c234cc6cd21d90af62ef82bc88f700448da9074857b005c2af82bc88ab43bc3c2877f030e161c255948729ba125c25c84bf08f6539422a86c703861cc404892f108a111563f681c30d321b9435984090e361c240098c7f28ae115431686670866432ca78d4f111ba237c5e854f1984223a45ed50cb8f7253b445e8a6914da277472190cb29df2f745f9901116a5432e4448b65170e2e3c8658b48a9db2ff4a75c889173153a646e8c1ea9cf2fec61a8beb183e) (ReplayFast.packedGroup 6 0x51d42bf9338a8eb1abc1e78816a54b0cbcad947f392da133a120c2410611133e45883fb0a5e061c267956b28ea4a9481586af02d21fcc1ff8073098251a2952c32f254a55a2ab5c3fb0a5e1dfc48a9474aad31aa4355857f02d201caa82cbad082e2f5aa3ac52f07f653248158027a4c6009a267c3fb030e133c7938cef28ea0cbc15b8011299705bc1f05475899e1dbc29783fb004e506e198887c92db14bc1fd8c6912d943be4418b94964b002445944cf964a14bc1fd84cf27d205c429893aa9ec316bc2d987b68a631dcc48a44cf964a14bc1fd84cf099a358c7b080710fd2498c84e86a9044e14c49d5941b065e43ba8d6c81b17a543be3b99475049e0042298c72121de21e429850efa7561dcca3a87a72aa52c961fd8b2527d2131c0b48c6900e52c963f083fb0a5e1dfca609263213a1aa4298887d0f530cbc8e5453190fa0cbca65452f87f6174c2f08b251ac614bc6ed91ac8a5f2c942e984cf0f5213343f885310a5e01bc6b195050bc2176443d83fb030e1ee48778d4f1156235444c88f52ad655fcab4556b81b607a40a4810d2ad30d8ca11d42326cd50be4438b94a8474ffc442945ea6cf30a4919c8871731443ea178c2ea1df36a43d44b258ba61ea4a8285e10bb221ec43b83fb030e12ac3dc87ed0fd653045928ddb1022541c52a803d141600ec9b3801b13da209c8da863106d2137452292330b8208ccab44b2590ee1ea42e9878521da160c03785d92a0a1fac28294c10fda178443d83fb030e12ac3dc8d4f115623544758897113223d48e890ef221e2fa46158c07186630747f6950b1649443ea2791d101b60144887816f2afe1ab4a2683630dca40d4a178dd31a1629a2887d1d103d24fcc0868363206a542ca178d0b14d2336445c86e5284651d41148c75145e0a8488784172a3322245e5542f9eea50ba81acc2f16fe2fb46058bb117b640d45b150ef8bb2174c8e885e114164d9c00d8a15148a20a487755058fbe1f9426647a98ba61ea461c54918ba65362a1bc2730611472e044808b010e530a7bacbd5082e2eaa3d4d5190ba617848e583fb1162174c3f084c90b0653043c285e110f621dc0c38ddb286e5064a488f750e161ab41e782090f521e9ca82543790f621dca1b83e104121a943d388d2aa33174cada84c90b06176428294c10f0a178443b83fb2ad62524a4887f92a0e2164a8291cb10f621dca8c556b8ba617848e595b50f0a174ca6083fb1bb61764458887b10ee061c25587b9283250dc1f082090d4a08a4469882729b255aaadac3fb09864cea936cbd724da2deaad9c2b707c1517e5d48bd3082e517aa4ad495166156c65e9957390362f5aa8cc011048251d2a48c16f0e1e1ab2a1bc3cf056255cca1b95189eeb17643c2877f29223dd2a3ad47500213dd6aa98f75298554663918010aa0f376c04590999022551443043fb830e0feca5b91c12a0e22ac45888d5112e226447a88f707c63adc8ac84cf0996174c87984550fe21f94a8d81952a3216ac03986e52132563c56295af1eca56944438a6f16ee4b3c5e955af910e2efa84cd0991ea61cc481c93cf038206ca396c0910e5956b62e9951b0c01567e418928ca9bb553c0d951c1a96e0fec3bd877f0fbe1fb43f580512b3e174c3668da71162131c43e91bb11aa225c44c88f507c61804ab281950162019c03991c1117e035ca6e8147065640e435580df158a563c41386e5069a2da45e08bb3173608cc97d84171bfa486a1a6cf651d8e29a453789a1123256a41a69273202656ae119927316d556a65b390d71739567e1fd87eb0f0a1dfc8768d4300de01c48dd84071161342e4ee8df92176342c6de8db71bf227748879485046613745b8558f978e30bc5bf8bdb1f4e2ec2ab8cb651c0a2e02ab2c5d32a364fa47499557811e5142aa5c129114554b65b28b851a262e02a90cbd7175a30ac7d38b7a9bb355140338dd8a9c71dfc43e54b787f623ac6d388ab115a161c69d8c7f05be1dfc876549b9846221c5c9548597d2524c5b6546797aa102c5d5545d977e22145db51d19fae2f7ca4d8beea36b23c48e843fba36a0feaa13c6cd29b14b3e48c90d69d93307c6218c09259e44e2757cd132aca268a689c2331d5d0feea5d83fb1156344c47e9443098e536a689d4bb1d921f8c1fd8d13115622c4acf83e311aa1dfc3dc88f92ae2174c9f4954b27aa052c354947b1d26023ca2890f30c5a509c5e28c31175e3d941df882b2909509ea38888320be519a9a3cfd10e853b261fd8d13297622ac458959f07c623540c387b928ba2f146188c2d186a20ec9a38c1f1d92131c9f489f50296509c5ec4ec9986a30c45f584ab298213245fd806f0c8630b441d8beb178a0f8c3dc87f90b822c9460485d90d5e1aa484e814b24961b9438d8e790d324f1c6e98ec9175d4d1e61a88d511f252dc9a38e932982023cac7545d87f6344ca5d88ab11620f8c46a94d9098e4fa44fa814b28f2220c5c18b8525a6509e20890290e854d1e2ec87090d51344ea5d83fb2b3e1dfc0c393470fc6344c5be94272886131ca245427986a2f1445883e3115623545ec831728ba174c9ea9427175d51765e294c12a42205c5d7829515c1344e9a394bb0fc60fec455959f0efe061c3dc8d1311fa510c26394d89a2722c41f188ab11aa23e468985d328f64f544418b83170a2d945c08317284f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e5c5be86c71156322c46a88f90dca1c2c3878bd92256244c0078e7f04522ebc21e93d69da34a2ca7f941918fe1b341ff88ad11fa220476854ff84b2009c36388ab10ee53fca01c76d0ed64732945c7f909da509ca0c4259aa16009c3dc878d251630b412c87ef0436087c5f58c7f11565064458840100e6500c51c85e119164edc37287092ad109669458c31185a009c3c688590f721fe456495df283231fc16f821d115a2b0447e82591471577e5be8ac9172e1b1c45588b111f210041ff832717b244ac03982211cfe171c0fb8baf0b12153caf095db887e10f4008528b804e1e34945821b043e31fc4559419116210040399403239a1784a7fcc8b276e5362a01c5df2bb6154c3aa9178a517009c3c687f92bbe087463f941909db4494a6c42599592088416f8ac10bbe13b412c842f085a004a73fc233251639fa6b2cd0d1aca500c66c94feabc30cbc1f0830902de0042aefc78d04420b7ca1388b095830cc4560425984420b7c16d8ac907b240d4194816f04b157762ef855f095220442d89098abb71aac35481690aa601caae0c5d3264e18144f385fe84b30964184801289db13b40455459881210aca2c5035959240d41105075801e41d2920c0110026003c9c6863d14151b2619492408d8b1b1436455bf968a18aa00ec01322ea00729cbc6c30bfd443e9cb910eaac7465c99351c18ab2022a8dac5590025443e72c862aa06b0b7c1ee4e598ed61db401d44d1985a36f46184027804e161c0c395c10d9a134263dd589205d0fee2ef801302de1ac20c6cbed005230820c3d5bf2b920fec0c395c118f6009c36395bf031a470425c83fb0bbe125cae086d309321ac4925862b25e2005c0b9808f0efe1acc25594b72132513ca76950b1cb222245f986f117dd392e7b2905093172f0c5e38bc11766262c5cd4d0b80a2558a296cb71180a38145d1418d87f6061c0c68c7b2b81148643d86a1232d11ee044885c863b2fcc2e08bdc831b1e143bf95bf07f6009c2c386b309561ee418e87ed0fd643b402894c10bbe125c74186b1031a05bc03995010d8e4bc41ff94b703d222b444b8899298a494c8e8944f221e11ec81a852111122fca290cd0b0de229a4a11447ba21e302c6008bdf179a2d5468585c103ae392a18ec7850efe56fc1fd80270b0e061c63f86d30d8e0ffc45688fd063a576c290852d097249ec42c91b5097238fc23d55dba98213242e795010bbe125c42c86b10b6a05bc00951b58b6a1a7c35191b488f711ec0b795bb010d060e0c18922abb32dbc1198ba0a4f7540415786a30aba56ec8cb927b07b9571e01f803b0c5146d635895bb232e0cc4a5744d18fbe1f9426843fbab8256fc1fd81872b8e46d497895d7a9a25756ae788e92ba722245c255d197922d3c7fe8bd4ab9f22245c755cd983a23a45eb55c7ab820fec01386c7296f4bc4a78546985b2205a1fdd5c12b7e0fec732c7eb2b910feeadf83fb0e3e1c6c38e87092b82009c34e869b0dca161c35981870f721344264877f0fbe1fb4009909900a231fc36992f1193a46bc7328e2729da45345368e4329de22245c78b8720222d22732ce65288330bc5bf8c3317b62ec45e39493192a344a732d42314d229b44d08df91c86571c85d8e0316de2fdc5d0823328810fe61fc83dc87f7570401386e50d66061c25583fb236a31fc36692f111d622b446783ff05b2209ca5b8c712b8651a472cc7b90fda1fac8e88e651cb2556c44495cba4262e4a72cd1d113fa24e44ef8c93143a3964a5a957b111246ac5ee4e6597de30045ef8b71179a380c2e083171cca287a1fdc0270d9a0fecae4cea1171222145c843fb804e1b1c63f83fb093a1cb436695c10dca1ee43ef87eb290e1334a8588b914d224e4a2788892ab50fee013869d030e0fecadd919706623d42ae3cbb516da2f9c5cf8d131791571618082fd0f6d570e39087232686004aa6ad4d511c655d2ae0d5bf29b532761ff8c9cab7f1b3401355bd9c863802addc32f05560f82013c027002e177c24c849d23bf22c4357909d10fa0f348ef55b98e361c7c00955b78b66217aa5ad4b517ad0c761fc831d00e5367e5d08d9f16a55656aca88b8ab6b4e4461a95b391be2f629c8c8d7272155feabf8c3517b2238460f557faafe236c46c8bd0aaff30844738bdaaad32fec60494b989ba18c46dc5337916212ec99b5437aa561feaa11cdd312d90c76153831ca4ff2ebc20b8bd8a3d30a9ca1b82e092db2f5c4ac8bac8a5f49fc60440678bbe427403395450025009e9518026899b52e48f440278a5e0fec458802707fe55a2013c8b112da009c29783fb030e1ee4372902b24c61abc84e8169079a0f3c6a783ff115623ac44b889911ea21f4a71949d283a080c42c8361099a1c6c008830906160c9c3f89423272a508ca8588b914d6398c43a881b17ca170460c5423986630747f6950b1ccf399c45c44cd87fe01cc3dc957f099a1fc4a11557f898255fc9ca950b117229a46fc881b286955fe6158c3317d2301c60e950b2ad74bac485549f97322e4c4898b94a897081c43e496d92da22c4013852f07f6061cab5840107fe22ac03988eb112e23d42bf949e930f2184a2587df222d1fce1eb8816899f261c4ec40279162061c1fd84cf0fe655ac2978026aad7376c35392a4804f55ac0138e7b90f21a9c73d527b86620f2c044927aaad7) (ReplayFast.packedGroup 6 0x2a4c354855710b558c610f9030ac371da4b0d562f843e1e32160d0310f1a0b04170562d90a23ca2a7cc1b5037e051a6e0d5df29f2492c2778dc0ac570c842435115a22a581ab14c799145e24fc6d05617ac2e30b2757c4dd1d5d589e6d394d896032c044095625836a112ab11d5d9068a2e82b10cb6504662e4ab0fcd61152606eca2842c18eda0b02b0ec769232a586e4098b390f1958661989562ac2f344c5d75401966e500458f56158022004c4f755638d3a558ab09c0170ac51a6634c80131b81584622388ceac1f1c740df81bb2c161ac2b06c1d72029582eaef95beac133dc404456078ba61aaca28860480cf1dd42af806695b3177c56c5605888a51cc009800f14a9580e07d803aa82b21fca0a4cd994d2268482a49c7938e3362b00c6012b1a425c9f455ff8ca2192c5f955fd8b42172c2d38810abf72e3c3288b4887172e0c1c58b4cabf34ce445655f785fa07fc12d55f59bf62992af9c6710bfd57c620c8f7cabdf1bc497d55ed8aae4ce2af5cbd5070a2e4aaf4c5d926b957962db8874a6bb177c2f0935cabbb0dcc1a355c1856e0822ad9c7770411567619783deaacf0bfc1ed5535854e0f62696c1011a59462e009918aa99f294ca0d549f98fe1a6c34e942187fe0abca80887907bd28ee1958a3aa803027404b8b2709ba14629cbc1e128a14e3e0458562a6d300643ba938e8433086415682e0a647011428d498b8aae376a0abc98b02ae52ca08ec0cb02393dc63bb8f70a63b21142728794a61b4c9c9b452d38132026c2355079801e41e2967d11d1e26500288ec3db07b205a488e4ad98eea2b62928c231108e1e5a88ec2af00e5441e01b80350f3127962ab8588931b07543a5498b82ae51f22a4ca930ce2425a276c0df0241134608384ef007d09662ab944282af51ec0ab88d519e24e44ad94157830e09640ab87692bba1e342688c2d178a20c427687ef0436087c5f58a39057231fc2f08557116222aca21807311fa2f640c587430d5629a43728709127230249cb8da089db1da45be84ed172e2b24444881717f6155c366944289db2f145ec8743082229bc9678b9689a3061c0ab87690f1a577412c84d10436087c15c8c7f1162155c039819518fe47342f0860529b113460c381570ed21e343fc84d10ed22b2440b8557284e510a268d11d05be31fc45584ed11f9055e12c81870f721a14a858157067a262c6168bc51862441c22b8cf111f2307c928825d0fde2fac2e092d314d2299c5358df91466398c2688db7103a21d416684d709b60b9418c898d12e6279411d8549053e201a969c39519e223e422b950b229a22ec37295830812395c98e8edd2ace1e3410f8c7f261a01bca2152519316441c5cb8cf111f230c46168b3f1572542c0c387b90ff22df44448bfb0ba61b3449490fd0c0a18b433894211812425c5b0914d122636e46b091b914d208b4118873112720674af25107931630c412c8bc5185a055c19e950b0f722f64208874314d2299c5378df912d624642688db7172e2cfc57f8ab929620f9486b83bd16fa0bac0f9829b0fde08ec5f5845f103a136c9914a7b98fe22c24c5c98b0fde29ec67888f904b2055c3dc94d90d9a061c2e985ff1106513c4588475220e1b94a4f82290c364332883ccf10fde061c88388b1080a100c98692d304e64d043c6953510ee494448052d3a19a492c355887b1d71441e67886d118fe22a410f83210f1a0b843b6890128060b040488e7c94f7262c3f78187220e29a453d51079bf2536444185d30d9a369ca1c85ff0caa23f2772cdf9220d29eea8582591106263eace8b82931709640c387b90ff2262c5348d8929b224a43168671112a0e4e441839316c9262e969914d0dca509c4588405080653642e98a7b2b81055ea8582590f72262c6168bc5299e30c45d7842104ba1fbc6318beb14d2299c53589a11bf225ac73184d10f2e3b9440e84d709b608e45e28b3f15fe2ae45cb95e717b233c447c8c1f0b8221d41668319131a263c49788ff18ee055c1f694bcabcf52c493981a70152317288ec8b1115a1b1c47e438f96ce0e3c5ce498b84b244743f7950b030e1ee4a1388ab131623e4a6c88830ba617fc5c18b931702513c31684210cb629cc1bfc37f1691262e61f898b14d2362444a94d90c5a56362e985fe93173b1c4c5511d8ff20df4a6c888312522e0c5c98b810c5a4472969cf8d29b2220c2e986cd0bfe2e0c5c292d30c5a56343a155e58c1e578e072900a81f303e401d55df8c56149c312556984361e32ab3c32b2ace437a844c921211153fe93d93272221539e5c38373173d4e5e316863117f6174c9cb41ad8bb21da43c6887d159207ec1968c71147106960d681a4a98f030c801439387120e4c5a450f5846243d20d2c1a50241522e0e88c78a8b322f445c88311ee94e86a8588baa5170ca49d0527fa4fe30d293dd3271ac148c6a638c8aa3834704a4550cb87a615643584259804e09643b4878d2bba3b4463f88b1080201cc2ab92632a0d3b463b482df29ee49ec458452fa46222aa12cd47b0f72542c12c887710f21dac3b68ed1185a30c498e817125161fbc5f5852f219650643598c7f0d9a0ffc8cb8ac108120a5445d94e714ce1b9451986b10a82201a297c6c71156322c46a86e50e1214bc6e9528b82e230c4616928b2196506463f83ff232e22b4a2c88fca517)) (q (ReplayFast.packedGroup 6 0x2e845f98bef17962e245a990b11afe3c8ab2cc8eb25e2596291bc54913e105866c281609dd73bac5f74e599cb20b021adc8cd06b623448c38853246d5a56208969383ae271a72cd6371d2639643c356918f861f145b6568f974e344c5ba565190621f0cb28520b980a2dc43e2920aad1b3a4c3c3568b8cf2229ab44c7692d0f1e1c3c494c12181229e1d388a6ad0b4d3c1bb8b48ad071da43c4878729825a06aa28b39102d59fe5f98bef17962ff45c48b53082259ee7408fd119913d0e7a188ccacef3df43a5560fa95e1e1aadfc1fb0f1130fe1d390f08f031aac35885810ac630fc3c04fcb91f619e47e54db586ee36d229ac4d30b6e14d29a7c36d06e22d3a91bc5d90cc600740dd81bf2b7e1ac244ec409077d11ee1d388a4835b06b423d85d31b4e1b3444b934e88f706b444e8da90d8e06b4ae487eb113a583c8e888eb115a1fb4a6b818711a23a2c41387b918fe0b7c81892370f1a45ccb2c847b10f216b419e82c103660e7cb3d96772cfb22245fb5677911247445ee8b6f17de0c745a984dd2ced59ee5c98b6517162e1c5c78afd09ba1704b3bc0430005596e5e988e9183158e6b1c8877102d324664895ccab1f306c4748bd4992346b44748c90a78b2e144748b8e9e872344224830710a24b2c9e29453001e4fe20b9cd3b0bbe05ca61fc0170bc230fc358489d835a47dc0d695c925e21fb43f581870f7253c4b3b85d92032227444b8667115a152445583e30da631fc16f9031246e1e3443c876b2cb659e4562958f1e86542cb3d8bc09e8753c4ac78ac52cae59ec5b48b9b17662f0c7a18e7eacf73b1c4448a6f17e62464ab75679820e06cab3bd2f129e21fb43f587b923a659d6a7688312ce22ee45b48bb5177a2ecc26e85c1062e48fe91f8a3d10e959c68e8966f2ce259ce5c5888917dd59c671b84dd0de23b042088bd0acdf2f74b36c889170d41ae5db8b8917e62f2c83587432cd73f4474056698cf63ed2b33cea117213aa64438ea8accb30646108b75174e567c5e8566386ea37fa905c52d192a482ab30c36f070e2d2a561cac324355626ac48518abcf102caf3560f8bb2583c0d6565f8bb21aac3548b45298959764188c28aa6f023ca9b565b810e022c0448698acb323444668e7d22e5595ea858829186559562e986c30cd617fa001c0030f2959466fc890b17dd583e80c889711a20d6c466960f230e0c1c00e5615801e5852238ca3106f603ac23856498cf23ed2b16c6310c7e2d4ab0bc1f70079253626e894ca033176480c8624aad3075c091551189ba18dc6dc54278ba61b0c335934f804e17fa984c01702154c16a888bb6a033188c5a282c09d5f2fe441d8bfc8ab32f2c5ee8ba11d5e2dba0d6c1ad11aa055cb218cf129a90d6e466835b11a1152636888aa86b74c248b942c18d524c14358427581d60dec1a441ad8a9206b46189649030e055c3dc964329ae307c5ec82c104ba1fbc5f582752c7659345fd855920324c2442e917306020bec468835b18fe22a410f82e0a033190c2e08c2d10522cfc57f8ab91812242c26e8a2f1bf236e41508e4314821bcc377851910ea207416689b9062240643a5455990ee55a423d42758a92055c0d69643183e592416087ef17d6170412e94d717b230b46188829167e2ae43dc94272c2e09d46048c43121613745148a2f1bf225ac1508e431482146440e82cd13721d2c35986ab1162052c1f194bc858315240d68187058258ecb269448858315245be96172c92055ca6b8bd9035a2f1461881870f724d3c2ac82c12c0e5122b0bc5490ba651229a7cc2d175e585c64a9492835b59240c38549178a30b40ab876929ae58b43c68bd9172e0f94b2887f916fa2b247d38c711026205c5d788530aae06b483a850908924f3c468887d11da174c2f095fd14724d3c0fb965381fa0da2b28c7690f1a58c410d8c7f26d228e415c85e10aae591234fcc7f0d3e4f9ab27c41f2a661aaab24c5492965524665b89bca84f10244694dc1843a1e322a4d4910a91216eae98bca8a93216c0c385492c76370261fc5ad0ac51526a138c3f0a921fe2b1acc2b17ae2eb46898b7a8a931aac0c3854929b1582e458878d2bbf0b7c203524b80de158a61fc157284e216cb21947d04ea061c92587ef0f72055ca6b8c45187d52b66038c8916bd526660e81d716bd30fe61f94311129492e2ac8dc1ac9a53623c0c0190ed639ba160cc7f0da61b44a6b85592c96233434c8325115205cc16094810f0109d613a835b8d561aa4a1d960a84eb055cb248edf29ae1b4436982750ff2577c92586b106b639f46e0435b9dbe592c083835b236a326c01d4275919a22a43688c7f1dbe535c0c387ef043e1e34a5682f910f21db4b1a910f0582526414282750c3a0d92b26c6cd2c0d11ee2f085df291211eab1fc829180952b663f8edf2c9258fa73ec08f29593706aef8dc10cca39f4085564b888e234ab24d60f1dbd156622488d282e7023c00b855902e61ac2b23c3911691216ea48885b0fea1da40c3878d1592205c2ab94272c8b22c435582df031601ca42dd47d030e216ca6c56438d8e25222a4c5492b19590691e8ba0ac7f0be4225563d8b6216b4254808aac77023c046885cac731ac49f39532a61316c49845637816a39f435885810d5558d63b5925d0ac64c1a9a7c67f269d58ce16b8c7090b7174cb18932724f6) (ReplayFast.packedGroup 6 0x2644dc537591c64dd29d3c447274d4f4e0e193d28d7b237435e50d991be43623dec7bd12153cb627e8f2ca9071f14a4952d58eea4b52971c32d25c53fae6d38feaa877212c3b78c97128a2334393943aa883212c47888cd0ede1c5c46781c3287746544e753fb868e03c407793fa954f4adc553445588aa17fa737d3391cdd2b0e1b68ac2929b18dc4a6532da65a05da3bec8e90ef90d663218358a0c71394831542b865a59e273fc3811cfd1ea643c87a8930f16b44c3540baa1e40629f9c5d1294526e600f89b8a74f215c9d3538ba2ea4e2a9e9c08d27a54e0e0cb9382a60f43c49f946bd8c5e1af2928c39924791efe3df9250a60317f4ab24f2d8ee23cb2970c1c328154b5643b94d29537191c54d528580324c0290fc6b52509485e38e93069fc73fac7f152078c6236828e9c8532c1146f63c89656a21f21dc88742bd857a107a6e4c7731b9146662e892d4a2df1db49704ab78c6e2ada725c3b31c9544f622b96849b831db46e050198d9a5632773c88d22dd39e62d7948281b317f406c43cd879a39e230fc61f243d396624c920686a331dc4918c5906a223fa6b1c6f309a3073c3a24351906a08d611a8796843320d41778796831b20fc11c879682e71bc4771412d825a06b48fb817304320632141cbe317922e1c7408b50843317648fb92f10cc6189431188a5113e0b0427785a10aae0d446b1903b26c604bc1d48b35050609f43558c7f1152086417095c7101e02dc76e43518ed243b476e80b706a207ec1994173825a05cc0d6818dad0657220b9d57702e604b497894f1035a57243b4878909a206345648813104e0204a2344d18ed21e1c26195fd25e253c4aaa84d12cfe222483044d18ed21e1c26189f10f1212e4978967f09a242f4b0b8e5910fa485c9b1839d11362b2429e93330b62466272cc32b23791346b3f8ec714d258e4b39418d874e3b9a096c1ad025a06342ec86670c4a188c80c84f31cb257220c6c173227a235447b88f5025a044c8e9839f035a2294316867b031a513ca1584d1178150ae09691d3073e06b4452867b227a23d40b988d511ee044c316818d2ce22ef45dc8bc328562ed2266c4110e864084a58418d981630bc5818b4318662f6c6108bed10521f0c26e8de50b8213340018df90dde1bcc520818d062e0c4495352f7985e51043e28b7ea3a7555497b91d2a6bb22245c552f7a27a235447b812d02e653b4725950b1d8e29a45378919257e5724a238889187e539295fc9a117962e245d092652ca249cc6c68bdd01be4692096c12d25ee176435586a92876189495f862aa5ef555489e88d511ee23d4abb81732cfe4bdc09696432cea51ac5338a6f12324d72b3ac4112ba54d769ae839d11122e3c5c29659a2ba2d929aec96b11122e3c5c2915d16ca4d74355814b1b960efab21c889169155de0b994eca5ef44f447a81732aee4bdc5e35577ace605cc89e88f511aa23dc725957728d629a44d0906b2c7324e44449623971e2d245c080eb20b555dea078c0b17fa2af45818b6317b630845d881d71b6a0ddc4d289a112a624fc72189c1202a377c233846b0bce032c37983e7062259daa96c4a70ef14bdea078bbd17722d345cd8bc30de23ba47995269aaee2eaa835cbef17962d4c6da8ba0931f22c40c584068a93503c5f98bef17962d4c5fc86f124d23cca096d13d18fe1b4447a88f711aa05cc0d685492b9204b483280812c72513ca7684d117825a44b3a44d1ace259f2096d5c90a920cf489e8c7f0d6623d447b88d502e606b4342952d0c12176497b820b043a087ca76950b131e2f045db8bbd17662e0c5a68b690c8e075c06683170f8a13445da812d16191346331862509a2188a4c7d06b11122e3c5a48b85131e2d94208942caa5b503ca76950b2a5a518ca0794ed2a5a2224b3f5105a20a2ff2a96cb8b171e2d245c2898f0de249a22a4cc7f227a1b4447b88d502e606b42a495c92c7253b4a859447aaaa392c7638a6914de268448c944724ca2224a96526597962e249329622ac730e9c10f87890f1e1dac87884c8a7ff199c452454982e644f463f88f511ee23540d695c90a924bdc10f83a929da3cdc9ff8bc117662e6c5b48bc32d223d1473f53ffa9da542c7258ec714d229bc4d08df9123258d4a22969118ea55c444495d8a5ef17643c4878f0ed6350c33186250c4613cc72c4549a81e1524b3f967329da22245c78b49170a4bdc5c0513d82e606b489e93ff19fa3e7c450889f06d622aca7886d118fe572445683e305be27c43c7876b1a86198ca7695552cfe2224ae78b9316922e14b4a8b94abaf10444e353ff915605cc0d686d118fe572497888ad29e20f8c16f89f10f1e1dac450889f1a860dac331867b0a92392cb3f88892b9e2e4c5a48b8517325a4c5ca5105910a30a27a1d3ff17f924465e688e1180115265db8bbd17722ecc5e38b4d17360d6e378891082e723acb1c8f4311d623447459639089232a40d688a126c60e747cf8e47113e0d6cb2191730cfa169c2d6853902e622b42a483e313e221dc358814b2aaa575c47588d1081244144448b8f16922e145b2909322b905ce6d486d302e5441674588eb11a245cc2d6840917e62f2c76c8b8916a642c42a489bf12d627c4a588877220958e60d688eb1d162344183965925e2112c6d486d118fe0af445682d92c7220244f895c8ad2f))) (q (q (ReplayFast.packedGroup 6 0x306aa43cc2318522ddc3e2945e9bb3542c460454d8ed2155caa290991bb2521c2a686b102e2541a781c7eb1e05588e3c680270f1115262a49672a9ef31fc157950129ee57be35183dc80531f0c0144a05a3a20204a0745498a9228148e451098d664752502c88d04e2572453d8a04a11302840099175162a1b247464ed1a2121d2a6c0c9df211224ca53dd675104e46f43b48a7b1022204ca6082af056e3202502c88d04e236045348a0517a259d45ed94f11b7529ee3b496750fd621bc3c384b909863b4499c8a7a940b152450295cea59f465c15d4a05911a09c4b3a8d8114d25724446827129e257bc5cc86f102e6230497c8b9508122e043b48329217a4b3c93a898b14094b9697287870f1e14fc16f82d71b821dac5608038abd3104c188846aa2fb17048be55e386520d8297cc6f125f145f67f888749b0324e42a495c9111a09c4af195ef171e2e6431786f120b64adc30580df170e134c3f58d810f8a2d948be962306520e74b3e95e92d2a0d8c12382430ed610fcb3b8a049b0324e45c786f1256e2e1c5448b0f1bf236045b2969b16920204ab8569b9bf218bc49c86f10c16138c272905b01ca1c1480187969b0324e45c786f1256e2e1c3f5862f0c16134c82d80df1bf245f46c09622a2fb0e9c025867b1d6645f429e81eb0986023c2e5569997da02045d85677a46205c436980dd017d594627187949eaf13747ab404980920482af7c8890a91578e446967504e1418e391844511a11526ae4888d04e22fdc83189c1148229a4b288bcb17e623a4af18b6f0f8a0c5c43a831d0a9202045d096752bde2ff22a4cbf3179623a45b7831710ea16fc5c4877b0d0a55bcb3a83ef07e215245fe55e397e659dcaf15063a0c622341388bf72ca320c4af1d67517f9418e4d0888d04e257245fb8b8917962fccb3a8bfd2ca22f743f595e30f8a2dbcb3b8a6d14de390c48c90630c5a503c1d3808100962e841b68d6d262608a406f93891d665a4e04681eaa0c71bc449c89a111d22b8c5918a9d10e6182c8318b5309c60204b3c8ba090e723a41c181d70e9221cc236846b07de0fc4af8c41b2be159de37888e91e6659dc5fc55e3ab9222341388bf72cea2ff4b288bdd17e61bc46fc893913422f2c5c48b23153a5a4c5b7911b2d2e02045a9940f0f2e1e54382860f0462578ab4bcb6f07022e84aec8d6cad275724446827117ee59d45fe965117ba2fcc3788df912722f2cb4b8b53281e1e5c3078ddf0452037cb494d819b0259f22a4cbcb17e623a45918a9d1256017c51a8a13104a1b043fe8548ad2f2ff46fc89a117ee2e245918a9d01022e8498e879509c659e2b4ace83073a57a2b49d67d17410b9e173887118b2068c3a446bf8d7e5a160e9874488bb29a45208a1d08ba1d22b3fc1cf0e911176460845d10e9458e3178a9b22c6183ab3ec3291b9959e620b836d27f559de97d88c117421024194839d1e264b3c93a8363147631fc2ab9263007559d6475852ea3f32dec1c0926ca35300dc01980352351474e8e9833102e247e2b38c67b08f71fc423d51d390a60ad48e987750abe2062b02c4432c09595e1b18369073a095aaa8c36d134224e48fa921b068e554430554659172209c7b852758eea49d295fc3751ad909c613885598ab22e5a147c293051e0bdc12d4cdb83ae0ddc6da8dad202909c69788270954f03ac7a542718ab22e4c2ac8b830ab2519466d8b8b025a2a9ca7886e504e22e645c78b8516ca1044ad096712b9229bc0408da39232351e8ae8b4884e32a9c09694f10e5a3ad41ce8a3b0dca2e645c78b85082256844a6862f14d229b45c389391c864afc3f8905b0c162d2406f84d303ae0d9c1b18749045221e419685b71b46351cb3384b90a7209c43c5563994d224e482d4cdb8ab2336c5c54e1396d6520c5ce4cdb8ab204b4a328aa71c9653c43728b99171e2e148308b81129a18bc7098b8716924afca234aa7825a2e2c9e286e50e421c8c4758aa715122c3c5c78b85162218bc8c691c3172a484c66d966916ca2d243e283171b72139427188ad07c62b344e089391bf2183c63a80e92c3703948014aa7a78a2e2c5538b8eac13221460c559796b63b345d44aa78c5e2c3c5678b8516222e041718aa716ca3b345a48eef2aee2e1c8728b909d9b377c6f78db499b71fc4924839d114a2324acb867b048e0d9c1b0832d02192a9e3e283171a260dd44d189a513423544649893f1382336c5538d9b1d9951962ac8b88a0ef27f425590768ab31564a3253bd87364ef22acd1f70ab155966f78f228ab359f49788558a30b10e48c254a396c6377c5d85463801e004cab24559a8c6528c4448558a57f19ec02587f11f061cc40e081b71d653bb600780130022282a2acc6e5179653442ac8bfd08225694b3f8a6914de594448c8bdd257e435c33d839f1daa2dba2accbef17961b944758eed1d42414c18e8bdd09ba1f0cabb8b6f0ab20c5c7cf8187247e209c41488cf17f2111cb0d5577874e38a2ab2c01114a93bb64758bcb07ca2fcca078b532aca075cabb956f1dda2712ac6c82917f155de1ce92490cfa228a924c7f1249124464888c0a9ddb22ac7218eecaacb5534b4b550f9efa1d22a69c8f919e1421e4139086a94704b4a3244558ba61152996c01526591df6327877ca8570054a1547a986621ea2a05c6cd2815516e38f945a9373) (ReplayFast.packedGroup 6 0x2fd2193d50b064e29948e4432798462ab45798bd318322e445ad87950c8e21ca120c5d90c4a5a9c59a810b0d621aac04792ba800b037400e854d10b253c42a485d906523a0c0028a030da610f473786212732152436986e5009a17647418241064e0d5c44c852e9cdf37c4101836886af14ec24e90b2864f10f419488a52bc61ee411482fd07b20f8ca14832717aa244c5eb43279036542c6158b9529321e5ca4891f884831524369843d0e36176474183290fee497444f88a50c4e09041ab88b107fe0c9c18482072a592b0660e8be916be1df45bd4a7b9a6a30646128be516ee374c53191b0940717647418329287e128c7b68203040e280c27995db2bc20f6416e83269407176431283290fee5a9444f88a511520d541ec40058a92176474180dd003a1534a78839d114a1ee43f8834b0da650fc26984a31eda28ec204800517ee2ff41438bf8800b53c49cc80052b611b4e38d871f0022516a1a5c329087a4682002d50b0bb250fcb5284d309461acc7b68a3b081205240029425050f53346de4005983a2e545f4949916be3fb432184b3019a00120a4cc23184a3afc6de40dd803a153476c854d003a53c42a485d901ba4194a43814921fe1b9483294872a920a1c7bf9306850f521ca859549103630ac9468b7a829343fc0a495492ba60a061b6837516c90526aa495d3082e189406f81490d9258841a54149aa16268475e40dd8a9a00742a483a727fe1fc4a7b8aaf10b2176406e88790292129c24e84a30c4656e47b581fd048331fc34e88a9054e0f7a0fec8b10b124ce20a4c87929e24e64ad888590bb21de40fe820705021c6c38f801124ba189c06f86d3029231fc34e88a905f2465a0a4c6af1dfe05a40f48149050e502412046d38dca376453489a10d4e0f849ec92c908121b261b683468503176431186252d4a140c07f88a90122114c1ec40dd8a920e9c9ff87f129ee176443e832f1eda037438f95b9074e477c3698c7f0d3a036c0f48c9d063653cc140814881bb17641978f6d0c461894b52849f09f203fc8ba86d118fe39bc358831b07a647a200ec54d29e215242ec86c910f21dac3b6801d1eda40ec73f817117ee2fcc5e58b8917fa3abc53d86e50e361c7c45c946314d229bc4d0891901ba4b94b4b40dd82e229ec38d871f28c62e245a987ed1406227c5d092df082e372c797401d8d921db43b588790a9a15242ec862d0cce198c00e80dd0da231fc6a19339115a2b0444b82d70f1d03760b885d91916498c38d861b0ac602fc03780dc949b087c3c74a0382e217641ce81071cae02fc21e843f01ba1b4c918401da9e228545228a23149a27fc0458089010e280c505801d03ae170437289578e92255c7714e7f8d921db43b588790a9a53c42a485d91eda05c453d86e50e361c7c0078e7f25ca40ec1d48ad1114a4fc43dc80df262a2e646178bdb18422ec45bf8bed16c60db41198643008603348f253159bb229a44a789a115364c1c20b8f45068d40ee3b585d90eda3db40b88a7b0e361c7c007887901f64fc405f8f370fd6414c09c92df24c63a4c2d0903aa5cb05c42ec9065020e10f405f83db032a037273fc5490a9a1b243b585d90eda3db40b88a7b0e361c7c00786e510f21fb479a889f06d60e741d38e7f25bf31fc45482a7158139fe0b894f11162100406e80bf01be53ac6ec8e7f14d12a6e5c08b9d174e2a6c5a54e7fa5be48f26eccdd91cfe3dd296fc9a12626216a73fcdd91dc6541253dc5d90c461894b1b85a90d611b262a694f10a92176443e8e83065e0cc43648bf717962e245fe8a551d5e2e8420b836d1b2257643f696b08d9315242ec887d06620cbc741854d2d5629ec33193150d9256e437294f123be1acc63f869d193a1024a758dd925ca29b4b488e431836380c5f346c986620cbc50a92df0d9227b45118a4d13fe1f1473f53158cc61764b2f86d11cde22b444b8787295e13243588497298929eeb5585490bb23a0c43e8331065e1534a788f6d2d661b94adc93150d6631fc34e8c9d14f610241d48ad1114a1ee4a7592e59bb229a45368df91c8642ec91e8e03290a2f9a53dc5490bb23a0c43e832f06625acc38d93150da2172c7b68a7b0fd612e497253158bb221f4198832f23be3db2983cbd516d6505c5eb4a7bad5601442a485d910fa0cc41978f6d1d065accadc86e50a9a53c435986d10da631fc737869d01b646bc15383dd260e0504204836b01be29ec6108ca7174e4c546c84a7bad7237646178bdb17622dfc5f68a7b2d220d1c8d88e6313455ae65348a6d1342390c1a38e03173d477e8ef96b791625ad62a99338ad6717647b686230c4a5a9c24b849f01fe1e1c35486b10da21b4c7378eff03d222b444c9306ad5715242ec887d0fda5aacb58d6ad2d5f1e1c45884bd26715ab678d8c7ead57222496f56a9892e1e1ab53c5d90c46189424f8b350d6115362a695c8844f0b7c11356a58bb2188c5a286a8ad470bec1484cc38202330a832c32920ca04041cf8ff50e36576c0d956a18bda0d92b4fc03b007a0d92a4fc5d9065e0cc47b68067293e38f2a7bc6670bb2419408092910e364974313454d8a9a1da499c94f711615a76af79500ad37227cb4ac3a50cf959de58896659112518a2a6c98b0ed2155c2a69489213115269788548a4db2f5ca4c926caa5b0aec1e794770d5e54b443e5507acca)) (q (ReplayFast.packedGroup 6 0xf43d9434b873a0d2a901c04b074e51328fcc1250eb947a646f8b9ca3cb1dac3b6808882370cc408d51c9a85e30928d0c0eb169d43fe3b49500800347dc00050b380e23202854c7c3050d422e43b87868a930e9c79a443191ea14ba096c43111a100062a480010e3a59d40965065a32a121a000d2f1000140ee55a8afb167631e27facaad15e62ccc63c4f95807e00ec3154f4382020e7cb508ff49e3f2ef4b478bd0922b1db448a4ee1aace0f7a762c76b0eda2952711c10922e9190e2ec94c50d61153619790a8819b03340914005800a2f743238b50800b190c3278b52800353b4000854d000a04b437294f114a629a44d08e229cdf14f429d85830b95388ea788e23239220c4a234e2397ee4c149324a9b832a22c2000c54d000a04b437294f10a92176400086630fe21b4ca768a5314d229bc4a789a11bf2246475e8e232cce2a6c1b588a49c4700142a6854900021b4ca76812d0e3e1c6c3728f3706d6388a54dce6f23922994269862701be2a6c757c3471f925612711cebd29e2294c537891914da390c5348e231cdf4c145e58b53171242c45db4e239c46191cb214e239342253ca378889159e2e0c5c28b4916222e04711921903ae0b8c21383e72a1d294ea9f8a529c472e0c7ca8b4894a73b14a9388c08da71fc435fc3a727fd0c9eabb95c880031534002812d0dca388c193862d00021b4c002812d0dca153471183270c5a000488294f10d7e22145fb930517962d4c18e88311182075c78f46bf984659747a18b5a80031fb47378ebd04ba000452994eb04ba000452994f11ec61afc5368e431405294e5e58b5306ee2e8235fd4f11ec629ac731950b009e097400091c92cda0dac3e180291dc2244a193ce230a9a1524002812d0e3e1b942ec8eaf0d7e0c9c2698627021635745298edc8d7f097479a836b1d7a0006a7894ed1ec629bc48c800117962d4c5d08b89176e075c6c640019ec629b47218a6b1cc629a44a7950b2392590c32380010d7e3eb4501966d0f86170440e80291226255c16682e503ae2492501ca0317ad3abe0028e6f0da600147378e23025a153437294f11d5e2f1c8288c2f17fa2f6c55e8b0316862ec45b18bed1852075c1bb86470b821d2450e8a251342277448c83471caa119c235882101ce136c1f48ff09d5f3abc5e58b5317420c745ee8bb703ae3d643278f1e9d5f3abc5ea953d17ce2d740eb8a6d0c86483a757c8311d5e191c4428f4397a62f94aa081d726a93abe4428b5a9cdf1fb4b414e238a92199c36ec3a71e6a5722369d60917e5146e28d8e23104626e22a6c005025a1b942a4854d0dba3abc33186d305c639bca768ebd1e860dac56895c89e8753c442d8f4317ee2fe45a98b89176e075c1f295d69e87542ca7891c9229a29ac5368a6f1cc6390c48c8f4308222224b2c8b489e872a4456b8b69169a1f1418b915d03ae191c35f8875252e3bfe20d8f7c9cdf198c2ec8101073e4ffc737852b0c4d3abe36e854d0a92001409686e51dfe199c7574eff8dba01442a68005025a1b942a48e6f1d5f13b4a788eaf185e2ff45ed8c2116fe2d8c5f68b99237a010c0eb8647019a46c452489550702048a757c85b1d5e3af6ae78bf29d5f53c47578bf717f22d4c18e8bdd03ae193c4ab4eafaa1613b4a78914d14d629bc73189191cfe0a0c44491b116c939fe5da91b116d139be080839f18f750aca2646dd8a921b743318a5e8dbb0e742a68549000a04b438f871b0dca1b74333861b009e39bc3f68c7a9cdf35ec123908b06cd35ee05093888dbb0e74002854d0a9204b437294f10bb23cd445293990f72542c36e914d14d237e43ca84d30c4e040463dd4f1273245345368e432cce55cc40d8a0317f230743218be88a9b15242a68663000a04b438d95c90bb21da476e90bd21320cac2af8f6c94bf0e7476a4a5d873e4ffa2a6c549000a5724096871b0ed25a0c76e9099030e0cac34d878d19020b7c45844edad222de43ed8be68483105c6c840dd873a38a200ec6b125761aaa002c54d29e215242ec801d299e001431686670cc64e64a8580dd04823d0ca4395071a6a56c440d8a5e8483152433186dd0cce18b412086e51bb229b47218a5c81bb53c42a6801d0a921764a6780050cc64e6436e86670c5a21641948e8301ba34d476c84ed2b621b9438d861b0c3a2b04489822906d2576c21e95b90ef113b62a485d92a161b7444284ec94bf2fa45af8b7b1fda12cc63d91b089db34d45e98c1916ee2d6c5f2804303ae0e342e091b100062904269894f09da18aa52ec61d2ae6280c4428bf316a60c740eb895694073074a4c8fed0e9118765e98c19184a2d6c5f281d70b82255a120c5490cc6199c31685d9299e597c35986d118fe187499c84d3048118769ec950b029255cca1287bb0f2a35ec30e8417050d187660e94991fda1d2a0a4d50b18462f4c5d48be5082e1f0c0a442418cce198c02794c50c56042c04681bf07ba56ec52f8a5d04b6480a06ec5d91d060e741a5824101ba1c6c38f861b014259f2120c6630c3a4974251967d0486022a06ec39d0696176474183290cce198c027862b021245d406e854f094e4ce40458243040e4e241ef88970d4622aa06ec6a90b6a1b442e740058a9a00742a485d901ba001412086e50e3e042c31384d3064f53c49cc8dd914d229b45378df91c8624641938bf714ca) (ReplayFast.packedGroup 6 0x1dc46e281fcab8723ac44f55b98e421c8c8ef43fb8ee20d5c1fd55858d9649840138f16aacf075423353abab864eaa752cea5265155260eb8b5aa04b1d9c8125541a98a494aa9fc447268554f6195941caa5b092c9c4550791d63eda34cd35910aa1e9c9d78698a9ff23ac6d354f78652558aa79c381168d533e2e994fea99b1c843918012a99719cc2a454c583d2063c0c98600a987005c00c83331e9d35ee6bd907f2d450c6e154831b061152260688602a8ef009c452541b9c5a1d22985c4dd0b8248fa983d11710294b963398aaea5bf289c8d8524b8ba61814a8d80d7094e492a95dd21507b948be33787f1113d276e2e989db15250ede3f583b69eaf18ec3e28f5688e31374974823308e14786427922ea3bf140478b50638f121e1c110807109913d86125839d21063b2a7a8cbb50fb62da26e2d25b093e3c5a01ec03f007a0224a4a87b50ede217a387c2b10e1e23ac831470f85620004387871d0e4237143f28ddd1ec23d428e5cac117ad377600c80110a02215c6ee4f5185621c3c0008dc50fbe1c847a880130142585401f9105a2fe4ea26e2c2b10e1e1c840008f2d1b8a3d860078f51888623ac9a14f2d8ee60cbc008947310ae4b926e2c2b10e1e1c840008dc50ece5254b548f169b8b0ac43878721000223ac6e28443268537160099615292a35a640d8b308e1f0ac40008e551e5a1c3c6e28d690021371600087df056237143cf8e8a9b8b3cb400082b11caa371400989cf2c2a212c9d44f2d80020ac472a8d69001d395622192dc8e1f1c3c0088dc580020ac46b4c8551d1531feab78bf28e1f0ac4000870f0ee21d9c5988089011630de40d96148e1f52541ab84a525ba004a1abc85509f61eba097c76710ee13dc33183570c4e2294097804c8d8f268436446a188a64b3a158c0010d420ac2352c08d010e0cc49674431ad2a2282158cd4f05610c0e2d785b30f5d0ac618180011ec2506c2188019065e507476e86a5056202340e192a510be4b9461b92de8863506c18186c70bbe17642188f508d8f0004a0d8f6106061b9474186c7011a1c3c0b781c3010e53c46b4885f1b8a47843ef87e509a631fc8824d69a57635a26e2ce8306063d84363871f0e1e53c4000941b010e0234372885f262a1ec426984f1093e09548e8909d2d5a1acc63f8c0b18423f6c5f64c7fa846599c53489dd103639545fc46c7800221f4a0d8303260e1b1c218852f0e62225ca4f46c780020c0ca0d887d2396530c3638731275a3cb4ae28dc5193a0f7463f930b26713716a0d869d23bd1b1e47a86c71b8a4ce41e6930b8aa61aba983d495260e3c5c47a86c7093e37141e686ae8563004415883e1094a0c1c3f285011bb94c1e39893ad1e2d4b3e96783e085ef0bec17b87b08ea31d443aa889ea4ef0bf418087b09ec30c0c00080911ec216bc2d987af0fce49dc43e8e83255149de048808f10f65224352825124ed432e5c88c0317523c8c5ad4e8798162e645d88f2316c5367e6cf8bee9c7f20ac5f44b05a08a30a253dce8716090c0e21883028d5b2f445d3921b171d0c0e18180010d431d9cae44521874a2b92181ca7b065e21f4181809f0d4238fa181c52114f60004197887d0606024404784531ff21ab41e486a111611ab671f86ac9ff316b42d48dc89c7f0cbc3688c7f26720aae15583de94f714841819489283621f4865808a8d632f6c7fc8b7e894b3c5c2f68ca90f610c0e00083030ece38fa181c5210002506c1818019065e507476e86b11c7a12943f387df0fca1404aa9842f14f51296290800106060cbca0e86b11c7a1ec42f6816f094938f6183885e894b00042908303065e507435881ff07be4ce436884a52b911ac6985869f11610c0ea0d94c5060621ec2ef9477007600f404392f10a5e114c44c83648607506ca62887d1d060f4c3588e3d2396127c983830706061eda71ec3d125e238f4409808723f5506e2f0941aa98b52542ef887d07a61ac471e849f2629525601e803f0f65395660e8e551849516e27a930e98bf13ec62f544791ee34faa1fcbdf17c63ccc5f44ecf9d9e01ca04fc8f7013d50be89e8240a82f22245c84a7ba9e2472442d8a7b26cd4d564438c2894f720ac40d940d14f54c563d987af060a217a932c7e704921eca71fc76f262a1b4471f9264a62b00046459264a60f217c8f052f990562fe282cd05918414b963d8824f03fe532c99452df8f6e554c0ff94caa5771b4499c8c7f055e5a72907c6f1241d4a46452852905214a161ce8f30a4cb1dcc3b894948a431484ae4520f928e4be272ace5517d13c5e3d9907f0f5d190e3f385011956483a290c0010ece1f7c29085d92522245443e83311f2a4eb43d987af0c864a1412485ad0abe217a663c5df0032107ca64452180021f7c3b38f17251a496c048876724ca1484663525b8b5a16a43d745218da231fc99c85211d06496a663cc8b0d52177cb0b8cc6a51b1ec42d887b2a4cb1d9c9ef96ad2912322c354855d2c1d3c5e00087df0ece3c5c94692bb0fbe1d9c9328c7f0f0e148425c87a910f94aee297886f24ca22a456495ef102d4a363b396ad24cb22c43c384c326713c5e00087df24ca3c5c00087df0ece1b4463f85211d0621f43c384c928aa4a1278bc76719161e243c396af28aa585c3d944a58d5a3c5c252526580021f7c3b393df2d5a322cb57920f8a02)))) (q (q (q (ReplayFast.packedGroup 6 0x6c46286cd0e1a1c74a7f87810aae243c340901921e62bb43b488b1004e276e0ca86a2921f006ca7f80a50dca1c7439087230e1a23143c085570abe310c2e986a7121e445c3b4887d2a4622fc1968c41131e1f1c44a8883149e493c5c5498f91062e1a487d13701a20354039903923991e06728947c8d4f220c5c94455918a232436687230ba6474c918854d299a22fc43e8e7b102a0f3c357401b80360fee46a8da6857b0fec615401b83120af400d80a529fe174c36686ab02221aa45ec8b4508aa5a94315865b166a06e405a86a72c9a445c9f594ae8d4f174c36686a90d560b14a949097226d11565f58c2d0f8630c44148c1f0b822cfc57f8c43181213746f2881f103a000c5178df90542390c5208511005246c42558311137244dc3a48f73212e1bcc08992a687f7301c5f487bd18490af636683fb014a174c00d86a9168a1aac15e96a50c56196c05a81b922ea2cd48e091b50b5a52041628c9b222e593215ed4ff0036029422a81ad027a0af425588832aea2e1c5c58b95121e2e4a351c07311620b7c3c4445580360fec2e986ab0d52322c0b791b5292e0f3ca0483d92672153c92b43cf879e22c21fdc0910b9a174c00d86a91d26023435580a529fe44dcb0380af28fa3cb48f280890f1a1e1c10d87f88583073c7f842bd8ba62a4c2ff868101a2500c3c3401b8d9a006a0fac4472779006e00d848d29fe1c743868c43014a502ca6b868103ea12ac15e8beb181230c460f8c2d09ba1f0c2e08d9d1bc90af6a7f871d0e1a310c37280a51106572a0fac5d31526546c06a80d12c161dac3b688b11d6e4e3a09fc21d1995006e246870d1ed61c7405294ff0ba6369c4648915027e12ac81584bf24c62854522801b1472282c48789fe827f174c54985ff0d02034479681fd292e022435392ce822323bc6d340a5814a044409f871d0d9a4f8c3b785d318ce1aacb0f81bb004e129209fc84b0ede1c7472a8f29191e4e2a088c48d0ece029438e85d3027e215442b81f5057a0fec0888787058217dc31243fb814a123409f885510ae07d438e82bd0ba61e9490b862b0d464de43c042bd8ece174c43e86a90d5654a467580bb2c0e4eb4ac041f58ece174c43e871d122a0cc47ca84bf197a1f8c62f413f891a029409f86cd1dbe1d9c2e9887d0e3a1aa435581f52c3e06ec05d938b004e4eaa09fc2bd0d9a04fa15ec71d1caa174c64793290d9a571209fc5d30e3a1aac3548e551d49029622a86cd014a0fec09f93e3057a212c3b785d318ce587c28080270f5d04fe05285d31906212c3b787210e462bc409f8f410a02554c01380b11525115605283fb0ba611549f182bd28ae4f8c366961e88ab1c843918ddd014a1dbc425958529fe1154280801714f51156a1b8f1682231d9c92d968c814b12343b38111014a0fec2e986cd29ae1aa422a925b1d251e7e3eb8be48d331f3c613448da9fe04f69648883216904463668111004e174c3b3887d014a0feca7f86ab0176587cb038a930bfe234c0b187a719d6021c09e866d01ad04f634095ef027a4eba22ac5d30d56581c0b1960a83eb174c3548091011a3a4cb0341118d9a04440c4c8ed1b4d0446a7f85d3014a1aa488b86ab07f6369c80c913711de4454b0f8681015e04f40c4898f011e234c038879f0d323a542b140a5814a04fc3668110827f1d9c65e84bf2b71044605281110e461c8422a9328822353fc38683fb28161a043908c370ee2140405287231bba1b942f2868510ae022491587b5014e034411485ed0492094c89b89db119e014408884ab0996059c46a856b116246bc1f1813f06d607d485a42999cda12ba0fad48d1a6a310c44a8a57149e296452d8c6b1262390c48c93b31b8a277c8b48fb12136246c2469103215a1b045078a1311fe017c14c82d103e9426e5e48b9f095e2db26e2cba71d5a2f4261bc0a50e461c841fd85d32b723c5c6e284972bad029636687210e46377405294cd001e285422a95850ece30da22ac8c51b4d029639087231bba1c341fd94ff21361dc43b3802708aa02240528a92a137215c39087231bba0fec2e9940b10fa578484d95ef117e02c405d89daabdf005c19955e18ba639e424b849f2baf546c89b43fb87f61dbc42591d32b0a3ca49f18445139d56163908723139d54ae22196190111317e2e98915097e004c222816f206a1e321fdc3fb004e317a752cc8b02de46d4a954c5f98be1b3475283fb0ba61aac645952ba92e21f43cf940911a5525e19788be98bf3a9472a85d30ee2317c009816f0d9a1aaa752c5d30e421c8c6ee8ea50ece21f41989497299a22faa4bcea50ece174c43e83310e1a1c8c3908ddd1ed6022436684bf1e5b22c4b5a81fc9d4b0fec01387230e42377475294cd292d3a96a7f87230e42377438685d30d9a3a94044817113b602942ff4ea5a9fe1c3436683fb0ff63dac3b8952b093e07f21fdc5d31d4a4ea479683faa7531d9c25f8915275221f21fdce5528ae445c1fd4f2d9d4a1c84391902b1e5a515478b87710ece561493180892652231445555c58d52322c9d543578ee20d5a752ccbd1d494ea619894949d4b3a9472a85d30d9a1aac3548c8b02de46d49d493aba4b61dcc8e053a99e5a4ea4b0a4e7783be39da752ccbd203253fc38686810d9a1c843918f2d0e1a174c30280d12b8a3a9446593aaab8b3dac46293290112) (ReplayFast.packedGroup 6 0x4c742719679172d30e600d88fd1b4e51221bcc13d0d860de43e087d717ce30e4892941e9873006c47e8da7283d0de63728c390e1222044418f952a1637645348a6b134237e473191431f7a2a745e58ba117ee2fbc20b83792ca24c749fd4fbd8e124494a1c4f95803630bc6058bfd237a028c8928bec9873006c47e96268d871b0c3b394db0036174c6d386cd11fa1d4c9db940b098e4fa401381690d451b0e61c86c30036502c6d3875311f91b0e7ca86c3164a1c2436185d30dca006c9db939927b23ef434c942314d236249d99415184e2f4c5f283790c7a22527dec4c126753e5600d86cd2831076e0cf817b03b53dfe22088d0942b004c007801114293dce22388d09ecf537c6bc4f4d90ae2332353cc7d10251a6e24f85008037006c34d800111d61a9c3ef8767246d2a2e5f78bb717423bac545906a9e8325aca584f2da6ee2aaa794d2df1c0900760b7801c9e3f2f545f391b116f13b7e5bd881b16ed3a9625585ea8c8b57fc5a9864516b13a6eaa68dc49d2b519ca224e559e3e306a6eec1ff04a937165f98bcb171242c45a94d9d846609aa61bc9271246241c61b80ef2305356648288d10892518a6a6d1d9258133ae16b82ba99b70f94206829d2486435a665cf7d10e931a64178fbc98cf31441258c5f277213aa62fc24b27b5311601b80330c222b9a61bc92f11fe03bc8944ad98fae1f645b64a7d83ae2d4253ac773048a4a323cfc81b17d11a663cf869917d529165de8ba708162f423cfc7cd0f3d1bce379913093cf3254a4149cf903a45f2404c3e718ed1fd63b393448f171e04b0a80a122091e063ef87671e2d1c8e3b787e723c11c8693b88128e3b306c3e38be28d973dfc5e946a78036572234ec3e515851a6e00d9449003653622e2d4550f0d158e3e087d717cd149e5f78bdd14ea2fda283c24b265509ee338917a8313111c126832b06d10296587913f1615006e0c494ff014a006c26294b3014a09ec00d448d98322d6c5bb947f159a2f4a09dc8531025029636680a50276006a22acc4718822e5a18dc7ef26a50bd622393c6854f550c9688b48814b1c8c390871d014a006ca7f85d30d9a406489b862d0ce20a9ca8d855f05ea1c3418d87691536582a18dc9e70b42030438687f5063651f460f8bc517b22ebc6048cdb16c10c6e38690ab07f221f440488b11156065490a84071192003c123831a87f302c445f42f599061dbc42580b1117e273caa985270a0d0a9e22a852e814b0fec0c480a4850b17142d4875d026a14da052c01b29fe029426290b50036029413dc4c528f90296052801b0d9a04ee2e995f3141504462219534814b029424686cd0036131439085d31526546c09d80170222158a09dc01b0e4204ea08dc1d706ee4052052d4ff014a3a6c221801b091a13142e9811b264e1b2c34e82852ac60a9c19883f905ea09ec9e1411ba9fe02945cb8e9b0886307c00d848d098a174c8348a93023618b433880c1212e0bf45b0869b066202b477083e329fe1c7460486e529ae2f641c181d706d22ebc80a894f1382287453e469b8ba630da052c6cd01490bd634d801b098a110c8f28ad90f0e149c66e4285888253da13dc01b098a174c338860301a21a6c391871d29fe110c8f28ad9189633743f7852b075655020b6c76710f904ee2e984c5152641a433890970d5e05b43c0924b00da158c625878d00321fbc11040a58ba6123400d84c5152641a433890970d5e1c74622872129fe535c6d388c9118a02947e181110ac6005c00c876b10fa0ccc35390ef299a04ec12387c1105208a47c68d59112904ee2e984c5152641a433890970d5e21e4058960b0f023d34036856300320ccc15f836706120ec4142827b0f1502962468da71192006c2628a930ba641a433890970e461c8448a80a5299a003ca4b92ce814b43bc00d848d1b4e2324262811b05ea0bf414a871d0ba62a4c8348671212e1abc7e189e729ae16842a080c1188a53fcaba8c5f066202b41b48c41075a319c5288a5714b204ec5198c9312a6013429c87b9148a02944034c67988222544418c488277131454980c10ba641a43388c450275317e2e9848d186f006c8348671098a2a4c578d21511610296b1f8829014929165ae8b4b29262d1a09dca5912a631043f78291008204ec4418b8b169203ac08f411b82362912576c1cd1ef92b6634e93272b7654aa522c5d30bfe2a4c33890972575141e2838d4c93cf127c7b34111822254523fac7f5009a14e23c0c06f098205b2283c7710ee602220b6c5d30bfe279c549413b974e2d2cab48b9c814b2eacb068bd4803753fc09d8a45014a141c0d6801b0ba61e0456c86cd083e1aa4355855702c605b4039813f14712b66a7f813b29651e060528a450a0e06b43c0801a8277062409d4a7b976a2efc3de8bb8827704ec522c5070036284e487930c9417174c86249ff98021ef460c413b814a141c0d6801b0ba61b3435581110d521e042ab81632c9e05b40398777116204fc1f182dd05be445c43e90ab152617fc10080d70276220c1468ac4921f1b3463447818ba61b34b26841f28ae131cb22886e8a0f141c386c8ef1abd141e1fd94ff0e3a1c3462180a50e42141c372801b0f022fac74d8c1f185a30248e9885309ba1f0c2e089990a2212ac36685d3226e406456c951b0d02155c06880d52a6202223c0c6cd1156)) (q (ReplayFast.packedGroup 6 0x5084529936684f3052435f8659114a0e7490b837f04f2330427988eb196223d42698d870e5e06f422784c1096e23dc46a8e6b1ceb4ce487783da9cd732c437282791982134c7354d878dca09e426088f511ee23ac46a86590ba243cc912871f212e40ac6c38e6b94a6466c5cc4a5394a629a45378df912323e1c7258e951cea39ac5c84f87977e29945e04e75a49e294c53789191c963a549258e6b17a51d563aa8ba69b0f527c99c8d8722390dfe32c8149114a0e7435f837f21e61b3486381c126050dfe0a486bf0cb222941ce827906d6485c73a837f0dc23a7c95692151f0d44a6a8591291d8f3b1ca9388ba9f0f1b84458437f84f2130473a9361126a134c8cc8b35096e23dc475807306fe4ab408280b7001e3e1c4548ee108990dfe59a80df04f223ac47a88f711aa19642e88f6d01ae180445493e705561ac4a8591e5134229a41bf8dd89f0f4d84269919901be23ac47a88f711aa174400a92ad020a02dc007919710fa1ac43bc8f87104e47944d08a6928b20dfe763837ea3cb3abc5d58ba9173a1eec9534e7581be23ac47a88f711aa19642e886e503824c0c085872f0c02024445484531cea1ac4529912994d229bc4d089191ce3498c757875597022d2c5ce8e8117351ac65ed8c2117322ec45e3905124e635fc35842798cb246d48f291708293485c47a88f711d619642e887ed0fe222643f3923702920404803875522e216bc79c9019235e1cbc713844f04f20d9a0a4c7b911ee23ac46a86590ba2052475d92351d3e45c406a80d101be01cc25d8f6d225239c49cc51298a9a5452738d1292a16268c4d08c9314d23764372936109a61e547ba88ba829323ac47a88f711aa19642e881490c4e188c06f80fb01fe1b9473893991bb229a44d09129a2522f4c5c8924d1751498e5c78bd1174e493620b86c8a2534b2440d93d92a0a1b245eb4e719ce23dde01390189ce301b47bb872f0b565084931414980e223ac3dc88f511ee235432c85d109a62d148ac9129203239c49268149273149369f3950109463db20a4d50b02924aec45c88bb249a2f443758bcea57729a46fc87952849493620b93d885570cbc1554e7180e2456491a8659168a134c47587b911ee23542e8936724c6542c73880190a0616bc65880df254e2ecc5eb924d17a94a9e9538a69134237e43ca8f7517261b245d552a791721d0c1bf4e719ce23db2931c5d129864f9c7b652378fce1fc432c92372369493e5b18b5d16b62d347258e6aa49b392c14352378fe21f9c8b887ed23ca041c91b936122b201bc36f80d71d3d48de2e886590fda1fc488b92250fce45c48f28109242e226447a88f711d623543728f550e5e024491b86010d661b7c265926118ae3a0c9cc95b1282656545368a6f1c8624649218283249640445c7524b9d02221c60c5243977a40445da5237820e013c06b806f00da132c930832300320894144835d10f948c67e890b0a44b43cc366909ea2e319642e89170a42f19642e8922f201a228c97287ed0fce0e748da91e522e345c465851e58cb217448e091d3811e07048e6c26326c14706981810b0c02005c36f84caa36b174430193c3015a005c8bdccb12b22189a89fc0eb0c76122a898d22519da3904056810521e61cbc7c185b304ee4dfa894c6730bae5222642c82119092ace49c8ab29c572ec47158c2ea22b27644988ab6a22719ac68d5105849632fa358cbdb07ca42c4358967116c543be1989496a18b082c19d50b587de0e0c18a846c92cf1ae4b4241d98b8242b43a481a103b2444c4b35039a67e17fa816c00517c619245ac501591924efa7dec52b00a136b647a806082373c8c31d8dad02353e563f388a09e771dbc743c7e71ec133c68f5824b26d61f9c0989388861b1194233830d291532960e0831e987310ec252472b8ece349c6288435195112a643c887b09510c7e395801b0e610a466168c751861055e00d81568493092418f82909447169c2d9876292f717542eb8a2292eb0dd41198ca51c09061e5fe8c0b19d248d44528d3d030d0fee5d88bc7173218241f2840b111230e41fd8bfc8ddf08f44ba897b120601fc37784df0c1530e65cc8e8716c626844e08f2e8eab196c629470b80362eea2acc6230c4e1c9439380b7007645d44298f3a86ff1b3436b8bbb0dd62ef21bcd63326d1060609386288127006c0498181186a237446f8c1f29a62f620c0c01b012623546789390827b235ca474093812604f45d79449003630d43728c311ba629a449c94d30bca0de431681810cae19c46048ddf16c10606316801b186a1b946188dd314da390c60f8b3f15721a145f585c103010de6366801b06f106060c08740827b024ca69813d29b1068e0d181a1068d04f609e855911060dfc3eb86c318910dfe5c085e50dca1a143aa950b229a29a45358a6d1b12398c721870b170e24a4316867106fe2252385d143172a2a243858b8e8eab17943728685172a2a245878b8f1ba629b472186c30e1719342e0818112351b0e6698b868ab3006ca3c41818e92060440e881f20590de6a0c940a81271b9400d86c302ae04f41bc8c31186a2ebc6168dd914d224e46fc948316fa3e543e18beb18721c24385912518122fec0498b610cee012c92687550a5e15627cac01b0dca30d46ec8a691bf226846188c2d17b249fc5d78b3f15720a1c61c87091812) (ReplayFast.packedGroup 6 0x1bf40748f41126d0b9e0c7938d04661f1447889a31aa2324c13282132c2a4524ab08eec807f2a7c37d8fd4805f00bc7768011001e004c58893d116221ccc0088013001e00fc01c87eb1cde19bc9fc402f831e4e340178b290f860b9c9cd88312ad50b9e0178b290b82063c9c6803d00362cb43738ab7127228743a081d98d6636a2017c011001e004c285818f007e1e044f7802f13da35a4321402f8022003c009803f0f0227bc050802f121a4e6a017c1d9008600440078013007e1e044f787cf0b82063c9c6803d139626ec01786f122d62844173902f096236ec5358a6d1cc6390c1668875215a1d2418790ce85cf1bc43e785c113b2277c4ee8d0d143e290446090ad059a208443a8c7705cd284692a89d91c4107663c5939b031e4e3437881d88f17004c008800f007e1e2a486d17f152d07660088013001e37c401f878122d622e4008800f002627bc3e785c1031e4e3401e89cb137629a45358a6d1272398c72191b1059a2084856874103b2243454f8a110d8137c6008800f002600fc3c091be99830e6421b8366831f004c0078011031e37c2319c6792315063e32c8632807b003c00880130c5a495cb3b8633271a00f4776818f0c6e23d48c5418f807a3bb4b3b862d002600440078633271a18dc671918a807b495c31680110026003c01f8039031e00f444c8d1b1cdd00f692b96771aaa3db431692572cee3ebc59480130022003c1db89ef245e41e48ba803f19824e3401e918b063e18ec745921d104e3e8cb348b21162a2c4418b821312e93db6316967724ae3ebc594922f20f2004c008800f076e27bc8ba803f19824e349cd88311aaa462c31d921d1f4659a4a8f8b20831f495cb3b818f26a22c8254bc81b1429063e0098011001e59dc0c78a4b117e5a7a0c7c0130022003c92b967715aa27bc5748b290c5a22943f8907906ea0c5c119818f243a2a5cacf939a952f59dc92b80110026003c01f9175152e33048c5863b2719063e22b967724ae18b40098011001e00e48ba8147028a071c0c781e9152e4e6c6b688df082e26844e0846a9be34acc52a4a398df637fa3e6c6d70c0118ce2e88f6c807b00f459486330f8241d2319c03d16521ee431680110026003c01f803922ea1eec3e187c52c2a3bb44f68e6f0a7614f42628a552406487431a938d0ea2571a01ec62d0022004c007863314721ee4009800f002200fc44f878113de00e401e87cf11e239bc7764633801e02840089175002600fc31687b91be24e3401c92410c6614ec52a87cd098a58526f8cdf10f6540e6316863d2071495e92b90749a2b19a468a53699a2205ca975c4dd25d629929a9c6030b0e3a7a6ccc65d1b314d163368d18a65318840e08f16a5ff17043e8877d205e278c4ee89191482457445b91b0a5c71d9c4b292dfa5fe1eca8b7c04d0a7d388e62884fd04961f8c3b3928d18be4b8ca4a832b1c2245bc71152d1a67e1802960c39d1e694ab60cc877525594aee0cc87750f1a4ab62c3849928d201ca953cb2b00362d0a939c6f10dce2ec400d8ba4a14b1e543cb84db09ae400c62c815d214a31da7f4cfe914d9493e5d58bb111ba20c4949524da22a3d5a925c3170f86170402181d70e96287450f898113ba398c6f485190f2600a2921c6fb1c6d48de4b284fd211e1d9c3ef8e3303ee09bc83151558cd6455290bd13f16b5485614e83bc90130fa440451e5a9322f5a8e0c9351021466e3ff868ea2632f445d38b591b6a2ef2894c8770bbe1784a4a82451f8944765dc905199b2260a7c9c9831bfa36d27c3c95502413c562e994af293a021ca6494a89da3010c0eb894f13422774090932f0a3240bc27480e309223e4a727c6b51c9d392e8288e4b2a4d3a5679e8bfe964b2e9420b8bce8f3b2d546008e0917991b1e72583448b3727344e8892f00be166c16643238dae2c920a4c959082e04163638a6881af2e9c3758ba4815b19642e8921711aa23ac47b88f50292229435f836b073a02b4898810501ae1acc36f86cd11523a5443c876f0ee21dcc93086032a9e549465884ff0dca1cbc78a83230f3a508c5368e431da22d24790c88716b53b46921828320222e3c9258bd09d2b19642e8887d1d2a0c0c39781c10c4e13f4265860301624f0a74ac6590ba24d8465884fd016e132c9e1479d938a390c1bf8ba5173e2d2c5d386eb20210dfe4de8d0d138226847ae900f1d5d0c8e5ed8c2117da2d8c5cc8bb1178e075c32785c11da2363206bc10502921afc90b88eb0cb222941ce88f5015a44c402788f70ba248d474f9117244a0dfc718849709fe132c037807101ae4ab4058872f011a0c8c3ce828c9cd7508c5348a6f134224643aa8d6d068a10845d94e318ba2189c31181c123810dfe137837f09964984790437f80de01c406b8015044904160a48659015a17441bf8767098e12fc0828e9f1c62087c10d807301a63db2082cf1b1d7502b632c8149114a0e741b586bf242e23d447b88eb015a0dfc26284bf22e2041474f8d87a3a64c0a082cb3501be23542e88ebb1152087c09f878910de3db443c81051b0e3b843504d87a2522f6c6108b6317322ec45e381d714a736346bf927286ff052491a8279949a3aea056c659029222941ce86bf242e23d447b88eb11aa174413c92350c0640649e186df1d76425c00a8017015a02c4a928cb110fa134c49a86e50ef2))) (q (q (ReplayFast.packedGroup 6 0x353c3598d3924d653c4a7692b3082e574a959c8bd14da390c959526b928a185c753c4450886004a30bc9450c2d0c9e0658d4f0e1e1acc5e58bf317e2534475383270fce3e5444f839d074e2e8433e94ef143234349438bfd128a581430bc8d126861c9c00943278e1e032c6a78bcb29a23a9c18e8bdd17e61acc5fb83270c2e2e84935937f97ba2fc45f98bef23a2473c7168da0a4d71c3c0658d4f17963a9c5f88bf30d663a3ca778a191a1a4a1c5fe91872c0a2344467924990a637c230bc70f17e20e74451862d0e82287450c89391a1a2adc5f786170812110445e8bfc8c2f0ca451d83631cae185c04387751d050c9e193926b17410c9e38780cb1a9e2f2ca688bf7064e1024ac68ea717ba1f0c5f98a9d16462e2457186b3082e10545fe88d1119e16ccb1d885d063e0c0474791fd16a60014a7786e3143a287c2b5894f1bf2398c3cb879500520d0c26d80c91fe13a9e5f986b31dde492469c8b53281e2e8471a8bee864f56345fc8bf117e61acc9358ba1064e15142dd8ea717ba3bbc69c937f16a53a9e3e184db127a3a9a935c0dd1db10c9e5c4926b064e2d4a935cbf30d66044c9358d3926ff2fbca078e34a4d7044c5f98a9d16462b8c5ee94ef143a287c51289a11cc624643648029103a3cbc0738d2587e23fc2065cd4f0e1e1acc37280cb15c62e245918a9d17962fcc5f886e90dd61bb43738bfd17de233446896051a723a3c4a29187104e10245ee8b5329a22fdc5fc87c30bd6287c5128e631232273c1f88f2e81971b946a7870f0d6649ac4668f7f11a2209c18384450026162c42a88510196573c4448f90819734e492b8e8f0196349450d92b3911214322f5c8e9256514365a48b8f278a2e149598b86819759044448acf15122c3c5c98b49171e2e349e28b85170e2e543e185c10dda44f41468a1d143e253c6fc8e63133a273c82e80cb0a1a17aa935d26b29d54ca66108bdb29e24ace2e0828ca4d71c3c92086eb2b9d495e69c862d155e40b2920c889171934e63f88d38a40f2e1c9038b8aa43b19ac8b586011a3248660698086883f107c6458086a40730bc5ed8bb116fe344c5e34473856e56720c8c473032135ee9c4808d1af547b62eb85d5010e21dc8dfc4c50635462e009824f0566213c18451758c4e4ca43114ee79dce30245b0863f17d545ae97e9384a1cb2d8c4158b5e8c8b1914a7d50df8ece1f8478bc3031e2d433e5b18b57007e2d52861c31d0e8142264278012885f10bc0095079a75a41d63d7963d26293a669d687b7011217b22f0cc35181200fc60a45df8f624a3442f408b8bc2177c043408983863a62043c087011602240094ee9986a2d8460a8baf178a302437d8ee91eb1406e30386050ba21a020b1c1630d5d3f565e08bd5175636d45ae4f8391e633f27b6c81f1f653d9e00b93c29e9307dc12a4f418cda1f3278ec6db19be2a7a776c6fb128e1b6a712cbdb00362f3a283c4470892141c0094df3809640140808df3036e07aa710cc5f1c46092c6288ca9037e0d9427e93ce9be31c9c39280129b771fb43b38f6110f22e1486f87ed0f0e12fca8c4d69806600d41a48ad2998322e417988bc965b18e43a24b298fda079a590c7ef18952c5637d94b8962323d47a44a9780c24d7c3898f6714ee39f452ad6250ebd292e3ed8d5113be37a478e8516942b23c444f4a118ed227be455878713db161c4f849eb96f60e745d649cb8892004a4ddc887181d25766018bd32b2e2efa4adce7d119e16cc46849378122114a486c63b1c6912d690c86b5243e358c348868f0b1e057c249895b12ba473c25a479f97e22e847758831007d1e2e5ae8c1b1b862f9a321d26b0f0d18ce32c84f70fca39047c18e6e8943286c50c89ab1a1a2a1a225cfc509421eca173cb0d203640ba146c1d70c9e1d2a0c7c7131ecd04b63cf8be4807b1da486140118fc6004201cc2d5051900be471805a8027003c92b40118ece1eca007c02f001e24349cd400f805e0044007801322ea028458880391496330459088e90c86462a01cc33d007200bc46a803d113e228409682e70072006c3c5802f11aa063c53b831f1fc6217474542e7805e2c841d488e90c6504b601788d50072227c69b8b2111d2272c8c5403d8026004400793d0807300440078013162200e477687eb27a100e63c58b29031e4e3426e87b9005e235401e8039142a217441488cd0dca36e201cc0a122ea00e4660801b165a1e2c594802f11aa063c9c68011001e004c53b8d5f23160c7c52a85e30dce439409696150666242201cc0131622006c3c5802f11aa2c84474918b1a8a0b9c19e9649211248742258eed126e26ec3fb8039139719acb3249bb8ed23fac4a496811a8640c249bc18f271a1e2c594802f11aa285442e91ed1ff9112e009800f002200bc59088e923162c4446a914927a10b9e0178b2111d2462c5888dad16422c541b680110026003c017878b11d2462c0c7938d1652235401e89eb089623443728ecd243a19e45579079062e0b9c689478b926e1e2c9cd4937805e243646e88df231629dc59047818fda36b4b41403980260044007803922ea1e0490e83a725ca51323c0cb21031e4e3401e88a3113e0e743dc87f10fce2c547768b2901d6137430889fd1402324c4d3890b1c4a1b22017c02f2316004400780131622190e4448d5514a912c60ad81cb081e) (ReplayFast.packedGroup 6 0x2e841bd8d9f97422d4c5f78d9f0f0337bc89f42c18f020b04ae486a78ed222b4455819900e60b7c95d90ec85831e0447588f517fa0b049dc882710622fdc3b787e50f621ebc27895c9223221bc10f90330d4d4ee647a82c111ee23ac5fe88d50f0257243b487eb10de1e1c25c9033276a2eda819d38d0ed21c3c99c8561116216b41ab9032a76b2e245e584110e8629bc48c90d91b8a30fc5b7538d8ed2205cb408ac926720d5c45842c191ea1e041608ecf2b9143068d88a630e853b3e3b787df2d0621bc99c8787116253041ab90c0950f5a1cae446dd8fce1afa160c8f517ba2fcc47b8bcb11d62ff446a800117ee2fc441887c31a4a1e7445c851d16de29ac5368e631c8600a4160862d0dba0012160c31d17ba2fcc54e8b2315c62a1c3a48fff0d720b023c0cecf271a00045f88bf72b921e045b78b1d11d61e745fe4b1d915632cc2c3803c8f3b2f743e588d511ee23d4692831d17960c5c4188e668f031da45ee87810fda2fcc3c387891e0a5a0c25584bd0436209c043831d0f3a1f0c58e8beea36746cc2f54ecf9d9e1da4ae44ecf80de01c4ae487eb1d9d4ebe38c8012a7571a3c9cdd23b11714e464858dfb1f554e3e204836b1c2d4e363b7807100de57243ef8f050f0e3b3c3c48a11104e213c425857f097a161cb4188d511ee2ff46ed881711622f2c0438b4115922e243ce8f3b1f8a2e84114836d04814e2e1df8697135f257c4d753858662021a9bfc0190ee63f124bdc97b0ed21e1c26393430d9a43cc4edc9db116125ee4bd87690f0e1e2426384bf043e086c069c073010e034c9aec6e10c0125ee3b4897b1d56174c9a1c7690f0e1e24b408ac9256739642d68812a50b30a494285d312f60adc3b4878723fe39646ed52858ed215344848787066212fc0435283a7521e1a92bd28d0b8a1eca3d3c019002a585c3d3878882a7054c84e523d91ea5922218c7df0862339a910c0151b8e48842d8885e926f023c49b51ff90ee469640985ad102d3cae4268f2aa30717742ed8086a18708a46f450b58c1618443738f3c9fb310f48ff4f9b81aa06643004f6989fe0c0c9b04e0b8e662f6ca7891b09c07023c048845085cf0c5c3ed82e68d631ad460b45099fb22ada08dc7f129d62ff433788a5173253ac5fe918f17621fc4337889f11ee2f6c1b688d5015a302c5888c21074e2d8c07586b10a12406487984c1096e030484b811b081239d2284cc2103ae302c075863b06da2c0c55e8c171f1244fc71a8a0112721ae44d38919143a460c8fa90b52a1d07ae33d804b0fe25134759801703d6023c2848e6e98cb31949b54da99042152a692c8f511d62fcc3758bfc950f430c5f944a189420d5c6d48b988f3b0cc494144a186ae027c3878b8509421bac5c644a18f3a28646868959170222e445e906108124a121abc70f0d66353c19388d511d622a41ab8b89171e2e345c28b990dd61e7450d8a19135634344ac84a117011e767018b872ce2382c5a4435791120d5c387832711d623546a786b315c62c8c54e8bcb17e62fc45fe86eb0f3a0e9c369866727fe2f7418e8f3523d61ee45fa8bf7106214749b888b9039e07545358e63104245f23cecbf30e1e2fc419388eb17fa1bac6a78bcb06ae23543598a871432343494388b917424be441883290f392a1e5a9838317e6075c3758a9d16462b8ca778f690cc616fc2dd8a5f1742105c943814914de039c48c8f2f1a4a11aa250c329150d0d5e3878327115223ac46a8d4f0d663e241ab940f29da3ac44448bcb17e62fc45f78b531c6a075c2508ba09d63503c5c48b49171e2e345c28b8b06b6075c5c084a18e8a0ca425043578e1e0c9c4758f8911aa353c35983a706ae2e245c78b8d170a2e2c5cc862f10b64a1c7d586db170241842048f3090b729a453689391c86183c8d5874501be46945c34357874e1c3c19388eb1f122354359835710b62b944448bf317de2ff45ee8eb11e6533c640d8c0e90b7216c387832711d623546a786b3111233c2229c3df07b206ec2294cf1874e3e245e58bf117422fbc5fe8bf706da4dfc51c81490fe2012c33d822901be051cb49938890b71c3c19388eb1f12353c3598329069659c4678888917964dfc5fb43578e1e0c9c4758f891a9e1acc1ab83292ce2222442d4cf1874e33c253ac8311f55216e5e58bf926fe1e7679d8bf686af1c3c19388eb1f12353c359888917962fcc5f88ba117de2ff49438a6d1c8646acb388bdc864f0c9c0658357073a48f21abce292b91032e19380cb1a9e1acc1ab879d1dde3a3cae7888917264f145c3835917151e761ab83271a9e1acc3ce8d3924ae573c08ed64311122b3c5448b0f17264f145c28b870a1a44f40eb87c3110a287450f8a25282e253c6fc8e6312321fb450891c3172a1e5c4ce84db115a0f8c2338415068604744e7479d864e032c6a786b3281e573cb21935d096b57543ce4357867a0c9c0658d4f0e1e1acc3c887e71f2a227c1d3862d256619f425a885b06ae233c468934310aa0c7c0de8a75065e34ee58c941c94eb1a94967877109e221ec7cd95f886af1114221801310aa29d49da89050b5e16941ab93e104ee34ec29c485b8fce212c74287230ede325c0e18b088f3b222471a8b84896b1c3c1d994f129da4904ae7885b12b229a45338a6d127226ac72186910f3a419c25a860aa5673e541d383270196)) (q (ReplayFast.packedGroup 6 0x40bc40e8c6912ce166c248802481972fec06188f32b921d9c3ef80cb0c2e251461c40cb81862fec06580e191e629dc21840cb80362fc45fd88f301861f94751903d01ce3e0c4508bf306d657246cf876704523bca061cbfb058200045fb8bf10196064453b8bf3018603845fe80e70cc619ec36984371445039e4798e65113d038653b8bf317ee032c5b787c500022fc41608bf911ba1bac48995d90732038479b835681c30b045fb958d17f2032c5b78a7717e623743e2800117e21bac40f89132bb22fbc47b80e081c7037c01f40e185822fe446e86eb1ba629a46fc931d2ca220745368e4312722a745918ae319ea59a43168b53007e259c38280e506a1030e5fd819111ee2fec5fb800117e2032c160958d032229dc5f9831d01c62f745b787c517f22a745918ae31142228c3fb862d0ef6039c4ce8c7527de446c29384d309b6135c11495d9203e50ac5a98ec51712010c1c380c3139a038407a80df06ca21ec195939d010d03d61c38121023e0734a6340e192a2277c40e8f0e818724bc47f81cd01c2030c0ac8121125a252a073cbfb01962fdc0008bf1058256340c88a7717e60c7407188a10fee1dec451862d17ba2dbc3e28bf9153a2c8c5718a29145e28c44b58953054224fc1da89a7103a2adc5f7901f16a6010c81780030b723c3c24889cd13a227244a1888b070e039c29e80f5023e04840618339039a400c13440f5867a2a7459180df01ea35dc5db83bf07da0fac02f453da1ea41ec17440e796de2fdc5918ae31742556464380e721ea24ba071cbdd16de1f141608bf9153a2b8c1b583a507322d4c0028ea917122e84aec80430006520c26b8a2f14620a841da89a7103a09a41a48f0f041a038c7d2419197f6032c5b78bf705822fe45e5819117425764a418375146237e44d38a411a720d146898bfd08122edc29e88f100c114f65e58bf729a223ac5868a2283232fec5e5853d032253445f98bf701962dbc3e282c117f223ac4ab904f16a601345868a41148e29246fc8e4312322674ab7915d09a60f8c20488af26362344ae486b329de1c9433187eb1cdd2c3618b87c52b1a21d476c831d15a3198c820495791d606441608957176e288c204800117e22fcc5f786e717ee032c5b787c5058256345fc8a9d164657245c48a0507ca336c86b8db9138226fc49c8df912d6183c88d83bf034e02a48054a2391d61e763ce88d092af11047bf879d919e58ec2dfc5b3063d0646478964903220d545f780cb16de2d4c5fb87c505825634ae4914917ba010c26e962d10da000a1aac8f11af2197c38984491146475c1aa8ca90c510646478964916a62fdc0658b6f0f8a0b04ac68ed900c222b45db8b8922922f740c886e50e2648e45f7419191e22fdc3e28bf923ae23447b9963b10ba10240c88a2321ae5244568453d97962fdc160958d00022fc45fc8bfd11be14f45348dd30e861bac3ce453d97962ff446f80cb16de2fdc3e282c12b1a00045f88bf9153a2b8c4c08df927de14f42df862d15a22fcc3758dd314d629b4537881f1cc6390c48c895723622d4cb348bdc92af1bac46f81d712ae259c77f915c95a319d432f85268b7f2f2c46f80cb16de0c5c5fb87c50582563444f8fb52b922e243f58b5317ba2c3419b85bf138626f47318d0d23621d0c3cecbf31b5a2eda2dfcbcb11be2dbc63f90d900c22eda29ec0cb16de2f2c18b8bfd11be2fdc3e282c117f237e44ce84d30b7e0d5c5fb80cb16de1f14160958d00022fc45fc879d1a4a2b443f58dd326c629ac29e8e632bc916fe5fb80cb16de1f141608bf91bf24fbc49c8bcb17fa237c18b958d00022fc454e8ae30c5a16fc5f986eb0f3a374c33d866314d629b440f8b5317de398c72189670e0a332a69ccb6f1742576495f479f8df6230a369cb5320662dba065c0cb2b911afe2f581d70d0e1d221abc2c11db1032e0008bf117ee032c06e92c10b7e23dc1ab45bf8c5a235433a88f10cbe2f745fe924317dd0d5e5e582c117ee563406592c10c5a037446a839d00022fc45fc8bf311d634945fe8dd314d229b453789391c8624641ab8913045216fc5f7955b007e4ed406f967d176d16fe5f987ed00022fc45fb8f370d7e0c745a981d727710d5e5c48a9d15c61f0c439966f01022d4a065c0cb2ce22e24065879f17961b4c2df94d117e62e841b682c117ee56345fc8b53281e075c69c88eb29da4ed420b8bb7138e0d5c6e546d38fda2c422dfc0cb0f3e2f2c5c48ba100022fc4a6885bf074e3c0c36981eb11d6349406f814917f916fe065879f29a22fcc5d08b8917960db40008bf117ee0b045fc8a9d16462b8c5a981d721da2fbc69c88eb1a4a53b46ff8149082e255c11c80e7138e16ec2df92baa1db1b9c9b28e3503b22ff23cfcbf700020e8c47b914b16523b5c7818bf3281e2ff45f788dd0f3d032e3f68bf705822fe45ee90ed22322fbc68e8bf3000a032c74dc8f71a6d032e5e58bdd17ee2d4c0008bf117e60c74a6881d727722ff44758b5317962fcc0658f990bd5032ea688ba1144a246474d8bb7019622aa9dcc6eb12ad4aee1f783f118f144665a98bdd17420b045fc84dd1d8627f46498de4a1db2e843f68bf7074e4ffc5f784dd0fda0e9c9ff8bef05823cd47148d0f0c5a19e446a88eb179656345f9920f17f9336666c88baa1c3105c6c88a39104e43845f75033abb2) (q (ReplayFast.packedGroup 6 0x23d4b4541eb86ae22245c58001171a1bec8308b93074e1ccc31788dd007e38dc06f966f03d623dc77746a786ae22245cc80e116ca0e9c3f68b8b0ece2b947ca91eb1a1e235447a862d170a2e3c37885211702260c534885b12721acc35a860b171a134c158912912ca4994b41885f2b6e496c35445218ece1fb47b08c510652134c4a395a081c3044c1ab8889171609740708b8115fa48f40408b8f23a259bc2e087db0a422e6446e86f11c6e2e4c3b387df24ae343c1288b8520c61e1c18b84971e8e209c733452186ae22240708b81010248f48e88b8f04ba006c4758f911f3e1f7c5c9921303232c7435340e184ba0d5c4448b8b067a1484b3787db03222e6400d88eb0e322e4c3b387df24ae03841f682011a751c66444801b171a23ac5c584dd25d228bc49f9207156e1b945c78e8b11a232d4413938e83230d5c4448b8b0a4259bc3ed8191172600048308b15171906461ab8889171614843b387df24ae08a438c8679171e1bc4b31819117091c663ef8357111234f468d836b074a2e3c5c286f11bfd14861ab88890fd619ec3cf8b990e321d9c2908ae51a362e141b58b8f0c5e260c3788a691bfe24e411490d28e3309741ab888917261f1438c479f91d6414a38cc357111200045c68b93067a418437d9571192629ac45c92fb11ba2e147e58b8e8a4f134c29343598dce0d622d3c6630fd6383c27b908f0b4e39ba38bd23b0d211c163ed90c08da7395464a90ba8bc71e5478f45b9a4761a3a2ccca7d179114f63cb8f1e8a4f209c4b2452399c2377a26ac8e91c69130e46f8742897303ac7a5913e892322ac7f088ac88631db411043f7992a321a1ddc38d008641749f783f7200642940ae83e705360eea1fbc1cb02b6048c2f3869086af536401242c1924624ac7dd892f136e0a741fb83bc82b31b9472440c3862e25d205ec6eb1ba502ce2698010804b030c01280b317fa02f446a94d1058201840ac42c1aa7e35640c7c717275d056601280bd29a22fec5db818f0cf218b406180b317fa23545e5815917de3a8c5ee801b17e20b045fc8a9d16462b8c545906b2a9a13544cf896b103a2e241f294b1077a0a7c14d8fb2831f2fec06180bd11aa339cae441599d464d7c32f8713031e49ac4a2835514a902f60598bfd00362fc40128bcb17f6030c05e8b8911d6227c31681591a3a412493586170cce2fcc5ee831d176e10245a98dc503ae26fc4e2896b1c8652c43a483398d1217aa0acc0b317fa2fec47580c32b921d9c05e801b004a0b040ac806106720d5c1f68f7f06064f4c18f43ed8ece1e1c45083a9207a4b8c83184fb28a90d5e58c8914867357240598bfd17f623ac0ac806117e62fbc05e889f0c5a006c5f88025179655dc06e8b5321da2e820accbef17f602f40598bfd11d622841b58b89113e18b4ae4801b17e200945e582c117f22a745918ae3176e0f940ac8b6f2aee03745a98ba1151641acaa684b101d63b342cc89a51342254c4e080c908ca20747f84159804a2f2c0598bfd17f623ac05e889f018657243b3825d062e05647cf953f1ab20c0c009871925de19f20accbcb17120f945fd80c3114257243b38ba107525534561903d019708a492b40bd81862fec16080bc8167030c5fd82c1016602f63ef8ed881672fec1608ed917f6030c0598d1d17e6032c5368e43004a2f2c46f82c117f220ac3b380bd0dba2d4c0ac8bdd197e4414114942f174105660eb876711be22d4285864f0b8217ac9ef87490d66460c37286eb17e23b7435586a90176530483c40bd97f6030c0598d1d17e6032c537891914d6398c53489a1004a2f2c46f82c117f220ac5b780bd1742105c1ba93131b22037c1148cbb17ba03d63ed91b0817b29745b787671a3a2fcc5e588df16a655bc8ae83e3081210445db8329217e0f62059c0cb14de246453489a1004a2f2c5fd95c9171202cc47a8d1b00c219e45db906b21b203745b740b3818657243b38b8917de032c537891914d224e44d080251796237c5fd82c117f220ac45a8bf30de203d49da8bb70e1e05645b78317070202f426984f10c1618543d4862d140a503c06f887d1742178c20b8787016611ac29191f0817b2e240128bcb019629a44d089392b9203d40ac8b6f07022fec1608bf91056237c06193b5176e1c3c5f88bf30ece29bc48c88b512ca4c543d985a728b608a425c84c321c21ea499c8ba110fa02042f18b53017a46748ae415997de2fcc3788bfb018659c45a9940f20aa182c5d084d318a103d65f78bf30de2030cae487671712032c5368e4314d6398c5348939134200945e588df17f60b045fc882b153a2c8c5718bdd23a20c7471790ad0c161d2426981cf0f66273c11487db16de31449558ba0819700945e588df17f60b045fc882b01861d0c6e98bb70e1e2fc437d86eb17de2fcc68e87df2b9100965fd80c305822fe40658bfd105600945f780f50fbe05647998bf311f633f4978806117e24c143cf415997f6030c07a87df02b206461d28d0e82b329a449c8bfb018603d43ef802517de032c5fe88f725e2339c67e8bf10c5a2e847758a9e81eb0d5c5fd402597f60b0476c80cb17fa2fec06187df10ca2fcc46e87670ef60b045fc8a9d16462b8c47b92f11a1e34fc824901f19fa2fc41b58b6f17ba0c745a9800517421bac3ed8dd314d229ac53689a113ba398c7838e43084e) (ReplayFast.packedGroup 6 0xd5c4448b93170a23a4030801b171a1ad439980c716920b0447580e11702479c89e86632cde492c08e8b64818f018447580e106ae2224333943d0f3e413cabb8a9719ce2e14b378b6503222e3c9e28b93238613b407a8a272ae101860708357111206b44d380c71692199c2a48b65287a2e140f58b8f11ea018491e8ce717062e046898b9283d70d5c4448b9911ba07ac5358e63056203840d680c71692199c2a48b65134e03d4b37808121e22e041b584172626364464380df045232ec5c941eb856203841ab8889035a031c5a4866717320d6c5c788dd03d622ec69e83a515fa105c5c2435b85620d5c44481ad018e2d245cc80e111ea018480f835a856303841ab8889035a031c5a486670a922e64413905f20c2423c3b487df150d06b61ab88891732038453781ad171e07ac3ef82b1104e417c8478f051d9d0ac61ab8889173206b45c788dd14de22e43758b8d05624bc41adcb8309862e120f5c8dd06ae2224000906125262e320d6ca6f146203841ab888911ea018468e865f17061ee43ef87ed11462e4c830957109860e645c240c786ae22245cc80e1134e031c46a88df11ba2e145c78d3700c2347432f8b6517061f7c4518cf517260dac7e78b80818f2464160835711122e6407081eb0dca031c5c786eb171a0ac400085d90a421d9c3ef816d18c22d94b4193df2d5a1aa4355925b1d2602ec83c40c78dca03841ab888915122c3c56788f500c2347432f8ce717061ee43f587ed035a2e4c830966f16ca06445c68b950e021bfc06384c318c62e1467a8b80818f0d5c5348df9223626749f7881f103a134c26b8c590c52037c06342c181c20d5c44486470c922e3cb3787eb1a3907ae48c835711122e6407081eb171a0ac400092f10ece1f7c5c295a11a3a29b45c78e430a42075c5b287490b8259bc79b85a704ee32fa0f5c95506ae22245cc80e115122c3c56781eb0bce1ad435d8b8f11ea018468e865f17061ee43ef87eb0fda228c5c990612cde2d940c8836b1172010c5ca8a6914ce048c08f89131bf226ac0d08231103e42920f5c96106ae22245cc81eb08ae23dc69b8191172a374c53389ab0d1e1a442a282c11a9e2e0a160c81d06ae22245448b0f159e207c0ad8155058107ae4b0895506ae22245cc80e115122c3c5678b8503d623d40308d1d170656843dc87df0fd61fb42088a6914ce2e4c830966f16ca06447608df913561e5c26d84d707762e520f5c35711122e145cc8b8f03ae1d1450d8a191356343434888b9117a56840a5905f20c210242509465206a38ca070c35711122e2c0708b490c6a07ac5b28449171e12b41ad819111aa23dc4758b8517320c5c0eb8523123214848ae8acd171a10441f186b51d622e0a291ca2514de1d14ad086b50e1e2e321adc357111211245c784ad171603845a486350a460d6c00d88eb171a228435a8611144a280489f9251170a4f14704461186b60d5c4448449171e12b429188eb11420dac00d8b8d0d6a2e540f58b65171603845a4863515122c3c56789a70c224f141cc8d4f17022e0c0758ddf069227e411589ab0d1e1a442a385431ed9184648c89a706b60d5c4448449171e12b429188eb11420dac00d8b8d0d6a2e540f58b65171603845a4863515122c3c567861113f224e44d58a1d0d1e1a443a285470a8a075c5c28d4f24a22e0c0758c89069210740ae822b120518461ab888908922e3c1ad801b171a12b429188eb03d62d945c580e1169244fc5c08f83170a0c5c4348acc86b70d5c4448449171e12b42918b9501c207ac0268b6517162d2431a8b9911ba3ccc1ad8a6914da29bc4f989391c86246430584d30a422e3435a921f20221d142db966f022a3a9429c45219732237415892f117062e1418b8411223d12b65c58f910de2006c5cc444986ae22240f58b65171603845a4863515122c3c47a81910a42006c5c68a77170a0e3432186e50dfa1be474588d108921ee43ef87eb172650e4b3784dd145e28c402184ac88930c1c1ab888916ca2d245c2838d11ea2e2c31a8a89161e228444f83a90cea4b2c224966f10aa34a40218b93287213745178a31095b0a8449f83b50a2e18446f484ad2c35190e1ab888914ee2e140f588f5032201845c18b8b01c22d2431a8ecd1702148c450889f0cea484c5c9876724ae09441a7864320c5148e1ab8889171603845a486350a4514860f588f503220d5c4448b8b17321a9c1ab8889171603845a4863503d62d9447a806117062e6425a8b8120be1484291c7df0fd6572a290c35711122e6447a8061170607ac5b280e1169233f4450889f170a0dac33a88df09861044b3794e514d21f6c021876724ae260486144b581d60dec6ef8def1f9107ae1ab8889171603845a486350fda07ac06e8a11170212d40308b830a422e6482f84210a461a9e37d91f7171914861ab888903d612d40308b8301ba2e043f68a11171603845a48635142a38a469b867506d62e144ad966f1d9a102c3728d7d1d162344269917300221d9c137c26f0f1112d61ab8889171603845a481eb01ba2e0407587ed14222e5431a8b8f06b62e6400d8b8d1f2234dc35a84b486b758e479941eb86ae22245c580e1169218d446a88f711ea23ac5c28b8f1732075c1ad86f1170214840009061171a393c45c40e186ae22240708b650fda1c645c7957711d62e6435381ea8e33))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc6198930121e619bc36693e90ba6445c84e8e190d9a174c198930121e619bc88b86a91b4e23d474f909d063e23dc00d8e030dca4fa43398abf1136225c199830310f20d8c3988c33183a2f0c6038b5f1f262eb2398c62d10362572199c3311b4e23d447b86cd00362f5c5ed8bd106664c049f490f31d3e225c3378bcd1e6629a46fc94b5235a187636685d3097e131c3b38fc50d4621f41008167117d0cce1988da711ee006c5ed88f517a22f5c36685d3203248d489b862d0ce6225c3378bcd169e2f2479985c114d227746fc94b51bca206c5e98cff0ece21f454580b103f636ec19943318d9a34ec47a896d0662187480c91370ce62bc230ec6cd013e18743988bd692db1b3404f861d17ae48d4398cc8b2359187636685d30c3a2e5439886730bfe322c4438c248e6334ec47a861d183a006c61988d50d9a027c2e98731293218b432c866f0662301c7f686f10e92331c50c8b311a1a3a0c4b64d59991617fa398c6cd0ba6580230ecd3b11ea1b346ac86590ce6187489b8af106631b3400a83308c3b34ec6ac866f112e19cc32c862d0e6223d446a86cd013e174c00d93e902e205bc64591170d521b94396831f2b6e16bc6bc914d14da390c30e4d798a623d1c043461d8f16206c30e4d598e6234ec47a88d50d9a027c2e9801b0bfe43cc9f4816902de425c0f48c8b1ab235e46be8d9f015a3acc88b86a90dca45345348df9103650426cfc81b290d35f61cf94769af343cc36685d30bfe4fa484b812928ed356636685d30bfe4fa40b48d3b11ea05c400d8531266e3c52398c6cd0ba6006c39885ff19164e52398c01b1a7623d461086cd0ba6179431686590ce6225c3378ce916c62fb40eb8d59185e14c43984d59803634ec47a8c210b8223543668de5103628bc4588c291c864ce41ff8749098e1b94a674cc79866301c6158be91fda542c37887c3229e1172645c4c726751cc619880870ee21cc424b94af198e427478b4731810e1dc42e9801b226e41d424f909e8663174c00d81710662322c8dc872d0e624b649674d3b9b4e1c3a69cc3a71f2934a66038b5f0f0252b2692c8d1120a3d34670c4450025332e3a48e2d1bbd32fe99888aa816b0ca42208f7f119e16ccb1d885d262e0c0468383e1080202d40ba4cafa0a62d5a64fc8e91e51325615b91fe98ff227c0c887f6848320c41204c69882e415a630c8eb2875078e04781e30e2a1d7a61cc87b10ee3a1a5fdcbf9169e53cc5a44bf997f20e1c1c18b6a97f32e141c68b6497df42c486b8b468567460c1599332963b214442980129587514c27f8dc88d632b0c5fc45dd8ba20182085c6b117f9018e54b876907f21f7c0858001032223ac47b889711ea2c344c391830bb6177403194c120622b248ff88130ac221840378581011a0c1c0ba92a52c15018e2ed9183007a376c0318b159a865452586c769168a00f48b68810930f188c31381c11eaa3dbc397410b87f21f7c32c85d11fd6242447591b50fbe1da425f9171016e327c19582050216205c409808d130d0fe654b8d1d10de2c34b4486590ba224240fd83f921de43cc9a14b0d8ed21e1c43784bf097a12649c64afda27a4d3c5c24aed8dd63b8a561c88917292a76475926a952f02b40304a8b97aa1d9c3bd901316d61f6c7fd902e950f151499a4a7d8ede325c74281c31bee0c7a52ecd5f00c129565a6864f1779289e4438b8e9423221c5a44a0589ba58a24f9c5e500c127b64568eb7092127366028913180d272631186271c6207049818602936f2db45b88da116f125664dd8b8c92af2f944438b86928f369c000492d910e257248ec887170924467258bb918022d544888b8b179a2e8c9188958911722245f84865a6ae2e2a25acbad17862dec25a8b5e90bf2f3c2088bba90b72dec5b68dbf16e102fe05f80868eab1d545d847a9ab5e2e0a37ec68d2961040e46781c3119900ee081803a8d772eb45eb8c1d250e304a353c6d700c1190e5b28635910e2dda30dcb810c23221c5d445e993da22aa2f3c66b00c1169e5cc8b49170a2e345c18b8b17021bec76645238cc61f9427b8c610b6645d2290c41b1fe912864778e47195e16fc467444991062d921ddceb508a21d7404785c886b7103420783e71239018603094da86af4b7c3d74355882226a47e8911e8583075c1bb91b285631b9c26a41eba39e290c07a41d3943626ac8cd41ad8e8a2bb43a040e7aa024b5c2d68e5881c30ef4843874280c30184ae440c79fd24342044d187231a3a74009406186ae2224070806111d6031c5a482c1023a2e3c0448d371a9e2d940c88b8303a6039cb3781ad1702339467a8399086e1c9c392861b06ce41fc46740e786ae22240708061023a2e3c044866301cd074e30b8945258906b602187db0b820dec1ab8889172a2a245878acf1726470ca418003145e28c426d89530542269c40e881f205e321c2f4841d0246074c63b411d91d6347432f83550fd62a5a044c35711122e140638b4900c2006c5c688eb01c22a245878acf0e661ad447481d7023a1d9c3ef943b0c2e49ac4a2904911422e5420484a517064b2cb37850d06d60ea40ce87270b82287c51293df1d1624648c18827103a11ac233808907d2134c7f885450dd2167a08ec35711122e14474806100362e3435a80c716920b0447580e11726047406e8b65071a492c568966e823b) (ReplayFast.packedGroup 6 0x1c645e38b4d10623b1c5598a6894f7375c3d48ad513c22e6c475860917822f1c7778bb314f641445a64dd79c521ea24f0c7a90fda4b041ce918f01ba235486289e110f2315406d49e18cd62ef432c8bb9178e1bc45e08bb509ba18b43d489e117861da46eb878693c33b8c53489391bf2184c4f08d96a18b1ea447580dca18738b455b50c1a4224d8285ec4ab236941eeaaa83a5178226d456a943d1ddf2f1c46e8bb5177218dc92192f117753a3e33988a494f70e9c53d88eb1c3238a4a2e4cb5a996018253dcbb3178e237c38c8bbd217a2eec5e0907b14d224e454b8bb9156e59c45da471997662f0465a8bc711be20c491e88f50e323b1c7478eef0fda29a46fc8a7aa17f1f0c9c850bd80024bc4852c6730d9e0e9c19890f90d9a406487995ad0c3a101c01382dd10de0a4c0259116996b0e9c65a509fa10e427c6aa8bbca13f2eec5e08b690f8a0c5c41888df08ae41ec5358e6310ea39fc2db87eb010219bc262916ea10f0cc436685d300ce036c4844c69870231a283dc6eb1ed941e66998060a0eb1d4c3e6506b8d9a174c89b9019276e19b484b86aa941f1b34a21946c8d8324bc50786c0a0c71c2c5e34df38e4a1c9c97a4907873619946f94867904620844338d9b23b231e21c7c3171b364a3a144c92f1909049e2e88dcf120e21f483180b703f6080432a94fd01be1b9438887150c42004c6ae87b70252049c17d8289116a1b5c53b88ab1162392c46a83e3117a29a453789a1123241ac441837d071e4c4c5c2506b972e2ebc0a48bd8a0c717446e7890710fa1b5c32a85ff294e12ec99d49078ee21dccaa7441d920e240c499841d242941763e686d701aa175c8b5813f01a141060e09392a07b17242d187111c8919863309004a06723ac46747a38f460944816c16510f90d468838350861b0e3418649cf91d2273a4ccc6371331402e474917c9cd72bf47354d4d91d244221bfc33d06fd31ee4748d4c922332a463d48e1916a244222ec8e108b902d600d80b48ab3006c2ac4fe991ba4bfa738cafd1ce13f86470920e9cff23a473f4fd981b64f5a79bc6091e6d332e31d8cca8483237c1204bef91d22fba1aac8e106a9031e47080c6858323a416044d58c7613520f5c8e903d53e4e4748f929e8f036ca8e46c7867a1b1a2edc5db1e8d3ca60b28f289f9f174c91249a991c226a2017c64d005d3f2e2ec912899870cac66146a582d61a9207ac8e901e93ef68c195249d3b022ca6446cf8ba61b3a196c32d1d393e9600d94b69a330ca47ec469f909637d22ebc5d51a3104f6446813c865b1a7c0454177a776036a0b2c5d502ed036e19580da810f0594043416b82d6021a083c107010d0346068808682e305c404340bb8176021a058c0b1010d02de05b808682ef175c04340af815e021a06dc32d010d02e605c8086814f029c0434017802e036a0bac01702e9005600a81769f3f00540ba410d802a043253fc38d14fd3e4e1c6924a94f32d3c5a390d716990a2e10d828905161fbc02742b38c52189c39387250565134635a84d08db3035436c8a789f233b3c484497ba50a25ea7b9c63f24853dbe3f691229edb22e4ad294be9eab1fac8914cff99fe2e027a6c005205a2fca7a5cc050f8a2dc27a3cf850c453d1647991851e8a461c393800e9e8b23cc8c288cd11a2214421d800e99eb23cc67a410fa4b2043a158c63b05613d0e06a867302813cde934955f0c1e36840758b509e531b6490e4f179e8a2d3c5b5837b17393c565de8ba717a22d647668c009e0739f49c34eff8df62e8c20b8bcc9de72dd43758b729dd720c47024ed9a17a42ac0434e57a3c2213252ad28d1af528ee52a8bb48d8b395c51d808682a71b140a9416782ce021a76bc21b2a713b3e19793849d8b22c43c78b0987c64312426c013109a2c2275ac87906ca080c0d94eb3898e1b7c2c44c7b82020e7c0288c7a9d6315fc35146cf81aa1b3c3004ea9874a34be3398d2e9d4b23ac65f4e9d8baa1b7c75d93e7055a47fc2b04e998ce60e7c6974e87820245c2733d0e914d139961d2867b1a5d393e2e88101073e0ca46298e4f1f7a4ffa72acc4b24ad393e1b18147028a53e406a81e89c8f3e8c0304e35a88229f2718c7df1f3e0fb667395770fbe1d9c829867307da3f7492b4e198ce6228a704cfb700c1371633980609b7f199cae140fb8fca413403e80fb27011cc639887a101f6189a6cfc3f9066132e600c84fd25c532a61cf8101195221ec65c918299530e7c333900518a613fc6cf81c3195221e47a14d9f9cae367a654c66718a613fc80281c31e8632a4195832d1d31367e9d686211c2112960e184a49afb13dc0978dc7230601f26bcc1d50e9108963f3839d04492bf657e8b4b17020e0c5ce4cff970a105c5cc4cc7974e49cc5d145238ce60e9c8f5407d8a4601f2645c7e7073a3b5ca9e804f044b01ac6ab82db04492cc631291af02812bc65e18bbd17662da45da882b23de298c07a4a8ba3de544a4b6c39d23d522fe1fd8bda8e631dc43b9808686630cc4030433389fa3d1a198c6cd11620ccc80c8673066244dc6d388f70d9a174ca8d909715e23adc8dc96128c3b0654aef433386660cc46d388f511ee2354366801b26024fa48798e9f029619cc44b889b0cde2afc0278731098e187487c818b289e101c35182df05ba04fc43c829303664bdc8f1950b0999)) (q (ReplayFast.packedGroup 6 0x4fd47084d3194c63eaa670cce111a1346eb018b3099b3106c7854cd58e2a41ba5e1c58724c12efe32c839f23692ed6806806086bf3724083835f0ee21eda2f6c5ed0f692ece6fe8a168dab1b5474f4b6989fa036a219c433086a004a5a6cb4d03723e7a5a6d58b037205d2578c65509fe188a572c7410e8a15dc6d24a7da1060d82422c84505451c06380841b1179295647a8ea294770e7c57247a9873a388233cd43b14f9047633c8d1a80b3018408e87a90fbe01648898bbc80b32bc452a804d16d204743d487df26a22ecc5a680590e662eec5da8a3b0bd62b5e4888a1e94ab04743d487670fbe4d445d98af1169a016454b911317722ef456b8b9b231e092c62f839d009e29525ddc7df0cde131429d853f09ea10c2578c11d0ce637cc5784bb784163352578c11d15e2334c3d44af195e223547d18bb311be23a45e3907917792bc6754811d0ce62bc45e388eb19ce2efc40d8bc3287638d2578cbb717662e6c339811d0a46105c578876f0f521f7c43793432d021e1c36686cf1d612ede08e8673170623d467395ae95af41441589062837f3b444e0410d837e043202cc9f3176e355402c4a918b0640f2360c673253901665de81d9178e1b042bd80588e6b0fe492b46c18d6604740bc86b917764bc4198876f11622e0c20382df2c4656ba2cdc66f1f5d016602c8bb311ee3e6202ccbbd13e62edc2cd8bb500b22d343608b69231e02b488e8b9a8d832ef45a681d7023a1f9446e8a9115ae097418b804d0c662ee431d86f117061b0466c85b70e921cd450e8827105624e45e1876f1de2182a66cc11d170619bc3f2853f098a56ba360c31703ae23745238a491c8624643a48acd22ba0fbcaf84059823a27cc5db8ae906d6115c46e88b50a460e7c5b48b831736392c18b8cd90d8216ec41b805914d6398c39ac8750fa2334c5df46c1823a27cc5db852316d20c5c46e8a91162e2b5c360846b08ca1cd41f78c7718b208bc6ff46c1938226f44d08d0d1ada4a1c11786c099b3115c08e8d9b138226846b68eaf23ea08a406f8cbb1771166e22b8bbd11ba27cc5db811d0b82336470b859b0a46375c73f8a7b0c6e34c45dc8ca917360a041bf4e7f823a142c7a88e7f10562f0c3b78839104e2a4458b8ad7051231645df8c770fbe35cc3c482c31e7707dc1104dd7977a04744f98bb70b36148c70b88dd16d20c5c3398cd90d662a4458b8ad7144a24646eb839f1a7a2efc14488b10836073c1f184688b37385c4f98bb719b22ef42e0850b08ae237408e8b4d009e28ec0eb859b0fce02b45dc86f120a21d245cd8a19073a3434a968f330e462f0a2cdc5c10a1623745488b1715ae2da47a88e7f008620e47778a2513c629ec28c82890b363c3a777c38d00860c5c0eb8955076a24640918d6f159a4a5c19a83f49c2f27cc5db8cd9177a170446e86b315222c5c56b8a471492390c48c8d3114f63fc470b8b4d03ae1d2437286eb0de22eec8638bb89c2f27cc5db811d0ce6375c6f9c39f1a7a1ea26ebc11d13e62edc2918b6908ae22d43598b9b1c960dd48ea4d318a16115c5de88dd116a27cc5db811d14761cf431b852317722da465483171736392c140846a99b3142c5de811d0dea20dc66c8d311ea239fc5df8a3d148e343472192fb1736375c3168a3b073e34f26ebc8370dea343497d8b9b11ba047492a90711772075c6548b4c9a632da441b86f50a1604743e78e7f0efa28f45a68d0d25f62e6c6548bb90c6e495266ccbbd0dea170428588dd023a148c0568b4d14762ee40eb9255250129ee37b967e85131f3c80588390511292e3f285d900f927860bb8f3a93ab1f7c3b38ffa92230e3402187671aa2292c7f28d6e8e071c0c4ea471989ee17643848622823b047403043598cce24420f1c6b506b104763d48bc10e322da408e89e11cbe0e645de8ad520f62d3469881e3176928563f58c4a93c335545d989e1023a1ea450a85d10cb229ec4758fb727d631a68da84bf13cd2ace0e38e2694f72ecc38c811d14f61ea250ac9e1176a2ef408e871916d21ea45e08bb9142a29ee84f8bc6942b006c5dd924d2a0e2d324f3c10722e1278608e87190f5223ee040866f098a1fac026870b8a7e14ec2d18431898a172c625878f00e210c20f1cbb91dde4934385411d97821c645b48b9b0f522e0c08e8bc70e4e2ecc0f188f7076d078e0f18bbd17821c645b48b9b170604745e38727176627845a6836f0f8a08cc5da8eef1476170432c91b5095645c481780df0e0e27620f1cbc10e322da45cd8b83023a2f1c3938bb313c22d343d4866b11f60edc5da8471177246d40f191712606373a4f0c7a920f645945de47279062237c634411d91d61c645b48b9b17060dbc5e087c50f520edc5da811d177213747f58bc31052385c2049079144504764f08673136a1ea41db8bb517361c642e8811d230e530c28186230c4e37cc393960310a6548a08ecbb317822da43e287a9178620a464f811d177927863d483b7176a1c645b48b9b17060dbc5e08233169a11c45dc8659236a479c8b88f4501be2f0c4f383488e331c640568bb88e33278438c83a7169a0e8c5d98bc117361ea43f68a7b177a19ac50a8bc71c96237c4188cd894f723a482881d7178e006c5dd86e7199617045da88eb076d1c663d487ed1a922ee46eb88d515aa2ed45e089e1173629ec5de88f111f6) (ReplayFast.packedGroup 6 0x470a3eec77b0f93221c964476591d61a9c19889ec8e3330cc38587df10362c12389c63f1e391c3e3278f928e1746f4617470797ce20a45f447018cd6509c452441f865249d42e98e832156107c0b88d190d5e46e400992e11cf51bfe3ef8cb88d8f2e9c610905918c51b0e9948bec8d3b1ea464546958d2a3b8435586af0b56004a34ac16f191919d643d85fe8cbb2a1c34a868f02be1bfc6ba46518cb21f7c3f591b48c971dec80987ed1c2519064418b848b7b1b9c3788e248b2328ac53a4573898a1fac337870a89d3501c3874471916a1b6c37d8e4b28ca508a22dc36b2266175c6208cc301a1116631e88d71c6d0d0e767816c861b1edc1b4885513950b4e3b58c4c85932d9c5cf80f51739085e4418b7d175e2f645e2831708161a72042c07101090696826866501fe437c311418f84521b1a0c1c8cd119e110c6f8412796ca06fc5cb812717261f245c28b8100c251f40c18b99031e38145188c93134e295c6898b83197e235447695fb2865063e41391c30ed2204c564903110de13143fc4183824e06fc5cb8b81170a0a045b290610ec9049e0d28183037e2e5c5a48b851702049c5c5864101d636d45c1818f173233fc46d8f1c831f085c5c788ed1d46215442b818f19c1085e5c580eb0c822e145b288e7091624fc52c87d92865049e0c181bf172e2d245c08b8516ca2c3c54483170fb223940938217171e57ec0eb93752866102c52c8a5b1c86246456682c905a60c344b386e51c825012186d29507e90b265a48b85171e075c5878a89170e143494a86b91ddd085e476935f0e2625148eb88f112ee0182093cb85037e2e5c4728b650fb206940c18b4917020a045878acf173233fc3b2932f061a209c82f8839106e2e3c3b781270686295c5278a5b1aa2343448c88bd0e021b9403f897108b22e1c0218d6f059237a410b82290ef61fec3d8445989ee366454187b6824f2e5c329864b170e2e24720812719d90d0e7298470861b2e1446d8b650ca222049438b8914d236243e99432834b06fc5cb8b8511ca2e045a481bf172e269c52d8b8505022d9443f888117222e243e98d090d85060e0df8b9716922e045c2828116ca2e3400d8b9911b6060c3209051171e06944d38a5b10fe22047298b91171244945c341a597022d2400d8b9920aa2e120c1cb8b037e2e5c5b28b81170a0a045c6801b17321d9467f8b49068618b40c1876f1dba06945c3865d26ea2e3a0d2c82711b62c3c5448acf00861f746848a57149e296c6a889df18d624646b68f0d084e0b2411487b709a613f428c85171d9e16442b98b8318b2202418641838c5a2e2c4138b97171a006c5cc88db0f222e041408b65161e2a245678b951086210422d8b8700861f746848a57149e296452d8d5113be34344a98919117a0b240d291dd05d211644eb81d709d2048c23385bd0305116e22d8b9686872e340df8b9716ca2e045c28281003633fc1a18b4888e32e1c22dd08f28f90d0e5c28b8d1716006c5cc88db26ea1f645c7871908b62e1c06f8c6d1a1106fe1d48b81170a0a045b284710e0e2e2c1a181bf17310d0e5a48b850cea2e1c021801b0d4e2e345c781d70c9e1f6c548865917121ad42868a1d144a253c4c08919024237a41a1915c952323ac451470797022e145a48675170e27cc5c4870700361a9c5c68b8f278a1b9c3d0c1d70b82332a383cb4917022e1433a8b870c7e03ac5cc8cff20a2237c5c78f1d0cd62e3469e9191259119d63f288a51142198c33a8b8b171e41443d0447180c22d945c08b9307522e14140870708e219bc5c888a32b3e1e864758b9888e32e045b28b8505020ea43838b9316922e1c2388b8b0cb21fdc4524707972608cc5a48ad5170e1f2c0218471171619648da917101be197e6f4870712f906fe3a7806107522d245c08b85050222d467f8b6515122b3c3c88ae9170e1b545c790510c9e2e2c32f86591a7a34d441b915d0b8206fa36ac0610cd61b523b2cb49116a33fc5c28b8111b6415c5c988bb14d226846c4888117124c4c64480df171633b49e68b868cbf0ea45a488b519fe2e145b288df117629bc48c915d171e197c36ac8f51145036647a85d1026e197c06c92bd0c4e1c543b28a9126061b523b2c5d101b24af438a8dd70dae11fa3add29d256a3ef223fc1370cbe48d489992db0eca4fb481e40d9a01a03642e8865f22b5036632f88a3201a04dc3d080d922b201bc9f685830eb611fc45947a18cbe40342e88137236a3ce43d084fd256a02c443e4a918ba2197c95e86270e2a1d8e98193090996180a09bc65f11ea228c03088f50cbe373c36b81370eca2a4491a4017802e34723afc19507b9005e47a80168e9f2e145c98b6517020a041198240802f1f7c32f854900a217743af86250c4e4fc438882630a0600643b180170e9e1e3464082df116531fe4d08c86802f05043b281970dae005a3b1d0b30b911d7e32f88a30bba04ac63f86e50ebe1d8c2d192bc98ff197c451812901be592480f87df0a9236b4353865f11460dac02c8e4b1b9e31fc97b950b118629a453789a112323f245c091e92b513aa602c88ab0d6635c2478c30729e91a9e47886a711553a8e46788cd0886063a73fcd5500c1385eb308b4906f62e026f9cfdf24ad35ce1148d729baf197c8b04da58fce349a677c76f06523a0c67781651bb60adc7fc95db0026))) (q (q (ReplayFast.packedGroup 6 0x41dc305410b821612d45f6905903c617040ee94f117b6060c0e988270a46013c5b181d700d62ec419881e798163e24665406b80d63694125839d1aae21e41b082db0059042e25a8bed20b2078c605863703ba53c40c1882717fa0cc460b8f890216476c4428a1d185224e44fd896483bb078c25a81d303ba53b4479969b03cd07760e981dd03a6060c33d81e308721ac43b38399104e1ec44b2878728aa02447ef47078b5e3a2a358c1d31a1d19ee1d28e8e84eb302c13a8bb08873074c68284b518e64e640f189772765078e0c181d303c612d441384392731078e41381d30306078c3b387b111ee343c806923683c7074c0f186ba8c3312d49cc45ed8ba2196474f8bc30c050cce20582c083c7078c1b58183096a074c4138d1d08722f6c5b1905906664e6221cd5c311d63a2c8198103128a18642f64333952e1d9c847896516fe1ec45f684d30452193c3ed80430b821464127c9d31bd1078e0f1818303a6209c19984b519520e9c33383311a3a570c40d8c290ece25943d884ff246e093c0468fde849f1cbc0098cb1049e580a0f1c4b503a630cc6df84b518661a9cae68c1d17ae060c4138b5f172a40cc54e81e3081242c402c41e3938a390c25a8c330d4e57340c181d3104e23ac745889f20921b943168a02830712d40e9870b11d6060c41481e3201a1ac20f1c1e3030620a425a870b104e40cc20481d311d622843538ca70036301c21c8d05074625c221cc4b50e16074c475889f087219bc4eb8889238510e625a870b0d4e060c41495cd03c6479400d8c1316be209c74586e503a623ac4508ca70e0e3fb49268ccb13d5078e0c184b50e16074c475889f11421a9c653801b074a199c339867b03c61c1a0c1c4b50e16074c475889f1b8a2d7425a870b003630444139033081223ac3538ca7238610e405a8183175621046024439a38612d438586a7104e074c65388eb114210e4ac78a91113e18b481984091d161b94a228889138a2fdc721866f137510e65ae801b18220dac81984091d16341421c83a3175637c45bc8c050f024832421c6e7121920268068d49015a1d9647b83a88e3359ac4d446bb9a92018225ac82b2a1622d40e98827066212d48218061222641643b290e50d761c648c78da518be013c3b982248e33074c19884b500c2542c88988b520b21d9438c86eb009a202482f8bbb110e2c12404c82b16f622d487290592086237ca858e3f1582193c8228ad714051aee35d8bad2a0a29bc8288919180e45740568b7a8ecb0cc438c88b52a16074c030911320b21bac25a9043106e20e441588271d1e148c1b5839f16f62eb482f8765208a37fc3b38d72896b20ac45a905f096a222497c44b583a623dc67e88b52a16227c3168d0f074a34fc1989113201a3e246038d4f0969074e0e9950b116a1f7c582888720bd1d961c0873311be2cec55a8afb08ae1aec5d6950514de24641c747199056304a0e9c8270e321a9c4758e8b2066040c404876514560c7c4338c2b189a39f465f81d31036210a626c7651456219c602880917561c643538c1b104e23ac8198409238631b450089a71e463132636c331182244fc626ce4716b9219e51587651012209c38c8e8b0dca1a9c4338a91238631346538829134a301c5d6893f0662304c95b913f17d239945af4c4d8e321d944338a91101220a45d68a2b180e209c475903308123c8c7238b5e90cf1c64353882711d628ac3b288092066102419884572386329c4148c13175a0db46948867190e2dec3f892e503a5219e3b288270e3240cc40486a711d6040c7458a2b063e470c2048829175a0db46038b3b156a2bec65388e9106a162c37289a5134224fc4e092b717d2219c4214a2b8eca2024413871920663a2c47586a7030637c402c843915222a5c626882914560f945ca4c4d8eca2a5c38c882720663a2c6f88439152223ac0c1805910121a9c615958f17562de48e1831707ca20045704a9197ae20a45ea4a2b994e20a4474952093af56345fb49bb994e23a43c5882914051f7640d91ca8ecb209c38c8e8b0fba37c491588eb03061f9c3ef87650cb2228c1b592c911d60164413903308123a2c37286a70f7231ccad888e907ca356c02c8331138226fc4c0896b135602944dd8887077a30945798aad1d511f763f287df0fba04b2420d565227d1f763ef8331108220243ef93d90e32209c81988eb02063a2c37287e70fbe1f94353831f0b164ecc63989d70b5e014420487dd184a2ddc5c8882f1c8e0dbc5e988e914560d1c1a280df04521edc43b87710ee60184541c673298a03440a04a2b8c6e269449f8e43103e1bcc8568fff1fe9275e38c88090fce1f7c35393b318e625de413903308120cc44b8881b181e2d6c5d48781219525c65ca8b7b18262eb41b78d2891e32e345a48b81227e37bc64448098e3223ac7048808908333c460941d3904e3a2c37286a706621c1c65385c103c630ac608958f180a2fdc90f86b503a5078e414958d182657340f18c06901323ac47880dd0fce202442048f1904e40cc22080591d1623acb088df1086e102437286a706621f7442188f123861c1c653897110522dec6098c07249a2d7a4b8c5c117aa563c6028b5d17de075c31b93a5138923c602c87910fbe404c60c8c0317ca2e444558bef11d21accade89c490871f943f58841984620a46124809910e) (ReplayFast.packedGroup 6 0x364448c8754944f059c90c93e9226d1a5604581710d5e57b434a48479172289c45d47bf8f7e211c20c8ebe80fb01f427b8dc72305289e77f8b2493b32dac5ce8bd5208e415a4eac7c514d237e49f78fbe92f71da44378ac90f0e4acc40b47a18fd62c4219ac3350f424d9a4bbc6e11d760ffc19482af1e9e0c9c6f083df23fe1ddc057860286f73b3c43e433597320cd403040cb8ece032a19acb7f12ee2d8c1c38bed00862514610837b181618dc9aa935117b653c44bd81d713c625541da8919024635bc19a8ff292f725dc5b1894518422fb41bd8c0b0c6e2dfc3ed85c11eae40bc4ea8c2e92ef25144bd8bb117322dfc1b7837b18422fb4605863702821f6c2e089bb12ee30bc11984dd110e30a43b489d90f1a588c2558f89133214424f5c4bf1f2127665bf8bdb062e1f6c1058ac904ca204c4c088271482382a4bbc14112ee01824ebc5d50c0217fc06a933689d31dbc33986cd0ba643e4274901928ea126476749bba6a201824bdc061128a3a645ed84390f723edc46a8c2117da0dec605863716fe05042e0831712f630bc3fb84dd210e1da460b8ab7247e27f441389df1026144456484ab206125ee0a089778ce625dc5cc46c391aa407ca78437b86f627cc5fe8b990cce25140a0888718520fe47bb86c292ef221c4794971825245c2361c3f90fbe1da458685dd130d0dee0308b7f17da2d8c02189451842193c32c85d106f61b0c313936101be1b9467c8bdb03ae25d44a78a1d00b73084a78805a8d870dec32c8b7f17da2d8c02189451842193c26986c3095625c461791710f96037c28b89e312aa25d467b8bda92eb075c1c6812092e30dec36184970ba225c2361c37b0ba21b0c27e897181b6320c0a046c38cb246d21bdc37b00c605021bdc5d10cb21b0c1bd93610c4e0704981935286f71b0c5bf8d1f16c62ec41bd8bed008625144ba89710dbe48d24b8c4d30ba219646108bed16c6193c25585870a2e3a7c4f189df0182255450f811f0246037c0eb862512e22f6a4bac4d318422fb45b1864f0d6648d474f84ab0182145c4f189550246075c8dd8bda8d871d8c36186b322ae48d23b1c5d10cb24d8431381c10ec51b0e5bf8d1f16c62ec41bd85d10cb22fb402189451842193c26985c10a3227644f189df196e255450f8daf0d8613f426586030182047c06f862512e31b9480888d51abd25160a0923310ce30a2479cc290fbe25ea434c0d10c01219e47a8feb03211ed60dd8f9e8f4305043b48a1500c1194640988170b5a158225ac827096a47043d746199a6221d2193c3d9087e10f400942759e9614b20a0c9f317fa35544f98c2117fa074c1988141185e09d41938b7f023602b45f68c0b1f1213d63e19510864f30cc61783311842074c3e2832718163e2427a951117d913d661981d31cca142c3e28bdb09ea0c5c40d8c2915aa5a6409c8bb712e90c9ea1e832709ea4e54283c7eb098a352409c907c89eb0974283432797b6174461787c504ba19cc6108bed00a2327c5d88e87200e389c79c91ae84eb30cc0a08c2f066230845fe81d316c613d45bf8619181617443288bed064e09d2328cbfd028230bc0e9833118662d8c27a804d0a0d18660e9833116c613d40268b7f182e30849268bed1866141e2b9939489eb046c0568bed18163e2492f432796c62e641c388f7185e2ff46058ce9201a33dc5d894831462221c4d38c291c560edc32880df22e105065fe8c3302821f7c9ca425581d2039462d4141866230cc0e9825529e22f6c6108141023602b42918bed009e302c7c48b630b82075c6658bb1073a0bee0358d5705f654b20a0cc2116fe050421c8b63009a0c9c27a88770baa05941288fc510362eec61444f588722d8c13a8bed19a64e5213ac27517b50c9e5ed8c210ba218cc5f682758fb6382c107c6b1148d050610785d11a9219641d4881b01f630a402887670dfe1e1c7b481412c0604a4300813f1d750506263865919621cbc0db81411e8617f4351420f9762305c6108f89103630a466987671732302c5ed8b7f06ea0c5c5a18abd16062fb492b87db1c1618dc0f5822914821ae435b8981134224e413291f5220608341078c3684ab0cc447b8cfd0cf634fc2cd900d113e2d8c5bf8c0b1f1218b4a51939914021d9c4d39257045209d20e9c4b502161a9c0e9911317fa222482f41e38a0e0e740bb8eca830721f40b280608217060c0e9882702160d4c27a410b904e074c0c181e3021613d474595c3206623ac33781c3063e0244181932b0ee60954913895b064e22aa27ac6190216060c25a81d3104e1d9c4b284f519a653b4385ce8b094a40ca0eeccd300c1042e0ee882703a6060c0f1810b0e16006c74595c3206623ac37284090386228418f836b012216bc18187b512ca1dcc12a8d390f4121063168e9116ae219c5e747a18f0218b443288f1110e303c5ad87a110822894500913f173a2e7c433c8e91b851e865c28b8717024f143d048419232269c7918b9d11d221a47974781944e3062385c10b0306074c41383528cfb25b46d2824b00d619f443c81311b990d4e745903311d6111c0e188a100260d4c2d787b48d630e3402187db03ae193c2e089530542390c091902f0bd603046d84439873e3a3a085c4b517da042c5bf87db20b2078c60586370b8230cc0c181d3104e206c1988c291f121d9c4b284d30f0e)) (q (ReplayFast.packedGroup 6 0x2852225c87708952cde0528b0b09a613740088b36962f19b482e4a13a3da41a24cacb2f0dce3eb2494c5af086511fe37386f1254d099e73189df04ce450a1fdd00700c1099e41380a51616025c04e882b10622cec59b824b0ede1edc69384d30fd2146458f410981b612dc33a40a587f6018403a807700aa01e4029805704ce3e043e28929165e1a9c3358b43106202948b08b13161e08cc4ca8c20814b24a459788f504ce19ac4a38b2b00ea01dc02a807900a6015c7c086a7168620c436b80a50f8a026c04e8b1b17da18645098b27166604dc91a847f23ce04248b84929814a2c7c03a807700aa01e4029805704ce3e044948b2b254e4bc419885d30d9a20c446e8a1316361c145998b1711621da454e933892532c3c6148b07070e24a2614c73304ba02940288b1f00ea01dc02a807900a6015c1338f810f8a30a431b8b27287a2c6c0db8b130e4e30845a1897d11d631ac65f8d13162d06de2e88673200e389c0db94c49853029458f807500ee015403c805300ae099c7c087c518522c9c88a9400985319cc0528b1f00ea01dc02a807900a6015c1338f810f8a025c04e85d1287a2c6c5f68c2922d2146425584d320fa189c70f81291626228c39388eb168530a604c809d13c6277c1da8a1f18421d245898bf98dca401a494c0a5163e01d403b805500f2014c02b82671f021f1404b8099160e193c9268b270cb246d4614917113c6037c7c340a59cfe2cbc4948b43014a23a458d8ac18e1a0182052c929168623ac00d8e7f014a209c0e99033158222b42488071196620541e392f2958324a45a188eb00f201dc03a805700a601541db8ac0814b24a45a188eb254e39fc597807500ee015403c805300ae099c7c087c504ba450c5208a47130237e47218c6d1c0a2c4cb348b0719722c8c3378cf517f2029265cc099013a191c35a874a98db02741db8ad11646487c59349299cfe2cbc03a807700aa01e4029805704ce3e043e2883111ba450c51e8d0d14262ccc030866f12523d545958c4d8dd64532617c8310c3130a68b490bd2801308603a807700aa01e4029805704ce3e0404d809706de36725bfc8871fe923ce47585e88e6b07ec1114319896e17fa133c73500aa015c03a807700f2014c1338ff500aa01e402b807700a601d440d903a84cf0c6410587350136025c04e876703ba2c7c0f38b3f0fbe074c3ed88f32096099c1b5822924f222943d988d50c5a134cac4914291e71f7c3b3809b013a26144c082a1148221d446a8ce70f0e18b44794319961e2dfc18c4c1794ee2cba5bfc05500f2015c03b805300ea1cd45bf903a97db237c4748c4c96ff206c7198b3291e712ac8b4448989122d3245fc38108d91cd612e88f314262ccc1fd851f90de1dbc4bd8ac90a3e31c445f80608a3f21bc3b7897b1592204c638884f0a3e07dc7a4808b18d9147e3b787870f66147c39a48f380aa015c03a807700f2014c4798ac19fea284e4438b0e921f1dbc27e87b70c46410431348f38fbe0fee0f38b3e866b1dbc3db939306c90c664418b3e83cf220c5874169a2820c620a0c7691582312a08dc8f51141016e02d806081a71e1c3c484c70436087c794807280b7016c47a805b0cd60cd444f87ed26cd016e19a8c2107f60504030805b0a461f9c4b691eb11e6227c5b180ad17620e8c3bd88d517b6075c08d8bed0b82079c80c91171f9d016e030814107f60cd402d8c290fda1da43c487870436087c25f84c702ca034a02dc90f185e01840a083fb066a09743bd87bb02364d445f6805b16fe174c80c91170d521abcad68f5302d232b499b817080b7302c26e8c210b8218dc5ed8b031686305c7c4805b156e36e40e781d713fa20d44198d80921f0184056833487f73084030867316c633845ed81d729e219bc5f68659066a17041fd889b073a2ec46d381e687f7284c19a81410e4601843378bed184217043398b6319c22f6c5cc838303ae53c43f3804f0bca33a432c862d2a5a4e245d8822901d6079c1a483fb134a243c9868e431971338650994470669284e5cc8ce100c219cc5b18b99142618b432c85e519d219bc5f68c2f18422f6c0eb805b210e4d52505c6e5294a282a02dcc21182e3e2455b8e2d00b532e6372805a942730bc5b18bb10c5a30842f286590cde33a45f68cb9143226f46708bdb29e2075c6c68bc70282016c3728a131f1133869a8919e997313744988ec298b72bfc55c8c5a894b0c0c2524cb7897e17bc3964ca7852a07fc6f183bc991b0e8c79a4c8b9c2e2d9c1b88b46990f0dc47264c6d8ed23b62626cb430d4e2cba61bc01b15d52ff647c8d5e978712dc94e860297771d9cb114bb79d9e0f7a5bfc6cd00c12c460458e9d20561aba582c96701ca0d4256bd09d063e1aa2560c7e102ad134637684d0957b180430192ad09952ad665f8060953b155c368947482c7022c0cc819502c6157c05f4a9180c251f433686d70bad28ae45c8fab18c61b945c58661170128560688602918300643bb865086f30b7c0ca8072830f1da4b118379030e22fe2e9887d03f602c4879472d81b621f20c3c659030e369a0b3c21b043e01cc0b3927a830f1da450a8673009e3e94b1196810aae15741bc85d30bca006c44d88970d9a591443e86a311621b9439680db03f62d0403688130442209c6bd82291182061c45f8c2091832bf472588c114de) (ReplayFast.packedGroup 6 0x1f541c6821315c61924259824f0a2d084e08d8adb025e2b1c54b8acb071a029457b807d20922b7c1348af30faa00d401885d101b237a457786b11309046e0528af700fa34fc565807d159e084c56983991a96046a109c269014a2bdc03e904915be2bcc3ea812f158e0e1c8a2897d18d600d40198348825f029457b807d20922b7c1348af3006a00c40198ca90cce2b4c567821315960dbc09742138fce229a097c7d50426365203ec26915e6029457b8035006200cc47b8adb00fa2bac198876f14962b7c3e7812f19521b745698acb06ea197a097c26915e6029457b807d15d60cc43b78a4b15be1f3c2ec88f715b623d4577803100662b1c32781d71f62278c4aa897502422b2c1bb869d15a501f647b8adb11d62c0c47a8aef11aa029457b80330dd61aec3d48adf0fca3834567814915a625b403e93630c6604ba3d4c8f715b623ac58188f515de09a457980a515ee00d401887cf0f522b1c65486dd15a62b2c1ba9287194237a23d4c8eb160623d457786eb11ee2b6c1348af30efa221456580ad15c51aee1348af30cb2221457142698f7609a447a8aee84d31aec134839915b6029457b8ca9158e1ea456587df0ece01f456f80310066193c4ba891112a11eee56780a515ee1f7c806811a84d31aec1b580a515ee1f7c3b3803500622a5c68e8acb15de1eec8248ce715be18b43c487db04163ec44e982688f77029457b87df1a3a2bbc3dd8aeb15a600cc46a88eb11ee2c0c56d86eb02922b3a3ddc0a515ee1f7c3b38a4b1b3d1aee0528af708ff1f7c35d40a5819a11fc0528ae7006a00c40198061201a352c3dc836b220e28c41da89a706922b4c1cc839d15b637a456540cd819a2bfa330c7110cc11e661cd8cc288ff11fc567470b8fde448a23fc47f11062bfa267c5af202a140a23fc47f11d62c0a23fcacf08fe2b2c01a8031006e23dc56d88310f8a0e043cd8ca31bd111fe0528a9715cd02962678b030e1623ac23f80a50f762bca08dc88915c502960528aeb006600dc38586310c2a28044d3847f02361e643e28aca8f3322841b580dd1ad11c2e57f87c108fd1c1e78c821f1d75133e0528aeb006600dc37d84cf0c2911fe0528aeb006a00cc01b847f15fe18c48d386148c631bec373805b0d4e2bba292ce6714e911fe0528aeb006600dc4408ae3235218e45779107145e24fc30a86fb1a662c0a0a0c09d1895029623f8aff014a2bbc31c91a908fe2bfc0528aef0c72006c581803700661bc4309887f15e600d44fe8c931b2e2bec3e38adf02820182052c47f15fe1f040528adf0c7a46a2052c47f15fe22045719125014911fe3c8847f11ea251a23fc01b160611fc267c9fd192600d401b852488ff006c5818aef05f71bc40f3c033006e185208dc1e702362b3a133c8dd1171079e0668aff0f7200d401b87eb03ce2bbc267826683cf033457f87eb15be1fb43dc8035006600dc353894510621e6c517893f03ce2b8ca1382fa8237033457f87b90f2200d401980370f3228bc51882a1127e0ed408d87f104ce2bbc3538b0311ea251c17dcaeb0df61852133cadf0c6e3ec20f3c6090c62311208dcaf30f721e4401a803115961fdc9379145070e2b6c7328ac6819b220c56740a590fe2bca04ec76d0ed6285204dc4ad171d02663dc87871879025e6318cc7117101e64f4854a80ef0dc46c840758a46018202bc7e70ede212c3d787070e1501566f8910c803f014c00f803118f1014e0f38b3f014a2c2c030809b16564bc419886cd00a62c1c87c8673214a4ce487989d713160342029c0cd164e079c59f809b165601846d388f5165e11fc9788b1b254e026403a807700aa01e40298057012e3e040528b0b0c7641447d68b13143e099c8c787c3163d026e03080cd164e026403a807700aa01e40298057012e3e040f38b3f014a2c2c04e8b0701362d0c35388eb165e48bc31d8b1f2186265204dc09d160e01840f38b3f019a2c9c04c807500ee015403c805300ae025c7c080a516163dcc37d809b163e1eec337918f16662c4c64680eb16360524587409d80c2079c59f80a516160e9c339809d1686026c3dc88a4813b079c59f80610ce6029458588eb155d026e0668b27013201d403b805500f2014c02b80971f02026c04e8c2e8133079c59f8bed163602645a188dd182d026658780a51616079c59f8bed16360e8c03a807700aa01e4029805716522dfa04bc09711aa30840f38b3f014a2c2c69f88df1635025e58781e7167e025c0528b0b0fce046c68782fb164647ac3168b1b165e308404c809d18520e0c1b68b07162659c4333824b163e2c9c23f8749143a287c49c82670c161f3c59b8b3285f72c6c5978c21014a2c2c0f38b3f0fce148c0568ae9160e2c9c027905105f62c4a614c0a51616079c59f809723d618b43f38d0f1636046c5978c21013202740668b2708fe1d2450e8a251272246482d860b25a6037c269841718ca2c4a066c0a51616079c54b8b3e812f30840528b0b03ce2cfc3f3809b012e02641b583a707460e745878b0716362c4c20b846b1382253c4d0905524360d1c593822901be34740568cbb165e2c8c00280cc9843029458581e7167e1f9c04c809d16861a9c5978c2111d634e44508b07073a0184589900d164e11fc6654c2183ce2cfc0528b0b1842489c58d4c2183ce2fb459f41a5a30613dc0d24b3b8ee6)))) (q (q (q (ReplayFast.packedGroup 6 0x29d46a08b988e7f238c77d91da8337066c2b785a50d7220d4373947d110615040308af3170e334c6248af72386220c0308cd3172613141f186b311ce115c50e8db909a61cfc04a87ef1e3209ec30e8b4903fa075c788473f91ce115c52089c116ca3e3439f4af7898a1da4590803c8b2f165c2c98db895e729a42d286e728fa220c2a08aef0b2e4ac42a280a317322e5434f8b9295df287401781cf0fae2a2452085411206209c3ff8e51172920d677d819b91ce28742d286e728fa220c2a087450e82075c2b6858d1692239c50e86e70e8216dc3a281d5140e1a440a58d631106066c41a8a1d00c23aec22b91ab170e131433881fd0c0e2bae0ca8406906b0f8c54482c307fe0b642ec8b830c92103435d8b950ed2205a0cdc883143a239c3a281c715121d042db81d51ac601840cd82c30bb219248d58b87098a334c3388dc1172631240b28835142a36e42698cdc83373aec0cd807315cf131c2c4419b81aa066a0d6ca4f14b234347218cc112ce06b24d9c8e3123619344d94ae5916a0184413965d208a32b4611876f02ca3a0a571c1cf0fd12b7e0eb839123e634222d2c8830a822b7ca3e80610ba61b34357814b0d521b9484e88ab15c6131c2c4913720324edc2d290970cb60c7a571c01b1732018436688ab11aa43e41f1944326722e14ad08b83082240a256fc88317190f6e0e983da95b7209c62f950a8d4b1fbc3838095a3da02520e0c3290382004a00ec01d0ba61b34b5b909c838310fc967416398622e541b98bac826704cc0948602803b05bc56d801d1d9e174c0e181c12ac6058c84e401d8ba63b3c047801d038605bc1f0944b0d490f6e4158c3082c705bc1ed91970aae4a940b1807295b71b346b041f5820207d498c4a9d856e56ca03bcc35172e2ebc5b0950b084201da297c08b0a5e22a499c8a9d0f0e2c4425e817095a7022c0b886ae959f006c0308acb0ba61b34297941908024ce41ff916b098e1d4c33694ce959743e40304ac7983e3024ac186e7003630520bfc3c1078605fc3d3425598122ae45b08dab04aa17821bec37d16fa566c5d74a879a420cea0b0c1d5039e05842de471381d62f445f184170e2529565e990511831292e4188d8f202101e6249859300be01e24f1c66f00c127566088da117c1274e7ea8c048427084c5ef49cf8fd235324cac3f12acd06467f187ed0321254612e84ed106225424c5c65f0b7925f631785bc92eb308c5e98b770e4e2e424b4cbe7180a30445ae80eb0c7e00fa4a8c2332535014e0298c5a9297014c582494780a63e5a018c03100a6275232ec0530062197212ac03100a609524a2c03100a62b9220ec03100a61072499c05300622a1a144c03100a60a221c7c05300620e3a1adc03106b524be0298c84835b00c40d6492b80a600c4637484980a600c442446ef8062014c37741db8062014c0ed4927806231ea492c03100a6273a491c0532aa1240e018805320150d46029835091ff014c49248a780a659e2439c03110e51fa601880531fe11f5602995e68f7700c40298fb287eb014c1fa47a980a600c48c947a780a600c47dd4715806225a2380c0311ef9001e01880068dbb00c448146bb80a600c47f3465f806223fa324c03100a63162318c03100a624ca317c053006224ba174c03100a60ba203fc03100a601fa309c0531255017e029805e8c1b014c49345d980a631da2dec0531245145e02990028a2700c40298d70867f014c64c42fb80a63172134d0511691093e5e885bd1799084e5e4905116a1079e6ed8581118104361b2810d06c1077e97e9132825f06f42df411f974e23a45ce411b9a1a31ac7ae920281a71fa43b78e56819b01bc32840a583be03fc0a1407d969a189a01bc7110e2a004a01aca9f067e1b6a018c031019900ce3d387b2806300c4498807d15ce00cc01b80351606006c57586310c2900d608f8aef006224c403e82fb15cd00c60188adb00c2029457b80d315be23dc2cd403181a62b7c03e8ae7014a2bdc01a803300622b4c08f8aef159e0db41a489a5134224fc534811b0c5e2b8c2cd88eb13062c0a08dc033006e184c24586f1023500c6030894b014a2bdc0698adf0fca01f457380310066463c21c8acb158e047c577863b12e9047e0698adf014a295457b40d380fa2b9c0528af7006a00c4030811f0c6e18fc5778ac722ca034c2918adb159604bc4be8de907022b3a097c07d15ce047c31f8ac700c218dc577916515b604bc581803518d6079c37d8aeb159e4aac569839f0e01079e498807d03ce2b9a08fc07d15ce04bc58180610a16029457b8033006e047c563852315961f6c73f8aef0de2439c7d8411f825e2c0c030807d15ce00c4019803704261bec3788aeb15de59548aa84ab0182034c28b89e312aa047c1b5870081a701840528af70f721f3c3ed8af315961d9c0694213959e00dc03e8ae70066184c4fe8d5100c2029457b803500623be4569821315de397c3358adb12da0e0c56587db1bd1084e01b807d15ce00cc30989fd13be142c0528af7006217047d885130f9e12ac8128af2825f0184285807d15ce029457b8031006600dc00d86a715d62bbc31886370c1a27f450089df12aa3ec43e787db15e62b2ca659227159e2b1c56d83832011046e61b8b0280fb029457b8035006200dc1348af300fa412456f812f158e046c56d8a971596) (ReplayFast.packedGroup 6 0x30940a5942126992a464aa87b900c234d4337889f11ee1b2c46a95c300b616345bb87c5184622945c8911318322ab40268b5b1f9e0ea43198c0f1f52219438c863b00b22b947d58a6d14de390c48c887292ab01843dc91130b1a306405688650f522f943e185c11846148c2738b5b009e08945d4944718322f4c52a88e903ae016c665801b1f511ea603091130cde297cb38922f2b862ea45ad88f714aa016a2c6c0610f72444c4438b8f0f9e1f445c38b650cde297cb3880ad2b864bb45c08b4910ca016c8288b848093045c6048b6101d62f641bb8c1f158e53546d581d7227e332c500858d12aa269c3d48048946f307c37286eb1ba23052515c7d115f1272e4d88648931b05942e882510895236e27e8cdc91b30d141a3822b045e22ce07780f100a5224e2738164911f18949c191668e7f1cfc5f147d38fb62f223e5c13900991f065f187db16e91cfe3e58c1a8c733dd41a38baa8bf34a1c6fe8d6c8b4b2d943ed8b868b2b087c78c44e7848a4dfa223c4471395116e1698060835b1e3487d878e8337131c25f8073014e05e44c5417f8ed25a043c641178b4a220c446854100c251f408b817f098a2e3c36b8d150baa4cfc8f68a7716ca00f4699905f170a56d43e9831717323eac30c8a670b6e25ac573845b116105fe08b888300c22e3c36b88b1110606b45c3817f1106018408b8b8f1a662e645a486d728fa1694446854114ee22ac5c295b507221f5c44a8a51149e25ac68684cf26722e0c0cd95a0899f018426385890eae0184263807100de45ac30392b502c9116e4418061022e2e3c6998b990b4a4ce457d8b8303371a340cd41ad80c2220c08b8b8f170e223454881ad10ee059499f8a7708b634cc3eb95b50b4a220c0308117171e34cc5cc86fb170a1b5ca3e854115f6131c2c48eb70f1a16dc6ed821b20be186418b8b6488b7018413dc6d7116106b64418117171e018436b88b100c2220c08b8b8f0dae51f433685ff162e131c7a08d33173209ec06a80730efe2a440bf85a50a8227d499c82d915f61a3440b81ac84f7235446d88b313ea19020d6d5a71106018458b8d3320be2e6436b866d0bfe131c3dc8a2b14d2299c6fc8d8912d622540cd88b311f250cc22d87e32871066e1f189f525860efa0bfd47d00c218b44418b870c7a4cfc08b8b8f0dae17fc3298b49162e1dfc5c58893111e21f44418061022e2e3ca3e86d71a662e642ff84c70bae169476780db116229dcad38b8107c62bec67f868d20e625e208bd47d1106150439981170c7219345c3815980c24cfc3168883098a41a43018ebb1b8257ec5c5827b01a1045ea3e85a5110615040308117267e2e2c0cd817f098a195c8808cd30c063aec5c98dc115ee2e5413d888300c203445a4954f01623aec16186b311aa2a243e081590c8223bc5cc86eb035a244c44a822906d60d94153427b89de33720bfc19b11aa220c08b85410b4a51f45c58a8900c24cfc5c3817f0b2a1a1c37586ed17322b045c287d704c62e5413d87ff099d09ee46a889504f650ca267c5c114ae29647318e43131a2492131c0610ed2551440888170d3e24244288b41040a22c475d82d7206212fc13185f7016e189a0bfc8830a821694a3e811703362e2c0bf8b950ed255144088817104e220c5ca8769170e2354544887f00c21f5c19f88b917322b0459e8b4111621acc26789b2867f17043eb8a6b14da398c72182cd12363ffc41286b900be28da0bfc8830b4a2e1c0cd88d515121ccc44685450a860cfc5cc8dd3103e200c5338a6d12d6390c48d802f0d661a2ca0c817f17050cfe44185a528fa045c5c3819b11aa2e2c0308ac1170a0cfc267c27b1f190cfe3eb85430a8a22544d98d890d722bba13dcb85111a0dac1c884551c422d240808e1f099e401a0cdc8ad1106045ca3e8b8b00c24cfc399819b098e27d45c288e71156220c0308009170651f426389f5097e13141f18feb172a22343598ebb0bee0b7c13d89f10f721cb44418b85151216945c08c41081622545288d8912d61aec34683be84f71db43b3877f27e2580c083804f158a0eb4147419b87c6220c030819b13ea4ce45c28b8311ce22ac3598ebb05be37043c7878d0f721dac0ac860320fa195c5a48b8715be392420484110dca23445cc41598d6617e4aa780d10c4a05645a441a18c3a1e320cdc4e700c1045e2a0806128fa1694373819b1272182c2698cdd0926164c3078d891bf2220c544873f1732236413d8457067e1d9c6698aff170e15bc35c87d7112a045c413881120bd045e2e087d711b222e45358a6d1cc6390c166802f0342045c4a3433f91062a2406f8b931892418444a879706d608a419f8b8101b60d9257fc6e700c21d9c6698b8723b628646868dd31172381c5ca4afb87c6220c5c28b99151251f42d2868526722e0cad1841114ce25ac4d583bf077a1a2c14a8513172a1da43284af392d626ac471c51307791cfe560827b91c6182c269888300c209ec669873f106b1f5c5c3427b91062e14471860b09a601845c98c49256e50cc9928b87098a1fbc13d8b488e7f2234a19889518a211520cdc54128fa16943738a6900c2066c3208a1d135a220c39f83e307fa27d45c184c70dbe162467985b71732236489c88b90d16209c1e08295100a20545ca473fa8fa169453480610336190450e88830e7e238c5c38cd31726)) (q (ReplayFast.packedGroup 6 0x87c16d80b700a2189425283af06063fda1d7c3af090d11e608b94b30ece018423c858d097e133c9ea458d822e32f4a594479a9661d9c03084790f0e131426384bf0bea17f47e286a31876486223cd4b30ece11e43c384cf80c2131c2f8944288f32ebca59876708f2315403044798ece21f40308ecf178a11e430284c713ea22c423cca77183e01843b386b30dbe334c4f88ac117d6235461a85c108a7108476442838cb601520e6cc310dc2123c2a38a27182901de5ec8c31157230d4ada83db099a207c3dd40398072163408b80770f7227bc3dc80610ece22ac4568c2d1d761f0c16f8f1917d501de01c858d0f72045c0308077039a045c01c806100ee3aec2c687b918961e245f5821f0fb62df20e6cebb0ece30b40e68f1908a507363b38c2d043e1f145be407791aa045c01c8b970b1a1ee42a0806100ee22c41f1933907fa2b3c2638ae717b230543c3878f0b6e21dc3b5876d041618142ff80c101a218b43ab8b61183e0e0c0eb833b1336390c3a486870e9501de2c687b90a8201dc3b4968110dd01de08b8039178a23545cb858d0a82018461888b1050621dc3b38c2d00ee305400d86af2a3630d40a58a931076131c26689f517b101de08b80390b1a0a0c3b38c2d0ed61db4053887700c230c44588bc511aa2ae43dc85410a8e151423c86050f1e17fc068954f06f2187416f862d16c22b9c26788ef08ea08842db8c1f186a24049dc8baf00ee073417d4479822e00e42c682830ece30b403084c508a71f0c5f5428380c2045c01c8c3111620f8c5e288d5172e2ae42c687b918961e243c38beb098e1a8c4fa837905be05e40c58bd927d230541418c1f1a66373c61a8c0907b6104437d8abb099a299c3458af28507150c2a28547022e00e45ec858d00c212fc5e288d5172e2ae43ed8b7d043605949ea8baf188e102c0cd83bd12d626fc23290370fd1066e14d829f033500e62c687b900c2169401c866f23da1c1c83442798ece375417b952c807300e402c80610f72444c2c685a51d362934a78805b08f2532c0568541079a3e248688a6914ce29b453789a112d6390c48c828304f223845828637160509e603094cb258218b43e1878b0ece32dc812403980c21ee4889858d0b4a3a6c52694f100b611e4a65804f015a15041e68f89139e074c01c88b906960e749608a6914da54b49c4862d132e24e46fc8e432872090c3c581650d9622c499c84c70c0a0304762838316b22d448368ab716ad00e62a087b90b1a293403085a5079a3a6ca65804f10e600e443b8eab02c900e648a8061160e00e413c85fe80731d9c43c84c70f064ce44588ebb05f2096c01c845285f30be4a9a4b0780c21e1c43e84bf1d9d273e03087690f0e376c25f816506f50f3603085d30d9a0cc484e86af12120f34458487380c21ee4889858d0b4a3a6c52694f100b6532c0568f89139e29a443989a1160921ce3dc858d0b4a293402d806122263a6ca7880ad1f12273c537891914da390c53494cb15fa11e44398268939f3a6c03080ad28b21d9c449928290e701842c694cb0c5a253ca3789390f72444c0568f8900b6273c439876920da1e1c79b85ef275109a65c082691715273e03087b9222602b47c4858d1d3653c44e7805a960b2d646008ba701d6498a4e7c58d1d3601843dc91130c5a532c501894f28de24e408b884110e615142a18b5120da2d2c8568e010de6105c4e74b039f1253c402d80591c9623842d38f151ce20a0ca588e950d16476a526c58d0b4a1ee44758a4d2b852bfe18f801329be2342526c06111561b2e75d85f7149911e674d8061299602b43dc9113169e2f445e6824f1792193c3e18bd50ece224c365805b11d621f445080dd197e529c1b58b9d1f8a03ac23c8dde8d970184a658b4f11ba36ec57e8b9d01d6377c5008939134e29a41a488b9045243522d2c0610f7216342d288f7076e227c27687670f0e131c2fb939e8b4b01843dc91130b1a1b2c026857309da1f042d287670a3e074c19887d315f249e46a488a511aa23ac02d8f890f0e22e42f78a6f12324ea457dc05908223a0453c4af980c2444c026857307522bbe4c68aee869f0d3c43e4aef8ece01843c384bf27a91b2e03087b92226163433984391d1e570c1b5805b29e21b2c3048adf09da1f043b3851f0de2495c0e99423045229ac73182c91bfe1f4e3e98b6a95bf018433984c50ae604e4548c6070c063aec6e081648d97163456f80610f72444c5488aef0d961f042838c0095df2f345b585070fa52b7e3dc80610ce6570c02d84390b4a334c3a74a918f7210e45b38ba30fb6141c5cf46cb80c21ee488986732b8653c402d8e8f06d6163420b86cb0a161f6c2768b710ece147c6cf8f6903a63bcc6c881490452037c4c1c5df1eb632c2365c0610f72444c2c689830a0e1b2c5b649839e96334c5ef46cb862e1ee403086732b86016c20b8e8f06d6444c2c6850707f2367c54c81d317d22f8445d8d9114de08bc48c89951b3611941f789328a0f141c2b9458d8f72045c2a080612966444c2c68c191722255469a8b771a5619bc3e295c3113e2294611805b11aa23dc1b586cb28fe2a440898af50cba300c2e880fa8cbb105c556854100c21bc44c181491bfe29a45338a6f01de03c4115822f127226ac48c8e1b21b2265423584650c1601641f183ef0e7a43e4607865d0d22) (ReplayFast.packedGroup 6 0x4c4c86e846a85ef228c475805b082e235418b805905ee2564943835514d229bc4d089191d5e436423580df122e2d221abc0bb0fbe018444c835719c61e021abc0bb0fbe15044dd889906ae21e443d87e70fca12e41d484cf2392074c30d85f51159197648e90128beb01841f185f5001201622fac643103616965f28bd311d212bc2c6ce6d01e9133e03088ad197e3e6ca348406897321ec030839f01b60ca46aa8781090e22b475b8abd032a4a721abc0bb0fbe018444c89bb0fce1f941ab839f0f4635543c084870ede22b465f8c83205a089c75b8209055a0cb4575929e890f190c0e991c9025a206c4568b5b17a60f8c47480f51cda3fca1abc0bb0fbe018444c8da713761f9c3f283a906ae121c455806102ca21944ac86430d661b5c196878103a604b40f595b0890f018443e941d0ee22cec06883afa4c21b7c300435780c21744398887c86074ad405842f780c21b34ad6418f86ae2e9a08ac7671caa018205fc091011a477a05dc0bb00c2444c08a83af0f0202fc0c742b992b2186c181913f142106fe03091130f02063e4048865026622842cd804f06d6186c03088ab115a1b7c3668ebb13ea0ae416f82dd1c3a0ea2099c8650f02186c47588f700b609a44438a5516b502fe03080bb222604543c083af037e1504339867b1d1e570c44f836b00b653c40c780fb02521b7c3668ebb12b21bac05f887d1ed245d427e84cb142a04cc10093e7130504a607d80610ce648d430088b10252189c27e80d1099650741978eb6831f02ec08a83af037e018433d86732b86227c747836b222653c402d878110ca1bc405f887d0a4612e42a08487031e1ff44ac8729022e2044aa28817104e4aa40098b41108e1ecc4588a6914ce29bc26986b31d7624e44d589190d220b0ca80861502960164725844d01be11842b890a7038a184c0e38a3526e22094438888708d62e120c7c0610a461cd433995c300b6444c3c088650de219eca788e8f06d6186c98a942309a629a453789a1127224643058637025a13c47678059031e0bdc93b92c901ee221c1f18bd3095e2dda07bc8b105c23aea05fc05b00c2148c339861b10f21dcc3b8876f01a2088c19894230c0229a453386b31d7622a44d089ab099e016417c89590d22052c35080f7017d133e7e480df017e052c34889588973024443e92a92519121e3668ad688f32d545e68dc317bd0ebe0df80bb2a7a34140308439022a444c2a08781044a01341d78633201a19644758fcf00b6112c4438bd316b62ddca3f8be5181e1ac41aa8a4700b22b9407a444b97222e145a48b65170e2e34375877c875f018405d8115087206fca9e822522261e046828541075e2e445c284ad16922d943be8317170e19bcae18fcf00b62e341aa80591d061dbc9644225844a463c02743af80c2444c3c088871a0a2f4c474843916b62ddc041866f17ca1ac44c289c51ade0cdc24640839a0a51fc5bb80610872013443291130f022d6c31d8bd311d200e42a095c31f9e016c7c48c0f06aa01645728619117216dc2e08a6917ca24e404141bf822a018405d911310ee05942e881bf087234144c68c3904a2371c432866f0b361ec494684d32b862354413805b145a22e45348a6f12722464305861501be384420495db0f0218ec53c8b48837f018405d9351037d0ae615c8887171a12e45a442b996b62a9c18141bf80c2174405d82b90cde112c11488930ce6174c08a91131e2e0ea40df88a1110e23ac7d48ba917a637fc02d435797522e745a58b67198e1df45cf42b9822a0ae405d4303981e485c5d442b9857222941b5889f11ee235403091132b8628b402d85d10ba6175443b879110ca0c0c6078ba917a62ddc5c8947f183217e432e82290a163f12181c05b00c205944438b8519fe2d9445e881b062e29bc5ca8919065a475215cc89f11ee570c02d80610ba20594889852309ce21943d48887171e09a61348b84839b221c5e9418fa7b2063c2ef411580c21d9c65e84c5022a01843b38cbd098a12fc0cd84c7017621f40e686730572551c35142b980c21314a6580510ce619ec25f876722261b8475d85fd027e02dc1ab8a831662023ca2a41cd80c21d9c65e84c5097e066c05d81cd1d7617dc44f88a50f1223dc10f83a8839b018465e84c70ece02ec35181cd11ee33ea0e6c0610ece32f426284bf033602ec0e680ad075235220e6c54100c21d9c65e84c5097e066c05d93a910fa444c7e282290402018426386a300da0f3445582b911e6235402d8f891cd502ee08b94b30ece1e1c08b94b30ece018426284c7097e066c05d85fd13b5066e4c693d48177045ca5980610ece131405d811582ca17447ee844a8177045c1d794b300c21d9c43e86012b7e045ca59806127521d9c43e84bf0a8202ec3578c150f12045c5d7830317b22f142058b9707ca311ca598061098e1d9c351806d097e131455c8541041622ac15c88d5186207342a1819b077a26b44b58997134226fc19d86c91d5a119c08a822916c2196c7e243af822e52cc03084c517d612fc26384ab06062f643b38b9700723aec36b85f10bee307c43e93a927aa1e244f8813f178a2ebc10f88d5016e102c5be83ab06ae01440a284d316c23bf48588f8f21410c0e08b94b30ece15040308a7708f21744625816d11b64f543c384c713ea22c43668ebb0bfa17dc3c4813f1582))) (q (q (ReplayFast.packedGroup 6 0x305455c8061183e1bac45c8a6712d626ac0cf86b30dbe22a44fa93391fd62f645e28c310822238a0cfc541022e009c61694b3186a0c3c01c8069182a307c37588b914d237e43cb8a6b1cc62fac12e8ab9115623f40cf85c10052115c2b786b9059a0b9447f430f904e20ec7288c30861b196c5b04255822e01a460a8027185a018412a8beb05ef22c435986d7115a067e01c8117186a307c375851d11fa20c42e08a4b08ae22e49b88a6914ce29ac6fc89ab1cc61e5c3488029033e05ec172871484ab045ca598061116208ae3f78706842f1fbc3839100838f0fa40aa909308cd068e2e086be821734cc60f40bb8e4a4662049c5d121ed01de3b580f91d6901a608b94b30a8201842e986cd0d5e045c0138157185a01a430284c7159e2f140308da711aa2e5c0a586cd003630d4565944303162f6435184cd0ed220ec61840698ba61b34567951a804f045c2a080610176042ca5987670fc601a460a85d30d9a009c84e86af0d5200f454994511d06024a034c117021602eca5987e316fa1f845f58767172e018434282f7186201a403b8165034621f483c8c1f115622c456088d507c62f648958317066629045238a49132e1ac448c8b6108da071c10b8605097e4f5405b8d0a842f018406080b1067612fc62741a380c201dc034868505ee045c08580bb29661f8c5be8b970072150461a83db034629dc9518bd9062e085c60486190b6e2b9c22588b0842f01840b28dcf02da236c05841a3822e02ec08594b30d0a0bdc61a83db00c201dc0b280691862150c2a287e316fa1f845f58ab90072150460f8a370b8223746e98a6714d625ac73182cd034622c4a0c86b90d160f8c5e287a7297901de08b810b017652cc3f08beb00ee307c3f180190ece018411593d506fa2ebc34282f718622df45cb8915178a085c5608bd9062e0ccc1f2840b14922464a6a8464842f045c08594b3045605b40fd80bb0fc201dc60f806100d21a1417b87e316fa2e5c61a88dd07b622c422584c7035901de00c8117021652cc3b3806104564f540f780690d0a0bdc61885430a8e2e5c53b92a3042e1954a7e8d3300ee2f12115c0692546042c08b80610ba230240f7868505ee30c42a28547017652cc3f18b7d0fc22fac01c822b14ee307c62185c104aa2ebc1868ac118690c361ed8619007e0c3c4594255822e042c05d94b30fc22fac1158a77183e170403085d11886302443d81ef0d0a0bdc61885450a8e1f8c5be80390f460c3461a83db0c3200fc18780df04aa0e5c1b2430d90f623bc21b8ce50942187c708422b8176042c08b94b300c21744604887b03de1a1417b8c310fc62df43f08beb0ece2f6410b87a3045641e460f8c43158e0ccc52089390916182c06f84d303120c32115c117021602eca5987e316fa2f6418b80690d0a0bdc61885430a8e2e5c01c854100c230d403b83db0c322f142db8ae72675085e08b810b17b230240f7868505ee30c42a28547017652cc3f18b7d0fc22fac5cb8061175e085c5e28cbf045629045348471066630d44768c1e86671ffc07a422b975e44ac5ec8c09134224e48fa88d9082649fc02988ed01de307c621848a842f44ac5ec83e5081612bc6bf88d880d3045c08594b300c23aec03481650be23702034c10b022e52cc05d87e10d66018436b87e308a623541998beb183e170475d82c30d0a0bdc61885430a8a151c5be8767172e2ae40348dc1034630d45608bd927aa029c1a18baf178a085c1f28cdb045612bc02987bb137e1bb44d586908667045c60f8beb0a82018466e88db09a630246218ac71fb5068e08b8c1f18622ae401c854100c20f6c51b93711172299c53589ab1cc61a44842819f066501a608b810b017652cc3f087e308a623545f580610dae307c2e08ebb05861b84359868505ee30c40288b7d0ece2ae401c8541097e17dc2fe93d5175e0df403488ef186a0f6c51b9371117229a45338a6b134226ac73181a30d224214199c17b126501a65d78c1f172e2f641d5834300d22f145b083e50665114e03086d7183e52cc3708ebb0d6601445f58767197e29744568bc517b20f8c16f81ad097e17dc2f885fd27aa2ebc1d5840b00d20b045b042f7822e042c05d94b30fc62df43f08beb0ece2e5c2a080611fd600f440b869f1022551446a84c7097e30d441387a505ee112c45886b31d761b5c2f890ff183e4f544c38bc50b82114c5d7444b93ea4ce45ec8bc506af10449a390d685ef018490485ef11622d0443e410b817601843ef87e71376042c31688970cd61964339878110ca369c4ac86e705ee32fc496812685ef02ec3ef87e512ae0184085866b0f0217043c889bb0cba23a432c88650ce6225c3f386430d0a121c33c805b099e112a085c0bb0fbe1f944ab87e70c861e444dd865d062e00e42a083570daa228c3c088d511d6016c17b84b9195221942e085f512b218644138df5021517d603085d30d9a0cc4ad684e98ede3a0a267c887062e00e42a0861915ca0164a3090d71fa226a225cc64300c23f3c2258959110e1bac5f28b5b0b82193c38c81d700b21d245728a1f06ab398c07a42f7914623ac02d86d50f02190c18b805100c2186c14082f706aa049c7e78133110e25642e88be516b64a1c3588a6c86ab228c475805b082e235436a878100c20d5494388bb12b213a40854355882e29a453789a11232) (ReplayFast.packedGroup 6 0xf8c08b8027185a52cc4148255007201246fc8a41103e1ccc8808ac7098a28bc7218a29135601a460a8ab90a821a4403d8bc503fa16dc43a8747062207540e7893280f7056c0aa81850d75011e0248df9148228c448c89a7076a28bc721893f145226ac12a80e9022e2e5ca598069182a009c6168ab9007201843598ebb0dae0b0c60f8ac117b202ac618882902fe2fac1158b7d22560c5c43a822d008e01ec376892703521a420bfc117156e05fc604422d8dae307c0ea83f1005211b45f5838104562df2023c8290a86151408b8bd900c21b5c60f8ebb05862ae401c860d124a1fa4499892117d608ac5be912b046209ac1328047066e3fca0c2c40d126505fe03085d10a8a151c08b8bd9157200e441485c10bd600a45b083110cb604443a386e50d1a1bb4803862512662ebc62380df07e206141a480c505f504460ea81cf124902ae08b80e9296601845608bd90dae307c75d86b3009228bc7218069182a150457b93e717d605948e78263181101260748117296601a460a8027185a2ae401c854100c201245e280ab02223aec161823502fd044608b8049178a01a460a80ab004e30b455c82f71862207c11a4049822e52cc030822d1862009c61680e9197e150401c899d09a633747678049167a30246f28beb098a04441488229105223bc43e91ed16fa38145d792b908820ec4338829baa12181a024c1110a82018408b94b3004e30b40748cbf007208b4618899d09a633747678291045220a447788ed00d2305443b876d05ba09744589339098e2b9c302954f01a20a6c87e850b00923a345d7429b97d637946048f6b0c5504462a08061022e52cc0138c2d01d232fc01c822d186226742698cdd1d9e0a44114882911de01a43708ebb1152044414d88770eda0b74115821f17d6379460493190c560ccc5a682d507bd0b765be8e05175e11047ec429b80c2045ca598cbf115215040138c2d01d200e41168c31133a134c66e8ecf10522cf46048de517d61314115878d16fa2b247028d07175d08b608b94b30a8201843b495011d760bda055c0e9022e2e5ca598069182a009c61680390a8201845e2829b11da23bc5ec822d0d6602ac0bfcc310ed205fc57b88110be22fac41382632af902ae08b8c1f00720184055899d0d22134c3728ac705ba17445f586570c4508b608b80e9053623bc5ec88ed183e2f145cb94b300d230540138c2d0072018411682f7186202ac4ce869109a62b1c16e910117d50bde18788b085bb045c55c803900c215142a180ab105237943488c090dca1bb42e886230c5618b432d80df16c217ac50e8a1f129e398c0648902845b0a6c458811700d2305407488ed183e1ae42b788ef178a09545cb94b3004e30b455c80390a8201841878c310a8e20a44ce82f709a6101c66e82c305be0b6416e85bd045a2fac2628f191b821fbc0538b7d2236197a116c54100c2045ca598027185a03a401c830f186226742698cdd052208a441488ef0a163794604822d0666232498c88c506110cce03085d10c4618ac32d957927d6041a187c1172966009c61680390a8201843b4954515ee204440b8beb104e2d04485830d967a302217bc1950d72045c5ec8ab9007201842a28829133a0bdc5f584c5220202543038c0916fa207c33893ef16c212c449942f7832a01b435c856f1572137460485d11aa618b432d8b6103460e0c50f8a251cc6246481b89028537045c5e280e9172e52cc0348c15004e30b40308feb18622b045ec80ab05363e64348429b81d2018469986e5022e2e5c5e280e915822f641f28255004e30b401c8061183e2b1c98d85d1119a102441394bd0f2a25ac26989bf0c463cbc18640ab941a258450385450a8e045c55c80390a8201841f294b107821024207840b081a0a7c14d8805175e24cc02987950f2e031405584d30452037c66e82e581b60da212ac06101d234cc56094d4846b150c2a3803902b61eec0aa8933107e08d20cfc9ab12d60a7c28987bb113a4c6a074c0e902a3235403088ab14ba1b5cabf40e9822e30d45cb94b300d230540138c2d0072150403080e916fa05445f5830f272230242e8819f045a324c53588b9146e1b5c32a85ff098e112a116c0610ba2045c5be94b3004e30b401c85411c0a1e543cb8baf09a608a466e8e1f27d6036c08381b306d211bc1d8419f80c2045c0138c2d02a22fac03482f71829054608b80e916fa30d4a598069182a009c616854100c2131401e8c31033e22c441d85430a8a151c08b8ab90072150403086b31d761b5c1618dc1183e1bac576891314d2299c1168df913561e5434884d319ba029c28b865f02a216f20cfc1170072009ca598b97186a30b42a080e900c2131401e8c3110762df422586df15ce440445585c30b8e2b1c47e8431122614cc11482330cea3ae45d740e9822e30d4a598069182a009c6168ab9007215040308255061e067c26291ed0fde085c11586a515ee17fc68a8a371e323024618862d0ce2307c45c83790a8e15142a185e116c229a45358a6d15ce03a46fc8e631c8616dc166894a833f045c5f58255186a2e5ca598069182a009c6168ab900721504030830f272230242e8819f14ee373c32a8bd9032a45ac16183ff178a104426184cd02b605740aa8ec114d2164c2498df90ae20d420cfc541022e009c61694b3186a0c3c12a83e300d2)) (q (ReplayFast.packedGroup 6 0x11c0e980390a82018478f87950f2e216c269822904660e0418b80f50b3a08c466e82c910ea2b741b08409124d04de45688f711aa0f340308d551f12016c3b48af711624264408881704c61b8475d808f104e16c415682af0fda225c44c81e9117233740b2805900a229a4537872d1eca268448c874f24a6322c5828bef13b1012608d80690a82011c1e680611aaa3e240138049026e26ec1318117a9e20184023866f0ce618b47c4805b004e00e408b81d3229a29a453689391bf2390ca5a829110821e2c23c8a030a8e15142a18a9f24fa207c2308b51001a252a09bc0610cde18b46aa805b0fda225c65f8feb00b2513c52e94f11eda29a453789391bf224644db90d9296901261f1811b00d2150402383cd00c235547c4805b026e1fb402487691fd64d44aa2803d1022205c46a8899098e209c14a8b4111724ce48168a6700b225ac6538e4b0779012602381370fda1fac1f1811b00d215041e680611aaa3e2402d80270072074ca2782d50d661b7c75d88a913ea4ce416194f100b23db45348a6b14de37e47318919296a0a4457d80491f6e0b240bf8f1e85ab1fac0308d55289e074c3f683e300b646ec45594f1113245345348a6b14de37e47318919296a0a4478f879710b608a4119838121b20c5c164805908ca084e20495e2826f011c1f1811b00d215041e680611aaa3e2402d80270072227c46a88f71152098c0e98213229a513c09b8a6914de4b0421c8df9123252d41488afb2672131c84585fe852355ec6004213a19221dc6254137808e227c47b88d500d2016c08d8541079a01846aa8f89004e51645358e6314d237e44d088a506d600e409b82131609098e3b49545102e21bc4e78b388427009c5348df9008e074ca5a821312d22eaa109c21317462e7c5d28f731695084e01c8a691bf21e542c98a6b1cc6268408b8417262652b410989c708c2044209bc89f11ee23540308d550a9225ec0e990bb0a5a0b2478f890b2909046e023802700c2067c0d4822d026e011c03080270a82067c116943d035219642e880ad00d2016c1e680390d86046c01e92350c063ce40e98ebb1b8203443b58cdd09f221f43c684d3294e2b2416f82551962037c07f8b4d0026327420493a114d229ac4d08df91cc6178c9314255a36e1cba08dc069008e01840138541033e08b4361943d035219642e880ad00b60f3401c84bf22e2037c07f96030eda326c197820500b2392c12a82631c8a1b942d98f6d023620645348a3d03a61b4c4d08df91e3e0b24b1a8e1305024c4a131c74f0ef6134c58681d327420d3453488a5134237e41b596351b7a18e212ac72f239908b60d486590ba246d440494e322e2474c6ae41a9815a1e842b985070099067e03080ad033e2b543d093630ae5067e03085d127d6196467b80ad00a2042c45188f5036e31a2034c541008e0f34013803900c21a9c4758ac1076e32fc7f58069171e30345f1819f015a352c369810b821612fc5df419f808e1a9c0138c1b17a2074c02c88eb007201845118185180210244ad890b1f6e28a45ac896b0dfa48e20c2c6a7144623ac57f9173020501a602388eb115a0f8c0308feb03a632fc02c83b715821a9c2a083cd004e00e445586b31d760b0c024806917aa2ac46088be7172606145118c05081207ac37386bb16f22684a6580dd1fa9061601380470d4e563c5588bd511d600e403080ad1a9603a45bc8f1f06d61b9466d8a3f149226ac48c90a7206e24ca034c039004e011c2a083cd0d4e23ac5608061076e3fac65f8059115a0f8c45586b300923aec16f82c303a601a40568659030a45c49f8878c830b018402380e90dca352c1b58659201a01641db86a7004e150406f862119ba042c56291e72c0607bc0c2819f1346324c32588e902fd067ead58348830b0b245d28a8d147e151c2a1896b033e1eec1e0417f9f4e102c5b98a8500f5042e2e88bbf27d6279a074d0c1196101a60348039004e011c2a083cd0d4e23ac5608061076e3fac65f8059115a0f8c35980491d760b0c5c58bcd14462a845ff840900f61b943468e8b296245cc4b5895b137e03747db8bee80d300e401380470a820f3435388eb158201841db8feb197e016445683e30d66012475d82c303a61824511840900d22f845c38a9917921b9c03dc6bb1bf208d434889af296101a601c890b145225ac40183bc8093074c6098be9185657340248c070dce5442024cbd71856018405686592a422dec7da870f16bd011e01381170a8201846168069182a52cc0748049145e24fc023807b18621da4aa28af71162205c6998beb1682307c55b830c80f7045c07480610216045c0138c2d296603a4023882904aa00e40248df914822b045ec881f00d230542a28a31134e28bc721893f145225ac5cb8ab900c201ec5f58ab70b8204440bf8c0910061a2c34385d111621d241f1862d078217fc5e280ab898e4ce203dc733022e018402394b322022b1c60484c5009228c44d38a2f1c8628a44b5825501d22e5c0348c150a8222c41f1807b0d161ae4055819d23ea073c5d78185178a103ca5e418580c222c4399933903fa110419485b70b861d24009831f0c5a36acb258305053502ae02388b107c6045c0138c2d1052095401c80491bf229040348c150a861514514896b157215043f48875100616dc1e081fd178901ee03080471162) (q (ReplayFast.packedGroup 6 0x1f8c1108ac905be204c45888270d664eaa181cbc5116a1a140898b9702a21d9c0038061175e3ba41b884211eb205b45348a67298626844b589ab00ca1a3c11486b31e5622c41f183bd052a205c3288e5900de0c0c302430f8fc240445f5430da14e436c4b342f787462ca203cc0791e6e18dc5a842bd9cc6324c29e41c99b0e45c20e3cf59201e3f220d7c6430f02255c38282b8829b430c8ed410d838e214422340ed86560432041ccb70f0d01ee25f8f6680bb1964634404981b6041c0d94047898a14ec29f85a3207e312a01cc57300c1009e0e98c9e800f011c013806100924d4402e82f7000e1a9c47a964905f6016a003c049004e011c02e82f70c8601849a882b90f0223a400388eb197e22b47db805907c6186c5628fa705a9001e023805d0092018403d9351004e0ae447482f70c860c5c3fe803900b6020c17d8007155a2e44611965d07020af45348a6b14de37e473189190f2e21d411882cf124d001e474803900c2221c5448b9320c21efc15e8a6914de37e43ca911b1042134c2c984930a96208c70f89e910ca12b4003805f05d203b40e4814d035d0bee30d874f110e25d217bc027008e012402e80610ce602b423d8aaf10ca255c46a88eb11ea016c3c0808329ca253416ac8871845017603080471aaa01ec9a887fd0092009c01c805d08121e0415c808300b623ac81988d1197e209c42986e500b237c4206840f10ca0b544438b49172618ec2cb8db90c92124c4d88da885ab009c023804900f601846aa805d0f02020c02d840911d6234481988531be221949a882b9197e0164207840d0dca209c3fe803918462d6c31d85971b72192424989b11f39020e024804700c201ec9a882b908121ff40138039116a23740e68cbf0836106420b861b06523d3c7898ebb083e256437582d51846597445c8a691bf21e5c3ca822909a60d8444c889b073a020c2e88f4685ab237401c88871726418445c8a691bf21e5441085930926272c2a542b9923a2f4a0e6c05928c2104448e41378c9e11e203cc63b1e6d017603080471aaa0124013949b008e04dc15c806100f64d443fe8049004e00e42a08781039a369c65f88ad12b201641f18eb700ba0af402d903311a24c6c42988511be2004c2e58ca510ca06f403c88ab110e1acc75d8b8516924f1448682d92472186c40b89571f7240fc96a9363238d0af646e88ba80bb00e45348a671bf225ac3cb8795077a0efc2c9849305d607cc0ae815b0c9226c436e805d0a950ae641388312066016a0e6c0490f02011c03088d511d6016c0e680ad10ca04cc4a6918f12ad073602388eb00b620c446a88bb14de246403093510092190c0e6888700f107366a38b84826f011c030807b26a20124013854100f2221c5c28b49026e355465f88ad11561e049a486b31d760b6440a81c710a2232c22380e90c36219425684d4838f54dc22841379692018446a88eb11ea016c3c08831117629bc48c915d0c8602b4099918f29c901e62b8804700c201ec9a887fd009200e45568b9117a62d6c1c1813711aa23ac47a805b2cba1e0445d8a6914de37e448c8795132a0b3c03c4137972201849a88bd316b60e0c55687fd1b4e355465f88ab12b21e0402c8ebb11d2075c0e382c30237184c85c407b8092011c01383311cfe046c4758137144610240e688ad11562ad48e4895910ca1e0496483e30d66016440d881f0dce2ab4611807b17a508d603092e51c323edc8e4864306d6186ca4d821387ee520a0e6cac1023504de08d8ac10092011c73f8781026e4f1447481cc826f0124023811b02fe472409b91ac82ff23ac55a4137808e012403080ad0c860c5c19889592392150c2a28e7f0f02046c47580e91be20b8c3728d4b004e016445586b31d760b0c964881b10060f945568c2315c201ec57a840f159a3fd44df89ab214d046e0238061009239fc08d8659015a016c19881d3004e00e48e489590f02190c46e85450a861bac8a68a691bf204dc0bf8cf70c363814a4d417f8f0223748e48643229a207c53789192592206c6118bd328522d6c246823122ba0fc42904137a392018432c85d1015a074ca1e881b1846517c69687948237011c02d833100923e2408d813729e2011c013914d14de24645348939009204dc030866f066200e48e4895910ca1e040bf811308f6190c40f92c910362ab44ba8c2317a6517ca14947f15ea08c486c84cf070208a402c8213124d05fe0248781008e0cc44ac91c9004e00e403082b9231e190c40f92c910362ab46118bd328522d6c246823122ba0fc420d8932826f018433783311cca33dc8e488650f020ae446e8cdf1ba5046e02389bb008e0cc47c4805b03a60124013803929e245345348df9022f50d440d82bc80d3131456a90c90fd6468c30391ed0f950126023806900b6012445688d50236009c2a083cd00c235547c48137229a29bc48c8a6b1cc629a46fc898111ee045c45886b30dbe3aec161817f114a04fc11a822b0ae62b7c0264235808e016c0138f89229a29b47218a6b1cc6299c4d58a691bf2268442c81d30e5200e42a08061289e52d414885cf05aa2f7c5f08a9917ce2fa498e899d2ca21a4445384d3029608d45cf8cdd0b6a016406d82dd9dc2070216ac5c123564dc46028c0715422114088417f808e074c46a805b004e00e43f587ed1132513c1488027296a) (ReplayFast.packedGroup 6 0xcf420b80c9069a304419b88df10622a5c45d8e95020a2e321a6c0c916ae0c3c013805b04762f3c673834d17fe41442f38c0c869b1f7c5da40c984760d340648c10869b55dc11d802700b60c3c19bc791179e2dcc19e87270e9d0c3e013805b04762f3c5d288df061e2f841ab8bff066e0d3491e8e311f1238dc608434d974a037411d834d18221f7c57c9278869b009c02d835717fe2e9406e8b73061e2f843ed823b179e237c26e8831069a016442f8705050e30344338c1286af2e341ab8c110fbe40344454357974a0374013830f209e018c0e9805b04762f3c46f8b73069a0d5c02c434d96ae2e9406e830f17c22dcc11d8bcf1b5a32fc4558c0d1e9a1acc7c943378c5a18fc7da8b568193339c3338e30804f0cdc0e980c90d4e303411d8bcf11a210241a68c11004e2d5c1bc8ad107462f845d280dd16e616348ae43798d4e303411d8bcf069a009c5ab80c9119a2344183833710ba10245ff8379174a256c5c69135197e2fc21bbc37722ba2a3c4de4379869a30440138b570192234420486a7181a08ec5e780dd16e601348ae89c113ba3d5c01c8be0804f0cdc6098c1103a61a9c606823b179e55dc8298b7309da2f8407a802714822e946fc904f1bca2ffa1a6c0c911a208ec6738905088e0d3433383ec869b03244688905088e2e94692805924f20dac67384090d4e30345ab837917fe19641a6437984762f3c0eb88e9191226844e08d8d1719032619b81d307562e941bc8ce70c5a49e41b587670fbe12943728c130d4e303411d8bcf111a2a9446786170b7e2ffc718819d1e7a2d5c0eb8b8d22c62fc47488841143a287c4a789391cc603240908f7b0a1e136449243ab86f21d9c3ef8ce7171a1e1c65b888a86f31b941bc8ba5066e30443538c0d04762f3c0e983a30f3a10241d58b7306ea1f145478c9f137a2f848ae8cae87572e941d18bff066e304c3538c0d04762f3c44687ed2aee227c5ab8e95171a458c9738e9117e10e8e19b81d30d4e303411d8bcf15a22f843e18c9f152e2dca1bcc6e501ba2dcc19b86a7181a08ec5e781d311d20de4568904f17c22d5c2e080f503ae193c780437981ba2dcc11d8bcf062e30443e286a7181a23a419b81d317fe4c2c5f083b7069b49045f843378d4e059a086cf7f02190c7e18f8e8486571f7c7c187671a6e48a430b8df2863f129464b430f876e018211dc88d0475098e27c9098847726ec60a41ad8b820662086d18d119a04344684199a8364ada0c8c8ab115a066475b840709220b64a61865082cf3fac0c8415389523b3a0a8c091011a0c7a09ed48f027a53a2073c63108be08ea00ac0152276039a00ac1511fd6235466980e711ee0054441830f17322e345c786eb065621ec0b2898d0f463ae419688b0802b30d460f8c150dd600520a8ccd30d9a3c9c07394430b9a131c4f240e799a61d9c07383370fbe4094131925b0a3e0fe472c84e721f214bc0c340e78ece1b5c45880e700e201b41ff82df05b2582c5dd84bf0ca1039e36b88b11aaa3fac3b380e70fc60d3443787871106086c26384bf02a205941bc907502cd039e36b88b11aaa3fac46a8cd30ece054c3dc83ab035a2eec26380e726720544441864117322e1c5c68b8b17061bec31e83a321a10eae3dc86d7116235547f588d50f0a2b24835881301ce209c1d5888302a330540a88c3487572e5c5cc8b87171a2e2c81c8fab07473444a1941538ece21bc4bd8ac90ba6204c793815321110d3636b88b119a63fac3b387e310de1e1c10d84c7097e059499c837903362c5c3e681df0c5a1d4c0b385a6866f23f47f5430f9106334c5c38b810ece29dc5c787d70c9a0c3c5348d8928e21f8c4378787043e0cce2638ebb28850c3e441888d14ee2e3c5cc830f170650645678ebb171a4b5c3758827248d0c3e53b8b8f0842318c6918827171a1b349fb94428607024442b87f482a322c41f18685116a05443b480612276039c60486fb002a30b453a8a69132e0c0c5f584c50cd22c84818860716fa082c0608b9722560cea181c831217d039e3b480610ba244cc32a81950bfe175c8b584c705b2194200ac7670d0a22d40038061002a039c5e2815106562ebc2108f5914d2299c4cb896b13561a3c35988b107c60ef414a8813102e16b472c87870f1a18145cb87e3041603041be833a81cf00540738b610ece22d4003806102a20c0c3598ebb0d1e4b5c4d588271f8d0c0e03088b128320ffc200866d22d500560738b610d0a22d40308165002a0adc5cb832d02a2230499e88b128325194263820b04360f8c1fe866d14d22df48958607132e0466060833a802b01842e88cd3002a224c4bd401580c2059419688b1172e334c45a81511fd62f142e887670fc62df48978bd914ee10144fa848508ea120c6218729002a131c3c6803d03f21544999918b104e071406f85e081cf1a1445a806102263fac0a88cd301ce21ec0b285d1065a3b9c45881191dd209444c680ed1d721f8c1d8411980c2059419688b119a62fac99e946507fa082c10d8a6917b22df44c08d6e81cf22d434281510ece001c03081190606307ca0c86b31d761a3c07389ab0f0e286c18743038ece1b5c458816d07964ce49118ece823322d40a8811306562ebc5cb806119a62f141818c871eb23bf408c8a6f227624646c68bd886571d9c003806127d64f5425f87870f1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1847d1867317024b94451836b113e369c5d2840d0fbe2ea440d8bad197e1dbc0c8440d96ce2e7418b850b074a2a345d587f71fd62eb40e982c9148228fc51e8a49127226ac5198d0d12322adc9278ba3197e03a45cd86e52b520f94206840f08da075445586b31d760b0c499880707721a4a1d2ce7f023d047608e84a9074a186a254c6cd09690e9633984a90ce6570c5d880d7074a047c5d383a7111a25ec1ed82c9147a3434a1144b98bae18042ff80d101aa131c3b686a2896b19cc2e98601074a0cc403380d10a9a061c30d44a980c2312c262809c894b35149a442398472104c1a241f18c1a07c44b7429980c22f543538c1b05322d744758cbf1fd60edc0e98be703b217ac50e8a1f1342398c07a8b79152e03744e94299a9962de45c98bd50d4e306c3cf88eb197e3fac2768fb71782074c5d583e505323c7a250c6e71659124e03f8990892318140608ec48913241c3cc9182890f195c9fe448586d60dbc79a8b6a824b131c25f84c50ba2006c3b4887d024a156223ed25b0d3511ee3ba881288ef0dbc5b54471a74e37c2237c85510ae4de422380131c224ddc8c18aab16d218aa22fc44706bf2b0c27f918306be18aa22cc0811791114e61c8ca90d390e6669d83fd0731112e41387ab03a510de1218a9c845f20e41178d90886b18cc7208e0f0fca1d42218cbb31f91108e3378ed487f3401462986e509a657d445c43f78e2a1d2205fc0bf1be50fb650e8a191272343478485271f550fa67838a6b117105062e884c5028101a63378068875f158440a43a19b1a35fc6d942fd85fa377219fc1f704ad0c8600c84fb27c10b6e0c58b4c84c71f9c1ce9359049625b40f1952d009e19cc098867d118e0d9a12cd3a91979095660d8157180906065ba8b7102af1bc4373805b0036009a09ccbe313fe306a09ac2550302357c46a9351026a2ff43fe815704b221fc09c425991aa2ae460f8beb172e30b45b08c150dd617044188a4b11721ae435b8a6b1cc60b343098a35110e20920abd35102ae0b5ca5d42558e1a4d44a3d41818e1a4d44a3d80a517fa4d440c08b97171e2e1c5c98b8b095a11620c0c0a503024d44443825504b2220c5f542599abe23549a888831812309c92182d702ae305212ad351110630b20c0cbfd26a23bf40528c428273220c5448b8f170e2e34830864d0dd60cfc45c4135a6a21ee416b8698824b24d428185b1102102962e88d5f0e1a2ff432d81350272049475d86df0d9a22a40c080a504b1060615795010ca224d42ad82551c8904d66af865b0e1a2ff49a8813528320ff475d86df0d9a0ed415781811d9e0344b0183d908fa11dc0a141818cb6174425b84ef0eea051483e95fd04aa060429b41358cb604d212cc70d26a252ec00a87f905ad04962e89351116217fc4fa84c7297502962e88139014a22c42ff860113ea12ec2bf80d1102e081443e40a58742174409c82590e1a2ff46af8ebb0dbe0ed44548321014a17f4068814504c6004c39791952a8a58ac49a81250c51098e73b84352985051627c8ed2814b0e842e8907d014a051424b8c5329850516b0186510552004c6fb862482731da43ba877701a20ebc50a413584b22ff409a83a10096098c1da81390eea0344b01814484c722c48bb89f482731b7c1da95fd027241f40a284b72c0504e606884ef238d04d69a8870d0ba2357c5fe94bb22021da457b84c519a63aec1da88a90f1a16845488a1504c60b6c564855b0a6e204c09c813520ca218212cc6cd04b256b216bc70d17fa4d443b4886f0f0e131c25f89f5141e194445882d71d750f368308faa85571b7c75d86cd26724cb4155409d90ee02721dac6df1d761b3415688c08757235445643a390ee1802130c88d074506e699c8260836300740694147836206e40a343a3910635aa1ccc3991aee10ac244928a86f333647e88d9a86b3191c2598fe886af170431b84dd0e92266428c81cf008a248431841c9a46a072474f4225987254f41124027804e25621a6c3a71d1d0cde41388cc84c7127c13140c9a10a298c2114027804e032447b8bce861f442c3a5423b8102199c9608051036e0d620bbd363008d032601380c911d6016a03bc76d0ece01da064c02711ea30345c680c9152e2dcc0bb826717c2177407a8a491232436402c8915047630443938ba51d061dac024810711364fc2133c1a900c108ee3b380c9152e05dc5b98b8d004e23d46068be10bba03d443e8a491232436402c8e830dfe3b3a0bbc1d3106230443ef897a8193032460887670fbe05dc41381d31e0a12d20bbc0c918221f7c3b388b5004e23d47c48bff171a303422b823b02ee0e9c2a48c3f0a4618b41878d2718a2092c13385b1026235ea187c457174a2c941b692fb1fc229a426989a114e20042133c7df0ece3d846938c5104960ca42d883672d0638f20bbc7df0ece009c47a8c0d08ae2d5c8288ba51ec2349c628839d049605dc2d8804f1af508ee0648c11116a009c47a8f89181a23545b988b914d6398c07a81dd17c1032601388f517fe2e3460688d5106203245b983170e4e1f149858ba517c223ec03040c9911a20c45ff88b5004e23d47c48c0d01922e94960823b14d2099a11dc1051d22222a082cdf91cc103264188791116a009c47a8f8917fe303482892fb16ae29a42a48c3f127218b44ea402784762f3c013805b061e) (ReplayFast.packedGroup 6 0x1ddc13b422d865210041e48b4d06d1081ea32914c816b07fc05a877708e6089c13b40b582be016c194914d14de246410183e3080202d41f084091f9a4b2205ac0610652081c59e80b48407018419482ab116107fe0af8e7f004e0184194822904a2080c0ff824310fa28b42e8851d045a149c02d9429139a1644a1245279456308c3e28b768a4313b429e451d80c20ca4101887d03ee4cf2164c0070d1d070601390cf007e30045e68c0316e21df45ef408f85922182046c08f011a0702164c43d0591143e1ff92052511141e6c1878689831774741854d0eea041cac98f4687331f942298d7c82fb23dc1cc415f9cfe23541cc94f080470cc40138609146626ac22b81d31cfe001c443878123923ea440e8807103e1a5c347817d0b7a361427a895702be008c31d873d16b659c4a3f88bf16ed057e3e289550c85008e6dc84e51fea0a74175815f18ea39cc83340218042008c19d40b5997e235447b83311cfe02d47c4888d08764534251832909aa130445883e314de24640ff83c706c20dac1ce839f09f7123440d926c89ab00642ea902d093a129e2ff86c10c09128e1988e7f016a3e24446843b197e23548a68a6b1cc6299c4d588f70e5221640e983290d6622a437086df0556059481687790946129c26a8ee1038216d42db85cf0cde297c5e184390f7221d496484e7910e51fa26ac02702961a4205ac8eb0169027e359888d03b210ec73f809f29e21a1467784d51f12139c41882d520c1139e4ab949b117229a4082886489ab0ca47a785d1246a15344f344c18ef240b212cc7e9099e270c73188832202174425a8cbf11d62fac12c84c0899f1fa41b6846d2bd20fbc4be4259997e23ac2e887b90f86096461644c190ea209c45888d3078a05b44848c2d105230c225ac059178912a62058d8d212252c221dc05b186910be2a38543131510b675d81ac863f0c7c96844298e82182c2c789448847195c87543c3ac063342136c7d904d90586410882303aa058449783c303e6197a0a8c1512c95103e458840d88c60fb61578eba874b20742de43598ce206b2155c6e105550c663b38e830fc626320d6c165063206b2195c7ef0b290c9e06883b0863f275c06842db86520c9c16d83e0804f009c5c64307860e070c2d98012860310b421742c986520c041828d1907b20b6c1b442bb90ea0b442bb85d8804f009c4418c1484ef0cbcae0426fa4ee0aea116c817102654dc2d6907e83631db48df41ad82ca17fc30084c1243201ca033c6cd00ce3b3c34a418f81ae063c5d7407f80fe10a20c8c82f0c91063e4418b80823f2cf4469881307a2174440988112c3a08145a284bf016e18aa08ec76f063d03664ad818481af186c03080d91756047408f804d16ce2d2c73f8ba7031e2e7c06b801b174a49341168ba2831f39fc2b940d79cfe2e9c08e8b4b173e193c5d888dd00c203645d580d703922e8c6638e3681af39fc5d38bb111ba03640308bab023a2d2c35986cd01ae292a06cc11f16ce04745a5818f081a2e740c88b9f035a1f7c5d480d9174239fc13b8ba681b306b43ef8ba903222e7c08f8b67081a2e740c781b1023a2d2c32c85d1089e03645d386b10efa27149ec86e5139245743b793e309fa53f472541ad823e0474206818f17020ea46a481ac832310340c7811f023a1f941d48e0c831f39fc1378061031e4d440c8418f823e04741649351031d0b2657487650b3509be5d388dd176206c41d288d526de212c5d6843b1702206c5d4832b0b3606b20d8c1b111aa39fc1378ba711ba2ec457f8855120a16ac2d7869f12ca4f62137c1b1074a39fc9168ba711ba2ec20d8c06126a239fc08f811d04de2e840d883a915d106c61378ba1023e2d9c0d88ba9174e2e7408e8b4b173e063c3be86590ba21b9431293d91aba320a137c1b117522e9c5ce811f16ce04745a5826f173e063c13bc81b06b22eb46308bb084df1f949ec876f109a213c39041b180c206463ef811f0a3e074c66987df173a04745a58ba703ae047c5b38b9f0592193c2e08911148e287c35887490ba2331a08fc11d169639fc5d3840f174618ec663811f03221f9ca23826f173e0184211922f0cde23ac5c08bb107da06c45d284a90ede034c047827709a613c47848ecf127240b4534946484ef39bc13b87b2895309bc5cf80610322334c9ec41b183620cc21f6cbb1173a2e6c725967a84df590473f840f198e04745a58ba7174618ec08f85c10322511c5ce81d70e92289448c87e70a16139c30d876704de23ac5d8875507da009c29790f884df064430d87670fce103c2858893114221f465f94a704de3f12033c6cd00cd047e73f819111aa34fc08f41ad91122e820c8c1911cfe2e9a0c8c40d0322590420781ad17021acc0348610835b04745a5840f174618ec3998cc7173a075c1d28bab035a2e7a207c0ad2c8106460c8840da6a259020c8cb81023a2d2cb2080ad174618ec3998cc7173a0e940eb8745143a286449c8d0d1e6e48bc4758bb11bb23dbc308411d80c22e042068b9d0322047444c8d2e881b064408e889900c219cc20687ed084647ac5d48b9f175639fc5d388eb015a2ec49758ba2881b115c0c8811d11320184339861115aa34f45d58e7f174e23ac5d88831059228f4686840c823b0184339811d114910369278f77004d06460c88b9f20a6186a0c8ce7f174e)) (q (ReplayFast.packedGroup 6 0x1ca047c067011a3b3c43c8f71055e315c6408067011a0f2c767802d00ba355465f840d026619cc4eb408d805a3dc4816876f00ba023c7a7811700ce0abc06681ad039214140b286012a9e486448485ff24c2160c046880f003a0ad46aa903326a21ca40f685b5038a003a066cf711e9e023c08b805d02ca242432c866b026632fa047c3ed00cd023603382af1d760f3c033401d856a0abc00e930d264e004c2d591b915a60f5c93a4067805a3dc4033808d1e9e02bc1f0408d811a019c0168f7102ca21e47678819093217fc339929d212e1d7a046c02d011e4ce42314067811a019c047c5811029019e016808d23fa019a046cf7102ca1804302866f13d64c1a033c813005a01cc43c8f12805b017401683d307aa06ec7a7806702ca05c4057902d12124d44046808f1d4a1b7c49b83ae811f0e8c302866f260d019e01683d31e9e0f542a687770ba603343da402d8812017406b806701c615343bb82b70ba2050c4608ddb1ee246548ff80710afe15f4413831300260c04a3981b500b6023c7c4802d10c2230c8128a6914d62684731817702fa080c11487ad261e066c95584770689066e5c28b8701ea2d920bec54d0ba2006465582450fce140494882770cde09f20bbc54d0ba2017458286ad0a4608a41014143856e079a071c06700ba05949a880e31e9e1dd41e881770cb2113c04688190932127c2ad92351e72180c9b086270eb6050c397874d2a9505de0718f4f07a20f143ba935100ce009c2048d551d4a53c47c4805b117a299c4d588b10d66205c0afc5410d1d050e2228443001d038e0b28ecf06f6038c40783df028605947c8805d1aaa32fc45481170265050e767816506f6038c40783df197e4ce4454857f2469038e07194211d7622c41e3881481c705941bd876f26a2017404684452a6d027e32c9352811f19ac3ae408d963a47ea033c5d30a9a019a02ec06100ba0234366841e811b0cc402ec17f00c2017404f80b5011a22c402e8061013e02d4046808f065240b43b8802719de074c02d815f02fa038c9d9811717f63eac53789191cfe0f8c27d411782ca19cc43440b58a460892046c0610dc21acc73f80e31f12017404f8cef03a60ca4047902d0ee2057c0be802700b64ecc7d58a6713561a440a5808d03d202d41cf80f901a219cc0a140b582fa057c02e8061013e33bc0e980e3276639fc6398ebb05861acc02d80270766045c5fd80b481c70184194808f205a027c3b88cef02ca39fc32c80e2822f0174030809f19de504c73f8c730652023c816877102ca18b431d93b301c7041c658862727a642ba05ac6eb1f5629b44af868f0d22390c534894f007e51bc3a2874102f63e842b68d850b79027e02e808f02be39fc013805b00c20ca404f86591f1202d465f80e30d6622a475d82af1e260f7c204814b0e2e51aa071c8b100c2027c32c8e7f011e01740718329016a3d3c2828cbf112e226c339804f0e523e24316816502be05f402d9339022e06cc06f8abf0076553c0e08d190026181441385510b0616d208bc17d0696143a05ac061065240b43bc84a3198a135204fc05d00c20ca4047902d02ca02d4056809f0ef2128c9e4409f80c202d473f808f00ba038c194902d02ca057c013805b1e9e027c0bb860101a2045a0bbc6df24c225da08bc06106523d3c1ce88a50f720d2c05680e302ca05f430085ff2a9e22c4b2b967d07c610241e3822928d64c1c5348a6d104e37e472181390f2e14345ea8c051fa62d7205ace7f011e0174071806102ca057c0be802700b60ca411187f708722fec08b8f4f016a130475d86010bfe027c06090972a9e3464458965707c610241e3946b260e29a45368a6f104e265c6fc8e43123204e4286848d1bd62dac5b88fd3168d045e0308329205a05943bc849d236a128c2ff40e380c20ca4816816502fa463c3378223085a01b405a877909aa2f0c72784a2816b0ffc15782e105f20c9202ec0610652023c816876700ba06a456a866f0fd605da02ec32900c2023c0b28909205a1d9c0af817d1cfe016c02e8f89289e02d48a6839d0696532c79a87ed14d229b4027862d0d96265c6fc8e4311624e2450194b5267208a43c584c71b6e12441c187c316a1017611d805c816b0184194808f205a1d9c2768165121221640e9876b197e057c0be8e7f004e016c7c487290a0a45345348a6714d637e44d58e630522148411481170d6622a436f86910ace173c0a585b505b9023e0af817d1cfe01841948019055607fc05a876d193628b42e880e300d2066c08b82b723fe023c99941179cfe074c08b944e83370e74a6580ec822f016c8a68a691bf252d4537891914d6398c27682910a423c7c08b885b073e03d41c0831704620d845f48a9910ea102440f8926822f3c7c42d80f5062e22c45a883e31599038e66987df033502d60ff806106520aac00c815f1cfe009c05a8cef0ee614c40e985d1022e038c455411780c202d4298877319de07fc3f29221251a10f493b82db2ab9038e9d98c7300b6066c44c812d06ca18dc07140b583fe0184194815f1cfe016c05a80ad231e0e747c4836101da081caed843914d21ee46fc8117192a42aa08bc05b03a6045a05ac1ff00c20ca41558e7f00b6009c1018c730dd602d2101c277044e22c205ac1ff02fa080c11382772b6207fc101822704ee08b405a8ede84ef) (ReplayFast.packedGroup 6 0x23ac4ef8fb71eae2d3a047c609005a005c04780d681b30364047c8eb011d036600d88eb017f39fc00789ec815f23ac030808f9a96403408587f6805b0144016808f172639fcac78b7918362f54007805907ca0e047f9956d15662d72047c02d1cfe563c60d84ed1386398c78f81d3293608ec031402d9cfe563c446802d087601ee14c949a805b2de45ea80d706ea003c02c8e7f2b1e306c00e90d91725007600789bd06fe34340009287004d005e9a88017067a00b400e8b710036003c03d87690fda21bc3c396811cb216ac781407b867a00b4432801d815a0072016c017005a01ec0568b6c80f71c340e986590d4e003c02c833d11d602b4ae18d4b16d62dec5ba8a8509da1fdc1b5840b11d201ec75d8b65115a0b7c169808f01be4c441a383a109b6268c731811080f719642e88601246a25c40e4402d802e0cf4016805d801e23ac06c402d96e2301c17b93b0802f0974353833d001e016400b9351003a30045e688e91f4e008e1f19200803b003c2e88659003a1da40928b3d0c061e340fd94c30161007632c87f72b85005e12e86a7067a003c0e98017144606142048e7d241626d470b401783a60974475900d0fee19641f985d109da08cc007833d0f2e28c44d3834901be023c9f88e96801f353c0168e7f00ba035c03d8023002e00740078bcd17ae2f545e88b6b06de384c1098c93081229ac5118f3300b500b6030802d0cde19cc73f8023002e00740078d4f179a093cae88bd6805b39fc011801d002e003c9768bcd049e2f5c5ea80af074e2d3c7fe8bc9005a0ae2057c02325da3cd415c40ab83f233aa03dcd4f170a008e22b80231cfe4f1401184571cfe23544448cbf29a1008e011877b00f5008e030888d00463a9421d40698cde1fac023402380c2005c00e800f1cfe017406b841728d629bc48c8a691bf2268419888b51f12074c22b888d01561b24230836d004630146018c0104ea08e44ca94cb16aa3cbc21381d707c60fbc3808efb26e1008e02e80d708ae39fc055836d002e0074007841728d629ac7318a67135629a44d08331116a3e240138f2305921acc011800f03a6005c00e8c2316ba306c03494cb09da3c7a011ce7f004502ae00788b5002e007402e944f0e9e00b45c84023801e22d422b8017003a017401192c9289e1d3c016c0690fd61c1a011c00f0662009c00b801d00ba035c20b946b14de246453389ab14d237e44d088b51f12074c446921b0d9247d4164823708c21acc49188b107c61194233802310d61cf40348290802f005c6a78061005a35549e288872cb500b6016801700f7003c3e4402d802e003c54b8d4f003a01740bf9486802f018400785d10cb200b400c876b097e3ce403d94cb0f0e1fac0288017066232fc6a788d511d622643c6805b0156051c22790348157007402e800f0e9e006406b817521c640d406f8409274229a44d083470d92121203dc659005a174403d402d8ba22454016408f8cb217448bd402d8ba200b4aa786590c06580c767805d29c62022016c6590ba2007465886270b5e06a4281401d805a00743b380610fbe01746699025097e02347678b3c811b1d9c05f401d803a003c73f8331116222b40e980270d6623544758c7300b61bac043c8b900fb299c037c9ab05910076016801d0fca003c037806126721b7c45587b911aa23ac02d81d30662009c73f8d4f18e61bac45c8a6b1cc64b2409685c109ce21d200ec00f00de018499c86df1156235402e80d711d6016c0e98331004e39fc0168d4f18e61bac45c8a6f12320f8c03e801d1d1e56c41b5841708ca51fc18b914680fb17446a48129101101be03080ab204900b6a23802c80cf1d043a285c10b3100b6030852300ba2bf43f3800f01ae0cc46aa80ad03a62ad446a88eb00b6211c53489a100fa08a400e876719a6004494685c4803b0174099400f80c201740168067104e01bc00785d3004e0594952814b1aaa32fc9a88ea511aa016c5168ddb108e15048518a66801f019c016801d1d9e0dec40583d91ebe153400e8117001e02bc1bd83a30cde013c037817100ce05ac58e866b1f121814255805b005a3b3c40583d900ba1dbc7c8882701ae4c8465f935111aa226c44b884712d20a3c53489512d2227745ba8b711cb62db200ec00f005a3d3c3ba83d7102e126400e91fd212900760078f4f07ae1dd440b84990a82153400e814b1aaa129c013806f00ce209c3598cbf1d4a235402d8f8927361a4a007c02d00ce050c7a7800f011e02343028087197d023625d808d00e5023e01680670286003c94e8673011d007600e8c70811f32fc4eb808791523aec15783dc801f003c0ca8197116101f66b6834923422f32007c02d00ce050c0078499101a47f4302400f9d4a01bc02e802d00ce050c3ba935d0ce6043c335854d102e00747a783cb2a8a1ca445885f70326054c0e285b1001d01be033802d00ba17442a6807d00de021c0a1406f8ba2196479c806d00de1dd425b84bf0932125c3b195450c4e188c36780d526f6176c07f85b30e5d01f62e8854d00ce00b403e8073013e023c07181439d9e38541bd40e380fa01cc25d8ebb2469023e0578f4f0eea15543f9408d90f23b3c24c950080fb00b42e8865907fe0abc1ec83dd10f23b3ca808c71093e01f2033cf7102ca019c157808d10f23b3c0478659019b204462b85551e72))) (q (q (ReplayFast.packedGroup 6 0x1a600780591cfe1044a358a67135629a46fc80070f7200c443286432936055c897883115122e4441096512236208c0118f77004d008e3dd8696801700c473f8bd5179a093c475805b106213d422c82b88007018c026811d0006002c07180690571002e5ea803102ae013402d8083106201a427a8bc8800701340318e7f001e016409b93c50006016c041841100d25392001c11d006204dc5a4863b03ae2d940318b930f8a39fc9e28a8902ae2fec026800f00b2006c0138003061a01a45c88023138227144c089391bf2390c66b800d0422183c2ba84e301ca0d4428b800a80470c5c0188023159904de018811d02ae01340318139000604dc0348642827300c473f800f00b2016ca7895a51fa22bea09bc11d17f60134031801b004e000c0348f21006223a4007805907ca055c0eb863b026e12c439c830d138227144c089391c86526c66b82110a4e15d4271860f01ca24ac28b8a7e823b0134031800f00b222346028b8b179a2dc4099843b000601a49ab4063823a018c3ef8aee80c70474007805900c6016c73f94f10f2200c4041843910ca055c32181cd035e19744ab912f117a20dc2e0863715122e445358a6d1cc6390c8568a7b10420a2208ec0631476334c041c865001e016402d8e7f29e200c40ab8643039a0ae489788bd285a2d22031c06311d6166a031d50701061f7c3c88e7f00c623ac33c40638062046c47588ab0d664ecc0ab80632ae6404a08dc0ff02362d52041c8eb010503fe31b80fe810710e408e889f0c5a0d4c42a84472636020c45586b32b62018e0e980311cfe018c474803081071d9c041413791d23fca094cb65170e2d24107819a824b1acc375868e8237193c5ef410f8036009a07fc63b16a10366aa48bd281a720c47b68a6914da0414721813716a901ae0ea8ae280c7010c5218066808734d409685c110ea1f74a3f40399d9a55ca018ce7f008601ac5ba8bd1001e01645c7803100b653c4099912f183601843c0801506623e22018ce7f006201ac07f81130752010c026878100721f7c3b38ebd0ae6043c4c6834e807339fc5e8806b01fe010c3c08113009a00e40014043808600c403580ff02260ea473f8bd116ea22340078059171e306c099843b01b223ac0448ad118e5010e018806b01fe044c1d4833d1cfe2e3c5ba8bd1062e0e34554800f00b21e44069805b29e2104486c89c1137e270c4c0896b1cc6221c75e94b1183206a43ef8d9f17c61f040318027008635bc60e81d302aa37a410682bb19b64a62069c03100d603fc08983a9011711c4237845f11a500c604580d300b639fc0928c01001e01645e8841129e203fc0358b75071a2aa43bd812918364074a3583170f8a29a45358a6f1bf2398c48c887508d6476416785770396046c98e8030825334f431687df01a6016c73f8125001e01645e8841129e201ac5ba80ff13c6147c5f18a8b122229aa092c08b08fe39fc0358b7501a6016c5e8800f00b2306c0998b8e81a7018406988eb1a95034e73f80d30f0223ac93c410f8fbe1d9c92b40d39cfe018403580ff02262f440458ad50005022e73f878080d72a5c73f808b00d623ac06e878080d701ac007805900b639fc5e8841129e251ac5348df9203a022c44680d3004e09c41988187231e04e2069c06b00b639fca78808b1836300407f8f7317c6463c75e408b80d639fc60080ff0226003c5229131134229a4045805b29e251aa045c06b003639fc475812480d739fc60080ff02262f44554800f00b21f9c045801b004e015c60e88eb2b8601ac31680d7148a44c45c78f1501d6267c4d283e50962222437c896b127e2fcc1de83bf245e0a7c0ae8be323021072035c7e71cfe0e740f18f95009e098c462806a811739fc600805b001e01645e8841129e21f9c07f811301160cc4545802714d22684898839d12da18b478e8eed01be134c632408b9cfe300402d800f00b22f4420894f10fce03fc089876f02522784069844d2262043c4d08a690db61d0c8688027104e112c37287b109e20914a99808b038a1aac0c981ec82531c8c3b78e7f1802016ca7887e701fe044c5e8800f00b2013c0a180d722621c4c4d0802714d23f2c3a1812910f9050e3f3839d2a5904a63b78827089611f471c40ff9cfe2d6409480751cfe050c6008b59025259c45f18bd1001e016460d80ff0f86137402d94f108224074a35828714d230746fc81390fda532cb414143952e04a60308e7f16b22dd45e8800f00b222345c78129183604cc21d88eb01fe3edc30480d7110e005c1db8c18826743644188fd1098504a600780591cfe2f445c783e516b219cc5ba812901ae1e043ef8ce70a3e570c46a86c71fa212ba094c673073e34f43c040ff9cfe2d6447587911cfe006c07f812580ba059c3c040ff91d63822001c00f00b239fc07f8c0118362dd45f18b8f16b21cfc02184dd0c7e221c60c81250dca23ac468833708120a445188003123221b486b412580363ff460e811791d6059a07fce7f01fe09545bc8be716ba23a43be8299184503fe07f8b7117be2d540ec870e81ff13b400d8027001e016473f88eb01fe2db454c8b5112ae059c0e9818517d2162c5c3810b83ae18ec47486e707ca3fcc25889c1138a24e46fc8e432ca2207c2458575129503fe47486e71f321422071c01b004e39fc5e88b6b17aa2f245e68ab713fa) (ReplayFast.packedGroup 6 0x5c01882692b4237fc218967114d2299c53680ef170e24e44b58e430b824bac8d5863722061d245c9852317121ad40b040178006003c00080d7006239fc02c801700b653c4725802d10ca190c15c8157142e0dd418b822f225e29ac537837915122e4473189190fa212bc8ec83e70e024a841c7402d801e016400b805b0002000c7258e7f29e2035c018802d170a2f345b58a1706de29a44ec89a10fbe01941148114805b005c02d80610006000406b8e7f050200b404d874f1bfe334c3ef80ca805b0184021802d004d010e73f800f030e0cc2016c00f00b20f9400080d70502005c003805b0006392c73f94f10062223437589a90bf20524897938b14d2299c537846101522dc40ad893912d626ac48c83bd0d1e363417781f30e7a007649186ee802f01840018001002e007466987df0ece1e1c25f808c803b005c001801d17a6206c5eb88eb1c69007600b8003003a23ac71a92c8803b003c02c8001006223a406b83e5003a12bc321401d802e000c0308031138a390c4758e350b364ecc45581570d663804096401780d2005c00080d70f22003c02c88eb000a22b41f182b91f4e190a00bc791006223a415c80058036000c0008e7f022e0172001c061015a005c002800317aa19644758ce7287656c200bc00101ae00145c28b6b06de000c00785d10cb200c473f805b29e2392c4bc8007057219744d58043101212e409280268007000c0028bc90c12000406b80311cfe003c02c87910f86005c02d94f1208e405c0568a6b16d608cc15e4005815a003c02c800101ae001400186090f22005c02d8e7f29e2102c2e8865900620a043a7801d12f20f941a0896b0042405c120909b14d23b044d084db09ae1f52002c65900060014028802d0a92018a028c0050ba2196400180011cfe1f7c3b38f6922ea13f405688090f0e12e402885fd1d761b8409f8d1a8087000c6cf400580862e4c0568003170e39fc9e2800101ae003c02c85d105022d9400284af07c64b243b7887d298601bc45883b50161001600080d70062003c02c888d1382270c4de89a11cc6343407a81c7000901be2e886590006000400785ed013e180c2658019294e40b2021c043015a18d2021c00304ba00b400080d706da003c02c83e50816000c018888d11d2435c4e089bd1342343444381c70b4a001621d8c6103a5000e03080ad0006198cae1800300c202ec00d800101ae003c02c87e50fd60ae4475840b1a9603a41d48df1046a214ca6184a52065000e000805b152e000c3f287eb05f5000e000805b152e01842e88d490752099c07d82fa800327cc00180311cfe003c02c800100862e24a688bcb17ee0f94654845307322d4c002956f16de2f7418e89c113022774750876705cd010e00180430116010c00080699cfe563c03d40438002000c73f804300c610e411d806f015a1fda031ce7f015a013401685732935010e0018ca900d2013421a8e7f29e2016c2e88659067a00c4007805900c602040e980430fbe1d9c69e8f69262a134c044812917090226018805b004e1bac73f94f101122d3c5e487d31fde193c1f440899cfe53c402d8031001e016457d8fd11acd010e01386eb008628f46868d672b6102062e886590ede320c39684fd121e0d7431340639cfe003c1988fcf2032061c88b400180c600040568002800300044758001003602fa000c063000617743c880311cfe003c02c805b29e202b45c48bcb000220c4013871916a608ec33383f917e9018e00180630a1617743c880311cfe003c02c80510102016ca788061036e20c4044819f0571022620881290e863f445f7408180c6142c3c880af0005018e031806080df000c73f8439036e14ac70f40638f22000c0078059015a018c0d4808f170e2f245b6813300b5018e00180ad0ba219640318003006239fc007805900b653c415c8643039a20c409988bb172229bc1fc8da280c7000c0568e7f0036009c4758fb7011203a445586e50d66324400780591cfe4b24031888717a60f94246406380de26fa001c061006239fc001918f00d2018c0408b851716026c5c386370f861704041805b20c2041422e4083806217045c586371cfe026c9e28b850332075c47592e51691020600180310102235406e88e905710206007805900c6000c034918f006202041a694cb0f72020c02d90a5004e3e2cad28a6914d624e46fc8e63131202d455b8956816b20c45e68bdf18061334422882102b6055414440838006020447592e48103018c001918f0062046c04088eb01ba020c43289570b82066444380d88107000c06e801b00d200c473f86e502ae3ea408691528103018c0018069231e00c473f800f00b6020401383310d9a174c0c380831416034a041c00f00b200c45a88bc917be5664b3d4081801e016402d80310dd6034c5a887191791018e00180691cfe2e4cac7806280d3463c291804f00d1018e001918f111a002c027806900c610ec14c82d480d30e743f382790169018e007805900622f546028b5d2b0e59ea005c0311cfe003c02c92e50a46532c5ea8ab104aa30145f38c230b8218dc475805b0822569406390a514d629b40138e631c863bb435b86b914f61364144400380063edc475806300063edc00588d5087219cc0188e7f001e016402d841128d629bc48c80690102539486b8b7916da2dc40c0883109e9)) (q (ReplayFast.packedGroup 6 0x2860508b8b013609845c2839116922e3c4738f8d04ba0454a3e889101462e6463395eb140a37b495b82f112722874419835681472e144738f8d022a028c4138c5f20c1028e05188b9172629a4628893913f502865c2839116922e3c7c6811506d604043cc918309122e1c09695eb0f8e04a411480a1104e04dc09e8c930f36134c09c40a19f1a04540948247170a0e445a480a1263e036c09f8b991f0a234a09fc1151f1a2e141c88b49170e0dac0808799230604b4af58129014204f4649931f04521f1c6db8139172a2d1471c413da63e036c1948b8511ce29ac03093c1200e1b94ad140a19f1a04541238b8507222d2409c83fb038616bc0504139827a0452094c36b022a3e345c2839116920404473812906ce04dc09c813d9c3e018209cc409022a036c5c3836b1f1a2e141c88b4902021e648c1812d2bd61f1c26984f9168a111ca8b82871c722e5209bc115170a0e445a4830707f504b6125936b06ce21e406d84fd27460c1c315405d80c251f4338805c825304041cd8364824b023c02c802900e904763b5876d020d000600094d48237000419341178002058a08ac00108a90436000837c820b0004a5d410380022b1a07fc001203503ee00081f480a7000402940ef800256d204cc001013103a60008ee681c7000432240dd800249fa06cc0012979035e000813c81a70004abc40cb80024f72063c001188502fe0009418816b00049a040b380021d82057c001225502b60008efc815300046d5409f80022df2047c001183d02360008ab8811700045ec4089800223f2041c0010cfd02060008c3080f700041d6407980022eba03ac00117d501be000868080d30004604406780021a0a032c001172d018e0008b6080b700043fc4059800230b202bc001184d014600087fa80732d14408403188fa1eba016c4f309de111c1724021991e3dc415a8013230637c42ad85a92c0618aa00ec0010761006e139827f2571005e0f293e08023000455c8bc5186205740aa842e801f00043208bd8801719c402340059106591c5c24003a8f210ea000c06126a2003c02c888d1cfe000406b8003002e00445c28bcd049e002c5a780eb000a2f244448bcb245e235464388eb087500160088b852a32142c0018011179a00c40058b4f0c76000406b80eb1cfe093c007801b11aa53c46d380270916256c4fe8aff1926040c413801d17aa00143de895c803b0044000800b15fa035c0018bcd169e03ac018863b091628044d38349045239fc1278017001e01643f38057112600e45e987671d2e3f1200dc0110062142c0018bcd00162d3c31d800101ae03ac73f824f170a003c02c888d190e10ec00d802711d6122c49c8a1d1f32019a005c00300222f3400b80311cfe003c028805b29e259c45e48637003a2f2c852800b2486009a00ec00101ae00c40018011179a003c02c8e7f00a253c402d8a1714da390c00b8b8514ce59c45e485c1049e18dc3a490ad12d629a449c8e4b02262a5435e86f31c5e251c38a83eb052e0ef2008c88d003a10ec00880210226018a010c0110062000c00780590002223400e843b003623a4013802d07ca035c205801716aa59cc79781d7138a12a472188eb245e046c5ef833908f1004600080d7005a0db4007805907ca01a44cb802112722684018888d003a10ec205801702ae3c8c1a2801100ca2d7403c82370fe2248c31695c28023005c03a888d003a10ec00b87e7001e016400080d7081600b41b6806913420d14114801b006224e4ae1862d216a134c00881be80d300c4001800f00b2000473f888d003a10ec00d88e9004e035c016836d07ca102c00b89ad1382281c1de90b1206e26546c68465062a0c44475895b00c62bfc0ab8103104e01a402b8d3923ca2a042898933053e1c0435b80230fd2137c49d4069911a007421d800f006200b402c800111d2035c20589c1216200147908065911a0074028843a80c7000c5aa80518036005c47592e5017d00760168887003a000406b803111ba00b41b6800f00b20f94205801704ba000c73f8c03281a2ab452a8a17086237fc5ad8a6914ce29bc07880ef127225ac48c83bd05de07ccb388be50c6e1bbc021c8310209007600e8051000622d473f8f89008659ca028c001001e007400b80031cfe32d4470401d8002035c01888dd005a0db4007805907ca102c00b825d000639fc4468157142e10c45348a6714de118407880ef1bfe25ac48c82ef077a07cc65a8051003a18b407f805d8456284a00ec9390039014650b8a6f12320db41f282ef14d224e421880ef01e2102ca07801c805b005c001800101ae00c473f800f00b22e2c04d802d06d644f4028967117222e1c3f68e292996170431b8b8911d65a0c02d8331018e1ad4013402d8002035c0018b8b1cfe026c9e2800f00b2102c00b8031005a2e4402e805b2b4609a46ff8a69299659c4114893917123f5c903860b01662e4a02ec0031716005c0008031003623c4475957680a3000406b8003171639fc04d93c5002e0974018800f227a59c45c385c10f9e18dc028805b2b464bac5348a6d1726277472185230e922e24259851a80a3005cb388b8700060142016c0031716000406b800f00b2102c00b8031111a00b421d801b11e259c45c38051910a2e242918083172500b600080d700062e2c73f809b278a2a2400780590816) (ReplayFast.packedGroup 6 0x1d2c020912108d901ae40f881d03aa04442ec819080cf0194326850b15821ccc0508b8511ce00343eb889514b2390c03386e5095a4f8ca02800d0ede46544258ac10ba22cf403586b305061432035c813116246545a0406795821ccc032864d170a239c05087d7112a2964721800d10961dbc3fe87911512043c0c9802f0d661ad40eb8b891692019c5c58093167a196c33a881318ae081406840678c9a239c3eb889514b2390c01781cf03261acc2e08d79021e3ffc52d8919149e24c452b8e63116a4f9426c890310920bcc431404d821e02ec0a98657088e10b44698df12a760aa423d81f4801b0034082402d907a0a8a010c7870f1a1fbc564400d801a007e83c8b8e801b01945608b8511ca04a45c98a89021e1ccc050800d170e19342e0889514ae293c52c8e6313be24c47218ab7171600b400f882723860084372891b0e921ad40eb8b890cb62d22010c7691026204408f88d300ce5304010961c803f170432688e51dee21d4188801f09b6013437686311242010403581d70af24c8a020c74b252a00e635c87e8803f1704472887506220b3477b864d0a3214442bc89b9003d00b6094806515822e144728733014200345c3864d112a29647218a5713be398c2e0810f0082097403f85190a2200b416688750af226e4188801f805e1d2c37686e90d72007a016cac100ca2e144728733025202840068b870c9a225452b8c93172601fc4ce8b950ed2209c01c802c80ff043c0068b87172604a40328ac1170a239439980a10c9a22545278931156e2e2c52c8e4314ae398c26984db005a1704032864d11ca2a2443a804d0dca3914a02404d8b821d247ff806a805b0104087800d170e2e4c094806515822e1447287330142193444a8a4f12622adc5c58a591c86209c8e18769056600b43c696310436460c311887d0dca02dc48d80cd25990106087800d170e2e4c094806515822e1447287330142193444a8a4f12622adc5c58a5713be398c2e08235033612ac41391c30a221da4269802d98ae2044a60857f267e06d443e400d9582019439980a1170a23940948b931512043c03f8041001a020c5b28317005a2e2c130809b112a295c5278a5914b6398c6a889311c862464135826d27ca122c11887931dee0b4421489270d7206ac380402d80fe04a40328ac1170a23940068083009a2d94020810f044e1ccc0508b93005a37a44bf8d51130226ac52b8a41112a08d4003873b0e6e1a3a016c22904662e04080802d0c4e18a48c181891be1020e020810f044e2b04032873301422e1402587ef169204f40eb8895149e296449889531c86048409180df0182020c0aa8b890d6a392437280e50c49020e39980651716026c9f285350e91003603f8041021e04a40328ac1170a23941138733014218b4294800d112a012c52c8b4912a6390c0eb81210246037c06081571716020c25086b30129055e5608b8500ca043c32b8b890d6a3924372862b01cb055c8c1407f821e04a40328ac1170a23941138733014205643168895001a1fbc03f8657280901fe52c8e43149e24c4316873300ca2e2c04d93e51102134c5c485390ce216dc6c98b48801b04a40328ac1170a239439980a10c5a225452d891914b2390c527893114ae35445c98a89021e2d9418b807f1716026c9f2848b19ae138c11686711692075c9ba8acd001a259c07287490aea0d6c28b82cb07e908b6a02806480ff2b045c28b65062e04a403288e50e660284316889514b6246452c8e4314ae398c0878227151222d43328657046a049c5a4801d171216ec19e9375159a1344204835b07c62e0c03f92b91dea2a8a0acc10f025201945608b8511ca089c39980a1045a08bc3048237112a01840ac80bb02a6168495781f4846f04a45c98a571cc6354464982350b6e14dc26984f309de26745ca8ac1170a2d9418b806501421da45b2810f206200f41058ac903ea09944098085045208cc58e81fb15562e0211acb6500ca2b045c28ef7104e470c3b48b00845f043c094806515822e144728227045a2d943998b8b04c250cc52b8a4f14b2398c4988e4327ca134c29b85b70b423bdc90f91c315ee2e22116c7330fde3cfc29f858514260182113c065098a5012112c77304a229f2111c57710e9084e5328dfb14e903363ba80cc834723a40d141af8b5606ba0cbc855032d05de3888176841f1a14371420d8d0a3e7a0bac68502e9080e3428b1883ff1a142b241f58d0a15820f6c6850ad1009e357802683d31aa401341e78d56009a0b8c171004d05be0b7802683cb1b3401341e38aa6009a0ecc6d1004d074e38f8026839b1c2401341c98aba009a0e3c71b004d070e2a780268383157c01341bf8aae009a0dbc5d3004d03362ea80cc8287050c14841a38c9e068a0dac87b0ab106be33b8284835b237c89741a98baa2f0a0cfc0d70d8d066681e85ce832f0244190404799a6011a0c9c7d71365061e0b28a14830b00dc9f941818c12121a0bfc32f086d05163ba814482fb17444494015802a01820bbc5d115e105ae33886d882cf1db476b41638baa4d120b0c7e30e55055e3b6831a82ab174421141538dbe45da0a4c32f0555051e196816482871c74047413f871612d209ed5fb00c904e6a738074826f540c02b412da95610ea094cc4900c9028e224809e8143220c7c68b8507222d24050805d170d)))) (q (q (q (ReplayFast.packedGroup 6 0x33c032850b009e018c25f807906161c34045810f011a01ec01c84b51d9e21f4a718783052500e61f2840b14a612a416081a70071047664d82010515033e2e883c3019e3342083c5d10c5a02b431383c3019f037c032891514a612d2022c079011e17043e18001011602344ce8a2f14620a8472189190a22145432789b9008a247c4908065022a176435c89950e8e105437486308107020402c882901f61744386808b011e03d404f85c10f86142c04b808327d602b425584bf019e134c8e240fb811e01a408184f481071c34045808f0102016441480f5013e17043e1850b0002043c2e8809701924fac03180ad10f21dac08e93f103ae033c2698e7924ba26740c985b1145228bc25a88d312d6390c0418409051a1d2434483be819f036c08382f51be218aa064c5d10f1a3a0c10f8ebb014f22c430e8604812f03ec803408591120192038c68f21b61d12033ce1f2b22401a01dc065016e015c3b3807d0876043c040881f103a019c01d809f00e21e347e180970652036c0fd84b5010a088403682df1a8222c41d5808b015e1acc1078cdb07ca029c46d807f231207fa053c317011e01d42e0808d00d2031c0f5830f105a02e204bc7670f1a00ec087887d003e025c1018085044201b416f820f1161025e00f81030ece21f43c387b91f861e3401d809f067a1e44087870d02ca07bc6e08ebb1162025c07c8150812f0f8c045831700ca02bc00085e50416207440f808d096a101c30e8cdb02f203fc2de860d022625cc4a0823f04ca25fc1a0812322be0cea038c767021e01c43f0878508b6036c43e8097016a082400f8203060617c499e935b1161007e03f801e812f1d9c0c1407180761d9c08787890bd201c406d81fb097e12f404b822080e323bc3b3810f10fa01c40fb8dc7044a1ec4275801d118e594a038c22102ca01c404bc06d041e1a8a01dc7670fc6333462f824b18a21e1c42a849709d6111c06d803b06d1019e03e843b016e015c3b3808f010201e404b87e3199a06ac3c3826f0bd223bc08a80c90292019c3f18ccd014e01943b387870bd223bc04584b507ca102c46a8789041606ac12e881d103e1e44087808d00ea17040ab85e502fa3aec263887d11621a8c05881791aa616f4306862d12e625040ac833b019e05ce0eb90b1058212a44e28689274905661f2840b13260d046358d03137e486c1de82ef053e08f20abcb150991052624d8e9681931f8c3b387870356077406488b11d76350c2c3819700e63a9c8fe40c9a672131c030409780ce027c03c807d0876019405b80570ece0204087808f00ea0184386808b0002025c25a80c911624ce41ff84c70f1a021479d801901e221543db85a90b461622078c5cd03da3aca064ccbf021e1b840a486df115205941a1819705a612fc75381ff15920f7471d8175037a234a04bc31708160f9486b8ae1138620041aa40878496177a03ec07d00c1020e1f2806480fb020c03e83fd11621acc0f283db011e1bac65f88d5010d01f60418081116a02dc02b84b500fa055c02c80d707b620740ac808f0dd6015c66980750b8222d406b87670bca023445888ab07c6100c4fa8065098e1e1c3c687b90fc6082c04f82211e7600640fd81730ba23ae403480c7012e01e4086803f1c5e186407880c914d210846c882e904be27744e88f0e82e718149ea80c11172043454341598ece12d40db88b107c627d403284c70c0a1e1c3c680c1023e1f8c10581e327aa01e40868a872045055e040807d096a020c05b8057011e02340ac81572546008a0abc08f036e055c46a88b113ea131c05d81a500ea01a4081817282b3020441d879100fa12d404180b700ae22d4047808d00c64a8c01181b702ae22c442c840313ea101423a8481090601942638605212e4a748b392b50162079c15f86e51dc629a44d0815900f23ee443e415988420dc46c88c89045201a418481588047008c5338aec80471bac003883b135628cc1648697214e201c2bd815b053a0b1c14f83b90bb21c0401188c30c9229b4270893c80fb020c03e808083571d9c3f18f1a80fb023c0f286eb1d76100c35983ab00fa374a0d2c5d12001020e45a80810106022465f408380ca022c047808d096a0f940cd86b303ca1bac041419b916a022445541938ba23a0c0b682c5042e443c2d8925c82a3059499e801903ee086c00e805e81f3043c22080f910fa059499e814903ee07e4458836907c2100407e820c81f31d9c3b5876d01f20d8c1b4839b04ae0c140a8417382e6337c95b40338ece1f840d2908f09ee00ca0c8c81f0749038e31680e3015a449c0544189836e425c30284bf02e21db4741415983a6071c0094157915a22ac0ec89f4824726ac4b583c110061a5a090c65b212d047e0f4950d004d03968158e932aae079a066c7730ee2034205dc6711b1502e60ea81cf12f902de3bd8104810710445798a67135101fe223885508e20d7a035c0811036015a02fc0ed01720d9200fc4712312234c96e8f2d0025003600f800d00be2e1c033c06119a6041202fc067172a01943268ac10e6602845c288e71512043c3eb85c1112a295c52c8e6313be390c03f8fff032600bc6bc86b5039e075c40d881f00d6176402f882d123e274407a80451e1d00e635b803880ff1ba437680650c9a239c3eb889514b6246452c8e4314ae398c2e08a8900d6) (ReplayFast.packedGroup 6 0xdcc024810d022a01740528117001a2e6446b8007020a2ff45c7809b172602e435981e50dd616e457640b9820a069426394428137174432d81ab0fc63aec25c405d80ba04e40c78373001a2e6446b8a890092044c08a8457171618f40828bfd171e026c2e084f511722e4c5348a6b14da005449c8e631c86045c37982cd0e9242b440e894680bb043402e8049831e0a9c0248064816f02343178053018a16f2059c73300d2031c37983f681571bec26e8524815322c40f481bf13e9028e8b580d503bd025637b86f5116e21d41669141092605a2023c6710282011a048c883002101f60f280be80d70e24051404180822c82022c0d700890106115809523da345410b800b036221e43b5954f115622c4020806b00ca018c1c18371011601e423a890080d70dac15380a108ea0d8a020c22b115623548f68cd3042e002c68a80a90082220c006804582522e4c5ca8b9917162e3c9b48894808308ac45588d523da334c10b800b1a2a1fbc262808100ca018c034808f020612444c98d0d1262374c21d810f008244fc0c7400b8fde334c025800a8073220c16486eb171d004601c801100d627cc01286d71a6610ec53b88b101de02ac022807d0ba2345c32a8dcf19aa4fac2eb81851f7a0244281407d80b229dc04583db01021b5c034807d1a2a01d43e1890b09ba324c8548a6b082245347d584b50dca0ca499c81e903ce070c0f1816f079e05c40b3801280fb47b40db90bf00e9011601c801100d627cc01280810156016436b88b107c634cc53b80ef011610ec1ed809f0f8a0c5c022806900fa21ec0b281b7003201947d58619026629a42db84b51bf24ce40a88de5098e3acc33680750c0e06bc0f6407d813e0c5c02c87c51a6610ec0468d1500ea016c48584dd162e28c464990a900c624645358419083601f423687030c5e07440c8404594ee1b5c2e886551b9e4fac2eb8044815734cc53b80ef01161b5c458843b07b602ac0bb85d1012e0272055ccd30ece1e4421d80690156027c05987e3251a020a055ccd300ea22c412e87db062e02740b281b7131a006403286fb0c3206b42db84b5267a4ce48bc8ff903d902763b393d527d6409c169409798be38f471140838ece31443f185c480fb0e1c032407184964332008c01100c101261b88062807707340a581e6802301ac02480390dae0204699843b01ba03bc8f78a69132e01e404589a100e201ec2638a6f1232299c4b58a6b07b6207440f877b007601d4032811525561b2400887cd018222c4032808d07c64ce4233846501b20cec18b817b03e1004604080391a6610ec36b881f0e6606dc0b285d1116207bc03483e3267203ac37d846708ca0bbc06c887103b6004426c859e80f7181c2ff80c110ee1e344588065022a2c22038c6550cda01a40318f2300c9012653b8038807701e403580390102334c02c88290dae3454455887711f2019c0454039810202dc02b807d0876043c01d8059103e20a4030870d0116000401c8075098a010403c80670ed60124338809c80cf131402c8b210f1a026404f820b01850126047806300921acc36f822b0562027c034837702aa102420584b5212e39d2024c08f03ae0234458910107c601a40818843199627dc35c841508261c02020c4c50e1a020402087ef065606c411586a516424f2c3c788b106b2425c43c954f0c3a0bd422080ab07c10106262870d013e010408180490ce2027454880650f1a030406a80af0416019c06d80f910fa17ccb0540678e1a022c08780190bae0594359887d065212d41f2833b0592258c4c94049821e01a40818059013e1f143868001011620a404780630152075c6dc84d309ca012400c82d319ba088416f854111621acc038404980c601a402c809f0f8a1c340458829021e023406d804902a2019408584b48093036c031806900b2027c3e2870d011620a4087808d27d601143028065003a1b7c08581b3096a2afc0dc404581b6046ca6e4041898a174432b93eb1e72010400e81a90091010632b8e1f09de061a01cc0b700ae01f421d80610e1a0004045808100760164414881d103e043c047850b008a290451f8a47149224e45198e4312322adc03480390082019c04b805b2795010604785c10a16207440f808d00c602b40eb828d03461d2435986b9100e1bb437488b10b7a01041f1862f05da11a201cc0610076016403e843b011e02dc02b8081103e20740228a41149224646fc87c30e1a0004045808d00f2063401680b90072019408a846d1b360fc42674039807601643e180b700ae01f421d8081103e20740308045148237e44ce84d3011a023c386808b00f2063401680b91052381404f810f12722adc0348a471c8617042858001007212fc08387490dda0102022c50b0e1a0004045808100b220a404780f5024a027c07d8083008a00e601c865b034a0274b178eba8073019403c808f0b8201643e1850b0e1a0004045810f0102023403180ad03ae00e44ce8a2f1462390c48c874b0e92363435986b90dca1bb4374825880730c2c2e8870d00f60474045808f00c6075c03280790a16000402c810f011a134c26d8039096a033c10f8ebb1162181499c8401253a459c9b980f0819f0b4c06995f704b603dc04880f12671011603c85d10e1a022c188808f105203d404f87c30002043c04684ab097e011426984db0222)) (q (ReplayFast.packedGroup 6 0x1b5c3ac87570ea622c42009339212e17ec8b38d1903fa1544009843f0389011e5cc83cd171500ee5c58b9915762e52005c6d7129200ec023800b00f602e4008407b8dae024c87e84b701a203540a980730ba201ec3bb82ad102e204c8d281f5039a39040f3953728a102e636b800b017200ea005c03b008e02ec0458079087601940828cd300160164393809e817751e401d8047020a334c00588830e9d01ee05d933a8077011c36b80eb0116037421d8065002201ec25a80c100d244b404981a501aa22c42038eb705b204740b187691026469440b882703ea00ec26640c181d60194045804701ba10ec01a8079002201ec25a83e500ea04143b480c110f606dc0b286db14721bec5338229035a25ac04f83bd04364d2a060c6d711623adc3b481630ef60f9433680351e8212e406980c101a21ee41568813104e3b1c6c88a6914ce29bc4cb8df912d6246419d83bd21b2242c10a407b8cda1b5c4eb807b00d21744049854d01a101ee33686d7020a22c46ac9339036e131c36d8d2100f503ae023866d0dae03ac30485d10126069406a80f5116203ec75b840705b204740b18769102e46940fa85c9039a1d749cb81e6823b445c930881681eb51e4023866d0dae03d40728e4b01d6069425580930ba200d408281630146131c06882c303de04745348a67134225ac003888315122e545c08b83103a3abc06f88b107c633441df84d3092a1eea08ec5d10cda3d749d086e502ee17248fc862481eb1b5c02380eb0ba219b46ac810481d751e436b80470cda03d4082811d1c9600d409181b7267e03ac36d41238dae22c475b876902c619b401a8f4101a60344156888310262e1c5c588270c7a3b1c090cd11025904763b488b11ab24ce40b2933d098e086c3c3801500b503ee36b866d267e153418f40ef837e03bc6ed80d081eb011c33686d7020a51e401a80f51ab2039407d8a691b1204b444192c681eb00d40db933f01f603ae5348d89025a02ce31e898e808f02cc36b8047011601e406e843b01d601a4880810481d7018c82a89a114d21b6c0db80e19a2a041205cc1810209011e0598105008e220c09340b38dae02cc06e843b0172174432a81230bfe04142eb84c7002222c43b4811d01a502e6032807900c6022c36b80e900d23c8c075899f13423c744b58a6923de020408288b10ed20f8c00480e1096902ce36b80b3017203d42e88dcf0caa17fc08288b10ed2175c263819500e6047616c8817023746940fa40f5817202cc36b8105116251e41f18769006a03a40968a4f1a1a29444b580f51c963b1c36d8827211a2ee207ac3e3006a03a40968a5912a651bc52d8919149e343499c856b110633fc08e86db199e03d45e640b981661b5c08280b90ba2373c32a85ff098e09ec0ca933922ce392c9f886a30f7204844418a4f1732343408d4121806a220c5c38d091691046e32a85d12742508c0bb86e5111d02e601a80e9025a293c68680fb000502ce01a86d7036e048c074812d149e343463580b9016622c43b4800902363d7476386e5104e079c409818b05b2101a059c035024603a40968a4f18d634340db86d704f6002408d8f5d0dca079c0f49097016502e601a812301d204b4528896b149e1b5c13d83e30012392c45580f10296048405c412d910620d444a41219c963434635811b23de0482092c1b7032a062c083860481e306dc0f38107276d002636b933901e20022091c1b70dae373c0e6909703cd04865ca8b5f175a30cc07595052bb903d623280f508cd04765aa86db16c503d60e580f482372f6c5b1811b176103960db80e50c01046e5e38db51815045e7d588b90dd63002083c0272056079a07dc10701f62f3208ac08d000503960db811f01ca17fa088c9ab02bd04362c181988217042c5eb8abb1799042e0858c0724e22ee2085c6db1576499a083c6fb284503ee6038ba3082e47ba07cc1a10c0900c634f884b006103de36b92a281db0c640b2801d04a203b207ac1d10fd103c60db80ef212e009c0f3857f276d03be0db86010c0a1d4c2bf81e88187030c0d58332801b220c00640d380e63aec54d8600819f38f4a7040c790360202062d0071d1224a470f40b9877e2ee2046c8d71a4606dc0f2808d017227d445e8cc90dca07a40f3857f037e17fc3028121018902e669180b8818b47bc60340b983ca22c2059d1170c0902360f2819a810b07940db840911ae22d403e88bd0dca07a40f381bb28a2181402ec57f2885012e0e481e8809306fc40b40478e16010201ac105021a012401a87ef0096011c030403580ba00d40478a77022900d6062805d009204543998085004a00d404681b7116227d40678081014a1dbc0df8811004e04bc0f4408d817204b402e8733010a009401a80bf096a063c0248115002223743758f5914da390c533896b14d224e421080750b821ccc046811308ae02944588069018e0f8c85686f31a021d247ff83bd01660a5c4a3403580ba021401280750b8202e409688dd0e660314024818f021a04543598ebb03ca06ac09b881b0102029403480c72272287450c89391a1a00d2042c05d010903160628060819f1ff400840c580ba045409a801081871d9c51040b99582045204dc2b502750176082805d021a063c1b9800d1732026c3f190608137018402e818f06e6003408a82d720bd01764488061031e) (ReplayFast.packedGroup 6 0x407b8003820a000c0458043001a131466980111fd61da481880211642204c4138b1d10a6231c19f800f00f2001443d836106d203f400e40058086043c0018005020a022c032800d00221da4262802110262c747f58b2119a640c4429833f118e082c413809f015e06740078079006e12d41f2802700d2040c18b8af70a82026402c890927d6029c06d82210d66123c161868f140e282450689971bf2398c48c833b0f2a446c10c822309ca02da007ccd300cd00360018005020a010c045800d0ed2003c00b801b167a00ec082800d0ed2010c00d8b3d0ba20014001808b001e005c08784b500ca01e4a61804b0cb6007c36f83b5036a580cac9401f80360014001808b00ca010c0878105001a003c25a80790096196ca618769167a174400b88b101263adc06880d3036a2d149f3401b80060014082808b00860034007801700b21da403a810f011e01a408192b7029a27f435989df1162397425587870f1a03e402d821b02c9005e08784b50ed2019442580311026174400f816d040a01e4a61804b0162196c049805505523aea007c769002e006c2e8837b097e4f2c0a2805b0b9a003c0fe88b10aaa4ce200dc05900ea043c047806500d2040c95b814d13f227f4359834113be372c72e84ab0f0e1e3402d820b0436006c0b280350232181200bc7690136212c0188c8f1ee2174400f80168097102c1f2808f00ea170403180ad02e5011e04e88b080870014082800d01123faa006c01100070034001403b81b612fc9e580c900b500c63b4884b10261a7c01891510fc645fc56482fd05a6036c3d1403786524fd41b4400f8ed2043c75d86df055e43fcb1891a5097e07d2001c00f007600140828003011200dc7f58cbf0082220c0508b8f02522e4c3a78b9517062d94208937514e60a1c5a490b704c100ee0828cd3006f00140018089197e569c2088883000a02845c38b8f0c9a048408a40278ba242ac32b804d249241bc58e401f803e11c403f80db11a613f49bc862a803322f445c8409104e103a009c06f212e041c2ff400ba12e4a745db40058dae2524002400991062e545c38b8b17261bec9b6400580161b5c00485d11b9e195466a85ff000a314c3308101092e004c06d80d1049a542417f81051a2a028c9f8821d041100160048dcf0dae19542e885ff0016335484b92db020a34542eb84c7021a036c3ae89090dca00dc3888019004e0044a3c8f6d14d236244418005170e194c5a440278ece094c04b801d06ca0d8431080ce803310f473a400980161b5c00486690212006443b8165020a13143038dc1004e05acb058073267a171c0fb8eb32a1206bcaed4027801219a436b8105098a181c00c816515364ad200cc0e10013002c01d808b08760194034802710ee21ec0db81650df6002425a83e5082243440d68a67013e25ac12183bd052a082410d8104801305940db887b10ee01a403280750116002c36b804314d229bc6fc89190032002433680cb013e02bc3ed8317008e016402d883109ba02ac6f2879b01be0204114850706d1011e0b2887b131a09446e5933d08ca1e14204829a801301a403a800b01da002402c4019836e01a403a80570032011c02c84dd0425011e02b81b702ca010c53489390df621ec4c6825100a20e6c798936b087e037c30a84d3066a031a021c6fb1f5651941ed401982ca006403481b710f601d4074924300b22634128805100be09fc0bf8010804f00ec032843b0116002c36b8047096a0f942088105004e19b40b18f41097217fc06d80d101aa1dfc05a878522d6082414a82ad077a0394810810a804f12d4208806900ca01d40748063004e1bec7b98eed035a01642698c51013d009e25a841100ca0f940348075009629a45338a6f12d6246406c90d90296027c013915118a2010c02c404b8822130c45e83db10621b9445880590096020c04e404780d210ec03a86d7008e033402c807b001303a49218008808f01a421d80750dae015c023866d1e8217fc06a80c10646016426e8011042622c499b80ef2671011e034843b00ea03a4004924300b213a4008403b8016041401d887710f606dc0b2933f008e02e4a3c80bb14d23624059839b0486086c1b28361041203f470182ff002502ee05d86fb0216209c7b6881122a2372205cc04700764cfc082800b0dae032c0598a4f1a1a02e4a3c40cb82ca086c99e40b395b202cca1940b9836e1bec3368165003221ec10386db1f560c644c687a30812209c0658e1106c21fd49be85af02561d72023c03b036e0414005804710f6054201dc10500161b5c01d80b90cda058c7a084b90bfe036c06880d50f0a1dfc26380b522d60824152950908a207841dd40b9807602e4023d47901d200145278d0d020a1b5c08580bb11621da441388111026454416c8c7d1e4a220c0234005800a04b205cc00b020a03743b486d700763fac05c81c127a90376074803b020a002c06e947901d629a46fc8d89296a50e41c2812c81d703a4a8580eb286204b2075c00f0e8604fa06ec6d70ece4f5425f960b0c0a049484b80f1115d00ee08286d7007601ee3368d588077002c08280cd0dae002401d88b107fe4ce420084c722d601ec302403b80763b94534403b910600ea066c7671d05002636b8009116103060668e8281773eac45d8bcd08222ee205cc11f03d21d4c300407b997e))) (q (q (ReplayFast.packedGroup 5 0x425c0218604801b008c082800d001e07940db804680470014082800d001e00c40f2801f067a035c000845704ba010456d804f0042158caba802314d2299c5358df91b1225ac5198e63006e04fc003888315122e545c38b93103a207c403802d00521e5c45882eb03e623fc1f180e7029e1092018c1e5000206245304023801e0014000801f020a0104042800d009e00841ca81e5036e035c072914d00de1b9436281e7097e4442007c01f020a001406b8027001e0e4c0118cd3098a006c87e8c4d0d66299c4d580388047003c1c9801f000a035c056812d149e343401d400f804e1bac00f800d020a001406b800100822b6c02788b914d2362401b800f027e00844418a89172a008c5c94021872a1d9c3f18249010d003e00680050002298476d800e803f003408280010ed201340098ac9003e01240f29442803f04143b4804d001a004c5648813104e000416b87b90726001406b80270dd622e44418a69027a39a2009c00120620b4c26384c501b627d409a8c83028e22c2006c061003e3de4082800501ae00840068261003604b468880128037098466980910089004e0068021000a098400f8f7901ae04b40378a4f1262006c0db81e50026180200dc0d7022e416441590e5175a44fc603400d8042007c7bc8105000a035c018805503ca038c0c08ad9025a295c5278c931a1a012c00d92451106003202ac021003e3de4082800501ae00ec5348a671b1226ac01b91010d6600e201bc0ad025900c62e88021003e3de4082800501ae334c056812d149e343401881e500363d8c37281e703d2425c59a80ff0c5613fc7494031800a035c00f8f79020a334c056812d149e343401d8021803e041400280d700021da416b87b9006e0984a388a4f1a1a00c409a84c50042204c4138f53022e06dc0f280a8806f04143b48001006204d488084c502aa054c57b81e50dc2008494e811a80630054082401f80c20144002803104c200d412e810501ae000422b8041025a295c5278e6319263434a1f87d7006e542c6b2804b0286007c6e94051820a0184026c76900022c840618134806300c40304043800201740f440318062010c013803504ba041400280d70002115c10b80ad0ac604b452b8a4f1cc63434046804b1ba602542e0898e809702445ca404380c200de01b81048077220c001403781860002018c105002a018400082170269009e0029574801f000421583fd072a58ac0074017802e079432d80e4803f170404a401d83ca006ea508000802f001406b8f63002e331ca9784210119005e0cf8bbc801f3aec05f400da0462e02002ca77000300040304003972a02f45c740018006) (ReplayFast.packedGroup 4 0x414001800903ca00340028001008201f4072865b002e006c441944e80370584010813100e1005e00181e5020a0024002800d00fa039431680d7006a048400b400983ca000402688b113ea131c0df803c800701840068113000a035c000801f067a0e5c00495750dd6001c4418a89172a417c0018a6914ce24e44d580390d2e1acc35c814b03220314530894304c22e2c5c1803f20ce056c0794009820a0004006801f072e002403b800501ae029416b801304c21ee45648785102e204c8d285a1104e10cc00d8a6914ce24e46c489ab112a00e403580150d662e3c5c581351f8208443388de6803f00240068105000a035c00f802711062e045b2905f00061f645348df91b123814a388b9304c219340198b86803f00240068105000a035c0008769014a0b5c13087b928e2293c6868117104e204c5649031098a003e00a8134801300340898105000a035c0008457009a01040078adb0036299c53689ab1c8655d43758009000e220c01c869715122e545c38b830d721adc40f815b128e00ba004c04d0082000418c802b0011006e45c8bf9022d003e01a8105009a010400280d7004e220c0018b8714d219346c4812c801b018400f8105000a035c00781e500460e4c006950b00521b9445c8a691b1200dc26290fd003500a60f281b703ce)) (q (ReplayFast.packedGroup 3 0x1ee4564883114ea204c8d28a6914ce21846fc89ab05c6446cb28931d0d2e05740ad8052801b000c00083fd08560ca478988b11d76003200dc00900c1005e386800c801f01840828003009a0042005c051020a002c03080010ba2029400993eb1212088406d806d253a0554007400b80c2000c03c8035020a014404f80d70876023c00486eb001612d42108f59002a29a463f80588017000c21d808f020a00243758001014a018c06b83fd017e00643598ebb0dc229b41578e43001640440aa8074801b2224012400380022b04a3c8061000200340828003036e07948408017072e031400280090036220c023944e8037) (q (ReplayFast.packedGroup 2 0x3c04f800700f2000421d810500161da416b800901ae1ee4375800d096a3d6400a8a6900b237e4775400d803a00041fe88b100321acc75d8a6702225402005c0030021001e001800100ca005c0018011000610ec06b8065020a003c04f80010ed2002c03481030036003425a8061000e005416b801300b2) (ReplayFast.packedGroup 0 0x2800100c21c340308003011e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2175752 : (runProg 6 (evenMask 217) (s2175752,get4 s2175752 0) p2175752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h54 h56 h58 h59 h90 h123 h125 h126
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2175752 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u54 Z2704 54),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3724,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u126 Z1517 126),Z4124,(R u126 Z1517 126),(R u126 Z1517 126)⟩,(R Z2166 u122 122)⟩,⟨⟨(R u71 Z301 71),(R u58 (R u57 Z2949 57) 58),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z993,Z3903,Z993,Z993⟩,Z1626,Z2274⟩,⟨⟨Z510,Z3318,Z510,Z510⟩,⟨(R u71 Z1152 71),Z3974,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1794,Z2398⟩,⟨⟨(R u6 Z648 6),Z3510,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1386,(R Z4048 u90 90),Z1386,Z1386⟩,(R u70 Z1940 70),Z2571⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u56 (R u54 Z2765 54) 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z892 u90 90),Z3762,(R Z892 u90 90),(R Z892 u90 90)⟩,⟨Z1547,Z4146,Z1547,Z1547⟩,Z2214⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1025 u5 5),Z3919,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1681 65),Z2309⟩,⟨⟨Z552,Z3353,Z552,Z552⟩,⟨Z1200,Z3992,Z1200,Z1200⟩,Z1828,Z2422⟩,⟨⟨(R u7 Z691 7),Z3575,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1418,Z4066,Z1418,Z1418⟩,(R u71 Z1988 71),Z2623⟩⟩,⟨⟨⟨Z141,Z2820,Z141,Z141⟩,⟨Z925,Z3828,Z925,Z925⟩,Z1573,Z2233⟩,⟨⟨Z421,(R Z3236 u59 59),Z421,Z421⟩,⟨(R Z1056 u69 69),Z3940,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1730,(R Z2354 u62 62)⟩,⟨⟨Z575,Z3415,Z575,Z575⟩,⟨Z1330,Z4010,Z1330,Z1330⟩,Z1852,Z2456⟩,⟨⟨(R u71 Z730 71),Z3616,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4084,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u56 Z2028 56),(R u56 Z2652 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2857 u120 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z3875,Z958,Z958⟩,Z1603,Z2256⟩,⟨⟨Z475,Z3274,Z475,Z475⟩,⟨(R Z1105 u118 118),Z3956,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1758,(R u126 Z2374 126)⟩,⟨⟨(R Z602 u5 5),Z3462,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1370 u123 123),Z4029,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z1900 u69 69),Z2485⟩,⟨⟨Z772,Z3658,Z772,Z772⟩,⟨(R Z1480 u125 125),Z4104,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2109 121),Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3738,Z840,Z840⟩,⟨Z1534,Z4129,Z1534,Z1534⟩,Z2170⟩,⟨⟨(R u71 Z309 71),(R u58 (R u57 Z2956 57) 58),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,(R Z3907 u90 90),Z998,Z998⟩,Z1636,Z2280⟩,⟨⟨Z519,Z3322,Z519,Z519⟩,⟨Z1158,Z3980,Z1158,Z1158⟩,Z1798,Z2409⟩,⟨⟨(R u70 Z664 70),Z3519,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1390,(R Z4052 u90 90),Z1390,Z1390⟩,(R Z1952 u118 118),(R (R Z2589 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u56 Z2807 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3786,Z898,Z898⟩,⟨Z1560,Z4152,Z1560,Z1560⟩,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z379 1),(R u126 Z3200 126),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1034,Z3923,Z1034,Z1034⟩,Z1687,(R Z2323 u125 125)⟩,⟨⟨Z556,Z3376,Z556,Z556⟩,⟨(R u121 Z1255 121),Z3996,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1834,Z2429⟩,⟨⟨(R u7 Z700 7),Z3589,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1422 u90 90),Z4070,(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u71 Z1997 71),Z2630⟩⟩,⟨⟨⟨Z164,Z2832,Z164,Z164⟩,⟨Z931,Z3832,Z931,Z931⟩,Z1579,Z2238⟩,⟨⟨Z433,Z3247,Z433,Z433⟩,⟨(R u6 Z1069 6),Z3944,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1741,Z2359⟩,⟨⟨Z579,Z3427,Z579,Z579⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4016 u90 90),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R Z1874 u5 5),Z2460⟩,⟨⟨Z743,Z3620,Z743,Z743⟩,⟨Z1457,Z4090,Z1457,Z1457⟩,(R Z2060 u120 120),Z2656⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u56 Z2866 56),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z975,Z3883,Z975,Z975⟩,Z1611,Z2260⟩,⟨⟨Z481,(R u56 Z3284 56),Z481,Z481⟩,⟨(R u7 Z1120 7),Z3960,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,Z2384⟩,⟨⟨Z616,Z3472,Z616,Z616⟩,⟨(R Z1374 u123 123),Z4034,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z1904 u69 69),(R u121 Z2519 121)⟩,⟨⟨Z789,Z3670,Z789,Z789⟩,⟨Z1484,Z4108,Z1484,Z1484⟩,(R u58 Z2137 58),Z2683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2747 u118 118) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3746,Z858,Z858⟩,⟨Z1538,Z4134,Z1538,Z1538⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R u71 Z313 71),(R u58 Z3067 58),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3911,Z1002,Z1002⟩,(R u1 Z1644 1),(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z526,Z3331,Z526,Z526⟩,⟨(R u56 Z1172 56),(R Z3984 u90 90),(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1820,Z2413⟩,⟨⟨(R u70 Z673 70),Z3550,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1394,(R Z4056 u90 90),Z1394,Z1394⟩,(R u7 Z1968 7),Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u56 Z2811 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3792,Z905,Z905⟩,⟨Z1564,Z4159,Z1564,Z1564⟩,Z2225⟩,⟨⟨(R u65 Z402 65),(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1041,Z3927,Z1041,Z1041⟩,Z1705,(R Z2328 u125 125)⟩,⟨⟨Z562,Z3384,Z562,Z562⟩,⟨(R u121 Z1261 121),Z4000,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1841,Z2433⟩,⟨⟨(R u71 Z714 71),Z3596,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1427 u90 90),Z4076,(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R u71 Z2003 71),(R Z2642 u123 123)⟩⟩,⟨⟨⟨Z190,Z2846,Z190,Z190⟩,⟨Z939,Z3859,Z939,Z939⟩,Z1584,Z2242⟩,⟨⟨Z451,(R (R Z3260 u123 123) u125 125),Z451,Z451⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z3948 u90 90),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1745,(R u126 Z2363 126)⟩,⟨⟨Z584,Z3436,Z584,Z584⟩,⟨Z1351,Z4020,Z1351,Z1351⟩,Z1881,Z2466⟩,⟨⟨Z751,Z3641,Z751,Z751⟩,⟨Z1465,Z4094,Z1465,Z1465⟩,(R u121 Z2093 121),(R u56 Z2660 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u56 (R u54 Z2875 54) 56),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z3895,Z980,Z980⟩,Z1615,Z2264⟩,⟨⟨Z493,Z3296,Z493,Z493⟩,⟨(R u7 Z1129 7),Z3964,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,Z2388⟩,⟨⟨Z625,Z3495,Z625,Z625⟩,⟨Z1378,Z4038,Z1378,Z1378⟩,(R u54 (R u6 Z1915 6) 54),(R u121 Z2528 121)⟩,⟨⟨(R u1 Z795 1),Z3708,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1493,Z4114,Z1493,Z1493⟩,Z2148,Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2752 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3758,Z872,Z872⟩,⟨Z1543,Z4140,Z1543,Z1543⟩,Z2201⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3096,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1009,Z3915,Z1009,Z1009⟩,(R u65 Z1673 65),Z2303⟩,⟨⟨Z534,Z3339,Z534,Z534⟩,⟨Z1184,Z3988,Z1184,Z1184⟩,Z1824,Z2418⟩,⟨⟨(R u70 Z679 70),Z3568,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1408,(R Z4062 u90 90),Z1408,Z1408⟩,(R u7 Z1976 7),(R (R Z2618 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z2815 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z3823,Z916,Z916⟩,Z1569,Z2229⟩,⟨⟨(R u65 Z409 65),(R (R Z3232 u59 59) u61 61),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1051 u69 69),Z3933,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,Z2333⟩,⟨⟨Z567,Z3390,Z567,Z567⟩,⟨(R u58 Z1289 58),Z4004,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1848,Z2445⟩,⟨⟨(R u71 Z723 71),Z3611,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1442,Z4080,Z1442,Z1442⟩,Z2016,Z2647⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2853 u120 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z948,Z3863,Z948,Z948⟩,Z1589,Z2252⟩,⟨⟨Z469,Z3270,Z469,Z469⟩,⟨(R u70 Z1091 70),Z3952,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,Z2368⟩,⟨⟨Z593,Z3443,Z593,Z593⟩,⟨Z1359,Z4024,Z1359,Z1359⟩,Z1889,Z2480⟩,⟨⟨Z760,Z3652,Z760,Z760⟩,⟨(R Z1476 u125 125),Z4099,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2102 121),(R u56 Z2665 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2943 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z987,Z3899,Z987,Z987⟩,Z1621,Z2268⟩,⟨⟨Z503,(R u126 Z3306 126),Z503,Z503⟩,⟨(R u71 Z1144 71),Z3968,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1783,Z2393⟩,⟨⟨Z633,Z3503,Z633,Z633⟩,⟨Z1382,Z4042,Z1382,Z1382⟩,(R u54 (R u6 Z1924 6) 54),Z2537⟩,⟨⟨(R u65 Z824 65),Z3718,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1509,Z4118,Z1509,Z1509⟩,Z2156,(R Z2698 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u54 Z2710 54),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z3733,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u126 Z1522 126),Z4125,(R u126 Z1522 126),(R u126 Z1522 126)⟩,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z302 71),(R u58 (R u57 Z2950 57) 58),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z994,Z3904,Z994,Z994⟩,Z1628,Z2275⟩,⟨⟨Z512,Z3319,Z512,Z512⟩,⟨(R u71 Z1153 71),Z3977,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1795,Z2399⟩,⟨⟨(R u6 Z650 6),Z3512,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1387,(R Z4049 u90 90),Z1387,Z1387⟩,(R u70 Z1944 70),Z2577⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u56 (R u54 Z2766 54) 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z895 u90 90),Z3763,(R Z895 u90 90),(R Z895 u90 90)⟩,⟨Z1549,Z4147,Z1549,Z1549⟩,(R Z2217 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1027 u5 5),Z3920,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1682 65),Z2311⟩,⟨⟨Z553,Z3372,Z553,Z553⟩,⟨(R Z1213 u120 120),Z3993,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1829,Z2424⟩,⟨⟨(R u7 Z694 7),Z3577,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1419,Z4067,Z1419,Z1419⟩,(R u71 Z1991 71),Z2624⟩⟩,⟨⟨⟨Z161,Z2821,Z161,Z161⟩,⟨Z926,Z3829,Z926,Z926⟩,Z1575,Z2234⟩,⟨⟨Z424,(R (R Z3237 u59 59) u61 61),Z424,Z424⟩,⟨Z1057,Z3941,Z1057,Z1057⟩,Z1731,Z2356⟩,⟨⟨Z576,Z3422,Z576,Z576⟩,⟨Z1339,Z4013,Z1339,Z1339⟩,Z1860,Z2457⟩,⟨⟨(R u71 Z732 71),Z3617,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4085,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2038,(R u56 Z2653 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u56 (R u54 Z2861 54) 56),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3880,Z972,Z972⟩,Z1608,Z2257⟩,⟨⟨Z477,(R u56 Z3281 56),Z477,Z477⟩,⟨Z1110,Z3957,Z1110,Z1110⟩,Z1760,Z2377⟩,⟨⟨Z610,Z3467,Z610,Z610⟩,⟨(R Z1371 u123 123),Z4031,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R Z1901 u69 69),Z2486⟩,⟨⟨Z775,Z3660,Z775,Z775⟩,⟨Z1481,Z4105,Z1481,Z1481⟩,Z2112,Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3739,Z845,Z845⟩,⟨Z1535,Z4131,Z1535,Z1535⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u71 Z310 71),(R (R u58 Z2972 58) u62 62),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,(R Z3908 u90 90),Z999,Z999⟩,Z1638,Z2285⟩,⟨⟨Z521,Z3324,Z521,Z521⟩,⟨Z1163,Z3981,Z1163,Z1163⟩,Z1799,Z2410⟩,⟨⟨(R u70 Z667 70),Z3522,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1391,(R Z4053 u90 90),Z1391,Z1391⟩,Z1958,(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u56 Z2808 56),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z3787,Z900,Z900⟩,⟨Z1561,Z4153,Z1561,Z1561⟩,(R Z2222 u123 123)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1035,Z3924,Z1035,Z1035⟩,Z1693,(R Z2325 u125 125)⟩,⟨⟨Z559,Z3378,Z559,Z559⟩,⟨(R u121 Z1257 121),Z3997,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1835,Z2430⟩,⟨⟨(R u7 Z703 7),Z3591,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1423 u90 90),Z4071,(R Z1423 u90 90),(R Z1423 u90 90)⟩,(R u71 Z1999 71),Z2636⟩⟩,⟨⟨⟨Z187,Z2843,Z187,Z187⟩,⟨Z933,Z3847,Z933,Z933⟩,Z1581,Z2239⟩,⟨⟨Z434,Z3257,Z434,Z434⟩,⟨(R u6 Z1071 6),Z3945,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1742,Z2360⟩,⟨⟨Z580,Z3432,Z580,Z580⟩,⟨(R Z1347 u59 59),Z4017,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1875 u5 5),Z2461⟩,⟨⟨Z745,Z3625,Z745,Z745⟩,⟨Z1459,Z4091,Z1459,Z1459⟩,(R Z2061 u120 120),Z2657⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u56 (R u54 Z2872 54) 56),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z976,Z3884,Z976,Z976⟩,Z1612,Z2261⟩,⟨⟨Z484,(R u126 Z3291 126),Z484,Z484⟩,⟨(R u7 Z1122 7),Z3961,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1772,Z2385⟩,⟨⟨Z618,Z3483,Z618,Z618⟩,⟨Z1375,Z4035,Z1375,Z1375⟩,Z1905,(R u121 Z2522 121)⟩,⟨⟨Z790,Z3683,Z790,Z790⟩,⟨Z1486,Z4110,Z1486,Z1486⟩,(R Z2139 u41 41),Z2687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2748 u118 118) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3749,Z860,Z860⟩,⟨Z1539,Z4135,Z1539,Z1539⟩,(R Z2195 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u58 Z3068 58),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3912,Z1003,Z1003⟩,(R u1 Z1653 1),(R Z2300 u61 61)⟩,⟨⟨Z527,Z3333,Z527,Z527⟩,⟨Z1174,Z3985,Z1174,Z1174⟩,Z1821,Z2414⟩,⟨⟨(R u70 Z674 70),Z3563,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1395,(R Z4057 u90 90),Z1395,Z1395⟩,(R u7 Z1971 7),Z2613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u56 Z2812 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3803,Z907,Z907⟩,⟨Z1565,Z4161,Z1565,Z1565⟩,Z2226⟩,⟨⟨(R u65 Z403 65),(R u126 (R (R Z3210 u118 118) u122 122) 126),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1043,Z3928,Z1043,Z1043⟩,Z1707,Z2329⟩,⟨⟨Z563,Z3385,Z563,Z563⟩,⟨(R Z1263 u90 90),Z4001,(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1842,Z2435⟩,⟨⟨(R u71 Z717 71),Z3598,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1428,Z4077,Z1428,Z1428⟩,(R u71 Z2004 71),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2847,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z942,Z3860,Z942,Z942⟩,Z1585,Z2243⟩,⟨⟨Z454,(R (R Z3263 u123 123) u125 125),Z454,Z454⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3949,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1746,(R u126 Z2365 126)⟩,⟨⟨Z586,Z3437,Z586,Z586⟩,⟨Z1353,Z4021,Z1353,Z1353⟩,Z1883,Z2467⟩,⟨⟨Z752,Z3645,Z752,Z752⟩,⟨Z1466,Z4095,Z1466,Z1466⟩,(R u121 Z2096 121),Z2662⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u56 Z2878 56),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z3896,Z981,Z981⟩,Z1616,Z2265⟩,⟨⟨Z495,Z3297,Z495,Z495⟩,⟨(R u7 Z1130 7),Z3965,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,Z2389⟩,⟨⟨(R Z627 u69 69),Z3498,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1379,Z4039,Z1379,Z1379⟩,(R u6 Z1918 6),(R u121 Z2529 121)⟩,⟨⟨(R u1 Z804 1),Z3710,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1505 u62 62),Z4115,(R Z1505 u62 62),(R Z1505 u62 62)⟩,Z2150,(R Z2694 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 (R u54 Z2754 54) 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3759,Z875,Z875⟩,⟨Z1544,Z4141,Z1544,Z1544⟩,Z2203⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3097,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1013,Z3916,Z1013,Z1013⟩,(R u65 Z1675 65),Z2304⟩,⟨⟨Z537,Z3341,Z537,Z537⟩,⟨Z1190,Z3989,Z1190,Z1190⟩,Z1825,Z2419⟩,⟨⟨Z682,Z3569,Z682,Z682⟩,⟨Z1409,Z4063,Z1409,Z1409⟩,(R u7 Z1977 7),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,Z3825,Z919,Z919⟩,Z1570,Z2230⟩,⟨⟨(R u65 Z411 65),(R (R Z3233 u59 59) u61 61),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1053 u69 69),Z3934,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2336⟩,⟨⟨Z568,Z3401,Z568,Z568⟩,⟨(R Z1290 u25 25),Z4005,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1849,Z2446⟩,⟨⟨(R u71 Z726 71),Z3613,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1449 u25 25),Z4081,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R u56 Z2019 56),(R u56 Z2648 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2854 u120 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z950,Z3864,Z950,Z950⟩,Z1590,Z2253⟩,⟨⟨(R Z472 u90 90),Z3271,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u70 Z1095 70),Z3953,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,(R u126 Z2369 126)⟩,⟨⟨Z596,Z3445,Z596,Z596⟩,⟨Z1360,Z4025,Z1360,Z1360⟩,Z1890,Z2482⟩,⟨⟨Z761,Z3653,Z761,Z761⟩,⟨(R Z1477 u125 125),Z4101,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2104 121),(R u56 Z2666 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z2944 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z3900,Z988,Z988⟩,Z1622,Z2269⟩,⟨⟨Z504,Z3309,Z504,Z504⟩,⟨(R u71 Z1146 71),Z3969,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,Z2394⟩,⟨⟨(R u6 Z635 6),Z3505,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1383,Z4043,Z1383,Z1383⟩,(R u54 (R u6 Z1925 6) 54),Z2541⟩,⟨⟨(R u65 Z826 65),Z3719,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1510,Z4120,Z1510,Z1510⟩,Z2158,(R Z2699 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z835 65),Z3735,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u126 Z1523 126),Z4126,(R u126 Z1523 126),(R u126 Z1523 126)⟩,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z303 71),(R u58 (R u57 Z2954 57) 58),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z995,Z3905,Z995,Z995⟩,Z1629,Z2276⟩,⟨⟨Z513,Z3320,Z513,Z513⟩,⟨(R u71 Z1155 71),Z3978,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1796,Z2401⟩,⟨⟨Z656,Z3514,Z656,Z656⟩,⟨Z1388,(R Z4050 u90 90),Z1388,Z1388⟩,(R u70 Z1946 70),Z2583⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R u54 Z2778 54) u62 62),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z896 u90 90),Z3764,(R Z896 u90 90),(R Z896 u90 90)⟩,⟨Z1550,Z4148,Z1550,Z1550⟩,(R Z2219 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1031,Z3921,Z1031,Z1031⟩,(R u65 Z1684 65),Z2315⟩,⟨⟨Z554,Z3373,Z554,Z554⟩,⟨(R Z1214 u120 120),Z3994,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1831,Z2425⟩,⟨⟨(R u7 Z695 7),Z3578,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1420,Z4068,Z1420,Z1420⟩,(R u71 Z1993 71),Z2626⟩⟩,⟨⟨⟨Z162,Z2823,Z162,Z162⟩,⟨Z928,Z3830,Z928,Z928⟩,Z1576,Z2235⟩,⟨⟨Z427,Z3245,Z427,Z427⟩,⟨(R u6 Z1063 6),Z3942,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1733,Z2357⟩,⟨⟨Z577,Z3424,Z577,Z577⟩,⟨(R (R Z1344 u25 25) u59 59),Z4014,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1866,Z2458⟩,⟨⟨Z735,Z3618,Z735,Z735⟩,⟨Z1455,Z4087,Z1455,Z1455⟩,Z2042,(R u56 Z2654 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u56 (R u54 Z2862 54) 56),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3881,Z973,Z973⟩,Z1609,Z2258⟩,⟨⟨Z478,(R u56 Z3282 56),Z478,Z478⟩,⟨(R u7 Z1116 7),Z3958,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2382⟩,⟨⟨Z612,Z3469,Z612,Z612⟩,⟨(R Z1372 u123 123),(R Z4032 u90 90),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z1902 u69 69),Z2487⟩,⟨⟨Z786,Z3661,Z786,Z786⟩,⟨Z1482,Z4106,Z1482,Z1482⟩,Z2117,Z2681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2742,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3741,Z847,Z847⟩,⟨Z1536,Z4132,Z1536,Z1536⟩,(R Z2192 u41 41)⟩,⟨⟨(R u71 Z311 71),Z3052,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3909,Z1000,Z1000⟩,Z1639,Z2291⟩,⟨⟨Z522,Z3327,Z522,Z522⟩,⟨Z1168,Z3982,Z1168,Z1168⟩,Z1803,Z2411⟩,⟨⟨(R u70 Z668 70),Z3545,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1392,(R Z4054 u90 90),Z1392,Z1392⟩,(R u7 Z1962 7),(R (R Z2592 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u56 Z2809 56),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3789,Z902,Z902⟩,⟨Z1562,Z4155,Z1562,Z1562⟩,Z2223⟩,⟨⟨(R u65 Z396 65),(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z3925,Z1037,Z1037⟩,Z1695,(R Z2326 u125 125)⟩,⟨⟨Z560,Z3380,Z560,Z560⟩,⟨(R u121 Z1258 121),Z3998,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1837,Z2431⟩,⟨⟨(R u7 Z704 7),Z3593,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1424 u90 90),Z4072,(R Z1424 u90 90),(R Z1424 u90 90)⟩,(R u71 Z2000 71),Z2639⟩⟩,⟨⟨⟨Z188,Z2844,Z188,Z188⟩,⟨Z935,Z3854,Z935,Z935⟩,Z1582,Z2240⟩,⟨⟨Z437,(R (R Z3258 u123 123) u125 125),Z437,Z437⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3946,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1743,(R u126 Z2361 126)⟩,⟨⟨Z581,Z3433,Z581,Z581⟩,⟨(R (R Z1348 u25 25) u59 59),Z4018,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1879,Z2464⟩,⟨⟨Z746,Z3632,Z746,Z746⟩,⟨Z1460,Z4092,Z1460,Z1460⟩,(R Z2062 u120 120),(R u56 Z2658 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u56 (R u54 Z2873 54) 56),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z977,Z3885,Z977,Z977⟩,Z1613,Z2262⟩,⟨⟨Z487,(R u126 Z3293 126),Z487,Z487⟩,⟨(R u7 Z1124 7),Z3962,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,Z2386⟩,⟨⟨Z619,Z3488,Z619,Z619⟩,⟨Z1376,Z4036,Z1376,Z1376⟩,(R u6 Z1909 6),(R u121 Z2523 121)⟩,⟨⟨Z791,Z3684,Z791,Z791⟩,⟨Z1487,Z4112,Z1487,Z1487⟩,Z2144,Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2750 u118 118) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3756,Z868,Z868⟩,⟨Z1540,Z4137,Z1540,Z1540⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨Z315,(R Z3077 u59 59),Z315,Z315⟩,⟨Z1004,Z3913,Z1004,Z1004⟩,(R (R Z1661 u41 41) u49 49),(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z528,Z3335,Z528,Z528⟩,⟨(R u56 Z1178 56),Z3986,(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1822,Z2415⟩,⟨⟨(R u70 Z676 70),Z3564,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1406,(R Z4058 u90 90),Z1406,Z1406⟩,(R u7 Z1973 7),(R (R Z2615 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 Z2813 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z3816,Z911,Z911⟩,⟨Z1566,Z4166,Z1566,Z1566⟩,Z2227⟩,⟨⟨(R u65 Z405 65),Z3211,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z3929,Z1045,Z1045⟩,Z1718,Z2330⟩,⟨⟨Z564,Z3386,Z564,Z564⟩,⟨Z1286,Z4002,Z1286,Z1286⟩,Z1846,Z2439⟩,⟨⟨(R u71 Z720 71),Z3602,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1431,Z4078,Z1431,Z1431⟩,Z2005,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2849,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z3861,Z945,Z945⟩,Z1586,Z2250⟩,⟨⟨Z460,Z3264,Z460,Z460⟩,⟨(R u70 Z1086 70),Z3950,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1748,Z2366⟩,⟨⟨Z590,Z3439,Z590,Z590⟩,⟨Z1354,Z4022,Z1354,Z1354⟩,Z1884,Z2469⟩,⟨⟨Z755,Z3647,Z755,Z755⟩,⟨Z1468,Z4096,Z1468,Z1468⟩,(R u121 Z2098 121),Z2663⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u56 Z2884 56),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z984,Z3897,Z984,Z984⟩,Z1617,Z2266⟩,⟨⟨Z500,(R u126 Z3302 126),Z500,Z500⟩,⟨(R u71 Z1139 71),Z3966,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1778,Z2390⟩,⟨⟨(R Z628 u69 69),Z3500,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1380,Z4040,Z1380,Z1380⟩,(R u6 Z1920 6),(R u121 Z2531 121)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3713,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1506 u62 62),Z4116,(R Z1506 u62 62),(R Z1506 u62 62)⟩,Z2152,(R Z2695 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u56 (R u54 Z2756 54) 56),Z35,Z35⟩,⟨Z878,Z3760,Z878,Z878⟩,⟨Z1545,Z4142,Z1545,Z1545⟩,Z2205⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3098,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1019,Z3917,Z1019,Z1019⟩,(R u65 Z1676 65),Z2306⟩,⟨⟨Z550,Z3351,Z550,Z550⟩,⟨Z1191,Z3990,Z1191,Z1191⟩,Z1826,Z2420⟩,⟨⟨Z686,Z3572,Z686,Z686⟩,⟨Z1410,Z4064,Z1410,Z1410⟩,(R u7 Z1978 7),(R (R Z2620 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z3826,Z921,Z921⟩,Z1571,Z2231⟩,⟨⟨(R u65 Z412 65),(R (R Z3234 u59 59) u61 61),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1054 u69 69),Z3937,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,Z2340⟩,⟨⟨Z569,Z3405,Z569,Z569⟩,⟨Z1322,Z4006,Z1322,Z1322⟩,Z1850,Z2448⟩,⟨⟨(R u71 Z727 71),Z3614,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4082,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2022,Z2650⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2855 u120 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z951,Z3866,Z951,Z951⟩,Z1595,Z2254⟩,⟨⟨(R Z473 u90 90),(R u56 Z3272 56),(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u70 Z1097 70),Z3954,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,(R u126 Z2371 126)⟩,⟨⟨Z599,Z3446,Z599,Z599⟩,⟨Z1362,Z4026,Z1362,Z1362⟩,Z1892,Z2483⟩,⟨⟨Z763,Z3654,Z763,Z763⟩,⟨(R Z1478 u125 125),Z4102,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2106 121),Z2667⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z3901,Z991,Z991⟩,Z1623,Z2271⟩,⟨⟨Z506,(R Z3315 u120 120),Z506,Z506⟩,⟨(R u71 Z1148 71),Z3970,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1786,Z2395⟩,⟨⟨(R u6 Z642 6),Z3508,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1384,Z4045,Z1384,Z1384⟩,(R u70 Z1935 70),(R u54 Z2560 54)⟩,⟨⟨(R u65 Z828 65),Z3721,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u126 Z1511 126),Z4122,(R u126 Z1511 126),(R u126 Z1511 126)⟩,Z2161,Z2700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2726 u49 49) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3737,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1528 u90 90),Z4127,(R Z1528 u90 90),(R Z1528 u90 90)⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z308 71),(R u58 (R u57 Z2955 57) 58),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z996,Z3906,Z996,Z996⟩,Z1634,Z2278⟩,⟨⟨Z516,Z3321,Z516,Z516⟩,⟨(R u71 Z1156 71),Z3979,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1797,Z2404⟩,⟨⟨(R u70 Z661 70),Z3515,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1389,(R Z4051 u90 90),Z1389,Z1389⟩,(R u70 Z1949 70),(R (R Z2588 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2806,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z897 u90 90),Z3784,(R Z897 u90 90),(R Z897 u90 90)⟩,⟨Z1553,Z4150,Z1553,Z1553⟩,(R Z2220 u123 123)⟩,⟨⟨Z368,(R Z3104 u122 122),Z368,Z368⟩,⟨Z1032,Z3922,Z1032,Z1032⟩,(R u65 Z1685 65),Z2317⟩,⟨⟨Z555,Z3375,Z555,Z555⟩,⟨(R Z1215 u120 120),Z3995,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1833,Z2427⟩,⟨⟨(R u7 Z697 7),Z3579,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1421,Z4069,Z1421,Z1421⟩,(R u71 Z1994 71),Z2627⟩⟩,⟨⟨⟨Z163,Z2824,Z163,Z163⟩,⟨Z929,Z3831,Z929,Z929⟩,Z1578,Z2236⟩,⟨⟨Z428,Z3246,Z428,Z428⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3943,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1736,(R u126 Z2358 126)⟩,⟨⟨Z578,Z3425,Z578,Z578⟩,⟨(R (R Z1345 u25 25) u59 59),Z4015,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1869,Z2459⟩,⟨⟨Z739,Z3619,Z739,Z739⟩,⟨Z1456,Z4089,Z1456,Z1456⟩,Z2048,Z2655⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u56 (R u54 Z2863 54) 56),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z974,Z3882,Z974,Z974⟩,Z1610,Z2259⟩,⟨⟨Z480,Z3283,Z480,Z480⟩,⟨(R u7 Z1118 7),Z3959,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2383⟩,⟨⟨Z613,Z3470,Z613,Z613⟩,⟨(R Z1373 u123 123),Z4033,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1903 u69 69),(R u121 Z2516 121)⟩,⟨⟨Z787,Z3663,Z787,Z787⟩,⟨Z1483,Z4107,Z1483,Z1483⟩,(R u58 Z2136 58),Z2682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3742,Z856,Z856⟩,⟨Z1537,Z4133,Z1537,Z1537⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u71 Z312 71),(R u58 Z3064 58),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3910,Z1001,Z1001⟩,Z1640,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z524,Z3328,Z524,Z524⟩,⟨(R u56 Z1170 56),(R Z3983 u90 90),(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1809,Z2412⟩,⟨⟨(R u70 Z670 70),Z3546,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1393,(R Z4055 u90 90),Z1393,Z1393⟩,(R u7 Z1965 7),(R (R Z2593 u118 118) u122 122)⟩⟩,⟨⟨⟨Z88,(R u56 Z2810 56),Z88,Z88⟩,⟨Z903,Z3791,Z903,Z903⟩,⟨Z1563,Z4157,Z1563,Z1563⟩,Z2224⟩,⟨⟨(R u65 Z399 65),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z3926,Z1039,Z1039⟩,Z1696,(R Z2327 u125 125)⟩,⟨⟨Z561,Z3382,Z561,Z561⟩,⟨(R u121 Z1260 121),Z3999,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1839,Z2432⟩,⟨⟨Z709,Z3595,Z709,Z709⟩,⟨(R Z1425 u90 90),Z4074,(R Z1425 u90 90),(R Z1425 u90 90)⟩,(R u71 Z2002 71),(R Z2641 u123 123)⟩⟩,⟨⟨⟨Z189,Z2845,Z189,Z189⟩,⟨Z937,Z3858,Z937,Z937⟩,Z1583,Z2241⟩,⟨⟨Z443,(R (R Z3259 u123 123) u125 125),Z443,Z443⟩,⟨(R u6 Z1074 6),(R Z3947 u90 90),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1744,Z2362⟩,⟨⟨Z583,Z3434,Z583,Z583⟩,⟨Z1350,Z4019,Z1350,Z1350⟩,Z1880,Z2465⟩,⟨⟨Z749,Z3637,Z749,Z749⟩,⟨Z1462,Z4093,Z1462,Z1462⟩,(R Z2063 u120 120),(R u56 Z2659 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u56 (R u54 Z2874 54) 56),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z3886,Z979,Z979⟩,Z1614,Z2263⟩,⟨⟨Z490,(R u126 Z3294 126),Z490,Z490⟩,⟨(R u7 Z1127 7),Z3963,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1774,Z2387⟩,⟨⟨Z622,Z3491,Z622,Z622⟩,⟨Z1377,Z4037,Z1377,Z1377⟩,(R u6 Z1914 6),(R u121 Z2525 121)⟩,⟨⟨Z792,Z3686,Z792,Z792⟩,⟨Z1492,Z4113,Z1492,Z1492⟩,Z2145,Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2751 u118 118) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3757,Z870,Z870⟩,⟨Z1541,Z4139,Z1541,Z1541⟩,Z2200⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3095,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1006,Z3914,Z1006,Z1006⟩,(R u65 Z1670 65),(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z533,Z3337,Z533,Z533⟩,⟨(R u56 Z1181 56),Z3987,(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1823,Z2416⟩,⟨⟨(R u70 Z677 70),Z3566,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1407,(R Z4060 u90 90),Z1407,Z1407⟩,(R u7 Z1974 7),(R (R Z2616 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 Z2814 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z3817,Z913,Z913⟩,Z1567,Z2228⟩,⟨⟨(R u65 Z408 65),Z3231,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1048,Z3930,Z1048,Z1048⟩,Z1721,Z2331⟩,⟨⟨Z565,Z3388,Z565,Z565⟩,⟨(R u58 Z1287 58),Z4003,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1847,Z2440⟩,⟨⟨(R u71 Z721 71),Z3603,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1436,Z4079,Z1436,Z1436⟩,Z2011,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2850,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z3862,Z947,Z947⟩,Z1587,Z2251⟩,⟨⟨(R Z468 u90 90),(R u56 Z3269 56),(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u70 Z1089 70),Z3951,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1749,(R u126 Z2367 126)⟩,⟨⟨Z592,Z3441,Z592,Z592⟩,⟨Z1356,Z4023,Z1356,Z1356⟩,Z1886,Z2478⟩,⟨⟨Z758,Z3651,Z758,Z758⟩,⟨Z1471,Z4097,Z1471,Z1471⟩,(R u121 Z2100 121),(R u56 Z2664 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2942 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z985,Z3898,Z985,Z985⟩,Z1620,Z2267⟩,⟨⟨Z501,(R u126 Z3303 126),Z501,Z501⟩,⟨(R u71 Z1142 71),Z3967,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1780,Z2392⟩,⟨⟨(R Z631 u69 69),Z3501,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1381,Z4041,Z1381,Z1381⟩,(R u54 (R u6 Z1921 6) 54),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z821 65),Z3716,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1507 u62 62),Z4117,(R Z1507 u62 62),(R Z1507 u62 62)⟩,Z2154,(R Z2696 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u56 (R u54 Z2757 54) 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3761,Z884,Z884⟩,⟨Z1546,Z4144,Z1546,Z1546⟩,Z2209⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3099 u122 122) u123 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1022,Z3918,Z1022,Z1022⟩,(R u65 Z1679 65),Z2307⟩,⟨⟨Z551,Z3352,Z551,Z551⟩,⟨Z1194,Z3991,Z1194,Z1194⟩,Z1827,Z2421⟩,⟨⟨(R u7 Z688 7),Z3574,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1411,Z4065,Z1411,Z1411⟩,Z1979,Z2621⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2819,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z3827,Z924,Z924⟩,Z1572,Z2232⟩,⟨⟨Z417,(R Z3235 u61 61),Z417,Z417⟩,⟨(R Z1055 u69 69),Z3938,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1727,Z2342⟩,⟨⟨Z574,Z3410,Z574,Z574⟩,⟨Z1328,Z4009,Z1328,Z1328⟩,Z1851,Z2450⟩,⟨⟨(R u71 Z729 71),Z3615,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4083,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u56 Z2025 56),Z2651⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2856 u120 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3868,Z957,Z957⟩,Z1601,Z2255⟩,⟨⟨Z474,(R u56 Z3273 56),Z474,Z474⟩,⟨(R u70 Z1100 70),Z3955,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1757,(R u126 Z2372 126)⟩,⟨⟨(R Z601 u5 5),Z3452,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1365,Z4027,Z1365,Z1365⟩,Z1895,Z2484⟩,⟨⟨Z771,Z3656,Z771,Z771⟩,⟨(R Z1479 u125 125),Z4103,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2107 121),Z2675⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u58 (R u57 Z2948 57) 58),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z3902,Z992,Z992⟩,Z1625,Z2272⟩,⟨⟨Z507,Z3317,Z507,Z507⟩,⟨(R u71 Z1150 71),Z3973,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1789,Z2396⟩,⟨⟨(R u6 Z647 6),Z3509,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1385,Z4047,Z1385,Z1385⟩,(R u70 Z1938 70),Z2570⟩,⟨⟨(R u65 Z830 65),Z3722,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u126 Z1516 126),Z4123,(R u126 Z1516 126),(R u126 Z1516 126)⟩,(R Z2164 u122 122),(R u54 Z2703 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2175752 ok2175752)
