import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 128655746220096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1499191) (lf 68725987057755) (lf 3244301)) (node (lf 1243008891726479364) (lf 16980091067) (lf 1908841) (lf 3359063)) (node (lf 1318945) (lf 9445602263833815416992) (lf 140203907735783) (lf 15033475168)) (node (lf 128104984289445) (lf 14966972619) (lf 140754603065534) (lf 15704662122))) (node (node (node (lf 1237127) (lf 15435874390) (lf 1237127) (lf 1237127)) (lf 66524279136281) (lf 69825498701911) (lf 3473689)) (node (lf 1253401) (lf 35738356211759) (lf 132506789404841) (lf 3359079)) (node (lf 8264866511433774596240) (lf 113263121064070) (lf 7584211025) (lf 11274616839)) (node (lf 3288703013) (lf 132505178579145) (lf 70926889590881) (lf 123155503644696))) (node (node (node (lf 1679505) (lf 136354475212896) (lf 1679505) (lf 1679505)) (lf 16711688377) (lf 106390194929471084095537184) (lf 3506473)) (node (lf 10604478619) (lf 106115691372719) (lf 7181262891) (lf 3375481)) (node (lf 11611218085) (lf 1663051) (lf 8658034777) (lf 15436144742)) (node (lf 7449600047) (lf 1540282755513507862) (lf 141304358904033) (lf 131952670539816))) (node (node (node (lf 1695903) (lf 139654620758136) (lf 1695903) (lf 1695903)) (lf 104466222637226) (lf 15570862244) (lf 3440961)) (node (lf 2214846487) (lf 96718788228421268288241712) (lf 62129856929871) (lf 3539327)) (node (lf 127005338427555) (lf 14832771277) (lf 17181941980) (lf 12215001142)) (node (lf 62126769446953) (lf 16711950553) (lf 9482770506746634698944) (lf 105565599039546)))) (node (node (node (node (lf 73733) (lf 139650862661696) (lf 73733) (lf 73733)) (lf 11437260579666835849238) (lf 68725987057741) (lf 3162383)) (node (lf 1237015) (lf 12953559197) (lf 66527500755017) (lf 3490135)) (node (lf 35736342732825) (lf 1613893) (lf 140203907735727) (lf 15704563818)) (node (lf 8560118009301034123400) (lf 16040845519) (lf 2105473) (lf 16644186232))) (node (node (node (lf 79790579942186610048679940) (lf 16912449622) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 66524279021593) (lf 69825364451415) (lf 3440927)) (node (lf 84628054252200188107210760) (lf 69823350956063) (lf 16175145161) (lf 3506535)) (node (lf 2886000675) (lf 48933703852103) (lf 141303419363561) (lf 12483354682)) (node (lf 11879686315) (lf 8855378520966094717072) (lf 70926889394241) (lf 136349643374616))) (node (node (node (lf 918828892453732484) (lf 131956831289446) (lf 918828892453732484) (lf 918828892453732484)) (lf 106115288604825) (lf 141302345490653) (lf 3178801)) (node (lf 2214830101) (lf 140200686117023) (lf 15772237994) (lf 3473785)) (node (lf 25841275035683) (lf 13826097355) (lf 141303956054201) (lf 16107233392)) (node (lf 12819243183) (lf 1777753) (lf 141304224751841) (lf 102266795671606))) (node (node (lf 139273) (lf 1548349) (lf 61029808136231) (lf 3547567)) (node (lf 6375858207) (lf 106115691421881) (lf 62129856897071) (lf 1187973)) (node (lf 8486285992611741450374) (lf 5436465227) (lf 16980345020) (lf 12886089792)) (node (lf 132503030833321) (lf 16711884953) (lf 3219847) (lf 123157785346106)))) (node (node (node (node (lf 1122437) (lf 126457259802696) (lf 1122437) (lf 1122437)) (lf 855785096552431766) (lf 139103322218701) (lf 3293455)) (node (lf 47832447000599) (lf 16980091053) (lf 66528037642281) (lf 3318163)) (node (lf 87045020344130017658339344) (lf 1679557) (lf 140203773485263) (lf 16912449541)) (node (lf 10994736874783114616866) (lf 62127843434569) (lf 70927023841345) (lf 17046839422))) (node (node (node (lf 237585) (lf 15704342618) (lf 237585) (lf 237585)) (lf 16711622839) (lf 69825364418639) (lf 3178789)) (node (lf 7969822186296669536392) (lf 69823216705583) (lf 15638012073) (lf 3285391)) (node (lf 93469629776035) (lf 99135754527527676485877768) (lf 1153054011731804368) (lf 13422878792)) (node (lf 12685025453) (lf 1810629) (lf 70926084087873) (lf 102265856147496))) (node (node (node (lf 9961593105864873607174) (lf 131957099724906) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9150449853405433495704) (lf 8302034753247350751392) (lf 3473719)) (node (lf 10537361557) (lf 140200551866543) (lf 7584178221) (lf 3219847)) (node (lf 56628003282983) (lf 5167996997) (lf 140754200232120) (lf 16912539772)) (node (lf 16040452267) (lf 66526426882121) (lf 141304224555201) (lf 12214550582))) (node (node (lf 1187977) (lf 68723839311917) (lf 13208364209916567142438) (lf 3408201)) (node (lf 12819112095) (lf 141300197744801) (lf 61030076833871) (lf 12483338298)) (node (lf 1384489) (lf 7449731147) (lf 1720445434923302974) (lf 1187926)) (node (lf 8855234388183685070992) (lf 136903761928345) (lf 3449251) (lf 136351925076026)))) (node (node (node (node (lf 188423) (lf 138551887888456) (lf 188423) (lf 188423)) (lf 35737953558553) (lf 1135030266232406172) (lf 3211543)) (node (lf 84022336846697872777953286) (lf 35738356244535) (lf 16712016103) (lf 3473761)) (node (lf 106113677893785) (lf 56630687899719) (lf 8855513644349823500462) (lf 1105937)) (node (lf 837765199746654370) (lf 62128917192777) (lf 70927023743073) (lf 105563317338136))) (node (node (node (lf 630813) (lf 17046683738) (lf 630813) (lf 630813)) (lf 136901614297257) (lf 123160269275294) (lf 3309863)) (node (lf 50031738740763) (lf 106115691405495) (lf 9150666052579047833768) (lf 3457393)) (node (lf 11342749859) (lf 8560226109437932765320) (lf 9445818464106941382832) (lf 1106010)) (node (lf 4228259887) (lf 14832672917) (lf 141304359002305) (lf 11275026472))) (node (node (node (lf 1302663) (lf 136355548954736) (lf 1302663) (lf 1302663)) (lf 1414163272302936090) (lf 9445746396616225063072) (lf 3277119)) (node (lf 12684894365) (lf 7084410014100092207262) (lf 1639378441197944876) (lf 3408255)) (node (lf 100616656707747) (lf 14027432139) (lf 1024093) (lf 10201735192)) (node (lf 35737416622121) (lf 53332287234073) (lf 141303419248833) (lf 131953610063926))) (node (node (lf 1543675923) (lf 106115557187741) (lf 130857454854310) (lf 3539273)) (node (lf 14966579355) (lf 9445602264933595545776) (lf 69826438291535) (lf 1089622)) (node (lf 89464347826474012186542088) (lf 14027448519) (lf 141304358887615) (lf 15033573472)) (node (lf 12617973924) (lf 1558297154291458074) (lf 3383707) (lf 12885606464))))) (node (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 1396149973103861798) (lf 53332555816989) (lf 3260685)) (node (lf 10537345173) (lf 139100906021037) (lf 66528037642343) (lf 3408215)) (node (lf 35736342749209) (lf 4765294659) (lf 132507192058063) (lf 15435874309)) (node (lf 6789194545579406164104) (lf 16040714443) (lf 140754602934462) (lf 16107044881))) (node (node (node (lf 1368199) (lf 15704342614) (lf 1368199) (lf 1368199)) (lf 35737953443865) (lf 53332690001951) (lf 3490073)) (node (lf 84626873552489231146975240) (lf 35738356211743) (lf 136904835915977) (lf 3408231)) (node (lf 8265006124671624773776) (lf 126457260597382) (lf 70926084202577) (lf 11275395112)) (node (lf 401453) (lf 132506252353741) (lf 70926889590849) (lf 126454038577176))) (node (node (node (lf 1417373) (lf 138553498501216) (lf 1417373) (lf 1417373)) (lf 12416524441) (lf 106390194929471083827036192) (lf 3522857)) (node (lf 1286173) (lf 106115691372703) (lf 1630363545428901930) (lf 3408249)) (node (lf 1384613) (lf 58829979623499) (lf 8658034745) (lf 15704342535)) (node (lf 91277957943850287122169894) (lf 1540279456911376406) (lf 141304358904001) (lf 136350717116456))) (node (node (node (lf 1695919) (lf 139654889193596) (lf 1695919) (lf 1695919)) (lf 104466222637210) (lf 1605796) (lf 3473729)) (node (lf 4228128799) (lf 96718788228421268288241696) (lf 62129856929839) (lf 1105925)) (node (lf 127005875298467) (lf 14832738501) (lf 17181941948) (lf 12482723857)) (node (lf 91882494649641645491191824) (lf 15101272217) (lf 9482770504547611443392) (lf 109963645616186)))) (node (node (node (node (lf 172037) (lf 13422477384) (lf 172037) (lf 172037)) (lf 104465954168998) (lf 15101305037) (lf 3211535)) (node (lf 47830433718291) (lf 16980123837) (lf 66527500754985) (lf 3539287)) (node (lf 53328528777241) (lf 1459208065340948484) (lf 140203773485287) (lf 16107217008)) (node (lf 8560118009301034107016) (lf 8781650092566125297862) (lf 70927023841401) (lf 16912449553))) (node (node (node (lf 6198790635083801870468) (lf 17046683734) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12953526455) (lf 52232909938719) (lf 3522847)) (node (lf 84628054252200188107194376) (lf 34638576148527) (lf 16175145129) (lf 3539303)) (node (lf 11208532131) (lf 99135754527527676485877828) (lf 132507192074449) (lf 12885426183)) (node (lf 11611234469) (lf 8855446076609906966672) (lf 70926621089889) (lf 138548666662936))) (node (node (node (lf 253969) (lf 136354877866086) (lf 253969) (lf 253969)) (lf 136902151184553) (lf 123710025113761) (lf 3359031)) (node (lf 4093911069) (lf 105015911309487) (lf 130857655943338) (lf 3506553)) (node (lf 30239321546787) (lf 15705145547) (lf 136904835801273) (lf 16643981319)) (node (lf 16040468655) (lf 53332287348809) (lf 141304224751809) (lf 105565330604086))) (node (node (lf 270353) (lf 35738222026797) (lf 1612349146718330950) (lf 3178821)) (node (lf 86441664369572614550798358) (lf 106115691389105) (lf 69826572574799) (lf 10201636888)) (node (lf 8486322021408760414342) (lf 5436465223) (lf 2089087) (lf 13422362641)) (node (lf 132504104607917) (lf 136904298930377) (lf 3227907) (lf 126456320278586)))) (node (node (node (node (lf 1351813) (lf 128656283091016) (lf 1351813) (lf 1351813)) (lf 104465886920854) (lf 139103322218653) (lf 3326223)) (node (lf 47830836371475) (lf 16980091037) (lf 62129453998121) (lf 3375457)) (node (lf 87046200935750735069642768) (lf 1630279) (lf 140203773485231) (lf 16912523388)) (node (lf 102816082665643) (lf 62128917192783) (lf 70927023808625) (lf 92369177608216))) (node (node (node (lf 368657) (lf 16107044954) (lf 368657) (lf 368657)) (lf 106115288719529) (lf 69825364418591) (lf 3227941)) (node (lf 7969822190145161576584) (lf 69823216705567) (lf 136905372803273) (lf 3342703)) (node (lf 1351717) (lf 99135754527527676485861384) (lf 1153054011731804336) (lf 704519)) (node (lf 12684992677) (lf 1810581) (lf 141304359002361) (lf 105564391079976))) (node (node (node (lf 1302673) (lf 136355146301546) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 9445746397716005191840) (lf 3506487)) (node (lf 12684861595) (lf 140200551866527) (lf 8389484589) (lf 3416479)) (node (lf 56628540153895) (lf 630859) (lf 136904768684216) (lf 17046683655)) (node (lf 12819226791) (lf 48934106505241) (lf 141303956250849) (lf 123157516910646))) (node (node (lf 1319057) (lf 68723839311901) (lf 131407277777095) (lf 3424585)) (node (lf 14966595743) (lf 141300197728433) (lf 61030076833839) (lf 12885991488)) (node (lf 89462576903014139050622984) (lf 6375989319) (lf 14093889002892771967038) (lf 737297)) (node (lf 8855301943827497320592) (lf 52233044189259) (lf 3482023) (lf 138550948364346)))) (node (node (node (node (lf 319495) (lf 139651399532616) (lf 319495) (lf 319495)) (lf 66524816023607) (lf 1826911) (lf 3375385)) (node (lf 100615985504407) (lf 35738356244527) (lf 15638257865) (lf 3490145)) (node (lf 123708011454621) (lf 56630687883331) (lf 9372026984762097385646) (lf 1187975)) (node (lf 1053937981860438178) (lf 101553310987325458780586000) (lf 70927023743041) (lf 109961363914776))) (node (node (node (lf 9887797121271134814212) (lf 126458870415456) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 136901614297241) (lf 139652943691934) (lf 3375401)) (node (lf 50031738707987) (lf 106115691405487) (lf 1925227) (lf 3482023)) (node (lf 11611185315) (lf 8560262138234951729288) (lf 1153054011328954544) (lf 15033171975)) (node (lf 7449485359) (lf 120960776175764) (lf 141304358969585) (lf 123156577386536))) (node (node (node (lf 1433735) (lf 138554572243056) (lf 1433735) (lf 1433735)) (lf 1414164371814563866) (lf 15637979301) (lf 3350935)) (node (lf 14832378013) (lf 9371810785588751483038) (lf 1957999) (lf 3441023)) (node (lf 127004935774371) (lf 13758980293) (lf 1024061) (lf 11274616849)) (node (lf 62125695688745) (lf 66526963769369) (lf 9482770506747171700960) (lf 136351656640566))) (node (node (lf 1812127763) (lf 139101174472891) (lf 127558852591782) (lf 3162443)) (node (lf 12819095703) (lf 9445602264933595545760) (lf 110621361574202983892762670) (lf 737285)) (node (lf 89464347826477860678582280) (lf 14966989007) (lf 141304358756543) (lf 15435874321)) (node (lf 12617973908) (lf 1558296054712582170) (lf 3227913) (lf 12885639232))))) (node (node (node (node (node (lf 10872733828) (lf 136352327729216) (lf 10872733828) (lf 10872733828)) (lf 1396149973103861782) (lf 68725718605901) (lf 3293453)) (node (lf 1253525) (lf 139100906021021) (lf 62129454243913) (lf 3424599)) (node (lf 53328528793625) (lf 5033730115) (lf 132507192058031) (lf 15436128358)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 1153061708313116862) (lf 16107315312))) (node (node (node (lf 1630343) (lf 16107044950) (lf 1630343) (lf 1630343)) (lf 66524816023593) (lf 69825498701903) (lf 3522841)) (node (lf 84628054252200188107210772) (lf 69823350956087) (lf 136904835915945) (lf 3424615)) (node (lf 1335331) (lf 126457663250566) (lf 7583965233) (lf 12214255623)) (node (lf 368677) (lf 132506252353737) (lf 70926889525345) (lf 128653061865496))) (node (node (node (lf 1679517) (lf 139653010145376) (lf 1679517) (lf 1679517)) (lf 16711622825) (lf 106390194929469984315408416) (lf 3309867)) (node (lf 2214830107) (lf 140200686117047) (lf 15973834954) (lf 3424633)) (node (lf 1417381) (lf 58829979639883) (lf 13872528070709319761976) (lf 15704580202)) (node (lf 11879702699) (lf 12617996333166656798742) (lf 141304358772929) (lf 138549740404776))) (node (node (lf 927837191354318982) (lf 103366643761306) (lf 15570862244) (lf 3506497)) (node (lf 2080595991) (lf 96718788228421268019740704) (lf 69826572574823) (lf 1187845)) (node (lf 127005875364007) (lf 990906280989769924) (lf 140754468700348) (lf 12483436602)) (node (lf 132503030849709) (lf 16711885001) (lf 3162371) (lf 12482953274)))) (node (node (node (node (lf 303109) (lf 13422510152) (lf 303109) (lf 303109)) (lf 104465954168982) (lf 16980386013) (lf 3244303)) (node (lf 30238650343447) (lf 139101174472877) (lf 57731273269289) (lf 3391835)) (node (lf 53330676293661) (lf 13758963909) (lf 131407411994831) (lf 16643981317)) (node (lf 1400875) (lf 1712209) (lf 70927023841393) (lf 16912621692))) (node (node (node (lf 7379382255801213173892) (lf 15033172058) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416639145) (lf 69825364451407) (lf 3178785)) (node (lf 6789122479188201341064) (lf 34638576148511) (lf 16712016073) (lf 3391851)) (node (lf 11476967587) (lf 99135164195684672269221896) (lf 132507191877809) (lf 12886007872)) (node (lf 12684992683) (lf 1810649) (lf 70926621089857) (lf 139648178307096))) (node (node (node (lf 385041) (lf 138553901154406) (lf 385041) (lf 385041)) (lf 136902151184537) (lf 141302345474257) (lf 3408183)) (node (lf 6241394717) (lf 105015911309471) (lf 8389533803) (lf 3539321)) (node (lf 56627600613411) (lf 1679437) (lf 140754200363224) (lf 16644104312)) (node (lf 11745452199) (lf 66526963769431) (lf 141304224686305) (lf 109963377180726))) (node (node (lf 401425) (lf 35738222026781) (lf 1612349146718330918) (lf 3195205)) (node (lf 10805829787) (lf 141300197744825) (lf 69826572574767) (lf 11275378728)) (node (lf 8486322024707362447494) (lf 6376005711) (lf 1720445434923434078) (lf 13422960712)) (node (lf 132504104607913) (lf 123709622395033) (lf 3350935) (lf 128655343566906)))) (node (node (node (node (lf 1613957) (lf 131954818023496) (lf 1613957) (lf 1613957)) (lf 1515577) (lf 16980353229) (lf 3391763)) (node (lf 47832446984211) (lf 9298023808194401632412) (lf 66527500509225) (lf 3408225)) (node (lf 87046201075363972919820304) (lf 47833655337027) (lf 140203773452495) (lf 17046741118)) (node (lf 102816082649251) (lf 53331750395977) (lf 70927023808609) (lf 100065759117336))) (node (node (node (lf 630801) (lf 16643981402) (lf 630801) (lf 630801)) (lf 106115288719513) (lf 140202833862863) (lf 3309861)) (node (lf 7969822190145161560200) (lf 69823216672815) (lf 136905372803241) (lf 3375473)) (node (lf 1315075282931302404) (lf 114912455614661) (lf 1085498367650955440) (lf 1106006)) (node (lf 846773498580123812) (lf 1613973) (lf 141304359002353) (lf 109962437656616))) (node (node (node (lf 1433745) (lf 138554169589866) (lf 1433745) (lf 1433745)) (lf 1414164371881812010) (lf 9445746397716005126304) (lf 3522871)) (node (lf 14832345243) (lf 140200551833775) (lf 8389533773) (lf 3359103)) (node (lf 56628540203047) (lf 5436448837) (lf 1153058409375531192) (lf 17046757502)) (node (lf 16040452263) (lf 66526426882073) (lf 141303956250817) (lf 126456051843126))) (node (node (lf 1450129) (lf 12953559227) (lf 131407277777063) (lf 3457353)) (node (lf 10671579287) (lf 141300197728417) (lf 69826438324303) (lf 13422362629)) (node (lf 89464347826477860678582308) (lf 7449862223) (lf 1720444884026638398) (lf 1187930)) (node (lf 12685090981) (lf 52232909840411) (lf 3514795) (lf 139650460008506)))) (node (node (node (node (lf 581639) (lf 737366) (lf 581639) (lf 581639)) (lf 31339772715033) (lf 53332690034775) (lf 3408153)) (node (lf 86871620378758) (lf 35738356244511) (lf 15638257833) (lf 3514795)) (node (lf 123708011454617) (lf 56630687948871) (lf 9372022478413690945710) (lf 10200743943)) (node (lf 1053944579064430763) (lf 101553901350691461298487312) (lf 70927023611969) (lf 10201251864))) (node (node (node (lf 1286289) (lf 128657893703776) (lf 1286289) (lf 1286289)) (lf 12953526441) (lf 1843297) (lf 3424553)) (node (lf 10404224882845128286226) (lf 106115691405471) (lf 7449960523) (lf 3506545)) (node (lf 11611185315) (lf 8560262142083443769480) (lf 1024121) (lf 15033491552)) (node (lf 4228243495) (lf 1540282755513507910) (lf 141304358969569) (lf 126455112319016))) (node (node (node (lf 1695879) (lf 139654083887216) (lf 1695879) (lf 1695879)) (lf 105016045559979) (lf 1900740) (lf 3375425)) (node (lf 14832607389) (lf 1581121) (lf 62129856929895) (lf 3473791)) (node (lf 100617059377319) (lf 14832738507) (lf 8389369917) (lf 11275477032)) (node (lf 62126769446959) (lf 66526426767385) (lf 9482770506747171700928) (lf 138550679928886))) (node (node (lf 1234000593027235859) (lf 12685107373) (lf 1071984270166769830) (lf 3342667)) (node (lf 14966579351) (lf 9445602264933595480224) (lf 132507192090855) (lf 1089626)) (node (lf 89464347826477860678565896) (lf 16040730831) (lf 140203773386943) (lf 15436226662)) (node (lf 12349374612) (lf 1810525) (lf 3178765) (lf 123158187999296))))) (node (node (node (node (node (lf 1089541) (lf 138551351017536) (lf 1089541) (lf 1089541)) (lf 1396146674501730326) (lf 68725718605853) (lf 3326221)) (node (lf 1286293) (lf 12953559213) (lf 62129454243881) (lf 3473751)) (node (lf 53330676293663) (lf 5033746499) (lf 140203907735759) (lf 15704342533)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 140203706269886) (lf 16643981329))) (node (node (node (lf 40134926082057) (lf 16643981398) (lf 40134926082057) (lf 40134926082057)) (lf 66524816023577) (lf 52232909938767) (lf 3277083)) (node (lf 84628054252196339615170568) (lf 69823350956079) (lf 16712081641) (lf 3457383)) (node (lf 2617548835) (lf 1646665) (lf 111225898279995991730552880) (lf 12214919222)) (node (lf 499757) (lf 8265082710607389065360) (lf 70926889525313) (lf 131951596797976))) (node (node (node (lf 1679533) (lf 128658296356966) (lf 1679533) (lf 1679533)) (lf 16711622809) (lf 123710025212113) (lf 3440943)) (node (lf 4093878299) (lf 140200686117039) (lf 15973834922) (lf 3449251)) (node (lf 1368103) (lf 12175328513094859710530) (lf 141303956185273) (lf 16107044871)) (node (lf 11879702695) (lf 1540282755446259734) (lf 141304224751857) (lf 139649252048936))) (node (node (lf 1187857) (lf 104466155389082) (lf 1892455) (lf 3522881)) (node (lf 4228112407) (lf 96718788228420168508112928) (lf 62129856897103) (lf 1089553)) (node (lf 6715398561535624495238) (lf 1695823) (lf 140754468700348) (lf 12885426193)) (node (lf 132504104607919) (lf 14564270233) (lf 3195139) (lf 12482986042)))) (node (node (node (node (lf 565253) (lf 123158724870216) (lf 565253) (lf 565253)) (lf 101167352037526) (lf 15101304989) (lf 3260687)) (node (lf 47830836387863) (lf 139101174472861) (lf 66528037642313) (lf 3440987)) (node (lf 53330676293657) (lf 1646789) (lf 131407411994799) (lf 16644087928)) (node (lf 58827831894059) (lf 53331750412361) (lf 70927023841377) (lf 17046683665))) (node (node (node (lf 7379454313395251101828) (lf 15435874394) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12416639129) (lf 69825364451359) (lf 3277089)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 16712016041) (lf 3309933)) (node (lf 11476983971) (lf 99135754527523827993837576) (lf 132506789224625) (lf 13422362631)) (node (lf 11879686309) (lf 1777861) (lf 70926620958785) (lf 100066832859176))) (node (node (node (lf 647185) (lf 139653412798566) (lf 647185) (lf 647185)) (lf 136901614182553) (lf 9445746397716005191888) (lf 3424567)) (node (lf 10805813403) (lf 140200551866551) (lf 7584178253) (lf 3187075)) (node (lf 30239724216359) (lf 5436448843) (lf 140754200363192) (lf 16912449543)) (node (lf 12819226795) (lf 53332287348761) (lf 141304224686273) (lf 12214517814))) (node (node (lf 663569) (lf 68723839311931) (lf 1612345848116068390) (lf 3375433)) (node (lf 10805829783) (lf 106115691323553) (lf 69826438324327) (lf 12214902838)) (node (lf 8486322024707295297670) (lf 5302214727) (lf 1720445434923434046) (lf 704529)) (node (lf 7084346957107568115856) (lf 136904298930329) (lf 3416479) (lf 131953878499386)))) (node (node (node (node (lf 73735) (lf 136352864600136) (lf 73735) (lf 73735)) (lf 35737953558569) (lf 16980353181) (lf 3178773)) (node (lf 47832447049751) (lf 1564735) (lf 16175145191) (lf 3440993)) (node (lf 123708011454623) (lf 47834058006599) (lf 140203773452463) (lf 1187847)) (node (lf 129205167022243) (lf 62128917192781) (lf 70927023808577) (lf 102264782405656))) (node (node (node (lf 368669) (lf 16912449626) (lf 368669) (lf 368669)) (lf 136902151184567) (lf 140202833862815) (lf 3227943)) (node (lf 50031738724379) (lf 96111964126363120197550110) (lf 136904835670185) (lf 3441009)) (node (lf 11342749859) (lf 7969930299079227113608) (lf 1153054011731607728) (lf 737287)) (node (lf 3288719399) (lf 14564237461) (lf 141304359002337) (lf 11274993704))) (node (node (node (lf 1695889) (lf 139653681234026) (lf 1695889) (lf 1695889)) (lf 1414164371881811994) (lf 9445746397715736690848) (lf 3391803)) (node (lf 10805813397) (lf 140200551833759) (lf 8389533741) (lf 3383707)) (node (lf 88859811120685952352403462) (lf 663629) (lf 2072701) (lf 10200743953)) (node (lf 16040583343) (lf 66526963769417) (lf 141303956119745) (lf 128655075131446))) (node (node (lf 1712273) (lf 106115557187757) (lf 130857454854342) (lf 3490121)) (node (lf 12819095707) (lf 7121298999747529801888) (lf 69826438324271) (lf 13422862408)) (node (lf 89464347790445215167578120) (lf 14027448523) (lf 141304358887647) (lf 15033171985)) (node (lf 12416491669) (lf 1558297154291458122) (lf 3547567) (lf 109964048269376)))) (node (node (node (node (lf 1122439) (lf 15033172054) (lf 1122439) (lf 1122439)) (lf 66524279136297) (lf 69825498701915) (lf 3424537)) (node (lf 100066162565254) (lf 69823350956091) (lf 136905372803303) (lf 3539297)) (node (lf 7084274890716363292816) (lf 127007486189767) (lf 1974385) (lf 10201653272)) (node (lf 4094009387) (lf 132506252353743) (lf 70926889590897) (lf 10201284632))) (node (node (node (lf 1417361) (lf 131956428636256) (lf 1417361) (lf 1417361)) (lf 12953526425) (lf 106390194929471084095537232) (lf 3457321)) (node (lf 10404368998033204142098) (lf 140200686117051) (lf 7449960491) (lf 3252619)) (node (lf 1351843) (lf 8560262142083443753096) (lf 2039929) (lf 15435874311)) (node (lf 7449468967) (lf 12617996333166656798742) (lf 141304358969537) (lf 128654135607336))) (node (node (node (lf 1433759) (lf 138555109113976) (lf 1433759) (lf 1433759)) (lf 105015911211163) (lf 1900708) (lf 3408193)) (node (lf 2214846491) (lf 35738356162593) (lf 69826572574827) (lf 3506559)) (node (lf 127005875314855) (lf 14027432133) (lf 141304224522429) (lf 12214255633)) (node (lf 62126769446957) (lf 15101272265) (lf 9482770506747171569856) (lf 139650191573046))) (node (node (lf 1220629) (lf 12685107357) (lf 130857387475110) (lf 3342673)) (node (lf 14966841503) (lf 9445602264933327044768) (lf 140203907735787) (lf 15033171973)) (node (lf 101716705222823) (lf 13893198023) (lf 140754603065566) (lf 15704342545)) (node (lf 12617810068) (lf 53332555817037) (lf 3195149) (lf 126456722931776))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x274434985f90d02274c4c8875893a701cc038824707d2270a4e8c07300e210fc2208399021e1db43ac83e5048e270a4cdc7710d0a1da44b787890a96106c1fe899b0792153449d84ad0eb20f4c3b6499b93a215342a8893b095a12bc10a87590eda1d744c880270d16190c4cd49d187d20f843ac8779132b043c4c88937939e1102342c9cd12de1e2446d87850a961dc420d83fd0b7e26543b0890307920fa41f283e10eb21db43bc8991073224dc342499f8932117a4cac5bf00ea01cc162823705fd25be4e889c491f7089c4cf8759010a265246dc9d10f1a273446d85bb1381236e2a589d1139a1dc420d83fd11b61da44b78761138a1e24253807700ea15342a7853907920fa41f283e10472136c28087590eda1de43ae877d021e0c64246844111f611aa4b7c3fd0ee227344e8854b11b61da420d896f138a1e224b7c9b70a021df44b7875d096a15341e483e907ca0f843ac876d0ef20244087831908820f144e7c9390d2525be0a984a70a9a0f241f483e507c21d643b68779021e0c64246844111f611ba46dc78d00ee01d4039896f048227022a5c9d10f1a27042c489d10f1a273403b807500e6152c2a883e10ef216a42d2876912de1e122a5c58913a21e3403b8075139e0f842a587790b4a236a4e8c05700a6103421c49cf8b1215342c489030ed2169c2538784939b015c029843a9397269c23849c98daa271e36b86b4938b14f43c649c3810a02d24e0c53d0f1126fe26e846a937b16ac1cc83d7087d26ee0a184b89373021412849b780ee01d429b49b580ee01d429a49b3894e14ea2f8c6a50be21b6c2b649b1821e11024d7c75d135b054c23649ab873210fa4d4c6db0c9f1b1c32749a78db6269636386a49347137c262878093431a2434e8652933f01cc0388215044e26760598758920f241c362499b89021264253877d0f0a054c4ccc1e102f5265e11b8768932b01cc03880530e36027404f822f0169264e49c86c0932302441e0498f8bf21a041e042e98aa20ba402a8053050223ac16c496992d215b24c6c4db08d5262e26f856c928b16744a24989848a153a4c3c9330ef9258603a8071042a08844b0498582c611fa4c1c10f1259233614f88cc930316d42b146678b6a15822fbc5f70ccd25fe18c897d89de11aa4bdc4210ad925e611881f892ef01d4038815f030525d6277846c92e702444b8c299040925be17f857d0a6d25b62e3856092d716cc2b0496989b614d22f3c6d10bcd259e08685ff8bfe01424b2c92b0655253e277894e92c709140c5489d80ee01d42da889c8bfb17f401d4575883615d24b0c18902be1d8246dc53b0f0923062b188db051f0a3c460495f86be11724aec2330415256e4ad84110ac1256e2b085630826230233dc67b069125663c285990f21255e162858292ab0c7c23b46758d7619d24a9c299028e080a4a8c2af1219253e152856e929b091c2a7494b828e083a4a4c5f90d020ef24a3c4ff111525162108943854a15c24a0c421121a24fe45483bc927b1b1c342493b848e154249cc6d70d0124de483843e8cb307840be42b780a20adc30786b10cb124d62418933863211aa498c143118523c611e88f0925f09d40fc45ed80a217b4309492d8732110a495c6a10dae19ba494c4f90ad9249e11885529247248c3664925890214ea491c1790c8717dc321463d8d8e18f2490c88708dd247e25788be923b012448dc31108c5246616288ca922f0f9448ac4ad0aa5244e18c83bc9223057c23c490f859e098a486c4210ae1242e28a857e9213074c03249078be21a5a482c49f0a99240e1208550920312bc2a748ff90f218ea47ec6cb0c471a7431148fb91261a4a47cc4b30a991ab636d85f10c9e080a325c64b0dae19722f7c5f10d89130e2f786ad098523de25b88be86eb15c41ba856e91eb0a9410148e7846e175c47348bb917615c2479c28b04560bea478c1ed05fd23be0fa845e91db0a0413148eb84621542474c23111cf0f842a848e5828612c422f48ab8b9222aa31fc231041917ce2f9863e91c71034470c5b70ac109ee2e5827b0ac5237e125854e91bb14042c048db882a158246cc49908ed235e2eb854c91ab12642a948d38b7e22d2468c2bf10ed233e2ca88cd883e15c2465c22b041923261408562918f050c22f48c589b611e2461c4ab08bd23061468048917f09142a948bd8b2613942a2856f11771b0445cc6d70da918de35f8636916f08dc2a748b58482153a2b3c40d0acd22ce2e582370aa122c6187833e915f17d43204677893215322fac5f50ced22b61f2854c915710342b048a98d0a1b1c36d48a7848217542a748a589de15ba451c40d0b9a1582450c427063a0ef244fc31308d522762808538913708c410748998ba6153244bc5b9112b0a2c2b148938dae1a821b1c363009122462de83ef0aa1223e14380488cf70d742b0466b8cf61b3c335488d870e075c032488b8b7615fa444c4dd107505d60ba88878d421b5c31d48858a0e16d42bf4883840611b4440c65110ff1aec353487d81220812305c153040517fe30585e9807617a42ff487b89ba11b22f2c0010076179436785fc90f31b5c325487784ea098a43ac2af0add21ce00080510bce1b4430548718c160142437c15f08f521b6099846290d70c3c22e48698f96219e11287ae90cb219440f83d7101521961e683d1101d) (ReplayFast.packedGroup 6 0x27a0f9c07503e5048e039812282d7008c0b5416f804605ba0b4c02302d1283e2578552941b0f544c84a0b87120dec29c437d8a660df429d4a09828e0c4c23d4a07898a0d6c22e4a0581f2098a304c60900a1280e21a858486070cc41998303061528060e081bf040527fe1bf84c48c0b00ec34886048bcf179c00046d1837206dc101466d8da219b24fec3f10aa527ee277856c93f3065c13049f7896a153a4e3c1ed0a651a864e386a093eb12dc2a949f3828624ba186c30d08b927c60af820a93df0abc12b49ed90ea15bc4f1c29f0f9527860b18212913b02444f086c781220f4c1e146a5913a15ba20bc4710d4a1b1c36d856e814b029c052810f0f76009c4074413882e105402444118822104c02449bb8586026c10649b7842e26d614c8202936712d44c44909804624224d7c50905a21602367c1c90a6d18263678608935720d41f2880c93471a041de499b894e22d24cbc5bb0a991a1603b807106260c6434241f783ee11824b7c07700ea26ca4acc19709910bde1f282f69163142c2bf489f927a0ef230fc6c70c3d22764cd86dc8daf078417246d588b607f2339c6c70ce51b1627789ac8cab19a432a469b8286118a340c87f0d0d184e03b80710e36015c192833c8af70f2c4d544fd89b6268a20cc5ef0a890ba61ee854481bf152c03b83ad00e600f402080df0832115c3c682e9076315ec3c842e98eea1dc42a58077075a01cc01e804101be106422b878d0852162429e87890ba6175c4e987850ed21d64174876d05ef12b435c42e987a6278c3b082310aa612644f2877c81bf0eb43ba854b00ee01cc06f82e90f1213f42c482f70f0a26d43098497095212ac2da85cf09021de43be876d0eba1e443b483d7083e08942a286c10dae1a04489877085ef0ba43c489d905ee1db434d879105d21e241d6877507fa1de435c848109360ec43be469b89fa16241748789075a1dd42a5807700e601c44dd85b90ef21da418786b9066e120425883130eba08943b8841d079a0ef42afc9930a890bde174878909fa16241d687750a9601dc03983fd05ee26ec2dc87790ed20f5c44e42f785d21e2428f84fd0abe1dd41fe82f713b21de217bc7910f1210f41eb841f05ee178a27ec2e90f12037c1d687750a960ff44db878509fa1ae43b6848f0d361aee463875c8d7301dc03888b089fb120427e877d093612743b6875d0d3701dc03984570ef20f5c2d580750afe1e4420f89bd0d2e1a6c363869d0d8a1b7c2a28571042a089414b896e89fb01dc03984570ef215fc3c883b189ca16ac03b8071083e15b436d86d50d8e1b5c3528693137a1db4187889f066d0ba606f83ad0eea152c03b8073069e1e141748781076212042568499095e1db43be875d09ba26bc3bc839913da15442bf8785095a1db41cc84af0eba12643be84810f22256420f856d0db61b7436386bb0d4a1ae427e85270ec207844cb49ed8b1216cc2e587910ed2107c2b681e113d71b7429389e98d761ae24d7c5c908ad261e242893289fb120425789ae85d3015c02085f881bf0eb42a5805500ae037c27e878905d2146c24c83b187621172174c5b30ac60ba42c144fd81be1e1426d8775130e1df427e87910b260ff42068779083e15b436a86d70d2626f43b68925893621aa27ec4fd112e1da227ec3ad00e601dc2a589bb0ef213f406f87850b56261c3be877507fa0ec422e849b0eda227644e807300ee26ec3bc8771083a249447d8544937716dc22b498781be119c1d68987076214fc22e89bb08c5261e03b8071061e0cdc38d805706491a9e02b8041025a0d2426444fd879a1dc206fc4db075a1dd42a5807700e60ff435384bb09fe13f43c8877d069e1e24309877901be0f5c3b6867d895221aa309c5cd08ad0d3e03b80750b8e26ca06fc41f0e2e01d403880670b2a15b436d86d90daa1b1c36986d70d4a1b143468693087e11044c38545042a11b423583f707f2051c1b58307069e037c1a3867d0cb6184c02881510eba12ac0c449878902122422e8981861e1db2353c4db075a1dd403b807500e601c41fe86a7092e140422e853b0f2216242e385cf0b9a1e243b48779083e0c3c1dc856d0eda1b6c36a83d70d8e1b5c36286930882043c3ac80b5042a151424a82430eb91a9e1d6854b00ee01cc02a80570a3a16d422b877900ee01d42da853b094e1e24254876d07ae12ac3ae848113020a2c3b485af044a151436486bb0d4e261c3b849e7853e15ba4f2c4e5063224fc2b649e3812208644c882a513c3268410249df893a1172306c60d00a1261e26d8501130d277618c83c293b7125c22e49d98a7a10343c649d7847e1da2492c6c50d8e1a5c4de87850b6a24942bf49d1863227361de868713371aec353846a924b136c03b80750a021df418c83bd0d0e1aec353892508d5263e24a854485ef165403a80730b9e1e1424789bd0d2e1a6c363869d0d8a1b7c2a28571042a0a5c17b4907920e15124b0c22912c21d7244ec4810912123c3be889d0f0925be17f876891b71a7434d4685866e1db22fcc349098915ee2de89c08a970ff420d8771139a152c46d878512de1e2434287690bf21d844e98759133611242bd87790c7e0f3c4e88089131e1a4a4cdc5f90ec225bc3c483ad11d517e6342896f0f12236c3c2854b0ee2106c1fe899b08921de42fc83cf13ab274c3ac45f98ed2)) (q (ReplayFast.packedGroup 6 0x13d43044aaf89561192556c655040d224612688909557025c1e04aa990f2081a553c3190d8d2a9613a82608da31b442934aa3883a15ea065c2e501960b82550c5d712052a7e1278550953b078437c49bf863226fa54dc0b5016203bc0914a998b96225254bc5cb0ac12a561238a93810a07ea548c3c3151f1a042374a8d86321234013846f151724ac1984a8982a6024418c848d004e1b1c343868b0be6184432a817b01520b7c1044a8785220a4c02443638ac61584148829306c52a1613181ad04cd2a0e13786f095030784248852694ff09cc08482e681e703cc08f4a7d8ef2000c34e4a7b8462082a074c0e910e129e610281bd040d0c5618a83c294831754520488f8e8a223a53bc003004129d61ee83d3104d29ce0d7845e94e30c444ed4a6f80de01a4199876a885b10b42b64a6d874611622b3c5cd0acd29ae2eb80c494d302a4308868a94cf13344294a6586fe0c82531c9a5126529861c6845694bf01bc036852685630ac4276856e8a97297c03980770a96116252fc07300ee115a523c223148d06ee0dd81bf02f52976111810f05c905360a6846c81cb0a7c07245fb8bf6180252dc5f70d3d295652a832a94b30c541de41b9837205ea527ca4f01010fc61f88914872701bc1c94a57878a295649c866e89470fc425146af853e15c226cc6af09b1294e2018a52819b0f2c1cc857b019a110a529c0b707f12946013832e949f180c317425784ae293630a865e8eeb007400b87750e5d292e43f8470929f13b44a74a4985660ac4438438f871e0c5c1984a47853e227a1acc359074d227e13780e5821e0b8a05fc319113d01ee072807b017d291600186469487000c34844098c2a095a1cac4090729290625388b6947f13bc4254a3d87d21e72494c431127e24a2356c6ad0add28ee097819894670fc45194a3990120a643ef4a3780d201b40be4a3589ca1ffa519c4ad0a9928c60488792945f03cc17e4a2d804e0cca515c49708bd28a624c845c944f20ec272883e90db0c244364a2589ca21d2511c4990ffd28861cc83d9087d1dee3bd873f0bfd287e0a8814d10e528761ff8395872a10fa4afc95f074d286e0f082e082af05f40bd812702ad28660f086f28cf719ec2098560942f21441cc88128cf7158c0d684c709920e0c33d4a1592921b02509c8db087d1186184813308c128464e7857a93c722a42b649bb8bee1b824cdc4a708bd25ee126855491830abc1024387870e0c8237bc6f70eda23024adc87109a217a24a7c1db0a4d22f624f854e91130fa411d85508bcb02ec2f240c587d203123bac39906611d56037806b08851d463ba80030c551bc60f086f0818b09342a840bd81c201ec06280bc822304442f5862e8e9b208c28588208e931d243a6882d0852207a3a6c41f084220723a4c8451056107441c43979082100441a4393872e0e4c2ff4745810e0a240fd4741908a100441c416182c211fa39ec197098d1ce626687a68e6320f420088308e5b1cc43964735853e0abc3e547318ae21ca44f1472d8fc2250c3e44729855e15c2393c399004e0cc2391c0fd01391c7e4d082068e1f1c3c38f83d707ba1e8238fc80f07b61e6a387c8410f520f6440b47058e1e1c1238dc889107900be038802e8e331c543d782190f251c5611182170f291c4e3cf80910fa11c3e387881f07aa1e82387c3cd07b61e72385c69d079a1b8a384c62b08021a72382c841104e0f3c3d44701804a008c23f46fd87ca128e25185528df30a6410b82e08de7043c11182e68de30a6410b81530406192c17046ef862217e2376c5d112b51bae24188bc8dd317544cd46e78b1e25ea002c70b00091b8e37c871e8da71bcc38d46bf8dde1c62358c7130dc51a7638086d28d231c3c35f468d8e2a1ac2344c7090d3919a637b86908cb71bac34646578e0a1a22323c6ed0cd118ce378865a8c571bf432b40658dd2191a00fc6e70c650046008801e800f001c315402f802200ba015c011005500b6008802c805301a400b80288007000c03240058e92001238fc73500091c6e39680048e331c9c00246e38ea20012369c73d00091afe3a680048d631d54002469d8e8a0012348c73100091a3638f80048d131d0400246698e46001232dc7290009195e39c80048c8f1c6c00246338e32001202dc05b0009016602c8004804b009400240238046001200fc01f000918ae371800480bb017400240218042001201dc65b0075014634880508c071ac430145eb8d6217aa000c6bf000118a635f86328bf71afc2fd407d8da601f2312c6d30d191856369865681d719a407546118cd21892307c69d0d11070e32381c281d718ac07546078c5203aa03ec61500f9014630880508c07183c028403b8c0e00ea300c601007517ae301803a800317ac0004935861e119246fc597129d0c2e26e893483c712bc46f4135846a26ea08ac06d03c504460358110822701ac08a408180d6044a005c00b0101003600681348133006404c41578036055a007c00f06150e6e037839a80530024014439d80de0e72497c241125d27ce11e89f2864b00941924321804a0c82191c025064500be00f802e874f01dc1d343ab80ee0eaa1d4c077075107c603a81f083df01d40f7411f80e6047a015c01f005500b600f802c824301cc090488d804a223204ec021013905b6011816c82cf008c0b3409f8042) (q (ReplayFast.packedGroup 6 0xedc36a49638f1214f43c680df02912576013822302f923fe02b832100ca04ac23d46858d0a118a2fcc0570082142c2fc48fb8842262a47bc2cf041513ae1e58912884b10942758af2917709bc54e4071895e01d403888ba918b021412181fc9177050c4b1486f828e231217bc0530ef20bdc3b683d9015202443b846d78baa25ea35cc5bf01891ace15f858089f71acc27d4659858a257230cc20711fe05e2309c59d083e250a2f3c3e511ed177611c8a0e8a97298c36d43b187c6270a049c13f133d014e2a580530ba61e2404989c480e710a448940538bce0b742a580930f1a0ec42a580df012601dc039805300ae15ac2ee83e1087611422f3c0930f1a152c3b485d71381152e049878d0a960f844e045cf8476154a2e6c1dd14ed15ce24c854e89fb252433743ed825e099a192c23313e10ad609f81fe846b124c0dec02704461962049c771037a16242e487890b6e1734049805300aa015c3c884290ea1076e24e886e837b037c2b041a3854a21f2049c5d10ed21e44049829f0eca037c0a540938f2217443b4878500ea01c402a803f00ae068c3ac85710db626942f78093042a086c11287610eba050c0c5897703f2060c240877d0a360a040a38a3b12ea131c3c040938ee2024c1e483ed0a8a123c3b641a38ee217443b4809307aa22ec1138545091e0f7c3b6414b850215a20a4c28b0ad102660d182e0812b12144e84093864a1df404983d10b9e1db2049c3250efa2bdc309876d09fa02244b08481093a1d740a585450d96183c04989d914b1024e4b0848115ee13f404483250efa12743ae814b0a8a1b044ec896109022bdc27e8089064a1df424e875d0296151436485f3012a125c3c286130eda22e404986370ec2022438b86e5037a1d640458027000205240ab81e10ed21ae4465409395ee184c3b683250efa258424b8785086222e424084fd011212743ae814b0a8a1b242f980950ec21c5c0338093013206f43ac808f004e18340a4c1db029205ea0dec07300e208bc059409381121c5c039807100ce022c04987590c1a02cc27682350ae60a9c3b4409989fa0224192877d12c212743ae814b0e2e1b942f386190131052e039807111f5026657b86130eda0c943be8961092e1e1421888b9012a12743ae848109fa1c5c03385450d921b342f985f70132023c013860d09da076c2b981bd02f502663b0808900e601c43ac80990166039c07082350dae1da204ac3250efa258424b8785093a1d7424084fd0112184c3b68af70e2e01cc03880670dca024404b8095043e1d642a280b30d8222e443c89390296276452c8431056a21ca0a5c21f029623d44eb42b5856a13b42b94431927210c24b0c45f0d0b04fc03244fd81be13f434283c10c261db457b807700ea24f430786db0d96258424789690f092586192877d15ee01cc0388545042a25844e1875889fb0c943be8af700ae010424b878501be1a141e08349127a1b6c27e856c91f70854114899c8d730a5c2b8468580ee01cc20d842108a21de2309c3250efa173e24d86b8864b0c944ec85cf0d8223ec34286130ed91a1649c89128c27119c30984a9061e1e1434284e515d923ee2b5807700e6014c02b88fa8b9f15ac03b807300a6015c2e788fb879a1de421d80df08a1173e4ec832515ee01d403985450a7a08543c688fb0ed20a2c18085cf0f0a13944e6831913021a12192c46700ee01c402b848109120c943b649d988421de4039841b00ee27642284325864a0cf257bc5890b2a152c3bc4af585722bd4068887695eb08ac0fd4af38b2615b255fc20f157e0832578c2990df22936526825495df07e413ec27d04fe0122359c5ed0d6522fe25288be95db224c2354aeb848a091c01549d187a62742208c56108220a0c2b14ae98592160a573c517058e1602572c76100061afa571cae1100e165c4314ae18b16168c40449b5900e1fcc4da87dc8cb71d64001865a95bf082c10780fb81f6027256eca87040608140a980910f452a1e305882094ef077c2ff436380aa014c02b83bd083a1d42009c01306c5223e009888e923b004c54348ed802629da43ac013123919ee009867a80b7004c02d405980260162010c01300410176009805c8047004c011402580260092380c0130e01104e00984128823004c208428f80260a3a024c01300911a76214856c8d230d6c1a445b98b720a2c2b483b303f506660d581988b7322542e8869d0b721a342e586910b120db4002828b042a08f411f822b05da191c32d86bf09220f6c2a286c1117221d43198569002623b402c80d490eb004c0118025055e21d437584db08fe195a56dc28b01b6159206ac0d501810db62e7889481d30db40744ad98a1611fa376c0130dd90dce1e1837307812b5e25983eb0a992b56285858095a716d42c04ad181ea0272567c319159b10741de4acb811e2b2a075c0b9053a03aa565c42b0781252e044894a959310a41e04ac7873e14c2562c4290ae12b0e20e83c0958316fc2a745298b0e14a42c146818d020f0a55fc1d302d12af618c8a90897f12fc12a4abb8b860b142c04ab9845a07f20dbc1bd036e0b8200ac8790c15004e00a801308c524162e38904882f0c640a984e5082d2ade0f08ab58732149a057c089015d17ee2d98562805317ec014443188620c5c1de40af820202ba559c4df0add2ac6252855289eb) (ReplayFast.packedGroup 6 0x2172287c50f0a1a1c5a47ec5010b861612371c0030dc511462d7807482cb059402b8515140507ce1448120831306240c381af03e50ea6288858681bb0a5402280d901ba0ea422840a78452009c2a288fd014d248e1148027124615124dfc1af03e126e61bc832092eb0514231496d859e161a27ac4f709e924161648580850f0a241438048911f12dc1f282390aa51e163c2879904361e523c2c22704421f2a079c45901e6113a2f8c3e50966265a20ac5630ac2105448e419d835a0672101c2d50ed904de2d8813681cb0a4c41386e30ad6039414b829f055e1fe43e788e7046e082c3a48147025e04ac0b1882104060eb441184c709b615263c2856c875b13bc2f889748407120422f40e581ca15bc14988270dc604fc22f84a709322094272882081cb0394414888f0ff21b842fb86d90c2a1b6c327826f0526209c3718255031a04fc231845f02620ed425381fd104a085410140e5911e1fe42b58293104e03941e483ad07c20f9451e881f0e92202c08785710dbe236c221839912da2092072c549111e1fe42b58293104e15442e487490ae21b842fb8293104e1b8c40e80e50f3a02142b2c13f03f903962a885c9103e171c41280a101ca1f3c56f81590f6e04de0f08a5c81cb08642b280e50f6e09a409b81f88a93223c3fc8293104e207410a8247046209143ce87cf0f6e15242b288ab103d159630986db0dc2193c2fb8a8714ba24140f088248a9308541498827103a0eb41f085490aca207c13480e51376184a447c293104e1b8c120888f027e07e2447c293104e0904447438788f20e1c23d488f911e1b8c188813f08c50a4e149853d1051267e1da81fe8407051c170820303c21f3c0ac87b6933b145c2c043b382c6056425c42938dc604fc142c28505220a4c43a428583fe0ecc2b44279899a208a13bc27904ee0122038c49b00e10a0e142828300910d0e1a185fe834f07e44dc81fe8133069c04c4981842a07f201ec03d15d525ee01e8aee882300f42084013807a004a447c03d111d247601e891c90eb00f443a467b807a19ea001c03d0005104e01e84128ddb00f4376428f807a0a3a015c03d005500b601e802c911b00f44464049807a012206ac26504c203dc06a4977863e11f24b7c0d91525259e11383d50a8925961e889dc92c700f452149618b021a9c10949598fa6054c41d46a589ca1214352436188a6115c1b083a884fb00f413e495581ba0a52484c03d148923fe0a181fc91f7133442348ed91da167c2d0883e91db21042d288589177167c2d18802913f03fc502479183aa059a3c6ca5507851e2601e840b081e01223c2c9a708d91e06571885e8efb1f842cb87f08ef71aa430783cb0842244a3bcc153091a11ba3b8c37f06911db628b85868ed3125c23c4765893611e21bbc4350a0e15fa0f2c1e50a6d0d661bb83588ec30ea4227475d820e0e4a3acc0911521133e10c8299099d1c5e01e88ec8e07073c26346ef85aa1b52372c5110afd1b5628985808da7075c28c46bb807a000c35846a783aa015e01e80568ccf0f4c33341a38432068a342c59911f5199e10b8a888caf006c50f409589ba02522fcc3d31519178e2ce8a4681cb167407244cf8b52227a1c7c7030ef50d8e2d388ba869f16b4540432b87960e3a185c485137d03a603780e885ef073451d4199825a066206fc847099a212203bc03d0006195a03ac03d00061b4a038c95500cf00f4001870080cb00f448440578006008a02ac23b07e1014e11582c5041501061578202807f08c448a403d807a1db41878684807b014c3bc807700ea1b543b4803d007e1e3402a8789094e25bc22f85350b7604cc26d879100ae019c3b0807104621d742a983c90082043c111802701be1b6c03240df8c3e18f4054894b02f1010602a804080cf1b543b480550f1201c43ae821700ce1b6c30f80530ef2274c3ac810f004e0bda033c03f0f1a01543c4803d12de16ec3c8807500ee129c29a84db00a61de4032c6e70ee1015e02a878900e21d74246877d00aa1e2401e84a708be0c9c47f4055938a00fe01e803f0f22037c333403f80a61de436a8769007a0d3c3c485af00aa00fc36088b901be15a41408765053e24343b84055807a0d3c3c48481092a1aea01fc0530ef21b543b485af07ae00f42a2822512621d7201ec03d0daa0c9c029803f01be15842f18055093223fc22f4055807a1e4402987790f0a0e6434283090efa1214272877107960c641958aed0cdd01064ea8788807f1e143c684cd0f021b54029803d0bc21a1402a80570dde146c29e8789075e19da01ec3630f12258403387810daa1a1401f803d00ae01041a4806512b20a54185436380ce1e042fc877d00a61de43c283990d0a0c241eb848f0ee20c64195866f12720d8a185c3b50d4e07fa033c785099a1e3403380df0ad1019e3c284cd0f1a25843c4848f099e1344029877907ae1b543b4839904d20c2c3be80670eba138624e88c680cf014c3bc85b10e2e019c37281e1044a151436486cd13d217dc54082e709c6138408389668617014c3bc83d707321a141848771091e0c2a4b0c0df12d50c2e185831912c91b564b1807700ea1b5425385d50a751b564b180df0f0a1b543c084cd152e1e3236ac6850daa015c02a89610a36015c377496192c612644b04969893222d236ac9630d0a16fc12089030a9e)))) (q (q (ReplayFast.packedGroup 6 0x2a02014c06b0051029e1ee80a69247125449149d581fe275242bc51f10ad2ba613f8af485e708ac1794941879625024ddc01116d924a62c789ba863b0c74494411580da0452014c0090051029e24a80a692470f7449149d580be275256dc04716a12b3e21b8ae890af119c42b473587962b3a178c2f115b5094e129873496f3170c5bc4b1b8a7e2c6a438c06b00da0b9a273c4e710e12cd659a87d4974f14ec1be83a6974b1fe42ce881e85e7050c59d82f303152e8e5d1848d090a1f025d1c815090e1ed25d0c7dd136e1f12577caef107d2e7e2eb88b4973b050c59d4b9b827e117a5c9c821104a1edc2438b928b9f0fbc2e741af835e14ea592cb25033213225ccc24707e1192e3258972972f08c42a74973843225ca5cac15315211ad657686b50a4d2e4e5ac8881150d1af635e83309723216c27288628a37018428d4b6d804a01745b6485789be137442b4b8f80060012545ca8b08d52e362668812836306bc0d881fe971704cc03f81fc955b1aac10e809115592e2632589b692830c644a044ef905613bc4114b778fe620643e2880716ee1f725c3c2c70592258a5c2c8030fb226dc3e04b83907a043c3d24ab982862ae25c0c82109ba209216cc06105b12dfe16a858696df018402f851895d3171457441d78b06075c5b74b7d858e0b2435d4b7b88de1aa4307891296e72dcc4254b798a120b1c2c24b7786322cba5bac19908c52dce4db87da96e30b542c04b6f85ae1aea0d1c6db0c9e068a0c1c1b30362060a5b6c3ab066d2dae0cb81309683216c4038b410fe5035e06b80d903f528be07f8a2e96d3063412c424384861ea2124c249023a0c0227cc4f9063a11aa5b3c06b00da0b922f6c08911950f6e06f884c873b1eac1ed8b5c86ab17b433f8354837305440dc4355865e0cc41aa839c96cb04242ff4b6389be15ba5a7cb4f10c12d8640c831910512d7e28385368a97152c2b64b5380061b8c1e8866885770aec5a94b5d8a8a14f43e282290f5519262a586e6822b1824324811496b71eec41e86c50fa51cd639a8a3896b31edc41089ad0f9d2d4658581ab16a12c7e58f87f296af129c5334b55835a13220f2c50903c92c06580880096a7079c17e4b0d961a218c42285a910112d2e2b684ef16951fb63f6856c96a309f41304b4f8fb60a94402486990d2086c10f87b2969b0dec1c48536969720044a187d696931dec4994b478b7626ba428c5090b8621425a2c7ff054a1f525a1c27514092bfe52a8afe968313944f34b2f936e2cbc32849b782a626da51ac6af146a15b258dcb1b14ea0f5440547ed8ae21fb42778b3e8833106436d46bd8bea1af251cca390fe92cfe3f5829f0ffd2cf622582fc946b28d44014b3b845a07e259cc311050d2cde41d8933101d2cd641089910f452cce40a87a70fb229b43634b3189fe1612597c87f0ef12cb618c877896571f943e787f905322a1a594c7cd12261f523aac7550eed1c063f887c3109621644028a830fb5058603381610e012c9e11e81fc964b13140e884c88a37017c28d4141828207e2591c7e1054a1f22590c829109a244c40c4b1f85321f72391c213041608bc3914b1d904620f43f6890c96371e741e8879a96331fcc15787dc962f1fcc14f88068fdb1fb414f880090a3079c29b44df90a2139426f884690a3212427788508b5f2c5c421885f0b5e201a58bcb17100a16a44204b178b42168c3fe4b158b7e240a57dcafb162a20fc2cd87fc962b16642ce880295f7211442e85b11011164e2cb85931005297652e8afa9627075c2bf4b11962222ee45d88590b4e2012588c80710be16b442d4b0f845e07f2367c1d70d9d2c3658688430b3a201a586c5910b1e1ff21e6c843079a20a2585c27d03fd22964d388a4961321543ee884d0d8a1f12582cb0510bd27064e0886310be164c42d4b078fd613943f74a878f9e2a1c3db4a89850e07fa52eca5d1512169c4044b05899a2162581c801099a200a580c7f90fee1ffc185880285b3018c16c45f982a617e24ddc9bb0d5d295652a88030b5220fa4e0c9c110c2163442c4aff90b6201c2d8884294cf299c431885b0b32210a57ec045008e0a5257dc86310b6166c40349c18b1627024ddc9bb0bc52a262c68a5c950315c42b78a8109ca2a22381c1d70e052be62ec853682772bac043813b00912bde4328817104e0f2c4204a978b2a218454b8862875b218c42a83ad1099247648e856895df133441e4aeb850e2b8e11581f8952f168442242ed85da0bac29b45958b2a2a5c42f45958b1616544214a05847e2a4a3c0ca050f0128fe51f885295c3218429e8862952f163c4204a8d90c620a42108842951320ec2108820950321744128421107d1a1642787ff107620843de88470f461a144dd813694ef13bc4e647398e721e92536c84906322052533ca6710ba163c41f4a678b1a16944224a5d90ba16444014a5994ce216252ac5a70b4a1ff2523c8ed10b6217c2d58842948b14f435d4a4382a213cc2364a3b80061a3250fc5d914d906a629b8531038a06a425581ee940b2b84402859110c1280e20e83cd0779277e2858586821b0c244ef4029821a043c014475d8eba0b924eec49d08f1179605b85e493b316b41128a1a83a7074c0b349d78b6a10524eac0f904ce227c0d6819a93a71eac42d872710852716266884c92ef14544bb49c18b3e) (q (ReplayFast.packedGroup 6 0xce637180030116001418d8077090a0ce451d84e516910ce6001808b000a0c6c03b8399087a1b8c00f8751083a1cd449e8697087e0ff4384896b0d610cde2dc86b08637000c0128be484230b14108428391361afa045c003011619a42598011004a0f94141408b80060c6c32d808b141e191a045c0030dc6009432c807706322eb4572808b1476007c3bc86a90c1e01cc315431b8006009432c80770dc62eb45728bd5096a022c51d86e900ea2eb457281a314fa0c362e983e1048a1552045c0030b76022c20a86b081171d4400186e30dd201d45d68ae5003e129c4cb83e107d229f4384865b0b5210744ca402188ca153c0fa8562803f1b8c0108669003e0f4c32d83c90006004438b868c803f008433486e307a6196c123801e8043007c1e48003004a0044010808b0a8e0a0e187833a811722b400f4021922e007e4b18b53000614f43588007861e009402c805d00b6004400383df081a1d4419d83370dc6120424d84a9096212b41c688e10dda01dc002890912c628ec03a859303c210a427289eb15e5001e33e805d00b2016c187800514fa00844ba8007008a011c186892508c6120425884ad00ee24244b185b9029616ac38580750c6608942a286c110f226dc2b486bf03ea2afa003c97500ba016402d830f0dc6001453e8025003e004400383ab13760ce41e483e507ce120424d84b112c6196c03b89090b5608a43a883490a8a1b24360887f1272280c56188a10636022c047865710f61a242318283164925d618789750825305629e8962928720a45868942981314cc60485309783072c5e04bab852e2eaa3c8c8d90f2211ea609c02b067d30461dc81fe88af113c22b80db023d2d565aa8048981f10743e84a1394261b7a5fdcbfb0e4d2ad60f084850732009c08784450d2e1a6431e867313d2266419884691569303627284850c91302e21489e498130e9c02381ee9647218c20f88368ee31dc4262494392861eaa546c7fd0fa61e844b987e89287201c4a187dc8e831d044314945903e20a4200881c9287218c54689428347068c4a249438346250a51cc7ab0f8a210c40387dd106e2064414810f17fe009c0488a6893630c844dc89b084a728e41298b22980f1f842c887f28e271c4c40e4c058fa20a943fd4023804604fc51549b18a0614c224fc79d103e26c43fc4023893e008a601c06303dd19665f4850317c905760ae865893db27b4591856e828305040244c01848a15425ffc091079e2b0a5fec93d154d2fee33789390e692fe60a2804897ef04ac1c34bf58626236247cc5d511f1042e201810a882317242084bf3894a153a5b2c2e105c607645b2488d81fa10e20edc91103b60b0c446468d810a02c2049c0930d192fc6507802f12df021c12383e912de02d2009c5c7002505d610b815302ea26b2071c43d10721d24200899481c3038c070820496ff08643d449df8a262dfa033c9df05aa019a5f7c2cf0b051a260018688949f07840a78a4f05c9145e28b857e97db14245b8445192c6114453e4beb894a2622350c6a113592fa624b84769663170c5984be7825e059a033c9df0a160b5c0334be1890611b23aec0cb0eb9066e0d5819a93bb057c4ee4aab81362f82433c10f0f35108e2118aaa8437086c4334be589322e82121c7f1048620124bbc15f12ed2f8e29e88290f5628343ee41c588be14d40e2819897c308bc10642438fb62dcc4b982430f852cb6423882310262cb43df413d827a117a014c0290661192e14c864b026d22f62dd88bc97bb216c5ee880297bf1404445418982be0622507c3e9141d2f763d387d9107e20943f78bdb8c96133a5ecc9cf08851ad618c83990d692f5e55687968d431a8455b4bd5955a24225e9c7ff0f321fe43fb87b3155a1f2a5e8c83b0b521ffa5bbcb77109912de1f284b70a992f3e55687aa915b12b44564727879e121c3934bcd89b624ca5e5c2c5046e0832556c3190ef2054c55644a3848e128a5e4c5d5116d2f1e0f78534978b201c15287dc97870e141c48476950b2a1413341cb8396071c23c437f87060dfc4c240659742019444684789783141429940238046009423d430d861a01225d0c47b0d4e11da568c38306fe11da4fbc15309ca1ab23bfcad104cd1d0e0e385328ccf20a442688190f561f1433387dc8583079c29940d983ce0b0406c47078e0e1d0c3bf85fe9353092c2ea89f68e5b26a43964b5b8fe62e84403453b8a7614c40e581ee969720ec3dd848d16b52d16253855286bf2d2c5a28570867b0cf419d835f0755061e2578245030d25f64be8800941f093c50740298052110a5decbbd11352efe3f18ab70f612ef6032863e9777015c0c44ba3974621243de849310212e0e1228900942f08e4480497d907a2e0c50b8442914b22944be42838ad20d9414140d985fe0be406c8120977316ec4d94bb7827e2daa5dac14508bd0e861d083389767091c4bdc27d12f607ec0a2808300912ad62428ab4950b2a140cd45cd873217342934bb1863611aa393c3190e4d042e085844093fb12cc4fe491587d624520c5c4af118d061e0a18b9b0316061c0e3816e93df01ec4f74baf932226844b94bad8e2e015c44d4ba585aa2e925bbcb7710512eae0a38a7a9753208c37186d5858e1b525d2c5bb0a121602334c0030cd12db6127890096a32e944154af58f4216a43cc4a818ad6) (ReplayFast.packedGroup 6 0x26543e749a18fd21f4c3fe87a1175e207a4cac82910421f943db8a830ff11afe40a880f10161e6c3fb86bf0f99261e2de83a905a60b4419c4131827e04c21d4c5bd0b061604289864685f70b641d441c98602072417d477b89ca210c41488190ef6261a4c8cb9b00b5071e10581c70e2d25fe20e8832839307244df4977883a22da4bac5b3119100165cc800512d7283c4b1c02f0c56091c1f489c301de027a002c95d027e00124aec085161d1a9e47b82cf0b7a160c2c08437086a1a9a07fc4991299019607f806492af021454d40e387ca038a49fc7d3181e1f3a29cc3e9049e2ac20bfc47902fe14e249acab3163924b611c8ab08a2f160c485851712430b4c00149098886273c4c848f394661e7a350c5b10d412386266883086c3129c4cb40db81b603c41b040db86c2036c08f4345883e27ea1a1c345068522de18c8b7a91531ed43db89130f792286030805f0a3922463fd829f0fcd22063df87b512fe1eda43dc58101fe15fa433c00308721424445479185920bf224fcb51093d1d8607f85808e8707543a140db86c2011406d876081b3017c06c420d841a23cc07785ac8897112c428475197da1c5e4ab8acf0e2d1c7e20e86be8e2f10d4001470b94261aba384c091043a26444d088c08ca7124c32946e590ce1fda371cb2515a21a4235fc5b113291a0607f84388b8f0c64340402181221c7c5ff40138b8e129c00980208d7707840ba46b188322b12323c4350c8d1a362498ab68d1316cc334c5830b022dbc1c4c3890871196e2538b968cb30ff44b541f185f60c040e481f08caf10745d74653956e27244f34647886e000a259c933134e1a72071c5530aa212cc2f040798b520f3c071400b815202ac03c800a8c6722044d6462b87d2091c346402583c2124c01245f994221cd22dcc4e50d3916de4e78912800f16c41cc80068b5b035c0904265832e0992080c2c9058e04021bbc5c106ed165e58d88270f520f4c40b423d847a1ea402d8a75027e205c24d8934847b08f424d8b1a8943117c22e81450622012211ec05b163604fc49a41418b9622d202dc05900b5017611e8745050e050202dc05d00b6000a15ec4a1138d09de13b82bd05f9141628285030005164e21488368ad31fac3ff87d512e61e8a2afc5bf116d12c62e28ae688cb04ac0b3444d958a22a45644445885224fc562441785aa0b5c4bb8002867f15b40e08570867712bc5604339800610d43724337885229da140c4930be619d44cc8a09065d07de2568917061e22b401e833f089a07dc1dd42118b7a15320d5c2d70005058616c85810712160a06ac23103f5022e3d287d700ef0f3c4ca40758296232414080d5082606ac0fc8c110a8e1192012c95d003f21b45164007821e0f6422240038006009400889630676242419b8077003e28ec1088339000a022c0b08ba109b6126c334831b0d62040403a85ad000e1b244f48ab711c629f219cc01f1476000c012833700ee015e2808be8803f00444b1801f0b2e105a00fc01112c6291420b833700ee000c012801f09b6058200fc01112c60cec4848225000e1b0445c87170006015c19c4007867624240088963003e000c4c780070cd10ce62b78297054a084c35f433780061c5c02b84b10d7e0cdc001801112c60cec484810100ea0894245801f067228ec2cb85450d8222e43718ac50c55148e0138354896300444b1833b1212040403a82250916007c19c8a3b0b2e1514360887902a623d2108c33b121200444b187170006015c112821100e90ce6008896306722912228c1530d9221fc245846c86730ce419d89090022258c245801f020201d411285450d8224e400180070cd21d4420a85b714fa1cd43714417820201d2108c215043e084435f43ab8912157c4b2433982020ce219dc00302860c6c14286b0867301d400889630006168c22885ad0d62228c5c74337852e084a18dc01118290a0e2d5892c820300444b180030a7a0cda045c01112c6000c01280570902120c23d80768023000c04580050022040419c8a3a82030a0c18d807700221624001808b000a2624080848712110a0e24081018022000c0458005050601d42d885a7020229f2141c717177a2b94371831b00ee00442c480030116001400f8b150b721aec2d28a7d11220fac32d866901220a0c18c89090786054c2fc86870a46292a19cc5990b36163453e83ab00e9040645586b08023040451d833b00ea1c5c5de8ae5054a000c0458005004a00444848217082e1e4419c44178e2e2ef4572833b00ea0044484810114760a943718003011600142408499095a01dc20b866880230cec0458003002209142578bba867327dc03b4101867229f408083eb0cd20fbc32d80030dc616f40128717177a2b941418909155a2f9403b42838e2e2ef4001801117d6061a080c33914fa16f400181011802191a080c0030e2e015c080828287cf24844cc41018dc60ce453e85bd0202024449d865a87bf268c2384101863601dc0a9833b00ea085c001808b000a121c37181e1067229f42de801f07be183c1e0841b040e194432789e90cc2160c2bf829709b60b94293810114c10f7e0a982170ca6081a1d5c6ed0d610cee19d8339154229f219ecac90852278a19dc33907c229f219cc3390cd210f40458003004a00441d5833b06790eae19c84ad0cd10cee19c83e50cd1))) (q (ReplayFast.packedGroup 6 0x72610681c9058616b2335c4990cd51cc61f08aa08e371fec20088068d4f091c1f4896f12ad19ae25684df0bba19ac35384af0fd2036c3cb871b11f600bc26e87bf10021cc442387a507d2091c5f88956908f0f6445d47e990ae213a3cbc4ad0cd6177447d84af09ba20c442b80db0e3613743df86a70d721e945fd88228d4f204426e88128cd7137c353885d09b619ac25685dd09be217406d8aff09be217406d883f10661004002881507b21e5c42446a78d4e1f623cbc803021e1c0e48488248d4f12b435384af0f811a9e4248815000a2ab4412466b858a16fc2c045dd909a216c26e885489eb2e4442643478cd60d1a0e4c28b039207e222bc457162110b6154860909ea10b22dec53d0aa30a1440344e9883a1fea22bc55714ba036c52a43a9884e10ac306429188260a441d44411814e252c49143a9882605140ff8413028a0ee423143398c8e1e5a16cc3990e150b464cc8aa90c750846470883281a3034434040db8b7a177406d41d190462e045c940db87c22a841f08211095a16f43e481d1130e0ea419c82d90e06191c06d41d18b7a0f8433b81d1108e0f842de86770f92212445589c483a30f8410884af095a12042de86770f92074440187f70ff22c0440087990f66137418c86a9004e0f4c4e6860f1516106c363838d0f96115c02f8b6f05ae1d0a0e8c3e1042212bc3e481d10f821efc26686a683a30f843e481d11046209426688ab105107461f08211095a1f2427481d1102a1334455881883a313a41f08211095e12b424085bd0cee1f242a8805503a20b4420884db0cce24cc26686a90c1e1faa2a8c31909d20f8410884af095a16f433b87c9165e154447588e30ccd154626688eb0fb113a61f08211095a16f42a888130f4a2ab411887d689cf13a427346a791561f12168c5810afe0b4432344358afe2dc432341d18b7a0b3c3538bef0b0208ec21b8647086a07443f447f58a020c8446c47ef8446286a3f5cb3310491fa63bf89608fcf129448847e593921a723f1c14701122a423f0c5070f2f24842c145558ba60f842aa41bf88de06fc2354791845e2a4a1bec39f06f917b62e089af0c8e15fa28ec2970bda2b22282c02702ad0df62e18b5e863714cc1be851c858317642828ac70a0a0b0418d477d810a0fa4444896f0ba62a6a3a1c6470b091ace2e185010d651b5e28084971456170c3b4874308c91a0607a80c08c57045c3c842a9885e0aa42b844a387021a0217ac00705021a620d9c5390946258a02ac055024712644c840b18546040c172409b84621bf429c83e9111202144ae8a95005e02c40d9896f1386026c02482f50246172457e40fb84622ad410580fb113511861f081f68503088c01385f30502118411a45dd87de24ea02ac7eb0bba1ec43be805511ce08dc52087e9122e1fbc36b879712021f8a02ac0550fc216f43fa858907c21f243f785dd0fd607dc3f1802f0fce1f9418c84290b72282436d8797127a18ac04483c686730ce41d447e180aa23a43be47c9894e226202ac7e10efa01542538af3124d01563f787e90f9217743f188f10efa1ec43f580550fea1f941e583190fce2fec5668797127a222434b85b3154610043f947c98efa0f9401f477d8bba1fac4f387b10efa1f22480c7e517f61f9a3bec7e50fc6258c5eb45dd848a17743f589170fc624042c487e50efa16ec2ea85d30fea094c4a087e88efb1f944808589122e1f8c3f585dd0f921fbc3be87e90b7a175c50787f50f2e13944f68bfd0db51df621e87ef1202162448b87e30bba0f2c3be833b0b661f9c5078a3a8efb1fbc3be87ea8bbb12bc2ee8af3875e1172572c401121124de4e787349213107449b873491e316a42d88ae50fe51b5e47884a707d21b5a478c7ef049a1fac35c89170efb1fd42cc87e30fca0f2c60587e689670fa42a94233890a12ca02ac7e70fd61fbc3d8848703c213943be82dd04661b744f4852712120e34256805507ca0c3c6094233883e27da0f9c4a90a6103be0f685c3058a246411988f101de07ca119c2c504660be2142c28509db04fc02d432589da0a9c2b741db893a076c1924ae78c8e160a3bec2dd180e1df42cd8ae580261fba55bc5b30b012ad60b1805a9563210c1cc885a949f085c5274a7d84462d922e6c5b10b991d762d8875c94731c6451c45a785ba169a3bdc77b10c524262d88bbe8e170f3c484459d8b3a1c2a344c0130d1122ee2d88a7c8e0322ec3804079834601e21d5c3d1075529d653a8a46948b291452348cd8b3a2332141c3d705051a362d8868c9507142c26241bd90b606f43e24a7d84462ad20dec1bd103129de3d587c5014e20624efc06300be10e44ef4a618b8a298253ac589138229863778716949720dc421841d105129162c481e315fd28ee20e89bb127a1a5c51a871f103128d620e83991546110c20089be942720cc41c882f101a303440e4a1190b6218c426883710321eac4148a0987a6302a4fbc56d146a2c1a002c0050f4d27ae3dc89f7105d279e256886a93971a7418c89ca93c72f1443146d59042121c3db40118b7e1b542bf85830a220b2400849bf9086201c08787aa8ccf199c403471f901e20343cd87cd0fee10041e7871e93772cd459483c1122602443cd43398dde0b5c19c45a7904a169c4ca49a38e32193c49e8b2b122615a238cc7190f321ecc10e87ca932b) (q (ReplayFast.packedGroup 6 0x5c2ff40318ee6052c051878b0ede0d6c025804d0066013c01880350a1e0e3c17a878700d21d6c035806f00da1ddc145870b08020f3c3af8909111e1daa036c2f50f0e036c3c782cd00d21d6c036830d0f0501b617a878701b61e3c034875b048a01b2166c2f50f0e01a43ad8481096a0fba0a5c14b0ead01b6025804d0066013c01880350a1e0e3c17a878700da121416643ef80da1e0a166c9170ed5028e3b9876f06b6012c0268033009e00c401a850f071e0bd43c380690eb6028c3ab83ef0f1e036c2d98777096e0f3c3b5893705990fbe051875705ea1e1c00987830ede0d6c025804d0066013c01880350a1e0e3c034875b1412179c3b540a385ea1e1c009878300d21d6c12783e901461e3c03684810aa5028e17a878707d201a43ad85b3153d01b63b7835b00960134019804f006200d4287838f00da01bc051435b85ea1e1c1f7878b00261e0c1ad8a990ecd0fbe17a878700d21d6c1f787bf0ece1e0c12584b50aaa1ddc2c78ac10f1d155617a878700d21d6c1f787670f7e1e0c25a824b0aa9143e03484e10eb50a3e147856689c7102c50f410186ee040219cc5c10bda26bc2838338859b1ddc20e8754851710743b9414b80d21d6c09cc139118901a603482f50f0d04d61458ae280d301a40a5877680d31dcc21e89e70ed6012c0268033009e00c401a8135071e01a43c580130f0605c423982cd0ead11ce01783e90d4e22cc4b142cd97f61dba0b9c3e511d5052e03488ab0f1501a64f3876f00d21e0c3df804b009a00cc0278031006a04d41c7848700d61dac0b9877702962b943b9417380960134019804f006200d41c7806d00de036c3c784e5059a1dca0a5c50f0ed5028e27282cc80d301a4374876680d305c416e8069042a088c10b87570ebe27f4017877c80d30fbc09a817100d221c45b3826904de0a5c3b180a30ebe0a943c780db0b76160c2c0889f0711028e4bc8a7b025605a403181cd059501a6025804d0066013c0188035026a0e3c03680690cc218f40518481091a1dac1f2845f124e04cc3af815302e5028e31e861f00960134019804f006200d409a838f00da01a40358a3702f604cc0a381530ebe08c444d81fd011201fc0518894826b052c099813500da01a403789250ed60bd43c3849908e61e0c106849309c628dc0bb8215028e15cc2a9847b0b120f2418986bd14bd138e24c806d00de190431e85f50d6e149c2c4867708ba0f242d1447388e60bd629e82f487df16a42c884e286b7166c2d884e2829704d40a582f5850a1e2a0a5c033009e00d4026803100961c1c2668a2b0f0504d609a814b0f160d6c17a859f07de09044698b9f0aa60f242d086970ce6279c51485a3861229ba2d0c3c90eee1e3c3aa84210edd167e2d0859f0f0d16860a5888885eb052c3c582f507df14f43c342f587de052c3c5813500461e0c3bb876702e224943b5802f0a1e1a9c3ab82f508021dca2cfc0230f06124c492876a87df1d9c09a80230f060fbc2cf849308c21daa1f7c2150446154c1f787568b3f008c3c18767026a052c1ad878b0b3e21c45b3826904de0a5c3b1858b93f2016a1adc78b06b61d9c22b85a308e7008c3c3435b8b1222d43c385a10b1611ca0a5c13506b60a440a5435b88be2ed422e8b2506b6104c48e46e388ba117c03a86e28b3f04d403680690cc2198c31e89e902f621bc52f450f8eee0f2c3b744738f1e21743bb413589321e1c24d876b092e120409a888d08e504d624c8787045204d43ab44738f061e1c034806f0b3e1b242f98675146e21b4199413588e612643c38215044a087c3b3875f026a2ad423f850f041d11ce239849b10e5225604287568b3f263c2c4859f0cf61e2a446c3d10525222629e878a90e727fc19041398272016a049c18b012521762e2850b109d215e2e0850915cd1c363a5870d10e5213e2c0857f058e191a422c4ff098d20e625589c690572b5400880659786019240dc8250b4a207a404c5811796144444647e59076169442447bf8b4a1634271c78f01b61dda0eec6cd0bee17bc0ee81b70536138c0c781c2824f049c00647ad854a2b121f5c3eb11ad1e5e0cc80630d2115ee24386db134a290c4ad409393ce1efc3e3857b0fca1eb440d8845012620ac427848d0f2e290442e8bfb10711f962bd87ad0f7e211440d882b07962024087828510c62c34049884f15ca20e22bdc57b12c51d063f28afa8b6f215c586457b805e1efc353823b093222242ea885d07d222cc2c487bf108a206c41583cb109e1d243a085b70af5215e0098afa8fd3043c11180a88fcb225453347bf8f7e21743e4c3e10f911efe02d87bf027e117c2318547076a15923dfc3e111d6279c40d83e10cee213c3e384930f2e258c3d6479790560f4c41587df01220c645ca43838b9219ea13bc11704ed03de07b80c086031cf402d42f9898e13241c18348859b1f9429342cb84c20b34165800285e3174c56b4121915a245c12085e081e3172c120828b05f20c0407882f10241105e20b823913e10b6642188190fba292c3d589bf05b116b61e58a3488f3124c23b84790626051c2d6423b847612ca335c24d096516b619888af133101de20e8076897f185425f420d841a264226fc42907a61c22085c10b00150b0e5348ac8841b083424c84de841b083433580eb8b661052047c08f01d5083642e84990fd1) (ReplayFast.packedGroup 6 0x2bc04280d901de128424b8169027e017409d40af8456006a02bc0010a7e0a142d7805700b604fc48d8a8880bb011c43a40578a7a0a143ee80010a7e16bc54b8a4700d6206404287ab12621b5c3e2884d155a0a4a000c2850a7a01ac29f80010a8601740578069076a0c443ee87c5103220a402b8a89050e04cc22d8a050f56009c5568091109a18640a3838680af1e04588837706720c8402b8b76815f00042a08589050a14f403588190a7e02bc4e08b110456246402982c50112051c0e382ff022e05941498abd109902be29f82850a7a000402e87c50a8201ac1a080f3015e08ac3a2804906220422057c53f0a7a0a1400085890f0210d42848507015d03ce2c48819008e010c0a2895d15d628ac3d58781109a009c034830902ba060c29b81b107720edc079418390320e341cf83330cde24e40b7858508362c820b7c2d5035505763d584db103220a45b08157859a24ac52840af8c8e075a02ec589050a14fc02e88c709562704588815d0e2d017629f82850a7a050c2a0806b0b3e1f7405781390f5605bc0ab831100920174043880703fe2c2c13488290fe6095c5d782990c9a0fd4204416f8a7e2c4409ec05d06221a6a057c0470286162402e8139162200b425581e9145604f40b7818480030a1429e806b103202bc0ee831100ba201c09c87ab07ba089c2a286c30d8221e449c8293050a14f402e88070f56089c035802d0286095c03f808700b601240928001167608b403ec15903050006142853d00d620643d583dd0e22167c3ee8be301220fd453c831500fa00041d4425782862ae458587dd12e61fca0eec69b015d055e0a18aae815f02bc034410988160e8c1b240af876a04240ab82850a7a0c44184806b005e1f1440c80af0f562d74364867514a213b45158b61109902be1f184ed0a7a1f144ae8b0b03fe2a243ee89810fe609a4403898f05321b0436688790bee25c405782e282af0a1429e806b111a2062084c53d050a01ac40c888d050a14f40348311061201ac40c87c510b6042427683710b3e0ed429e81fd16162a240ff82150fe6201c134898f04ae078436486cd0be619d42fb8a9d13b21f7414d895d07de1eac31b802714a2055c2348998821313b4231831108c604241da8a8882130a1429e885b0f8a201c0f082250a7e01ac40c834108be12e4084898f047a02144ae8b0b03fe1f743f9826915e21be4260865d10aa22e454189ed15c10426142859f0a7a14fc1a086c11172042442a8a8315c21a7414941098d96188c36485f3044a0d4c142853d00d62064388853f09a213040ee807f010a016c3d5823d024a009c11a80ab001a0424314838e83bb1b0c30a82250a7a0a14388859f161607fc3f9826904ae077412c80b706850a760a187c484af0a7405c825713b1168e3e388cd0f6116862d589bd07ae241a2cfc2850a7a20da007c351001d164e4208827083a20d203cc82d00f21fea2b4c569104115ee003879c8a670bd4405416f82de075429945678f8a15564148bcf1031148e3db85230f721ef43e0879314121ed22a4c811104220bc3d1809107a60cf229cc1530a91148e3e0858d0f890826048821d041100c6018870c822300c40884017802e00c42bd43a9802e00c41d4442d802e00c421644e7802e00c427343438062005c1a142b7802e00c415b44fb8062005c27d450f802e00c453e44e9802e00c429144df8062005c52744b7802e1d7225ac0170062173208ac01702290d56018801706a9113e00b80310bc903a600b80e8882b005c0188a488727005c1c94001802e00021f7c017006218321e3c031002e18221e2c0170062180a028c017006201421dfc0310bd50e960188604807700c401d438f806218021adc0310bd10cb601885fc861b1ff427487f885eb1fdc0d1879a85a3129c25042cd891a24ca12dc5370d9e07ba12acb4d089d05de00287c109be20ca086c4290e11031e00288250cae20fa051c89b14f60b5c04e407b8fa61f2c2d885a90fb2004c3ee406f8b1210542d74045808a0be2036c23f003b021400dc56500b5006612a825b018e01ea00bc0170e9614f4142874e802f01b439f8017124a1cba00bc73300da1cfc00d8017059a00641e583d30e761c7453582f50a721cac39081e1003a18ec4cc8177042e04cc4ae8724803b1ccc0518753061a24e4037873280331ccc0518753059a0c9c036873f00320074086871d0a721c8424982d10e76108452b877485a30b34036873f021a1c7429c872109260fa400d8017003229ac395849911aa173c10a82d10e49043605187530e660434186c4290e6d0bd616684810926231c390410d8e660b341938019003a0f1434385f30cea0bd4086873a85eb0b34036873f0036005c39883e10e5622fc390822309262662051c2cd064e1ccc00c801d01b61cdc39d80a307960efc3438675021b04343ba42cd8e8e01b4011873e85171264463410d80da1cfc00b801d00461d1c24983990e42043419641f3874a07ca0a5c887133101b6399806d02961d2c24184890e8e19f4397414b80da279c397818b091a1c82036c7370036006400e806d0e96028c54783c6814710a420e809301b61cea037c019003a0f1a036c01b0032007454883d10e5e01ae187806989da118a027c48108b901360cb805a809720cc0098834806b164c4144033808e0bda004c0310012))))) (q (q (q (ReplayFast.packedGroup 6 0x22b4556880e834b000414282b70b120b6c018815b0f5621340a9890307920f945b08759105105d615b8589000a21244568731102a2ab440d414b8002083416d82010062056c0a589ad0d52183c0ba89e70fd505d60ad8001041a052c4d686ab0caa054c16d828502ea1eac10e8207012220a20bac00102960b6c39c815302b608344d686ab0caa0874103809104f1052e142803107b504961428031024a052c1ed815b00620a14092814b00020b7415b820d05b6080438a8153135a1aa4355860f0caa182c47a82a30542024c06d89e70fd626b44d286b70d56190c0a982010e2a07844cc81750a4e0d4c0d2836900120bfc558881885ff1aac2fb84cd14fe1e92179c5bb111630241bd85308297041c00041258002041c00082dd050a0adc16d82010e2a00c40ad8341098a279c26484db024a1eac426885b1032054c4d68027029504960c682dd02e208040268055024a07841378af085b7000412ec247003909661e789ba8487146c16d41b7874a13620cac80d083a203a092c8490fb21f043198b8481bb2cdc40f40bb81b61a242d9801303ae1b4c43d4001800200c406e87db017601ac40b884b02b6016c4138319024a1f0c09c87a90b2e02443638a910d0e051c43f81311266136c17f87db10960c6409c87a90d8e1a2c32a813f03fa07fc5938215048609740d58195169e191c2c341259096209c18c805b027e1f6c55687790f521aac042801d0caa07fc171823f04fa090a05dc4ed000203743ed8031109601a41878311102e049404281fd15122c2c10a88050fe202ec413412580d2000418788170612210406e87db0062212c0ad87a90e1e209c0488319155a1e343e183991186216206ec001050a00c406e84ed00d225743d4885f072e210441a884b061e0c4440b870f15d620142d7810f1212209a06ec4ed00d60d04142800101ba2ae459d8931010e0494429869b06222d52092c0011609037600087c308c6000440b895d0f52009c1a08285106a00c4425815b06120c441da88270b2e07fc585831901ba0cbc13487f110a619c43378615112624e4499891309b60fd45b484ca81df018c2838bc681bb000442f88350062212c0ad831907a61334528833710b219bc57085c11126263421a40bb86320a640d58b2f0f5204e43e1403180620ebc0344031850a048c4c880010936127424b87c310b20bcc3d4823d00b604fc41a882705fe0b8c0fe8a8903fe2c2c10a88051622094413487f103c22ad4098818d035a25541dd8309006202241098297149a0b82018c0010fe209a45888805024a205c013885902b60c0c05487e90206210406e86830d0e1a2c30a85f30cea17dc12c899901de0cbc0db80bb060e00c206ec3c307822b24189841b15c2261428a80dc8607187430d8615127209641fa83c085ff0ed403442f38002048c4c8849710b2127442f80f3003a085411f8b110f8620140f087db00b604fc0d3826905c609f43f8836315e219840c6864f12a604c2171c31100d10ade52e80db15fd0a762f08b9712850a0e28684ca84af25fc41241e98f3a1fe44c1880a80431e643fd80210ff1077622783f883b70ebc51441d78872000c5898582838f016c0b18386836314ec5d38c03074d06ae18c889c82ff283c1258917005a078c14582f3030d01de3d38825106601dc3ec413b87ca16ec0bf83e907c20f942408023172e06ac09d87ba835705940848183091a1e6c4d580770f99060e3d1882f0faa01de200807682ff1fdc3d9848d00461ffa084c109101d0596405848d1041057657287b882b712044c8413b8f261ee43d7840100ee1eda085c80f0f76124c41f4109891a20ea083c05b027e266a02ec8bd0b7614043fa8be906f205fa02bc15b070d006e5398534800314f4142806b1032000424a848f09121f1442d884d028628aa000c59f050a14f4000884300361eac02e87dd00d620641eb805704421514360893917fe0a4a077c36f06d20cc206cc5010ed1006e29e828500ba1f74042801b042a087c14e81fc8037021406c85bd047e006a06cc2850a7a01ac40c800110860f5c02b85450d8224e445c859f00ba1f7429f861315c2039c142853d0002216c52582850a7a0004421859f00ba1f74035881907ae015c2a286c11172184c36588db127221e436489e90e2216841418a1d0806041c414873514060dbc25a8a01097a13ea02ec057050a14f403588190002167c02e80d910b603bc079c4ed12b903be403884307ae1eac4df82270a8a1b2c46d800707e60a0a06cc2850a7a167c035800100ae0174403881910860f5c49887c5044a1514360893901b2039e40c884307ae20a45258b21140614041898be881b30a1429e806b1032000442183d700ae167c02e88070a7e24c43e282250a8a1b2c46d86230d8224e445c8ae116460aa419f88cd0ada1fcc1b883c70c2e0364117897b14e22c8206cc8430f5626fc013810a80bb08ac3a280af00ba006a057cbf915d5017629e808500fe210c40c834d0622017455880af1232022434d8a76815f14f442d853f010a0b741008ae1015e076c50840af8a7a02143d5807f10320f5c38887c514ee0e7401386c90d8227a433a88b9129e0c0c21288cf0cda039c20a82b680bb011c29e80850f5601fc115874510ea24c409984110f89015e00082850a7e16245238a970b5e015c11580530e8a) (ReplayFast.packedGroup 6 0x20cc1cc849909c21ee40138223050211e431085790fd2022431f8712801b09740c587b9009620dc00a85890df61e7c11180790ba620cc0f08123105e121c272800d064a15bc2b680fd0be618f433186b714fe149c26b84d506b603a207ec79f03161ee400a82dd00f2048c4f3880d004e174c419882f09ca1624006856f052e088c07e8487046a266409981470416151c22f400d802a162416e804b03161ee43cf822300f2174c419812301fa20bc272848703c220dc37d86db0dc218f44d285f7029a135c53f84d5074a18d400a85d3106600341188235122a203207ec7d1180a27aa03cc04b0ad60b7400a85e100461e7c16e8015009615ac2f084a7105a043c0c587b9044620dc07e87d100f2207207ec82f0f7215ac29f8231124e2e6c55f83c9135620743a48089004e0c6405489490c35012e0c580150b120b7403a88910b9220b440e890d0dc217dc29f804b0f7204dc3cf8b9908e500560f18015012603fc07e882f04222e0c0b9421181fa20bc17f879f01fe00540f18837042220cc253854f048a1ee440e8079155a0bc44064211802a024c0f187fb106e164407e882f01fe0bfc3cf8219054a13942b786db0c9e182c10840fd85fe1e7c07f80150126078c3fd8677103a068c07e42ff94662db407f820112c505ce23387fb0f72085c29f804b0b360bfc03a805481ff1f4407f8173105d03fe00a8093103a1f4450b87b90a7e03fc41b804b115a203424981e30ff6166c18c84e5060a01544488653114a20b41c18830860b03fc464883681ff1f4432d8015115a08c44758573142603f61f0882c802b20740f187fb002a004c41b80fd060a036c41680ff0f3e2f6c0c087d0860b01545a387e10afd03fe00a84a700530fa44cb401581b620b40f187fb01fe00a43cf80fd0b0620bc14b8833103a0c143e88211043204dc00a865c860b03fc41780290f3e03f42c182971066036c41681e30ff6285c3dc81370cc219cc393830393ce2032014c029106220bc106883301b620b40f187fb16da28cc3dc880d0d1a1adc4d2830b103903fe07f80fd0b06242c0b787d10a2e015406d882d10661e7c40e81e30ff6192c108cb830f7103f607e849900ca2374419821101fa15cc24c806501b620b40f185810712207407f80f917061e7c3e884990ff61ee4325805511de098a108c0fd02e712645cb40fd905e106c07e8173094e265c3e888ad101a08445dc87b8842320741e48153091a22da0b9c7d1005220bc06d882d03c61fec419820d0cd20a5c5c187b9042e121c00a86a10cba203409b88f281fb060450b87b903c61fec41981e1105e121c06d882d0b6200a4106881d0d6a05cc406402981b6078c0ef8029035608441c4857d01fa18fa0d5cbef128e06aa014c1df00521f420efc499060e22c2014c81d01b620b40f187fb0cf620dc2d4882f0052251c2bf8583106614440eb82d300aa09bc5ed86f10f3e2db43dc4029905e207406d882d03c61fec33d88370b52106c10884db09fe20cc456880d0796121418c83990d6a2bb40f081df0d2619bc1ca80288423160425184c483c7078c3dc830301b620b4456880d042220bc2468315060a20741e5831906621f440a98333120a13141c084388667106c26d83de8663036c1628808862b0c0c008830590621ba454c8833099a20da108c30303c612642af8305106e20ac36b8210860f019456a4305912e0c0e18186e910650c0e4b4882f03c61ee4456880d018a1e7c4818731079220b440e8749063213f439342ff855e27aa16dc39905b506ae377857f0356160a16dcbd909d50a8e031805f087109665fb845e8467139411942438c4a1a0a0e4c24b067506062dd865a82eb1e7c20e87a082b7171c49941578f9a1e6c405880f17b61fda0a5c745094104d6426883b0f461ef449487fe801f0c141a88347001d03c60098231026a172c07881810391049612c89bb07961e6a018c937154500862c7842112822eac45b4001804205d401882db024a00b400081870f5e1f343ea879502b61f443e7831907a6055c3eb83370126052c06d87d917f61f4a0a5c4a70295055e092802102ea1f3416d879500021f3c1e980310faa0c6401681870f5e056c1a084c500d2136c18481568357090c288816e834b08c42b241758002016c118813f0aca0ed4231415d8efe18fa0a5caf306c104964f38000804300044f38001024a0a140a582b70042080416d8031005a061c3c987bd0e321ecc3da87c10f6e2ff40d58697054a024c06d87b90b5a1eea0a5c00104821cc4092802104020b6c14280310682245c01681870f8a1eec3e087b50f7a1e4c3db8319181a1b1c04986870b7e21fc0d284cd1659049600086e900420b6c14280010062129c3e4886b12621e4c3e287bd0f661edc3dd87b50b52043c1e7815c8043080416d8001006205c4092814b0dd21c643ff87c902a600843fe414b824a0b6c14280010062056c0a587ab100e213410e8153105202445568207103219441f2887f135a2c5427a414b824a05c410082db000200c40a589e717a5052e0ba82db000200c40a588490f4620844f38731102220ec4178bff0802273c551414b82ea052c000815b068206942eb85bf0126131426d87490a71069648182410992013459281fd076e118a0bac2db050a00040188589034a05d42d2858d0126036c41d87a1103e)) (q (ReplayFast.packedGroup 6 0x9606d883b105e213420080db1076213401283cf1041009606d883b021e009401c8440804b212434b863d0ce6036c41d89e7031620443de83990049056e0f6824882432b4419040fd82d605b40ea873c807b00ac01e88fe81bf16ec0b0876110cd03463fe8b0d0d5d02064558014807f02041e2862e80770e6c01d867e806b0f944fa40158246005406f803513c600fc4268b6101a2206443187c910b60adc3524035905200fc40c803507a609743d54035802a218c01a80df01fa162432d8a5c81fb00fc4268b6101a200544148819077a1a1c43f80fd0b9e120425384f5126503f6068803f002a1f2450840d1802a003406f80fd137e250c3d58829007e206442183cb01a2201c43188c7053a08c45cd80230f8a2afc111802701120b0a07ec0d101fa08ec3ee40fd802a037c4038863054a005406f8b0d01a2210c414803f1032218c4a685e10046250442640df807e005407e884d0e62034406f8a41135217543ee87c50a9e09342aa40fd89322e7c24c88a7105200fc40c8843079604843e280fd0fba126400a800d10c6216c53384930cd61eac5ff80910d0e0cf433a84db17ea274a090c49902fd03f611b849903b6154a06fc77b10b5034601f8015094e126442d877b109900fe1f2803f1732005406883e5095a0fac47c812081a300542308942802b0054068886a81ab07345f340d1895a005205ec331002100a60958168802b00545dc80bd002a16ec01480d117be237445e8b7d05d6282a068c0150b7621342a78bc9049a159c3ee40298f8a02f406d8843103220a41e58a4b002a03444268b21091a1a1c43f80290cce2e945e682f2805300a400a40d181b614045ef82a305e502f6253801480bb16ec46e401584ba1eac42d80150f8a206406d8843001a048c4268bfb1051005641480db1496210c40c84af002a1eac1ec81c900ba2c8449e8697017a2e0a02ec4af002a017205ec0db108600342c485bb0b5a216a02ec829039212bc06d805d070e216c522815f05b102de02f82d3150900e601c86e9009b035401c841b00221d2201cc18b03ae0c342ab80b7128a09740ba8223001a100437f84270856101c20280390cc203f43a485bb02e6078406f84cd09ae15740d2832d05c20f1c14b82a1053624fc02a804d02b902de01c8697061a03f43a485bb02e602dc0d581e2816f0c3406f8039001a1a3c330818b03ae03f43a485bb02e6078437f881f09aa279c0ca810b000209741fd8175044629fc1e9800d084e10ac01c8661061a062c0eb80fd0e9216ec0b981e101be133426b855b034a0efc19682e105ce093c31383c70382077c14d80bd02b500e607e87490b7605cc0c581d7001a0c3420d864f0312080c20e842b0dfe093c0ef820b09ce136c2c38297007209bc138827301a201541ad893f12b20d341048bb302e900e607e87490b7605cc186818b03ae00340c4841b0416136c2c3829704ee093c26283410406109c21581df098e139c20e86ff01be135c1488039016e197c2878210816f18941fd80b704ad0a4626b84d506b509de3a48189049e082c0068203085603f42dd817303be139c20e86ff080a101c26b835a84af013402a424f8932142c46c8a070ee1082e0068203083a1d2407e85bb02e6062c0eb820b090e042c49281de842309740ba420b801a080c20e89a513ce264424c8b36840706243a4820b0a26144400180fd0b7605cc0c5850b0daa12ec3a6857909b6155c4a2881f134a075c18680df135a24fc55580d10f3a080c50c420b81fa1d242dd8173061a062c0eb8557128a106c2c38297103e080c09b825d0f39080e33288db03c7279c12e857b1015062607e87490b76035606a817384ae20fa06ac4cd03490346134826f01aa0154167890f01a218fa09dc4a50b7608e4101892d082e06241f4802c81fb03f420d80df02e61d2407f80550a9a082c49f830d03c6075c29f8bdf0afe077c26d8153136e194443f813b08d9082e07e8b9683c726cc0b941df907606ac41041d78f7606ac3db41a5907a06ac411417381fa106c0d2883f099a20f422f845d02e6106c0eb41a581fa106c12b84cd0356208c0d2845f08ba075e3a4857f164a144434841ab883a00320d2c41b104605ce3a485830afe0b4c28881d681fb1d24253830d01fa05cc006841d0836095c266882303be12bc2ab85a7035609e20b9c00d083a106c2c1857f05a6075c283851104f2095a07fc5830afe0b4c28381d681fb1d2424c883b103e106c23384a7107e279c12e84af101e05d43dd84cd155a20f40d5893e81bf155c07e80df061a115c2d4881f094e106c07f8bd10b5216244c4894d172e1eec57a807b155a279c0ca40ff8aae2c345ef845681bf03f42c488b501fa037c2ab8b5681bf03f446980df01fa129c40d40df8b12106c2c180fd001a107420d80110b120b1449f86b9039222b437488b502ea1eec4078499155a037a07ec53d0b2503a62c48562815714fc382808507922194055830f077502ae148853d079901e65c484ce80972be41cf83a304ee000a00ac24f0965003600a800d0ff6175c41685cb106e16fc2ea812113221264509400d8606062c00a800d012616ec419804b105e036c416825d0f3e0f6408787b9004e088c03c87d1103a1c9c33c861100b602ac03f81a480f32ab440e404b801a024c06d882d04ba1e7c1ec80150b76) (q (ReplayFast.packedGroup 6 0x207c0c587bb011a02843fe883b122e203c0848027155a0c6403d8181107e02e40a380a28173088c1f340b781d6005204ac23917e604ec2bb87e6807f198436d80cb05ca0dd4154803e811b01dc040c25d0f41001e28f85b1000d00a60f0803d00aa14fc09b86f3052e0a7c134826f14f607044bc80150052075455b40778102155c03b87c9056d01de3e48076811700f402a807b15ba23045188b2a80ef0574045803d00aa036c0498077053e11841f08095011a001440a83d3016e01ec493849914da111400640b781b6024c01e817700a9025612e80db012600f402a829f07c21ed43c983d3012a249c03d8091089a003204ac0810aae036c04984990a45023612e80db012600f402a808104de0a7c1f081e1011a249c24c800d158a1b842fb82e104461e6c11987a2811b097401e8055010209bc06d8093053e01ec38c8a9d0cc2193c0918adc811700f402a80db01ca024a03bc46107c2036c04987f710061ecc006825d0f321fe401e8055085208cc1e98a230e12249c03d401f80221edc0e480110402007c3db803d095e117c22e8b250d220e0417d401f80221edc5dc88230402209400f80f7007a16cc05d401f83921eda008c0db040205c400f801100ee1ae401c879d002a08740098689052e074203bc011003e036c0b88201007a01543fc80390532085c00a801303a1004600f841b01b600f402a8011128e05cc40f87f9007216c4378808b0029007e0b880db040200f402a8077003e01d440f87f9104a16c43788995011709a42fd407581b600f44a384ff01bd007e03b84bb02a605c401e8055001a036c10082dd153216fc35c80150f3a202c4a2881f02ca08740138075003e147c27f89050b022ea414b8367150e19442f9887f02f605e40d08115037611b200fc027103e0f6440d882514420e6434b863d0ce6007c0bc407780ee01e6142801480ef036c40f8171007a0154100882312c61e7403c87f9099a1ba44124075820a023415680b9040e193c30340458ff20c3440087ff10061e6404a87f6807b011412e803c808b0574022403d807a01d43cc804507c2048c3ff87f903ae01ec3d98aad03ee1fda03ac731008b0114374803d0ffa048c3ff87f9008a004c00a8039001a1c6c0ef87f70e6a022c3414045807a011403b8803100201d407b407780ea01dc4978143002a00e405b809304822d0c48b8045041a048c0eb807b0a4615245d1853881bb04b40cd40b7824601142df80b680ef048c0228589042201dc53380b7857e19a203bc27b042100f616e803d042200f416e80770b6e048c0eb807b002600542d48bd1103e17c45dc8963101e1eec55687a080ef036c0408591012500f603b82dd0a7e00f40e089310b76129c5a380db01fe17c402282f3071215f412480b7113e2b6c09f827f10e901de29f803d0382003416e80db12ea00540228aef04ba01da01ec1e313ce0b740eb807b054a093436d804504ba2694091802d030e00f41068ba3034603745ac803904ae0f2c11d403d83ae048c16e807b04ba00b40c387c904ae0b740eb807b054a093436d89a5024601143e48b4b04ba003401e81838306208201ec9a502461f240eb80451696097449e856b00f6093c39a84ef0079095e299880e849f269449e848d04122d2a0d1c3e1134a075c03d8123008a097448f81f70a9226b4440403d85ba048c0eb807b04ba092401e818713ce2d6406e81a305ea24cc3d1424d8246075c0228b6306be1f2401c4249810e0b4211dc93d1375084603a82b684171b64045c625000101de200804503ae00e45818077099a022c41142098f262ffc3db4203887e11041cc86e481ef133400a4045808a016c0c489f8808b080c12f804501ed080e02d818904c9078e03a8014800300041fb41df894e21aa0edc9250932071a0ebc23100b604fc0c481f8839b01543f841c1812621820d2c5a30f65065627f8ad282230e4c088844281a7034c06040b781f202da0c4c2e304f905d615a805a801b0034142883682d7000426140a78bb20e7c1d18003050e2de416381e7167901fe03f80a682270ae40b540e181c2044a0b6c5c5109e12c45678515000505ae4658ae90d0221da0b4c11d07c6138c1438a04801b003429e883482c3267432341258612294205dc161017501ee09287df050a1f740b4807b0b1e1cc43e9416984ba048c14289e70f9a1e543e783d30faa1f740b487d9094e1f2445387d30f96043c572800c82d30974091812513ce1f343ca87cf07a61f7c3ea8c0b0019049609289e70f99049614287dd01b61f4c3e8840102461f5409287af04ba1e54013848d07b21f3c49f83190e6a1a0c34386250cea0fdc1958a51001e123418c83d9097a27320afc2810db9049614581250fa605761f0891e824b04940af815d15321f720afc5e704ba1e543e783cf087a24fc3e5810f00f61f543e6815f00260b6c3ec415f824a1f740aec4010019049612e8795024a1f2c087807b087a24fc3e783cf08821a5c49e85e7137504960ae87dd087a09743ca824b135200d43ec893f0f9e1f3409285a5139e28820aec25d0f2a1f3c1e7843d127e004c3ec87d515321f2c03d810f0bce0b6c3e6407b8f9601ec04080db0b221f7a012c2c91661001e3ff884901b620ec12e87a3004a16cc464867b115a08344088659000e1a5c34c864f13d21a343de8a170ad1) (ReplayFast.packedGroup 6 0x46002810700260c9c00b846700420054003853f038216fc008807b104a02f413c4005800e1cc400980170042005401c8319000a0f4c013848d129219bc197830900d100160108107002601140498005000e1cc412e87a1002a30343ce4017806a003400b80450046024c0838005000e1cc4009804d0b1227941e58080809b01140498107000a001c3988013018a240c3d083c90b32302a022c013020e00140038731001a1ae458a80210f4228f400a804d0b4a10042fc4017802e00d600387b7005312bc0bf4023800e1cc43a4401f8072005200bc0a1000e1cc4009803d00aa0f4c00b8093003e0abc03d8029002a00e408380070e62299c049801313ca008c41f4029800e1cc407881408047024c083800700260054606813d0f81005e00983d3000e1cc401080150072244c341800d0c4a005c003873103921eea010ca99000d007e0098107000e1cc4010883f003e2824006401f8ad6041c0038731003d00862b58107000e1cc40098941003f16243a0401393ce004c405401788020002009c0070026279c398880e8027001c0098237122e001c00b85cb0ded005e00b81db0025005e00a80070026290440a80170b7e02f45c64017802a001c0098a41102a062c5d187b510221bd404984e50dce1b6c36c89a50c4a2ec40a684d509ae00340d5803d00aa10040ee401380262e644b5401393ce01ec00b803d00aa06ac003853f0f6a004c3cd86f5012208740068ac30e121a0c34581c10c4a19542df8a5310fa081c53c8297055a054c4088ad5102603ac00a840107ee134c1a14017800e092c01a80130f36024400680071352092c01a8815007a0154561893d0db6005c049859912a1005e0e4800680270f2c02e4007800e091c1f8800700ee1a9c09c802e800f062c4f3801700260a1400a80070052007c0c187fe803f01dc009801713ce0a1400a800700f6008400684010072008c00f40298b522f4a003c0070302008600b802113ce0a1400a8007012601dc2db803d007201e43f640078052001c0498021002e01dc01e8849167e1a12003c017000e00a614280150026003420089e7056e00a44018005102a043c1ec870280530a1400a80130802279c00b802100ee00a4022880b0f6e211c3ce4029850a00540098401056e279c0d580290bf201761e7879a8047008c3478000804701ec009803d00aa193c49e856904122ffc4db87988043279c1428077004216dc03a82b68043008c12e802100ba01d60c0807480bb2e0c00a8013001a100403b8039002e00f402a800700ba23ac03d815717ba17e400f400780261ffc003884880bb0f24009840100521fe44058a3d104a211c3db40298026100403b8039002e017440a879b0fee1ed435f820314b600a202ec013080217e45728803021e0012010c0231706005c049801500ee00e401e805504ba004c02e8021026a23ac4fb800d0792022a011c589004601dc2f089310043005403b8039002e024c01e805504ba004c09a805d001a01e446681a50ff21e643fb848d079e008203cc0150026003400b8093007a015403b8039026a01e404583c91689022e37085f70dbe236c36d893d0802127c39a88a90f36178c3fb405d812600f4129871900b901e6049803d002e01dc10a82450462094c01c805d8e5a022a011c589002a097400b801300ee00f402a800d0b76008c122823102ae2f744ca80390b5a0f2c4d18696804713b40fe81f9010e00f457e8295035a0be200bc285002e004c03b803d00aa0054492880b0ff200e402e80230b5209bc3ce882507b207a434f85f714320a2c3db4017807a0174009807700aa003400b81db00f6008c1458499124a1b8c00a82b717ba055c2d686970d3e24f42fb8bff04120d8c3cc4017807a005c02ec09b0365005e0098017079e0f2c492879a802f03ec00b800d00ee00f402a807b01221e643d28023018e133403c4017807a003400981ab00ee14fc561893d0d2e1b6c00b8beb0046179c2c4820d12fa1a740e080950b6603dc5ee401781f600340098ac3127a1a5c345865500ee00f402a853f00f61c644608971040a070414b805d10060a144928015056e16b438f4013814601dc00b823100f6004c41f803d00aa1ff40c587bb011a028440f8a8d0c9e19841b180b68147005c118807b00ee00f402a808d0142207c546864f0db6024c2db87490e51004e03b8013002a005c04680a1007a207c01c80a50db6028c2f8880f04620f4c4d040a380ee00f40518054814b01dc40f803d002e0234050864f04622a32051c0d10125005e051809300ee207c01e80550ffa0a7c2db808d03161eec11186ff014a20ec05c883f144e2a040f084870db61b7437089a513d217dc29382e105ca032c04c835704de040c0db84f9002d02e603b80a51076028c049881f0b6e1ff401e80550026129c00a855300720f2435780e30db602fc40740a580ee0294011883e814b23541e485730932028c0498077007a01543fe829f0b6e062c3dd808d0a3e17841f286e3101e057c49a40a3811a01dc3fe818b0f76088c050803d103e028c45e86fd107e042c4078027014a051c4cc863b10f22ad454640a5811a01dc40f80a3017222f441f80a50626126423d40b981120244107807a814b01dc40f808d0dfa203c1e987fd03161eec11183c30d0e1a2c2f98611046a2e2c05240a380ee)))) (q (q (ReplayFast.packedGroup 6 0xe7c01a8003008e018c281849713ba14d400d81ee808f011c01a8079000b07040018017000a19f4006802500461a7421486db127a01c448940478002012c1cf8063006a170432385070e8614c40f984970956096c023832306960e2a025c0350002012c2248447081a1e2433e8025009e01340f28646809b008c20d843b00f20132027c497035e28aa026c1c1009a005c00288a113f614c436d848114c5012e01a80030002003420687890cfa012c0798023004a02cc02781c100f210a42b686db127a01cc00b81451455013e2e0816f0b05012e26d804f000a07040b7804a809f0c845f4404b8b82161201ac029000613b4571402985c60a1a001c0930142013400080030126228c0148055006a009402581cd04de24c40228299002e017406f80ab091a054c32684bf1105012e00b8055004a0114498805d01be12340a98339002e01140e080a5000a220a001c0010006004437680288007000c01a8001008a012c0b480208097008c4ed8025002e2ab4077400380060edc188805f1511000e1888001006a2ce402581c1000617640f581e70f120124323811b08a5000e2ec837d017a029c001885705fa112c2c2404b86220a3c014804f002e17640128045009a15ac002805f00ce017424681530d8a1aac43f86550dba117c05c80e9009206d402583b91511012e2ec80c5022e0474010821d008207340c9804b000614ac12a40e98236103c062c2fd08a60a5c2ba40b98bb207ac297878910ea046c22c40678bb2056c25581ed107200b418d81d50309017e22d8990809f125c515804f081e1282027c2c1022e017c2ec845308b228bc29681ed1372119423e4035808a000402689250cfa005c008803d0052137420685610ba200d402a40018002024a01ac30f007a005c4728463009e017409986ba8003019c00b80350382003402c89d70052100401180b900b20004347893d0e6a19f40124067806a0704019809309c2125c51580d90a02117409f81d302ce2fa403381cb0a6a0cd44af4093802201da01ac0350052004404980a1924a125c12c805a812700d4026800d002e024c0148059083e10041058344806b02840a48034814300d40268059001a107c209828d07fa0db401e80c50416262a01ac03500ef0a1401440358ab2004403b80210cfa00942b58557006a016409c80e900ba005c002848d01d501de03b80a081df24c402e40eb8c92008a074c92509c203a2050c05500b2043c03780b908821a543128001001901de050807681d328ac5388497028a06c2038c0f30165019e28a8be9070a0de447e80ee80670a1401980670b06160439184751321019e0b7851512160e1407440338066019c079857905ae0b540b782c50b1202b403880e909c20c4c1bc80ef156a03ac1c3880700521eac41487c5103212044b386c90be619d40de886d14a103be2708497176a03ba075c53d002103a655a847e80cf00cc55a800f0e46016c3b68131027e118c0ce899e8067142c180850b098e2a0c074816f00ce0d24019872281d32a0c1bf805a81cb05842c140e38b86140415e86d681bf086c022821700b9036e1ab8526811f040c04740d393620c8a047c42b011d034653b8028818f028c5a040b1843202c2062c0e9011902fe2e08750817b171431540b7816e028a05dc3cd005100160028a3e80df001403740b9800a164a05bc00514e902ce0028596815b001411e40ab800a2dca053c005170d02960028b4e81470014588409f800a270204ec005152d026e0028700812b00140d34093800a1652046c005148d022e0028af6810300141d9407b800a23b203cc0050f0101de002870480eb0014128405d800a1f0a02cc005108101560028804809b00144294045800a1f6a01ec00510b100e600285da806b00142ef4029800a217a012c005102d008e0028826804300143d4401f800a12e200bc0051095005600287850fb62dfc402401389fe004c2e08015002e2cc43a18437014e214200bc0130202005600985c109fe21140d4839f098a0e8c1a44013802613fc1804013802e13fc00985c30afd004e27f84c5108a00840cc84630d22007c2548359095612040098017002a02ac00681a9110a16245ae86c1127214f4073402189fe1314422801f09520d6400984ab002a02ac0e789df10a2065429e8a38802713fc2628845002612a400fc45f0f2e1172009c4ff098a21141ac81c509fe13141ac8017108a12ac01780131662170c55d8851004a0bb429b819905de118c04f80b3076e02b2009c4ab09fe13140098359002a21140d485b50a7a2ddc4ae89df0331005e27f84c5108a0e04151869116e9005633e84ff098a0d6400b8005102e21041a088270b26004c42584eb0486005200bc84509fe16d41b681a8802b0014006859310be0e5c1fb401397d2125c0904011800a2962007c2cf001e016c009812f0426004447b401384c2034c1334011845e0272007c2cf001e03d40c48262801f0b3c109800f12da275407c83ec801f0b3c109805f00c201644f0812b025e146413380f90a52117a003c5c108a90016091800d000a208400387311076004c1e5810710920e64008832704ba00a401087a317461ef400a80270fca100455186970d2a19cc3128a2d06560fdc266800e8023001c3988021003d001608380070e6200f402a8021000a00442b58a6701c9) (q (ReplayFast.packedGroup 6 0xc10a801c808f04741d8400589c200140018139009d00165ce8287051200144728046809f14f40204047862204b2020c0f1044203ba01bc53d005302d411480ee800b00140018931003314f42a8822501690016001853d000a03bc1148018800b14f4001800501e2087c00cc9310169001601487908007000c00c8037008200dc00180190b12001403784970a020192002c0d9000a058c0714041814605b404640378032000c04f804700f1006629e80a701ee000c00c800d017a022406283d1006e03ac24785450d821b2c36688791272236c2fb803301e2018c020855101f2046c4b98971012e138405a81e1153a053c065826b078e137c19683ff1545010616e803301e203141e880eb091e151436588db0c461b0449c88790d9227a400684e1016a018407a8041087a01b4077887d01222b2c01382ab06e6034405483c701920382020c0eb01ee037c0858bff083a0334211812b09a2287408840378a7a022400c8037000500fe46380b4806f14045f48497017a03141e8800d09c202d44c786c11272039c2e080d2803314f405380db009e03ac04480c5091e00dc07f8019017a0f44358401981e2123c06d80bd07a2151436186c10c2a22e443c843105620394559804111820f1402886270c8a006201bc53d009e03ac04480c5091e036c053800308ce080427080b5001a00dc2a880fb007e01c44c7403f83c2123c36088b905620dd408f88cf00a218e436485ef0be6141401f403781b602f403884290a8a1b0445c89390a3a15c200cc019025206440cf803713dd013e29e80db0006125c04480c5001a023c07880ff00a614f42a880a7017a048c1e8804f01221b6c07785ef0272263c05a4053818a138405a802f092a125c5da8a7100e6012436080530a89023e0e3800281132494001407b89ee15ba039c8b902410186541850b098e03545328ad8800b138424b85c301b200145e0816680a70f2403980ac808f29c41438497176a012404381748077027c049807a800f126c2858bb5140e1d9423b82f7063e0182002c5011575000e29e80e900d60464062800701de02f41ea803b000603ac241804701460ba41d586c9012219d407880ef000a01a409280b4808f03a408c80c5017a0f540758483008e03c4556813d0169011e02987e31231001e001853d01d603a4241806d014602f403580c507a215143608879027203cc082400580b608b40234003807614f40538099017624c405a80bf0cfa041c07780c5004e0f74074848b087a154400980f50a3e003405e81190006136c27984f1000a19bc1aa808f0d162b2a002c0bd01d2046407780c507ba122c0098893127211bc0818965028e106c044821302de0c8c1cf838b000e001205fc53d1262026433e80f3020d02ee29e8931016a037c04c806f01d2003433e80c507ae263c36089390e6a02f204cc53d01d200ec04c80bf01e205a40778931016a19f404ec0c5155a02f204cc53d01d200ec06f867d126202d406283d70912003404c80f102a625dc05e409980a624640a38089017a0464548403b813a01e429e80e9014e036c07d80bb022e03ac06384830dd61b6c36e86e1134a17bc4f485f717c211ac09780eb0906154407b80b5069e27640f0815101320dac194826d096e00ea09bc489091604d606288e5016902ee05d853d013a24c433e8106817714f406d809d01f6029c03c80e9126202d4245851f0cfa02f4062811900e225044c7831d0d921b04079867510fe22e407781bf01ca13a204ec53d01d202740758483022e027c06d80a7017603c407f8a250d5a1b6c0a985ef016a04be4728139018a0ba407740bb8a7a036c006809d013e03a4075848301e603bc05e85b907aa106204ec53d126202d4074809d0cfa05a406b80bd018a03bc55680f0813b14f406d800d01be107c04e80e9126202d424580bb0cfa15144c98102825b12842318143003d035e1158745015f0b8c05740438456010c14480d7173a07c2070c62d01c1047e159811e8257280436840e588660acc2b8406581ca01942bf412381f6048656280bc823f10bc2b8411b850a2c7a073c28501cd04661428b60822f0a1427a4115850a177205bc285016d043e14281bc81a30a14068410b850a2ac205dc2850175042614283ac820f0a145bb4105850a2d6a063c285018d028e14280a2813f0a1404f409d850a0272081c285164104061428b0881ff0a1458c40fb850a2c5a046c285011901e6142807881f30a144da40f7850a1c4207ac28510a900e6142803881e30a143ee40ef850a1eaa075c28510b503a6142884c81bf0a1442140db850a218a062c285103102f6142882881730a1414a40b5850a1f12053c2850fe5024e142801310ba028a041c429141901ce11f8119010602d201dc0db0076149a02bc49d00ad019e0098000809708b40254063862e109c1de40618692132a02fc37f0505013e14f844c809b012404381fa8097016c09c804782b22b7a01ac0df10d2015200dc16315bd001e1ae834a8003000404940058b820184031839f0a0e001c29b8531023e12ac02181ee8007088c013848d06320b344e886a90d56269421584270bea190c274818f037207640a881c2800300d400d80010006012c0268047000901362c4856100f1012e2e0837717da05bc57340478006125c33e81c68037000420680010096) (ReplayFast.packedGroup 5 0x4001803c80030284001806700060004001801300f20064498805d001a070400b867d004a123401184290602136c2a540198006073400681c1002e24c433e805d004a004c02a8079053e008c18c8ac5088a1b6c059864f01e602aa009c003002e008c001867d004a24c402e806d01ae00845568044801f000c000400b80ee000e00184810a7a002c0758491007d002e29e800b0006249449880c5092a02d2005c0030a7a04dc0744003806e14f4077800b0006004c492829300b600b40628057027e003c05a80f1012200640268075014601fc0fe40198016000c0098293006e14f4077802d001e03c4048805b124a015c05a80c504ea1acc0b682b5011a01fa009c53d017a14f40098019022a009c05180030016003c078803701de154411380e912ce024422883ab0269006629e80bd0006009c0098931009e09f4188853d01d2002c00780f1016a054c01b802b01de0f540488aad1522031418984a90741004e01b853d01de009c2a880e90006002c00980a3017a259c3608939003a03c45538018803b01a400e8040804f14f4074800300160afc4f98027154a02d40c6802901ea003c08a80f1135a05ac351404f8006002c007804989da0252020c2cf0b1500a615f82750b15009e00585c30026000c15f8aa511a2009c06780ed0181009e13a82fd057607ac06e81ff010e21d2005c53d006e002c02080f100a602b406d80a1013e15143608939006e03bc05e80830019002e29e8053124a031401b80ad01b603bc270800d009e02d401480f5004e017c2a880790a8a1b2436085f3117201442168631001603ac08784d1024e2662005c05f00f214f4029804f01ea00dc2708029015a151436088b90006003406d855100a210b430b86cb0c461b242f98925018a03bc05a8027092e29c45da827d0092030c043800b03fe04cc0be80bd05be2b1202fc1130005014e29e805f022e014c03c855101b600dc07780bd12ce1b0445c869d0019017e029853d0aa203a406d893100c603c402f800312620012031c00d0a7a014c03c855101d2036c01b80ef0cfa02f408c807112ce10a450a405f81ea04044d388de80a714f4074803701de000c4f980b500a6027c06b867d013a03c2029c53d000627cc05a80e901b6003406b80f102a6014c08484290179014e00189f30009013601b8003092e24c45388bb500ea09f40264051854e01ea027c003006e016c0cb81630036017c5b581f5059500de001808500b6062415a402d8a160c0200ec31104f9006603580c4800b03f45db805a8007000c00280190006001409c8015042a2ae44728b9d010e00b402d807d017100160018005006e))) (q (ReplayFast.packedGroup 4 0x1c01d8b43004202b4048833d09b60c0200ac00704ea0ae42c54007800a005400380090066018200ac001000a004c0058003039a002402e803b03820054022801700aa00d413781e106c62bc4330818d0c9e23d40a3813100b5005e00181c1039a0054022800d00060014004805d00da0084056810d004500560058003000200140e680150382015414f826f001a002402e803b01e6008400e865d11722b14011401580120054035802f000a08ac023801b00b500560008003039a00e400a80550026000c005805900d600941cc81c1001a100420f808b0b3900560008043015d00460e3800480131384002c00b0006000400880030016000400f80190012001404d40098002000c009800b09aa135c00f8045003201540518017028604e447288c708c6008400a802509020c2401180b301220c645fe86c70f1a198434385250a420e4433a887f016229fc197847102aa002200fc00100d6016c025813f003e117a00ec0010006004c02a80a30fdd0066000800b0006004400180170032011409e805d004601ac0128aad00da008200cc0010016004c0018019001a005c05b8a6100b21004011803100d6009200cc0010026000c00c8045001a005c0358025090a0704272809f027a01740a989cb00450066000806b027a007c115814a8027) (q (ReplayFast.packedGroup 1 0x294004803500ba0784011800d008a1eb437085f705c209a40244011800a000400389250022016c0408bb6802b002c0008003000a003400a80450046) (ReplayFast.packedGroup 0 0xf000a001c0168001000a000c00580130382005402a803b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h54 h58 h59 h90 h105 h106 h114 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1322,Z2332,Z3375⟩,⟨(R (R Z446 u26 26) u42 42),(R u90 Z1514 90),Z2647,Z3716⟩,⟨Z739,Z1639,Z2837,Z3924⟩,⟨Z990,(R u71 Z1999 71),(R (R Z3259 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4126 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1385,Z2388,Z3436⟩,⟨Z527,Z1539,Z2680,Z3784⟩,⟨Z787,(R (R Z1794 u97 97) u107 107),(R u54 Z2862 54),Z3945⟩,⟨(R u6 Z1069 6),Z2049,Z3276,Z4024⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4144,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u90 Z1414 90),Z2458,Z3514⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1565,(R u54 Z2710 54),Z3858⟩,⟨(R u90 Z882 90),Z1852,(R u58 Z3064 58),Z3968⟩,⟨(R u7 Z1130 7),(R (R Z2193 u41 41) u59 59),Z3298,Z4044⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4166,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3616⟩,⟨(R u7 Z691 7),Z1609,Z2809,Z3886⟩,⟨Z937,(R u70 Z1946 70),(R (R (R Z3205 u118 118) u122 122) u125 125),Z3986⟩,⟨Z1181,(R u106 Z2261 106),Z3314,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4101,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1347 u59 59),Z2343,Z3382⟩,⟨Z474,(R u90 Z1519 90),Z2655,Z3722⟩,⟨Z751,Z1693,Z2841,Z3930⟩,⟨Z1002,(R u71 Z2004 71),Z3264,Z4010⟩⟩,⟨⟨⟨Z162,(R Z4130 u107 107),Z162,Z162⟩,Z1395,Z2394,Z3463⟩,⟨Z552,Z1544,(R u114 Z2685 114),Z3791⟩,⟨(R u1 Z804 1),Z1804,Z2890,Z3952⟩,⟨(R u70 Z1086 70),Z2060,Z3280,Z4029⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4154,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1418,Z2464,Z3545⟩,⟨(R u6 Z644 6),Z1570,(R (R (R Z2751 u113 113) u118 118) u125 125),Z3862⟩,⟨Z899,(R (R (R Z1900 u69 69) u97 97) u109 109),Z3097,Z3972⟩,⟨(R u71 Z1144 71),Z2223,Z3302,Z4063⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1481,Z2613,Z3620⟩,⟨(R u7 Z706 7),Z1614,Z2813,Z3902⟩,⟨Z947,(R u7 Z1962 7),(R (R (R Z3209 u118 118) u122 122) u125 125),Z3990⟩,⟨Z1202,(R u106 Z2265 106),Z3320,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4107,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1373 u123 123),Z2369,Z3388⟩,⟨Z484,(R u90 Z1525 90),Z2665,Z3756⟩,⟨Z760,(R u114 (R u106 Z1736 106) 114),Z2846,Z3935⟩,⟨(R Z1027 u5 5),Z2017,Z3268,Z4014⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4135 u109 109),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u90 Z1405 90),Z2399,Z3488⟩,⟨Z577,Z1549,(R u114 Z2689 114),Z3823⟩,⟨(R (R Z840 u89 89) u113 113),Z1824,(R Z2906 u118 118),Z3956⟩,⟨(R u70 Z1097 70),(R u106 (R u105 Z2148 105) 106),Z3284,Z4034⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4158,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1426,Z2483,Z3577⟩,⟨(R u70 Z664 70),Z1575,(R u54 Z2757 54),Z3868⟩,⟨Z905,(R u6 Z1912 6),(R (R Z3101 u122 122) u123 123),Z3976⟩,⟨(R u71 Z1152 71),Z2231,Z3306,(R Z4068 u109 109)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1496,(R Z2619 u59 59),Z3653⟩,⟨(R u71 Z720 71),Z1623,Z2818,Z3912⟩,⟨Z951,(R u7 Z1974 7),(R (R Z3234 u59 59) u61 61),(R Z3996 u107 107)⟩,⟨Z1212,Z2269,Z3333,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4111,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1381,(R Z2379 u109 109),Z3424⟩,⟨Z495,Z1535,(R u114 Z2675 114),Z3761⟩,⟨Z777,Z1754,Z2855,Z3941⟩,⟨(R Z1051 u69 69),Z2028,Z3272,Z4019⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4139 u109 109),(R u6 Z262 6),(R u6 Z262 6)⟩,Z1410,(R (R Z2430 u107 107) u109 109),Z3505⟩,⟨Z596,Z1561,Z2698,Z3829⟩,⟨(R u114 Z875 114),Z1848,Z2910,(R Z3962 u109 109)⟩,⟨(R u7 Z1118 7),(R u106 Z2161 106),Z3294,(R Z4039 u109 109)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4162,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1453 u25 25) u61 61),Z2487,Z3610⟩,⟨(R u70 Z673 70),Z1581,(R u54 (R Z2778 u50 50) 54),Z3882⟩,⟨Z926,(R u70 Z1935 70),(R u58 (R u54 Z3175 54) 58),Z3980⟩,⟨Z1168,Z2241,Z3310,Z4073⟩⟩,⟨⟨(R u1 Z370 1),Z1510,(R (R Z2642 u113 113) u123 123),Z3660⟩,⟨(R u71 Z727 71),Z1635,Z2823,(R Z3920 u107 107)⟩,⟨Z975,(R u71 Z1991 71),Z3246,Z4000⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R Z2299 u41 41) u61 61),Z3341,(R Z4092 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1344 u25 25) u59 59),Z2333,Z3376⟩,⟨(R u90 Z459 90),Z1516,Z2652,Z3718⟩,⟨Z745,(R u1 Z1644 1),Z2838,Z3927⟩,⟨Z998,(R u71 Z2000 71),(R (R Z3260 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4127 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1392,Z2389,Z3437⟩,⟨Z548,Z1540,Z2681,Z3786⟩,⟨Z789,(R (R Z1796 u97 97) u107 107),Z2867,Z3946⟩,⟨(R u54 (R u6 Z1073 6) 54),Z2051,Z3277,Z4026⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4145,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u90 Z1415 90),Z2460,Z3515⟩,⟨Z633,Z1566,(R (R Z2726 u49 49) u61 61),Z3859⟩,⟨(R u114 (R u90 Z886 90) 114),Z1860,(R u58 Z3065 58),Z3969⟩,⟨Z1132,(R (R Z2194 u41 41) u59 59),Z3299,Z4045⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4167,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122),Z3617⟩,⟨(R u7 Z694 7),Z1610,Z2810,Z3896⟩,⟨Z939,(R u70 Z1949 70),(R (R (R Z3206 u118 118) u122 122) u125 125),Z3987⟩,⟨Z1187,(R u106 Z2262 106),Z3315,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4103 u107 107),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1370 u89 89) u123 123),(R u106 Z2366 106),Z3384⟩,⟨Z478,(R u90 Z1520 90),Z2656,Z3724⟩,⟨Z752,(R (R Z1718 u42 42) u50 50),Z2843,Z3932⟩,⟨Z1003,Z2005,Z3265,Z4011⟩⟩,⟨⟨⟨Z188,(R Z4131 u107 107),Z188,Z188⟩,(R u90 Z1402 90),Z2395,Z3467⟩,⟨Z553,Z1545,(R u114 Z2686 114),Z3792⟩,⟨(R u65 Z821 65),Z1820,Z2891,Z3953⟩,⟨(R u70 Z1089 70),Z2061,Z3281,Z4030⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4155,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1419,Z2470,Z3572⟩,⟨(R u6 Z647 6),Z1571,(R (R Z2752 u113 113) u125 125),Z3863⟩,⟨Z900,(R (R (R Z1903 u69 69) u97 97) u109 109),Z3098,Z3973⟩,⟨(R u71 Z1146 71),Z2228,Z3303,Z4064⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1483,(R (R Z2615 u49 49) u59 59),Z3632⟩,⟨Z709,Z1618,Z2814,Z3904⟩,⟨Z948,(R u7 Z1965 7),Z3211,Z3991⟩,⟨Z1204,Z2266,Z3321,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4108,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1374 u89 89) u123 123),Z2371,Z3390⟩,⟨Z487,(R u90 Z1526 90),Z2666,Z3758⟩,⟨Z761,Z1746,Z2847,Z3936⟩,⟨Z1032,Z2019,Z3269,Z4015⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4136 u109 109),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1406,Z2401,Z3491⟩,⟨Z578,Z1550,Z2690,Z3825⟩,⟨Z845,Z1825,(R Z2907 u118 118),(R Z3959 u107 107)⟩,⟨(R u70 Z1100 70),(R u106 (R u105 Z2150 105) 106),Z3291,Z4035⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4159,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1428,Z2484,Z3578⟩,⟨(R u70 Z667 70),Z1576,(R u54 Z2762 54),Z3875⟩,⟨Z907,(R u54 (R u6 Z1915 6) 54),(R (R Z3102 u122 122) u123 123),Z3977⟩,⟨(R u71 Z1153 71),Z2232,Z3307,Z4069⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1497,Z2626,Z3654⟩,⟨(R u71 Z721 71),Z1628,Z2819,Z3914⟩,⟨Z972,(R u7 Z1976 7),(R Z3236 u59 59),(R Z3997 u109 109)⟩,⟨Z1213,Z2278,Z3335,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4112,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1382,Z2382,Z3432⟩,⟨Z506,Z1536,(R u114 Z2676 114),Z3762⟩,⟨Z781,Z1760,Z2857,Z3942⟩,⟨(R Z1053 u69 69),Z2033,Z3273,Z4020⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4141,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1411,(R (R Z2434 u107 107) u109 109),Z3508⟩,⟨Z599,Z1562,Z2700,Z3830⟩,⟨(R u90 Z876 90),Z1849,(R Z2911 u118 118),Z3963⟩,⟨(R u7 Z1120 7),(R (R u106 Z2169 106) u122 122),Z3295,Z4040⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4163,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1454 u25 25) u61 61),(R u114 Z2583 114),Z3613⟩,⟨(R u70 Z674 70),Z1584,Z2806,Z3883⟩,⟨Z928,(R u70 Z1938 70),(R u58 (R u54 Z3176 54) 58),Z3981⟩,⟨Z1170,Z2242,Z3311,Z4074⟩⟩,⟨⟨(R u1 Z379 1),Z1511,(R (R Z2644 u113 113) u123 123),Z3661⟩,⟨(R u71 Z729 71),Z1636,Z2832,(R Z3921 u109 109)⟩,⟨Z976,(R u71 Z1993 71),Z3247,Z4003⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2301 u41 41) u61 61),Z3353,(R Z4093 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4099,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R (R Z1345 u25 25) u59 59),Z2337,Z3378⟩,⟨(R u106 (R u90 Z463 90) 106),Z1517,Z2653,Z3719⟩,⟨Z746,(R u1 Z1647 1),Z2839,Z3928⟩,⟨Z1000,(R u71 Z2002 71),(R Z3262 u123 123),Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4128 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1393,Z2390,Z3439⟩,⟨Z550,Z1541,Z2682,Z3787⟩,⟨Z792,(R (R Z1798 u97 97) u107 107),(R u54 Z2875 54),Z3949⟩,⟨(R u54 (R u6 Z1076 6) 54),Z2054,Z3278,Z4027⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4146,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u90 Z1416 90),Z2461,Z3524⟩,⟨(R u6 Z635 6),Z1567,(R (R (R Z2747 u113 113) u118 118) u125 125),Z3860⟩,⟨(R u114 (R u90 Z889 90) 114),Z1866,(R Z3077 u59 59),Z3970⟩,⟨(R u71 Z1139 71),(R Z2195 u59 59),Z3300,Z4046⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1479 u89 89) u125 125),(R (R (R u114 Z2593 114) u118 118) u122 122),Z3618⟩,⟨(R u7 Z697 7),Z1612,Z2811,Z3900⟩,⟨Z942,(R Z1952 u118 118),(R (R Z3207 u122 122) u125 125),Z3988⟩,⟨Z1193,(R u106 Z2263 106),Z3317,(R Z4080 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4104 u109 109),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1371 u89 89) u123 123),(R u106 Z2367 106),Z3385⟩,⟨Z480,Z1522,Z2657,Z3735⟩,⟨Z755,(R u114 Z1731 114),Z2844,Z3933⟩,⟨Z1004,Z2011,Z3266,Z4012⟩⟩,⟨⟨⟨Z189,(R Z4132 u109 109),Z189,Z189⟩,(R u90 Z1403 90),Z2396,Z3469⟩,⟨Z574,Z1546,(R u114 Z2687 114),Z3803⟩,⟨(R u65 Z824 65),Z1821,Z2895,Z3954⟩,⟨(R u70 Z1091 70),(R u106 (R u105 Z2144 105) 106),Z3282,Z4031⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4156,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1420,Z2475,Z3574⟩,⟨(R u6 Z648 6),Z1572,(R u54 Z2755 54),Z3864⟩,⟨Z902,Z1905,(R (R Z3099 u122 122) u123 123),Z3974⟩,⟨(R u71 Z1148 71),Z2229,Z3304,Z4065⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1484,(R (R Z2616 u49 49) u59 59),Z3633⟩,⟨(R u71 Z714 71),Z1620,Z2815,Z3906⟩,⟨Z949,(R u7 Z1967 7),(R (R Z3232 u59 59) u61 61),Z3992⟩,⟨Z1207,Z2267,Z3328,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4109,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1375,(R u106 Z2372 106),Z3403⟩,⟨Z490,Z1531,Z2667,Z3759⟩,⟨Z763,Z1748,Z2849,Z3938⟩,⟨Z1041,Z2022,Z3270,Z4017⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4137 u109 109),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1407,Z2416,Z3495⟩,⟨Z579,Z1552,Z2691,Z3826⟩,⟨(R (R Z870 u26 26) u50 50),Z1826,(R Z2908 u118 118),(R Z3960 u107 107)⟩,⟨(R Z1105 u118 118),(R u106 (R u105 Z2152 105) 106),Z3292,Z4036⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4160,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1450 u25 25) u61 61),Z2485,Z3579⟩,⟨(R u70 Z668 70),Z1578,(R u54 Z2767 54),Z3880⟩,⟨Z916,(R u6 Z1918 6),(R Z3104 u122 122),Z3978⟩,⟨(R u71 Z1155 71),Z2233,Z3308,Z4071⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u90 Z1508 90),Z2627,Z3656⟩,⟨(R u71 Z723 71),Z1629,Z2820,Z3915⟩,⟨Z973,(R u7 Z1978 7),(R (R Z3237 u59 59) u61 61),(R Z3998 u109 109)⟩,⟨(R u90 Z1306 90),Z2291,Z3337,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4123 u107 107) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1383,Z2383,Z3433⟩,⟨(R (R Z522 u73 73) u107 107),Z1537,(R u114 Z2677 114),Z3763⟩,⟨Z784,Z1763,Z2858,Z3943⟩,⟨(R Z1054 u69 69),Z2035,Z3274,(R Z4022 u107 107)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4142,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u90 Z1412 90),Z2435,Z3510⟩,⟨(R Z601 u5 5),Z1563,(R u54 Z2703 54),Z3831⟩,⟨(R u114 Z878 114),Z1850,(R u58 (R u57 Z2947 57) 58),Z3964⟩,⟨(R u7 Z1127 7),(R (R Z2191 u41 41) u59 59),Z3296,Z4042⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4164,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1456,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122),Z3614⟩,⟨(R u70 Z679 70),Z1587,Z2807,Z3884⟩,⟨Z929,(R u70 Z1940 70),(R u54 Z3178 54),Z3982⟩,⟨Z1172,Z2243,Z3312,Z4075⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u90 Z1512 90),(R Z2645 u123 123),Z3670⟩,⟨(R u71 Z730 71),Z1637,Z2833,(R Z3922 u109 109)⟩,⟨Z977,(R u71 Z1994 71),Z3257,Z4004⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2329,Z3372,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z4100,Z35,Z35⟩,(R (R Z1346 u25 25) u59 59),Z2339,Z3380⟩,⟨(R u106 (R u90 Z466 90) 106),(R u90 Z1518 90),Z2654,Z3721⟩,⟨Z749,(R u1 Z1653 1),Z2840,Z3929⟩,⟨Z1001,(R u71 Z2003 71),(R (R Z3263 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨Z161,(R Z4129 u107 107),Z161,Z161⟩,Z1394,Z2393,Z3446⟩,⟨Z551,Z1543,(R u114 Z2684 114),Z3789⟩,⟨(R u1 Z795 1),Z1799,Z2884,Z3950⟩,⟨(R u54 (R u6 Z1077 6) 54),Z2059,Z3279,Z4028⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4153,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u90 Z1417 90),Z2463,Z3539⟩,⟨(R u6 Z641 6),Z1569,(R (R (R Z2748 u113 113) u118 118) u125 125),Z3861⟩,⟨Z898,(R Z1875 u5 5),Z3096,Z3971⟩,⟨(R u71 Z1142 71),(R (R Z2196 u41 41) u59 59),Z3301,Z4047⟩⟩,⟨⟨Z315,(R (R Z1480 u89 89) u125 125),Z2594,Z3619⟩,⟨(R u7 Z703 7),Z1613,Z2812,Z3901⟩,⟨Z945,Z1958,(R (R Z3208 u118 118) u125 125),Z3989⟩,⟨Z1198,(R u106 Z2264 106),Z3319,(R Z4081 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4105,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1372 u89 89) u123 123),(R u106 Z2368 106),Z3386⟩,⟨Z481,Z1523,Z2664,Z3737⟩,⟨Z758,(R u114 (R u106 Z1733 106) 114),Z2845,Z3934⟩,⟨Z1019,Z2016,Z3267,Z4013⟩⟩,⟨⟨⟨Z190,(R Z4134 u109 109),Z190,Z190⟩,(R u90 Z1404 90),Z2398,Z3472⟩,⟨Z575,Z1547,(R u114 Z2688 114),Z3816⟩,⟨(R u65 Z830 65),Z1823,Z2904,Z3955⟩,⟨(R u70 Z1095 70),(R u106 (R u105 Z2145 105) 106),Z3283,Z4033⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4157,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1421,Z2482,Z3575⟩,⟨(R u70 Z661 70),Z1573,(R u54 Z2756 54),Z3866⟩,⟨Z903,(R u6 Z1909 6),(R (R Z3100 u122 122) u123 123),Z3975⟩,⟨(R u71 Z1150 71),Z2230,Z3305,(R Z4067 u107 107)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1485,(R (R Z2618 u49 49) u59 59),Z3652⟩,⟨(R u71 Z717 71),Z1621,Z2817,Z3910⟩,⟨Z950,(R u7 Z1971 7),(R (R Z3233 u59 59) u61 61),(R Z3995 u107 107)⟩,⟨Z1210,Z2268,Z3331,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4110,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1380,(R u106 Z2374 106),Z3412⟩,⟨Z493,Z1534,(R u114 Z2674 114),Z3760⟩,⟨Z775,Z1751,Z2850,Z3940⟩,⟨Z1048,Z2025,Z3271,Z4018⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4138 u109 109),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1408,Z2418,Z3501⟩,⟨Z590,Z1555,Z2693,Z3828⟩,⟨(R u90 Z873 90),Z1847,(R Z2909 u118 118),(R Z3961 u109 109)⟩,⟨(R u7 Z1116 7),(R u106 Z2158 106),Z3293,(R Z4038 u107 107)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4161,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1451 u25 25) u61 61),Z2486,Z3591⟩,⟨(R u70 Z670 70),Z1579,(R u54 Z2768 54),Z3881⟩,⟨Z924,(R u54 (R u6 Z1921 6) 54),Z3158,Z3979⟩,⟨(R u71 Z1156 71),Z2240,Z3309,Z4072⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1509,(R (R Z2641 u113 113) u123 123),Z3658⟩,⟨(R u71 Z726 71),Z1634,Z2821,Z3916⟩,⟨Z974,(R u71 Z1988 71),Z3245,Z3999⟩,⟨(R u90 Z1309 90),(R (R Z2297 u41 41) u61 61),Z3339,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4124 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1384,Z2385,Z3434⟩,⟨(R (R Z526 u73 73) u107 107),Z1538,Z2678,Z3764⟩,⟨Z786,Z1778,Z2859,Z3944⟩,⟨(R u6 Z1065 6),Z2045,Z3275,(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4143,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u90 Z1413 90),Z2456,Z3512⟩,⟨(R Z602 u5 5),Z1564,(R u54 Z2704 54),Z3854⟩,⟨(R u114 (R u90 Z880 90) 114),Z1851,Z3052,Z3967⟩,⟨(R u7 Z1129 7),(R Z2192 u41 41),Z3297,Z4043⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4165,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1468,(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122),Z3615⟩,⟨(R u7 Z688 7),Z1595,Z2808,Z3885⟩,⟨Z933,(R u70 Z1944 70),Z3200,Z3985⟩,⟨Z1178,(R u106 Z2260 106),Z3313,Z4076⟩⟩,⟨⟨Z421,(R u90 Z1513 90),(R (R Z2646 u113 113) u123 123),Z3696⟩,⟨(R u71 Z732 71),Z1638,Z2834,Z3923⟩,⟨Z982,(R u71 Z1997 71),(R (R Z3258 u123 123) u125 125),Z4005⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2331,Z3373,Z4096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
