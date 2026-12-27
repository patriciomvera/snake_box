import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2452270 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 1396180759832092694) (lf 1728707) (lf 17248886961)) (node (node (lf 10537312403) (lf 15302008932) (lf 10537312403) (lf 10537312403)) (lf 139101174472891) (lf 68725987057749) (lf 17114816731)) (node (node (lf 14832345237) (lf 138552693194836) (lf 14832345237) (lf 14832345237)) (lf 141300197728441) (lf 12986944727638820388896) (lf 17249050817)) (node (lf 97318121824393) (lf 120410282221763) (lf 1621361843598295080) (lf 3350935))) (node (node (node (lf 237585) (lf 1106053) (lf 237585) (lf 237585)) (lf 35737953558569) (lf 12544200349672429617172) (lf 2056419)) (node (node (lf 1499287) (lf 125355600674856) (lf 1499287) (lf 1499287)) (lf 9298023808193998979228) (lf 123709890928845) (lf 139104664527069)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (lf 15235375299) (lf 15369789635) (lf 3178765)) (node (lf 12819243183) (lf 14832738507) (lf 15638241449) (lf 3277139))) (node (node (node (lf 148439304486928) (lf 1105937) (lf 148439304486928) (lf 148439304486928)) (lf 16711622839) (lf 122059885166742) (lf 16443416757)) (node (node (lf 101165137297544) (lf 12483739702) (lf 101165137297544) (lf 101165137297544)) (lf 140200686117023) (lf 53332690034719) (lf 14093884496544902398014)) (node (lf 15100813469) (lf 8412670172895966150788) (lf 134706081079461) (lf 3277079)) (node (lf 12953460909) (lf 7449731147) (lf 16980484301) (lf 3440993))) (node (node (node (lf 1187977) (lf 11275477032) (lf 1187977) (lf 1187977)) (lf 1126004373065261234) (lf 138003676356763) (lf 140754200461544)) (node (node (lf 1946378261) (lf 16644522104) (lf 1946378261) (lf 1946378261)) (lf 35738356260897) (lf 17114587355) (lf 1153061708313116862)) (node (lf 819750800968704134) (lf 14027382921) (lf 131407277777095) (lf 3424565)) (node (lf 1387141674337476628) (lf 1513254010252525584) (lf 140203773452463) (lf 3457387)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 105015642841239) (lf 1744981) (lf 1071986469257216176)) (node (node (lf 12147990677) (lf 16644186232) (lf 12147990677) (lf 12147990677)) (lf 139100906021037) (lf 68725718556749) (lf 68726792364093)) (node (node (lf 4228128799) (lf 126458467762266) (lf 4228128799) (lf 4228128799)) (lf 7121298999747529801888) (lf 141302345490641) (lf 17248821441)) (node (lf 8560081976655523119240) (lf 119860459299010) (lf 128108608659625) (lf 3522881))) (node (node (node (lf 1286289) (lf 12080685108) (lf 1286289) (lf 1286289)) (lf 66524816023605) (lf 990909030104334484) (lf 1859763)) (node (node (lf 12282224791) (lf 139649252048936) (lf 12282224791) (lf 12282224791)) (lf 69823350956063) (lf 139103322218653) (lf 9445872513900345131228)) (node (node (lf 14966579351) (lf 138555109113976) (lf 14966579351) (lf 14966579351)) (lf 178126521466949) (lf 1603340847951945796) (lf 3293453)) (node (lf 16040583343) (lf 15906513101) (lf 16712016041) (lf 3490133))) (node (node (node (lf 1302663) (lf 12214919222) (lf 1302663) (lf 1302663)) (lf 12416622761) (lf 52233044189259) (lf 8121147447)) (node (node (lf 50029859676187) (lf 123157516910646) (lf 50029859676187) (lf 50029859676187)) (lf 140200551866543) (lf 69825364451359) (lf 141304358985967)) (node (lf 99517413531813) (lf 1630403) (lf 9003074085041039229092) (lf 3178785)) (node (lf 12550840499) (lf 14027448523) (lf 1135037413527748780) (lf 3391845))) (node (node (node (lf 10134659219) (lf 12215001142) (lf 10134659219) (lf 10134659219)) (lf 1126004372998078618) (lf 9224371956933029609626) (lf 140754200363192)) (node (node (lf 6241394717) (lf 119859653066816) (lf 6241394717) (lf 6241394717)) (lf 11806208975238779568160) (lf 17114587343) (lf 141304359002337)) (node (lf 1384489) (lf 15637979273) (lf 127008828350631) (lf 3359031)) (node (lf 103915996881045) (lf 15101206733) (lf 16040960209) (lf 3391859)))) (node (node (node (node (lf 1351813) (lf 3539325) (lf 1351813) (lf 1351813)) (lf 855785096552530070) (lf 46734814781461) (lf 1007735)) (node (node (lf 7822230220957683957892) (lf 17046839422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139101174472885) (lf 123709890977997) (lf 14020088513050138345532)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (lf 9445602264933327044768) (lf 141302345474209) (lf 3416479)) (node (lf 11879686309) (lf 7315497035) (lf 16712016103) (lf 3162439))) (node (node (node (lf 1417349) (lf 14228168788) (lf 1417349) (lf 1417349)) (lf 101717107974313) (lf 1098999269653250196) (lf 16712114405)) (node (node (lf 10805764233) (lf 116560312827956) (lf 10805764233) (lf 10805764233)) (lf 106115691405495) (lf 8265136760400524181660) (lf 9335178535360133824700)) (node (lf 53330676293663) (lf 15369543875) (lf 195720318328900) (lf 3244303)) (node (lf 167130062790672) (lf 8707854109071898132676) (lf 1941613) (lf 3440987))) (node (node (node (lf 1695903) (lf 14630838362) (lf 1695903) (lf 1695903)) (lf 136902151184553) (lf 104576584825608357357895706) (lf 2039929)) (node (node (lf 120409073885339) (lf 138550679928886) (lf 120409073885339) (lf 120409073885339)) (lf 7084410014100092207262) (lf 140202833862875) (lf 141304358756543)) (node (lf 810742502202318980) (lf 1892551) (lf 9003074085041038983332) (lf 3424553)) (node (lf 12550824083) (lf 13893198023) (lf 8523735119) (lf 3359079))) (node (node (node (lf 10403111059) (lf 12886089792) (lf 10403111059) (lf 10403111059)) (lf 68723839311901) (lf 53332555817045) (lf 1024123)) (node (node (lf 10805813403) (lf 136352327729216) (lf 10805813403) (lf 10805813403)) (lf 106115691421881) (lf 53332690051161) (lf 141304358969537)) (node (lf 1333122668064743432) (lf 127556637982856) (lf 1044962122311188646) (lf 3522871)) (node (lf 9002839869819446395028) (lf 1728595) (lf 16040927409) (lf 3252619)))) (node (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (lf 1515577) (lf 51132995510293) (lf 2056437)) (node (node (lf 12282159251) (lf 105564391079976) (lf 12282159251) (lf 12282159251)) (lf 139100905971869) (lf 139103053766869) (lf 139105067180253)) (node (node (lf 10805829787) (lf 139653010145376) (lf 10805829787) (lf 10805829787)) (lf 15235326147) (lf 9445746397716005126304) (lf 3547567)) (node (lf 15906218149) (lf 7315497029) (lf 1908965) (lf 3195211))) (node (node (node (lf 1679533) (lf 15436128358) (lf 1679533) (lf 1679533)) (lf 12953526455) (lf 122059885166742) (lf 16980549845)) (node (node (lf 12416458889) (lf 126455917625396) (lf 12416458889) (lf 12416458889)) (lf 106115691372719) (lf 9298167940976408625308) (lf 69826975227967)) (node (lf 12953329823) (lf 14295867589) (lf 125909316706469) (lf 3195157)) (node (lf 11879702697) (lf 6376005711) (lf 68726792429645) (lf 3318163))) (node (node (node (lf 139273) (lf 16644104312) (lf 139273) (lf 139273)) (lf 105016045559963) (lf 138003676373211) (lf 1693419988264353848)) (node (node (lf 120409073868947) (lf 14631256154) (lf 120409073868947) (lf 120409073868947)) (lf 9371810785588483047582) (lf 15101321375) (lf 140203773386943)) (node (lf 100617059377319) (lf 15503843527) (lf 1612353544764842054) (lf 3211569)) (node (lf 169328817668149) (lf 16040714439) (lf 16040911023) (lf 3539303))) (node (node (node (lf 1220629) (lf 14630920282) (lf 1220629) (lf 1220629)) (lf 1423205656064065564) (lf 68725718605909) (lf 1007707)) (node (node (lf 10805813397) (lf 123159530176596) (lf 10805813397) (lf 10805813397)) (lf 141300197744817) (lf 12986944728738600517712) (lf 17249050873)) (node (lf 101716168335525) (lf 6107537483) (lf 66527500755045) (lf 3277117)) (node (lf 1396180759832100919) (lf 14698586323) (lf 15906709681) (lf 3449251))))) (node (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 105015777091763) (lf 1728659) (lf 15638077617)) (node (node (lf 12147925139) (lf 15435874321) (lf 12147925139) (lf 12147925139)) (lf 103916399665325) (lf 53332555767837) (lf 17114816699)) (node (node (lf 14832607389) (lf 139652204838996) (lf 14832607389) (lf 14832607389)) (lf 106115557105825) (lf 123710025212113) (lf 141304224555201)) (node (lf 128105521160359) (lf 120410416439491) (lf 15638257893) (lf 3375425))) (node (node (node (lf 630801) (lf 1089553) (lf 630801) (lf 630801)) (lf 66524816023607) (lf 134705007206597) (lf 2056403)) (node (node (lf 100615985488019) (lf 126455112319016) (lf 100615985488019) (lf 100615985488019)) (lf 1564735) (lf 139103322218709) (lf 139104664527037)) (node (node (lf 12819095707) (lf 136354877866086) (lf 12819095707) (lf 12819095707)) (lf 8338874188302428700867) (lf 15504007363) (lf 3195149)) (node (lf 16040468655) (lf 15906480331) (lf 2040041) (lf 3375445))) (node (node (node (lf 1302673) (lf 1187975) (lf 1302673) (lf 1302673)) (lf 106115288703145) (lf 66526963769429) (lf 9298276040562678857908)) (node (node (lf 101165808402568) (lf 105565330604086) (lf 101165808402568) (lf 101165808402568)) (lf 105015911309487) (lf 69825498701903) (lf 14093884496544365527102)) (node (lf 123708011454621) (lf 1630279) (lf 130307497435301) (lf 3195163)) (node (lf 12953460905) (lf 6375989319) (lf 16980484269) (lf 3490145))) (node (node (node (lf 1319057) (lf 12080021521) (lf 1319057) (lf 1319057)) (lf 9224227824150620029082) (lf 9224371956933029675210) (lf 1153058410180968632)) (node (node (lf 4093878299) (lf 16912957564) (lf 4093878299) (lf 4093878299)) (lf 35738356228129) (lf 14967070879) (lf 1148555359906676926)) (node (lf 1035923583082487942) (lf 15637995657) (lf 128108608413863) (lf 3473717)) (node (lf 103916265447589) (lf 15101206735) (lf 1144045712428351662) (lf 3285391)))) (node (node (node (node (lf 106662426886276) (lf 3441021) (lf 106662426886276) (lf 106662426886276)) (lf 100617327796375) (lf 48933972369429) (lf 1153052362329948336)) (node (node (lf 14295474325) (lf 16912449553) (lf 14295474325) (lf 14295474325)) (lf 139100906021021) (lf 68725718556701) (lf 1711436586065690716)) (node (node (lf 6375612447) (lf 136354072559706) (lf 6375612447) (lf 6375612447)) (lf 9445602264933595545776) (lf 123710025113761) (lf 9482770506747171569856)) (node (lf 8560118005452542083208) (lf 119860593516738) (lf 16712016103) (lf 3547567))) (node (node (node (lf 1417361) (lf 12214902838) (lf 1417361) (lf 1417361)) (lf 66524279119913) (lf 1098999269653364884) (lf 1728691)) (node (node (lf 10805764245) (lf 100067638165556) (lf 10805764245) (lf 10805764245)) (lf 69823216672799) (lf 139103053717709) (lf 9445872513900345131196)) (node (node (lf 14966841503) (lf 139654620758136) (lf 14966841503) (lf 14966841503)) (lf 178127595208773) (lf 195720318353509) (lf 3326221)) (node (lf 1071961176731410598) (lf 14832738501) (lf 7449976907) (lf 3178841))) (node (node (node (lf 1433735) (lf 1523847) (lf 1433735) (lf 1433735)) (lf 136901614280873) (lf 52232909905995) (lf 8523800679)) (node (node (lf 155033153011739) (lf 125356540198966) (lf 155033153011739) (lf 155033153011739)) (lf 140200551866527) (lf 12913153249393756454942) (lf 141304358985951)) (node (lf 125905692598437) (lf 15503777987) (lf 8707908163813707907236) (lf 3211553)) (node (lf 12148170899) (lf 14027448519) (lf 1957999) (lf 3424613))) (node (node (node (lf 10403094675) (lf 1523729) (lf 10403094675) (lf 10403094675)) (lf 1548349) (lf 9224362949183415074970) (lf 1153058410180968632)) (node (node (lf 4093878293) (lf 123158187999296) (lf 4093878293) (lf 4093878293)) (lf 11806208975238779502624) (lf 17114587295) (lf 141304359002305)) (node (lf 1333096279248805896) (lf 127557309087940) (lf 131407143297191) (lf 3408183)) (node (lf 6936804533563976614036) (lf 1712333) (lf 16040960177) (lf 3424627)))) (node (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (lf 828762948696850582) (lf 51133264076869) (lf 974931)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (lf 139101174472877) (lf 139103322218715) (lf 1711436585126035516)) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (lf 9445602263833815416992) (lf 1153045214564942032) (lf 3449251)) (node (lf 12685025453) (lf 5436448837) (lf 136904835915945) (lf 3227975))) (node (node (node (lf 1679493) (lf 14630821978) (lf 1679493) (lf 1679493)) (lf 12416639157) (lf 14161600663) (lf 16712114389)) (node (node (lf 12416458903) (lf 119858847760436) (lf 12416458903) (lf 12416458903)) (lf 106115691405487) (lf 9298167940976811344028) (lf 9445872510601273245884)) (node (lf 53330676293661) (lf 117111747289283) (lf 130307766132963) (lf 3260687)) (node (lf 106114751783085) (lf 1695823) (lf 8389501029) (lf 3490139))) (node (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (lf 16711688377) (lf 104576584816600607743361050) (lf 66527500640313)) (node (node (lf 102815008776339) (lf 139650191573046) (lf 102815008776339) (lf 102815008776339)) (lf 9371810785588751548590) (lf 123710025195679) (lf 140204578824415)) (node (lf 1026915284316102788) (lf 13893165251) (lf 1892455) (lf 3457321)) (node (lf 837769598330101906) (lf 14966972619) (lf 69826438291535) (lf 3408231))) (node (node (node (lf 12013756563) (lf 14227767313) (lf 12013756563) (lf 12013756563)) (lf 68723570810909) (lf 68725987057755) (lf 8389615707)) (node (node (lf 10537361557) (lf 138551351017536) (lf 10537361557) (lf 10537361557)) (lf 141300197744829) (lf 53332690051105) (lf 17249067233)) (node (lf 10920940896786848227336) (lf 127557309087880) (lf 1071984270166769830) (lf 3178813)) (node (lf 9002857884217955877012) (lf 6107603027) (lf 17248936145) (lf 3375481)))) (node (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (lf 35737953558581) (lf 12544200349672429731908) (lf 2007267)) (node (node (lf 1237139) (lf 116559507521576) (lf 1237139) (lf 1237139)) (lf 7084401006900703232156) (lf 121510733455517) (lf 141304224719069)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (lf 13624729795) (lf 1153045214564843680) (lf 3383707)) (node (lf 15906349229) (lf 7315628109) (lf 15638241449) (lf 3178833))) (node (node (node (lf 918828892453732484) (lf 16644087928) (lf 918828892453732484) (lf 918828892453732484)) (lf 136902151184567) (lf 14899888278) (lf 16980549813)) (node (node (lf 828750302433935496) (lf 136351522422836) (lf 828750302433935496) (lf 828750302433935496)) (lf 106115691372703) (lf 1826911) (lf 69826438225983)) (node (lf 15100813471) (lf 15369609413) (lf 134705812644037) (lf 3227925)) (node (lf 12953460911) (lf 7449747535) (lf 16980484325) (lf 3342687))) (node (node (node (lf 270353) (lf 16912539772) (lf 270353) (lf 270353)) (lf 103916399648923) (lf 122610379350171) (lf 13872496543862660726840)) (node (node (lf 837756402579759250) (lf 15033909344) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371806279240076607646) (lf 140202833862863) (lf 1153061709118554334)) (node (lf 127005338443943) (lf 14027382981) (lf 13208400242012188368966) (lf 3309873)) (node (lf 1387141674337476628) (lf 16040845519) (lf 17114718415) (lf 3228009))) (node (node (node (lf 46732801187861) (lf 15033171985) (lf 46732801187861) (lf 46732801187861)) (lf 106115557187765) (lf 68725718605901) (lf 17114833147)) (node (node (lf 12684894365) (lf 125358553464916) (lf 12684894365) (lf 12684894365)) (lf 141300197744801) (lf 12986944728738600517664) (lf 141304224751841)) (node (lf 92919941079177) (lf 6107553867) (lf 57731273498665) (lf 3309885)) (node (lf 11437512784544570728470) (lf 14295916739) (lf 17248919761) (lf 3473785))))) (node (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 101717107859607) (lf 14698569923) (lf 1153052362330144976)) (node (node (lf 14295408787) (lf 15436226662) (lf 14295408787) (lf 14295408787)) (lf 103916399665309) (lf 68725987057741) (lf 16846119099)) (node (node (lf 8117414157133615939732) (lf 123159932829786) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197728433) (lf 141302345490653) (lf 17249018081)) (node (lf 128104447402121) (lf 113263389532354) (lf 136904835916005) (lf 3408193))) (node (node (node (lf 630813) (lf 1187973) (lf 630813) (lf 630813)) (lf 66524279136297) (lf 121510330671253) (lf 2056371)) (node (node (lf 10671546515) (lf 136350717116456) (lf 10671546515) (lf 10671546515)) (lf 35738356211743) (lf 123709890928797) (lf 139104664395965)) (node (node (lf 14966579355) (lf 138553901154406) (lf 14966579355) (lf 14966579355)) (lf 1613893) (lf 126459139875010) (lf 3244301)) (node (lf 12819226791) (lf 14027432133) (lf 16712016041) (lf 3391829))) (node (node (node (lf 1433745) (lf 11275395112) (lf 1433745) (lf 1433745)) (lf 12953526453) (lf 189122443157588) (lf 8523817079)) (node (node (lf 101165808386184) (lf 116560447045686) (lf 101165808386184) (lf 101165808386184)) (lf 105015911309471) (lf 69825498701855) (lf 14093884494345342271550)) (node (lf 15101075617) (lf 21878128711) (lf 134705543946405) (lf 3277083)) (node (lf 7084346957107568115856) (lf 7449731143) (lf 139104127590605) (lf 3514795))) (node (node (node (lf 1450129) (lf 12080783412) (lf 1450129) (lf 1450129)) (lf 1126004373065261210) (lf 8191345281055680184474) (lf 140754200461496)) (node (node (lf 2214830101) (lf 17047175294) (lf 2214830101) (lf 2214830101)) (lf 35738221944865) (lf 140202699612367) (lf 141304359002361)) (node (lf 1035927981128999046) (lf 15638077637) (lf 131407143526599) (lf 3506485)) (node (lf 103916265447573) (lf 1712335) (lf 16040960233) (lf 3482023)))) (node (node (node (node (lf 1122437) (lf 3473789) (lf 1122437) (lf 1122437)) (lf 105015642742935) (lf 51132995625029) (lf 1153052362061512880)) (node (node (lf 14295670933) (lf 16912621692) (lf 14295670933) (lf 14295670933)) (lf 106115557138605) (lf 105180088500219139439820828) (lf 1711436586065690684)) (node (node (lf 4228112411) (lf 138553095848026) (lf 4228112411) (lf 4228112411)) (lf 9445602264933595545760) (lf 141302345490593) (lf 3219847)) (node (lf 8560118009301034123400) (lf 1679437) (lf 1908967) (lf 3178821))) (node (node (node (lf 1679505) (lf 1523845) (lf 1679505) (lf 1679505)) (lf 66524816023593) (lf 1098995421161226388) (lf 1126034062429536434)) (node (node (lf 10134659209) (lf 12483723316) (lf 10134659209) (lf 10134659209)) (lf 1432179870104207390) (lf 139103053717661) (lf 9445872513900345000124)) (node (node (lf 8191210140627843104918) (lf 139654889193596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13758931139) (lf 1603340847951945796) (lf 3162383)) (node (lf 1450033) (lf 15906480325) (lf 909421) (lf 3359067))) (node (node (node (lf 1695879) (lf 12886007872) (lf 1695879) (lf 1695879)) (lf 16711622837) (lf 104576584825608357357961290) (lf 8523800631)) (node (node (lf 102815008792731) (lf 126456051843126) (lf 102815008792731) (lf 102815008792731)) (lf 140200551833775) (lf 15101321435) (lf 141304358887647)) (node (lf 125906229469349) (lf 1695943) (lf 9003056068993060733092) (lf 3277089)) (node (lf 12550856883) (lf 14966989007) (lf 8523735143) (lf 3457381))) (node (node (node (lf 12013707411) (lf 1523857) (lf 12013707411) (lf 12013707411)) (lf 35738221977629) (lf 9224371956382669815962) (lf 2056315)) (node (node (lf 6241361941) (lf 125357211287616) (lf 6241361941) (lf 6241361941)) (lf 11806208975238511067168) (lf 9371954918371161129118) (lf 17249067257)) (node (lf 1333122668064800809) (lf 114362498449544) (lf 1071984270166999238) (lf 3424567)) (node (lf 9002857885867424759972) (lf 15101206733) (lf 17248936169) (lf 3506547)))) (node (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (lf 855785096552431766) (lf 51133264076821) (lf 1007699)) (node (node (lf 18656509975) (lf 100066832859176) (lf 18656509975) (lf 18656509975)) (lf 139101174472861) (lf 123709890977949) (lf 141304224768237)) (node (node (lf 6375858207) (lf 136354475212896) (lf 6375858207) (lf 6375858207)) (lf 13356277955) (lf 1013431976714698912) (lf 3482023)) (node (lf 15906250925) (lf 7315529805) (lf 15638257833) (lf 3342663))) (node (node (node (lf 1417373) (lf 15033475168) (lf 1417373) (lf 1417373)) (lf 136901614297269) (lf 14966907031) (lf 16712114357)) (node (node (lf 12416376969) (lf 123157382692916) (lf 12416376969) (lf 12416376969)) (lf 106115691405471) (lf 9298167940976811278492) (lf 2089087)) (node (lf 10625612834976808796176) (lf 125907840311491) (lf 128108474425541) (lf 3293455)) (node (lf 11879702701) (lf 5436465227) (lf 7315693645) (lf 3178845))) (node (node (node (lf 927837191354318982) (lf 15301927012) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622825) (lf 104576584825607806998102042) (lf 1693419988264484952)) (node (node (lf 120407194820755) (lf 12886425664) (lf 120407194820755) (lf 120407194820755)) (lf 9371810785588751548574) (lf 15101321423) (lf 140204578824383)) (node (lf 1026919682362613892) (lf 127007486173379) (lf 13208400242012188368966) (lf 3522857)) (node (lf 1482805) (lf 16040714443) (lf 17114718439) (lf 3424615))) (node (node (node (lf 14161240211) (lf 14228267092) (lf 14161240211) (lf 14161240211)) (lf 1423172670715232284) (lf 53332555816989) (lf 1040507)) (node (node (lf 12684861595) (lf 139650862661696) (lf 12684861595) (lf 12684861595)) (lf 141300197744825) (lf 53332690018337) (lf 17249067201)) (node (lf 10920940896786848227336) (lf 127557309071496) (lf 1071983720075411622) (lf 3195197)) (node (lf 9002857885867424645268) (lf 185823505580115) (lf 17248919785) (lf 3408249)))) (node (node (node (node (lf 17716871177) (lf 3506559) (lf 17716871177) (lf 17716871177)) (lf 31339772813353) (lf 12544200349672429731860) (lf 2007251)) (node (node (lf 12282224791) (lf 119858042454056) (lf 12282224791) (lf 12282224791)) (lf 9298023808194401632412) (lf 139103053766861) (lf 141304224653533)) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (lf 15235342531) (lf 1153045214430625952) (lf 3211529)) (node (lf 1062952877965025444) (lf 14027432139) (lf 16712016101) (lf 3211601))) (node (node (node (lf 253969) (lf 16912523388) (lf 253969) (lf 253969)) (lf 12416639145) (lf 14094483606) (lf 16443547861)) (node (node (lf 87970997764232) (lf 138550545711156) (lf 87970997764232) (lf 87970997764232)) (lf 140200686117047) (lf 53332690034767) (lf 14093884496544902529118)) (node (lf 123708011454623) (lf 15369674949) (lf 128108474179749) (lf 3277077)) (node (lf 106114751766697) (lf 5302214727) (lf 15906676941) (lf 3375457))) (node (node (node (lf 401425) (lf 17046757502) (lf 401425) (lf 401425)) (lf 105015911276699) (lf 121510733439131) (lf 1693419987324829752)) (node (node (lf 981871590655615122) (lf 15302344804) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581121) (lf 140202833862815) (lf 1153061709118554302)) (node (lf 127005875314855) (lf 15637995717) (lf 1612353545167495238) (lf 3375413)) (node (lf 169328549208084) (lf 8781650092566125297862) (lf 17114718383) (lf 3359083))) (node (node (node (lf 151736094523413) (lf 15033573472) (lf 151736094523413) (lf 151736094523413)) (lf 106115557187757) (lf 68725718605853) (lf 16980599003)) (node (node (lf 14832378013) (lf 126458065109076) (lf 14832378013) (lf 14832378013)) (lf 106115557171377) (lf 12986944728738600452128) (lf 141304224751809)) (node (lf 128104447402149) (lf 1486237360290627659) (lf 66527500754985) (lf 3162431)) (node (lf 1396180759429439510) (lf 14295916691) (lf 17248919729) (lf 3506553))))) (node (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (lf 105015642841255) (lf 14698569875) (lf 1153052362330144944)) (node (node (lf 117110136283283) (lf 16643981329) (lf 117110136283283) (lf 117110136283283)) (lf 139100906021045) (lf 68725987057693) (lf 2072701)) (node (node (lf 1302559) (lf 125358956118106) (lf 1302559) (lf 1302559)) (lf 141300197728417) (lf 123710025212065) (lf 17249018049)) (node (lf 6789194545579406164104) (lf 119860593524939) (lf 15638257893) (lf 3440961))) (node (node (node (lf 147339658625040) (lf 11275378728) (lf 147339658625040) (lf 147339658625040)) (lf 35737953542185) (lf 1098999269653364932) (lf 1859795)) (node (node (lf 12282159251) (lf 138549740404776) (lf 12282159251) (lf 12282159251)) (lf 69823350956087) (lf 139103322218701) (lf 139104127525053)) (node (node (lf 12819095703) (lf 139653412798566) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 1876069) (lf 3260685)) (node (lf 16040452263) (lf 14832771277) (lf 1908905) (lf 3424597))) (node (node (node (lf 1695889) (lf 12080701492) (lf 1695889) (lf 1695889)) (lf 136902151184565) (lf 1794139) (lf 8121147495)) (node (node (lf 1269787) (lf 119858981978166) (lf 1269787) (lf 1269787)) (lf 140200551866551) (lf 69825364451407) (lf 115457101795695841518534718)) (node (lf 8265006124671624773776) (lf 13893165251) (lf 9003074085041039229124) (lf 3522847)) (node (lf 12282405043) (lf 7449862223) (lf 139104127590573) (lf 3375461))) (node (node (node (lf 1712273) (lf 12214255633) (lf 1712273) (lf 1712273)) (lf 1126003273486450842) (lf 9224371956933029675162) (lf 136905574121656)) (node (node (lf 4093911069) (lf 116561118134336) (lf 4093911069) (lf 4093911069)) (lf 11806208975238779568176) (lf 140202699612319) (lf 17249067261)) (node (lf 1035927981531652230) (lf 14027366537) (lf 131407143526567) (lf 3522869)) (node (lf 134702859493557) (lf 15101206735) (lf 17248936173) (lf 3359091)))) (node (node (node (node (lf 1220741) (lf 3506557) (lf 1220741) (lf 1220741)) (lf 855785096552530086) (lf 51132995624981) (lf 1153051262549885104)) (node (node (lf 117110136348821) (lf 17046683665) (lf 117110136348821) (lf 117110136348821)) (lf 106115557138589) (lf 123709890978005) (lf 1711436586065559612)) (node (node (lf 6375596059) (lf 139652607492186) (lf 6375596059) (lf 6375596059)) (lf 9445602264933595480224) (lf 123709890896033) (lf 3350935)) (node (lf 8560118009301034107016) (lf 5167996997) (lf 15638257833) (lf 3195205))) (node (node (node (lf 1286277) (lf 12885991488) (lf 1286277) (lf 1286277)) (lf 106115288719541) (lf 9003002017000365523092) (lf 16980582645)) (node (node (lf 12416376981) (lf 105565196386356) (lf 12416376981) (lf 12416376981)) (lf 1432213955031851038) (lf 9298167940976811344076) (lf 9445872513899808129212)) (node (lf 1318945) (lf 14295802051) (lf 195720049893444) (lf 3211535)) (node (lf 167129056083984) (lf 15906611405) (lf 1630370142700273738) (lf 3391835))) (node (node (node (lf 1433759) (lf 14228185172) (lf 1433759) (lf 1433759)) (lf 12953526441) (lf 104576584825608357357961242) (lf 7986798647)) (node (node (lf 102814874558611) (lf 136351656640566) (lf 102814874558611) (lf 102814874558611)) (lf 140200551833759) (lf 123710025195727) (lf 141304358887615)) (node (lf 125906229502117) (lf 15503843527) (lf 9003074083391570215076) (lf 3408169)) (node (lf 12282388627) (lf 16040730831) (lf 7449927759) (lf 3539301))) (node (node (node (lf 14161191059) (lf 12885426193) (lf 14161191059) (lf 14161191059)) (lf 68723839311925) (lf 1810525) (lf 8523849851)) (node (node (lf 6241624093) (lf 126456722931776) (lf 6241624093) (lf 6241624093)) (lf 11806208974138999439392) (lf 1843297) (lf 141304358969569)) (node (lf 1333122667527872520) (lf 1044949476048404616) (lf 1071984270166999206) (lf 3473719)) (node (lf 9002857885867424759956) (lf 1843409) (lf 16040927441) (lf 3539315)))) (node (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (lf 855784546461073558) (lf 48933972254741) (lf 203417839386706)) (node (node (lf 10671546515) (lf 12483625000) (lf 10671546515) (lf 10671546515)) (lf 139100905971885) (lf 121510733455565) (lf 141304224768221)) (node (node (lf 86441664369572614550798358) (lf 138553498501216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 13624713411) (lf 1153045214564941984) (lf 3514795)) (node (lf 12684992677) (lf 6241755205) (lf 16712016101) (lf 3162443))) (node (node (node (lf 1679517) (lf 15301910628) (lf 1679517) (lf 1679517)) (lf 106115288719529) (lf 14899888326) (lf 16980549861)) (node (node (lf 10805747849) (lf 125356405981236) (lf 10805747849) (lf 10805747849)) (lf 140200686117051) (lf 9298154428528259072156) (lf 69827243532351)) (node (lf 123705863954589) (lf 125908377182403) (lf 130307497681093) (lf 3326223)) (node (lf 106114751783081) (lf 5436465223) (lf 8389501005) (lf 3277149))) (node (node (node (lf 1187857) (lf 15436144742) (lf 1187857) (lf 1187857)) (lf 9150449853405433594024) (lf 122610379350227) (lf 1693419988264484920)) (node (node (lf 120409073901723) (lf 14228602964) (lf 120409073901723) (lf 120409073901723)) (lf 9371810785588751483038) (lf 17114603743) (lf 140204578693311)) (node (lf 1026919682631049348) (lf 15503777987) (lf 1612353545167503463) (lf 3178801)) (node (lf 1387141674337476628) (lf 14966972615) (lf 16040911055) (lf 3457383))) (node (node (node (lf 7748434236364146507923) (lf 14630469649) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1423205656265465884) (lf 51133398294605) (lf 8523833435)) (node (node (lf 14832345243) (lf 119860995244116) (lf 14832345243) (lf 14832345243)) (lf 106115691323553) (lf 53332555800609) (lf 141304358772929)) (node (lf 97318121824421) (lf 1663051) (lf 1908841) (lf 3244349)) (node (lf 1499191) (lf 1745107) (lf 15906709713) (lf 3424633)))) (node (node (node (node (lf 1384585) (lf 3539327) (lf 1384585) (lf 1384585)) (lf 66524279136309) (lf 12544200348022960848916) (lf 2007219)) (node (node (lf 1302679) (lf 123156577386536) (lf 1302679) (lf 1302679)) (lf 9298010295745849426076) (lf 139103053766813) (lf 141304224522429)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 14161633475) (lf 15504023779) (lf 3227913)) (node (lf 11879702695) (lf 13758980293) (lf 136904835899561) (lf 3342673))) (node (node (node (lf 647185) (lf 17046741118) (lf 647185) (lf 647185)) (lf 136901614297257) (lf 14899789974) (lf 16443547829)) (node (node (lf 101165808402580) (lf 139650057355316) (lf 101165808402580) (lf 101165808402580)) (lf 140200686117039) (lf 69825498701915) (lf 14093884496544902529086)) (node (lf 12953329821) (lf 125908377247941) (lf 134706081079493) (lf 3227927)) (node (lf 11879686313) (lf 6375989323) (lf 15906676909) (lf 3408225))) (node (node (node (lf 663569) (lf 11274616849) (lf 663569) (lf 663569)) (lf 855787295844221082) (lf 122610245001371) (lf 141303956283577)) (node (node (lf 1286173) (lf 15436562534) (lf 1286173) (lf 1286173)) (lf 35738356260913) (lf 14967070927) (lf 1153061709118423230)) (node (lf 127005875364007) (lf 13356277897) (lf 128108608643271) (lf 3391797)) (node (lf 169328817643540) (lf 1712209) (lf 140203773452495) (lf 3391851))) (node (node (node (lf 151738242007061) (lf 15301640209) (lf 151738242007061) (lf 151738242007061)) (lf 106115557187741) (lf 53332555767885) (lf 16980598971)) (node (node (lf 12684861589) (lf 136353669906516) (lf 12684861589) (lf 12684861589)) (lf 106115557171361) (lf 12986944728738332016672) (lf 17249050849)) (node (lf 101716705222823) (lf 120410416455883) (lf 66527500738601) (lf 3277119)) (node (lf 11437512784544570728470) (lf 1794259) (lf 15906513073) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p2452270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14aa55cc5b30a552ade32a8ab58fe62ace38d8ab18fce185a556caad10d12abe55787fc94ff019453f4aaf8e2e1072556c2bd06212aae15b886c955309bc3474aa78c462502552c7630a552a8e18b839f06812a861fc846693eb18e43808a9f13aa17044fa4a9f8c721ab435584ad146928de1f68a36953b08dc54dc15d0319275614a89d495330ea41d28546952f0ffc1fb84b6952b08dc1074a8f951e2a4e25385c50d512a3e4fe8a8e9523050c2548516951f1aa435584a913a929661ac8a58951b0ebc01d84a90b912a2e2008357151215b422085d90bae02a402a4a8986ae15b42b885d902c12a1e1d58340950b17643064a7f805600b403385c90c1d29ee53d85c50b8e29fa541c51f0a992a0653d85c30b8229fe3ee803b14fb0a543564a7b8d521aac14987dc92eb046c093830e8fbb127c4ba46918d22201438d87dd0fce16bc225861694f3176c1f2860c94ef0af433d86de94eb093c0a280c294e70a440f74a71869e15b2537c58d0add29b633b86c092c703f41d7896294d7070c1854a6986621532533c98d0ca9299633b8a4a94c7183c0d1860494c30d3421e4a5f8c56084252ec4d514b70d3421f4a598bae15b252bc9cf0fe929560cb803a94a718d4126866494a3273c2104a4f8d1629364e488049497193415386c09493269c3e3477f80820ab439987e30efd1dd64018774943f0ee450f4a4786a20dca522c24313b51eee0e4827b03d91cde3dd870f80821c3c39b4a1b87fe286a521c64b0ba61af2520c2350ccd28fe06c8268947b16f401d4a3b85221ab23aac7190ea91d463fc8750946727243e341e183c228cc3474a398b82183a51bc5bd0c1d28d62e0896293cb0af44f24a3392961d82504c2b1141128c60ae856e945f28643a74a2d89d228ae2ef86da94530d442b647bd8d7a27243de4a27834a0152512c7130f81288e2c58660944308d431a8664943f0eec35e47738ee609da50ec8090ebd286e266843a943320243e44a178b4619822aec5cd0ab928563b488150f05284e38987f694231fdc3fc8786941f16a44e64a0d8c9219621e3c6c1078e1afa3a1c8030e85282e0e18310941307341084a07930a1562502c3e70c15280e19f803a8ea7071c11a82108e2b1c543a94a018c2e1d7440a87e693ff0ccc21349fd8b8e00ea4fdc2510cc527e62ea86dc93ef0d5c22049f589561aa24f9c68f13e31fd44f7c809100d27b6319866693d719f423349e9897e1b024f3c4bb087527960e3822f0421278e1f7851a93c30fdc26b843a93bf1bd418849c193821d4a4eec4e30881276e0e1831293b31c643b349d7838606324eac2930075274e3fa89d190121d7c0ee47a9838e08c410947178e2e1ea24e7c8090f49273631a824b0ccd1d8e3e6876293971fcc4e4c8151025271e4d387f2938b138422049c388e61a3a4e0c7e50ff526fe0e7800a937b0d444da49bb86a215c24dcc7310f271fc43c949b7845e26ba4dac3f7087926ce2ea860c93631bdc26b851a9317262c3af49af85220c4a4d6c7050cc126ae1a885910ae2189c21e49a98ab21d744d3c8150fa126963778664934719e41f986168f2f0fdc21d478d8f2e20043c649a18a9a15241d685bf007525ee1ec897a933f18d4316499d8c8a1afa4ccc5b30b5d265640288150fb925ee0d4805492cb1bb436d495d90fa214c41a866d0cf219d4482891912f626544ce895d01b2266423186e312ca265a4ccc679120a214c41a897692bb19b44cc895d04cd26664ce899512f619d448c8671122e19e4482866d10fa214c41a828b051200ec4cc846906fe265c3714999933a265433a89190cda0964371495d933a25ec33c89050cda26644ae499d8cf2241433a84e11231265633a89190cf2241427089949337187c130499592f619d448c8671122e19e4482866d10fa214c4ca86cf132e0f5423184690c3a096435649998c56096c23349958cea246433889170cda264a4aec97b0ce2245c33c89050cda187c31586b112ba119a4bdc675123219c448b8679120a19b443e8853106a127424f803b051225ec4cb8999132a1b7a4ccc45b04c9265e16582c900a9265633889170cea1b9c48c497b92f607444298835001618ac33c89050ce2245c33a89190cda13941c1846d04ba264e37386de92f719c448b8679120a127443e8835093e00ec144866d04c219e4482887d0cea246442982cb059201544bd8671122e19d448c866d13231b9c4c7c5db0db526363e4898b90121fd24c4c1f90aae261e3b789858fca1f5a4c1c2cb09d61b8a4c0c07903b925fe06c846692fb0ad413147cd8e2a1f324bdc4e709ca01524bcc7110f4a10724bbc407080a002a4bac49d007525ce0e8800a92e31cbc386c0270e1a1c8a4b7c7f512db1c443af81d892d707e44b4c7f312cf20543b449658706002a4aec0d110fa20d44ae83a312c7170c01d49618fe6257e38d87d10aad257633a891912b71384231495981b2002a4abc6390d6125560e4827b04c5254e314893c92a309bc346494f86a210da4a6c72f0081252e389880a92931f9c40a87f2928f11044a2c3430ab1250e200840300152506050843c927f0d4449ec15d0ae124ee046842c926724cc49849358452230a499c933126a053449cc8c3126f08b444a493592660894111814d113124ce10c81ed126324bc4618229115524be10f8223115d) (q (ReplayFast.packedGroup 6 0x2eb6526868e97032e044af8b95111a2e7c44488910cde2e7425d846f00ce019432b8577174e2eae307860d0b62172c3458ba9949a1af25d3cb9f12be2e542828b590e152e064af8b95111a22443378b9d097611bc0338065008e010c3f987f50e361c4440988070d7a1b04347868b0b960a8c13585b10c161414276845b08b22e044364ba580ce01845d1c57706e92e7e3538633173e2e862d18666973f1a9c319895f11222e54446866f173a12ec2378047008600ac014823b046a21c4150886504de1a3c402880b0e361c4c40987cb0d7a1b042e582a310da07345cf870509da116c22c8262973f019c03286610aee182c2cb85b10a5622025cec95f16fe22425cdc4fb0d1e2e664f787be972f018c03080a10482030a5cac6a7008e010c24c84a309d92df6324864f16f92e1e353806700c601845c34b93861e21c25c8c2a303f12e3e0e68260960b01e45824b8d8ed21f440fc8b8b8aae0a8c588c5cb0db92aae0e482609443018c030821904462d4c434495f805200b426b84e1096a1a9c31c806700ca1b9c5888b1d0c1e182c51085cb0baa2aac4af8884971302844da495f90e215dc1fb8b891112165c332895f11012e262bb85a710c208b45c2c9610cad2c46014802d09ae138425a8b1111122e1432389b3910a16344d94b858d4e019c0318061170a2e1e06180c5086a10941b64b85843200a401684d709c212d42dd8881162222240338061170a2dec4d985cb110a15e432b87f30e361f442aa834306e52e1610c88890b6215dc5a8cabd0cad2d2e0468256962300a401684d709c212d437386a70c72285a510c6e70cf618e427083f700ce0194021802b00522c74307860b0db21754442864f0c8e21a444485970cca288411d829b039a18b45a58b5092bf257c5884b5181ba09a2588c75d0f8e14bc5888b05864a10b2581cb4b0c592aae01684e10052135c25a86e70cf62aac2708029005a135c25a86e700ca018c36c8b048d4f00b401486a709ae138425846a796a221d425d802d00521a9c43e84b108b22c0a5c1c4430ca92e060e68262960722445bf83ff16052dfe322864b16fb2db44444b03912219d458186bd0b961734442858d16f7019c032860d0d3a18225bcc06700ca1be42c5860c9607204c38d87f3160622245bbc62f16e31be450b4b038886195432c8577160622042bc888506a22dc2581c06700ca011c02286370b76183c30487010bc621c428f8229044618b4581886496eb16c42944b7386a222124dcc9b900812dc603380610caa15dc1b94b6f944a19525b6c88516d7019c03083510b220dca5b4c5770aad1a9e5a885050d4e22245b3c62f142d2d960fc8b6390321db63fc876c96c31b0c2ab8b5f90322d6e3fc87d4935f207438b841a8d4f224426688790cee21d41f98645156a22444d788650d4e21c45ac8869043e19145ad865696bb077420b852e96b7019c030857706e60d4421a888514ea15f443047a395661e8a3d2c7a508392d66031806116af028411c80c296ab018c030821916a51a9e32284cd10f219dc43a83f30a0a2d4425d846f00ce01941148b570e361eb4409844f14961af436080c710d2172c151886d0cfe073413186a70c1526be266887910ea14145a8846f135d26de0328063008a010c4db82db061d26be448867707e62d544d788688fcf1fcc38d87e7134526be4d78645097601940318b570e36204c52586c110e20a8c148830e935f01940318219044626bc4384b578fe61e8c033806300c2195c2bb837306ea10d419280bd00f2107a5aac06300c208cc5a9c0a1018526de0328063136d2d4601680290972133425b4b4f805620940a84b4d839a21b25a5c0090a492aae55586dc969315dc2ac4b4790862094291800a968b183430785d50b7622145a1c5791101289651287f69683220459fc3250a5d1e963d287110fea196259ec04300522cee03a80dc967318bc33282f1008a010c1438a2105a12cde2e58608966b09ac0ec4b338c12183437c85c8966314ac597cab30f8d2cb63098654965720543ae4b2984d61ac2593c24b0cc5299e533852a95cb15dc2bc8af4929315e430b894915c92c9633e84930d592c8e1c2846296430e142364b1f8cfe21b258ec67b0dce1aaa58dc67b0dce1aa258cc06500c215dc2bf818f10c12c5e292862c962b207c3c4c2e90e331c643c44b138b9a1552588c26b00f208640f281d710c92c3e34186dc9297252c3e54b0d80ca018411f818e9617191c2bc8654961319244348647110a0864116886100ca01840ae8186960f0a8c582cad7061d2c0e0e3886895fb19c457e4b0188de2bfe192842e95fb16cc3464afb92d207ea57cc1cb00152bde2da83270a512bd6576888495e707244364af18cfe0982577c06700ca16c42d9860f0e0222324b8c97100812bb60338065005a00ac2ea89b30b921822575c6750b9a0a9c4ce4ae982620a941764ae78496063a556c06500c608a410f8aad10e12b96323865a95c71fcc570c71b0fa22b7e2e685569367019c03286e713652b762c68adb86a20dba56cc47108352b5e140886c95ab25bc32d47218e42009a560c4bb097e2b02569c06500c6086410f8ad186120ac44344acf8bc61822566c80b15971c4c564c76103b52b1e15b830e958b057454a4ac384de076a560c46310f12afe1518260957b1fd455dc7110f92) (ReplayFast.packedGroup 6 0xffc3408029005a12e41038c0d0fe620543b486e30db60a8c37a8871144221b41638869087619245d742078aee2f744428aed0a3e081a5eec57917ba2202103caed0c7a081a606cc0d0c8e303e5f98884981b195c5d3843b014221a2103c6970d020ffc31682f5008a010c2ea85830dc61b6c2b786f50e22081c1684c0b8cea1afa604c28104c11c6e17a871b0dbd301e0a68186980b18b44b98b21008600a403980da98072094421800a937f209442189be9803147c5ffc1c70c7e18b25f8c2a303f52f7e4048bde97b721a45e5c09303f91a5e17a806700c600a4016869709622f4c25b469785ea2fcc34b4b3d8dce17545eb4a778cee2cf234bc8850d2e29da5b9c6790f852cf632a8b2b93961af234bcb2b1112191c5e588810af22dcc251887d10f20bd434f86970dce1c044488871097e21e433b8b3d14422ac65ed86c094ef2cac4448885179622042bc8b73094621f443c82f517e222445eb85cb14ed1f0e3e18ab094ef2cac4448647179622042bc8b7305ea29dc3fd87e50fae2e3253bca770cad2fc63238677097e173435e88190fab1fe43ea8b8d8aaa2da61a18bc89673173435e4b2b96e618e417a802b00522fc45b488910cf61b7c332866117ae08642bb85d50bca2214355826b05e22ce414d8865058e21a432781d916562e325fac57717e92da65b984a310fa21e425f86770d6a2fc431c8bfd1446221432586bd10321fe43ea8b69008a011c2f18b7a97fb172c5bc8bfb8b9a2212583c06500c62c1a5f8c6f916e70bd40338063005200b425a851b16e62f96384870510e228844444b7385ea019c0318029005a12d428d870511122dcc2bb8067179622040308bd98af22f625b9c2f500ce018c014802d096a146c43c888d0ce611bc1fb8be50c66190421b888910ca2fc43238b7297cb0bd40338063005200b425a851b17ca2f9a5fcc80b17ef1fe45fac7cb0a552f9617a806700c600a401684b50a362f2c440888d08de2fd43228be497eb21e4339865717db1fd4404880717c716cc3454bcb979600a401684b5096e21e4446867317c60bd403380630a3611bc5f6888917ba2fd44328b5517e3195c3fa8809100e2fc25fac3f700ce18f4030882510860cf41b6842d0692021c0054bf387ee253a5aacba716aa21a25f8caa917df1c244384bed80ce018c5f5c7050a352fa62e586be97c70bd403380630a362f8c448864517cf1c144444be385ea019c031851b0c7a2f8a5f2c89117c71c444364be18b3a2f525efc8070d152f762bb8bd497972f2c2cc8b7a97b7272c32b4bd996e60dca59ec2a3008600a4153886910da073413180dd167a01c421d4bd78cf61b6a5eac33d00ce01841ba4a578caa295c20d4bd38dfe146a5e8c5bb00ce019437c8bcf8b2e183a5e5c5bb0c6e019c0328029005a2f2c28f85830a8e183c37f833d09612f36430824910c92f2e2dd806700ca011402385e30dce268a5e4c3f7086d268e2cc860e8e631cc402047e990121fa44d140e181c2032a5a2c5830a8d2d0e03380650aee2d12564cb6303f529de5d38a2110d221c44acc6eb14ed1f0e40a87f30cb51c4e3e287c28e2300b401487110de612d2388c6f3111a1c6c1638869056e21c434182f508de210c0168029104a12e41fc87110c5a25cc0e4825d10ca11b4137821b062e19c4347880b0e261d840ed807908591c46014802d09720fe438d82c710d20adc43886cf0d060bd4033806112ca222432482230e22195c2bb843706a20dd4442833d16851c4644686290d0611bc42188250fea1c4440386710d161a3c2d9826b110214844ac82668fa3002406c8b208e371bb438d802d0052222437386f50de6223425a84b907f221c434182f508de19c413081cd03921b8c4348865125e2aa4137880b0fa21c4c03c8ac8975f024c0fd471b805600a434f871b03922eba38dc69f005600a438d8baf8dea0a8238dc6f30e3525de421882512ed1c6e376871b10d200a4016869f097212d413d8871111a09ac444808d04460fe434182f508de1b8c3e8c6490baa2214338868f100e1c443fa86570af22ebc216471b8d3e2234135868305ea11bc37185cb0dda22242f685d50ce21a3c402871b0fa208cc442864700ca01840228843041e155c0b18579031e05344404bc7839a2f161638bc38d0609825e0c21b177f2ec45ca4b9f80c601841268b9e977b0fc43164bbb8e261d840ec4bb98e361da40fe4bb7811a09140624bb58ce22aa25d5c7f50e22201c5cec6710d152e56338868e92bf073413446a78e221fa430b42f58d4e0bd45da895f11122e06319866492bf0bd45c08869173a257c5ca888d11221a9c25d846f174e2eaa5dac2f5173a257c5ca888d11221a9c25d846f04322ed44448bab8cde019c0328bab0aee195c3f987f50e361c4440988070d7a1a2c2e585b10c152eae337806700ca2eaa5dac633142d2ece3478bb1902227640ec42f59702257c5ca84bb08de011c021850509da116c22c82f5111222343838869112219bc022804310e20b6452588130e362014347826b04de21944368b878392098a17ac95f008e010c28284ed08b2116c5ca86510e162e1c17a830104ca21b25d7c33d11012e9e03180610432087c4328b9f811a03125c0c95f11222e544468b9d097611bc5cf8889170208645108871174e19bc032806306220c4c151826b0d82))) (q (ReplayFast.packedGroup 6 0x173451488fc99071bd448181c30b961d7c2bb884f10ea20c42e688fd049e32640ad82610c52320a64cc01f0319320e2b6834f0696320a64bc33b0a95201e40387f4992b049413149638d56258c3564c9392de195a648c63b0d55323e26b86de991b16dc0134c8b890e09cc3474c898d1a1a2c1398485004d321e1558c85898a1b02641c05512e6320c1314729804e1ee43944c8381a6002a640c47311ed0ea630383a90c1931fe62f88b098fb047c1884c7b82860c3a3afc24f0ebd31e647e85cd12052a3e31b8a8e98ef09ac63ac07903b531ce3ce878f90061e3a638c2810d5531be03580f3012131b600f80ba98d709ac1304c698c520982633c01f0185319633984730d151c96392802695c3072412f499792e60d2c2b648079012201c34647698cae1fcc40a876903fa250e049843c8ebf070c3af88fd0f93213c43a88310b2a0d4400f818d06e6056c4a1843d086e027c1e680548ebf265c3af87c88aa3193c2ab454b8a96186c2a8475f8b42317c4588c4f118a318c47f821f0c9e195c3fa88090ebe2b825dcc62308752cee50d8b3b08752b8600f8981018129de25f8a768f9323ec4cb8831003e2b8400f80c30272030407c8c4f118a193c4188307177223fc2d387c9043e22c40e4808304c2097c34280dc8f93195c50387f5068620241b887c9167d2ee62d489cd0cce024430c861f00d6098a4cbcc4f118a193c04989970b42317c4588bb918c718c43334bb991fe087c32b8bb90fe53186198854698bf053431f87ba95c3070c2d3830b031e09ec13e8156932f23ec4cb8903189e2314327884f1062007c04d85a700160d241b883250a5e2b843e34c5d869210da578c28115e1265e341884f10ea1bd436e86df09d217744cb4c5b89c21b8a62cc3ff0c5931160e1801f027e063c51e814b1889315e078826298ab16a4629c7070cd131462d48668989f08dc626c0a11411312e38483ef0c19312651e860e988f033c1314c458076310e19d8546988309ec1844a3d8b7e28f2581c075160530fe338868c8f2320043c842d582ba083a169c2d5009e0b4a61ec80b0f82121c34780e709f530ee1ec8608987318444b78658986f12b4255803a986b129c254803a853700dc01c829a986704ac16b4c318dda1982503c6470af2281c32b4c2f857630b604e821098571a0434288e49853243c34188d8984f004c2a64c258c9e2622513c019144d308e2ee82c90db930860dc85dd0c19307e0078013085930762cb855098370fdc215499780aa265c60cc4eb0dbd1d8e3b1852a982f216402a4c15824e110218fc46708d20c7c1c2485790ae20e400547638ec60762609c317070929262aa8a490a51304600780ff14692ff60078013085d281e50387fa97d70f843cd872d90021cb40204bdf858e085a5cfc6e517ad2e36404880716cf19c45f14b218b622be6337868a908720944218af88f4f1fe43d347d78cde2f7a3e5c1cd0c59156e3fc87ca840f0c6c1c240af815e081c444855b0e371b945b3455b840e22245cb8891040e222405786f910d20bd434b83ff040e2224057843b086e1c6c43882a70c5e19943308b6b0aee0864434864d0686024c44281fb0ede1f943eb8bfd0ab51c6e31786fd04b7094c33240af971a22345f58b9f10ca2c84436846f0d2e081c444886905ea0ffc21d80930c66304421b806500c62094421897306ae0c6c18a888508da10b4327825b04ba02bc38d8309112221c43378bf5854e2dea590c46f0d2e081c444888d05ea0ffc21d8beb0c66304421b806700ca0114021802b0052011c016809b0c5a2c845a380db17c219c444085c90b661a2c40587f917ea178c2d1860897eb081c444871117ea1982608c68510d92c86590862c973f2fac1038b9f111128561748a1503f52fae17a82071112019c0318029005a2fac25c4b7b9552086c5bd4c0d972e2222590c31d16412e4e2bd852e8ac308ec3838664840f1584103477185620982103cb8d040e2244446864505ea019c0318029005a11bc4348771182630444428b930cae2f746064b938cde019c03280630fea1fdc40487f9100e2064345868f0b6209ac30585cb133a0a8c1538b9298271dc443482f500ce018c014802d174e3032608c2f517e61dc417a806700c600a40168c0d8a3612e23b8c69707fe0bd44a7877095c70a8c5d7477190d2303410388910c8a00a401688850ee20a9c438870909722f745718656981b00a40168ba704462fbc25c47718ee2024c6064813902a204c5754c0d8d2e0ffc17a843a8ee32214434820711222234322846f181a21c41118b7b0c8a21a4111866f00ce019434585b103fe1da43b888150f161fcc40f8657133a15dc59b4c0d840e22443228029005a1c2425c8ba717ba301657d865696f7202c3b681fa8ac31a5c1ff82f50ac210da350c78b0ee1158610385611122011402385e3110a0d0c34b849310fa126443a864516f615dc5c187fb0fca1f5c58945618d2e19f41ff82f5104a210c023802d06ae1a84602806700ca15825c6c69707fe0bd4576c0a108751a862af856516f5158634d86a10c16158430742078d2e0bd43408207092612643738b43167a21f443a86db110a172c32389611705081e10382f500ce018c379851a840f1a5c1ff82f5005200b425c8207181a1fec3f287d715da172c2ea88850c8e2e32576c2f50d2e) (q (ReplayFast.packedGroup 6 0x54267ec0a1042133ee3fe871309f133e6238841c99ef1c6440f466b84a619aa67ac5cd19e71a9c678c8170d7933be28f85850ad933b61fd8337064533ae295894d0b6a1c32674c6290421339e2c5866299cb15dc2954ce384821992670c73b0e4921e643c8007000a1eba66fc73f0e613376353881699b704d4393874c99b311fc193841a99af335c11682291125335e44c822b115d335666a8225045622aa66ac893043e2252669c67711b1334627484eb000d333e1e683d706e5333665a831d0879332e3f587f90f8a1fc464e89f115f93326320808f051e07ba663c31708d533162d988ca99871954322864911a5330609280dc997f2464239890e997b24842bf88a8997728f401d833f0a9d32e62c6856c996f0f5c1e98322996b006c00b843c9967192c56f4cad995a32c62d98920995f049406d4cad8a522482655c5b30a5132a646a8a4b1181329e29487c4984f00446134c49924e234c3278558951f004400781f0951719bc4724a818a4615b242ec15303e9216e00081d290b310b4080842690ab029c10848538ce62362428c7af08e61fb2427c03701b5213600d80190ae9212e12088aa90930904465484783e207bc0cb8152908b18cc420c5910ccd20f611381d8906718cc2ce866690431c0462447638af61d8a40ac523151520263818a8e9007148c54447d18d0a1f42400c67d15011576325855c801720c400547f9905e1fe23f8c82b0fe11fbe41e87ee8fdb20d43f647eb90761faa3f1c83f0fc51f6e41487da8f8b20dc3e247b9904e1ee23d9c82d0f651ebe41987ae80ab209402a478190461e0200ac00d0029007602c801c80ab208402a4007800e0152002c00500a9002e427800a8ff3213400547f19092002a3f7c85b00151fb6429800a8fd7216400547e390ba002a3edc84700151f1642a800a8f73211400547b39096002a3d7c85100151e06420800a8097012c00540498092002a00dc01b0015006600c800a802b0054005404d809a002a00bc0170015009e3c0802680831ee4020472b8fc61caa393c7e30e4d1eb63f887da8e7f1fc439f473b8fe21cea38fc7f10e3d1e6640187988e73200c39c477d90021df2399c7f90e651e8640487ae8f1720543d641178f16045a3a3c7c50f65185e3f786168e6b1fb430b47338fd6185a1fac7a107e9045e3a3811680831cd4020472b8e660102013c72b004d1c9e3938026994b193c0fc46918ce21a42624c67f18912a2e0038a8a9513001c544496380c6258a581c073160529de3228a768fa3101c3e84a818e022a02643c64d190d26de14889b69947191432b4a3b8c7628ea650c25518cd30763188c1c985f08e46174c9f8af614aa5a1c6e716852a463818a90955b08645564c9d844628320d8c05d036106be02e81ae826b016c09a49918cf626421f0c05f07c1326e3378950990719bc4ce49998ce22662631c59d18c5317e1218c5e950f004c54349838d06260a048c00f0121071603281c492f7006c4bd4161803205820a3c063028d059600c816482cf00640b341638032058a1a0c0130681055e008815682a700440a94155802205520a8c01102a131be0078c6e98270e7c6094c29985630a2551c013154531fe0e682d498d3040c25c8c4f80720a82624c28112c60c4a623c13f062531161ed83cd0c1927ee30383cf0c1d25ce32681f916c6302a3fbc9730fed0d9e1b3884f10ea0acc15a80550b4e0f941a68997803e0dca4b9c7f91032302a3f2c3ff086d1f862ea8b0e86cf070c1b347c98fca1f821b3c24f0f920d9a403c8070cb11d9e50986588ebf007c06243678ebe15dc43a883111fa0d9c3b3827f04fa00ec62388ff0af2070c1f58c4911f51d9e1b381c319110d9e62788c511fa193c641875f0e0e23fc2bc86f50e021c2447d8903120223e463f866f06ce09ac13d88b103b21d9c3c588110ffe207c3478a0d09e21af21b3c8fd0ebe1c1c47f857911f60d9c2f38577109e21d441889730c42186431285470a920cc419d814b001600ec067825e92e71d7c38388ff11fa15e447d83670bce15dc42788751062266c63485470a9225cc19d814b00750d9e1b3875f0aee21d441889970c4227ec47f8c9b04fe09f401d8a290386311264dc1c3193527ee30c89fa99370d9c64449978386265c13e8875106209fc01d83670ebe15dc1d44c4784a231424cbc1c306ce1d7c2bb884f10620c2c12888ff132e0c3c2bb88fd0af2181c64e88fa86cf070c1b349738a8e0cc44b98c47001531fe10c821f18fd0d9e38388ff0ebe15dc43a883106ce09fc13e803b193631123b0c7f90ec1326e1f58609075a1cba622c57710ea20c447e857907d623ec51e860886cf1d7c2bb836719361d7c418884f0aee265e4cb826086cf1c1c47f824f0ebe23f42bc88fb0aee21d4418830906ce188430c8c4486cf1d7c47e857911f60c242bb88751062327430483eb06cd327643a8831147a03c413247df90121f7a1b3c3090c120d9c0a5813f00750d9e0c783670a95320e0e18c82991b03c41864c838ebe320c2e58577191a09fc43a883104fa0ea401d4c9b8c4228a2646cc831913093c18549978c52265a641c75f0aee21d441881c30dea240c641827f04fa00ec2e583eb0c120eb42e688fd0e5f0d441b547238cde322c2e880410e5e200c3918c8d1911320e37a89030b961d7c2bb8c830c42) (ReplayFast.packedGroup 6 0x26a43f58031005e2b54115821f104e1fc40e181cd057a0a7c1854ad59be2000c00089a915aa1faa704c20b107e375c00080030c4a09ac3d982b718461b7436f830d0bb6047c02a4e07845614ac3e387cf0f9a2acc4ec87fb03ba102c32d45f98ff62614659420b800600044d487eb0c8a375c6f88dcf0fb6082c3fd89850bf208ac4138def0b1e2cd665988568bf300040018dcf0fb6375c4d487eb0c8a082c3fa8a1d166a375c00080031b9e1f6c6f889a90fd6191410587f51c1217e418582a30fe6259c70345f9943a2864001800113521fac32286250c3e18a400980110bf2153c41b81d903ba09ac68886ab0fde19bc3534e098002000c6e787db1bae26a43f5864504161fcc4b387fb0e2a1fd450e8df11bde1ee40ec826b1c1206b40b64e09800600044d487eb0c8a0c2c1518e078f660734701c1f9105537be00680111bdd37c6001800113521fac30f8629001a00442bb8c27106e15fc6f8420b800600044d487eb0026003410586590cae110c2bb88351bff0fbc1ba420b800600044d487eb001e0034008822b043e209c3f881c3030e082c0604dd78812000c00089a90fd6373c3ed86250c3e004c006882f0452375c135826f0fde1ecc35581cd0b7620ac41b86491bfe20fc70186570aee15e41b88e0586a220e2701c675054e000c00089a90fd618a43f989c9133a2bac2e58e019a8a20e25a8c57f16a137f60958dfc9bff189430f86ad184637ec02a82cb0dbe37f609282649bf700bc01989911bf213942584df989b626426fbc00f001a04ec09380ba9beb189436e86df0bba176c26e80549baf00040018dcf0fb620bc6eb883f13521fac114882f005e003c00680c50182046c0a38003000226a43f58625191e3534151882b0c9228526f9c003000226a43f58625104a004c007800d088620d41f780c5191e135c1b6813b12f61b6a6ebc003000226a43f582291bae000c00089a90fd619141538a15801e003406280c1025e024c50a4df1904e37be0e1818e9ba717742ed8054935326a46e94ded8ada37ae2b885d902c126a6001800113521fbc37c8de98c3e285a4d4c5a31351379e5fc89509bcb1b6c36e84eb09d20afc02a4d4d801e00346a649a98c3e26a410c86669353187c3148c27106e004c006800300020dc4333834306a2215c12a825304821ee4417882b0af609bc32789a903b1378e5dd87869bc30314060811b028d377e3f881c71051377635081fc9bb70adc4164dd9856e1bc436f4dd79b9a1fc26eac5a90ccd374e6e788289ba32acc4024dcf839220b26e6c1cd10590f4e1e9846a9b9720a40e487b29b930004148828103a5371e08f81469b8b00dc01a85c89b87168c1ba4299852e0a6401d4a558d561aa42a4810314a9370613781d89b7f0fbc1b94dbd87de14726ddc0f704cd36e631f814d0a91369e3138da70a510ca61c7832898e3189430f8c7092bb257446d4db790fa00143f64db5846a083a6d8c70d1b611eee12287ba9b6713a42ef86e29b630f0c08a894c940710ac2168103140536be00f83709b5b15fc32b4dab800e005a6d4c4c71485369e19284269b4b131c35e4da38b6214aa6d0c3ed0a39367e1f9844e9b3b1fd432b4d9b8382182a548c4cd152136660d8816c9b2f1bfc3564d9583b6105432c4d939316076a39bc6330c6223ea0b9c9c102e5132e39b84ca9b2312a43564d8b89b2135469049fd8b8a27f217ac2f51b15363e00780131062128c21842f580c6019c17a851c9b1b18e42518c1a9b0f05145ab4a919522124c1ff8d8713d604f406d80711435362e03180670a35362630e84369b0f124c26685169b0b188c2154d5d8a3e357267bccf70d81360e115822711e136065f988ee9aff0fdc6a54d7d867a18f42a34d7b897e22ca5cccb9909f935e6097871309f935de19e8d7587ee109a6b9c63907f212642154d718c6216742a44d6f867a10b26b6c591145135ae13589569ad30f441c24d639ac6118a6b3c5830a3e16ec2a44d6587ae13b26b1c12508d51d3609a872b0e99358638088c29abf01fc0ee4d5d8b0e28a252fc0a114be2bb2682c39b0e192dbe5b783948e93219400280070fb50e56697872d09fe1d241ca8d04990312046404d5b87ee10b26acc0fd0189338e3198ce28f6f123439387b699c3338403f44ff8e1a13fc4a64d578382183a6aac5cd1245354e0508211136a085430f81cf084e0c5400c4d518976341a27fc4c31a5e287c2428cdb09fd353e19e854a9a9b02840604d4b8c7a0cf42134d49866e109a6a3c6310a91158e1ff8aec84b7158c12d4d2f898634ba6a2c58d1451350e3b5881703f61b0404989e68ac7094c334861f0c3a028421e82110426158c15c81629a8301ec3928d3f8e3e34f600e81709a77073c3f14d39814234d269bc3ff1a66110426f8d209a6b0d4421e4d3386b23482698c05900ba05d266fc1fb19be0252697ca1f09f134b622186589a572e5c4344d298b7620da693c13105d1349603d81da9a47047c1874d21800e001400c4d1f8a3e34762c185489a371d8468cc1db00f210aa68bc3d3182534560cb81509a27120c23f870c9a2310442974d0f8976024c3cb4d0d814226f2685c6330cc134264418970960b286450e852f160a0772683c3f715d9341609a850096572cac32b4d0397e626f451483db025213b2680c22b0cb133fe2a685470332)))) (q (q (ReplayFast.packedGroup 6 0x186c337826105460acc15a899d02c201542e5834f0ae909de4158ddb107e004c00680030002004470a87b904ee20dc3bd85770afa152c41c8d5d0bd20dd23bdc82b1bb620fc0018001043e328c3fd8985166a00444158ddb107e000c0008e150f7209dc41b80130ef61fbc6e486190c3a18f44188e270b0e152a713c21f0cde328c3f989c912ce388c3fa89ef1046000c00085b10d1611bc244847909161c843d78e271c5317443964e278c9a208c00180330d7a12ec396846307660e126e4c0130022372441c8e018b0e2a0a6e4c21f17da34a62fc8ca297db004c0088bec8ef7000c00087b904ee20dc00980110c6e1dec5f6c5770afa38023bdc21f000600043dc82770c9a195c3fd8985106e34a400980111b92152a13bcbed0afe087c32686570fea286450e81dd03b22d4407582dd104609dc3bd87291c4b0e642974e238c9a0aac0fd81130d8138862dc852d072e1a2a5f6c57f1c4219bc10f8bec9c43087c2bf8ca30fea28740ec864d0d122d4270ac5a71c292fb65f68ca29a2334443534e1f802600442cd854a9c3b0fe42174e1b84ee1de639387789c330d3c1b74e17957e07e2535c70114d538561278dee9b1f0004001800b0c72363a6f8c63b1be1384e3538e118ed607e2704c003000212045fe83f90015376e6ed8e0885e307c417881f29c1f27c46964e098dea38246eb86dc9c1b188c36d4e0b8e4e1de413a4e099ba6375c16084eb0dea1b7a700ca83107137ee2bc85569beb2ad432b4df183a6003c008829103e5379654788289baf1a0c4164dcd84f609826e5c62b0875372600180011c1d26a66f287f28bcb134436f420b8bc201520e9c5e5107e074c00080031b921fbc380882f1b9a20ac1538dd7041626a43f586ff106a38044b586589b9337c43f9896703a6372c41a8709105e375c2f2883f041637226f8c1d31b9620d4384882f1bae179441f8003000226a43f58ca31bbf15dc4acc3ef12b1375e001800113521fac11482231bbd372e34385e50416074c001800113521fac277870b1c02372c6fa8655043237c26e5c82d0bca20fc1058dcb1c02284c3f989c90ffa1c4c33787f513de1a2c6fd88370b72375c2628d2f0006000441181c90fb6322c4b84dd78cde34bc35e86c10cde208c35d8c3d1bae13ea700c003000226a43f5862b0c3e004c00784431c01179670487f513de1792704c003000226a43f581d30dea20bc6e6882b04461bcc41a820b0c56187c009800f1a5a3806216800a8bcb074c37988350002000c37387ef1b9619c42f24dcb8c56187c5fec003000211bc2408bfd001517960e986f5105e000400186e70fde2aa46e5420b800600044d487eb0c521914323883f1072080e2ea8d4483a7000c00089a90fd6189410585e503a61914324883f0fe2080c36e4df38ce61a9a6f2c2a3184f259c0fc41d38416179431281d3107e1b74101882b054608640fc8969184d074e105821903a620bc61387f312ce37266e6882b194f0a9c0fc4c278bca082c10c8003000226a43f5861f0c52195c2bb8c27106e15e470045e584160864001800113521fac315861f0026003c2f2883f0c8a329c32b8df50aee2564216883108860fbc41a4ca783a620bc001800113521fac2f2883f0c8a172c3f989c90f6607344158c19854e302a2f2c5cb04160864001800113521fac30f8629002600442ea88570c8e17942a78837170b15e45c245e58bca17a44acc013001a0dd242dc2c11831074e653883f1be6382c1058219000600044d487eb0c4a187c31480130022074c41b854d0a9e15dc2f2865b0dba1fcc151820312ce380a0e9c0030002074c3dc89a90fd6329c41f8df31c16082c10c86250afe196c3fd89851bca000c00085cb0baa155c42b41d3994e20fc10586250002090c11b885b03a61b7436f8c2312b1329e705820b00060004315861f0c52004c00886751c122ff44188dc90fde38342a78ca7049e209a653c837000600044d487eb0c8a086432c87f50afe20dc4f78a19000600042d9868b194e10343534e0d800600044d487eb0c8a086432c87fb130a187c31480130022383441b854d0aee383e2c18b349c1b00c401985270b91381e20c81dc9b93187c3158e0917fa20c433a8003000226a43f586450416189451d86a90d5a1f6c2d885bb1b9220dc11b87b90afe381a704c6751c12382e001800113521fac315861f0026003c006842d1062110c41a83ef06da051405e84350a3538262378003000226a43f58645041608646fa87f513de37ec41b8e0917c61fba704c20b0c4a187c70486ab04723722704c46f0432000c00089a90fd619146fa87f513de37ec41b8629002600342d88e090aee15e441c8d4506a217a41b74e098432000c00089a90fd619146fa87f513de37ec55d88369bf7187c314801300060004008854f0b6216ec34587ee9beb000c00089a90cb21faa6ebc10912e1082e00180010c56187c1058c1f0015373e2d9883698fb19bc5544ad58bb613a436d49598bb613ac02a420b9b9e18946eb820b107e256442d86dd0dbe17742ed85eb18fa015242dc2b7057a216a4accdd7041620fc6f9840912b22b526f9c003000226a43f586250c92191c3f88839057a27e24acc6250c3e00bc0198b1d0d5237246fd82bd12b21b746fa85dd0962139c02a4ad59c12082c41f8df31bae00040018dcf0fb6) (q (ReplayFast.packedGroup 6 0x27bc554848108f220d43d78a1b8142286a105c0010006004431b820a9ba719c44a84adf8006000400886310fd6191c01986570afa209c11e8d4c9057004430e8d3900650046009801110562b7c41d4c1f8cea192c35f4bfd834a058a5f6c68d12b327bc3c2482b905620e400880131c0120ae70f882f0c8e000c000882b0f7237945f681d30026003c00889590a9e16c42dd87ef0ce2195c3fa89ef0d1a254413581f3105125663138bfd183e20c422188350b3225625fec03303a6003c0088bfd105208cc0f84bfd8006000441587b91bca2fb432e87f513de387c41785530066374c41f8e3b17f9374e3fd89850006000441587b917da32ca5fec627000600046e986e717fa09bc3f74dd38c4200cc0e986dd0dbe374c2ee81291c7b058c10b4bfd8006000437986e7106a1fbc5fe8b949c770b1c4164e1f8c8e000c000882b0f7237945f686570ff626142ab8001000600cc00980110b96387c2a7854d0bea173441f87b3057a2c3a70fc5cb006618842e6883f1baf1bd46eb4de583a608641158de49c1304543bf4def806608dc2cd8dee9bff191c2ab4dd7857a1b72415c033047a004c00680111c3e166c0c785ff06e909de28083b907c100ce0198829105609dc324864f0c9a20ec41c883f0c6a1bb45114ccb83a6003c008863b151f0a1c0f94277806620a40e9800f0006000400887b31c7609dc0f9826b050e1fbc7048b9504ee00cc41481d3001e00440f88a8f1016284c6eb824d107531ae1358afc84ef38ec41a8001000620ac13b882f1bfe1ecc153883f0d060a8c019882903a618ec31a86410c7e1fbc3f58831088631ac6654e3b84ee20bc4158dff054e20fc3798003000237fc4158277105e1ecc153883f0d060a8c6474e058fea380e33886a69bff37fc547c033105209dc417882b03a608641118a8f0c6a20ea6ffc0331052074c00780111c061a843ff8dd7107618d412681f09baf074c0078011006620a46ff81f10cae375c12488269bff190431f86590cae20c441b84430afe20d46ff88269baf15fc5f688369b2b11e4339868e9b1f0fcc23c841c99831c145114bc385920982105c6710fdd00ce105809f001a003c05e811d005e09dc0198dc71772046441681d304d12f0666e8a4a973f00bc007800d07ee2dee05e8dc7087528562408c7c8417082c41f86750002000c13b882f1056082c41f82a7006620d4326802f028e086c007800d017a024c0fd876d10321b0435f84bb097e1ebc1ff883f086e17347024825990e0f1c66f420b9bae0004001820b09c213a402a802f1982074c3d982c904d1082e41588250416375c13b8033005e051c50a82a313252cee1e18554942b00cc4158277105e086c007800d142a07ec04980bc942b20d400180010d421ffc38d87eb0cb2110c4d2c00b12df0fdc31c8c1e84171924327883b1072082c5cf482584ee00cc017814703aa00c400180010fde0a845bd882492db25bc64e482584ee20bc137882b0436003c0068003000202f404988250fd619244b681fa904b09dc417826f006620d44158b35106212045e0425784362ec2019c031005e075413b82570542363c41f84d7142a2dec415803316762094324864f107620e459a86ef04161b6c30c8681134a12dc05985168417177c1054b7b83a6000c00082a317861eca59dc001000628546c7883f09ae00c401781d504ee095c15087ef105e20ac10d81d314362ee459d87af0ce638f41518e3a942b003c006813b013e02f2412c0010006363c41f84d704ae1fbc4128a150cda19cc3d783ff143610dc04f86f30db625ec6474a15905609dc417821b0002000c12b87ef04de28546c7883f09ae38f404980b303f62dec3b586a108de28743ff8e2f0a2e20c43778d950fd538f6137800f001a000c00080bd13c2286c09788310f5e0ba423c8df78f0a27bc5544d8f84ee20bc000800304ae1fbc137882b0436208c007800d0c9a0a9c3378d8f03f6024c05e812f05d21e0c4e483c71c46337a6c7c26f12d9095e6fb883f0002000c12b84cd0f5e19dc6c783f304ee20bc41582a70c9a2d2610d8e128edf19fc41642578dfe09dc417882b1bee20fc153864d0002000c10d8257012607ec3b786a1130a1ffc71e843706860d4442b8b490fd6377c32b4b498c5e2d243304e3d905637dc41f864d04ee20bc10d82a704ae024c0fd876b0002000c1f883ff0f5e19dc3534257801e0034060843b0c3a095a71dc2630f65095e13b81d5142e37fc12b4e2783520b626fbc4d70dd219ec5eb86df035237dc71d80b3013e389c28d4e3b904a003c00680bd087e04ec4bd4df79bee374a71cc26f043638de5dd881892db25b43b54e3584de0b9a692c26d1a4938ce33f86b09bff004c00685a71bfd280610d8a0103b138c62c986669c5f004c0078e2d87ee10a2715c6c1078e132a713c3cf00a9385610d8dc09c1320d400180011c1221426f8c76103b9376e33f86ac9b931aac33f87b2966b18cc009800f1ab52b7e006859d0a960dd42fd866084ef09dc41d8acd84a61c1c2d186688ef72b343464277905a20ac6ed883f0c9a074c00780030002004413b882904f607cc0f5863f0432090c41b87b90afe328c3fd89850ef62b7c42b477b9bb620fc000800304ee20a46f887ef0022074c007882d04f607ac10c82430f7207cc31f88370afe328c3f989c90c32) (ReplayFast.packedGroup 6 0x3a0c033806500c2011402386ed0b2e178c30485371b853a1606c846a9d07186c50b4e819b8221c2563c06500c62b1a14fc311056e0a7a73fc06500c2057411e818c9cfb1fd433a86a69cf708ac0ee4b3f967e0db273cc57f0a5d39de0ee87489ceb01a46014e738c8202342154e718b662be2620c06500c63102737c2b11cde03cc12f4e6f856208bc0f7861904c139b60e186069cd70a1c5554e698c221562733ccb311c939961098bfd0421397e0f881ed01fe397a731c1c903da398614182850075397e0cd803a9cbb07443f84e5b84c2099c15180c70d8e367c72cc747103939561fb8633084d38ee1d78103007538be0e48cb49c3f0d444de85731502026c00c4ddf87de163443483510e5e387c7178ddf1c760d0455183ad1caa395c66684d90a2a046c21f4e578bae13541ee4e558bb238f62b9819f0c1138ee434858d06a20fbc3978ddf1c5e0fdc4de8bf30252135466685d91a8a1fc430d8069085538be70f88690b1a0d441f7872f1bbe0eac54384a5137a2fcc01d81290a0a135466681b51509387e434858d06a20fbc3978ddf06e6147c6ae8a590bb2333426c843f014a00526efc40106322a0421b85710bb230da3a2c74501952fae33b84bf1706110c3fa87f30ffa295c3d089c90e260c9c6cf86c11a5e13e40868bea9b9f36ac33f84a9140a26946e4c2890d5536ae33f86ad0d520a2c4d24d8b8ab614ba6a9c3ef0a2535362c7815b0add0ab6156877d0e41350616086de9a6f1bac33d8d338bc2348615f86dc999b21a400280070fe132ee38087678386183a27ac4f50d1e13cc278876689eb202c4088a130e32196427a82e883eb0f1c085894c83d707d430f81ea996b023432081ee99270fbc384851c87a70fe41e98aa098ff086c0fc42998266120c27d400180020a6261bc0011b1530d60008daa93fb00044fe4a5580022952501c0011405301e0008d52978b00046994b9f8002348259ac0011a6d2a7e0008cba8097000402540498002012200bc001002d0136000804c8033000400c4a8d800232d200dc00100352136000884c94f7000466649638002258a410c001104128f60008c36946b000451e4a05800230d24fac001153d27560008a8c934b000451a49a1800227d24b7c00114f520260008808907f00044ea4801800220023eec0010fb920ee00089a08077000401d4839820603dc13248378002005c00d89b48ecf0ba43b38786906b03d406d48318db21102417c2b10f6520a631281ee80ab091402a47c38afe1f0a3f0cb1d0d5619fc16d41d381ee037202ac0010c76300c38082910092006400b804b00aa070c0e08dc9000218ec51a85bb02a621740f681010c4a1ab202ac0010e0218ec148882106160c4c02a8963146a189407c81ee80ab2c74355862504260b6a019c21f0c92324a017c243180d004e1378692802308dc1588c7e801f0af4006c2370429000e11f8c50800300cc00088290466387a000ce3b005e00cc009800f001a000c000805503a61fac2218835014202f4008883906a210fc285836c8023004441b80030002074c3f5802f00aa00cc6a6823d0f7215fc32386570fea28644e884171725074e01982411c3d01560088837000600040058e2f08de25bc3f781d3091e1ebc33980550d16202c6ef8bf680ab000400180550015074e0198e1f014208e45cf4055802220dc00180010b6625bc3f7402f802220dc0198003000238ec70f8241046608f43f587db0f7215fc32e87f5005e20fc322867516a216cc3f789a51432004441b80319a222742017c001000600cc70f823304721ecc02a883903a600c401782c70fc21b9c1508bc4905b1b9c36e48238b1e28c23b7c3991c35015670f8033047a00cc02a876f143620d23b7c76f005e13bc71e8dc70066003c00680a101791dbe02a856300650156416800100061ebc00888370f7238f470f8e3b006600c43b782a3058e0154161883f076607143258823105e2d4441d482f8cee192c2d8882f166a20c466588170d821afc25f85cb106a1c145024ccb87e61a9a417c00100061f6c33b864b00661ee471d8011106e1fac58587f50ff61fcc50c8a1d0e2a272436086bf097612fc2e58d07106a20c41f38d410c11208e33b864b1c7a20bc70f8011106e00cc4118003000208d466587eb0fde2c2c3fa87f313de272436084c9129a1cb46e785b90e42394e138847d0d1d373e008883716161fd44f78a190af638f44178e3b1046201c294868b04e20e5c386476f800200bc2a98dcf01ba1dba41dc24110751dbe70f8033048238ec0e9876f04d138f670f82390065373e01981d3009e02a471e476f802220dc00180010fd6191c3dc8b511b9e1dbc3f74dcf8022373a728c0a9042d393e50c852e9c9b0c3430083089c9706b4304405580660b1416180549bf71fec4c28dfa9c930d0c5034e4787ce1812722c5b3100d35062bb8011106e000c000858d10ae2e4c19388231a820772721c2a912e1264e33d89929c8327bc57e4e3f84de2bf271dc2191c3f35340194e018dda19a26f7c6190dbd042e084810b0d8137961ea838495bf15d4413c20d0881082e37185ed0dbd004610580030002004431887eb0c7e1f6c114822b0ff237bc413420b8006000410587f900661ecc415c2391899082e1058003000220ac42b80110c7a20c431b87ef0c7e1f6c0198adf0fea))) (q (ReplayFast.packedGroup 6 0x1a846534b418b9a22145a085cb16f22f8a4bbc9770c592f8e444886915de2184110864d00ce01945a885b10b1a18225a0c88d0b6639d4446866f15de2184434864d054e011435a804305ba0b6417a887d008e396c5f1887910ca3a0c35f881713de2d043464e838d6a0bd403380650b961734304860b110a162c3854e758a4e3a225f1c221166709bc5d88c9a95df149c0338065005600b457785cb17c622242d28b329cb711cc5328a4d15f130660ab818e97c721a43268aef0b96088c5f18bef8fe62f9e4b38a4694cb12fc5324be38a66195c2bc8bd99a8a2212577c8690c9a019c0308be31112088c57788191426195c2bb8bd897c721a432682a718161694434864d054e0194030804510322ebc432824b031a2dac0b34baf8eda31fa577c8690c9a3062523c64d194d1a5e5d7844085eb0bd45f382f50d2e28845f74697948e21d434b83f71a962204577834306a2281c4424aef948e21d434b806717c622441fb8d4b11022bbc446806106da0dcc192857719461fd450c8caa98df03a41744697948e21d4247869698830ac46204a47948e21c438482f4979b09c4560c48b0d1d291e5f188911cb622243228aef111a0b74337840900ce018c0308045008600ac0148047015e2b0428a8879097611e41f98e75148e292c360886905460284119886d017a0a840e68c6f04bd291e577888d17c622443378e5b1112018c03380af0a2a010c0228047158221e423c83f31cea28843228819102e284c4f78a470cae2aa4442857d179939d625d806700c6018406280c300f2028421a8869149620641b687a7064a107a72dc70505e9369e0318061005203140618c0f80d20242523cbe31122191403380611442195c2bb8a46980f088c0ff4be380ce018c05784d70a292e963fa8b8d8b662aea5a3c2bd0dbd2d06135886d15bb1a14555493d880e036434284668d67162449e46af8d6618643574ac180ce018c2668514928b088c6534565814202ea299c565110a00b42998ac11d0e019c0308adc8acb1594446894510fa2bbe37f82f4928b3a0c4448647158221d429988810af22e0c3fd8985005a3a1c0338061128a0db251dc70114752b065778ac08307085c0c1821095df186c31380af08563a0c4448647110a2d1c03489bc95832d0429988811d062224560806700c20dcc1a888850af20d0c1928b8d0fa6261450c87fb0a52195c5778a2110e12e3629988811d0622242bc8565111a019c0328b130aaa22442e586e70c192d0630d8627015e10ac560831906ba39d44da4b1b9d221952560c0af0c4e186c2134a5789321a5a29bc06700c20cf41b745338a3e1594446853300ce019402280470b76182430786e70bc514ce29b88190a6602bc74188890a3e2214323802d008e14841c28565111a188430d86a916361bfc448887d1582295c567c6750d7914de2cc8b5b1d06222428f88850c8e019c0328061159e0dd41b9853706862cdc2aa4acf8a3e15944468e831112019c0328045008e2d0c2dd8ace8acb02bc2b24b2d971a1fd22e4c0d904cd159674188890c4e019c03185c90a2a21f46d38565088621d421b8085180d159674188890d0e2cb443a8ba511022d042bc88851d1e15925a0cb2d10ea3a0c44485c9174a22045a087cd0ff62c2c6074b418c4e186c5968875084e2d045d2c6271a952cb66d385c90c4e2cb42908c0300d210ea596c5c900c6019c28a887d090210246d380791d06222401688811d0e2e94596880b1cb610744e787f50caa18445f14e5b9d0622246d380790b92018c033851510fa120401684091d0e22045d28b2d101618545f14b2d8f4e284c596841c9b4f1724031862700c202f404d8437180f0c74601402f80ca018c0308045043202ec04c886902ce0894111821f10c221c4017886497cb05342d0818e974f15f42ab4a578a3e2fea2e4ca5700ce019402280470b92220428f85991d2a2b3a2e4cbe510fa3a0c4448a5711221914343861b005600b429385b30b9215945d38da710ea2e0c24087d70fe92e9e741888914ae224433786450976189c3e387cd13921fec3608b8319460a8c43a8219174e301c4344be59d06222452b889109761a1c313861b008a010c0158047005a133417a88791cb6352c44085c90b662f942b28ca3131a369a2b2ce831112019c03280610aee15e430483730aca221272dce831112191443a83f308f219bc31486211d362d1c44285cd0d7a205c4f7868f04d6396c4364e9b9d06222433786450c4e026c69a8cf511093a6622685ab0d79295e343802b005a295c2e48e9580ce01842cc853706e93a3e015802d0a3e1722744c02b005a172252bce890c4e186c52b8e951d31295e7448e8f0b1a22142bb86270c36135c43e8a571d33109c43a4a579d06222432384bb008a010c0238a5709c221e252bce831112110c5c187fd0e2613e43fa87a113de284c02b867307e61a2c61e8a57089a0e6438683b51d2f1e741f04e95808a010c023848108f221f426888789d270114021804709c2135c43c847310f93a2618c86270c3600b474785351d0e0d74744842a9d23393c3fa4e8f80ce019430486cd0c1d3a3635e8e8b90322d6c6594e89980601a421e4e838c36189c0578e8310ea109c18c842b010a300a4acc95905d13a0e0338061005a10247418dc31d0f0c641a04ac18c4e18845604e838a3e) (q (ReplayFast.packedGroup 6 0x21961538c7e88530a7c440857d17c22222016c429111200b4442864710c2219443482250cae1fcc4b387fb130a1fd44f78671155a1a2c0fc82a31966155c44885cb1d261b8a432c3f70c8e0a7c440863d0a6619c45a6862d15a221945568a21136d2ab617a887d008a010c0238aac95a30bd443e80450086011c1158657155b1fd44f7868b08e626fe436868510f100b6214829f110218f4299802d07ee2ab44df81c7066e160c67f4aad911214cc316886d05ea21f40228043008e1a0c342889110f219142398af91016284c5778654805b00b444885d5008a14cc14f888102c2015e2c1856e805b10a4444886110d2089432486570fea27bc57c8043008a011c17a887d08e621e45ac8487090a11bc444886110d2089432486570fe627243378c8700ae00b42e88970805b0a7c44085830cde011c01686bd097621b4401868516451c6e6ee87d88cd71c1c3354429853e2f84440429f8852224414f86ed0e3529fe3e6880d16cd1c6e14f8ad10e360a7a3bcc63b050e1ac2344c77904f10a7e2148891053e1b9c44685b30852224414f86f510e222243448a7f15ca10a4448829f0dea21c434488890c2219243238869110a2bbc2c78861045a2b4c32e88650fea071c11989ef15592b9621488911112149c572864715e92b962d9842911220a7c37a887111121a2453fcabd144124fe0b0856e8d13222421488910a4e2b9214fc8890852224414f8577168629fa14fc88908522244344888d053e24fc5aa886c927f2db4438893f10c208b459f4b6d85ea21f422180af10ea27160468641183526261ff89c4927f16cc124898916da088c43481c717b21fd44f7893f15592f665858885176f05745b7c0a104252db64c48b3f974a1972556c2f510fa1a34345826b090232d443a429f911a16cc2148891008a010c0238749155a0a7c4388ad397ee202c29589510f9a18443fd8656853f10a44488047008a010c3a48aad111a00a411c8869171a19246ce402980ca018c0158029053e0c4a344c689111100ce135803293670924046875e9313092417a887d00c6110c3af808d10e91a262148891136610a4448867b015e0bd443e8533008a010c02385531312110c43a863907ee2b4c35686890c5a10ac3e7826b108601e44ec8749155a076a4c4c64716da1fd43fd8a19130a154c569852700ce0194030802d167e0d0c1a485550682172c1ba860b0b4e16c44c44b3f80ce018459f4b6d8c8e19525acc2f510fa01140218047090211cc744887496ab09ec5634b19835e0bba571c2b70db92b4e569842911221b9c33d80af0c721aa42d8888500ce0184618837511120c945ee852895a702bc21488910c721b9c33d86a90b62339238dc4290e362242568c5a314ff149c53f4989993e218249fc61114cd1a56201840118051a261fd832f084d10a658c84288a5b0194031823705620c22214c93f10e2019403186890cde2234436828108522184127852d15a110a6023804500861a543a4898911121a24436893f10e219bc446828115a62edc214887516da1fd450e864500ae2d440ec81dd163601ec3b74689808e011402186950e9210a443a8b6d0fea287450c8989111219143448869043e34440ee452d93122224023804500861a543a4821f127e21c45b687f312ce1fd450e86450a591a2649f8b5910e114b6032806300c200cc0ee826b00f20c2457180ba88532edc5b687f312ce27243fa8a1d1432011c02280430d2a1d244c488890c8a0bd443e893f10e2018c0308057015e0fdc5ab8b5510d200cc0ee807901d610ac21480bd0c720c94049888d0a5a07ec337868905562dba5dbcb6d0fea287450c8047008a010c34a87491312222417a887d088602bc43a83f716aa077403c842b085218e41928cab11192db64c488890c8a0bd443e8b191706195c5aa887496331a544c48889127e21c4293802b0afe21841278157163128ee434822f188221b234ac69510ea24fc4dbc87100c601845db46958d2a223417a887d090226dc40b89ef1ce126de4c4888905ea21f422186450d2a2234240893f10e20194031886d04f626dc1848219165a19624dbc989111214cc1518c830b962d9c4058a1316162f6234ac93f10e20a4405786b516da28ec33f8695136d2db6057893f10e21c043574989931221d449f8871160f18cc56bc707142d26265b6893f10e22fec44686fd160e1734325806500c6262456b83129313086411d825110d221842bd898897f71734325893f10e20bd443e84810e0e094c337806500c60c4418982a304d62dfe5d686be961b120457c4a9b8b1615b249fc93f15362fea577c2f510fa110c6868874953724fc2e585331a8924fe5778b7f0aee149c0158a9b127e222473a88850af621840ab8b0c9ceb24fc5b58888927f15dc299857f0af2218449f8884953715dc03280611cea22242bf857910c222141188a9a9ceb15dc520c63514812dfe5bf8aef1d1e222451087fb130a1fcc4e48e750aae3a6e69c88849d2b0d5c21b4e7585ea21f40228043008e187473a4e8f972e2bba73ace7507fe21e425f86bc9d130fe443c4db5838e36d2741c67f0f9539d629980450086011c336867710da21e45f7c3ff0f952886510865697c711cc5b34b41845a36b2577c8690c9a2bbc430822116822de44428b6b11122fbc6d64b79844219342bd85570fb2) (ReplayFast.packedGroup 6 0x35f2421cc4110e21a56033806512ee1c04307465d943a011c02280431cee091e123865d1112210c4308695045a21c234ac65d1112091c34a8843848e086414f888100ca01845f2469590c2089451d465d848e08645734247853e220434a8871048e3104444829f110218fc299865d1085277e2be8cb2937f02bc14f8d771101197614f88810c7e14cc4bb854717b20a7c44085330c7e25dc2a38331180636e431286230cda2db402289bf0cba21a40b086490cb61fec4c289df110a32cc572889093bf14cc4dd465d8d2a21c45b6829f110208bc053885513ca3994151889106a2357422085cb0cba12ec4e586c2937f1a54438897714ae26fc3fa89de94af0a7c4408533008a36e4430857d02c226ec44249bf93de273c56c83250c4a19b45b6829f110218fc17a887d00ce019411789770c1e1c0444684810d1e1084135807903dd1a565b6829f110218fc34a8819102e284c52b8b6b0c4a2bcc4448ad9064a0cf443a8659137e2fdc4464af395e621a434a88190eda2df44bb8b550dda2fa25b5cb6d0d2a20645098a57053e220431f853310872b64198884317c12b6614f88810c7e14cc5fd4a57853e22042bb859d0cba222234ac29f11021664033806106ea295c4348b6b1112192434a888d163e2db414f8881064a0cf41988875108619643fa89cf16da0a7c440863f05ea21f429980450086011c3168bdd07e22b6443c469594ae21a45b588890c922db414f88810c7e14cc00986590b621fd46208547064a0cf4198887510861a544df862c97d3329c4484bd9867a21d25b5c29f1102167452b88690c7e0bd443e853300ce01840228043008e19841ba833110862dac5ee86e510f229944484b6b853e22042ce806700c20dd4198884314ae21a45b588850c9e18fc2998065111a004c2d886950c5a19b45728891054e2fa43044b6d853e22045b68889179f09346314a57853e220452b8b6d179e222252bc29f110218fc2998bd9067a295c44680130b6216642a34a57853e220431f833d14ae35d25eccbd9111a004c2d8887505ea21f45798889053e220431f85331882151c192869517fe26fc3fa8d2d0c8a191c448888518b317546ae49bf85ea21f424080450086011c4e7841b07e626fa620c29f0b3222025ecc29f11021664579888910ea0bd443e81c7053e220431f8533008a010c0238bd917ba21e42388bf70cb21fd44e7841b064a2fee4bb854697ef14cc32288910cf62f8634a862c97bb19f462c4bd9853e220429980450086011c1f883f317fe19f443c4bcf846a318a5d5c21b03b12e8e6b581d896b3166c6dc4b55853e22040338065179d2d361fb862c968719fc3554b23897e11cc27c4b09845209bc61c8aa895eb09343334adb98721a3a556c1c701423992510c1c7014208cc1094977853e22042d885bb00262232349c6370d5100b600480da80270a7c44082f510fa00b443a8481002618fc556856510162e722b2c2f510fa0a7c44086311112110c30e8a130cb228343238e9b10d100be2408af90c8a383a009c69300260a7c440802f1112091e1238c62805f1a4c009802f005a21d417a887d0902019c030844312ee202c3d38a1313be159403c841d0842184c1928ba30ca9159610c829f1102018c03081f1029a2184112856510d1277e17a887d088601940318d2d141a19144348891045e0af44ef4693805a21d417a887d0902019c030869312ee202c3d38a13144222242218d2d0cba184c3238577083622141928ada9443004c510886915e708d4573c29f18c62202510c2f510fa00bc4388977100a272429980450086011c34a862d15ca224453289be92ef0bd443e802f005a21d42408533008a010c02389768d270bd443e8013005e00b443a84810a66011402180470d2625de3458c650cda25dc43c4693843221c414f888100ca01844058a130d2622241168861029a2c240c7857714411a4e438869310c20884695401380262ab610c802d1b4d00a614f888100ca01842c48a9c80272b9c4448047008a010c3a4802d10ea0bd443e84810d0e2ab4405801310e22be444886f104a600a2556c76115ce2224023804500861d240168aac95df018c03080bd179634aa573c02d10ea0bd443e844309020a7c44085330ce21a2c40587a71426283432c865d10d2184c3238577083622141928e7f19fd00be016887505ea21f424080450086011c017888908862bcc3a4886d039a21a410f8bab141900be5798047008a010c3a4802d10ea0bd443e848115ce21c4009880b0ec200ba573c2531b4d00be016802f008e0114021874910c22d34434821d155b369c1298e80805f00b434982551b4d00b60178889155a00b2572c68310d92ab614f88810e23167c31e89b68d270a7c440859f00ca018455645378986290a017c7110a6e00b414f888118060ff4042802f15ca093c349887095cb1c44601808500c601840624693808e01140218ae50e9209bc14f88810c7a1a4c40580af1a351a4e023804500862b943a4829f110218f4349842a95cb1c44016829f110218f40a68843158f023412481f08e230a7c440863d066e0fec05784268d2711bc3438af900261a4c448887110da09ac3888ac695a309bc5d84aad829a2b9a4dbc2550ccd14de016829f1102162429b44298d0618b2016c29f1102218401685770852221429bc3510a6d))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac10849958c6a26544ea86ed09d213ac3a4829f115927564ca86ed0c3225945be86de932b275454d86350c3a10ec6c4834d0e92046c4ca88b50e0a278a4cac61d153610ec31a89d51b120d343a48121117e2d5445c864b0b9a18bc45e8633116218c445b848117f635ec30e861908da119c1bb846f133226545b349d5979618d45ec88b90c6a22fc5e58c230c5e22f431888b70b6618cc45889d5116a120457c880d0f922a6c30e86190b9a26645fd8377097e362421d88b3069211b4038801a979718d431788bd0c6222dc2d988bf0c6622c44ea88b509022be44058b5b1536176445c8d89068615724eacbe5034606a400986350e0a2a6c318861f0c32168c1f785130c1e27540cd8bca97cb1c1454d863107de144c2d180130c1a18140da89d497b3186c6a24a9b8c6a22fc31a8a9b0b9a22e430d8c0d1a892a6e6068be5097618d431788bd0c6222dc30d8c4117b22fec3a4864b07ae2a6c45c4c8189b213543a44c41981a2f9425d86350c5e22f431888b717f6308e31a861b0c96193445c88ab0b16307e0af856e981b2f9425d86350c5e22f431888b70b960f6c5ec8bfb0e92192c2ec88b898071a9c40b86c697f719c45d48b6697cb18d431788bd0c6622c42408be497b318d430f8619025604945ec4bf796ce2fa6405855b15712f9645a8479099a22ca5f0c12b0c3615bc2b68bdb87ae00a25ecc26911592f563a48bd1859222b25e5c26111592e7e2e68b78972f168c1b54b7d835218d45b6c5db16a21d225b5c2c711592d561a88d8896a30b2c4564b4f9ba21a2a594c61d0c3211b423180f701b52c7e04d8a8c962700d425c4b0980e2036a579c0130dbe222436d4aef80262b9e0028c3495cb320447c847912092b6e1af8361076126fe37689be95b30e841c24a7b954611b423180f714e30eac25c4a57864a2e4a51dc09f0875289e0ac820e941b051c07c801f018126fe30c89bf0dba177450649bf8c5e186451386db0352176c4df888c944f04ac51384e91119289e14f88e2941b18bc30c86df10aa13ac44649bf8596238a446c013000e00143f7488586e20dcc1d283408ecb1bbc30c888d191d01863178765110a2494327806111a1221644284e911230d346c448858eca221444888ef05820afc03248918dda22424bbc1a10319224631a8765110a22e443e88cd04de18cc47e8611111a244c240825784ae2aa2446c0130c3a186426b843b0db63624444c12712f5221643e861d0c9e221466682c911812216093888189d610ea43ec0130c3a0b3c1668007000a2a323b2c76510ab186427486e307b236223b2c7650dda215243ac01f031d21c60d3886090d302a421d486180262e7a42ac6190dbe1b74327861f0bba210e00984eb19a200146668019002e085a3b2c6190eca210c36f84eb0bba0192421c7650c3a1b3421d84370692026c42b47658c321bb436e42ad84de0ab238bc64b0e2d1d363258b128967073c42a44af895e00dc25944ff8cde13fa156c27305591c5e33a8cf48dfb08ac5a8469580b61d3232ec62714f515962e68c1e8a6717646a642f58cee36a214fc6831845091e33f8e6a815f14846764067858e237a032c013000a001c42b40638026001400387f880c30b1c471404794e201160098005000e2132021c129042d00a65138013808e010c02282f510fa0a7c44082470e9200a400986370c6218f4446888910ea120411484430aca202c5844013853e22042cc8029008e011402182470e92018400982291819004e14f8881002622340318bd11111018e03189bf10e9018e32e82f510fa110c009888d053e2204299806700ca25dc30785470dce224432286590fea287458f80af00c5197614f88810a6625dc2a44063808e011402182470e920a7c440854316520762030c65d053e22045ea806700c20dd44348b7d0052011c0228043048e1d2410d888905ea21f443a84430cb21fd450e833100c61a544c080bc8d2b026c601465d853e22040098bd11119004e0148047008a010c1238749053e220417a887d0a66004c13785b11476151c43a8325090219744348b7d04362eac3ae8765143a1d844b387170fea202c696868f1112185420f807915dd197600985b1147621d417a887d0902011c0228043048e1d240148b97111208a456c844310c22c2473f880b110a284c3238658805709046314029805222244388253005514b61408dda805714b414f8881005222242ce863110e200ac44686fd0cc500ae123829f1102167431885330056004c2d88a568a5b0a7c4408029111221c41288c6280530a7c440802910ea18f44df4029853e220432e88610b4221c40148695111900a617a887d0886011c0228043048e1d24031848100521fd43f989ef143a259c421852d10d2093c0ee807918da19245e5486d82ce0632296c047008a010c123874910da14b41358ada9087091c204884280530bd443e84430812091c01488438432369a014c659141a191c43480291109197602380450086091c3a4887105ea21f4033806504563104421888d002616c451d887508861974680864511221bd4307465d85ea21f400985b1147621d42408169053e220403180610fea1fcc4e7896715ca152c192865d083601e43098b5717b602f2572c247169d2b6600985b1048e05a414f88810a6600ac52bc1510a9128ee14f88810a66) (q (ReplayFast.packedGroup 6 0x51404f875f011205f40db81bd15de00ec1a684d507c60db41d5851482fb007c53a809b028a1d7c04487bb0d6a061c0be830904f623723ddc14900761f141f48349065a0db20bec01f14ea027c6c38029034a0d3426a83e305b636241b9817d0f753b8e23c84529dc318042fa819c9dbf0a3c146803a9a0b022c01d41f584de19bc3c3880b10320ba464d8aa903ea03a46824edd8cf61ba46474edb8b5208fc3334ed98c8e19244664ed78cf22362769c9f50c723b3c7694ed58b4630c2769c6ab0d5212ac0004e8d8b9a3a32768c6ad0d523b3e2e080009d9b11f44b84ecb825e26ca764c26702460372763c27f04fa00ea762c587008d3b0e145828900753b0635686a9051627f275fc37912e13af675c89f51d770a2451e4eb98dce36aa5a5c1ed169607ca6e7c6ff1b9d3ade158820e9d6b088452349c3888e214c4e14eb38c4e253a758ceaf114215f448d4eaf8af215fc4514e3b923e15fc4534013802638ea72fc0131cbd398e0098e629b9f004c6e74dab802636aa000c013000130de0098c36986b004c61a49fd802627f252ac01314a9280e0098a02978b004c5e24b3580262cd254fc013153d00160098004800f004c0034cd180263342410c013104128f60098a3c946b004c51a4a0580262812608c01318212056009881493eb004c4fa49a5802626924d0c013134125be009896e9013004c404483f802620fa400c01310011f7600987dc9077004c41d497b802625ea01dc0130075074e09181d29d5b3ab448f862f12393ab631b863112513aae4ca88bb0c7e24724b5c6470afa25ac32b4ea98b1a175c1a785729d4f004c4308005000e006c2b94ea58af214a25a9c23d16a53a8e009849b092e00ea750c3fb07fa005a74fc08d0c8203ec07e8cb50c5610aa74ec0130c4a188c30c824913660234216814103e210ac1d5814900753a6e33d867d121d3a4e0cb81569d1f08f467e4e898de6323a740c19903e539fe00980070fd5305e00984e509ce305a73bc6dd10e2085a2a6c013029a18fc6dc854d075a397a4c3c98703f539d63828a169cc3004c7304e71832e040c14e4e6b833606640f5485d8112091442e4e5789022d9a707c013080a00ec3ee838108c5377600980070f71222600982130ae222242b74ddb87aa36a61ff846d1312118c64ac0f714dd2f0e3418bc293b304ac64a4773843a193c2bd852f0f8e1f3c4d389670eaa27642ab855903f207f40b681d903ba0f1408882df01d61cb43b94da78c5215c454081a702c1367600984a1094a00ea6bdcd77125a19cc4874d778cde19dc4864d6b8026001400387b29a9b004c19e8d4b0a8e153442c83af033200ea62ac25118a934ae2ca89ba9a37029c10b47db83a21f6a5f5c5e10dc52c262bc864708e20fcc5f54a6f82422c2229fca6f0a7e1fcc4e48697117e0a8c68d856506b222e268dc53f0fe627244ca88bb0d2e22fc32282a30c36159460588b90b9632e2688c35907ce395a103c4670742081a67ac47915f1339633a86c0990303c428c4b6f8c3e18645b6c0d104cd29be537861d0e9204ac093844106a22db445c4a6f8a7e1fcc4e48697117e0a8c0d481a514de159445c4a6f8c3629ba5b6c697117e14fc3f989c915cf0a8c2b24adf8af222e229fcb6f132a22ec34b88bf0c8a2b7c5b686570aee2b9c45c857d0af2224c45b801f0c7a22c422188b507de0dd429f8c81035206843044c818c3a1d246408cec95cf004c30e861b14522d5469a81a902562b9a5b7cb6f1121329e1a6843696df265445d8697117e19145b686570aee0f6c6678be1003e22e42be889296db2db402880530d2e2dbc53082d896df265445d8b6d16de335400f834d1b12169c6674b6f856222b2530c61d014229825b6c61d16da086430f874900522dbc4ca88bb115624bc15988ac9933169c64c4adf80262b7c0d4861d194e25ec3a483db086d329e30e8b6d825633b256fcca7116a265445d8697117e191432a85770cb2187467288b90afa2db44498adf07ca086400f8cf5125e22ac57680a10256343650680c299eb39b40e182fb031a030c093802899cb265445d8697117e191432a85770c3628a2653c99511761a5c45f86450caa15dc30e861b194e339445c8a5917c215bc0148ced824e10ea672c99511761a5c45f86450caa329c2bb8b0b0afa22dc44983ef15be14fc00f8374994f004c30e81a919023624444843a97ab19bc5e8ccdd0ac92db62d88697117e0a8c4ca88bb161622dc31e8637116222f4240866f149e159256fc013132a22ec34b88bf0c8a196410c86550aee186c302860905f224bc66b88ab037e28c445c8b0b116e18dc00f870b06ea0cec2a2803b0316050410680c28d2f1a5c2748ade96d71fd45a8c6790d4d2b7e34b812b17a926a60a2851a8d2f1a5c0d48b6c8d2f2d445e8874905462b7c4d48b6b069a1a5a620c0d900991a5e4ca88bb0c321b6c37a88ab125e15dc37988b50c3a186c2b688b90af222dc31e88b11a5a1fcc4b3869695bf265445d861d0c36192432388ab11720d6456f410f8ce2332a065c453089a043c06549a993522dac45549a9932a22ec30c86db0dea24bc4d486569847169c3074c0d836a182a5f2c1c106252f6614088ac9797004c303860503820fb4502883f0d5d2ea604b804896fb19bc57c864d17512a6e3378af9149a292a4eac61f0252) (ReplayFast.packedGroup 6 0x28f400086d3829207aa324c51f0b1215ba322c3f7011a1904216456986a2397a022c6450c9201144698ed90baa15a446186f519a2188451686dd1dd60afc66645698c8a192402288d31db2175436b85691102387c36984bb09ae13ac27484e11a9a232401488c7105a23446a28473008a19244658ed918b233145b38ad3100a22ac3c589e48dab06940b046d38da619240228ed90c8a234c44085d502c2069436a46d38c92011476c864511a617543698881008a3b640ad858f10c23c2452c8627086d387e44080450c921b5c4658ed90c8a234c2ea85770afe22540ad83511452189c62c8d4d1c1b026c2204d4d89d63c0a68dc58d1c3d334632480451db2191410188d298b3148c3f84bc58cf62f12440c649008a3b6432288d30baa22047674bc58dce3b4a4f2c1cb0806184c308844f018e020c4c1c09b00ed220602283511db115a616e86450c9201144698ed90baa0864114822d115622542c785690ade15cc30d86210c4e18a479e8083013601dc0f881ef029203d44408b3d0dc6096414e488189ae13ac0a380be8ad30114324822d112a08a4455864511a63b640ad88810c4e18a429185690fe2020c04d8077088204947814881808a192411688951db2056c2c7864511a617542b686d31e111b5e0228ed90c8a192462c88d28dab1b8c34188c08da7260c46046cb845615fc2d98ad28d93147c76241818c7a147c2c38d4c80cf04944af404580ce3c6432481810c42188c31286c9008a1b2c16682cf0daa38341068f408d971b844f282171e1e2f12022c62109d613a436b86d3186a0112364cf190c92019c0c086cb0d92346c440835119a1346e78c80670c9206043658f149103192478c806703021b2c3118f09086d210e23c8aa88303060427584e911021b443668c35108618a40224c3589d613a461a815f1a3618a479e85749a37057c79c4c35839e00140af8d1a9103060427484eb0baa1b7416382cd1ad5060644081811d11220678e8881059a0b3c78448819e3a073c371856b1a35060644086e317d6279479e8441030218ac00c821691030b3416786cf1e1230d40268523110208342ba4c35986a157a744ca2d0dbe191e16382cd01330b3c6b540679e32191c7a680991e9e24940338681121211e47aa40678c8e3d3c49280991e9a3c640338e89122612047aacd0711f9019e32380669e9f191c7a68f1913260b347a74f5384de20c6554880b0ec220f204cc6471e323d347a9809911de237c34186f5168d02663238099117220c4451822b0c223d427a9c6471e323d344928f53059a264a7a9c6471e9a3c644928f4f9326264416780649e9b026432388b91062228c1158f190c22135c270891312123d3449284731e9e23bc7a8c26f17622aa27a7c0a11dda237a7a6cf190c8e13a42758065059a20b27a5c0a104720852416c67b0bba20b2033c0671e313d263ad8b189e8f056410b4f45859a0b3c0034f4382b208524a9c5950696254a7a0cf331e720b3436a8f090ae920c605088309e7f0c6c00b4f3b9e3a13ac79d4881800e0d4c0c048318c8e20c479f88571e32100c7a08881000a0d3479d4f41839e0b340ac8d1a9e7f10041a4843c90633c642ca815d06a234ac4a985730c4e3ce44f288309e7b0d5c00d49e58152279279dcf1d09d2001279ccf33042e346c4f28efc9e670b3c7284f198c8a3c640508f329e6f09bc1744f3585862392799c6450c8e34d44934f3190e215c2359c51f0d653cbe1988cfe9e5b2c143fa4f2b8562098a794c2bb05723c22792c15d046e163c7924f27937a029c77d4f2591122b12791c1a10c153b3e2c685729b2f1aa47678d969e4304ac1ed81a91e3f001400387e29e3b029c20184409e370aec01481c7045e0ae457782129e33100c20087e29e2f175c2ec8aee9e2b188c0548f109e271834302819503893c461a884409e1f13ac054804f0ad60604220840300913c362ea86f50dc13c2e0e3823105a93c261ab8359000a006a783c1c7046229d22afcea7008a157c31384409c1b1b6c706862108820d640224f05848e237a781c4e910c12f160af8bc508813c062ed887098b71a0462d4eff86a6013277ecefb0aea0d5c00b4efb8a46005a77cc7f50b663bde4f78c64808f15bc0af80469cbf16542b94cd182be0b345f586210ae929ce6ce842a8133028404c49e58bbe1784577417b8c7629ca04cc17b01323be411981c7042608440af82cf003200a41aa8180830b18fc0a78e5f0a9d06066688401088105ee04c8a2102f6100400c417b8c8e3be411981c719fa0b3c166806509d20284510809908820d4c00c40999df23bdc11981c70132020c4f2821304220b3c0148efb1cca100c274807708820f2c1ec80c1030a05ec0c081eb03e203d431d829d1cd6182277dcef90132071c119821304220b34167802908062f1427484409df33bdc32288e49def191c3228ef5124e3bdc3f184011a713bde2018d389deb08cc0e382c719f93bce16386830dc53bc631e8d4c8f7b1ef427e4eef8af2087c32d4eed84722822775c2c10db93ba614f86dd0bb62bba773c08903dd3b9631d82870ef207bc04489a494eb0574109417d8c8a195c5c18219122205f44508225045a232c47687bb838e28840508cfd185e061e52e802882fb086400f817d11da088c4658b531442028409d815914ba21820bec01f14ea))) (q (ReplayFast.packedGroup 6 0xb6c7da8f769ccf399c46f4fd5808a3e8c4954fd39eb63e2c7e18fd186ba1f92232ca6f08c9118612e85350a76118420284070f65118634084e108c13f3e66b86569f4b067401d4f5b9eb63e2c16b8fb505a609741ae83311f4a10f27adc4e11eb53f36496864b12493f2e2b288ee9eb71a047ad8fcb080a101c7da804905a13f2e23384630246304c7c3c05305a13d6e340825d0a6a14ec1678461080a101c00a80171f9211947c180db12b703c405e44698d020ffc230c62d08ce118c0398fc884bb0a8c192857708c20fe47c584690d0a0f4c06c825912ae3f24231825d05660ac415b8f950976137c78f8007111a33343e2864d1eb5097623083f908d21a141e980d91f92118c12c895704ba3e2c2bb8f8712b60b64197804a92b70fe4342895a9f0f1a1416182c707f23e1c319862d06322a327c3c32509760a8c26f802915de39fc10980451f0d3f266098317009911a62308f8b08d219f41e98f831ae5330e4c68cc29f8f071c0f84fc58b9a22e27dfc8d3043e22fa7c3c219109d3d6e2d98f5a9dff08bc42344699f7e11a42308f8b1dfe0b6c0d481a11f0e0d94305870709763e2c16d83f905460c942bb858d1f563e344278fc508560d7419789b500d2012a7e2c6410a7e087c4604eff9f7e11847c58eff1f870ae426f8d6a9c8b01147224eff9f160fe415c843b17922bbc0538efe9f7f11a42308f8b05ae0b4c1ae832f136a3e96053804a9f1701447d24f8788c20fe4029804f182611947c184630c3210aa57dc5cd124911a62708468928709240f7446988c21a041fc846318260f443f2446188c22a8c57d8f57128611a47dc8aa307fe2c0e342846b01b22a3257dc4611286168c57d8aa308d20a8c7c383250aee2c0c25d84df1e3e001473f8ccd1f46213c2d382251bb93e1e57d8aa308d20a8c15883250aee2c0c25d84df000a018c73f80450b4e213c1168ddc96071a1455183ff08c52bee3428aa308d20d747e08aef1311250e230868515460d7415181a9034a0acc16481a105863ed4235846301b20964025831916061de435886af0c5e14fc2ba89351f5612ec1ae85770dfe250c57d4f758cea3a3249ac935119e086c4784935925e24d257dcafb1eea20646724f758eda284c32b81fb119d2bee48189191256234c57d8b8296070d942d18f8a909f3e547c38cad0d82206450986571ee911865818461109d3ec60e3817a909f2a8c2348fb1109e3efc26f84629f632a8c7d84fc189ca118c7dfc405080e01327d8c3ff08d511861ae8fb10c46118421b484f800e001442783409f632c0c5518fb108c93ee626f80069f6304ac3118fa189be001c0028a8c9f1f1c043054b039f622a8c7da846b1f42013c7c785910c5e2c0c41a86b09f1f3ec45518fb508d63e842318fb9064a3e3a7dec67511c93e3e151857711ca237447086751f1d3eee02289230c9624aa7dcc04f057e1b4435486af0c760a6c07a802d06813e865518fb11f6a3e842314f8380d63e0a7dbc67111c53e860d081a906ca0a8c19285770c161b442c685a31f2e3e827dac405080e012a7d8c5a31f613ece02289011706245a656ccad12593ec67d886810c420d740d281a90aea19f433682a3064a15dc7d0cf8d05460c942bb8fa11f1e3a2a7d8c6231eed3ebe0be88fa9f5b23b413788b69b17362c40c4763924222fc46988a9124e23d4658821d04de1d8a7d5cf9311a6193c4934fa98fe6272436088e49f333e647d18fa78d82272c7ce4fa58256048c60984649f47011432688ce9ed7011449689211ed63e7a7d0c9211f1e24aa745c91b1d1615927cac6711f293e7e4548b4111e93e764708f9b99aa195a7ccc8a9125622fc11588a9124e24ac4b588d29f2f2a2c7cac67512593e4e325864d11993e46384860a9f1f011425d852f16361f1c4e486c11b2336444814f8d946624aa7c5c60b1f1313343854f878f8e1f344e487fb0d82195c49544698256048c232c4650c4611a27c2c8e3112e3db446e4f8381e6036a7c0c92d1d1a24927bfca190a5e23727bec0c1018603e40484f7b9dbe3de611781ec9eef0d7421b4f599eb223ea7bac91d195624a27b9c64103d93dc61228cb49edf24ac454892d124222fc7b6c5b30df928ce48e8923125215945198caa9ed726346564f698b9a246a7b1cf6312593d9e49589211ecb011458d4f63925622a44908cb1117e3d8602286fc9ebf247c4458925114e23443b988bc9ebb06f40ce4f5b8d8228cc2944f59890224427abc68508c611a430e82590d613d563388f4f92a21a2c473848111d53d360228c0a9e83086410f821319991ede07787b69e73034407f82669e43069416c4f1d8e1226a25c2c045170935f62cc8d7c9e3307441344d2d808a34b26c8c443099a24624bfc40712fd20263818d9110110a363848145048a0a3418981bb13c63c5626c84d51e3d0a3612281450e123b7c14683ed1b42146c00984d909aa3c7c0dd83111e42182a6d0c7091b413c2615c83109e07070c2c7818c9dd71f7414982b104720c2a773c2970b863242547c63b03922a3a4dcc7fb130a155c1e287f312ce07f40fc8345022226e21e9c3f907a6304c2354ed980763b7c7734ec587563b7a744c59b0a99387e31f862d0396006a668c61b0c5207c2440c51f1101279620180a5088122062ba856d0b12058236bc3f70c761914046842b0756) (q (ReplayFast.packedGroup 6 0xcbc2d3803b205224bc0aa8a33000e40ce0da819c946712ec1ed8d9b204e09840e68a329f4b0f341ed860a925f09ac76390272045213e80790231f763e54497884f1656173480e4b0387fe3a1c7d283ff1d0e345c58150318dda0a7a7c0cf951f0140be3258e8ca05b19d4813502b8b9a228a814c92b1b223d9a807c921201e24b2813cfcf0fea2864297900aa04b177437a896ea04724a4807891ca0431a142318467073e034401d501f87ae0f6c2ba4773911e248445488bf0ee6234a80ec8ef054e2332745c8cb11da0a9c745501b839209ec7b85019854e405e2d988eca02b0cfc234501383924022808c7fb130a1d32807ccab12962bf2805c91d114223b47b4900aa01b23f444d88e7173e2312519c8f114660a9c4674f6b9ed624aa805c22d165540267308260a00f021c5464b6396c631fa802c5571171400e0288f8288cb119421d4fe39fc624922f2c6810dde1792800c43706861d327ffca8b0d1d3ff647288ad18fa23527fdc8ad155223527f3cfe711593a1e2cc8e869ff33a3446f4ff790c22bbc10a4ff58b9a237a7f9c21903d527761ff89dc9fe3238c7f2cfe511b5003600b801900193fbe45f822911e93fb60e3823103d93fae65488e49fd308b444b4fe784de2352646c0f519193f9624088d69b27364c32b4fe38902244a7f0c8cb116e087c0ed4fdf817a030412781468847108c5434fdd80e2005a7d7c61f1f5d3f6e0a48f7280d301a400b4fa19f4223827ecc3d51825330e4958d9119853f5e0228b2a9fa7235415388c0931b238446e8897115a237c472822b194626345c94fd188c604942354f7f802e0842743ce87064a15dc2c68f7f0fa6399a092c1251f053e867de8fa10cad3f0e75186569f5f057c10b4b3582be2cd27d4c657043212ec06281ef1b8e0c1c181860b0b961af440c855b19563eba7d0c7f50fe628644e486bd11ba17346558924995b3e2c21e492f925e24d445541838c4a060a53fc921125a29fc6564f8d95722372661c92b198632b2751c7f51432237465588e282cb05940d54bef84fa238a58dc5cd170925be0dd860a8be3123c543427d96ce2372104c5a304fa0cc410443dd83420672104c27d065e082212cc8cb043e22da104c5f1041209643ee82890926169c2c6836504fa0c5418b84050d0a0c945f7896f056620045ee80070c760f6c0aa83dc92df25bc20285771f423eec15182c31636247449588a51246233c5cf88f096373a8c7458b1b0a5e1f1c3e689c90ff63ee47e58b410886227a751c9211232240c2218b1a8be309642c6820904fa0c5c18a836512de169c202868508de0c942bb8ea31f1a29ea1eecee1033a3c8c2f883dd000d3e3678e82a31f1a3dac1518e8b0a5e1f1c3e689a7101a2d9c7ce4ea3841209f418b831506ca25bc12c83ab06d20c64192812b09be3ea4003496f85920b2c00384e50bb60f7213ec5a704f90d760e88a8c84fb25bc19e825912de1264743820905460c942bb858d06ba0ac413e8fbb1f1a3dbc7cd8e911d1509f6751827d03923dc21aec25906ca0d74743896f0932123c1fc82090e163c8c7d04bef82562fba7d0cfa105b2049c095843e9f430b147d087e49f3313846b8897b0db535c627087e488d30724234496f84b21664543469b824e2bba29ace6104cd1186112896a84131a6c198820885a7125401d42098d360cf47e8825908b2115c34d853d0a6a14ec1d58d7106ba161c2d084e108c21f74104896f05a511867dd812b09760a8c2bb8fd308c223847cc86571f86335a7e9c457099a12e47da8fc983962a327dccfb912053f1e2e585749f73159447e4fb58202040c0f942db80a20b6a7c7c2311f8d3e2e053801692df25bc41f82f903393dee0e38f7a93531bdc4d44f5b84663f1a77fc1c71dfd3d5e09381230092073c03b469b8b46096434d84991d0e11bc15183250aee16347dd8f569e4706a47914f579f6e237447185b31eb50b6e02982da9d0f13847e84bef80a2048c609846c8d3709641d58aa306ba0d945438e87001210145f78f570cfa11b4270812b080a1a6c7dc4bdd83823e3a34dc1a903423e3c30582d30d3608265ee820908793d5e12c83ab06d23a1c543835d15460c947ab8f8b02563ee42d18fa9834a06a425d82a30aee13342ba84b91f76040407e884f043203127c5c25906ba2a1c20284369eb71a2c40588050ab6272465685291ed21afa7abc00917de101434084e108d92fbe07b812301b511a673081f285e3088c32b425d87fe3e8212cc25d0a7614f47c582f10d0a096423486930d620a24145828100760e7c7ab86d117dd11a612e833d04ba16742344b5f96be1592234c25d0a7a0bc412c8f8b0a6a14ec151857708d23d6c1588fd51f2a0ffc7d284bb099a137c78f8007000a1b043f5800b0fda20645098b829f4b1a144bf8fc908c53d6e29d853508d23e2c5f7cbef05b10966342805303423ed46098e8508d6012c12c80d1066a3e925f7c53b0a6a2fba742c685080e3a125f7c68517dd11a6270846885e3097429d8f5b05e219f434982f30d610bc612e859d05e13e9e65988fc9f3b32cc4924f999faa3e72230cfb71f510bc62308fd31f6e09741518fd709760bc47d38fb70aee16847cc4fa789763f542bb85891f4e2392178c25d1eb611847e98f8b05b63ed429e853b06ba0cc4546843d039601a41784fd79f16) (ReplayFast.packedGroup 6 0x12ec2238a1913de17e432a8cb3130a206c2b282a30f6e297c46847b799562d9c57e839709e2104c3db4cc3971a3ea20bec5991142173437e8fbb0aee05f43208cc3045a089447688cb038e3dc449d8edf075a02ca661c961194505f647d817d196531de3848c09828a278a0bec9850ff605f2595c2810d5d1bf62cc8cc30cfa3eec2bb86751eda228c45c891b0dfa08ac2d885b50cae02cc3fa87f3143a272463b88fd1656200430f8f8919d630243604ceb8b961c0444184bb19d6244c24983ef1f221abc181851899d7174411586570fea287450c84c519d601ec0ee4f898c3e3eec11586570fe6272433e8c0b18130a8c60488de965722e4451822b1656246a63bc67d093218e470e8c7712ad2cae47786570fe627243fa8a1d1432220c33a8b2b0ba23e2436082a91a4a33aa7c4c5d10cae1ffc38c87f313921fd450e86750d763e2408584c505d2244c13584930dfe1aba595c8ef0cae1fcc4e487f5143a19d45958c0b022a12ec7c484c31226124c7cdc6ff1aa53e266928d089edb19d47dd85770b9a32cc4c287fb10363e6c35e8e098976158a661c5991986249448f88a715f622f41158b8499873e2416e85990aee3eec7b68cc303ee3e547dd8e09171a17343e988170e9a1af41a184bb0fc938262e6887f114222dc1158ca316561fec3f9898513921d342b283c31c113db645188b91eda246a7d4c7d319653e8650c8f8c99873eec7cd87f51432330c55c891a9f133eec2bb8fcf0ff626147ce85770b323eec7e787f513de1fec4c28cb3117223bc71f891a9eef029c7afc3490035061601c81849ebb20fc7ae443987fe133421c493b87f224ea795c8b1043e231276cc897044a2302751c7df0b5d3a1e0e482669cff0734795484f909e24aa3f5c2cb058e0b2400287ea9cbb0e1474247eb85460b2416587ea931f2c4c7e044e589ca263a3f5c0070fd5393e14487dc8b9307442e44a4f949e1afa29ac1c90a6925be4b781509b9b091476c4d63800a39fa68ac1cd1cb90b4e24882d2906b0acc41a453581b214d44bf4cc38bf23e6a51fc1d1147d1d5e39687570361303655f8564855f0abc08881fc96270e0c0264aab80722c4a29ac46d074214d24c6cd1504c125ae49288a7125223cc468822d12d5215e0cb82a08fd71fc442b87eb08c21ee24b7c19704c914ee4e5856486cb101400380d708d902ce29d83ab06ca16641a084050165143e478826f117511666178ff688af0114491864f119d0da6287830e86cb0fe4059c0b31eed0d7600d8017087d082676382648167168c1b282090a76116422d83690fba0d74661896f036a0c5422b83ab0aee26342c685a701663eec7de84bb11ca0c948058d8b125d02ce380883f061e0c2c059843c931b0d942c18fbb06d2082429d845908b61f744b78fbd097615dc7fc836506d2082429d845908b61f74472896f851209921b2c53b06d21f741ae84e509ce1b9c1b280070bba30321b4c53b0756358c26684b9020603f4080803508b6116425d846f04120c942bb84e11f2a2aac53f83690b1a169c7dd815312de26347f98fa092df11bc5c38263039a3d7c062821912de248c48e85cd17f525be4b78f9a95571334270853b0756358c25c810308b6116425d82090aee160c7dd82651555358e197835d8a760824743845b08b2115c1ae82689987137c2718006995f133c2698006985707243164b03919212044624aa78392373241ac1bb061d14ee2d18b03080a14ec7bb453d8b66237229dcb03062e1014004853d154e19f42358d63106a1abc35889570a7618ec19284bb0aee1b9c380858d0b4e3ef47dd9029204e2382553ccaf0d0219b429e84bb160615dc7c484cd065e16342d38fbb154e30ac470892f201620642ad8a1315723eca553c577064a19b430c86250d023e242c685a7131a0cbc196836506d20c5420282091dbe10f47278aa7198626347dd88e111c63a8c055813f1f513e2625d85770b063eec7fc88e4995f13846574ee18886236a657c209160614f418b8331080a11ac0048caf01e200d46b188351fa212ec19285771c9e16342d38fbb11ca054c4708fa11fe640b2727ce4d0aee238410c80451f852aae4728fb71ff124be7fa86bc8a7b2c0c1968b030d0a0c5c202846b01a214f4104803b0512266c358453d89c22c0c18b8685080a358c235892f0b1a14f2427c8cf054e23c2300c8ed1496232a29ec0d10a7a2aac300827b1f1118062bb832504d618042f68209109e0cb4763484fa01e408c7dd8f9509761c2c813884f099e001c0ac81aa95570cd47638f888a7b1a141048aab0b4e14f2519c48116f925be59587f51c9e3da229ec53d02aa0cb44b7453d8a7a0cd44b7cee1007524be581831706321a142028d63062a0824497858f12de07241308e61050609ec1d2901f146524e649c90098446089444c4a33800e07147d2496f925e163c5818317080a1a142358d63066203441048a3309be001c2ec900900720e944b782a0a01324bc5818405062e1a146b1846b01a20cc42c782091466137c00385d90076064c1b2860a9467055418c8315201200ec1d283330c861f2c519901f8bb2182c0cf8574946728cc0035009863240cc0038261039a28ce0b0901e925f2c0c3428209125e07241969008925f3eec5818317080a1a142358d6306623e5406884bb04120c942bb8365065a)))) (q (q (ReplayFast.packedGroup 6 0x1a0455086971c3a3e0c091820a8d2f082c34b88dd1c7e23525f7c9ef08de2fba635c0450aee169c7e74b7582861462596c24f06212c9604d80169577011432b8b83201213847824983962a159249dc36711ad1ede1ff81c715da288467e84df09c600a2292c31d0a491dc60a4803a88bf0a8c12343d384462c6a1ddc3f901b207444c143b98c8a0ee41978fc8877319147398ec51ee10ede62e8fc8874710ec1a4806885170a041598c8882fb169c1d1867d051605f44958fbb0aee22a41db88011342187c31d8d910ee222fa1dbc17d1f76166449583a3115224842bb88f5045a195c3fa8a1916ea3a340be88e502fa23d47dd859912560a2c1d183bb123236444818927077224ac4548577045a195c3fa8a1d076d0ee61d1867d07721eda1ddc8a91242249c2bb8d97117e08ac1e9865b07761fd21e9c6ff092619f41e98d908777133c2698f1f0dfe124c50c8c9f0b62239422f86ae8747169c0be88e50b3205f449683bb127624641d1901b1ec50e8e2cc817d124224ac7dd8577120612041d1493b899a0a2a2fbc2b30d0a2a9a1ddc59902fa22a4496828b1242249c4958fbb0aee23d46408f9f045a1f043fa87fb143228744c28b75099a24641dd893b1b8222fa1ddc4bb111e240c6c886fd09020a6427c870d0f3a0f841dd8f888517169c145428d8e021abc189813f13490a2e0be892b051a19f414589a1120617dc48c8443100218ec45f861f1f7615dc45487718456196c55d88e50cfa0a043b84abb924e1fec4c2888f11a626e462445f782fa0a3414588010c3a1c042fb828111c90a360be88e502fa16647dd828d0b4e3dba146c28b20360a2c0be892d0b3224844958fbb0aee240c6588abb0fea0a345c1891887472cb45c1428b82fa239459283a30cfa05f4144828b0fba383c4bf87e2964b05f447283a3164a05f448c867d11ea24ac49385991f760ee43db8fef18d627d42fa895698d715dc49586570fea28744818443076f0edc45f8e071ecd0ede49584430aee195c3fa8a1912422bdc45f87fd0e261fec4c28a1d111e0eda592c6ff164a18742fb47b78c761de42fa8daa877305f447a85991242249c495888f1f7615dc2378499093a124c48189191706110c3fa87fb0ffa286450e89850e262bdc1dc88bf1fde0ede1db8d250f6e1c821dcc67d0d0e3eec0be89270b322484481892b088615dc5c187f50ff626143fe871314322bdc0ea83b903aa15dc5c187ff0e321ff438987fb130a110c44785a7115208b41db8c6b02660ba4151901298d71c843868ceb0e5a1e7408a8fd0876f173c2aa83c3076d0ee644785770d120a64099850107720f843cd87b78f221eda1d1c17d0b3224844968c81101631ac0be88e51f7616640be89211902202c7d4892d11ea24ac2bb86850ce232c46918951117e07248138dc51ed6240c1fc8463074600ec0cc8f7304322e9432b4f6b8aee3daa813cfbb0b3205f4640880b125a32c433888f512a222fc059902707f2190421350279a4615dc4818f6b8b4e24b4490892b1f3e3dac3fa840d1c053ea62378d22990316640be892112563eec6404d23925a2484495867119621a2c4058c819426169c7cf445f892619f46d58ec30c3e1a8c1f680b31e460ec422f8268982304ac69149eb8cea08747d445f789261abc2fb89a5092632044f54b2f965e327a1e9c63913ea1aa44d28c1101ea0f4c70e50238b860a4c3574db7800e36da80fcec705660c3a7d4cfa9006328640184a5194a21fd259cc6751671403e02f805b0a012c660748b189e9301040748f48a017186c0f64983810a260a7fcc4850b722be20bec5a702f91c6e1278145062505f62cc8fbb02fa248c48e88a50e3616c433a85cd1ff21af440c855b193d3fe67fc871b0b861f744d285f502fa12ec4708dab01a218744f5471b82fa1c6c4704e8d893235d238dc17d124619d47dd85770e363a321dbc29909f21c341db8eeb8f3a3f4238dc17d1ff222944918fbb0aee12ec80588010e020a0430e863b0d5e22ec3ee81c11dd610ec46780931966087438d500b897616640be89230b9a247445288f116f2158c4674d758c7235d27fcc17d0b32247449485771986248a7fbc66f101632ac0fa4ff3858a0b0c6b14fd1929a0f8409884fc9f8716e437e894b16193f0602d805d05d937760028ddc9f130edc2aa4f758c7600043584f6d8f360f82782c5631191390e33784c3098a25343868e09890e09c4347439b873614a2637c7ff0e321fd44f7827118de1a3a693c9ef143216e4752839715f12b061398ac096eb15dc1928b75016533ae38686891a4e2532655cbcd1c851ede1a285588dfb0c9c2dc852882fb19d437e85991f7615dc0be88a312361edc6758b8d124a18ec65588010d8223bc40c8a13168133ae2bb87f5102e195c3608219044a0a8c46681c719f91ede48d88830cea15dc3db87f50fe61ff450c8b8d13921c4c492863b100223bc655899d078e33ac47e8af71b2e244c26284431c5225343cd83e11a12344c09985009b2f18ec33e84930dfe365a675c63b0cfa126476985f5016635d2655c2a31e091ede25d8657044a158c466417d8cea1bf47dd857702fa1edc74684bb195618ec4008b1b2012158c44a4cab9986229a3dbc675163608b411287b70c7620044618e091d191ede7ba87b71986222a49dc64112751ede7d48219044a) (q (ReplayFast.packedGroup 6 0x239c82588b0814f0ffc05082410cce029c1b1843c814f1edc0508241014e3df2828c62f1db52b662368ad908cd0c661b883191109289e0e682c3144d413e5af874ca09b18bc814504b843607ea824c1cd0142090473250478052084a822c3350a8d2d965b286be98c7094c631504388c611b406884b8a06b1a1481a5041925a2bec8204cc38af6330a54dc5b31535410649288f3123e24b44538b7911a140fe2de8c42a07b00d40a7883aa077167c125854ca07307247308e6303de053c044803a97bf21840038aef199a34545ef50378056234a523c76d148d40d6273903385961b7a817c21b148d40b644d8227148e2312727c6850d52393c35550298b5226da813c9250e2e24b2412c66f054e086c4124f058cde3c12811c24117412dbe5fc868c81f7051c07d8b6ea0271a1406b846718d2099a7fdc14d0317063c0c5819f02cd3f461668fd09e8708f47a14a638e0a168c1f78a629fbf0afc7e8c6ed0bba1b720edc40f03b53f3e0de814b10e93f2619d803a932f0fbc4cb4a3987d628e27d8c07b090610724dcc57b13713ea600f8fde95a7089c56944f5808a13d27a0caef1e813a562008e9484bb138c12e4c35859a30d27d0c12b00cd3b9633f8ee49dcf19d4817485d851e217251fc685147d27a602289e88daf092436b4ee387e63b8a6d4c6811b5139be1428e6e952718ec37f8ee7140a3b42404c6370e062024549883e9ecf16a47b349b98c9e26e2655c66f19553e160228f849a8719346a149eb8c9e27aa569c57f15a52f563258bd4851706dc145446587fe11925a5c64116953d064308f40814f073c0534ddb845e376a3abc05d0ead3e7e0228fce9f3301147cf4d93808a364a61ac5e118693ba63418ee88abf2bbc2af4eef8c9e3bba772c1c91dc9217601a885c94cf01145334807808a201a52ac63714a91e9602287a497df1a0c5f743658d0a0d927c7c03920253e263408f9885e3011417849e98cee27a23ddc2330f753b8e3398ee29b5313846d44bcb8e122f2a548c7031521280e31e8a02953f18f454f43b78c560eda3dbc2330f6d0ee61fb83b89673192c59c4c1789ba305a272c68109c92f762e18bdc901318dc4044f398d0a3ce2653c3f7194d015e28f8056972f0fbc5cb4e6f838e39ba6d6c0451b592d060228b409a0301146804b83808a2e0a32dc0450cb5196602286588caf011432b4655808a19527c3c7012045082e37a820a8b931a142e4493583aa24d27c1c22f1f613c5626b8f149ee718cc76a47798cfe1de21c7c38f06f91f6e35a8f96833707243ed40138336004a43ac24f10e93a3602d805d05dd0266373899117ae264c2ee809897eb006400b821281b72ddc06d45639f563a3448940db9b2e036c31889ad01b618c46cb866b1ee62fd437683ff0876024c2b182350432237c7d588d511ca23041538ac90ac92fd606d86311b2e19822b1c0db0c62365c33086ed11c60ffc21d80930ac62a2c7d588e5115a3fc446a8bf511813dfe0a6818f031606dc0b34f7398c6036a7b7c14d1fd93dae1d585469e0b0a9c10d8f049ecf09543344c538322183a594c76d19492b466e88aa8930f095463145f18c6a08d433140db930e036c6cb870507de278c28980b91b860dcc18a85f0930f036c3828d970cd1036e4c38d971862261c34089650bba1bb427286df0c3a036c091812708da119c1d08de50636262206dc61d000a001c5948de5006e0e8406d8466930f237c46d88e3130e314c7b388d709022b427b3c2350496239446e88d51182225c7fa8b789e0b1ccc0fa4acb959607d24c3c3ff130e365c21d84370cce1864233846300e20c6c1ae4c5384a6365c6294987930e158c7d5498791be0ffc4c386191b1210ec448834915b232524c3c3ff1e0a1c1c2378d97087610dc33380930686239446e88d5130e2b4656888ac930f08641258235112e23042bd82a7130e15627b1c57b15713c167828a17132a18d46cb866908de2b4610c88e311aa3e5c5688ffa9e0b365c762c2530cd13a3648888f9123222d444f88c90af627aa71fc3af074e183a053c0a71cc9387618d801a8f471e8c20d4e0f834a059a703c191032607ca3f5c0050fd5376e0e38f1b1efd365e2d180b29a473f1445f4ced9ed22482675c21d117532562318c9508d932260a68f8e990301447c3439b872e0e6a60bc6f71a812fde34083d91bb5263e0228ccd05e2018a4bfc11d024e030a2fac1bd0611082e2ee82bf0dc102ce2cc80b282fb0e8423640b382fa02cc640820b0bea305c164882c8beb1b9c34086df05920b2c2fa420b82fa13840be8681041605f40598c811252247434082c90596358c2bb8bf712fe263a5fbc46f17ed320605988e08beb13946b140b382fa02cc37a85f498d70b046b54bef839a2fba059c17d016617d25f7c2c71dd239da3f5c0070f8917d627085f4816705f427080b28d2f190442340b38b4e05f405985ed07fe316c65387ea8beb1a041ff85f4816702cc34b817c95770b3436e46978d0235c41ff84e115e610ea2fac20b1f32138467640b382fa138405943a39f421fd2059c17d0dce1bcc05983a30fea27bc64043a38de601142bb83a30cad02ce34b80b302f90e8e2d38abb0ac6402446240b38c820fe42fa80b31ae20e8c216469782fa1b9c2fa80b30de631ac3fa89ef17de1a5c640c8e315433fc413e469791c6) (ReplayFast.packedGroup 6 0xffc1d080d520d3027c4ee40d589c21fe41ff83a10d020d2406a498987fe1a040938123040e26221d0c00507413d162ea86f50db52fd61678f45000a2fd2644c63f1911211e30d8846a0cf05342a55065808a380a75cc14d049207b2635c6df14560adc635409d838e027475c50638446230281ac8fd11ce231447d857905e13b8677088d68ff340d427080530ff135c6237841c8ff30ffc3408d7108760d243fc4c2b8c7e30aa830c01f1ff5417e41d814b007524de11189368f531d243d48ddca0b72f7c6b5498b83b2262c32c5057845232545544e4591fe23ec48086711c8941261358baa8fc716543f14c678382181a3e6c7cd18cd411e7588656a087007c05e4207840e11b281ac5dd0592316a80cc01f0311404e2c680b29fc317547674fcd847a007c3b14e818fea3e7a563c641158d319e3fd865693a7004c740478d926a24c445d43d1859a3d1a103c3d1040d0e5e1278c66871f274c32b432986521e341c74393872e0e4c27c4f3f8432335c66a82bf04213ae611982109cbb0b7c0b64e1d837e05240c74b3787be2cda6fdcdfb161537660df818f0332182264ac80b18b3284c32c4b278492153256cc91f117a3d8445340d595b2035400d4179837a0c240bc819c953727c432a4a4d8b66299a51fc6391d71267e48e85b3125125de48f8fad1fc119260ad864892cb0d2c1b547f9992a0e1456c803714dd1f8e0ad85728507072414147978dda339a37dc5d512c90eee37d84e117920d241dd835c81f3051c07c80fd08551bee1fc868109c21e5c5e4809b1e7e32522f2cc8105a200a44bb44e78c6a2c9a272c15d047e222416a431f8c5e1bec33042d38d0a03ec16984e7059640d46ec85e50dca035c16584e700a21a1413481c9063e0992169c0fb0122162c376903109ca1754753417d85922faa07dc685012205f44cf852301f6035c0958cfe81f703ec4cf8629149a05f207dc0910b16267c30d866b05a603ec048858b133e148c31486270c3605f425d86850fc6036470e80530bb2099c3fc8a9b0ae600a451f4a9b886a01dc0f286668ff30d546348e5c8fdb147c313861b06a20c6421e80b50ccd1f8e28f852318b21fb43f1800b0f8a1fe43f7848115353c663ee8c689c3b0b641344cff9e320122627c3511fd52eb63378bad0d79310647982a711a1267e048817d09c6162c2028365133e28fc820499f8b164064202c3d707b615b2169c4cd02f908260d1819f0add05f604882090c4e0b4c0be8f3085a7267c048420984120244202858b0e0a175c1f3860d0c0a06541698512933f0d6421b44058122162c202817d1e7a10da3e8c63119fd0826342809101f60824313899f01b224f40be846d06fe1f424cfc6271e6105f634280d902fa24f2203c56b0c110c7e634831f06ab00dc62742098122162c34284050412175c7e6856d08da0d54620420981f60824048858b06ca0ad409380d70d0a101c23681d100920c6c4ee47d18972040c2e4417d82fa1f42203c685133e404a202c405080e41021b2cfeb005225ec2b742098122162c51f83ff1e6229641b28a3f0122162c82084051c3a082480cc34b1fd50d9607d8a3f0122162c3429041080a387480c831b06ca11b42ec80d10ade12e40cf83af074e1822820c019003615c270ec68508c6119c06b8e1d1fd5406607d80910b161a142b8856d003221c420280d7133e31a413240fb8c5e03ea4cfc1c9133d0e8600383a09e63148c1d0484d9e6221326d3c34b1b4d3fae2b888710ad93f361ea83d10ad93e063828f66812302441ff84cd163d0a0e14182669e7331ec51a4f2fa03233125bfc66f16fd3a160e2819304c136ae0cc815699430b0c1344a4f8cde293a60ec10b05d102461ff809109c21a046b8843b0dda2bca5b8c2b70dbd0246566809093d715ec4f54aa180621f4a53dc87f12e10e8600d8017088108263428051009e035c02483650742082206dcfcd1f01029e0e68cfc8123024406d84bb014e18bc53d8631132a30745508b70983b3ef440289c91fd52dc67de8fab20b624b253dc0a70c3e024406d84e3149b137c412c0a10482411c67e4763837205640c640a7814e158e2d18af4814f024406d84bb014e2dc447188e5151622b446a88c11c7232a2053d029014d02460488a7b0c5e18d43188dab1f56209425d87631f2a41042b190531942293472747638ec624b2412cdab1f5629ec31786310c6a265404883ff086e3e54820856306861d8c6508e4f10162d6c412855d11dd2096405855b03b620944668f63112929ee2d18667049a36ac7d580fb01223e5460e90410ac61d8c53d84bb20a6205c4f78e4f201a23ea727c48120ad29ee2d1866701f61a141ff8a7b087610dc05a834d06920dd41f583852085307607d85a307fe2c7c26f8c1d151a14847974c1d8d0a0ffc0e880d9013601dc0408a3504ce31a442b8e85182630726d5c0912091328680687368df3183c30281a3038903ee37c8e4f1b56127c4d24091a052417c271861f0b4a273412a801f01f63284062809b1e72024282fc3ff163f10dc21d8349163d41764f78d4283b709bc153821b1a8627bc50e86a703b61a3a412c8051392202c3b6887f104a232a82dc8f311a22bec153821b16c9415e72b905711d9062e0ab818aa0b336c43a6505795f231f482ac5b3116d414e59c901d0d813df631a8af48f6f))) (q (q (ReplayFast.packedGroup 6 0x632007c8851ac60d7432a87f5143a2bbc430800f199a22146b18f1515de0e5a78ac0970e92087c4c0813f15de3ea4781c007000a006c00a8ddb87de169c1b94dbf8386169c6254a8d910a358c1ae87a893af416c78f4215857a08524d5cbdf0f6522160038005106e168c0038005003600543dc8aef10c226ac0488885087e18c461884ec880f0a9c10d8406882f105c0ee47b98b4636fa1aec007000a10e4546861d1cea001c0028439151a0ffc30e835d1daa13b232ec639094610aa21ccd630f72001c002801b15de19744c7800b088636dc21c835d0b1a169c43c84bb1e2a01946ee8677087a2bbc0038861000a17347eb862b0432089410987f0931f001c00288368cbb358c003800500360054577886106e20dcc1f78db7088619740058065067a0fdc4a0898e8f73001c002801b002a15dc4eb80651bb6358c2bc87b89bb715dc0038005003600545778ddb136a22126edc007000a006c2bb801506e60fbc1b889d715de18c419e8c31012213b421f49d78aee001c002801b15de218432ec65d0ae11ee63f5837106e60cf41f7800b088636da3d4c6590f721ea403147b98caa15dc10c8007000a00544308ddb00ca15f44eb87b89bb708640038005002a21847818007000a340411287491bb61fc23d4c007000a196464e822d04521ea43f85097867a006c00a859906e13c0e78187b89eff27bc72b498f9ac6001c00287c50af2333400d90970cae263c112821f0f723dfc3a450979ac6001c00287c50af20c947485095868610fa685c7071a150e961a8843e84cb0e941d5851884bf0994312825ea127088c6964f3192061204496454d838e1532706c56d0c4e38347985091886a04a47f54a2386a216445118d890c361874847c4051fd604a421e4deb86a2147c6f58cee92b7007c2a385490662052c546803b013602044ad8076a11b0fc430a8ca31fae1fec25d898520013c5e69a8d45013e3c5a845c2910b761c046484fb5875607cc7da8425096142264f98656a10f0fec31e8337085e004c2a74b3f8afe2cfa6a4c63d1a91421643b80d5111d420e33988d301aa231a5b8c68316e1420601a84b4a07724b425f890c997f32fc4965007960623427e9c6ed1a15389e4e48a649963148c6584db987ee401a658c3151bd92bd631a858b15e9313e13382610246389a542cfd311c9205666288d08be332c449645e7920e16cc48644e7918e0a9c47440a5814a139c1ab8cee89cf139c05285e71029139e052858b0be2139c40149e591e611e4473456b84122a12052c58b0a3e410452c856b014a313a4ddc28504bd029628f81cb2076013c0528d5c8ad7162c28f89ba814b02942b581612102279240ac51f0c6a162c2a385d90bae36e418a80070ae2058440a80a9210304ac3a9507f89ae144a83ece610672191283dc66f15f21a3c1c880e31c153f6e47a88bf158624b2636cfd30d7d310e45a88eb11920a9c8254acb88de395254ecfdb007522064698fab03f91fe60a7803a8d67057469546638b7635f2218c33d0c6631d421845f395ca243448b84711201139630e861f15da084c10884d909aa00a2144c67f0d561aa41448a04880f09bc56541b78b26198a0bcc61f0c36164c27241578a3e28c435982bb12f502ee31b803b13fa310a00cc01f049e06dc0e18f0310ea218409c80190332065c4bf81788033007c04b81c3049e3c0c43a840702722a740db803b02ae31b400c834b06620dbc2f987f90626049c07f80ba8be717cc4404c6d849e02046364407806e00e41f58157067628d4203836ea0f318a43158322a0ef15e446f48298c3220a27afc1c3193121b6127801f10d9025e04b801f049e03040418f5f012e41dc7bfc01f049e025c0608083011a197400c8d2b1442169c7bf8884a0ef100421e5075875e12c2369c13f0ebd025e2d38096837b2a1c28a4097812e005c3694097812e093c00f8089015601a40de831986920dc20dec069065a3b7c01d81bd20e9025e127801f0b2a06dc04b8aef069e1b4c1b98371011a01a41e78331063228a204bc595049e007c04b8127027201243af834b01120dcc1b883a51dbe17d401d41b782b606dc0c65075a0e60634184820d02cd41ce029804f036e063401483088da7093c00f875f06e60dc409f83a51dbe1b4c01d401781360d2400b4c6d812e04e4636507185aa05744444b458a3e2d12837c3cf07b6146a836c3f3121d3bf604d8efca0d710ec04f83a081f703ec4724ffd84de0a9c5dd81f4938709bc16e81d513863ff406a88d89f1312fc46d4f3b8a3e18b2799c2a70fee0bc2084c10903f10ca619485309e33316440c4f0f9032088c5098d2c9c3f19d47eb4da9829e15223d4caef10c21ea2640c5891b712c4e7018e109313305c6b546818b6e1c92268c2c70dbd035606a84d10d022c4c64789891f11316e02286a697ef011463f4b2d991e06a436d45e18bc21b6a589c6f301a92aee1a18436938f147c70f493d808a15544e382f08ff304e459645c98bba2aea270c3ff129d0eee7878f3281ab1fe406a83bb09c20d345898da88b7f16fc30444e189c21a0406a83bb17ee1b6c37a8c808a6b147c2c1856c877713841ff843720d603541ff83d906a6316c15b84e107761a04026893d155614d478c85c896273cec5894c8197ee320462d506b81aa13844c847b78f6e231206ac4e10ff2) (ReplayFast.packedGroup 6 0x29563f989c90fea1e8474c4a0d92622354341868511ea23a41f988e70c4228344778d81137a16342029090941b17348468a0b8c4618842bb85791de223b24ebc6f309ae1b824c5c98b11d126e600f8dda935716ec5ac49319262262e34288d4926324c4446c88d11e524c631089311186402443088ed2012086434388e90cda01142d9898b11ce27944c7c3f3169d262e3128e9d196a023431186191ce610b41d581030969223633f88d490f307740ec80eb19c12186124801f0b4218fc0a68b271ff62a0c0e583312081214600f8aed01422d4c08f8a0c909b027c4de483789d613a400a47f18c3e19923f5c24505220c323e2c24f14151ece37786608f5f0eac52a47a990be3d9c443476f859e00123a4c05305b11b1611a81ee8d8706640a9406583920a1c33f80648d2b1b1430886c280cb3b24123401b850e19fc64886ad13fa003e07b8e868017135c5964007852e3242002c00b1e3e001c002801b002a01944308fe0801722146b1835d001622343d487f51432003c6ee855f0fd60054032851f000e001400d85831099157e2bf8ab88a5712241d0c5b715f1018e0ee81d901d6386a02acc390a563d940ee80eb0edd002e34a800f1bba22146b1835d000a001c2af806300aa1d2468087f31392011433a86bd09761ecc33f800b0fd620246db84bf07421eba005c00f1bba22146b1835d000a001c02a87491a021fd411580450afe2684018800a8d2b0014003801500ca006c43085cb1d9d157e0028861000e2bbc00a80650d2a22146b1800f1bba08b43f887f31392011433a87c50b961b0425d855e8fe322146b1835d0cb11f1634a86be8f03290c2e98b3a833715f42a886bb08c100564428d6306ba003c6ee857d0caa1fec4c280151e3e003c6ee888513be358a00ac00f1bba22146b1857d06ba001c00280d510f2005432d87f503360fcc41b800a802b003c6ee88851ac62bbc0038861000a08b400a8062833722146b1804501aa21e40cd8df31119066e003800503361f144428d63001e37742be804506ba1e043f886390c76002c3a4822b0cb600c43fd89850f662f7c4dc8e688fe319ec50e8a19000e00140cd87c5110a358c0078ddd0afa01141ae87f10e9208ac32d8c9f03b21fec3f985b104d61c544b386ab0f661bac5ef80631cba31fa3f8ca19110a358c003800503361f140078ddd0afa368c2a987f110a2071c0078aef04663992428c8851ac6003c6ee8005000e0154031822d06ba1ecc14381c9151e1de45a5807908de1e9400547f18336003c0a982971639066e1ae8007000a066c00580d510f20fcc0078ddd110a358c2be86550fdf1fd4142c04516a1085632a87f503a70fcc832419b833622346b581d30dea35ac5ef8063042a003c6ee88851ac608941ae87a90ff61c542be816d05be118210ac00f1bba22146b18d6b17be089406a88790ce615f410a41d3801e37745ef8683110a358c1ae819b111a1ea43fd898501aa15f402285570b961fbc571826b000a018c1378749050a3a1c0e989c48fdf003c6ee88851ac6089406a88790ce60856003800515de42244f08850833718f400380050cf61ecc3738ebc802b086411282150fe1003e0038005001e1fac0cd90970015003e0078f1f01aa21e45778007000a066c0058015111a22146b1835d0f521fd44f787ef18ca27846db47ef802a16cc44641898fea28741148dc0802b001c002819b0016003c78f867b0a4e005443086e71da627d474987ef147a064c2d381888fdf003c78f8007000a066c0058a3f0f65066e0078f1f000e001406a8879033611e43f7867b08e236dc374846f13161d2431d86ad050e1eca4c5c8851ac60d740068063131e088c32c87f312ce262c5fb419b801e3c7c00380051356001c00287b3000e275c0cd8749001a018c4428d630446003c78f80d510f20fcc022835d000a1e9432c80790fea043c3f7863b050e250a4ebc00f1e3e035443c8679001e3c7c0068063110a358c06a887913160fcc0228b48931f003c4eb498b801e3c7c06a8879001a018c4428d6306ba001c00287810546262c44686730f521fd44e789ef0f42263c00583f308f236545e690570f661a2c20d826b0e922f7c3418399170e1c8415280c70e5a367c1df8ee29317001c002801b15de262c4da800a9317003403188851ac6003c78f8d6b17be088c1518edd06ba035432c87fd0e2636dc43c847113160b8427d84bb1325262e0078f1f01aa003403188851ac635ac5ef822305460d7433d898b05092a3655a8658850b001c0028749033609a406e828504c1114e22983910d1520be022822903e9003e54687f3139220bc2b2800f00c920be0068063000e001457788610d2b0a8c15387b30fe2345410b400f951a1fcc4e488851ac601140038005003621842c785730b96302a006c097110a358c00380050e92003c10f800d0fe1003e3a4882f000e00140078f1f0d2a22146b1835d0cb21fcc4e487af008a19d435e84bb07430ffc1d0482f801e3c7c0038005003621842e585cd1cbe0192006c007000a20bc0064ccd8cea321a34acf031b6e22146b1800f1e3e0d7432c87f312ce272416e8045000e001433b89e9054600346668e230f66093c34a87ef050229aa34ac4bf0cee1ff438987f313921fd44f78473191634bc34a84fa801f001c002801510c2003c2bb81c3049e)) (q (ReplayFast.packedGroup 6 0x236c22186590fea27bc24089c311aa3b5c1f98b3591b2187c11c8c2f0142084c59a8e649daf110c32c87f5008a3b5a7dec2390c3e0af467e4ed7821e236406a8a8b0d4d003646d88c111c618e431b862f0c76235c46e88e1115a110c0068897045615fc32d87f5008a43043538ae79dae03547de400d91c6187457388e50dce430c30c85c90c3e375c11b82bd168e176c108812900192b9e471863911ae236c31788e1088618ec456863711ba187c30d90c50452235479288df16161fcc4e48ae6a18b238c31788e111b618e446b84430c3e186c32c87f31392431479288df15cf2b9c74750c58c3a430e11e8850a183185401847b38eca1eca85fc52300d142f631186211de142d6311862106a234ca7fec21d1ff9414e3278f0494ab19d452a4b138c9e2c4a7cdc64b0f01101e32684069e6701147994da99f26414a5b2c64d16c92cee2018b3a98bb100462e4cff81a633fa6c8c3f92169358e0e38da89a9310046b149bb89463e6a4a9c1c91375223606a8d9087f7071c44641cf87f63522067c95301b90126067804881a7034c024408181020122042c0850091020e041804881b30364024407380e60122036c06d009101d603a804880df01bc02440dd839e0122004c00901b942960978514980f011460344a58116129419e8e2c988331044965033a14a22aa41bc8372066221285dc12f05dd25967988918810f0cc44b24065820212640438064881b1854345840d0a5142e61d7830d061603f40ca803a8f8701143e150b7808a2ad2272c0a109c942d6045849b08553d6e0468f5a96fb11cc5be4b05843a15ec58250b38af61d3c3b587d3102e05b471187810ead05c610e857b02e141f63398f5187e637446ca425784de095a79ec1c920fa32d2412c22110490d8e33984731765051e1fb80a1048207344a0814706c6199a0a3c211018603044bf808b028d3bee10d8824977711cc7a84b538b2234d478a809b81363bea412c1f504de2eea259c40304822bb44a08359096604ac5a98629104912ce2598f3c96a725041ac8aed025620944bd81cf16a50d9609583648c2311cc3088f52a13f164484f50b18fda100c78a50af811a378284bcb8d212d42b63198ba0a157244c854c5cd12312da659c8b690e9901ae035804896d312ec5b450a7969215ca852c8af054e22fa851c8f5117e17c44a850a187ca0dca84fc61b0c3a3c5284ec61b1e2b3c545144a818ade05fc3064179847e05e471840fb81aa03ea1abc357150141b683680d516ee3e5284dc675117d41b65bb8dc8836f09540db45e18dbe28ac2f082cb859600126e4c67120d9171e7608a3d0b8e372284cc6750cf2243a84bc7d30aa14236113864d1ff941d613788b0a0db19e44864bc19782240a832ccdd0d7d416e25f8b389d8319fc7604cef8a3e0d4467784031e29410625e844c9d7f0dec75f503f99da155a80cc4a7107d3ba62688241039a0b1c10881291dd1384e1538e12982b305447b500992120fcc47e4feb920e0fcc47d4fb5913a0fcc44d4f35807200d42588f869bf3014402785e28edf37e476e85c90edd01de03b804897af1b740958bd68f5f41b448142db84ce0b6a349c7af0d253c7e0d3819f0c0d3c562c88351129e34561ed8d1495c71a0c3788ae29e13051438483129e07071c51080a1185e2cd2776c599207d3b8e13d88969da719cc4f787a10d1e113c13580c704bd0c1630483050c093b3e2d988a09d9b335c66a82191d9a029c44b4be597ca2812766c2b1112d2f961498be49d9306ec7844ebd828a1c04122863b05222914189885d038226945028ea585223a7638186ae8d5b1ab483a86aa9ab302246ac49c786ae271a72cce5908993a6601c81528397072c0244da9811208cc0f74d3b9f6a1ac226dc5c71b51117e22f88d683a3136c0e849b78ff207b226ec593136d074626e800481470744024407191ca05742c78e9d1a763a6410b80a31df601c43108268814734ec10b856f1692028c0244e9982ba3aa474c8f3500093a762c7815d0a460d2c2b84e99858a23924e8c22713a139a61a489409cbf100c79d474980a21d2272ec5a72031386e4058df59426195a6f9c6db0dba0a7c6eec12b00090b5e028805305ad2f06238890e85b319345e0412384ce098409182d89bb713ac0024dc18c5e37525bec4bf16f936de0e382351cca013c09381631b69368e3fa89ef1a4e3b343474ab7808a2ada5bac70916e9005616082bf002936061a5832f06d5358e29183571a6710dc26a8d15887a424421b43fd87fa0fec02444038802100c0244d118a3e161c670c4051fd53326345892c982b12fc47c4bf7856a09825efc2b500092d4e79e857500522a760958c1480973c6c78540498092012a026c24319923b7c54e404b809a012c0024b4b9d8e0ad41874b498bb2175c0024b3b986e11023edc23904223bb415187db133928361a78cb894171bdc699498b89d213ac1a887e30009256e3118a3a911b08cc67e438993160e24446493196a2205a3e6c5791be90e26506866d008a0e246e8895a87131a1c22389310c461864310846f13ca11cc4758427064a352c19c832f11da0e242d98b3b11de282c3e68ea4967726f45f9858d1a2242424adc66d16ce1a2c47685b1141a01145b586210c32166481f89310c4a188c32b8f1712b62cb6477857d11312bbe21d809b1e79) (ReplayFast.packedGroup 6 0x31cc46f87e711ca2a4431b88e303fe238468a89ef1aa2328c3f989c913aa30226a8c1ff11c215f444b870907de070c30785b1146a2be40a18d3388de324a68acc3715ce1f9c472861d03fe23843fa8d430cae0a8c2be88971a03051438487c49523139461b8ae718e6237c3f388e503fe238402288dd0af2340447186391522235c46c83f31a1f1a9c3fa8ca29a0331cc46f87e709ca07fc47088dd0af230dc68044e589ca08644d444e589ca2302680c8e515e72e9465144e598e6237c0ff88e115e6195c2be8897047a1392579cc7311be1f9c47287f3139227545794cd384de3652579c61d1b123ddc21d47e78c3a18643f384d71b1210ec3798af28fcf035446c81ff11c2236c00687e711c630dc669863d11ba15e477c8656986f07fc4708223186e2352669c1ff11c23b8446b88e31983011432c8cab821e1fd23f3c00d03fe2384022863b0c6e18e445688dd11ae3b843f38eee9453186c51483510c3a34545aa4c738c36187478b4c3b86a2187430d8d32986f07dc0ff88e1043e3b6404b88ac966b42dc32c49c3974a195a18fc2510806427471841ff83fe0c7c57a88ac863f2cd44e188d516ee3edc471831f04ad2cd61b781fe9653148c6dc431f965207fc18f88d70c663302594cb291182236c5bb88e308e6236406a88e5063e235c1fc81ff15ea22b42c5863308de21ac330842b0e0e01e420388d4965312cc0ff4ac9864a14c2523ca470f0d0c7e204831f09de2ddc7f84ac58b220ffc78a431f83fe236c2c8831f11c611e446c87d986a20ffc26684368f6b2ca440c41ff83fe1f6404888d911ae18c45bb87b511c63edc0158ed5159a23947d58ca914c3043c40b4a498482199a515c6310b2e26b23ecc7d9005607fa3ecc1ff0b2e3f4c3ec88ad03fe20ce12688328fb32ddc47181ff0b2e237c460864f1a161d9647288c110d623545428efa8dd3153464482358a4236e20ffc1ff1ee61d920ffcb770eca18cc37488d903fe158473a8633046a3b6c44b42358fb208d485647d991c6236c23988d51f6e22b47f3883083ff23743b288df0faa225c2bd81fe8fab18cc81441ff91be1d944728b771f6e23042d181fe8dd31d9446e8b771f6e239446f87d511821ba444b857b1b2e07fe1fb864b0c66199c33082190e0e2a140ff855906862f2421e84bb01262b2465441ff8fb22614350881b03fe343c65447d58eca18cc76d876511ba2ddc47188df11ca192c44b857b1fea16cc3ea8e55064a14a452487c713920d0c3f289d589762ce23eac5b30c9611bc57c8bfb101612ec3ea476581221d944728cd311ae23641f98acd11aa270c4ea88db097e0b624eac8d511be192c4358b770e0a238c5298f051159270e4608241174226a646084e5001926261f982d88ecb235c04888d907e63b5403089bf08f21d943178fb7132a236c399880b13862b3446a46e984aa0244168c6331ba9002e33d82d10dd2002a168c67b05a21ba40e889890db60f3c4d449898cf61ba44c488df03a2005436f498983a228ac4c449d18b4e3082168c6e90cf6135c76e800b0a820fbc168811d17a521f60e581f290ab100c5108aed02b230da3edc1d311c10e4e22684f907260ed41958c7307c11ed63da8e7511b51ed625f8ed511c91dbe2bf86548e97100c4a7465f880634d22c4c4d9013e0e922a0c67b0edd13fe5e6852b0e4232ac714899c891b1fd450c857d115a21ac46e8c9f0a5e1cb44a683990f6a12344e8807b0e1912363fa8a1d13de21ac46b863911c609bc63e8da303ae03b424644eb9a4e25c2167c00d118218642e481d10dbe1b6c16785db1ad50dbe3838a22801b003447088c106de1874275887d09d22bb2275c61f0c3a186442a84ff0422197c21d84eb1ced13fe0548fd11ad50dbe00688e111820d76319861f0c3a090425980a119fa024421e8aed07ae04ac2764157897610d47e386bc826b131459c400d801a236c09a847311b2055c46b863d0c8222b434386511182187469c8d070166150412e413582ae235c31e88dd0c8222b4006804511b6230430f861b10d60dbc4728a8b06ba415c46a84ff11be3c9444b822b1a0215fc84487f50fe61ff41398a1913de27243898e210e1a1d2c09a8d5109f504d6085813489ff415c0228b0b0fea1fcc3fe89ef1a4e27243898c8b09fe1516262810b09f50d761b78a8b0c7a2374320861f0c3a34e468388df0af20d744ea8c2f04323f9c844435d94c222b4343865109da0d7480985419f9a3e121b7c63d11ba1904456861f0c3a0dbc0508d3914c2341c5c488df09d60d0c1ae83d11e7e281a1b7c0d510a6187c30c905711aa30bc11c82bd1bae3c041074157801a236c4608b351cae120420486510d0e187c0ea864306de1fd44f789c311aa15042c481568a831024343865103aa190c1b787f309021fd44f789c311aa3ef4472861f139202847fa87da86df110c30f86590caa08a42bb88d5185e070c43a8fcd003e15042a28f4107ca30ec1b7415782ae2b1272bc23d0886187c30d88ad0c7e237472b87f50caa2c2c2bb907111bd395e456863f1efe237259ac00d11b6230444b8e57045608b445688d50c7e23742bf8b830fea284c4f78b349caf236c221800d118219643fa8ed7115a27bc31f88dd1cae236a59ac8ad0c7e2374221848110d60b747de88e515163ffc58685b91c1630f425f8b349daf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbca1dac53d0d0e03546e482c1202e0c142f3847320ae41540e48a91102a32743fa89ef0d1e09c413586830ffa1c4c3d084f909f604c42db826705e6031c1da8450860b110c61b87e7109a2d22160c305108a1f6c1608443109a1f9a160c8450fb61a1c16085d50be219c42e5830500a2163454888151646041c02285b70d0e1fd43f983cb13de27242f386bd190614f426182a312aa30f61798c8b20a921162c68da2858316341608da30fb50b06182858d0b621a1c61b88450be2035437a82c10bce39b430284bb08e6096c1ef8cfb0cb121161828687187a179c422846f09021f9c1fc853d009e1a1406b825d08cd21163438c3d0bce19bc61b83050b1a211432c87f513de1a3c29e826b056a1a1406b826306ae028a422c30500a216343438844987b30dc18280510b1a1a1c548881507962c8e32c88458032096a1e5c4bf08e619bc02287f30ffa284c4e48713187a34bc7184305860a00145a4858d15220d642b98161108a0f347064305969216c42c68dd70fb630dc34383cb0be20c142f381bb0c120f7c59187c11426196410c825b02b6326261bc4431a361f9a1e5c6f5079635aa182c53d0b6216345488305056600143428b4907fe391c12e835908da15cc1e48c3702c10c1634285b10b1a2d241ab8e470146098c76383eb0609391e5a4835701b1255634280d712a9038e23e908901c616ac2284e318b6e321c1794b8198de0f1c1794a5f8b1e05742b94763950e144a1b0c15d019e0d8405486b306a2085c3138a9c86c305745a4856885ab057475480cf0b1a0b5453a8127000a2d240d087630fc60d8430448498c4a3942422c1c30b62169c30448438c0e27ec2f147f18b66246a3dac68704b63ac4844476784a6162c6d147658c6639d2332c5770ece3ac2129c6510d0e2124332881504a631547c082551ece23b43ed88450dda1f9c04885f10bce29845324665909219443438241108a1f9c04885e708f219943f888ed0f6a09bc3b247f184821c1c3f88b808ccb090433247b58d0e17c46768bad16fe12ec1518a5e84a71a1c4cf88490ce21ed4129824d11da41545c585f101aa3dcc2f387e71fd62acc4028842971723b4343881510fe3cbc77d4b81814239947c090291ece1bb41ae484992361a1c327864b102a21242f886658dda199430c8ee903fd1ed6343899f108a02447f5891b04b620543da85f10dda193c33286690c3215dc7018b130fa62e2a3dac687133e2b3448d8687102a096c79787b50ac9211642286330d0e2e044f686ed0e0a1c1c2bb85f11d16051e0a381fe9c430b4c0ff4dd78e122d247238d6a85830b047864da3880616c44a78d978e12135426c8d6b969200140dd86069aa3100c21e4d15880610f421b809f01363382639cb490c1130de0e186088fb716cc48842f38b6629ea12dc2f31d9e1f6c4cf8225102a096c548c0a10cbd096e12d82f31d9e1f6c4cf8225102a27561fd8bfd14411f6e12d81d50fb6265456b425b85e61f6c767825b20a91f9e2d988fa85e71f6c45382f3117a096e10e822b102a267c383825a85e7229c3ed82f3102a08943f3899e85e71f6c10c81c70fce267c0228e3b13aa1bd43848f950be2245c1fd82a305e632d47d987f3139227a435f890d1e062bea4eac7db13aa294a15cc2b905760012529cf1b07f527564ea87db0fce267c71d85b10142296c25d83db0e1e036a4eac7db13530af41fd4697811a1a5a3f3c70714a51f6e10c87db114e23cc1168227133e26545d047db84323b3c2d988ed045a089c4cf87659d562e823abc1c1007515b60e886e087971bd42ea8605079a0f2c7a286210ad91c3e2c683e50c0914be37a85d5056e2c3a272c80b100a284c4e486590d82242c25f8914891b09ec737822f0562282412f81219fba048400443d39e3a40940e84395837e308a107c889041d0b3e32a89f11581044610f8e2281cf130c2e88fd680ab0a9c417400d80aa00342c688de801b01542bb81ff11c2003432b8219186e26a2006c1ff00aa154c05988d90fea003445686410c76238c46b81ff0fb5003600688970b4e0152006c1d503fe01542a980b311b215dc47080450456195c3f989c9022207dc00684ef15ce166407388e505ea0b3c24682df89920aa436042cf80aa15dc0ff88e10456195c3fa8a190b32237464f852f07322874435806303fe238402a85770456195c3fa8a190b323e32088c05503fe238411585770cae1fcc4b388c1194a01140fe81110ff61c543fa8a1d0b3223745c28a0703b205b41e282df0ead039e37982ce80ab31cc46f81ff11c2011443587e711ca13940068c3707a60b741ca88dd0af2195c3fa8a19143a039c343863b0c7222b446b8ee100aa00c2073c1ff11c2236c2bc86570ffa1c4c3f989c90fea27bc006886b11c63edc6938c870a6e2534387879f07c21c342438c8b211222b407386411dc214021cac00d03fe238446d804510d618f431f863711ae3b8445688e31f6e3fc4696802f0fea1fcc3fe89ef13921c4c5608c8707290f4e0ff88e109ca23541e9863d0c7e18dc77088ad11c63edc7f8905687a707fc4708c7311be1f9c47284e5001a23541e988dc89cb31cc46f87e711ca07fc4708ae709ca07dc61b89d511aa1d9446e857905e21fcc4e48ca9097639246c4476583fe07dc47080450c7e18dc456876511c5275638484e5186e) (q (ReplayFast.packedGroup 6 0x1fec4c285b7086615e443f8565167210e46d8855c8873005480b85b7078210cc2bc887f0cde01bc3f989c90fea27bc59c8e430fb61a1c1388bcd0d1e1f9c23e85e707f21d7a219c169078219bc03787f313921fec4c280450f0210cc00a90170cde01bc3f989c90ffe1c6402285b71f8231bc38682f30eb2042c4224433886605a421c905500de1fcc4e48015202e1fec4c2866f078201143c085b71e5e0aa43f882f30fb613061388487211110e603787f31392005480b87fb130a19bc1e080450f021ffc38c87f513de284c2db826f15523a3441782a91e920bca219c06f0fe6272400a901707821a1c11e8aeb102901be0de86870316169c037418b84b6411a037c4c10fce21a422187db002a405c02283c10d0e221432b857910fe01bc11e8249102a4154782840b080d01be26087e710d2110c3ed83ef003e0dd44cb8349068200e42d881bd0ca21ad421c895520aa10cc06080c300de1434576818a886713043f38015202e19bc0228687014210cc0ed881492ab0d2400f801701060302442c015202e1a1c10c8223045220543f8905490d3005480b81bd0d0e195432c8c9d0aee3ac410c8229102a41543f88837880621423f8c01f07de265c1ba831501063e2c06044c1802a405c0de88370aee3ac42608659043208a43f844c1906e0fdc32981bd078215e47b4887f0afa3ac42bb86b50ca2005434388690e16430c35a8015202e0f040de85b70b621a1c40a8f2f15d6130440f870d0e321d644428843035a38d41768ecb20a9221600a90170b6206e478f81af193238d412490548873181430783731bf20f640d1843890d3194c1e08579037a3ac42bb875e909b1364434475f87de005400f8375065e0ce44268fad110a08f4042875e910b005482a804517151d7e4cb801f07de1ad400a9017078206f43af812f0282260c01d8f2f1bb23f341ec85e2909b023432082491c3a29ca41bc015202e1a1c651821904b608a42d387f1a0aa26cc00f808d1d3e38740608de11b3a3a8473947c585523072103c233196906364ac868e823f07fc071c6ed20621a0c56a8836802b1a1c00a899f160e1a1c00a899f01c617c438381ff0d061782071c3c10c961a1c00a899f037a02442f387e701c641b42e683f319e5038e3438015133e06f407185f1023e02442f384bf040e1f6a08fc687002a2c1c4cf40e38dea12ec3e2401581c61f6c34380150be20f0408f818d0fe6272459c84c50ce214dc3fa89ef037a3ac42db8097187906360de83c1023e15e475881c30aee038c3ed884d0fe221b443a8097003e093c6968053009e06343f380291d2614f412f885b1fba0214060485b86920cbc6d7484d837a047c75885770bf3007c7e68b57080604e45768ccf0009047e34380150be2038c3ed85f919462e0c12d87e70b4e0ee400f9055043e20546838b571f9a333c08f80048bf3005434385f10bf20f023f8c09704b1005637a80150f8b2dc429e401581c61f6c34380d50bce11cc6e486f5078206f42d884bb0f8a0f7c1e680150f1206ec2ee86070aee169c12d87b50cae09ac3fe8d79061d1f162d890250f1313a46ed47678e12070c1e7472f967241642b246d98b6e0bca332cd9d1aa50f3e1f78c22878306f43f8410d88de4222071c709181216c4071872f03a1038e2d881bd0e12051408684bb01c61f9c34385f10ce20f0412d8fd70b960fbc28e8d9b1b390f0633886870be216c40de8709028a043425d804503861f147d2871b05460ae409586c1102a001440c8f2314260fb46518edf043e4152071c1450e1206f42d88c7701c604362bb8eb10cca1f1473683cf03521b642f140e398ee12ec0a287090b621a1c2668dc90bce0fbc1e985f101c620143f98d95194609ac10c89db04b5038e1f98479008a16dc34389c90f161af43608d9f089a172c08683c11b7e0bcc12d80e28e5f0fbc81242538b66094a2f0cfdf15aa216c44242078b661d9a0dec687037a267c2c58207202e1c1c76242078d0e2a4440a82070baa17c432685cb037a267c83682a70d7e178471c90548bc31a1c0de8af5133d081e34381bd133e1e2439787050fb617842f88a910e0e3cbc80b88150c9a162c83689ed049a415471c81ff14ca1b042f384bb07ee0d5c5e4868501b2081a3c4c687037a267c39787050fb61c1c80b8a91102a17842f887e715ea388472785e71c4e2012397c687037a288c4cf45e18d0e06f44cf858b0b621bb430281ff060b1bb434185e1079a37ca0dec687060a1f6c0de85f10baa14f41dac6f305831a0c14f81d10db506f618287db0582405c3438a91102a088c2d8866f1e5e0ed463782f10aee06f2260c271008a320c5bf881f01d21e220dec1bd06a2175c26a8e0c876b0ed40838b490582405c5488f2f0d0e205411184c1103e1c6440c8a1305e215dc3b683050fb601142d883ef0c1206b408482ec876b0b0480b8a910d0e205426085b71032284c1788577060a1f6c2d882f3076606f61f78d4906a21cbc0de84d9169238f400241bd87de0ed41d28bf31692046c0de4845835e0bb2260c2c115223cbc64185cb202e1a1c40a866f149612ec1daceb31a890c1616090170d0e2a4440a8223008a16dc1828c9d0fe627241da85f10ce23cbc6438b80876b0b0480b868701aa37245488815060a32743fa89ef0bce11cc34782710b6e0ed41e5c4bd0982) (ReplayFast.packedGroup 6 0x19c466448158a42020a3f8c6371d811f9e050821702be00143edc40310991ee6042842c8e5f16dc39746ef8b721bbc37e47b59af60b4c7cb43e987d20cec1ba456f9d8609822b1c59d0c62198212bcb77125a158c12b90368ac722a44908563117e1ed4493857b0ade23d45bb892d124241b42f88de68adf2c1c3da84231152158c45f856f123202445e086870cd23d4c56688f48f6b22a42b188bf08460dbc47a822716ee24b413787b512ca19a45d947b58ac622fc1b788f516ee24b413788a9044e2484319906d0be2428c0ebc80b0ab61d8429881d7064a01e46ad47658b220fdc78a4635838e369c0e545638c6a158a334c7b51515109604684248adf2ddc496456b827a2d2a211cacd01690eb61308c4f024606942b740b984c20b141618004816b168c38283ef0ad602d401c83ad0df102d62b587650b461c1433483ef016a36f428980b90276050466787b9000a0c545318a35068102d673a856b0b461c14334861d0c62108c18a87b9016a10f22b5c7650b461c1433483ef16ee2e5c6e180b90a3a146c1eb8e750c3618c41d787e70ad6001426987da8fcf168c38283ef0cd2370c05c851d075e39d4318876516ee02443edc4b7006a371437c43af80720ebc37c425794562b34318859d186223d412b8bcf117d095e318859d1862095a3dac2d31af5095e137821b12322ddc83682571e622eca12bc25708de32fc1fc8d4a8f6728a41ae8fab0e651e0630c86dd17c21b6a3afc68318551bbe4a58af88db323bc4418f93119a407441246c5808a15f45b9469d85be1cb47148da4884b07c40a7863d140610b40f78337039507c631e81f1084a07aa34dcdb90855194e0e386c48bdf27cc32a44258c52421c0e54297947a0a5c32084ad147a27f40a7842503e618a40e583370a9d109651e814f095a27f432084250ca5171e320867f0b8e07242f78a3d09321a740a78d3b03e6194e11a854e8bdf16ec3bc45e586a2147c2c38dec8ac334d404f8d11086d14f640180a2886707440c543cb8a423e2a1e0c66f054e41744a842ef964a10ea03ac075162d0b2e0d4869a85831ecc37782c109ae17742ed85ef000a146c08e811b1772323a160c6ef058207fa13ec80b1032321c391425382da205c3e98b68837b176c0c5c2cb0dbd05b650c89ef0a521a2c1928aca828f03a40a38f73159a234c46190ad04320934599884a828f18cc67185610e0a051a074c687037a0054129899e80df1bb44ca8a16802b06f402280e90d0e062c3fa806f0be203542f3810f0fce1a1c0de8015202e03a40c587ff0e321fd44f7825b00de17c406a8dc90b620f2c3ed83ef0de605b482a826f155211bc289851d03a204bc2ee843305dd05b6343806f0be20f2c3ed86f307de16c40b6846f1ce6144c31181d10bba3c8c36e416d8d0e01bc2f883cb0fb61bcc1f781bd01d2062c3fd89850e2a1fd44f78eb104b63b3c06a8dc9078216c4844827d04d6072410388150aa2172c0b68433835a182a1e5c687037a005480b80e903161fd44f7806f0be203542f38dc909de11cc55487b504fa41541358683039227143228267075603dc25a40e98d0e01bc2f880d50bce372400a90170b4e10cc3ed847301d2110c3f383f710b60d1c1e5824920aa14f47e688148a7b09bc1118bb28797013c00f8b251a190d1e3c48ca720d503a6343806f0be203542f384330fb603a42db853d07960d1a29ec015202e1a1c03785f101aa179c21987db08e6372482b90550492007c2d385e51f9a071c29e8bf48bcb005480b868700de17c406a85e708661f6c2398dc920ae4154124801f12fe169c2f282c9000a14f61f2834d06e50d1e00a90170d0e01bc2f880d50bce10cc3ed84731b92415c82a8249068e205464e87f513de1e84347827d04d61a0c79e8b870fce031c6cf43478492007c2d38fcd038e0274002821107ca3e2c1a3837288671a1c03785f10b4e1bcc1f78c2103a216c430285db000a04ec28d40e98d0e01bc2f880d50bce372400a9017037a16c4138847d0d1e202c4088a130e32062c2d3843301d20fbc3798c21079e07440d690bb0a3503a600a90170d0e01bc2f880d51b9209c42f3847d0d1e202c5098433078203a42bc81bd03161d8406f87db1a5a007c3f383f70a1a415429e823d1c2a205229ec01f1bc2214403c89768a1b0924857443381d21a1c0de8015202e01bc2f880d51b9209c42f3847d0d1e202c509818b0b4e203c3898219044608a4329881520aa3f3444281c70fb604cc27d84bb1d1e028452d8bf481d31a1c0de8015202e01bc2f880d51b9209c42f3847d0d1e202c509818b0b4e037c32b82190452415400f88851bc21f6c0468b830fcd01be00a9017008a19441e081bd0d0e19bc03787f50ff61fcc4f78985139203a42bb80b30f02179c16f8e530db103a628687db07de01bc3ff87190fe627243fd89850cde005480b8045078206f42d886870866096c75880e90f021b64154810b19060bb42e58e4a81d306f42198eb10d0e096c28687db07de01bc3ff87190ff626143fa89ef0cde005480b8045078216c41388bcd0d1e1f9c237847d01d2179c1fc853d0d0a0bbc0d686090b963f5c2aa84bb0686118c7ec836a886714343ed8885086514361e08015202e19bc03787f313921fd44f780450b6e14dc21c8e0905e510e61548c8488670f0403787f31392))) (q (ReplayFast.packedGroup 6 0x217c4ee85a70bb621ec40989dd10de176c43d8783210a223c02c885f0ca6017402d87fd0ffe1c4c38c82ed05460bcc43983f7068e06e42ee81aa85e7016c02f844305e5204e329805910be34b432b88730af20fdc43f885b067a18f43dc47838eaa219c32987828bb721bc3aa88670ca6176c4478783854e3f0440987828bb721ac219c683076b1bcc1da829f0bb610ca4eec0590fb2217a428c5a1029a07b43148a6903951f6e3aa88670ca61f6a420cc590f0d1f6e1788a111f811f661278f5e8eab1d543ec886f0ca6011402c885f0142286c43b84030fb62bb425d84d709aa223c00286771e860a8c67b8fc08eab1f6402c885f10f621042218873047a1d52420c7d910de194c02c885f00ba016c32c87ff0e320bb4151886b106f073474747d980b2217c11b87d88dd308c42d086e88ea30ff43a8475587fa2142329c75510de088c43386530432016441b885e8eab1d54431821f10ce08643eccc4d10d51eee337805b00be12fc2398b990d1d1d5602c809710bd1d4e2d0854c8ea302343208ac7029229ca329c05910be194c43782230452219c42a88628ca7016442f865310ce087c04b88628ca7016442f801f1b0d05ce763886a82ab2f94649405980b2221c0aa822510ce08ac0b988628b0b073475b4431838e18ec1488f7882ab00f401f80210046055468480590862221a2b8c57d0cad14f63fe8713201d11a63208f5a886315f43aa405980b21f62179c4710a0105be1378e8c80b30164566886e80b305bc43180590442219c0b9c21902aa05a4556405982de2654431803d007e008401181551a1205a402c8e8d1f8209ac151886b02e6219c15380e3111d05ce0e486531b6a1d4c0b18db700d2014c05c825f0d0a03cc004405980ba01643c3816b8ea205aa0b7c26f044e3a343c289ef0f0e1d8416e8687007a00fc010802302aa05a4338858505e62aa423780b5086202442f941558ae205bc431846910de05544438b77111609bc6f18e8c82ab05a40b981550b0618a430f86250c5621ac3e5853c82ab05bc43181730c3e00fc0118021007a05a40aa446982de218c0b9861f007e008c010803d02d21eec443846902ab29ec517888b02aa2b2a3ddc7071bd205ca2b8c1730ae2221c10c861f108115c6115822510c6071c433417388d205cc0b4815502df05bc44584690ae2221c31d8023007a00fc0108a7b0afe1d54112822d10ce21bc7c188011d7a01e404687bb10ee21ec439865508e20fcc557416f804600f401f802108d229ec2b888870afe017402c816f157115c684f8023007a00fc010846916ee222c1798a1716ee222c836870715ea21bc2c2886288d305a41a88cef0b0e147c65c85710b962d242ea85d9111e058433a8887008a016c02f80a913ba100c59d89b51e2221dc43d8873097611c43de417382e6218c2348887008a2c8c4458671145e21fc28f8a830c7a21cc5a387f313920d4465c85cb0baa223c35e84bb16a92d1e517887f04562d1a517c22b0afe157c5178d30950711a4443817310c608ac591888b0ce2147c2c1883b1a3e2a0c2d8833d10e62d1c3fa89ef10d61a34345826b08f221dc3428b6c968f34b443d8b338b122c5a591c17310c611a4443858d14522b2e115803f0046008401e8d6714f615fc3aa446988d21f665bb888a88d341b40b9886308d216141b7886e8b0b09bc1138bed1d1911a601f803d004600842d882f30a3e16146a3417382e62bd44434173804600f401f80210fb229ec2bf8173111611a45d2876e8fb31f6428f863f0b06022441d49c18afe196a0b9cacb0fb211a401f8023004200f402e8059138229ec2bf81730edd2b2e31d8219045a07b4148886e9383147c31d808913fa34723ecc4690fb221bc4e0888b151e21aa4e0c22d0cb21ffc38c8e8d1f8209ac0f981eb0c7e19041198acb10e6219c23c82a721091f6612281eb04f621aa234c469044a08b4433886f0f7727043dd887a88d300fc0118021007a017402c84690fb2222c5918a7b0afe05cc6d64b238c76147c2c3808909b602ea3ecc469011a21cc221887b0fb2162443b847915962c5e5a48d5c959700fc0118021007a19c45658a7a88d32c5c2bf887f0a3e18fc776846910d52c5e58b888b0c7607cc135829110de3a346fa8786962f19c432b87f5143227bc58b81f304d62bf4346887f0b62347a58bc03f0046008401e863f0c8229ec07488730a52104c5b34acb81d215fc4f94a8b867238b24e0c443077221ca3aac7550cad1f3e64681208eab2704698416f8f9e1d540b7488d865e10b23d9c5570ab20f141a2427784ee13ea3d7c2451e11169648180fb125622342218c771231095e48c8443120503ee07d8f8104ad03ee12b85a501f63df445f40fb9516095c2d280fb0f5e2ddc4b287b504aa315447a892d1552202c3d9866695171f5412b46dd8dba1b6c15f81d088b3188436f440584720af41058b470dc218942ed845886cb10141b24a638c66199c215821918e9294623e9088945706ec38481451e120c440098f2283a7240c49681d31255280e0f781eb0c7e054a4f9ce1b0d15276e31f814d04d63fb24d9c5cf0aa125fe1a88dec92fb20542a34977800207b40f9821900f2294432c45ad8b5a15424acc68501ae25f24a5c36d06ea0d4405948858886299a434cb2500ed212e4e789ef158218547d84825925a) (q (ReplayFast.packedGroup 6 0x55446888c902f611bc23990071ce60fe4463417b82aa23443dd825b0f72422413587a902f51eee33790828f73025c44a85770afa15fc3dd417b848a0554468825b1ee2401c46488c51a5a1fd4022810f118e0354469802f10a201144628d2d0fea110c08788c701aa234c01785b10ca2404c4e7885e82ab0a4412d82451002231c3d4817b1ee201e446287af02aa23223d7c3f308e2110c3d247a98392230212dc25b044a1ee43d482450f5e3dc441688c70fb61fd443188018c762002431c651044a232406a88d3202627bc4e788c5088623448038b0d0b62214442fc1ef00f21084192897d1989214631f8cc4905b1ea47b8825b044a23141f987b9119211c422187a9048a01143ed87f5139e043c20e88d100f205ea3edc25b044a1ee446488c50886025c3ed47af812e1eba3edcb830ede15dc2be87bb9196164c46647b9848a1e0e0a2878319251ebe13d8ed88f53025c0e48ed884b7025c12d81c9112d1e1e0e5861f0c5215dc31a8c611d611b960e5862b0c3e0234446425b812e1b9444d825b0886227c0a2878719251e3e31f90388f0f096c04b86e51136110c44f82450f070fbc78e8a2b0697135426c800482ab0514122870302a9096e04b87831142091412d817b114e0d2c7578755802a299a1a5c0970eaa1e0c122825b02f6229c0f7861b1142293404b857712fd096e3c180970eaa1b9444d80790106096c30d863b114e0d2c44e8d8f139e1fd432a857715123ac21a5c0970c760d2c3d783ef1e3a06ec657434b914e0354454861d0c36226c44f84810696202c00a8af88697284c32a8f171d61096e0418079012e1e0c3aa86e5048a19440f681530d86064412d88a30a460d2c3c3901310051e1e3c389cf0fea19542bb8dec8f0f3ed444e889b0f0e363c20e889f114e11bc752425b91422c2c2bc87f514ce273c3d7889f0f0e200412d4787913622747da8cf88f071d54122863f03da07bc0a780831b9a1e062908eec8eab025c77146f1828a324a372c0972036225a105c20b0009194e26c8b488bb7070450245a9985e011e5a480468b27147c31a863f1dda40f46e645618c6e359a26ec595080b0d4468a432b8472101415e878919fa18942e4431f89aa2bb2176c63f048621442cd814d1dbe0b462de8c9684a314845ff424b9a9e052c51e41b78a421ee20c0c78f0b660caa0bcc8d711c6365446c416f8f42367a0b3c04f00a202e4091405f8522324202ec5a71cd9016e5bb890a80b31bb43c08796807b0c14540402392e20086010888700b2217c12a8021110e016442f82d10042221c011809110ee017443d805b007a21bc02c885f0b52199c3178995111609bc3dd86ed111d017602d80210e0a221a02dc021110e0164628885e807b016442f802118aa221a011c021110e016442f8593004621ec61d8021110e016426e885e80470084443805910be164c011831f10dd008e011803d111619bc02c885f0042221c2c9805b02f227344338863054e086c0b7826f0f0e1eec0c6876110ee11bc24083ff14c621ca01ec03d00b2217c0108dc1110d00f6011805910be0084443805d00b608641258251047e218c4378867054e19340c082ec8047016442f8021110e223c011888b0c5e1b940db4023804621bc4478021110e0b0443d908500b2217c2c9867308e600f43768ce7007f17543c0403d8042221c02c885f0432092c4318df702dd008e4478021110e1bc401080590f510086011803d007e008402f8a7b02ce15e444183510aee34520b3c023007a00fc010805f14f6194c02c885f0cae1fd43ff89ef0e3221ac0b3887d10de070c2b086850cfe21dc4458be315fa21ec13587090e35158632986570fe6259c3aa8867008a2e4402c885f0ca6195c0b387ff0e3221f443781c310d61584445870105020c3c4cd89628ac3194c011803d007e008402f89c314f5059e329865710d61ffc38c888f0d06279c43787db0546059c2ea856082cf1a0c3c186531d1a09ac3aa816704c2072441685da93cf223c3418023007a00fc010805f14f6194c37a852f056e34245888b848bb7218c0b7888a8ac31e0c02c885f02b6194c02e805b0ac20a8c176886f056e21aa2b0c7831a9a1b8a29ec40306a21582179c5e90a39017e02f805910be166c3c18755007e00f40118021132e0d4468481730bb506065d7878682e7070c6df81a710d9017e329887b00be21bc0b99085030221cc6968a2505e5060602c885f0b360fdc31e805910be0cf442d87b882e71d544338653148e21f202fc87b00b2217c2cd8045007e00f4011805b0042017c0b986f50e02223c445866f0a7a21cc31e83f7067a3bc40c08d4b085a1484684846f00d217344f387bc82e721ec50d888b02e628d429e8873145f18f419e83fd10b114f63298443090214f4696417390f6016442f81c31436222c517859b0f0627ec7368f1f10e229a4201817294d3353412e8c11111e21dc13587ba82e710ec0b98974945f016442f859b0b7a0fac3074a1b80b2217c2cd85bb0c6e32ec50d83a7153218843544a1b8f06016442f81c313f639b4438883f0d5625d46088bb894230f9c622851293bb12846d0487f8c6e373a43ec75510ce194c02e805b054e0bb2409c297085e0cfc19b800110f91e0e02c885f0f06220c695856906a21884313852316922a7467f886a874b024c1d2478380b2) (ReplayFast.packedGroup 6 0x21be0958bda90d703747c58e64905f37f4276424b8b4220bc51789fd0495219e01c908090c7071c103442587fa10921eec3dd04c1214e0468249003e39cc75080c083e30234124814d03e1064601a85bf032220ea428c73b04151fe63fc8f7a905f0cf46ba4339867235d240dc8b3048e2362168c63f029a08c41688e628ba7087c2e9864b101620143b689c902220bec401c1fd0e7e0252400cabd0cad1fae2bc8a668fcb40fc48d47e18b6a018a3e1ceb113e51ee6074868a8f5324ac4908b85124d1e1e4948afd12391e062db81d28eff33544528ceb119d1da6582876a8db31ec4405844f0db21132398c7d3130a27bc40d8bcd05be008a010c02119b5015601080548e5f0084397472d804238aa34ec0210d3909f6010827c8e57008475f472980421dfa275c02109d51c9e0108efa8e4b008484644ff804213fa391c02110f11c86010882e880f0084203470d80423ff236cc02120f5018e01080628d03008434046d580423c12344c02120a517de0108ff68bdb008477544cb8042132a2d2c0211c8507d601081f48973008471444658042382a1e6c0210d110ede0108b08855b00841564371804236c21b6c0211a250cee0108cde864300844a642fb80421cc216dc0210e590afe010872a80830084020428f80421c9a12dc0210e51009e01080268417008439241eb80421c320e9c0210e41073e01087228367073c6dc41859f02108a0bdc8b911461b6449241799fca1a2a0b2c5dd13ad05562c690b4820b18ec1438dbb0d5902de1f987c2815b188410140ab8daa097a016c5231751005e12287830772096c05b8017005a09ac13d8fb7020a00b476f809704b60ee405b801704f60a3c056833b015612bc2bb83eb146a3bb41b583b10a420d341c541058be6422447140ad84d617cc02283eb015a0d442c683a906d637243138325040635143d485cb1692027c21f84bb0d7a32f453f40ad9d6205e432b40ab805a09ec006402d848a04140f58787048a04140f58403005a02ac21e80ad04ba0cb41b6839d064641e48054105805a00e404b824502a618fc3c080bf83962142058c6f515aa082a016c403002e00b405880bf02ca041409c84ed0972333a082c0bf087a059405f8017005a02c405b83b9095e025c122809f09da333c1e680ad06d607ac0aa803b02a604141988fdc82ab091441481eb002e055412d8097006a0644735812106121da416d4165886e02fe00b80b106920d34177824509da10d409c812b017e0c2404487568163091458f8789057e02c409f803b03660592058c789057e091437a830c805b00b409f8139007602c40bd8437069a082a0bdc13f007609143c481b3057e059637a830a816304e400b825b048a16342cc81c101620c2c0b284ed000a1f84159834306e105961a687e1015606647d240b18382163412d85770cae1fec4c28017027204fc04b82fb0162059473340ab815607aa0b2c25f024210f2058c5ed0b1a0d340b28004805b09142328577002e02dc1dc815504b6091402286570fea1fcc4e48967005a0edc21f8d89012607b46e6819117e20c22016c245097600b43c482bf1c9900b602286511af6393415186c103a6243a00bc651202602dc06a80b1002e3b7c2fb906907fe0ee40aa825b048a01143f5800502f63e5c01683b7087a12ec04981bb06120a8c0fd876d0d4220643ff86c10b4a1962016c2450162005c76f80b70bee41a412e87eb000a05ec1ff83b902aa096c04b80450fca12ec1d481bb06120a8c0c2802d0c42186481e843d1d62024c602418580760224501402d81aa3e5c0228035155600b42358c130642061475886570fea1fcc4f789c90d821ee23f5c3ff09be10da3dcc5f112ca33222fbc24508c9005e058801688cb0d2412ec083164a02fa00bc03907fe194480983eb002e09ec0e4895902f61ee412e836b0756408200bc09707fe1944809801707530d444018373964a10f200bc3eb0ca2404c12d8097048a0dcc05f83a9002e0daa1d4c32d16490dce1f5865120260ffc1d4837106860dcc056843c875300e401b863f146a3bb419d885f0a950dc646f8a0711b902c605b865106e20d240418349039617dc12280b11dbe1faa058c139069a00140dd834903960d4432890130bee04fc1ff83b904b6025c12283eb075212ec21d80b112960e7c1d58464875303547cb83a90fd700340f743a981aa09ac183860f075216c451a85cb1d623f5c2d2880712590dc680985f707fe0dc41f58373097302c421e4371827e0ffc1dc82451dbe12e43f58829087a02c45378b25198e0dc23f5c3ff015702ac21e47e1876e362421f80ab03dd17de09c87b90bee09743f247b984f60d340bd8004816f2004148863b0772025c12288530e023cd43dc8625105237342e083eb0d5e0eac05b87eb1e461f84095895a816f04e405b80ab06da35945dc485f810614840a947878692020a3b4c0450c56072c3c383490ed1214e148867b0f7121460418a0282f305e43fa482d90a61a3a0bcc9ef02f11f6e04a81fc8f731c0431d908b10ba1ab23d4c819102e284c4f786571ffe38ea0bdc2b315b905560bd8155099a20b20aac8c7105a00840bd815511a21eec3dc825b0f52422413587db118a0fcc32b87f50f4227bc0ea82dd0976135c226844f20f6234a416cc7702f51f6e3728f708f5305ec0a28d3282f7)))) (q (q (ReplayFast.packedGroup 6 0x2ddc49282dd016a244c239811f1fc623f41fc863304de089c2378d189053246c4148aa5107920a648d826f124a2ddc7b089228d3318f46b744778c7e022440a883a86f30de423b844c8a8b093c623428d8806430a059c7fd0e261fcc4e4854480bf172c02f81451399017e14686990e02172c02e8b771aaa0a3444385cb0d3202cc33a87011052017c7fa867f13421aac42e86371d61017e380805f048a18944468f711e6920a65bb8d550d6a42ac14688870b961a64059846f0cea1c0425583a718f2181422185770caa1fd44e7885d00be09144148079083a1734804485d96ee355435a90ab18f2110c32a87f520563eec7e2822b1fea19fc3558637006233b2146c5cd1f0e2ddc6aa87010d6a0a34815894d107e00ec35785b10b7633b47b0885d11712536380894c851b070c12788870519217631d885c939b0fbc64989bf97ba28124a6c5c10d5e221e1408ff48e37070c38d4669828a128c4ee8f871a0a19a22fec3090bfa0c3234cc6b5134a12a4855849f16ee1b6c2e68909097e402434c86751f763fd441c82a30fbb337467240b38e0202cc63387dc8c631c242cd81c31e7239b22cfcb3911450e8624283a0816b3e0405a447d85b22312048c59f0c6226b2001cf8100c20b0404888f7000611ec23e80fb11fa239c137866f1136089c0e98e37108f192c16f82f505b5000e16080fb00c2239c137866f0e0a211c00188311135211e16080fb18fa202c3b680611f0240b2393c5230106211a259c0e919350d761f9818588f21c9a030c18500c108ee153821b1a85075e30f861904760ac40eb821104fe0484134406f96a21f4a030c06f110e0d7437684b300c2285a2f0c6ed053f1a0c0c5c29f15aa1e240c544b386ba221c06a811f0ce60fcc25984810e66202c55481ff0dda1a0c07185e111dd01be037835c929715ec2ab40238266008a443c94b06b91ed661a878880cf1bb43418067110d13862c590b086bb0d7481184e086bb0d74270c4e10812024408f83f31f561a1c3da8dd1129a12cc20486870f6a12043dc494d98c612cc27080fb0812024408f84bf1f561a1c3da8a611b511fb638b88ee8c2303a472d45918cce1efa270c59109c228a456b44e189c218442c88dea8c23164427084b301f6120420487ed158a35b457a811f0b9603a425f8b7d1156225446588c30c222fea393cdd10f7113862598409130e1a1c3da848109c2205c333c9ef0f71138626e84b301f610240ff82d3023e12fc34387b518aa36a2259c4e10b4629242d184e1186212cc45a8af50cce244c07d8ad711d62324153821912ba42a45b244b38b46138461880fb15ae12cc47544e18b4610245148091023e0fcc2d18a291226265456688eb09c223241208e0106b91386137895d0c9e2802259c8c905b30a9c393405b96ee00ae02d802b0e0a288a015c2d90056245c02d894d0976138481d42d980b60fc45a9402b937e253449688f30056016c3da84b305b223424dfc36f00b706140158091129a245c81d890100b60fcc813489189aa22424d3c2df0641262657d855692ff287c4bec2db1ed900ae3ea802b11c60734015824107ee2bb44a080a119fa1da61eb8213014b04ac014402b8b46234445386330056247c4a68d0b13da310410c824d117a0fdc0528b53124902963b48ca4805700ac2ce8631135a2344052897187ee258e19e81b71de102964a6892d122e318c47989010f6a238c16980a5207626224accc891cc925364df8ed492971bb451144018a4210043af43178a420c5c2a3488f8b7a3daa446c03b1dbe0404414488b81ea0482443c68309a121f60428b250181158e04585628f9f2fcc1a884e319c11b6e25689a48da70cf46be8627036d076e11581da8cd318e46c289a08ad7186c313842a8ac7093c369450d884e0cbc0424423803e09246ac850c871f096c3ad434f9e5a195a12ac34f2141076e2bf838e836f18f40db41bd974a36b208fc1db0ac6241c5bb890d023e22cc0de88e920da179c6f341bd84aa158c4838b77121a016c37681db15721f1c4d381ff037a14bc57180671212172c2a888c684ab21f402d411f95ea242408f805a83b7158c0ed805b113a241c376857b1446242210ecf9107ce0fb42b5800483af08ec50482b10f9e39fa079c1c903de3a1c0b380f30012020a02dc05b120a076c211405b80b6087458388f680b7194402d890d0ac6241c10e88f70c66076c44e88e904aa22cc113826f0bce075c57e425581f6194402d890d15ea1b6a10ec65100b603ec4868255118e158c48381db113a0874474872511662bd45cf8908843b095456b890d081219a407d88c70c9a076c44e8563120e265410e872511d20dbc484857b006242ca12ac4ef04a91b6e0ed889d0ac6241c661890884ab0d7481141db83b61f5447b41db9ece076c26e890883b71bb407d864b209a35ec383890d1f0209545d0861d132a23a486181db118d158e2b186db0e0e23a236dc563014a1bb407d45978be62eca052c2dd16ee24342cb88870db6029445987270966231a36dc59716ee243431889091efa199c45982410db5221e3188a4909cd1c9e326872691070fdc77846db8c960b7446384e70e4d06f635a81ff185240c40de86da90fb1ad46144067858e2c3c1ed806717dd21ee41f8e9c90f335145f989bd0b1a175c84848778b821aba439c5992179) (q (ReplayFast.packedGroup 6 0xd2c2ec89090afa22746bf88f712d202f445942f783523772149c2f70e120a4c2f4812b121a0f4c237851305ee12ec181890f0bba0742181c2f7052604ac48683d308de19c402587090b96047c48582f306063f5a095c5e90bd61c242e089a5107e12a40a1830f0a3206a409583db00090f4e338804b05ee0a4c2f485eb0b621c2408f890b13e60c0c28e906f0a36004c608830f03520012181c29305ee047c4858143027a28d45a4859285271c24604811f12161d9c44e82930afa24242bb8d9685270a4c4868671023e242c10688b30ece227411583ef05ee172c63b83d309763f5c48742938e1217bc38482f7140a0a4c0e0814518ee0c0c18745ef87c61aba2b6c65b084b00c43fa430383520d2a17bc2f706061094318889d0bde243408f890b0bfe1a6c484857d0ada1b72370c3ef0b3218122b6c5ff0d36242417b8303084a18c444e8709023e242c3fd898511b2277c48786e10ada409428588348d370bdc18184250e12160c6eb86050c0e0fb40e0803b11b20336066825e8bff0bdc18184250c62227408f890b0bfe15f46ae89088bff047c48585ef121a0bdc3848303084a28d40a1830f0bfe06ec2d8867100961a6c4f944258bde243448387f9084920a67ee82168ff3047c485857f0ff10c0e18183ed1d8e236236ec04b023e242c65189d7121d0c0e13583030b621b744838a3504fe236236ec6dd0ff336fc44e46dd8bde2434338811f121615fc5b7430384d617bc486867100961c2408f890b0c0a182c2bb83030376422434dc46f069614622f7c2f70bde1c241f1869b0dba142c2ff830e8d370f8c38489bf0d361aba3ddc57f157917be38485ef107e129c1f685c10a320c0c30545ef8e1217bc36e89a50bfe31ea36ec3ed0e122f2c43d860306d117be38489bf0d5e2dd44d243e38502236217bc20d10c20f8c384811f121617bc48786dd1af60bdc15184ef008a18342bb8ca30fe627244b388d90562231c37bce230e591b7617b870307c63e444df869b934a050c28e43e387c6236417cc2b317bd0bde17b81a107c6001415a88d885ef0bdc0d0834a85ef0bdc17c851a8bdf0adc46c4425823e242c02586570fea28642f7420d884a083446345ef9572241a2c9c9070af22422246c11f121615f42bf89090e0a241a212c1f70f750b562dc81ea853b1bdc5058c170dba177c00242258c76373c46c420d891a2362093c3f11cd102fe32083fd13fe1a6a025c8d910c2012c05f820d10c2012c42a80bf823e242c44e822d044a23a441488c6809702fc48388610096047c485889d045a0894463812711ee24142bf80151109049e4748641011a3bfa05fc11f1216012c44e822d11d224144308219017e09ac13d829d024e109447b412788861204093429d913a047c2c9890a817f218431f811f1216012c44e8225118e071c11688e9043207bc0f68d63102a053c3fc80bf066a2ab40508a5307f63ca42018cb70881012e430804b041b287c4634127953620b2025c8610096241c0a6863f023e242c4828a1711ee110c34385f30432071c6448fed00f209ac27b8b270aee19542f787f50c2a25e2025c86104321a1c08f890b0a4e286c2bb85791212287c46381c705aa3c2c783815d1b8a049c1068ea90c3642fc025800503de39ac513829c943f047c4858223012e23a250dc11f1216241450b88f7088619547bf87f4942f2184504c09710a7108c42948619166047c485821f118e08a44748219189a23622a6c5a1029a13dc2a688608b2715dc2be859312110ed64878c290769281e1528320940709242d09060940315f448449dd918e20ac46c41fd9212047c485890f0d0e35ec3f989c912ce04443fd8985008a07f43a08a43132f0f0c2ae4741857e1d0404a41738ff626144ef40bd8d0e047c48584090cb2195c2bb801f09ba24242bc890707de265c1f4834d13ba243c05e80051f9a231c4f388e902e61f624f3c0550ec22b0c2058688817b136404f813b0a2a02f408084b693bb0fbc37984d713a2278c09d800492d3047c48589690cae15dc4ee89e7113a007c26e824912123fec2bc890693cf047c4858657168215f44838b331211277608f890b014228841fd885514ba2274014857d0b1224224b4c11f121608b4111889d10aa231a444c9091107137444e47bb823e005c48547058b0e147c441420d841a222234dc3fd0c821a6a330c7fd0e2602cc6978728823b070c1858a451cda04745a4463392d227d2229c47b08a5051e2d18147118a01845bb88d0828f19843198147119518ce3198d910cd728d4369466196ee234403088c5118e18cc3dd866b13da19844618219049a1c144558bbb1191051e5bb88d100c22314293814693233e944c849699d7628fa4a6cb3d0baa27e452f83d70c8d041631d8ed101aa0724082488d86a23f82443c7e911fd114e33987b11016114a42ec7ff0e321fcc4b382a502120ba2420c2a708c120ee116857d0cae25a46034829828a08cc13d82b10e120c32365c3510b1a35242018cac89ef205466844f384460a9c27b8a4b09e613c442082e889ef206440f8a130e32196427b82e8844f089c41d8922844f05a40ea82dd1d62089c50e8e80844f05a475888290b62246c113846f11be36b436587f5124a286442e88fd1cf2106473d485d8cfe2e8a41dcb77124a41b441d8761101620f607489509077) (ReplayFast.packedGroup 6 0x22742af8907076b147c2c18046874b0adc0abc4c3064104a60ab8129035a197c48442b78fea1fcc4f789c9039e1af20abc11f035a242448582b7120e055c2bf888282af07f40ab42b780860adc27683db035a242402986c8856f06b4484852f11b107f60fe83a5056e236433f82811bf90ade0d6890903fa0adc02184ed06b234421d2c1ad121207f415b811f121608344598043120e1c041d284ed16920ed444e8f610b621c3a1dac1c30b1e31121d2c70103fa0e940e183e318210e960fe811f12160834459889d1ec223642d8867f050231c44ec42b79a6e1e220fec1ad12120adc48781b7076a047c4858043008a0eec32c87f31392236433f909919ca0a8c4d081fd074a18dc48343cf8562073457843b589760ed41ddc1ad12120834459811f1216087c11588c7113a05740508f4b08063ca422043b5835a242425d8bf3035a242425d81b7056e243c84c83a5120e18dc1da88c711b219fc0e68e5e876b047c48581ad121212ec0db86590fe6259c02189050986131417d873f00862414262811f121601143ed43a591ee047c485820d116619643fa81ad1212220c022857f00610ade33d86eb1a6e31aa0dbc043120a047c485844317e623da0d6c11f121608344598043120a23640db88f7088606b415182b70562243c463821f0a7619620d6c1ad121a06dc46c82810cfe010c4cd81fd8e020a0433f86ad107214b20dbc1ad121a236433f89a0835b236402189050662243c1d284c503fa23dc0d681b70fe627243438d7b0a6e083445987f513de322c19083a103d50e960fe88f7066206b40db87f313922ce448741b7823e242c14985791afe241a0d6c1fd11ee11bc0d684bb07ee2c7a0d6c33103fa23dc10688b3035a20ac46341ad8d0e35ec487811f0086012c482890b07ee0e941558c8705e620642bc8a13120e06dc0d643a5823e242c1d28293035a15e448381b7867a06da1d2c11f0086242c48287f50fe627bc4e48c8b0d1614dc2d886d309d6241a0fec1fd06631a0c05841fd823e242c0258043120a34b42a9820d116607f44ee42f195722432173c4850b6e27ca058c6f501621e242ee8d2081631bd46a080b08527047c485804b0cad06b6025811f1216328c2bb85791de2241a00ac11f1216241c00a852882fb1ed446c81cd1de61a0c0be85df017b0eec0024043817a231c02181a188062bb205ec0bd116606840d6890d0ce2047c485829311d225a43f98967139213bc02282a714961cb40898c06817b02f448681ad91b20fbc6e7861f0c3a19fc37f804317a6144c0a086a50876048413340bd852623a446c811f1216088c05e8043008a06b41da82a700aa279c3b68909074a412a0d6c29311d209bc08f890b044625b20d0c3b511b106562bc89f282af055c48640bd817a242447b83ef0342241c2cc833d06ea0654246801f113906562cc833d07de0dac1a1804313762434025811f1216011432b87fb130a15543a685cb121e1bcc17886e1032a19920d0c04311ee26ec486811f121602f4484857902af047c485804b138502f647b8bf300870684486804b09ae243c6bb829311d2010c25d81570aee02f446384e71496206440b881f142627bc38c81ad04de0cc20d6c68d05ce16c40d682258c0e142430440bd91b2055c1a580bd039a028408f890b1e8e085c44e815f1401055e0d0890d0096047c48584d7121e35dc14984d5069602f425d86571fae0bcc3f984e711b227240ab82250607073405c82c9911609a2112c4d7121e0684486804b052602f41a584bb05e6139c46c81cd042e057c773890882af073408f890b008a18842e6890902be055c10b41a18342089445941a18592231c14988e9023e242c26b890f069602f402184bb008a08a446c8dcf10fe186c48386750342195c7eb87f30b9a27244848faf02be055a0d0c6ff0342056418142c9852623a408f890b09ae243c25d8045054e08944598b6319c902f61a580bd05922362178c3ef0b32183205ec0bd11b1068608f890b0afe15e444e8569121102f608f890b008a0a8c487829311d212ec1a580bd05e235dc360881713de2064509890d0aee068402183ef0c1216c464d833192d222ca178c5770086047c4858dcf10fe2f842c940bd852623a448780bd118e0bc43f989c905ef19d452542f3823e242c0228d77156102f616188d880870f6c17b804309ae243a021c0bd00862274179829311d2047c485822d0b9612ec70f8303913a0a4c08f890b0aee15fc2be890712120fbc2dd856118a61be2179c29311d2047c485822d0b9612ec6bb8fd70afa0c0a021c04311b103c654986211355010e05e8043118e12ec2e5829309ce1a5440c8a13102e27bc1ed865301e10bc608f890b05260bc447440f1823e242c14988e90d6a24242f181a305e20a4c474811f1216172c0228579120e21fc1e7890d0b6228d45278c9b08de22cc17980f112a5010e08f890b0d6a0f6c2e584bb039a0f4c4868d7700963f5c2bb80431212178c2bc89071e8e0fbc21a8f8b06620daa021c15d00862d221e9c3d3023e242c2e584bb1c3e21fc6e789070c3615e4359890887a719fc14988e9023e242c1148a93116502f6366890f0cea1b3448785cb0976047c48580450d7a206450986ff121a012c65180bd120e15e4181c653121102f608f890b0dfe243402586cd121e328c282829311d2))) (q (q (ReplayFast.packedGroup 6 0x10c08f890b009622cc03e890d02520044474826f045200545549089091a227414684dd118e04342e9890882b308a402290570cb2121c24287f3139207ac21c83a4821b012c459801111d201f4486826f023e242c00a8043120a011446384e709e62dfa03ec11f121600440228015009622cc03e87f31392043448487fb130a23640ac86bf0546139c0e6811f12163a3c4ef889c82b3005408685cd121104360088015021a2a44273410d823e242c0228015009622cc03e87f313921b0425d810d0342231a086c015023e242c022801111d2012c459807d0fe6259c432407d823e242c00888e90452010c4828d2d0cae23dc246889d09ba092c2c9404b91b207240ea80150d6a047c4858043002223a402588c709ce01f433f8287021a0ff41dd889d1036313c0b387491e4220bc42089091dfa10ea086c11f121600444748223002a010c482804511ee424c3f989c912ce10e41e3833a81e7011419d407d823e242c00888e90096231c111801509ce010c4828045121a01f447b85f30886424c27280b30fe627241e384fe80fb047c4858043120a004447480150096139c48688c7044623640e489c50c8a0eac73083bb113a123414982f30fea27bc1d085a4809723640e4811f1216004447482330096227411680f30c7e1e3c03e890d02b20ff4103808d091a0cfc135810d085d056608f890b00fa243400888e90096227411680150086241402288f70be6110c69680b30fea1fcc3fe89ef13921c4c69784fe80fb08cc46c80f30f1e00e431f804b0392010c33f82870b8a01f40f7877910be223c2c18aac81e708cc46c80150d6a00440ac863b0cfe0a1c07941598096227400888e9023e242c4838b410fea28642bf82f08097010c008828c803708cc0e3863b0002358c4db4015831222cc46c81c9003605640c488b3002a241c31f8c291699006e0ac801b121a012c08f890b031222cc00a89070c7e010c482801111d223dc2f984431a5a1fd44e789ef179a1a2c46c8c29039205d45de841b073206da0bac90d023e242c0258043120a110c5de87a482b3006c486804b002a241c0c488b30086004447486290a3e24240ac87f50ff627bc38a817511ee17cc5e68b950d1609ac340871f102a047c48588b30c7e07cc0a6889d0afa34f20bac51f121205643fd89850a4205d20bec2350c7e14e480a4175823e242c02281f1113a12342ac8343164a26d20acc04b023e242c0218905002234b414988f71afe15f4211889c8037006c46c41278a3e20547c5823312b102561fd8647014213a452d401b831222cc00a89070c7e243c373801a80fb0a1c0e4863f03e6022440a89fd1a76153a03cc63f1d71005600a807900fa047c4858043120a221447b407d823e01f44854079823e242c03c807d8af215fc4444079921e062445980790b620e342dc890d0c76000458e4079921e005447b8079023e242c0218905002223a422186550fea27bc3fe87130ffe1c6403e81270fe6259c0c488b3008a0564174813104161cfc46c809503f63bd446341598fe6259c08f890b002223a402282a307f6231c42e88030415049e08f890b00862414221801111d22f340998299121a0ba425d82a31325008e098802280fb005408f890b0086241400888e911ee110c32a87fb130a1fd40c488b3121e0114111822d118e22740be89090d4e0fc451080a102b235344a34079823e242c0218905002a23dc22181891166243c00888e904d605d4486863b1d3601f4111822d118e22740e3817d1286242403c85791616299c04187f50b62049c4e78d710d6101f60c4801502ea01f40c4801511ee010c482847f09060f3203ec043120a005447b811f121634b43fa89cf031222cc0ba8443121e09741068327084201f439d877704f109763fe87130fea273c135811f1216010c48288f70886004447480eb0532236420e84bb03920fc45e18a3b086e0d34002420d802a06240ba83cc836f214403e4175823e242c021890511ee110c00888e900962b9469682710fea273c4f7868b0b72082c39d817500fa10820bac8b30096047c4858043120a00444748d2d0fea27bc3458175113a092413885b9004e1e7c3fe871308860c9413b801f0b4e04bc18c825c82eb004447482710b72009c3cf820b0e3e047c485804b0086241469687fd0e261fec38a84430afe054e13b801d05ca05d200ac11f1216149c0c488b3008619041fe81b7121a012c106889d1b5a15fc3fa8a1913de02341e9826b11b2072400a81f31212054c5c9886715fd0f4e08f890b036e2434025820d113a36b43fa89ef0a4e179c34643bb8c8202344a1420d8312083200ac90f07fa06dc48681891166190429381c908521ee400a8b29160108364598043141106de4878189178a22ca0c4c189121a30a448788d903171b9c0c541ad8dce18ca0c4c129002223a4137890f035a24240db890703120a4c0fec3f70aee258a0c4c01111d2047c0c4890a836f047c485857915fa27c414941ad802223a41378687023e242c11485d5035a241c2f38ad3100e22744c581b6835b1c14094c687023e242c0218905002223a447b85f30886415a008c1ad121204a4008890f18523d12008c043120a047c0fe890d1216012c0d68909025206dc32c87f513de0834459867119160e840f588d90fe6272450c8045074a041c64388c70022) (ReplayFast.packedGroup 6 0xce62558338878313644ad43a58dce15021c4c51f19010dbe770811e84b309640c4435f9e5607c21aaced9023d0cfe7df810c867b3fbc08643279c7607ca18eccbd02190c661c48206860b3b34107415f88062502052ce8f014a057a181c46d00210266373867b09a20262180ccd705920864179840315da0d2c51388ac85e7335c14682c885e31b4c458423d8b1e28c43148bb684271b4c19e863d07fa216451a415f814208f410940b58c52057c29180b485d302847a142e58c1218140dd81fa81032c94040400380063552169c003110d0b26001878c858f000c3bf42c180061ea2150c0030f0d0a4e0018e4484fb000c4cf427980063fca13bc00308ad0976001896a84a7000c427424d8006143a125c0031f4509060018fd4847f000c49a422980063eea10dc0031b05083e00188a4841b000c48a4207800623c20ffc003119d07ee001870a83e7000c49441f1800623fa0f3c0031175078e00189228313000c48e417f917a11cc45a417b84e204cc5cd41759d623e7a0b6c7890806209c371414798ca236a090c22301f715e440040f5993a232c58588cc80cf019c4e240e3800601d447040d5865e0c8a03ac0e3058e073410b807502be05d203ac075039a0b1c10b814702c501d6001815d039a0b1c108821700ea187434180d5009e05b40d38ef304c209a418081e701ea0d543218009010a03545c484d716f612d41af8e2c80eb057416381cd0d060354090804f01f6085c0af826104d201d407a800881f703ec090416d809e014c5f74121839a0354163816d0d0604820b6c14702d905d62ea817482db073416382170d06100c31681630ace05d20aecbc7039a0b1c341826901c6085c0a3815d0d06038c0a380f5146a07341638211042e069c0cf840302da1664304854b06b610f20b6c1e31319057634181630baa14d42c18ef307ae3e847534147839a0f443c4840308750486164826081c70b1c0e6868301c503ee163868301aa014c18140e384d2035409040cf9b9203547ca4081810201da034c67708a9019e32283ab07762b1c36b8e611ce1016e0ae80cf0a3e083a02cc92d0c7219fc1fb8dcf00b2234c0e68d07171202843e583d7063a021403b8d7301a613b202cc92d0cfe268447a810d044600f44908059117e01843fa8a1d1302016a030c10d0cae3e642bc84dd124d016e49686391ab6016c19780a280b724b431c8d5b065e24b431c8c1b1ab60c942568059007a07dc6e783f7164a01dc4de80d3124e3ea43b94059807a248433f89a1021a0724322828707760c9465e8e911f3100f62dd86d28007000c0ff401581aa0052015c6290e4d000e01e8067028e01a40018b770bc200ac07d80e900b20fdc02d806111da3a2c45082210aee0f044f6824d116d018602d8b770bc203ec001803d00ce038c0bd80610aee3df2030c0030bc203ec01e80612056019c0a3805b01c623bc110901d16ee01a4015805907ee03a4836816d1a85038e2f080fb0b9a018602d805900d22ddc01580e90bc203ec001906d01c601840c4889880c32ddc015805900d203a401e80670bc23eac07d906d028e0a9c03040e396ee00ac02d805900d203a401e80670bc23eac07d906d203a018652786bf08de206472a855b1591016e583805980d22ddc0158061007a019c2f08003028e31e447e889b11f615ec84b40038faa00f402c836701c6016c0018a0f1161038e02c836711ce0b4c00888f900d2019c0a38b770bc200ac30880fa80d3318c0348987007a019c0a38651179e2ddc015806111fa226c45888e70c9e1c34071810c80d301a4290833710661c442ce87d080d30fdc0bf80690d3105fe0bf80a307ee075e042807682ff0fdc0358698807b00f43138b52807b1d9401e4091897e3bdc678403d807a0166030805a807b016c1b7803d0d06162c2ea86fb0dda40c46f983051e26016430683d702fe15ca01ec68706de239c169801120da019c0a380fb007a23e42f98a65102e27bc57a8aa9116100f61b788e701f600f457a858b1162019c0a3906d135a187439b8b8d047500f61b788e700ce051c57a88b1043600f42d985e101f6193436a83f1078100f657a88b103ae226c2bb868706de239c169801120da019c0a3865111f61cdc28f809111f217cc55488051392299408685d50f2e1bb401e41d783ae2bd445841d786de239c1378067028e088434382d320da1944392810d0582165a0dbc64d17f62ae42ad827c8317239c23888ea80cf090485680668243048407a8bc68207040c15041898af6094a05acf8b042d019e0c480670c5e00ac030889b05a6004433989950316239c05a826f0be620c20c5c18905a61c1c0eb41898bc22ddc169818905ba02d407d802b00c217cc60a818b0c96138447e418b81f6018427085a318f2290483a8bac83132ddc015806115ae239a033d051047e07345db823f1baa0b4c015806106ce02d403380fb182a23f432585f311ce26541378c79175905d63c48ef2825304c415482e8823f07fc4704119846a012a086c0fb125500460088015213103e642d80a3010a2c948218077023203e203ec1bf0339005646c80110cda00540c5890c809718ec2178813067e150c7ba404383d63a5a00ac6710023012c459807d121a04a400888e904de047c485801500862414086846f09e635fc46389070bce0a34569889c821b)) (q (ReplayFast.packedGroup 6 0xa2e38081c30516210a1d9c3f1076619d410684c50d8e20645ad876d04021574049834308790ece5af812885f70af42c9810d041a078c11487170986131433a86a70fa604a617d879302510ebe3808c7115e10dee1068359897e0fcc38b43338e020492175c3ff0cfe18ec3bc81c90c5a127c24e8523050700ec06c8282859b2a44120423f87fe04c2099c701165504c62c683a8823b138c26f8004820318ec380829108623e0c092811d0d5e040474c84ae824b157c35586a9093a20fa08bc61f0c4a1aa2034c52704fa07c403480b5934219fc08f40698a4e09f40f885b100d202d408f40d588c6049400840c99a2e304c8018466816b18e42af84990d620ce4761407f9836109c199808480d301a4293827d03e2047c33f820d057a043425f86390cea16d42d880c9076602d435e88190ec2035423784750d621de4147826b03ce1cf403f81de81ab035408f40b5845209041fb87cb04f2148c05a8cff000903561bd83b30cfe12fc33a86bd102e1e84226845107e2031c19c8ec3070e099c31480a306920352064c06903e2047c10682bd021a12fc103852704fa18e42da85b10192078c1148b39103e1c6408b8023097e2ce440c8b5b0cea1ef41f0879b0f2204a61a2855c822f19fc103846f08ea1ac43bc825b03d609ac0f3875b06420aa4098812905d6086c0d740c98a4e09f408f867f041a0af408686390cea16d42d8823f075e03241ac82528193081c1068133021a12fc34a8817103a207c3d0871309fa25f4106810d097e041c0648117089e024c1f8843b059a10f21d7c5b10c7208fc25f820703d60c841548695103a1c4c2f6423f8cfe12fc103846f08ea1ac43bc81eb04d60c8408382a902622d2434a823d162901a6293827d03e2047c33f820d057a043425f82070c7219d42da85b10b96174400185ab047e0ebc252806908a2184c23784750d821ac43bc81eb103e09ac11e83210e3204a2252c67f041a081c31c87a1102e29941ac81fe875f16ac086820d097e081c33a82a90d7212e40e98475026611443d087bf102e25fc27e423f857a043400185cb0a4e09f408f867f0cea16d4063823f0546257c129423f818e19fc106810d097e07c42d883af0d8220643b0823f0ef20a0c51e423f83ce1c8c11ec1e7043208fc10d823d041d0ebe33f863904820d661fb83019e4e1f2a166c359096d0af6293827d02db1b9c14f811e817b252c1074007815a16c40ae80bd06020af432382cd075e1b9c2878007038902f60ae81c702da02f4516864682db0c0436784a5059a191c1ac816d0ae9129628f80e900ea238a015c523038e08cc7c58a7500550c060ae81c7017b1ed46d986e317d602f20aec15d0b1a0c02202cb6b0cb10c06202815c850b0fcc3f7415d83ce22e40ae88b70af2165c00a867906020a1445e84a501d216a2142c015050a0fcc45881ad11590a160f388b902ba22dc2bc83010cae1fd4142801481331b9c33d80990b921e22180c5970602079a252c1e7117215e445e83011fce386c57e415d82ba22b2170c14b00f905fe252866a82bb165c45781e7008a00542e288bd060205742e088ab0b6216dc21988b502fe0bc464e87f50fe61ff44f789670e262e5413881eb03f20a941708321097a13ea2e2c6e7053d170600a86790b2e079c45e83010b821a2c4058a13042622c469684331169170645e846f08f235fc45845a993e610cc0bf45978dea165a178c8b503ce110c17845a38cf602c22cecd01058d165e14f88ac844324dc0ff8221041d16563128623014225043b48aec8b271634202432d865a0fac1b5402b8a3e00aa0adc15b214d162e2af8a92834b28840d283fa8ae70bcc1648cd70ad310842b341418282125428a456786960682276c63b12ed12d62bd87b282f7121c0bd411d8b1e047219ec33d1fb50ea669c83a880970ff402543af8dce0eba1bcc67906f1049e2908126888f111c25a44b7888e13b2258c447096d12be22384b08013111c004446b888e12ba1c3c447070d0e2e223838a802311ac008446388c60042233c4670021036606c801087070e0c0084497892e004224dc49b0021127e24f801088b7116c00840d181a2004206bc0d70021117622e80108933126400843818702004224ec49d0021138e271801089a7134c00844cf899e0042266c4cd0021125624a80108927124c008449189220042247c48f0021137e26f801086ff0dfc00843ff87fe00421fcc3f90021157e33e80108ab31a14008454d8d0e033c6454541849225520acc67102b1090e33b89a6823b090c08e45398cea1a72296cae7125d024633980908a1f1b9c4c845098cee211a173c67105cd139e3e78d02875313741d444e58b1a16a2125c24b18d9138681a81f089b72b640f944d58c9a1b52268c31d189102062018080895b166c82f404b852e012a1d7c67b12990de61f98378873300e47ae42d18b320b420c0c3990301059e5fb8166874f0e9c1d742df8cee0b7a255c2870b8d12362d385f88033165400c44839f320432093c1cb024d09562c6825488ff08c43a9432b8dea0caa05cc1cd01710d1e1fb834688db175c3874457802642e2043c587010d11562eb8a0c886b18ec26d442f8cf62f5a214c5a11f9d108e31d8ed08843169c7e643e38c7e40f21ebc6cb1bbd0f4e1fb8698835b1a0c0d643d1849215321e6c5d500ad) (ReplayFast.packedGroup 6 0x7fc03484331526043412081e70d4e1dac81740e5836a048a066c11f00de07cc33f80690b620a0438186af0d562814253861d0382051441a830f1696001410e897b1f4a10da037c16b03e20fcc03485b101d20e74086824101ca1c2403780cd028604f46eb81e316a21f4c2ae834307de183c1b581c11f910336072806902d6047c0f883f301d20e74086824100de16c4132870907de183c0e08dd7019a30ec08340cd856a3b1c066803a84cb0fcc086824100de1c241328ec7106a1b8483785e280df01bc17d426587da1c243078605037637e400283db07b209941b541df87de268a083c5831bae04f43848b451b2e099206fc0690e1203a42d885cb0006160c6eb86070c0a041c0e083ed097200ec06f878081cb077c107839d048204340b581f108f216cc07483f30cf207fc2d8820704a608843928eab0792000c2d58b45064a0f343c08bcd04e2202c0c687a701ca107a1e6c679097214e42648e588793094c120810d07e60f220efc39d021a03a40b581f107e6047c0ff80690b62166c1e680030a3e0e240ef8a5903ce001426a82070b361c240e1813d146e2d2a1e6c39d02d607c41f980690b621d9c120810d04a60f264988c0a873b047c219806886370c6c6b443998b4609021c5c433023d0e161928b4486b721fc08f4337a05e079a11ec2f9023d08261518145061d05ae034816b04fa064631c81779b9e047a0b5c17f00d10586140811e80d301a40b5810d00f30cc408f406980d21294003403f8c8a0cdc0e583f70c8a39cc1d5844701ee0202003c16b021a001c0b681f2800f05ac0868007007e079c343816b021a005400380690312038c10681f107e6081c0f1867904ee1cd47a8874704d609c408f8781039201e40ff81f108e20fcc33c822116260a9416d872b208100fe343801503e2081c33c826f1ea2038c13b400782d6043400a867900d2062410680070c7e3ab475584730b06175401f86f5049a08f45d9400780d2062428f816b021a16c400385831a3e0f342ea85470a6a0d6c0c8860902ee0542003c069031205ac08685b103aa001c1c4851f0b060f342ea854702c214d4104838386b618221acc51f0b0632c42a3416b80d2062429e816a86a719fc14387791d0e223c07b84ae865b09345d942e985022d0a0fdc3ff08c5077e28f853282d712ac0f886b500d2062410685b10452000c0b5832d023e077c17081f303f612042cd83590372181c1a981a904d62dfc174825286b308340f886b50452000c0c4832d05c207cc240855906b209ac5bf837b854620dc12943598d6a0d645bf82a3171e094a1acc207031209bc1268eab039205347f6812286a7166c2ac860f1086181c0d4825f04c20344314861f153212b2170c3ff0c6e09142cd8323023a06e41998353093e127434f82e100750d4e31b85591c6600447618317073a028c30481a904d10cce31b845b01b238cc29090451d850c8e31b859b0ab20c8c06880d90a420c5c2a384ad0756118a191c59b0c6e119c181849f093a0c5c1c28de500760f240df85be83bf16c40348189095605ac196811f03be18dc1408e33093e127401d814b0731077e0348189095605ac19681f103c60ffc08f8c5f03ce15640b48003041a07cc0ef81ff039a0ac411b8211144e0f2c0548f8b023a09a4002838301a20d4c2318a710645077e33a8333102e14dc64382db0f022b04139807b10161d840ef43338b6e19d44f78ac10d0207ac3d683330a6e321c190433390322d6c2c08550865b078c1bd81f082d7000c0f184ab03e219d40348189041a083c08f816b05560ccc1ac832c8667062431f8ead1d560934240838a865b0ffc2ac81cd0f96148443580d90362119c26f827904d106c61ff85590f96148406c81cd079601dc14581e5036231a2155c6b504a612f2145c559039a0a2c13342458ab21fc435581b1893a3b0a0b5c11f105607fc0348189023e0cb4155820f03c60b7425581f10cea083427e81b11d5a05ac75541b180d2062408f81e3041e13f40ff832d05560b7425581f10cea08342d8824503ce0ccc0f9816b890205ac03d827303c105ae2db86750f021a0412d82db0e3e1d6c29b801d036205ac40c433386f60cca122c245023e072413d806909d2062227ec219058e18fc13d81c909d31e3c0f788151dd90cb60f181ff000619d42b28b65103208641638b5b0c7e09ec0e48cb30aba1e3c0f7857706860cb404144bd83fe081c1108b6482af3b9c2628156895701a4252c1890b621b4a23ac67f071a15ba22ec4ab023d0e2e10d8bb28403127c100417d8d06023431e8b4d02fa356a1b9c45d08021a0c00a86d109d20e2c201837301063e3c03b804900762b6c5bd445d88062c7a228c2c91406088221ec3ff1e750ece1f084f885f715dc2c180c284a33004128886a857b0ddc231428b81b21174290862c817b19d405e4201893a00ea061ccb303c502f621c83c7064101a6293827d023e01a415e810d0cea16c42c981e30452000c05e82a3075e094c0e68e8f07f633f410781e7043215ec5508556817b047c06181ff1056030c0ff82bd021a164c0f182290006159440c8b5b051a02f2061c2fb057a04342c980030452078c08f86750a4e09f410685b103ee0ecc26186c710321db45ad8b61040207e42ae85770af6024c10c8343041e0a2c164801f01861de46ac8dc7087d))))) (q (q (q (ReplayFast.packedGroup 6 0x20144078a1313921c4c32a8577035612fc1ff813102ca21b402e8053060e03120d5c6bd166e13e207fc2c70592086407f81c3031d06665778d148327070c4d287010325063e00f85a7183206640c740ff858e168407f4183946a04fc13f85fc81ff02bc0d5821f058e22b40c182c90432007c0e18a35003221b409f827f20e5031600f8397034603140028c0f01fe41ca0d5c18305920b1c51a8219047a04fc0e1830904fe047a0d1c09f072d067600f85a106e9064e14a854483070b1c2cd82c90386014c43681778a3e29620b5c67b053902be163801f059208640e185a70fb2063c0578177146a150c09f816b0bfa151470785fb1c3200620b5c2c7015e0864164817702d628d20bbc42902ca169c3ec81c30c120f941f580190076383c09f830902d709fc46040af85920b1c0b2821900de169c00f81c3031e05ac12c8c191d2636ac05741658fb2169c0e181a710da175c00c40af815e007c2d38dd907ca00640b288cc82d7232400f81ff0886231442d887c82cb07fc468816381d21faa0b0c5a70386014c1f28c7310d902be3ec81c305ba3584535831300ba383c09c8b4880df0b1c164859d18ee26e443787d880d307541158304802301bc0348011080602bc57681e30976135c266810d04522ce440b817f05a505462cd81b90c0d04de38b81e28247156413041178ab2036423340af88060044034831f00de16c4034800904fa1bfc05786af022e00441d285e307de182c30281930b4e071208bc01100d209f42d880af020f1bfc08b83ef1e46048c30581a7020d048e37f83ef1e46045c0cf81078142085a072c5830a3e208c29a8e85070502be03480af01ca004207bc2330f1d03960508a5c815f004403485b101ca141428180f7091e128c2508d9d04fa0e1c25d84d7069613641fb810d036a0ed430781e30452000c2bb8b3910322d6c2aa8343015e32b207bc06901ca140c28284bb08de00442d881f1099a135c1a584d907e604340838a05036a182c5a4822901ed041e2d88f23021a004413e81f3076a078c59c8107023d00d601c80350961041e769881681ef19e439987b1089e113406385ab18060a8c08f81cd0cfe09a2072c01100d2039413e8aed0c3a05da072c0e506b601a2072c01101ca07c42378009040e01a406781f30246037c07b8005076a041c0f1810d0452047c13c8403157616dc2ae83f30fa61cc42638ed281ef01a42d880110012039409180df08de013c054813701ee12c41d581510de6191c22c8def0dbe151c424818302c505460f181f3021a047c0e68279042e08440a88b9510162d6c84a855c82a309341188162826f004405480e500d216c4004815101ef04dc07b812d04f2047a0a8c5830a3e048c06f84b10756223c2a586190c7e215c05c811e824700e401a8a9715d903960728068820f191c0b240e5894605fc13e40df8922125401d4009801231dc034406f80d21b2c008400980d200442d8800904fa058438486af140a141c28189bf03820f6c15c830e80d7202431086370e120fbc2cc8eed0c1e176c43d40098b3216c4034870900d6136400281bb0c1e140c004811e80d70f9c1ed8604801301a400885b1039a0ac4004855904c2156415881cd0e123b1c1f6826901ae13341ff806b08c601bc1bf8004801316c4008806900123b1c1f6870900d601bc1a5851280df06ec0d3860a80d73b1c2c282ff1b41002600882b1039a098403480110b6204cc13e862300d60ac4384830b061e04f40a1806f00123e440d582050a1610ea004c053039a21c410b825f00123f72037c709000a16644fd406b8c32188403480110b6204cc13e806b038607040dd806f02a21524301834b16e901be03581c303760704158803b0c3218840e681511a3e153c12f8163066a20a2035c2b1039a1c24117827b1cde18fc18681ef027a2a9c12f8559001201aa008c0690b62047c037801101ca037c13d8599020e124424a875702d5041e2cc87090ab206741f786e10c1e068c00284cf07aa07ea06fc01100d2047c037855901ca20240f98709002a043406f81ff0b62041c0918491092a3b1c01d81c102d615dc2c181e3041230920b5c70913f6183c17c8368824701bc0088069023e048c151816a833b156406b84d307fe119a0b5c709028a067410e800509a605ac28c83ed1d8d08760a287090376368480f419d87ce133c28c416b8ab2035c26982630c56119a091c5b100d2047c00880e500de156440481f3020e07fc00a810d01be25ca083c709058e166c0e189fb05f23402072c01100de047c03485b104fa124c099401180de005412081ff00d216c410382530022079c16480e504fa124c37f86af04d62eac613875c81cb07fc008806f002a043408f806901ca21fc0f940e583ce033616c8206802301bc08f80690022124424a8e6101ca00ea008c5b100d2047c03780cd04fa18fc00a81c904a604342ac81ff00220fc42668f3b08ce118c0f180030aca20645ad855101b215dc18b4011820e16c4034811f00de03340f9827d0c7e0054129810d1cc200445a28bd503c500461cf833501b215641ff8010820f16c4034811f00de033413e81c90ab2039413380d101b200ec1c083ed066a0ec2072c5b100d2047c03780cd002a09f40e4855901ca053c0ce40cd89261de2037c0cd040e047c03781f30cfe05ac0f883f30cf2) (q (ReplayFast.packedGroup 6 0x157c2c5849307fe133403f805b063610da02dc29b10ed007612086ff000219fc6e7887f1526187400c805b11ea240c49088d3117e0874118892707e619e42bc8b5115661d3c3e3875d15ee34941f7889103d61c740e2801d02e222a42d3801f137206e41ba834914720d0210ec22f1b9d016e33f8a931b9e187443f8001043a08c433b80190482016c47388ed11de0fcc3e6405b803208f446588c5119a0fcc2bc805a847b19dc00c8241054e08f4270865707e60954353823a84ab2b7c45b423d8cee1fd43f989c919963ee2118c6ff092613346a9421d8cfe2a4c6e78241000208740f4422f8b1a30ea10ec6770032186c11787f507ae087466588e6843b0a9c10e422f8cae15dc514421d8cee1fcc4e4899d0b9635120f4cdcf0c3a19fc24984cd08ce3a5406c40f1803203c410841ad8fe627247fa824a832f19d46d4415f8446234a0a4c9df112d03062c38d4901ba161c85a8e5e814b13340d0406d8432028400f815f0342030452e834900da029205dc53903a5016e0228b6b0cad00de7f488d4803708642c3851f00b6335c21a801b006e02ea08bc0d104cd02be14380ae81f30ffc4a7409b86a21f8c1a5874a811718dc2af843c80ff133424981fa80b319d4129906480970344743403d87fe1f2a01cc3ff022d000601e80008067249c80e8a6c8003012c08f804b11ba000404c80388003012c00080590072057446088df0af219ec373803313e9016601c867b0dce27e42ea8a2d085e00a4446404b835a00e602c88e507fa016408f800100720164179804b1032284c032c65711ba36b42bc889709ba237a025c03900b2012c7c488db0cee01146548d39032d012e02c8499009501661fe868700b200e4032820d03120004103867f0c72004403f84bf011620642ad876d01361f2c79381e301ab327c064c28d041d026e0f38207205e07fa045c67514962ce40ff830103c50196000803905e6019440c8a130cae15dc045800100720bcc32b8577208e18e407c408b89ce026c4de406580fe019425f8677008a27a435e82a30b960ce4761867f171e346c6d4406580fe000401c82f3008a2444045806510321db450986570af2244c43c89bd0a46024c7c58c4280cb12ec19c8ec30cee19fc01c86c100ca023a045c039122200041798bf3122615e432b87fb130a24444898579200101fe24c867f0c7201fc2158ec3011607a2047c8eb14962322032c1cd157d00e61fe84a30c72143432e400180720ce4000404b8c720fe4064842a80732f1402586390d0e023443186e501aa0eec01c806509320ff42168325065e01f459289bd1d6206cc047805911c9023e75889e91b163a2a03ec2a3048e2a12032c0650c72306a032c0d50072271424c86db0672012c10e806511ca08bc047803b008a08ac40c8a13208e052403e422f965221e2115c19711b507a64d2895681ab128c4e240c98c72157c1fc80d50192109a0d9c91911d642ac79988c8832f12fc29641919e3227a208cca8513d242ac125404b832e012a01cc5bb007218846be404b80962f14086404b832208344e2849903fe081c53288190ab6012c008818915921912025c45d052e06cc6c640398b760a5c1fe8f75009604644ab8037007207a454f422191ea08b4454421d843a065e234808d10c6065c0008a3d1515087610c821d043e086410e811e843f418c46a421d850e38ba108c2211272081a104c5f112a224b2102c677097e3f5a0d4c4bb1aa502e608f81a90926128c0f883f3140a170c25386ff0cea1ad433f8ec305122a4c30f80b9048200640ff86a70ed6385a0f7c577166102e633f8a050b861bfc2538ec30172078a0ebc31f04f21f9a05cc46d017106a650285c30dfe0fbc1ca820f0c96124c25181f107e619d40088ab30f8e047c43f8c9f031105860d48161134a04ac0a189cc8353078c1f786ff0cea192c0088493094628140f881c10b860fcc307806b0aee2cc40c441618266047a09fc59b20cd03fe8478436815f18fc7b7405188f2263a00cc2c70592070c02880ff015e08643c180190b4e05943ec805d0272083413b88750c12383c37a870102c20fac19f81f3018a3a4c00480030122047c12f80d910b631741af84bb146503162d38429042600ec09f80c4834700445a741398272068a037c34b080635241774051858e13740374019803201440b0406f815e087c45c806f04d603fc16382c90432070c0d485770af2096400f8165085221b48398609027e0fac01d41a9858e02bc10f815d00de09ac10c82c903863c2445a88b9008a348c4b08b8303de0d7a037c0af043e057445f806f1f8a0b1c0d482c8838b0d2c83541a9803e095400c415181b2075a037c06f038a0b1c057821f02ba22fc45e80cf008a03fc16481ef0b3a1c240a282a316fe320c23788170a2e27bc1a5868d0352054407441ef858e0b240e183f70b4e158c098885b10da013c042cb25010a3ea20e2c2c701fe0b2438081b582ca01720d5c70309261aba037c35f058e02bc10f80ff059208640e1806f1e1222d422181ab019e22f4240868f1016203c50987130caa15dc45681b5061204bc28083df02ca18220dac2c7059203fc17c82b502c106ae0e18a6b0a7e2084456406f815e087c164806f17b222f2037c35f015e087c03788b508860b1c0ae88bf0592070c02280ff043219bc240868f1016) (ReplayFast.packedGroup 6 0x40118903003a2464221892111ea07b414c80bd05e622fc11f89270af22bdc12d81eb0eb605d40cc88a9035e0a3446941af8ffe1c643fd8985035e2ba44d98320817b000401188f5003a24640f680bd124e0874472422f87fe09940d2811c843b1fd450c8903124215e457b84430ffa1c4c14c87fb130a01140ed88a903a61e4425a40bd804602f20f6c7ff0e321fd450e8a190002008c481801d1232248447a823f124e15e457b821d15ce07b4179909b1a4a091412d81990eb622a414688d3035e2ba416d85cf078624f210ec023124208fc49385790fea0004481801d008a08741798031117d0876011823f11ca07b61ff8921124e15e425d87fb130a011413288d303b622a403e846083b70724143863b0492250c77281ed011212743b8419988861fd44e7861519b21ff438987fb0e2a287469281db004e082c7b28c390f3e1c7c20c8152817b08744724023803a000405e82470046239c47588ed076e110c3b7822f11dd008e12380bd0cee008c022801d0002066448888fb08e2110c69681b987e606b40d0c819102e20743d387a10e260e4c20d4199848e00740008023017a19dc0cc83f3008a06842218d2d19ba06b623883f30cee1af436082df0ba20b8c12184fb0e861f043df87a70f4210740708d9e8343091c00e8001004602f433b819907e601140d68cdd003a06840474199968206e444d8199051a2312123c0bd0cee008c022801d00021fd43f987fd0f422724389824711ce23ac0c58379088613e4059897e848f02f401180450cee00743f989c90d7a1fd43d08b390a7217443cd824706f209a412c891284d31ff4389847108860eca12cc677003a1fcc4e48a4b15222322123c7f3139219dc59c8a4b000223f454888c4817b008c00e8001047e02f447388eb11da23bc2218b3913962c2a05ec23f0046007400081b9048e02f412c81ac817b08fc01187f3139202f459c891a817b000400e8023047e06e43f989c904be0114296824708861ff43898299039a1fcc4e487f51432011433a8ce50d7a10e415184b9017a091212fcb391225091e0dc8247035a09a484988ca848f1fcc4e48196837323ec47e8c790af2387c799822d03722312117c4dd113106a63008f0f11950666525881914262d040d44023808a00740008023097e23e41f9819916d606b648889130af223ac5a081ac8333008c00e8001033106865a081a0833312fc48888eb0cee06620d0c361113d066647c81991682137444f419987e642da011c0450002066411f802311ce23b44778443045d008e11f8199008a007400081a105e6097c69687fb0fe626144e48247004633b448d8c0b054623740e68dff017b3a3c7584023800200740cc823f03420bcc26184c504be091c0118d2d0fe627240228c0b170a0a8c69687f5143a237c45c81cd1a4a11d4684402385e6091c26284c30d7634b43f989c9008a12e401180bc848f34b43f989c9048e246c57588ca848f34b43fa824704da407435b90330af205d212fc2f311f623f463c8b8484b309645c141a1833208fc00084bb07fe06842af863b04be2bb403e826d808a09b44658f0f181509b602287f704d3110c58590931199097e25d8247038e097c31642658142251a12fc0a10a4a1102011c4431a5a1fd43fe8a190e26008c12cc28d1d61091e35d84c509861734466822321261fcc4b380f2834323ec47e845f0341091657b81d2847b1fcc4b387b701263c42117c5cd1bf5008e3cd8af707c2008a0ccc4bb003a23ac48883ff0332244c2bc81a10546236c154824709960bcc1e190110cad06862bc8abb209d06661ff801d097608bc17981990fe627241ff88eb097601140d08c0b054e2bb446441a18976174426581130341066632b8577033106863f989670342310a117c8db043b157c175828700962692011c02306da14020f4c24104a6302a0ebc8e7088623aa0dcc28d113506b60d9828d113d06a626e889a82eb011401841718cfe0a1c64840c18c6e1fc4122849f13f9007600e8171023d01b60e681d6803b01b400e810711c902de33c80b680db0304036887f11a90306036801d018221fc0ba88df0342045c1a58421112d05d602287f3139214b425d81a0822f08b42b840c18c6e0302036c1710462045c00e80010352235c03685691d6101b61f98677216e05d403686568353007454983fb046616520b8c01d020f373c30e884d039a19fc37f83ef1122001416181710a3a041c4d286a318ad05c633f86a504c105562bc904e822f1b2c00e40f18afe10946d6407f84da076202dcdcf0cfe26943518116803b0074086805b0006007408686750172094c00081f104821bfc11883f30352300a02dc01d00b6047a032c5d10675016e00e810d0cea07fc00081f1040e090433f8a93003207a41f98e12803b0074472805b046200745738a850482000403288c5119a0fcc5e8406580ca03c42dd801d15ce2a1437f8b650b961b82032c05b003a2a1403288cb119a15e4827856506862064509865713720842032c05b003a01fc00c806480ff2a4c03f8223063101fe02d801d00cb019457381ac80b7007454282410dfe016c31b85bb0b06147c5a281550d25016e02d800102e20f5c03f821d11aa2b9c66581b8843b006470841b991f62d0444d809b8e96194c04d417182aa2a4a03fc7f515ce332c46b405b8dfe))) (q (ReplayFast.packedGroup 6 0x19e40038015017a016403883f300e502f600380010b8a235a039c2f3166901c600384330015016602c811f0b8a001a02cc0070132001c33d86e7001e0164038807311a901f62bc88ee80e7001c00a83f30cf2011446d88c1156a424a007c423050e05c400789a480e3000446b8001000e1b9c33d810480b3001c33d8a928067007411181d6804719dc120808b0c02023c1db8032803b231422188c8803719640ba87f4800f006c00e800103e2043410680590036047c01180bd000d008e00d811f003607fc086802310321db41038337000e006c086802310322d6c17d80728047006c0ff810d0cea081c00381e91496000c25d80708037001c00e8001004601f400d8257051a028429e89d505e602bc22188eb113e42ac48981170afa1fec70f8985097642543a640af91f2226c63c88fd0afa081200dc0af11ca02bc573807d0046011400385bb0c6e007400088d707e6030425f847101aa196406e801b0fd90376022852708e212fc0dc40d587e61fd43f989cf1392106c1c2822a8183007446d80af80fa001c00e80c101aa196417980af04410356060802300020a1448140c18046001c29380c101aa037423884bf07e619dc0d08471097e19dc022905b0d7a23bc2e882df035a0c8432c87af0e861fd4070816e81bb0354060807d0046001c00e88eb1226037440c8a130cb2045c17980af113d037600e83f3008a159415183fb05e6101206ac07d039a19fc00386371cbd0306011867700fa0114003801d000223e425f80c118f223f453b86bd0afa206444d8a1305a20bcc32c40c1804612fc33b807d039a19fc02280070b7618dc00e80010b06147c5a2835305e619643f989c913d21af415185cb183e039203ec023000e16ec00e800100fa095c29e80c10cee011422183f311d6232485582a719ba2672060c2570a7a239c63c88fd118a022c799857d1032226c3b683d1205e0bc203ec023000e16ec31b801d000201f44728a8515ce149c46b80d50232205c40e87a10e260fcc09b84bf08e20e4c06040d5968a0c9446d80c187e627a423889ae80fb001c03e87f50046011400086790182332c48140c1804619e4003807d0fe627243fa8a1d139e0074000808b018204dc25f8da881830fcc33f80070b7618dc00e80010b06147c5a28353064a106c237847103161ac446490491169022e47c88e714ca231203ec5bb003a196410c82f304223b943c783ab027d008e003801d0002008c03e80bd06dd01f6000801d0046095c1b780070b760074011853d00fa110c47588c92156244c79982e10afa227a03ec0070b76000429e88e718f223f44628f3305c215f444d40738b761de424f849d0076053c23b8a8e80e30ffc2dd86370b062d140458177182601ca011c007004601c405e88e480e3008c0228007003a01c403e82f30cb21fec3f98985139202f429684bb0182225c7fa8ba711bd03061ff855f000e16ec31b859b018218a406e8547066a0c5c256849f08c503061ff855f000e18dc31683cb087502f631b855f07fe07343e5852101b202f401c8ca1023902f606086370d3e0a2a03ec0bd000d01c61ff808b076a037427180a913ed008e0118007003a01f447a891900e2035445f88e5124e234c84987f312ce088c3fd89850fea28740cc88a90afa22042308551054a173c3a0419987fe157c2dd86370646166c19990491c66099c24f849d0c5212b206ac8e5000e16ec31b81c90ef211bc24f849d0076053c54784ed064a20542a74071803a246447a88d321261fd450e80070b7618dc2c1851f00e222fc5d5826b11ca38cc24f849d095a179203ec0070b76007433a80d500fa0bcc32c87fb0fe626144e48da90332230c4778fcb150a0b840cd88988333007406a867500fa0bcc32c87f313921fec4c28007008a16ec0cc88cd0b9a092c1708ba71129066632c87f312ce272402282a715d631fc45c407d81aa01f447788d5000e16ec31b81c9050e0b84499889902e6196203ec01d01aa04dc33a8023000e06643f989c91b52007406a81370046001c03e819988a234b203ec01d01aa04dc0cc88cd00fa15920ccc7f312ce13142618045054e088c19d413791d6232448982231e322baa06ac6750abe001c2dd8637003a15842c1851f168a035417986590fe627241ff808b02ee304c03984bb09c604741b28ca916921924199896e80e7147c2af85bb0c6e118c181849f093a01cc256835881ab16ec2c18071871218d4045402380460004481801d000e18dc03888fd017a0bcc46b86590fe627247dc8b39054612ec1ff8e830a420f2c67481b1007102f62af83ff024e2ffa038c0010abe18dc28f803d11ad008e00089030cea239c0228007118a0a9c11186590fe627247dc8a4b133a160c25d85cb07fe022c1ab81cb0479001e00e8023041a00040f88007021a016602c83f3097e04da02cc001003a08340f88a9107e6043425f86750482094c3ee40078046043411f800303c608a40c4801d0002001c02c83f100e22bb425d8b391032156c06a4071821a19d4103825303fe07a415588190eda01c463f81e680e3076c08f40598046043411f800303c608a41ff805915da12ec38b405980b20432011c01d0002008c47a89031232248422180bd0906424c5858070817b00040118903008a1fd43f480bc80e3234c0388926817b1ff438987f51432) (q (ReplayFast.packedGroup 6 0x586005841508162b4209fc1890af6083c09ec1370ecd049638482b10ece36fc0e18237152a115c0928a1110e104ae2b4820e81f301542c9818903e204ac07c41378386093c0c7412b8002002c0f1857b041e08a40f881e703e604dc1f9812b049a04f4008877a827b0004005820707e604340f984ef081e31f42b4880b100a07fc129876d13921bda09bc001001607c40f381f315661d7409b824d03b104de00587090ece16c40288b4f099a11bc6a940f9821a08a40f181890002002c0f9813703ce01ec07c8207049a00c43e9881703b23e6c3b085f6826f1224377407b801609cc245807b03c103e607c83f30257133463b40f98002002c0f986a715661dac3e988170f8e3e6c37e81eb0642388c02f81fe81e311e4052405580aa23ec2c988fd01e203e448186f3053e235a07cc0010af22bcc48040f181e222c2076c273211203b46c940558016015400a83f3008a06140008055019f1bcc14f88e280ab000407c891f1242164c48d80cf07de01542bb8eb10256007c4dc837506922a1c37888ed0ad2232c099c6890816101a095c593019e03e449080551d6215dc1f780f1003e26e432c837506921fd454389ef0de201aa091c9ef00d50156000891f01e2328c3fa8a1313de237409188cb00aa23b43848c77028a13341a58d9504d620d2091c001123e017c05088ed19a602d2083c1451d92159a080c0b90fe903e6067859307de040407c85771d6215e42bf801f137215a4493810706ea0d244668761150e1bc408cce1511dd03e606780f1001603e2083c3ef1146169c00f89b90ad20dd41a488cd150e015437888ee82030004492800b0af203c407cc045084a195a078c57300d2039663b89b90fb221bc68040dd9f3613aa00dc00b0035033e45f859304aa037400c8ca30fea000400589ef143222f412a88b701d21ee406780e1882614a206ec0a1016a002c00088bd008a0d72067c001116e22e40b188bc817b002c55987c70eba105c29840b980161a9a05bc00b008a03c205ac4cd07fe10ea057c00111c50266000890101d223ec7b0889b052609bc46b836711cd01ce26680f880d7000400588ed107a247a031c001125a248459f88a880b7073415881228017033c000c001001604f411440018002002c5488398801f1b2c114400b8016003c00085bb00d5002e000800f1d7a002c0008669001d002e005818900c6003c02d811e80c700440f883f30cf201cc031810c80e704fc107800f000205ac59781e280c719e41f98011027e00040078703026e02e408f82811b9e04cc30d812b134a050c41a810703de24fa005c00f046204fc0318073001604f4454407380c604f4490400b80c6026409f8069001e000433c807312060cc4005409982ba22fa031c001001e1c0c35a83ef028a1bc40319019095228144df89a5038241bc2f18f23061d018e00081450e061bc41f7858d139a28140958d5680bf08e43c140598af621e40f1400f80be0164007811e80bf000404c801700b1003e00087010cfe003a02cc059016a016408f805f0c6e000438085bb01c9017e02f805902d9017e02c810d00b202640c481ff03e2079c09f820f13d6164c0f1405980be000407080010e02017c31b85bb01ca0dbc09e805900be000438086370b760394472405980021c0402f86370b76039408c80990032016446b405f8132000402f89a10cfe22b446e8001134219fc3118639003204fc44b857f069d017e05781190c3a186c00a80990032018c12b801d1e2e04fc000805f016e110c47d8b8511f902de488889f116a23e44f5891280c702bc00a8099003204fc00082dd0d0e02dc49088bf11520c7448189c10fea286450e8af700c502de04c80af002a046430d8001001a02dc05e845505f102f600082810232187c2af83af04c603444d240b7803219643fd8985027e3ac43f28675016e15b47d340b79a464012057c099003204fc09e80b7015e02f412b8443026223ec44d8dad07e239f205ec0b7027a026400c813f01ba026400c86590fea287409f800105ba1a1c02c88b111f6226c3f08f6080b319dc02c40af816e04f404c8019027e037405e8443015d037649088a901ba240a05ec13f1d62196c3f989c9097e29dc057859f01ba33b205bc099003204fc488889f12ba22d447c807387e615fc03980b6813302640e38001020204fc05e89d5185e0ed2080c00105223dc205ec099027e27540008431027e1b0c080409980021c0405e86370b76039408f80010e0202f431b85bb01ca22b40b78001017a0264070c9a10c42198a04cc09900021c0431b85bb01ca046409f816100d205c44548903124e095c0704171912e0dbc7fa88df0afa29da0b7c0010e0202f431b85bb01ca236a0b0c5bb0c6e000438083b50b06147c5a286930c4a30ba072c2e9000102f605e88ad01ca04fc034800105ba1a1c46e88971b5a1fd47b0814f943a1f8202dcdcf0c3e0004140805b035504662af80010e02046205ac0b5000104fe0008701032612340da413d8b46000209bc1610001049609e82bb0621046609285c3134a080453e41059056047a072c0bd023d03861f986c481bb110c05b40d587fe2bb2060c4bb097e0ffc21b40bd879e0002039cab30f8e1d745ae4071a17e15aa02cc3f31519001e098862704050006003816d00b201c400080070b8a0dba02cc007002a) (ReplayFast.packedGroup 6 0x23bc13789130cae4224509822709e61c8445188df119a0a8c41b407f8016000404280c9003615e432b87f513de042c000800b0af2195c3f989c90ff626143fa804500fe22f445a88af08721304018407f800203b448b88f301f615e432b87f5143a01fa07dc00b0af2195c3f989c9008a1fec4c28f9b08720c8439c87f5143a10246af40ed81f6002c2bc80ec81f715e432b87f50fe627243fd8985142600c407d88eb05521c8207dc5790cae1fd43f989c90ff6261407d408582b6041c042412b801616e424289f281f704d4018408582b6032405d801b124e03ec3fa8ca3208e15dc42d81390ac6021207dc01b081202ec06488b9122603ec4f78ff90a9a0a3c5f183f481f7006c05d80fb023715dc758824f10b6007c43e40fb8016011468740cf80023e72064c01b017603240ae811b019e03a407d40cf81920004067411b8002002c49286f301d204bc47789510256202c50986570aee0fbc4e881d10cca146c0df8a79000a046c4f0412f8662237a064c15b020e0322085c8bf041223d2020c00b0af2195c3f989c9008a1fec4c287f51a4e1ffc38c804102160aa4637838f1089010600585791f3600c402082710eb62c6484441078af2270a064c10702b602ec00d88b9124e23bc0b1878507de032424784cd0a2a04bc79b80d52039032605d810702b6249c0b187f511de22e432c801b09de10240644163817622e4477826f1c81041e09e810682b7000405d89250af200044928d291259053e0058ca30fe6272428481d304e22942083c107017604ae7588ba5208d041e05d8eb1208e1fec4c28001124a24b402289888027163400940bb8176006c2ea8d1a805b163c43c8bf306a226f4016815b0239039e000800b123e27cc243848501ce29ea05dc01b01760fe409840e38036037624786f0819303a40058951100a2724083812a818300041fb84e717e626f4514802d217e15ac2168b49096e0eac1f284471b8a182205dc0bb0036163c06e40bd88de01c643c8071137902ee00080bd003602ec48f8921019203044768c9b1016284c32b857701bb0fdc1d440c18002247c02280e30aee030406e891081c70004005891f13e611bc23986f11221032600080e9123d02ee05d831d000224b40de88a88177002c05e801b081202ec06489c30aee15fc07184ef018222641378c9b100e20144e4812b020e2262095c7ab0889041e022853881c7011444f80dd8122172c68d40c18e12004e37880c11b3a004c0e08c4b169225d44de40c98002136c05dc0e90002032405e832711e6195c3fa8a191c4a195c3f989c90fea287403f80450175032605e80c9000203a419340c981d2195c3fa82dd029d0306384858d0de20fbc6ab8d9c817b13744498107116e1eec6d640b780161f12034c00b18b501566558d2c8063002c06e401b80aa006c0f38031003201a410d80c880d300c400c801b0432313408f40318002002c00d81f303e20154106848103ce0cb400d80790002002c00d81e700aa07c401881f3041a12040c48069045200443dc80bd1016102c6f840698002002c0f9820d090204c454883f10482068a018c00b031201a40f18031002a1bd41f98011013209dc55987c7193e083c09b81b48133000407140318002002c03481e303e6083424081e7031208a40868031041e169c0e1809902ca04dc00f87d9049e21d43048c191c1e3a4c1ef85f5025e16442804099800207cc0c481e7041a01a40f18229021a00c4246820e8063002c2bd8fc300f600c4105874f1a7d01a6034852f023d01a60f38001001607cc1068481031200443dc880b0ab61d8429882cd001612040ee8411169d010e41588da8037015400d82f3008622c449d80688087006c02a82f30032010c031c48d00d1010e000815d117a22d445f84810886008412a86550fea041c3eb40219522006200dc0010016015400d88f9116223ec48080210086240c00a800708e603a40ca88fc80870004005890111f2011402188fd0af2195c3fa87f313de27244b3854d06de14dc27581110872231441588e680870004005890111f216341d484dd15220d441ff889b003a0304239857f036d008600d80991161006e000800b00aa006c48f8f59122234b433387f48037000400580550256006c010844303ae245c1378043123200540038479122615e484440438002110c48b81d7008a02dc44f828d003a058420340218016015400d86590fea27bc09580210086058a010c00b00aa006c32c87f513de04ac010804381d23d3a010c055025613740b5401b80aa04ac031801b0886244c010833106dd0086000800b0af2110c48b82570cae02dc3fa87fb0fe6227c4f789851392259c2468ac11f36007471184ea8037002c022801b002a0d74000800b07e601144a489248037000400582dd008a19643fa87f30ffa27bc4e4871302c62b0400d857912263f8c4938ff9016634bc02180210a01058e000800b0cb21fd402289250af200c2031c0550256018c22184dd016e227a031c58d00aa011403180150baa1bd41f980b90fea2704696889f026e39b2031c4dd00aa04ac0b5806301d202dc0b1416b8002002c32c87f5008a0c9c0184163805e227a095c00102ba22f445a88bf01d200ba083c00120aa22f207cc709020d015607c801900aa079c0b1821b0255058e07c82190f0503e602a838b01f1)))) (q (q (ReplayFast.packedGroup 6 0x142016c8b101f623e447e88e700e2226c13781170afa1fcc0ca89c909e22ce2013c04300260b7401389271206038c48c88bf1152095c696857d036a1fec38a82e703d61d646cc40278086009c489889f0afa195c3fd898500d5009e0098043004e110c32c87fb130a00b407689df010900b60098043004e110c32c87fb130a01e401688b913be224a016c2dd00ba1fd44f78481172a09ac22182dd03ee00b402d407988861964029c7fb130a225c4ef88de804f23f4013889a8087004c0218119021a08340f88481001200440018a4f06f6047a004c1f1041a04640f1811f0012000c5868091101a20142ac87c9139202ec0d88b3906ee12ec262832107fe0c0c231879901a205b401d838d06f9010e00980431206038c48c818b117e095c696818511ca1fd43f988f513de212c4b3819b0f021df441588d3055e07e2021c0130086014c48988b511f2039c47580790cb206143fd87f314261224245898513921c8403f825e80f323ac07388f9051a04cc46440538026010c02986590ff61fcc4c289c900e20144076810b036206bc09440518cb21ff438987f313921fd44f78481016604dc02881a1115d01463fa89ef09021fcc4e487fd0e2604dc0598a1500a23f2a038c8b101f6056447340538886075c14688b108fa03ea021c01300e20d9c0e1800f0b3601e40298043056621b205ec52b00ff0dc42ae40538386166c021824f10da05940c1805303de0fac0624079888619643fd87f3130a272403c80ed03622ce4262812880f31ff438987f313921fec4c2844305ba120405981371056017409488b880bb1fd44f7848108861fcc4e487fd0e2604dc059805d0aca0146028872880e3236c00988ad11ae058c057836f1a5a02cc3fa81ed13de130c16d854d0742074a028c7f50fe627bc4e4854d00a101b60e683f70c7a15643e5852107960542035c91313be227a02ec54d119a01461d0806b03a500b63f989c908e607844f440278afa05cc32b401b8ff6261406740138426003e013805d0716004c120800f004d004e02e80130716009a009c02d00ba079c009801b0232043410381ff04a607d400881351ba60fc44f781dc8037017408f802700da006a009c02700361c24009402d80ba04340f3811900a207fc066805d005a078c09f802680a3009c02e802d0312078c2bd820f0aee079c08c811f00e2081c126805080e30734092406d87ee01b2016c05d023206240f38071005a081a038c05d021a006c02e802703121c240098119171a1f4c061402780ba009c00a820d023211cc0f3807900b309345df402780ba009c08c824d040e079c028c0111762374a016c0110355009e02e81e70312046400d80510aee009c0f1811f005a083c02c85231e4e26f41a8807117523f74853846f015609ac5df402d80ba006c0c48051004e078c2bb81c3005901ae66681cf159e130c16d402d818200b2013c10d041a079c08c84090aa6192c00880030122009c405880d100a156c3e489c9133206c4194402782323fe42a6802703d61e540358819102e2d6c3ef89990aba0ef41a2406b836201ac59c405180ba062403f81e300ba062408c8be900ba062408c801b017a2d9a005c00b035100d600580508003000401a408f8016023a01fc001007d080600084b083e7000423541ef80020b920bdc00b02f501d600080748207000408141ed80160ada059c00b01650786005866083bb002c11d41db80161b620ecc001054106f600587c28373002c3dc41b7801627ca0bcc00b02f106d600582ce8223002c088418d801606320d8c00b0a6d06be0058438835b00044b241ab8016379a0d1c0011881068600584fe83370004412419980162ada0cac00b2111064e00089e4831f000419e418b80023cc20c2c00b20ad036e00080da82ef002c3d14175801631ba0b8c00104b905be0058ac082db0004555416b80022bea0b1c0011fe1056e0008fe282af000419340cb8016032a09ec00b179904e600583c6826f002c697413580161cca097c00b0c2d048e0008c688243002c227411b8002234208cc00103e5042e00088f2820f000445e40fb80022402076c0011249039e000891681c7000449640c98002247a05dc00b0b5d021600088a680ff0004086820d03ce07cc0088bf91ff215340f5815680d71314190405d8002002c02e88b7123e03a403588ed1f5a2ec44a8406b80d6017419888dc80d70004005805d123e02147d688ed00fe13bc49080bb123622dc0228ced01d201ac406880510221f244e487190b5e2ce405b83bf0996112c55940858002021403f805d123e248405d8ced01d2032409e8eb08193002c6518fd713e61fd42248ea2810b038c03fc00100ba247c0428fad017622dc488892100fe3ac40918001001623b4488891f102e0a344658601054e13d2042c05d0176244400d811b00ba02ec03fc0010016247c4908ced01d23f5c26280e680bb000400580bb0036032403f801502ba0214492891308e61ee4074880b0f861d841a385dd0842233408c86f5026e0172042c00100fe15e432b87f5171a021447980010af2195c3fd898511c601d446885ad02410216000807f0af2195c3fa8b8d0662238a03fc0010016032405d808500fe249448988b9124e23bc13780ed1d6203ec40b828d119a407427a8a4a81f7000449289ef096503b6000800b124a) (q (ReplayFast.packedGroup 6 0x522035c3b9000101964e2800080c7237446f8b1b11c9014e23781b88087275400040278746195a010c1d500010066240820c801b01ac40b400998ca2e7423c88f88003000401080010032002403a800d0ae6047a006c00900020cac00c40098452000400c8009001a04640f3810d004e081c12680530149009e0008019043203e2006c001043200242b980f900310026004810d03ce04641148001003200340828064801b083408681190452086400681f1090200440018a4f023e0a8c053400d9a0e086408e81050436083c513811e801300041798019105622b4000801900c60bca000c02700120114000809904ed0026000801502ba0024006838b023209341b1820c801b000400686f3053e02bc000800d0de60a7c0048fe709ae05746a9846f177d003e23988f8801b000400a800f001a039c109801381f60fcc0808d2c801b002400080150026003447381d719810036000815d002a09bc83e836311f1002600086f5053e047c0008009001a003c05886190c4200541f780431dda26c40a18200801b002400080b10c32188437a8015001e01bc00680fb01ce03b41f9847108861b140bb8085064a166c0e1824f0a8e29e42de80c480df02b4058400d80021bd414f8009002a0dbc66088d68013003c000887301610006007800900020904114800d076901661628c2c800300240008589162e003a027cc9517290036027858300dd000600680010232079c086805900cb081c126805383c6046400880031ba6203440287c9139202ec59c84490d2100b63fa87f313de1f7c4e48af90176112459c40058a76328a000c009001e001402c8053001a05fc1f784d902760f0404f8dcb0a2a00040818166800b016400280e3117e23d40068009001e05fc481847919a60614405876102c2063a002c059001a0024007817f000a041c45c88af116211e41f9802d112615f408b8195036e1fd43f982710f42272417a82df00b7053c19083910e86032a016c00500b222e40068009001e05fc45883f3020e15a48198bd4800b0024007817f0b320164029800d005a016c07688fd11de228c23c83f319a61c9440288cd0f1607340508a5d000a0b0c2018d51042e2bb41a481a7033e12ec1128121146a031c040405b801e00240068059005a0194042805b0afa100c57684bb01b501960078009001a0164016817f00ca0fcc0388ca30afa22646698689100a22544e4840315da12ec2cf407188f21fd43fd89ef130a2ed44ef889880cb239c44d826f0afa065423d814e805b05fc2b4802d01da23f4477901d119a11e413781f5031a2dfc3b6810900c900b601680fb03460fcc2b28135103100b603883f3005a334c09a880a805b0fcc461807b026a04bc01a88190d4200b43c0407188fa239a02cc009001e014c2cc870900861e0c02c8ec705fa38fa02cc70918ee051441a834a80a7047c47280af001201c4237800d115a016446f8053194615f4072889680a71fd402989ef16421d9a038c8ad11ca003c0048043001a0166007817f015e237c46b88d51fce11e41f981950d1215f44608569112d010e1f787091926144c0a1834b146a06ec0ef400d801201cc021811900b20934103810d03ce00342ac800909de13341ff80110006374c035880d0f0a205c3e480b7159e01c405d406b93de1f7c5ce80bb08de0af2021c0430012003c03589271206014447a8009001e13341ff80790fea195c08b857711520fbc0a089b9003e28d41a683e9007606fc0a586091cba069c0e2407981c622fc47a89ef176a2874071818f081e380a035c079020e22e400685590012003c26683ff00b222bc7e2807f1946045c2bb889307de03540a089b9003e06748198a35069a0d241f48c1300d6028c01d830304d6052c06b83dd000901fe45784ef0ff61fcc4c289c918162b3c15480a880f30164004807911de03b426680d505b2233203cc05900f205ac00484cd01aa068c4b9811a80f3003c004800d00b201e4651857d016609bc1f783ff099a156406a85cd00d60a9c03f889481670fbc1ff84cd0ab2226403fc9b9033a0d341a48c1301b20c0a03cc0090086016403c84ef0fea1fcc4f789c900fe07dc0788b950a56159459c8115055901fe3ff87190fe627243fd8985032e01fc13780b70153265c265407f8fe627240cb87f513de05bc3fd8985017a3f2a03cc8e718f209bc26683ef00d60a9c05288c480d701ac5bf400d91ca003408f4071877e132a035c98308de4292006c059001a014c02e400d8012003c1ff84cd001a1484177405d91aa237c08b8896801b0fbc0068eed028212b202cc00f0012014638484cd1aa6014424a8a3480a31c242668d5303be070406f4043801205fc00740098012011408c81e7041a010c239805900120114082824080870024007824104520ffc1da80a909c63c42016c11109720b6c2638ace80130024013c53d001d002600980270232079c086820d03e2047c2408009040e093416c8bb503fe0044001880d039a293c0488bad0f920a8c2ac84bb01760ffc1bb82610246118a013c013004e00b40718919031622fc12b818511e900b60138043002600b40288913116a039c475889f04de045c2be81950fea1fec3f9848b13de26144e4872f1ea901460098043004e00b422186590ff6261402880ed010a15f40b5855680b7068c0b840518886) (ReplayFast.packedGroup 6 0x5c018803700020234320801f002e00c449c800b07de00140e4858d00fe36040198d9d13a6182430780e916921444282806501a62ea4151812c8067000404681c9017e39cc2b58e610c460eb2018c00b0053001400082330392288467e80a100b2061a013ceb108f2064c23d8063029e23f2011c01f002e001402280270052008c49c86590fea00c418e8903124227bc50c80e9081a02e2018c0170b263ac43aa8e8a80530014013800b003e005c01189390052248418e88a9090623d448188d30fea1fec50c89ef130a04f42c984cd124e13441a182c10dfa10fc1e281eb0126281c41d4029802e00140138593005100ae07481b6805324e475890470fea28644f781b91d1603a4070900c80470294005401d80560002005c01f002e002c490831d1152120c47a82210fea1fec3fe89ef0e2a1c4c0198919025606b448182570336065409e82d50e3a1e740a9400b803e007401480410b26003c00b89391d62411c0de81950fea1fec3f989851392022c011800b042a025426481d7122609c40184041805201bc00b80379272411c3fa89ef00670004046864100a6306a014c001000a00a4019802b8b1a00ac01b4033801e00041198017000a07240228cfd054603a452781bd0b9a028a014c001046600140e48696803b005c00f8005004e00a411f89391d62007401980e9005e06ca00ec939208e1fd43f98967139201140eb801d054e0bdc0ba81390082110c4888913180e044c27540419d62411c3fa89ef11f623e409585a4806f011c162809c806719543fa87f313921fec4c289ef008a239c47d806311f223f40d7812b00be00c2014c001047e2752013c0010ab2190404683f91ce610b424d8497065e0a0a00fc01f004e025c064401f8002009c07380e3003e005c429802901f602a40d184430321009e0568001003e005c02288530052009c4908903013e32ac03040278002005c4298169006601ac00584dd004d002e4768911097e002a013c05d004d00ce000801710a605a401b821503ae00cc221891109ba010202ec1d70066110c020401f803e032402e80978002038c00b8855013626e40d180ed0686055203ec1a3023604e4079405d8002039c071801710a603ec01480a9034634b43f989c91e9a13740b5401f800200140e4805d0ea21564124801f0b4e0fbc70e837501be2a8c26681fa80bf16940bd405d8002005c429802900ba24840d6809f012e018202ec0010052005c429816900be017403584dd004f009c0dc880b142603d403e88ec80d7000400b885309ba01aa02ec23f00ba01aa02fc0010052005c4298169008a00dc02e86550fea1fcc4f7896701d206e45868b03128a23aa02ec1d7088608fc01989110083010448940378002005c429816911ce23ec46282230082137447e4029802e0a32013cf590af2056a00bc001000a20ac00b4005800a017c01b800107a2001402f80370002009c014805d1412137402f8029002a001405480e9028e029e4058a13008a00d42704027804e00a2035c8fd0af223ea02fc00500be01ac1aa40978fea02064f781b880d700044d4802880c702044734029800a00a410f800500520d5402fc097000100a60008063038e017c002821919fa069416b8c33080602844fb802880c7018c02fc05f00d6029a056c0010a8226e2054c10b0446046a053c21f0009027e0af88f480d7017c035809e8147228c11688ee813f00dc0024081845a226a035c00110aa01aa038c10b045a0212035c04300be0a32033c0670001017e0578001002e017c472800100d6237c04082ed00e2225c0b98654810301ac46f82dd11ba15e40408b0a80d701ac1b7409587e6011422184bf08e2295432c40838002147c20189c701fd02063fa8a1913de03a40dc8c3f01de23741cd802c801f11e4007402980020fec510802901063d5a03dc0010a3e0f8a032c3ef0b1a1c14022807f0c12172c032846f00f501fe000808d07de16346c081cb0c82381c6ce806480f706dc527831c800b164c002406f87ee04c2031c001038e00ac2724005800a02ba02ec00104921bcc1f785a71372007c4e88375062a38740e886650ec5009e04a8000800b0014013800111be0f442be8896807f3a2400040058002018c01380050b320f4401f817f07de1bcc00a84d720fe278c1d380fd040100fe0138001000a005401f836f00b9018e00080050656005a02ec21511ad009e013907711b9013e4f78c3f005b00842324005815e239446f806300de00b400288d500fe05a4027400580f6018c002859b12e100b646f800100c601bc01688d500fe0534644859b08ed00b600080630dd201ec002c00500de3fd402e8897005a15f42db814e80ff0014037804511ae017444b847907e61fcc509857d032a272413882f505be053c15f874508a501ee03788d4800b239446f800500f634a2027c0011406225a002c8df000a018c694857d000202d41e5847f112d001647288df009e001403dc57d112e00045018062800b01bc46f8005009f237c03d806300fe15f4000836f02c6225c4ed804e80ff0004031807b19461fd44f781790b62049c1fd8a2116b22ff203dc8e500f6237a002ca85000901ee03181fd1a5101e607180e70b9a0812037c06f11c901ce2be88cc80df018c03780718002237c2be82ed112d01be031800119461fec4c288df05da))) (q (q (ReplayFast.packedGroup 5 0x201fc251000100ee05f8000806f2a9c000403385a20002018c751000100be11a800080571d7c0004029809a0002011c1e5000100860e48000803b09ec000401b8c7e0002007c64100010026000800b002a001400381c902fa003c00b8075003e24e40db85b1000200140e48007001600540be81f308020a7c00b8b2506e5001e002800b08660024073800b000a01d400b80a90192005400d800701d9006e2bc86570fea286400d80fb07e6110c0cc401b8002005c00281c90c8202340338d5b14ae0212004c009000e002a004c00b01d2005c0028075002a0024000808d0c82005c00281c900ce306c49c846f0379002607480a70011002e2c98001003a038c00281c90016007c0428017021603b42be801b022d007e0008249029a13dc01f401d8002002c00b8005008a0f44109801f07de008c00e8021115223d4481892707e6381408b401d800200742cc83d10c7e072428f807b010e3bb4730803b011201240558ea90052015c1658e870c4601da014c0011cc22b82010c0010042008c00583d10426164c01283f3005201a440b40298002002c1e88005003a008401580170052008c1098025165a24e40228139005e2f9c402402f808a0b7c0d0402b80e62252014cb2d054e40742be8894804b226c2be88fc8043000400b800b07a2001400e89390cae1fcc4b380230426164c01088e7118a23f41538ca48043195c3f989c90fea27bc00b804500420b7c01281390341009632b87f513de04f43f989c9008a0b7c67a83f308f21e8480e82f500b5008601087f513de33d46ca83f308f2273c3f989c9142623bc01981db05ea009426483210eea09d2011c01f099a0ffc58f401f8002002c1e88017000a007449c8213008a007c011891900aa240a011c0010046002c1e882130052226c2be859311f900a60008023000a005c005801f07a2007449c8029005e227c2be8593122500a600083d1012a14f4013c89f0afa244a011c0010016084c0028017003e003c1e8801d1272011432b81b70fea1fcc4f789c90116085404a81d7011e0b7c26381a0803f00040e4801f0c4e148440a80d910d1007e00085590b3218fc77683e31cc2012c01d401d800218fc0938eed01ed002e00580c9003e038c00e801700e202146d687f30216259c0148eb50235007600580170192007c03880851b5a1fcc4b389c901c6042c02280e7035e01f4000800b002e032400f8071010a36b43fd898502ae0014022801d01da01e4117400b803e005c01180311272002c013831d120611e401540278b26005c49c802701d206f2019c02111ce23bc23283f305ea076c07584c9083e0604190400b803e) (ReplayFast.packedGroup 4 0xb742378487090a00140278816800b2ce425d8004802f000400b820703c60624086801b003e083a00dc00f0002006c0098021002e078c0868229006215a40f88253001a043c40b8564801b000400781e3099a0ffc2ac8011000600342b2401b8002005c1038189021a006c000820f03c6007e02181ff00062de200dc001001e08340098021002e0434114828d04a6019c0f884810022000c52740178002005c009801b021a000400781e3003e062200bc00f0002005c0c4810d041a11cc25f8001001e0434114800317f5005e000800f03c6062408680170026006c00fccc3041d006e00e87090e35005e000800f021a0834009801703e2120400d8081102d006e2ac801d0002008460681e2802f000410682dd031204340f18017041e15ec6598b5b0002003c0c4880b1ff206e40ec84870059005e00980210052125c01d40138002047a007c0010231002e01783d28013006c010855907fe002429083cb01b201dc019803f0046099a002c0050a4200e2004c5590079001e1518036800b003c010855907f218b2000c005001610cc00480e7002e00140108007003e002c03a8939002a011400080128013002c0028433000a002c00386830012160c0414009800a001c00580210002005c03a801f127200540228009004a0154013400182fa)) (q (ReplayFast.packedGroup 3 0x9dc01a800e800b003c0008003002a004410681e308e62e74405855b031200147b1820e800b0014009802100cd001e00080990005001600183310025000e000800f000a000c0f88229002200d2001c00f0002005c0868005002208a4001809102fe0832002c00f0002005c0868229000a004c0088003000e00240f88253149e003400c40078002043400b80050026000c03681e910322d6c00340058002001400b810d0452004c00e85590022000c00d80510419006e000800f004207c42408abf149d001600080dd000a0832003c2fb12e10016000800f002e043411481e3002615640088003000a001c5274005801e) (ReplayFast.packedGroup 1 0x5930002000c1c5800f0002000c00a8011000a07c40038277006900160008003000a0fdc08f800b005500160008003002200140f88015000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2452270 : (runProg 6 (evenMask 217) (s2452270,get4 s2452270 0) p2452270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h58 h64 h76 h100 h107 h120 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u107 (R u100 (R u76 Z2258 76) 100) 107)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2452270 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1348 u19 19) u25 25),(R u121 (R u107 Z2104 107) 121),(R u120 Z2903 120)⟩,⟨⟨(R u76 Z448 76),Z4002,(R u76 Z448 76),(R u76 Z448 76)⟩,Z1511,Z2341,(R u121 Z3143 121)⟩,⟨⟨(R u70 Z677 70),Z4121,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1626,(R Z2461 u64 64),(R u120 Z3305 120)⟩,⟨Z983,Z1883,(R (R Z2673 u36 36) u56 56),Z3613⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3898,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1380,(R Z2143 u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u107 (R u76 Z510 76) 107),Z4041,(R u107 (R u76 Z510 76) 107),(R u107 (R u76 Z510 76) 107)⟩,Z1533,Z2366,Z3201⟩,⟨⟨(R u71 Z723 71),Z4152,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1685 65),(R u121 Z2522 121),Z3372⟩,⟨(R u71 Z1144 71),(R u70 Z1940 70),(R u100 Z2689 100),Z3703⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3941,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,(R u76 Z1411 76),(R (R u107 Z2222 107) u123 123),(R u121 Z2982 121)⟩,⟨⟨(R (R u76 Z577 76) u108 108),(R Z4063 u29 29),(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,Z1570,Z2386,(R Z3234 u64 64)⟩,⟨(R u76 Z778 76),Z1744,Z2585,Z3427⟩,⟨(R u120 Z1204 120),(R u7 Z1974 7),(R u120 Z2793 120),Z3760⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3982,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1476 u85 85),Z2318,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u6 Z638 6),(R Z4087 u29 29),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1590,(R u107 Z2420 107),(R Z3262 u123 123)⟩,⟨(R Z945 u81 81),(R u100 Z1832 100),Z2626,Z3566⟩,⟨(R (R Z1295 u18 18) u58 58),(R (R Z2034 u36 36) u56 56),Z2850,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1360,Z2117,(R u120 Z2908 120)⟩,⟨⟨(R u76 Z459 76),Z4010,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1516,Z2346,Z3178⟩,⟨⟨(R u7 Z694 7),Z4134,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1634,Z2469,(R u120 Z3310 120)⟩,⟨Z1000,(R (R Z1903 u69 69) u117 117),Z2677,Z3619⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3908,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1388,(R Z2165 u108 108),(R u121 Z2943 121)⟩,⟨⟨(R u107 Z519 107),Z4047,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1544,Z2371,Z3205⟩,⟨⟨(R u71 Z730 71),Z4165,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R (R Z1715 u2 2) u33 33) u36 36),(R (R Z2562 u49 49) u58 58),Z3378⟩,⟨(R u71 Z1156 71),(R u70 Z1947 70),(R u100 Z2693 100),Z3713⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3950,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u76 Z1415 76),Z2278,(R u57 Z3003 57)⟩,⟨⟨Z584,Z4069,Z584,Z584⟩,Z1575,Z2398,Z3239⟩,⟨Z882,(R u107 (R u100 Z1774 100) 107),Z2589,Z3469⟩,⟨(R u121 Z1249 121),(R u71 Z1988 71),(R Z2804 u117 117),Z3776⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3986,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1480 u85 85),Z2326,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u6 Z648 6),Z4093,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1610 u64 64),(R u107 Z2425 107),Z3293⟩,⟨Z951,(R u100 Z1841 100),Z2636,Z3572⟩,⟨Z1312,(R u100 Z2048 100),(R u120 Z2888 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3879,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1371 u123 123),Z2126,(R u57 Z2919 57)⟩,⟨⟨Z472,Z4014,Z472,Z472⟩,Z1520,Z2357,(R Z3183 u58 58)⟩,⟨⟨(R u7 Z703 7),Z4140,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1638,Z2477,Z3331⟩,⟨(R u70 Z1095 70),(R u6 Z1915 6),(R u100 Z2681 100),Z3642⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3918,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1403,(R Z2169 u108 108),(R u121 Z2974 121)⟩,⟨⟨(R u76 Z558 76),Z4052,(R u76 Z558 76),(R u76 Z558 76)⟩,Z1561,Z2377,Z3209⟩,⟨Z749,(R u100 Z1722 100),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3385⟩,⟨(R (R (R Z1187 u22 22) u23 23) u56 56),Z1952,Z2753,Z3737⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3962,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1419,Z2300,Z3052⟩,⟨⟨Z616,Z4075,Z616,Z616⟩,Z1581,Z2411,Z3247⟩,⟨(R Z892 u81 81),(R u107 (R u100 Z1780 100) 107),Z2593,Z3510⟩,⟨(R u121 Z1261 121),(R u71 Z1997 71),(R u53 Z2820 53),Z3784⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3990,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1497,Z2330,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u70 Z661 70),Z4099,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1614,Z2436,Z3297⟩,⟨(R (R Z975 u18 18) u19 19),(R (R u100 Z1849 100) u108 108),(R Z2644 u123 123),Z3579⟩,⟨Z1319,Z2064,(R u120 Z2892 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1375,Z2135,(R u121 Z2931 121)⟩,⟨⟨(R u76 Z503 76),Z4035,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1526,Z2361,Z3192⟩,⟨⟨(R u71 Z714 71),Z4146,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u65 Z1676 65),Z2485,Z3339⟩,⟨(R u70 Z1102 70),(R u6 Z1924 6),(R u120 (R u100 Z2685 100) 120),Z3663⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3928,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u76 Z1407 76),(R (R u107 Z2218 107) u108 108),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z570 76),Z4057,(R u76 Z570 76),(R u76 Z570 76)⟩,Z1565,Z2381,Z3229⟩,⟨(R u76 Z771 76),(R u100 Z1730 100),Z2577,Z3413⟩,⟨(R u120 Z1196 120),(R u7 Z1967 7),Z2770,Z3756⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3974,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1457,Z2305,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z625,(R Z4081 u29 29),Z625,Z625⟩,Z1585,(R u107 Z2415 107),Z3257⟩,⟨Z929,(R u107 Z1789 107),(R (R Z2618 u19 19) u49 49),Z3546⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u71 Z2003 71),(R u120 Z2839 120),Z3792⟩⟩,⟨⟨⟨Z421,Z3998,Z421,Z421⟩,(R (R Z1506 u22 22) u29 29),Z2335,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u70 Z670 70),Z4115,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1622,(R Z2456 u64 64),(R u120 Z3301 120)⟩,⟨Z979,(R u53 Z1860 53),Z2649,Z3602⟩,⟨(R (R Z1344 u19 19) u25 25),(R u121 Z2096 121),(R u120 Z2898 120),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1349,(R u121 (R u107 Z2106 107) 121),(R u120 Z2904 120)⟩,⟨⟨(R u76 Z450 76),Z4003,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1512,Z2342,(R u121 Z3144 121)⟩,⟨⟨(R u70 Z679 70),Z4122,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1627,Z2463,Z3306⟩,⟨Z986,Z1889,(R u120 Z2674 120),Z3614⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3901,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1382,Z2160,(R u121 Z2940 121)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,Z1534,Z2367,Z3202⟩,⟨⟨(R u71 Z726 71),Z4155,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1687,(R u121 Z2528 121),Z3373⟩,⟨(R u71 Z1146 71),(R u70 Z1941 70),(R u120 (R u100 Z2690 100) 120),Z3707⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3942,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1412,Z2235,Z2998⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z4064,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,Z1571,Z2390,(R Z3235 u64 64)⟩,⟨Z781,Z1746,Z2586,Z3443⟩,⟨(R u120 Z1207 120),(R u7 Z1976 7),(R u120 Z2794 120),Z3762⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3983,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1477,Z2323,(R Z3100 u123 123)⟩,⟨⟨(R u6 Z641 6),(R Z4088 u29 29),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1593,(R u107 Z2421 107),(R Z3263 u123 123)⟩,⟨(R Z947 u81 81),(R u100 Z1835 100),Z2630,Z3568⟩,⟨Z1306,(R u100 Z2042 100),(R Z2858 u117 117),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3876,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1362,Z2121,(R u120 Z2909 120)⟩,⟨⟨(R u76 Z460 76),Z4011,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1517,Z2348,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4137,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1635,Z2470,Z3313⟩,⟨Z1001,(R (R Z1904 u69 69) u117 117),(R u120 Z2678 120),Z3620⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3910,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1390,(R Z2166 u108 108),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z554 76),Z4048,(R u76 Z554 76),(R u76 Z554 76)⟩,Z1553,Z2372,Z3206⟩,⟨⟨(R u71 Z732 71),Z4166,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R (R Z1716 u2 2) u33 33) u36 36),(R (R (R Z2563 u18 18) u49 49) u58 58),Z3380⟩,⟨(R Z1158 u85 85),(R u70 Z1949 70),(R u53 Z2703 53),Z3725⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3952 u29 29),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1416,Z2287,(R u57 Z3010 57)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4070,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1576,(R Z2404 u43 43),Z3240⟩,⟨Z884,(R u100 Z1775 100),Z2590,Z3470⟩,⟨(R u121 Z1252 121),(R u71 Z1991 71),Z2806,Z3778⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3987 u29 29),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1481,Z2327,(R Z3104 u108 108)⟩,⟨⟨(R u6 Z650 6),Z4094,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1611 u64 64),(R u107 Z2427 107),Z3294⟩,⟨(R (R Z972 u18 18) u19 19),(R (R u100 Z1846 100) u108 108),Z2639,Z3574⟩,⟨Z1316,(R u120 (R u100 Z2049 100) 120),(R u120 Z2889 120),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3880,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1372 u123 123),Z2128,(R u57 Z2921 57)⟩,⟨⟨Z474,Z4032,Z474,Z474⟩,Z1522,Z2358,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4141,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1639,(R Z2482 u108 108),Z3333⟩,⟨(R u70 Z1097 70),(R u6 Z1918 6),Z2682,Z3645⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3922,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u76 Z1404 76),(R u107 Z2211 107),(R u121 Z2975 121)⟩,⟨⟨(R u76 Z559 76),Z4054,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1562,Z2378,Z3210⟩,⟨Z755,Z1724,Z2568,Z3386⟩,⟨Z1191,Z1958,(R u53 Z2758 53),Z3739⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3964,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u76 Z1420 76),Z2301,Z3072⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,Z1582,Z2412,Z3251⟩,⟨(R Z894 u81 81),(R u107 Z1783 107),Z2594,Z3512⟩,⟨(R Z1263 u81 81),(R u71 Z1999 71),Z2823,Z3786⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3993,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1500,Z2332,(R u57 Z3111 57)⟩,⟨⟨(R u70 Z664 70),Z4100,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1617,Z2439,(R u120 Z3298 120)⟩,⟨(R Z976 u19 19),(R (R u100 Z1850 100) u108 108),(R Z2645 u123 123),Z3598⟩,⟨Z1320,(R u57 Z2070 57),(R u120 Z2893 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3884,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1376,(R Z2138 u58 58),(R u121 Z2932 121)⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z4037,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,Z1528,Z2362,Z3196⟩,⟨⟨(R u71 Z717 71),Z4147,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1679 65),(R Z2486 u108 108),Z3341⟩,⟨(R u70 Z1103 70),(R u6 Z1925 6),(R u120 Z2686 120),Z3689⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3934,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1408,(R (R (R u107 Z2219 107) u108 108) u123 123),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z574 76),Z4060,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1566,Z2382,Z3231⟩,⟨(R u76 Z772 76),(R u100 Z1731 100),Z2581,Z3415⟩,⟨(R u120 Z1198 120),(R u7 Z1968 7),(R u120 Z2790 120),Z3757⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3976,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1460,Z2306,(R Z3076 u58 58)⟩,⟨⟨(R Z627 u69 69),(R Z4082 u29 29),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1586,Z2416,(R Z3258 u123 123)⟩,⟨Z931,(R u100 Z1826 100),(R Z2619 u19 19),Z3550⟩,⟨(R (R Z1292 u25 25) u58 58),(R u71 Z2004 71),(R u120 Z2840 120),Z3795⟩⟩,⟨⟨⟨Z440,Z3999,Z440,Z440⟩,Z1508,Z2337,(R u121 Z3132 121)⟩,⟨⟨(R u70 Z673 70),Z4116,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1623,(R Z2458 u64 64),Z3302⟩,⟨Z980,(R u53 Z1866 53),Z2651,Z3603⟩,⟨(R Z1345 u25 25),(R u121 Z2098 121),(R u120 Z2899 120),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1356,(R u121 Z2107 121),(R u120 Z2906 120)⟩,⟨⟨(R u76 Z451 76),Z4004,(R u76 Z451 76),(R u76 Z451 76)⟩,Z1513,Z2343,(R u121 Z3150 121)⟩,⟨⟨Z682,Z4132,Z682,Z682⟩,Z1628,Z2464,(R u120 Z3307 120)⟩,⟨Z987,(R (R Z1901 u69 69) u117 117),Z2675,Z3615⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3902,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1384,Z2161,(R u121 Z2941 121)⟩,⟨⟨(R u107 Z513 107),Z4045,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1540,Z2368,Z3203⟩,⟨⟨(R u71 Z727 71),Z4156,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1693,(R (R Z2537 u81 81) u117 117),Z3375⟩,⟨(R u71 Z1153 71),(R u70 Z1944 70),(R u120 Z2691 120),Z3708⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3946,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u76 Z1413 76),(R (R (R Z2245 u12 12) u36 36) u43 43),(R u57 Z3000 57)⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z4066,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,Z1572,Z2392,(R Z3236 u64 64)⟩,⟨(R u76 Z784 76),(R (R (R (R Z1768 u3 3) u33 33) u36 36) u43 43),Z2587,Z3446⟩,⟨Z1210,(R u7 Z1977 7),Z2796,Z3763⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3984,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1478 u85 85),Z2324,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u6 Z644 6),(R Z4089 u29 29),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1601,Z2422,Z3291⟩,⟨(R Z948 u81 81),(R u100 Z1837 100),Z2632,Z3569⟩,⟨Z1307,(R u120 (R u100 Z2043 100) 120),(R u120 Z2886 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3877,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1365,Z2122,(R u120 Z2910 120)⟩,⟨⟨(R u76 Z463 76),Z4012,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1518,Z2351,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4138,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1636,Z2471,Z3320⟩,⟨Z1002,Z1905,(R u120 (R u100 Z2679 100) 120),Z3632⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3912 u29 29),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1393,(R Z2167 u108 108),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u76 Z555 76),(R Z4049 u29 29),(R u76 Z555 76),(R u76 Z555 76)⟩,(R (R Z1555 u23 23) u29 29),Z2374,Z3207⟩,⟨⟨Z735,Z4167,Z735,Z735⟩,(R u100 Z1720 100),(R (R Z2564 u18 18) u49 49),Z3382⟩,⟨Z1163,(R u70 Z1950 70),(R u53 (R u21 Z2704 21) 53),Z3733⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3954,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u76 Z1417 76),Z2297,(R u57 Z3012 57)⟩,⟨⟨Z609,Z4071,Z609,Z609⟩,Z1578,(R u107 Z2409 107),Z3245⟩,⟨Z886,(R u107 (R u100 Z1777 100) 107),Z2591,Z3472⟩,⟨(R u121 Z1255 121),(R u71 Z1993 71),(R u53 Z2817 53),Z3780⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z3988 u29 29),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1493,Z2328,Z3105⟩,⟨⟨(R u6 Z651 6),Z4095,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1612 u64 64),Z2432,(R u120 Z3295 120)⟩,⟨(R (R Z973 u18 18) u19 19),(R (R u100 Z1847 100) u108 108),(R Z2641 u123 123),Z3575⟩,⟨Z1317,(R u120 Z2051 120),(R u120 Z2890 120),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1373 u123 123),Z2130,(R u57 Z2924 57)⟩,⟨⟨(R (R (R (R Z496 u3 3) u9 9) u12 12) u43 43),Z4033,(R (R (R (R Z496 u3 3) u9 9) u12 12) u43 43),(R (R (R (R Z496 u3 3) u9 9) u12 12) u43 43)⟩,Z1523,Z2359,Z3186⟩,⟨⟨(R u7 Z706 7),Z4144,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u65 Z1670 65),(R Z2483 u108 108),Z3335⟩,⟨(R u70 Z1099 70),(R u6 Z1921 6),(R u100 Z2683 100),Z3651⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3924,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1405,(R u107 Z2214 107),(R u121 Z2976 121)⟩,⟨⟨(R u76 Z561 76),Z4055,(R u76 Z561 76),(R u76 Z561 76)⟩,Z1563,Z2379,Z3211⟩,⟨(R Z760 u12 12),Z1725,Z2570,Z3388⟩,⟨(R u120 Z1193 120),(R u7 Z1962 7),(R u53 Z2759 53),Z3742⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3966,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u76 Z1421 76),Z2302,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z619,(R Z4077 u29 29),Z619,Z619⟩,Z1583,(R u107 Z2413 107),Z3252⟩,⟨(R Z895 u81 81),Z1784,(R Z2615 u49 49),Z3515⟩,⟨Z1269,(R u71 Z2000 71),(R u120 Z2837 120),Z3787⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3994,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1502 u22 22) u29 29),Z2333,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u70 Z667 70),Z4101,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1620,Z2442,(R u120 Z3299 120)⟩,⟨(R Z977 u18 18),(R (R u100 Z1851 100) u108 108),(R Z2646 u123 123),Z3599⟩,⟨Z1321,(R (R (R Z2086 u9 9) u33 33) u43 43),(R u120 Z2896 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u12 12) u36 36),Z3885,(R (R (R (R Z163 u2 2) u3 3) u12 12) u36 36),(R (R (R (R Z163 u2 2) u3 3) u12 12) u36 36)⟩,Z1377,(R Z2140 u58 58),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z506 76),Z4039,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1531,Z2363,Z3198⟩,⟨⟨(R u71 Z720 71),Z4150,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1682 65),(R Z2487 u108 108),Z3352⟩,⟨(R Z1105 u85 85),(R u70 Z1935 70),(R u100 Z2687 100),Z3690⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3936,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u76 Z1409 76),(R (R (R u107 Z2220 107) u108 108) u123 123),(R u121 Z2980 121)⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z4061,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,Z1567,Z2384,(R Z3232 u64 64)⟩,⟨Z775,(R u100 Z1733 100),Z2583,Z3417⟩,⟨Z1200,(R u7 Z1971 7),(R u120 Z2791 120),Z3758⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3978,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1466,Z2309,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R Z628 u69 69),(R Z4083 u29 29),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1587,Z2418,(R Z3259 u123 123)⟩,⟨Z933,(R u100 Z1828 100),(R (R Z2620 u19 19) u49 49),Z3563⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2005,(R u120 Z2841 120),Z3801⟩⟩,⟨⟨⟨(R (R (R Z442 u2 2) u9 9) u12 12),Z4000,(R (R (R Z442 u2 2) u9 9) u12 12),(R (R (R Z442 u2 2) u9 9) u12 12)⟩,Z1509,Z2339,(R u121 Z3137 121)⟩,⟨⟨(R u70 Z674 70),Z4117,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1624,(R Z2459 u64 64),Z3303⟩,⟨Z981,(R (R Z1874 u5 5) u33 33),Z2656,Z3606⟩,⟨(R (R Z1346 u19 19) u25 25),(R u121 Z2100 121),(R u120 Z2900 120),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1359,(R u121 Z2109 121),(R u120 Z2907 120)⟩,⟨⟨Z457,Z4009,Z457,Z457⟩,Z1514,Z2345,Z3158⟩,⟨⟨Z686,Z4133,Z686,Z686⟩,Z1629,Z2465,(R u120 Z3308 120)⟩,⟨Z998,(R (R Z1902 u69 69) u117 117),(R u100 Z2676 100),Z3616⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3906,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1386,(R Z2164 u108 108),(R u121 Z2942 121)⟩,⟨⟨(R u107 Z516 107),Z4046,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1541,Z2369,Z3204⟩,⟨⟨(R u71 Z729 71),Z4157,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1710,Z2541,Z3376⟩,⟨(R u71 Z1155 71),(R u70 Z1946 70),(R u120 (R u100 Z2692 100) 120),Z3710⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3948,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1414,Z2276,(R u57 Z3001 57)⟩,⟨⟨Z580,Z4068,Z580,Z580⟩,Z1573,Z2396,Z3237⟩,⟨Z789,(R u100 Z1773 100),Z2588,Z3467⟩,⟨(R u121 Z1246 121),(R u7 Z1978 7),Z2797,Z3775⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3985,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1479 u85 85),Z2325,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u6 Z647 6),Z4091,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1609 u64 64),Z2424,(R u120 Z3292 120)⟩,⟨(R Z950 u81 81),(R u100 Z1838 100),Z2633,Z3570⟩,⟨Z1308,(R u120 Z2045 120),(R u120 Z2887 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3878,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1370 u123 123),Z2124,(R u120 Z2911 120)⟩,⟨⟨Z466,Z4013,Z466,Z466⟩,Z1519,Z2356,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4139,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1637,Z2476,Z3328⟩,⟨Z1003,(R u6 Z1912 6),(R u120 Z2680 120),Z3633⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3914,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1402,Z2168,(R u121 Z2973 121)⟩,⟨⟨(R u76 Z556 76),Z4050,(R u76 Z556 76),(R u76 Z556 76)⟩,(R (R Z1558 u23 23) u29 29),Z2376,Z3208⟩,⟨Z739,(R u100 Z1721 100),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3384⟩,⟨(R (R (R Z1186 u22 22) u23 23) u56 56),(R u70 Z1951 70),(R u53 (R Z2721 u49 49) 53),Z3735⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3958,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u76 Z1418 76),Z2299,(R u57 Z3014 57)⟩,⟨⟨Z612,Z4074,Z612,Z612⟩,Z1579,Z2410,Z3246⟩,⟨Z889,(R u100 Z1778 100),Z2592,Z3509⟩,⟨(R u121 Z1258 121),(R u71 Z1994 71),(R u53 Z2818 53),Z3783⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3989,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1494,Z2329,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z653 6),Z4096,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1613 u64 64),Z2435,Z3296⟩,⟨(R (R Z974 u18 18) u19 19),(R u100 Z1848 100),(R Z2642 u123 123),Z3577⟩,⟨Z1318,(R u120 (R u100 Z2054 100) 120),(R u120 Z2891 120),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1374 u123 123),Z2132,(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨(R u76 Z501 76),(R Z4034 u29 29),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1525,Z2360,Z3187⟩,⟨⟨Z709,Z4145,Z709,Z709⟩,(R u65 Z1673 65),(R Z2484 u108 108),Z3337⟩,⟨(R u70 Z1100 70),(R u6 Z1923 6),(R u120 Z2684 120),Z3661⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3926,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1406,(R (R (R u107 Z2217 107) u108 108) u123 123),(R u121 Z2977 121)⟩,⟨⟨(R u76 Z564 76),Z4056,(R u76 Z564 76),(R u76 Z564 76)⟩,Z1564,Z2380,Z3227⟩,⟨Z769,Z1727,Z2573,Z3390⟩,⟨Z1194,(R u7 Z1965 7),(R u53 Z2761 53),Z3746⟩⟩,⟨⟨⟨Z315,Z3968,Z315,Z315⟩,Z1423,Z2303,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z622,(R Z4079 u29 29),Z622,Z622⟩,Z1584,(R u107 Z2414 107),Z3253⟩,⟨(R Z896 u81 81),(R u107 Z1786 107),(R (R Z2616 u19 19) u49 49),Z3545⟩,⟨(R (R Z1290 u18 18) u25 25),(R u71 Z2002 71),(R u120 Z2838 120),Z3789⟩⟩,⟨⟨⟨Z417,Z3997,Z417,Z417⟩,(R (R Z1505 u22 22) u29 29),Z2334,(R u57 Z3117 57)⟩,⟨⟨(R u70 Z668 70),Z4114,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1621,Z2448,Z3300⟩,⟨Z978,Z1852,Z2647,Z3601⟩,⟨Z1322,(R u121 (R u107 Z2093 107) 121),(R u120 Z2897 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3886,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1379,(R Z2142 u58 58),(R u121 Z2934 121)⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z4040,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,Z1532,Z2365,Z3200⟩,⟨⟨(R u71 Z721 71),Z4151,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1684 65),(R u121 Z2516 121),Z3353⟩,⟨(R u71 Z1142 71),(R u70 Z1938 70),Z2688,Z3696⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3938,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1410,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u121 Z2981 121)⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z4062,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,Z1569,Z2385,(R Z3233 u64 64)⟩,⟨(R u76 Z777 76),Z1736,Z2584,Z3425⟩,⟨(R u120 Z1202 120),(R u7 Z1973 7),(R u120 Z2792 120),Z3759⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3981,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1475 u85 85),Z2317,Z3091⟩,⟨⟨Z633,(R Z4084 u29 29),Z633,Z633⟩,Z1589,(R u107 Z2419 107),(R Z3260 u123 123)⟩,⟨Z942,(R u100 Z1829 100),Z2623,Z3564⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),Z2011,Z2849,Z3803⟩⟩,⟨⟨⟨(R (R (R Z443 u2 2) u9 9) u12 12),Z4001,(R (R (R Z443 u2 2) u9 9) u12 12),(R (R (R Z443 u2 2) u9 9) u12 12)⟩,Z1510,Z2340,(R u121 Z3138 121)⟩,⟨⟨(R u70 Z676 70),Z4120,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1625,(R Z2460 u64 64),(R u120 Z3304 120)⟩,⟨Z982,Z1880,Z2662,Z3610⟩,⟨(R Z1347 u19 19),(R u121 (R u107 Z2102 107) 121),(R u120 Z2901 120),Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2452270 ok2452270)
