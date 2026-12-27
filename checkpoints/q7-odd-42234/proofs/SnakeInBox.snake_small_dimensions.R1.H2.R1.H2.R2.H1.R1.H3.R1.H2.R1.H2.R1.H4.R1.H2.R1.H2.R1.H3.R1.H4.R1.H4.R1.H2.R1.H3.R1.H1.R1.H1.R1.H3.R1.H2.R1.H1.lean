import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2461640 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1925339) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 16912523388) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 136903762043093)) (node (node (lf 1695879) (lf 3260685) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 15436226662) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 140202833862871)) (node (node (lf 118208171548823) (lf 3391803) (lf 118208171548823) (lf 118208171548823)) (node (lf 29140480991253) (lf 14631223350) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173263995074) (lf 15973802182)) (node (node (lf 2214846491) (lf 3391859) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184567) (lf 15034171488) (lf 136902151184567) (lf 136902151184567)) (lf 12470386349580669698066) (lf 139104396091597))) (node (node (node (lf 303109) (lf 1720444884026638398) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 12886007872) (lf 100616656707747) (lf 100616656707747)) (lf 7084410014100092207262) (lf 136904298930329)) (node (node (lf 1812111379) (lf 3473689) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 109961363914776) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 84628054252200188107194376) (lf 3195211) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1499191) (lf 126456320278586) (lf 1499191) (lf 1499191)) (lf 14832771277) (lf 66528037642341)) (node (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (node (lf 9150418326558640242840) (lf 128658162139236) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 121510599237829) (lf 69826438324303))) (node (node (node (lf 79790579942186610048679940) (lf 8389599329) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 16107233392) (lf 57727112241189) (lf 57727112241189)) (lf 106115557171377) (lf 12839366271999003951132)) (node (node (lf 46732801155093) (lf 3309861) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 109962437656616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 6913040483)) (node (node (lf 7969822190145161560200) (lf 3473751) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104465954168982) (lf 138551351017536) (lf 104465954168982) (lf 104465954168982)) (lf 14027448523) (lf 13355938164705535475754)) (node (node (lf 7084274890716363292816) (lf 10200743941) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570860077) (lf 139654083887216) (lf 68723570860077) (lf 68723570860077)) (lf 122610110881991) (lf 9372026984762365821102))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (node (lf 828755251310133384) (lf 12483436602) (lf 828755251310133384) (lf 828755251310133384)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 7822230218758660702340) (lf 3309873) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827497320592) (lf 116560312827956) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 972891882211819716) (lf 13134568224772871192612)) (node (node (lf 6241394717) (lf 3424615) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542169) (lf 125358553464916) (lf 35737953542169) (lf 35737953542169)) (lf 123709085573325) (lf 62129722662957)) (node (node (lf 29140078338083) (lf 14362386518) (lf 29140078338083) (lf 29140078338083)) (lf 139101174472877) (lf 53332287348761) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1187975) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405487) (lf 123709622509721)) (node (node (lf 927837191354318982) (lf 3211535) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 16107315312) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 118209782145171) (lf 3350935) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363446580124630417428) (lf 128655075131446) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 130857387475110)) (node (node (lf 2080595991) (lf 3539315) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703145) (lf 16107913328) (lf 106115288703145) (lf 106115288703145)) (lf 48933972369429) (lf 9298240007368016167116))) (node (node (node (lf 1351813) (lf 140203706269886) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 14228185172) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 9150562459341049888920)) (node (node (lf 5570224147) (lf 3195163) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 123155503644696) (lf 4228243495) (lf 4228243495)) (lf 118210990497987) (lf 123710025179345)) (node (node (lf 88520954929289) (lf 3178833) (lf 88520954929289) (lf 88520954929289)) (node (lf 30239992635415) (lf 138550948364346) (lf 30239992635415) (lf 30239992635415)) (lf 15906611405) (lf 66527500738601)) (node (node (lf 53328528793625) (lf 3359103) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064487979) (lf 139653278580836) (lf 33539064487979) (lf 33539064487979)) (lf 120960776315028) (lf 110621361578709332567638062))) (node (node (node (lf 6198790635083801870468) (lf 8389402689) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347790445215167578120) (lf 16912539772) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7121298999747529801888) (lf 139103322218715)) (node (node (lf 86321931657363) (lf 3375401) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494649641645491191824) (lf 123156577386536) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 48933166964745) (lf 7181492323)) (node (node (lf 87421711769747) (lf 3277151) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 14631370824) (lf 1515577) (lf 1515577)) (lf 13893198023) (lf 131407546245291)) (node (node (lf 6644080675) (lf 12080685108) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 122060287959238) (lf 132507192107217))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 13422960712) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 47830433718291) (lf 3424565) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 125356405981236) (lf 3557187603) (lf 3557187603)) (lf 972891882211819656) (lf 15839568036)) (node (node (lf 10805813403) (lf 3359083) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119897) (lf 136353669906516) (lf 66524279119897) (lf 66524279119897)) (lf 123709085556937) (lf 110016382146554406048989228)) (node (node (lf 55528894308389) (lf 15033475168) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 53332287332425) (lf 2040024)))) (node (node (node (node (lf 1597575) (lf 1711436585126035516) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 11275395112) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 123709622493385)) (node (node (lf 401425) (lf 3326223) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 16912621692) (lf 12685025453) (lf 12685025453)) (lf 8412634141899923931268) (lf 140202699579551)) (node (node (lf 7896026202252887867526) (lf 3162439) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 139650191573046) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 57731273498697)) (node (node (lf 6375858207) (lf 3424633) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280873) (lf 125359358771296) (lf 136901614280873) (lf 136901614280873)) (lf 51133264076821) (lf 9298226494919463764140))) (node (node (node (lf 319495) (lf 8523849793) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 1785991) (lf 127005875364007) (lf 127005875364007)) (lf 4362592289) (lf 1810525)) (node (node (lf 10403111059) (lf 3211553) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 131951596797976) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 123709890961569)) (node (node (lf 119307817394325) (lf 3391829) (lf 119307817394325) (lf 119307817394325)) (node (lf 11437233557518980268054) (lf 117660629778496) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436465223) (lf 62129453998121)) (node (node (lf 106113677910173) (lf 3473791) (lf 106113677910173) (lf 106113677910173)) (node (lf 11584834533905444192282) (lf 138553901154406) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1761367) (lf 132507192090799))) (node (node (node (lf 368657) (lf 7584096321) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 10201735192) (lf 97318121824421) (lf 97318121824421)) (lf 869299194036617376) (lf 121510733455517)) (node (node (lf 117108525670547) (lf 3506473) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849705) (lf 131952670539816) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527523827993837576) (lf 7181459491)) (node (node (lf 120409073885339) (lf 3375461) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136309) (lf 128656283091016) (lf 66524279136309) (lf 66524279136309)) (lf 16040714439) (lf 68727060930667)) (node (node (lf 87650737709102135901454371) (lf 12483338298) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187741) (lf 122060220711062) (lf 132507124990160))) (node (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 10994736874783114616866) (lf 14362484822) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 69825364418591)) (node (node (lf 47832446984211) (lf 3359031) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840803) (lf 136351522422836) (lf 3959840803) (lf 3959840803)) (lf 1486230763086635074) (lf 1892455)) (node (node (lf 10805813397) (lf 3342701) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 123159664394326) (lf 66524279021593) (lf 66524279021593)) (lf 8265082710607389065360) (lf 132507057873101)) (node (node (lf 95119098552483) (lf 15436128358) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 48933972287513) (lf 16711876792)))) (node (node (node (node (lf 873787397950718084) (lf 2089087) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 12214919222) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 119311307448473)) (node (node (lf 1450129) (lf 3227927) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 98966247473176) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 9371950412022486253726)) (node (node (lf 84628054144109948558278664) (lf 3424585) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103366442524820) (lf 117660227125306) (lf 103366442524820) (lf 103366442524820)) (lf 14027432139) (lf 62129454243881)) (node (node (lf 14966595743) (lf 3539321) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184537) (lf 136354475212896) (lf 136902151184537) (lf 136902151184537)) (lf 12544200349672429731860) (lf 69826572574823))) (node (node (node (lf 1368199) (lf 8523751521) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 15435874311) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421857) (lf 68725987057741)) (node (node (lf 46730922074131) (lf 3424547) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452267) (lf 98967321215016) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 1013431976714764448)) (node (node (lf 7969714099905612644488) (lf 3539285) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015777091735) (lf 126456722931776) (lf 105015777091735) (lf 105015777091735)) (lf 6375989323) (lf 59930565173291)) (node (node (lf 123708011454623) (lf 1106053) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311931) (lf 138554169589866) (lf 68723839311931) (lf 68723839311931)) (lf 12617996333166656897094) (lf 140203907735759))) (node (node (node (lf 9887797121271134814212) (lf 3195139) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222793) (lf 12080783412) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 139103322218709)) (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607917) (lf 100067638165556) (lf 132504104607917) (lf 132504104607917)) (lf 119310502125765) (lf 59930162274341)) (node (node (lf 2214830107) (lf 3506533) (lf 2214830107) (lf 2214830107)) (node (lf 31339772715033) (lf 139651399532616) (lf 31339772715033) (lf 31339772715033)) (lf 53331750412361) (lf 68726792478797)) (node (node (lf 93469629776035) (lf 13422862408) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021045) (lf 66526426882133) (lf 132507124760752))) (node (node (node (lf 1433745) (lf 3227913) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 15033573472) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 123710025195727)) (node (node (lf 87421443301523) (lf 3506487) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538930286643) (lf 105565330604086) (lf 33538930286643) (lf 33538930286643)) (lf 120410416439491) (lf 13208337187768711561254)) (node (node (lf 14832345237) (lf 3408241) (lf 14832345237) (lf 14832345237)) (node (lf 101717107974297) (lf 131955757547606) (lf 101717107974297) (lf 101717107974297)) (lf 5704933443) (lf 130307900350637)) (node (node (lf 125905692565667) (lf 16107217008) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956087) (lf 66526963769369) (lf 2072763))))) (node (node (node (node (node (lf 548899) (lf 1925307) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 17046683653) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 119311441764505)) (node (node (lf 1433759) (lf 3293453) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 15704342545) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 118209782161559) (lf 3440955) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638464533) (lf 123157516910646) (lf 31339638464533) (lf 31339638464533)) (lf 1053962173398212802) (lf 15973802150)) (node (node (lf 2214846487) (lf 3424627) (lf 2214846487) (lf 2214846487)) (node (lf 101717107875993) (lf 15302606948) (lf 101717107875993) (lf 101717107875993)) (lf 1744981) (lf 139104396091565))) (node (node (node (lf 565253) (lf 17114718431) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 13422362631) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548590) (lf 136903761928345)) (node (node (lf 3422724115) (lf 3490073) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 116558433779736) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 6510321697)) (node (node (lf 88520954929301) (lf 3244363) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772796951) (lf 128655343566906) (lf 31339772796951) (lf 31339772796951)) (lf 15906513101) (lf 62129454227529)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (node (lf 9150449853405433495704) (lf 131956697071716) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 119311307415701) (lf 69826438324271))) (node (node (node (lf 79791760533807327459983364) (lf 8389599297) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 16643981319) (lf 31338833174537) (lf 31338833174537)) (lf 106115557171361) (lf 12839492374438441746460)) (node (node (lf 46732801187861) (lf 3162407) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 116559507521576) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 7181475939)) (node (node (lf 1269787) (lf 3490135) (lf 1269787) (lf 1269787)) (node (lf 101167352037526) (lf 139650862661696) (lf 101167352037526) (lf 101167352037526)) (lf 14027448519) (lf 13355929156955920744490)) (node (node (lf 8264866511433774596240) (lf 10201636888) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (lf 122610110881943) (lf 9372022478413690945710))) (node (node (node (lf 1417349) (lf 3293443) (lf 1417349) (lf 1417349)) (node (lf 828759099802173576) (lf 12885426193) (lf 828759099802173576) (lf 828759099802173576)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 7822230220957683957892) (lf 3309875) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (lf 7969930299079227113608) (lf 13134568226422339960868)) (node (node (lf 4093878293) (lf 3457383) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023605) (lf 126458065109076) (lf 66524816023605) (lf 66524816023605)) (lf 123709085573321) (lf 68727060930605)) (node (node (lf 55528894275619) (lf 1785861) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472861) (lf 66526426882121) (lf 203416228479026)))) (node (node (node (node (lf 1597573) (lf 8389501021) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 10200743943) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 136903762043081)) (node (node (lf 1187857) (lf 3244303) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 16643981329) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 140202699612375)) (node (node (lf 118209782210711) (lf 3547567) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464594523139899412) (lf 131953610063926) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 130857387475110)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (node (lf 106115288703129) (lf 16644784248) (lf 106115288703129) (lf 106115288703129)) (lf 51132995625029) (lf 9298240007368016167084))) (node (node (node (lf 1613957) (lf 8523849849) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 14362001415) (lf 100617059360931) (lf 100617059360931)) (lf 1581121) (lf 9150593986187843141784)) (node (node (lf 5570256915) (lf 3244315) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 125354526933016) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 123710025179297)) (node (node (lf 119307817394327) (lf 3342673) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638307581975) (lf 139650460008506) (lf 34638307581975) (lf 34638307581975)) (lf 8707854109071898132676) (lf 57731139051561)) (node (node (lf 35736342732825) (lf 3383707) (lf 35736342732825) (lf 35736342732825)) (node (lf 11584834534455804051498) (lf 128658296356966) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 118761551593620) (lf 132507192090855))) (node (node (node (lf 7379382255801213173892) (lf 8121098337) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826474012186542088) (lf 17046683655) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 869299194305118384) (lf 123709890977949)) (node (node (lf 99516071190675) (lf 3408169) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 125355600674856) (lf 106114751783085) (lf 106114751783085)) (lf 57730333745221) (lf 6913024067)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953558581) (lf 123158724870216) (lf 35737953558581) (lf 35737953558581)) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 2886000675) (lf 12214255621) (lf 2886000675) (lf 2886000675)) (lf 95509714830349899919622172) (lf 122060287959190) (lf 132507192107185))) (node (node (node (lf 918828892453732484) (lf 3449251) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 14227767313) (lf 58827831894059) (lf 58827831894059)) (lf 46734143692867) (lf 1826911)) (node (node (lf 30238650343447) (lf 3473717) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (lf 972891882211803272) (lf 15369535652)) (node (node (lf 10537361557) (lf 3391851) (lf 10537361557) (lf 10537361557)) (node (lf 35737953443865) (lf 138552693194836) (lf 35737953443865) (lf 35737953443865)) (lf 132505178579145) (lf 110016824881924623630434348)) (node (node (lf 55528894341157) (lf 15301640197) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697964) (lf 66526963769429) (lf 2039992)))) (node (node (node (node (lf 1335443) (lf 16980484317) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 12080021511) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117047) (lf 136904298930389)) (node (node (lf 663569) (lf 3178773) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 17046683665) (lf 15906250925) (lf 15906250925)) (lf 8412670172895966150788) (lf 8265145767599913156766)) (node (node (lf 7896026205551422750854) (lf 3211591) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 105565599039546) (lf 101716973625493) (lf 101716973625493)) (lf 6241755205) (lf 57731273498665)) (node (node (lf 10805829787) (lf 3449251) (lf 10805829787) (lf 10805829787)) (node (lf 136901614280857) (lf 126458870415456) (lf 136901614280857) (lf 136901614280857)) (lf 48933972254741) (lf 1957999))) (node (node (node (lf 581639) (lf 8523817073) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 15033171975) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4362575905) (lf 53332555767885)) (node (node (lf 84672462880915) (lf 3244321) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040468655) (lf 136349643374616) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 123709890896033)) (node (node (lf 119309428007061) (lf 3424597) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437260579666835849238) (lf 14631305280) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6376005711) (lf 66527500509225)) (node (node (lf 123705863954589) (lf 3211649) (lf 123705863954589) (lf 123705863954589)) (node (lf 855787295844155546) (lf 139653412798566) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232775721031) (lf 140203907735783))) (node (node (node (lf 630801) (lf 14167666970339222224960) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 11274616849) (lf 101716168335525) (lf 101716168335525)) (lf 869298094524989600) (lf 139103053766861)) (node (node (lf 117110136283283) (lf 3522857) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607919) (lf 136350717116456) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485877768) (lf 1876069)) (node (node (lf 120407194820755) (lf 3391845) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558569) (lf 131954818023496) (lf 35737953558569) (lf 35737953558569)) (lf 16040845519) (lf 68726792478821)) (node (node (lf 11208532131) (lf 12885426181) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 1777753) (lf 132507124990128))) (node (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 1785873) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505183301) (lf 12913153249393488019486)) (node (node (lf 47832447049751) (lf 3408183) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840787) (lf 138550545711156) (lf 3959840787) (lf 3959840787)) (lf 113813212455107) (lf 13208364209916567371846)) (node (node (lf 12684894365) (lf 3285391) (lf 12684894365) (lf 12684894365)) (node (lf 94300641436780481776779288) (lf 125358687682646) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 8855378520966094717072) (lf 132507057873069)) (node (node (lf 99517145063587) (lf 15704342533) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 66526426865689) (lf 2089213)))) (node (node (node (node (lf 1089541) (lf 8523735135) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 12482723847) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 136903762026649)) (node (node (lf 1712273) (lf 3277079) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 100065759117336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 1843297)) (node (node (lf 84628054252200188107210772) (lf 3457353) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101167217803412) (lf 14631256122) (lf 101167217803412) (lf 101167217803412)) (lf 13758980293) (lf 66527500755017)) (node (node (lf 10671579287) (lf 3187075) (lf 10671579287) (lf 10671579287)) (node (lf 136901614182553) (lf 138553498501216) (lf 136901614182553) (lf 136901614182553)) (lf 12544182333624451366932) (lf 69826438324327))) (node (node (node (lf 1630343) (lf 8523751489) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 15436144742) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 68725987057693)) (node (node (lf 46732801122323) (lf 3178789) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 100066832859176) (lf 12819226791) (lf 12819226791)) (lf 7896134315035445444742) (lf 1013431976714698912)) (node (node (lf 7969822190145161576596) (lf 3359063) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107859607) (lf 128655746220096) (lf 101717107859607) (lf 101717107859607)) (lf 6375989319) (lf 59930564976683)) (node (node (lf 106113677893785) (lf 1187845) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504365) (lf 139653681234026) (lf 33539064504365) (lf 33539064504365)) (lf 12617996333166656897046) (lf 140203907735727))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 12214255633) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570601027) (lf 123709890928797)) (node (node (lf 117110136348821) (lf 3178801) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607913) (lf 102266661453876) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013063) (lf 13134568226422340206660)) (node (node (lf 1946378261) (lf 3539301) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136297) (lf 117661971955796) (lf 66524279136297) (lf 66524279136297)) (lf 62128917192777) (lf 68726792478765)) (node (node (lf 1351717) (lf 14227767301) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 48934106603545) (lf 132506990543024))) (node (node (node (lf 1695889) (lf 3178765) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 15301640209) (lf 3020251173) (lf 3020251173)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 100615582834835) (lf 3522871) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638579237) (lf 109963377180726) (lf 31339638579237) (lf 31339638579237)) (lf 981897982156300482) (lf 13208364209916567142438)) (node (node (lf 14832607389) (lf 3441009) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297269) (lf 136353804124246) (lf 136901614297269) (lf 136901614297269)) (lf 5704933395) (lf 139104396091621)) (node (node (lf 125906229436579) (lf 16643981317) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148527) (lf 66526426767385) (lf 2089195))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1794235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 17046741118) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672799) (lf 123709622509769)) (node (node (lf 1695903) (lf 3326221) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 15704662122) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 140202833862863)) (node (node (lf 100615985488019) (lf 3522875) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782372) (lf 125356540198966) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 130857387475110)) (node (node (lf 4228128799) (lf 3473779) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297257) (lf 15436824678) (lf 136901614297257) (lf 136901614297257)) (lf 51133264076883) (lf 139104127590605))) (node (node (node (lf 1122437) (lf 17114718399) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 13422878792) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548574) (lf 8265118743802991411352)) (node (node (lf 5570207763) (lf 3522841) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 117657945423896) (lf 3154468903) (lf 3154468903)) (lf 98530627489893313900199942) (lf 123710025212113)) (node (node (lf 84122774184073) (lf 3293515) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772698647) (lf 131953878499386) (lf 31339772698647) (lf 31339772698647)) (lf 14832738501) (lf 62129454227497)) (node (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9150449853405299277976) (lf 136354743648356) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 121510330671253) (lf 69826438291535))) (node (node (node (lf 79791760605864921497911300) (lf 8389533793) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 16644104312) (lf 31338833158153) (lf 31338833158153)) (lf 106115557105825) (lf 123709890978005)) (node (node (lf 83417800140907063963435012) (lf 3227943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 117659019165736) (lf 35737416622121) (lf 35737416622121)) (lf 48933703852103) (lf 6778806339)) (node (node (lf 32437539397651) (lf 3539287) (lf 32437539397651) (lf 32437539397651)) (node (lf 855785096552431766) (lf 116561655005256) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966989007) (lf 13355938164155175485482)) (node (node (lf 2617548835) (lf 11275378728) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311925) (lf 139654620758136) (lf 68723839311925) (lf 68723839311925)) (lf 119311441649815) (lf 1974385))) (node (node (node (lf 1417373) (lf 3326211) (lf 1417373) (lf 1417373)) (node (lf 828759099802157192) (lf 12886089792) (lf 828759099802157192) (lf 828759099802157192)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 1237015) (lf 3375413) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 14631206964) (lf 3959857203) (lf 3959857203)) (lf 936859236700815496) (lf 130307497435301)) (node (node (lf 6241361941) (lf 3506535) (lf 6241361941) (lf 6241361941)) (node (lf 31339638497305) (lf 128657088397396) (lf 31339638497305) (lf 31339638497305)) (lf 132505178595529) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 1785989) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 48934106505241) (lf 2039929)))) (node (node (node (node (lf 1204359) (lf 8389500989) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 10201653272) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117051) (lf 119311441666201)) (node (node (lf 139273) (lf 3260687) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 16644186232) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 6715326495144419672198) (lf 3457347) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464596172608667668) (lf 136351656640566) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 62129454243941)) (node (node (lf 4228112407) (lf 3375481) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184565) (lf 16913219708) (lf 136902151184565) (lf 136902151184565)) (lf 51132995624981) (lf 8855504637150434525356))) (node (node (node (lf 73735) (lf 8523849841) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 14362402902) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260897) (lf 14967087323)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 126454038577176) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 123710025113761)) (node (node (lf 88520954912905) (lf 3342675) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437260579666835947558) (lf 109964048269376) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1695823) (lf 66528037642313)) (node (node (lf 53330676293657) (lf 3408255) (lf 53330676293657) (lf 53330676293657)) (node (lf 11584834534455804051482) (lf 131956831289446) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 120960574849172) (lf 140203907735787))) (node (node (node (lf 7379454313395251101828) (lf 8121098305) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582280) (lf 17046757502) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 869299194305118368) (lf 121510733455565)) (node (node (lf 117108257235091) (lf 3424553) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 126455112319016) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527527676485877828) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3342687) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813353) (lf 125357748158536) (lf 31339772813353) (lf 31339772813353)) (lf 16040714443) (lf 1941613)) (node (node (lf 3422904355) (lf 12214902838) (lf 3422904355) (lf 3422904355)) (lf 106115557187765) (lf 118761685827734) (lf 132507191877809))) (node (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 14228267092) (lf 58827831861283) (lf 58827831861283)) (lf 55530236715075) (lf 69825498701911)) (node (node (lf 47830836387863) (lf 3506485) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405347) (lf 128654940913716) (lf 3691405347) (lf 3691405347)) (lf 1663051) (lf 129757741613220)) (node (node (lf 12684861595) (lf 3441003) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023593) (lf 139652204838996) (lf 66524816023593) (lf 66524816023593)) (lf 132506252353741) (lf 132507057873125)) (node (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808194401697948) (lf 53332287332377) (lf 16711876792)))) (node (node (node (node (lf 1597587) (lf 16980484285) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 12080701492) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117039) (lf 123709622493337)) (node (node (lf 1187977) (lf 3227925) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 17046839422) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 9371954918371161129118)) (node (node (lf 1253401) (lf 3375433) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 109963645616186) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 66528037642343)) (node (node (lf 10805829783) (lf 3473785) (lf 10805829783) (lf 10805829783)) (node (lf 106115288604825) (lf 128657893703776) (lf 106115288604825) (lf 106115288604825)) (lf 51132995510293) (lf 62129856929895))) (node (node (node (lf 1122439) (lf 8523817057) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 15033491552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421881) (lf 68725987057749)) (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 138548666662936) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 123709622460577)) (node (node (lf 101715631349897) (lf 3473749) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437260579116744491030) (lf 123158187999296) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449747535) (lf 1925227)) (node (node (lf 106113677910169) (lf 1105925) (lf 106113677910169) (lf 106113677910169)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 52232641470487) (lf 132507192058063))) (node (node (node (lf 368669) (lf 3162371) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 11275477032) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 139103053766813)) (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 138549740404776) (lf 106114751766697) (lf 106114751766697)) (lf 99135754527527676485861384) (lf 59930162520133)) (node (node (lf 837756402579759250) (lf 3424613) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558553) (lf 136352864600136) (lf 35737953558553) (lf 35737953558553)) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 11476967587) (lf 12885991488) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 53332287348821) (lf 1085498367919390896))) (node (node (node (lf 9961593105864873607174) (lf 3178761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 1786001) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042054213) (lf 12913288357932668928030)) (node (node (lf 84022336846697872777953286) (lf 3424567) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 92484965266054652776169490) (lf 139650057355316) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 120410416455883) (lf 13208364209916567371814)) (node (node (lf 14832378013) (lf 3309935) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719541) (lf 126458199326806) (lf 106115288719541) (lf 106115288719541)) (lf 8855446076609906966672) (lf 139104127639781)) (node (node (lf 125905424130211) (lf 15704563818) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244535) (lf 66526963769417) (lf 2072811)))) (node (node (node (node (lf 73733) (lf 8523604031) (lf 73733) (lf 73733)) (node (lf 88859811084653856798556166) (lf 12483354682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551833775) (lf 136904298930377)) (node (node (lf 1204243) (lf 3375385) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 102264782405656) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 6510338081)) (node (node (lf 84628054252196339615170568) (lf 3490121) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103366241058964) (lf 123157785346106) (lf 103366241058964) (lf 103366241058964)) (lf 15906480331) (lf 66527500754985)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (node (lf 7084382990303170461848) (lf 139653010145376) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 12544200348022960848916) (lf 61030076833871))) (node (node (node (lf 1122313) (lf 8523620417) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 15704342535) (lf 31338833174565) (lf 31338833174565)) (lf 106115691389089) (lf 68725718556749)) (node (node (lf 29139004497941) (lf 3195173) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 102265856147496) (lf 16040452263) (lf 16040452263)) (lf 8486430125394151096454) (lf 1013431976446263456)) (node (node (lf 7969822186296669536392) (lf 3408215) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642742935) (lf 131954281152576) (lf 105015642742935) (lf 105015642742935)) (lf 7449731143) (lf 61030076801067)) (node (node (lf 123708011454621) (lf 1089553) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064504349) (lf 136355548954736) (lf 33539064504349) (lf 33539064504349)) (lf 12617969311018801217558) (lf 131407411994831))) (node (node (node (lf 1417361) (lf 3227907) (lf 1417361) (lf 1417361)) (node (lf 828759099802173604) (lf 12215001142) (lf 828759099802173604) (lf 828759099802173604)) (lf 6644342851) (lf 139103322218701)) (node (node (lf 6641530511650192507012) (lf 3211569) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7084346957107568115856) (lf 105565196386356) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502125705) (lf 13134568226422340206628)) (node (node (lf 6241361947) (lf 3359079) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136281) (lf 14631469140) (lf 66524279136281) (lf 66524279136281)) (lf 101553901350691461298487312) (lf 68727060930661)) (node (node (lf 29139809902627) (lf 14228168788) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 53332287348809) (lf 811091))) (node (node (node (lf 1302663) (lf 3195149) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 15302008932) (lf 4094009387) (lf 4094009387)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 118207768879251) (lf 3211577) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638579221) (lf 116560447045686) (lf 31339638579221) (lf 31339638579221)) (lf 1053955576194228418) (lf 13208364209366475784230)) (node (node (lf 8117414157133615939732) (lf 3482023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719529) (lf 138552827412566) (lf 106115288719529) (lf 106115288719529)) (lf 5839151171) (lf 132507057823949)) (node (node (lf 99517413531813) (lf 16644087928) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 123709622509781) (lf 2089179))))) (node (node (node (node (node (lf 1204357) (lf 1144052859522465978) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1187847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405495) (lf 136904298930391)) (node (node (lf 1695919) (lf 3162383) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 16107044881) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 140202833862815)) (node (node (lf 118208171532435) (lf 3277117) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464596172608782356) (lf 126456051843126) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 15503769766)) (node (node (lf 6375612447) (lf 3506547) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297241) (lf 15705260138) (lf 136901614297241) (lf 136901614297241)) (lf 48933972369477) (lf 139104127590573))) (node (node (node (lf 1220741) (lf 140203773386943) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 14227767303) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751483038) (lf 9150593986187843240088)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 14630977560) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 123710025212065)) (node (node (lf 119307280507029) (lf 3342667) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307680279) (lf 136351925076026) (lf 34638307680279) (lf 34638307680279)) (lf 15906480325) (lf 66527500738633)) (node (node (lf 1318945) (lf 3473789) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 138553766936676) (lf 1531963) (lf 1531963)) (lf 120960776315076) (lf 69826438291503))) (node (node (node (lf 110512261243017) (lf 8389533761) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582308) (lf 16912449543) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115288670369) (lf 123709890977997)) (node (node (lf 83418980732527781374738436) (lf 3309863) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 14631108648) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453641) (lf 6778806307)) (node (node (lf 1270031589472165906) (lf 3277149) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 104465886920854) (lf 117661166649416) (lf 104465886920854) (lf 104465886920854)) (lf 16040730831) (lf 16040960235)) (node (node (lf 2885984291) (lf 12080021509) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810925) (lf 139654889193596) (lf 68723570810925) (lf 68723570810925)) (lf 122609976533143) (lf 111225344864161882050265136))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 13422362641) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 9298154428528259072156)) (node (node (lf 30238247673875) (lf 3391797) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187619) (lf 123157382692916) (lf 3557187619) (lf 3557187619)) (lf 972888033719779464) (lf 15839568068)) (node (node (lf 6241624093) (lf 3539303) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119913) (lf 131955623329876) (lf 66524279119913) (lf 66524279119913)) (lf 132506252353743) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 15033171973) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 66526426882073) (lf 1693419987324829752)))) (node (node (node (node (lf 1335431) (lf 8389369917) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 11274616839) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372719) (lf 136903762043033)) (node (node (lf 270353) (lf 3293455) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 16912449553) (lf 11879686309) (lf 11879686309)) (lf 7822338331541218279556) (lf 140202699579599)) (node (node (lf 7895918115861830975622) (lf 3342661) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 138550679928886) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 66527500755045)) (node (node (lf 6375596055) (lf 3408249) (lf 6375596055) (lf 6375596055)) (node (lf 101716973658265) (lf 17047437438) (lf 101716973658265) (lf 101716973658265)) (lf 46734814781461) (lf 9298240007368015970476))) (node (node (node (lf 188423) (lf 8523849825) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 1785863) (lf 127005875298467) (lf 127005875298467)) (lf 35738356162593) (lf 999920078253801626)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 128653061865496) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 123709890961617)) (node (node (lf 101715631349909) (lf 3375445) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437260579666835947542) (lf 116561118134336) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436465227) (lf 66528037642281)) (node (node (lf 87046201075363972919820304) (lf 3441023) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11584825526706189451290) (lf 136354877866086) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 990910679573102740) (lf 132507192090831))) (node (node (node (lf 237585) (lf 8120967233) (lf 237585) (lf 237585)) (node (lf 89464347826477860678565896) (lf 10200743953) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 869299194305052832) (lf 139103053766869)) (node (node (lf 99516339626131) (lf 3457321) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 128654135607336) (lf 106114751783081) (lf 106114751783081)) (lf 99135164195684672269221896) (lf 7181459523)) (node (node (lf 120407060603027) (lf 3514795) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813337) (lf 126457259802696) (lf 31339772813337) (lf 31339772813337)) (lf 14966972615) (lf 62129722712165)) (node (node (lf 6644129827) (lf 12482723845) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 999917878962077846) (lf 132507057660081))) (node (node (node (lf 385041) (lf 3514795) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 14362001425) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 69825364418639)) (node (node (lf 47832447000599) (lf 3522869) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405331) (lf 131953475846196) (lf 3691405331) (lf 3691405331)) (lf 58829174317131) (lf 129757741613220)) (node (node (lf 14832345243) (lf 3457387) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023577) (lf 14631485526) (lf 66524816023577) (lf 66524816023577)) (lf 132506252353737) (lf 139104396091627)) (node (node (lf 88255274378863047984037892) (lf 15435874309) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401632412) (lf 66526426865737) (lf 16711876792)))) (node (node (node (node (lf 1597603) (lf 139104060407996) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 12214255623) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117023) (lf 136903762026697)) (node (node (lf 1319057) (lf 3211543) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 9371954918370892693662)) (node (node (lf 31337759301653) (lf 3408201) (lf 31337759301653) (lf 31337759301653)) (node (lf 103366442524836) (lf 116560715481146) (lf 103366442524836) (lf 103366442524836)) (lf 7315628109) (lf 62129454243913)) (node (node (lf 12819112095) (lf 3506553) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184553) (lf 131956428636256) (lf 136902151184553) (lf 136902151184553)) (lf 12544200349672429731908) (lf 69826572574827))) (node (node (node (lf 1237127) (lf 8523817025) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447494) (lf 15301640199) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421873) (lf 53332555767837)) (node (node (lf 29138736029715) (lf 3391779) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 139648178307096) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 1013431976714764496)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091751) (lf 125357211287616) (lf 105015777091751) (lf 105015777091751)) (lf 5302214727) (lf 61030211084331)) (node (node (lf 123705863954585) (lf 1089543) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026805) (lf 136355146301546) (lf 35738222026805) (lf 35738222026805)) (lf 52232641372183) (lf 132507192058031))) (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 12080021521) (lf 101716705222821) (lf 101716705222821)) (lf 4765294659) (lf 123709890928845)) (node (node (lf 117108525703317) (lf 3244331) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833321) (lf 139649252048936) (lf 132503030833321) (lf 132503030833321)) (lf 114912455614661) (lf 57731139018789)) (node (node (lf 1286173) (lf 3457381) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 138551887888456) (lf 66524816023607) (lf 66524816023607)) (lf 1712209) (lf 59930565189677)) (node (node (lf 11476983971) (lf 13422362629) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 48934106603593) (lf 1085498367919390896))) (node (node (node (lf 1302673) (lf 3211529) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 15033171985) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042086981) (lf 123710025195735)) (node (node (lf 84023517438318590189256710) (lf 3473719) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 102266795671606) (lf 1482805) (lf 1482805)) (lf 120410282221763) (lf 108202919607636519910162470)) (node (node (lf 12684861589) (lf 3342703) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974313) (lf 128657222615126) (lf 101717107974313) (lf 101717107974313)) (lf 5839167571) (lf 130307900350669)) (node (node (lf 99517413499043) (lf 16107044869) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 53332287234073) (lf 2072795)))) (node (node (node (node (lf 172037) (lf 69826438225983) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 12885426183) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833759) (lf 123709622395033)) (node (node (lf 1543675923) (lf 3408153) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 105563317338136) (lf 3288719399) (lf 3288719399)) (lf 56630687899719) (lf 6510321745)) (node (node (lf 84628054252200188107210760) (lf 3539273) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 846777897163456660) (lf 125356808634426) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 57731273269289)) (node (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405433594008) (lf 126459138850916) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 12544200349672429617172) (lf 61030076833839))) (node (node (node (lf 40134926082057) (lf 8389599345) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 16107044871) (lf 22542605918217) (lf 22542605918217)) (lf 106115691323553) (lf 68725718556701)) (node (node (lf 46731190542357) (lf 3227941) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 105564391079976) (lf 16040583343) (lf 16040583343)) (lf 8486466157489704943750) (lf 1013430876934635680)) (node (node (lf 7969822190145161576584) (lf 3424599) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104465954168998) (lf 136352327729216) (lf 104465954168998) (lf 104465954168998)) (lf 7449862223) (lf 13355938164705535475786)) (node (node (lf 123708011454617) (lf 1187973) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (lf 12617996333166656798742) (lf 140203773452495))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 792726454291169416) (lf 12482723857) (lf 792726454291169416) (lf 792726454291169416)) (lf 97322144410151951708749891) (lf 139103322218653)) (node (node (lf 7822122132367603810436) (lf 3244337) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855234388183685070992) (lf 109963242962996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013061) (lf 13134550210374361710628)) (node (node (lf 4093911069) (lf 3408231) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542185) (lf 123159530176596) (lf 35737953542185) (lf 35737953542185)) (lf 114912858317001) (lf 62129722662989)) (node (node (lf 55528088969251) (lf 14362001413) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472885) (lf 66526963769431) (lf 811059))) (node (node (node (lf 1433735) (lf 3244301) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 15435874321) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 100615985504407) (lf 3359035) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538661834773) (lf 117659958689846) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398221003) (lf 131407143297191)) (node (node (lf 1302559) (lf 3359091) (lf 1302559) (lf 1302559)) (node (lf 106115288719513) (lf 139652339056726) (lf 106115288719513) (lf 106115288719513)) (lf 5839151123) (lf 132507057823917)) (node (node (lf 125905692598437) (lf 16912449541) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 119311441764553) (lf 2089147))))))
set_option maxRecDepth 524288 in
private def p2461640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2226a1c017096e1c0438387b7046535065c8860716e534fe69f8b4b0c0e2d1a69fc60b0c3a2dc269ec525092534a66948d3d15821c945a64d3d8e621c8c5654d3b8f6e1f6269cc097013629c453c86070d7934de02e805f01361e443ed4d3596b21cac5d44d299a522e8a699ca8910722a52698c0290056276439586eb13d934be1b28d2d807e0482695cb7f0c022db2694cb530e562b42693cd25169e1cac5664d258e221c4c56046538caa194a691c84510722f0c3f98bc49a4315342a087d89a3f1ee42b287d89a3b0e540df813e9a37187c35e4d1987be0c6268bc4af0e0134563d987009827304c3f34d138cfe1ada644c1bf1911344616d844a9a1f087c1304d0d92fa246a685c67f095a173a684c7b50e01340e3a686e699d731b44c749c793f633b44e349cb98da167a4e3c9fb11a6270468189c71a12277c3f58021003e0e1c4e582e3061223b443789370fd2174c30d8cea9a13234c4e08d078c1e1fa249fc993127d34164d5893a9a07234c4e08d0187261faa67fc3930fd933a6163824e99c70e4c66dc60f0fd933366148950997708043744c9d893e1bca469c8d3193932ce1c48c9e929315bc61c48d391a625244fd4c4b871232224a4c82b197122461e6831690c301d443388908ce7223443089490ce5234e67688d2939f0efc1d6499192ba26ac48a48d3932203bc4e588d30fd233a4010801f189606b44f3861313b632c44e38cb3126e21bc476830d078a273a625ccb1138e336c62589cf876e273a625c3c519b52646676899093af0d243f6499193be234c07289910fd1274e3f0859a9323181c4f3860113b6182c4eb899113a6008c00f8cbb0b3e24dc43788ed0fd6312c1c0838d13960b8c4e34cbb8c6a32e665c89fe9323008c00f801d035a048441e889f1142280c434886d1262246c2cf869f13c6133c3458990987b118425e49f785c60c224c8c4950ba1234e67189df18ce27ec469899113a526d63be806a9323039465d8a030bf2279c2fd89d70be6276c2e989bb136a006c61e85cb0a9e1a0c0448833105627dc4ff856f05a6196466648d398ce27ec072899113bd21c643888d2919b264c4664cfd98f2309a62cc0230042316267dc48b0dcd33e63be87da998b1e046624cf7882632324e7c9cf13fd33d65ed88e899e71b043794cf1893e33be36086f899db0d243f54ceb9966276a674cc5513a5339e203834099cb08a43814ce38ba6179c3f489fa99c333244654cdf8aa21f6266ec4b10e01336e010801f003a048418688e7113d336615d808899af0dec3f64c9d993a280a66ac38d0fd9239e4d188e69897008400f8c4a99a71c6c3f34cd18cee172a667c56f05b61f62666c6bf0b4e1f6c0de84871989332e48b8cc99346254a663c6010fd133163c1806a99872f944644cc1929e228a65fc79b0df932f624385a698cf174c3f449919976319a435c86b1321229e4cd88a6997717cc2fc89db1916279a65cc7f713c532de30385ca915326744544cb587be0dd42264cb38046007c6544cb186f61faa657c7b9195b159c3eb4cab891a01aa4e7c7f9139d32a62bb859a994f0dec1a04ca591d6092c651c86d119d32863f188e5135625fa240c4810b4d1e1e3c3806a993f0b6c2284c9d8ffa278a64dc9a3134132664108c6511c9325e1148342992b18043f74c9397ca2392648c3910fd5323e434895e991b0dd41a04c8b8bfa1a042e54c499892092a644c2db08a5321e3c98702990b0e143f548ef90e223ba641c39719030b6c1314c7f87c201aa1bbc377068531f6437893698f71b7c63cc59b18ef255c4be893498eb0c24639c93718e3253c4764c6f872e1faa636c9a3126131ae1c887ee98d330144754c67906e280a632c9ab1351318e100831698c3134462fc4950e0d317660a87e698b712743794c598d821b7a62bc6130fd123164c588c498ab0e043f54c4b98961faa47fc87311fd3126467886d1891314e010801f061131461c087ec989f0e042294c4d896230f2625c38d0612271a624c9950fcd2476437891c988f215c4538146988b185c3f44c438c161fa2620c4a30b7214fc3794c3f871a1faa61ec5ff0b9930ee3d987d89873181434086bc986f304c4734c3587be114a619c37b068530c630387e8985f12c43834c2d85ca0efc1824c2b91ca30a64d5895c984f11d436f4c258d821b72611c6210fd9308606985a8983f18042e54c1d8dd61ba4293877f00d5306e37586e90a4e123a60bc551182d306636187530e7d25a64d58968982f0afc0444c1592a6304e4d1898e982303cc0788c08981f0cb437a8c0d91ee302e4be89629813085c10c8bdf97be0012603c46f0db530164368956980703bc1974c0186922ffe10a832c97f32fe449d4bfd8ba617245e44bfb90d2239c1834bf990e624ba5fbc8e5060d2fd600281eb17cd194e329806a97e722245f8c05910b621f25f7c85701762fb642a800497d702ec0618be9800a2f9e02c8855133621ea5f2c9ab11e12f8e39086dc97c312c42e44bdf80ea21644ce888897bb222403a4bdb90d626925ecc97f135626325ebc1030b992f56114870697a7036418d4bd186c62be25e7cbcd15f20d8c56c4bcd86a20d5c56e4bcb97962e945d7870d17792f2e5e58b9f0e2a2e8a5e5c70f0e422eb25e4cbc917962d6c2ef8b5e979717ac2ec8b7097932da45bd85d51731) (ReplayFast.packedGroup 6 0x1aec33d8a948c4f174c3f3899710de228c4c68873127629e45368da90aee1b0c50389bb01161d4c36d8d7708de29a430f8a511b36166431f805910f621f442b885b10aa22c400280e90b76046c0c38843035d04ce5468a6d0aee16c40ed85d30d36189c0998599016a0c6c1c58d9082671b0c2bb85d3140e26ec04586350c6e2a4402c887b10ae21540998da7062e11bc1ec800514c2365617987e2826704cc1bc831d1b3e29726bcca7110ce2a344a98a850d8636545368d9715221d4c6bb8a690c0a35e26caca71151a17f453c8835108236526dac63108d216b26d9c2150df136c62bc857b17d136ae1ef8d909b531b0c3aa84770db536766b486ba90cf1bdc52a81e914b226044a9893103b62a1436188671b3a36ac538860b14d21cac6d44dab8ba6369c536861714d21cac6d54daf823e36b647889ab113936ae54286c31b53358c36d4da78aee166c05a831a9b3b2a14361837b071a29745328d630db61cac53486170c1629b453885771b39358e04d80990e9a1d3c6b14d9d950a1b0c36985d30132166c05a831d1b3a29846d2c3d9152234dc4238a8890cf1bdc52a81e914b2077c0f389811262076c54286c30ba6281c4dd808b00b626fc6d08a7110ce29a430b861d0c4629b453c8a5108ee11bc2bb8d9b0b3218dc02c887b10ae2154002809d01be0c6c1bd8a5d05de1f8a6cdca071376022c05c80bf17d1219e6d08a710db21bdc52a81e914b2077c4b581db150a1b0c2e98a071376026c04c847508e611b453686130c3629e4528803f1b362a246d2834906f60e343ec8a5d14ca1e4c07781ad023e227443988f11276369c3f082ef0e7e16ec002853910ce21926d3c331065e08541fc8a811b122a526d2c6d300be01746d18791102a0c5a6d1c09b01321f6a6cdc4751b3629b26cfc3d914c2367617587e29b37184c6c7ca7914ea1f143fe8d328def26040ed8a850d86174c50389bb0132025404586f71502363c546825f04ca082c1148349072e0e441cd8a5d14ca296452881e303d60b8c6ce8a890e9e367c6d08a7101de1f8c198845b0aee15fc4788a6d000a21cc30b8855113a29a442b8d9b08e636126d0c60b0c0229a423a8a6c9b3f254c49885d30db61c8c53486170c1629b46548a709b3b1b4c04c8d371b2f1fdc53a4d8f8dee2a044c0895303b62a143618099012a365c12f822914ba36741328a891b122a5441b883514ca29e41c48d9f14b21b6c17187270fc629a430286111b1d367e04d80990e9a1f6a6cec6c30e9e1c8436d4d978dee2a040ed84690dae1b646cb44c38b7a130c08e4d9b835602f408d4d99933a21625f9cbf300e9219e2788867124d365e4a98a850d86174c04d8099012a365c54487d904be09946c4820b04521bfc1a48a9514ba139441b883514d21f9c5328a791aee26341c4839514da21cc52c8a510bfa23c41718a711b1703bc19846f792a6076c54286c30de21bdc544874f0e1a1b6c6c58a8d1b2f20fc4198d9595221fcc54a4d8b88d22a246c58a6908ea29b43098a79108a34cc6c9c7f31521362e04d8099012a01ec03c8a090c16097c13284e5070a362a6afc2e3065d14363a287410a1a13c237bc6f112622a1404d809900f601e46af86f70e9a1d4c3eb8a910fe61f0a6c7ca6d0aee29c26b2c099012e0d8c1a88d6514c9363605e83069abf076c2e98099012a1c3c38886d704ca2a3453483910c2e182c3118a5914da29c45288ca9818232a237bc95303b62a143618099012e1b6c2348d8d14d211d453686f7151a363c1a48d931abe29641b4836314a2299430a845114f2104c41a8a949abf0d2404c809706360c5c06c8a5106de299422883df0826357c5484d93869229741a8835d14b22f4c5284d8f950a1b0c0ed84691b1a29a423a8a6d0dee2a3436985d30136026404a805f00ba1f9c4c6887312ba363c12d820b1b261bd26c7c5d3150a1b0c0ed84691b1a29a423a8a6d0dee2a343f3899710de228c4c6887312ba23c423686d30136026402f805d1b1e364e3c9879b0fae2a543f987909b1f174c37986f5093e130c24e8a710bfa180c53c8a511b1e29741be8d91909e29926c7cd91023e363c0d68a59071229926c8ca071376022c07380eb1811363e1718a071376022c197811f023a061405b8c088def026c04c80950c02186c5388a510fb2097c132849f0f26082c1a4838507221bdc52e8a5912c60b8c077886d11ee0cc26c6c6f10ba6026c04c809500f601e450487d904be13941328793041612541a486f712ba21cc4c687e7151a0e143058d8b8472005c25f4d878e422a246c38d898136026461d4d87906e2a52345c68b14e9361643d80589b07026c04c87211ac5360633586ba9aff19ac4104d7d8aee35ee06085989af3210453c4d778e4e35d623a86da9ae71c8c0608d7198f21b6a6b7c49508d213926b6c6bb0cf629d25f6c85717d935ae1f983b5089d35a633b8a749acf127c2dc4d659ab629726b0cd61132d358e3ed8a889ac331f42cc4d5f90562a526aeca5d152a356e20984509ab303041834d578fce0d2422943ed98d21b721f5c3ed00ca0faa6aac6c10d862ebc3d58bb699f315b467c4d5386fa3546114826298ff0f8c63f4d4f8a46147c3734d4d8f6e08b43814d4b86fa0cfa684c4b91a113526294806b0cbe1e426a3c525091d351625b8d430e0217443db87b50216)) (q (ReplayFast.packedGroup 6 0x26c04a84b10c1613a26c1c1db1af303041844d69842a1bd25edcd6917b5323e10a87e30dea323c4c04d6f935e23d64c988f492c3264c4b04d6d83d20c146348c269acb040c1bf813e9ac317cc0608d610fcd358e1a48d649abb250c4a788f89aaf24f44d189809a6f0dec52c4c61842a29525edc07b00ee017c02d862d0cce1fcc34c4bd990562a424ddc1e90619233e163824c91130dc4439c7330fcd21b607785ba864f233c183408b90b2022c54286c30ba6026c04b8a95111229e4310861d0c2629445348a6d018215dc23a8c2714b225444ab887310da24ec4bf89a9126a1f8c2cb8631064e2a243cb8d810b76208407280ef07e626ea193c09b0132025c3ec86bb0f2619ac41085bb07e60c9c07289bb994e2972444ca95150a022c36185d30136026441c8a891ac61b744a88873127625fc4d487d911121e4c53486170fd629b42bb89ba91132a14361808b152a19b441c8a891ac61b744ab886d11d6254443989a90136026404b87d90f2620841f9883d0fd629941a48889071a113c3f08a59076a0c125e9c67b0d7529862bb8596940f1e4c37948598266216248dc099012a0e146a848cf9a0a239242cc8cf0c3a29e454a866d0c2e29b42bb808b150a1b0c2e9809b012a358c42c892f126a21cc436893b12ae16e46b786e090b3174c30b8a6d0c3a29e442c88f0919f29a453a8a850ba6022c48d8a6d0c2629e40998a9510722a243fb88ce9113022c54286c30ba6026c04c8d630fb21b743c9895110e624ec4ae897f135226ec54a8d89111126ee33687e3104216ec41e832714ca254e1c08a5c92371b0c2bb84750b3624d443689571ac61b82478c5770b31233e36988a3813234da444cc9d150121ee4c787e690df305436e48698fc62f643f34867845e1c1a42dc83514f1216631a8d9090ab1e6c37943d9952a04ce3fe8a74811704cc54687eb10aa29940998a8d011621a448b88f30ba60d2442c8a5907220dec1c98a5514ba29441ec8a6107ea0bac197832d01de082c120823f042a29c4540860b1b42318453443d982662a34045886911e62154532885914b20e4c528837b14ba0e4452a8349113e076c1ec8a7101de219c05a885b0639219e2e9811d023600fc0d68a690c3a29e242dc6d3013236921ecc08b10d223cc0998a8d10aa299442c8a59072629441c88a550692245c44f81db0da6174c04c86070c16368453c8a69035a1cac01f84d50242156c05a8a89063a0f6469b48598692076c04c809503d229541c2825f14ba082c171832d07ea0fe453087ff152921560998a8d10aa0e5c1c68a5503d2296242ac1330fd62a32313c0ef14a10d5e4088bdb12a904ce2e9808b10d223cc4af898f026629940ed8a850d86026404a835715021c3c3f3834906de0db44278a5114aa29e412d86090c3e082c5388a69093e1be21abcd870fce0d241ab836d14ba295404c80950452096a099c1db0266189c52a8099012e025442a834907120df43f38a5914ba1c3c39082e304be2a04544820b1b120cb454a885787e60ffc22783d314c1215604c809504c91bde3cd86f48c4f026404b81e90e5229641ef8d56858b0dd4229413383b61b4c02f805d15221e440998a551b06026404a87e706920992099c099012e1ca43f3834906b620ac6ae408b950a1b0c4a989a10dee29540f48a5910ce2a343948133058a022c1da83110c4e29941ef8a910ea61b6c6da88108c4f219c54681330136025c4218a91106e213c54a8a790cb235b2045c6f714aa04cc0f48a5903b6022c52880d90639022e37b8a5503d229640ed831d10ce2a342e98d790dee295439482c506921f9c4cb886f11462654436891b131a21cc478813303d229640ef81e712a62a143618a071376022c05a862701de03a452e837514ca216409081ad035629e43088a6910b6001442a885710f601643aa887d88e61b6a42dc46d092e134242cc6f714aa07a452c82c51af2219c54681330ba61ca41a487e7131a21cc478899710de228c05a862701de29741ba8a65007e29a4308884f14f1209e2be8bec8c4f0d242e98099012e047408d803f047e29a43088a79035a29941ba8a5d06660fcc22742c58dee29540f48a5903b60c5c0998d7910ce2a3437b8a551342260454283b5104e0b14548875310210b162e9872903b607a452c85b117a629441b887e7132e21bc451899510da246c46781df0d86281c4dd808b00ee28241ef83d914ca298443e8dab14f21844534803f063602d40698121023a043c0c180ef14ba189c24b849b000a21641a1885b0416222412682c500e9189e01f87290ba61344269850f0c4d2f9e07783f5065d209e37b8a5503d229646bc85b110ce2a34318882717ce36ac53c4be78136025c03d80770d761fcc3fb869890fb15fc6ca48278da6026c04c809700be017454887911082210c415883f14f2299454a8a890d76114441387d68c4f0dc40f48a5903be079c2e98a071376022c1ef8dab14ca29e43088a69007e11b4090800503562f9a099c867151a35e437b8a550e5207a452c81df03ce26044a9893103b62a142e98a6d0aee36a40998a791b3e369c18d831708ea02d453485990c3e29441b8862715220f7c43e8a649b3f2a1449889810dee29540f381df03d229644338d7912a62a343948a6d1b5204cc1a486271b23365c548487d8c62026c04b8a75106e) (q (ReplayFast.packedGroup 6 0x218c002485f90be001242ec85d000935b63958d6c93431b044d04d45802235126a1c0111a8530260188c089ac30da46b04dcf8022373a65fc6c9197d38d61cd8e009bcf0dfc6f34bdb8e262f6a07bc02f01ed0b2604882c8835f023c0d740c7803e031a0f6c02103d907be01081ee81eb00bc07a421d8062087210dc0310435129601984a488f3008c23c4043803a010a020c01d00811576049855c808b007402240c5803e0312448c38d1121378604d8de0987b00ec61e4d478056351a69ec02b1a79348e4258d22897f00ec25f44bb807612ea25ec03b0979013601a804c8ae3026c2b84575813615d22b9c09b0ae5037601380dc81c3009c07040df804e037a071c02701c50b7e04c82de85bb026416e41c1812e0702024c0350091012e01a804a8387025c0e14c178076305a086c0370219043e01b810e822300dc0884237807208da119c0390465044e01b8112891f00ac24742e181320b8211cc039047108d601c8234892700ac249449180561242104c0290411081e0148206840b00a41024ccd8a3633326f1cde51bc538ce2f3886c9c63011c09f4e2f837e1afa716c6bb0d6e06fc3144e2b8376114a714c5530a8a1f62713c7d30a8e1f6a712c34f1805388e4178b5e92df25f44b7425584aa1392710c0470281317e1058c5e9c3f07fc13248e9932623a24b5c9a312d505a60b4844c9c3b15b435d47718ee21dcc0354887910e01d26fdc49f1bf5367e24f8d9e855b0ab4155832c9c3702f41e483069c3305941834e178fc20cc2339c67300e9220e02c894b1105385635a87da9c271f4c29187d89c230b8c077834f066235742df4e0f837a113a6cccd990009383605a83069c17011c09b4e098f26381e24a87009c0b03bc5514e0383b6082c12e4e018c461fba6ffc70704160cc26fec2170d9a1bd26fdc6f30fba16f26fcc56f0fb137de24486e6936b082c07283448b6f16dc198478b8efe26d23c4c78900d21e2a488c99b122137d6114833e9be70bac1ff83ac9be308bc1a3442580ce01943c64423884a020c2114def81de17942de46638cc619840354ded8cba197c03543e980ce01a41f44deb8baa29826f4c31b062e05dc06f4de7882203fc1a04de58ffa20145954de3971e1ffc58d4c1b983600ac3754de18a4615c26efc35305d60fd4196498193021f8a607c6c9181d332e66584d099b300e466c4ddd81822a9a6edc2d10f761f626ecc027005616aa6ebca310111374617282e315ed373630085a89aaf07a46ab8bda9b83067c2e84d9b8d821b0c5d54ce199c2092a443c99b110d355e6348304999b118c27e4a099716185c5a449a18de6333436d49638fc6355c2dc489b80ea03d4446897311352576172830492af165c498cc770dbd1d8e07285bc886329d43fb84308cd33034196443194ea2a4421886451ba229e2218ca9117b210c45408a750c5a026c04b805b00be18c453686690aee1af42e986210c3a2944534849f12ae2a2438b895d12c61bcc36586cd0ec6268c49e85bd105a282454a47638132025c49889a10b2e166442384710182366c5328a590ec60e3422983b5102128260778a5d1b4a211c53249638f2a2004542495d8aee257c4b189a312fa24c44a085990b7a03040778a59196229724abca810aee127c4ab8a7d013602643ed87d90e9a1db43c98a850d921fac4ae89a3127a257c2de86f301de1c7c52e838514a9257649889a112d626042cb859910221d043f1847108d6073413e8d9a92af026c04c86c108ea1c442cb892f126a26ac4be895d12ae1bcc6e687930fb22a22218ca75100210c2499c993126510c63f48d9714ea10c43fe8a0892ab264c4aa4a0980be01746cb878f15122f6403c805b00f61f043808a090cd2168430b86e71b8229a2504cbd90b62282403d861d14d212ec23086e71b8329f4391808a88631fac54885d317b229d404d80990c621f643d98a951a7229e432286210c3a29b45288a6908620d24418881d14ca0e041c68a5d1b822962218c577086229644188dd5871a299269cc82f15212f6653a87f717b22a3453a862d152234e46e8c82f0ffa2a5248cc99312312f660998a951ba22f626e9c6c90f3635a26e8c133152a29d4324885a91f7242c47d4dcf802a12dc08685d09b9b1b043ae8d749b9711d42cf4dc9872a11226e3c5b90de63716605894092a7026c04c87930f361f5c3b78a8490af026404b83f310ae254c22848578132025c42b4dc38ab61332638c2010dd524de49b8c71060d304e609893093531d3c6df493b81de0d5443683f9123735741974431818223c449789311356268c49d89a9113e21b42dc8a5d092a127c54087eb12360e043808a5514ca1e4c6978431104130d604c8097071a30d26e0c0ef01820b8c478832f17ca24ba6dfc6c30db90cae19586fa98230cbc608832c9117222c03a4dbd893e16f26ddc7b31b73104c4144db78f261f5a313c3490732189c1974da58132025c209838108a11a2e3d987ad15021b24542462d9b4a1a2c03d80770c5a1ff4349462d8c5a36d63228a749b4b1a2c316807b00ee1a5c32286988d1718b43458a951b4a2a44417882b14f2315c5464dab8d8236ca6d3c871049d3696316807b00ee193c32c86949b431e546cfc6c90de536561718304940f12545034bdb83d23092316c05f00b62f6c31686649b23026c04c87d89b0f) (ReplayFast.packedGroup 6 0x277432c85ae8c5b025c04d862d0d7d3cfe32c85a89acb06fc3048d649e7b025c04d86bc9e771fdc4f24f39806600bc2de4f3790ea010a14fc24f04960a7c1644f358fee2e22799c6c912153b6617283bd1db13cc623b875f1d2d3cbe1b3835f167d3cb632c8ee49e5703042cd4be18c0a2f8207ac0f50b753ca610a8e429e4f1b3410786f490f321e443f4f259e361332791c7f7171d3c86367885c9e3f02d42d642a18542093278ec3651ab13c6e68289149e3315dc2dc4f178c162f8278ac3651b1a39cc5f84f138c2e3b92788c54909f93c3e3b686e69e1b1dec3744f0b976e1b0c5d24f0987fe300a783c03f09a13c16115833e9cab00cc0168e551445386617283bd1c313c0e0ee83089b1b0b941de8d8c9e03100c2008bdc9dff1d9c4cd4e6785d6399a77ec5190ae13bee52c800d0022003c4a74ef98c6a2d720c4c189014e051a77bc6c10e261b7a320c64110ca251a77ac00f12593bce007897e9de30b643ed4eef8f362eba776c48b0ddd3bae081813c9dd316a45b44ee791da330408e4ee58916169a771c95d1ce63b860ee8be89dbf12142d34edd915a051a76dc8a71b093b66061830a9daf15ec05d85989dab302c4464ed38d8235b2768c53d0b713b3e3b3876517d13b363618aec9d972bb43cb8aee9d9302fc0904ec78d8e1b146cc4ec58cda3a8a758cb970f2e2e52350c8ed198231f44758d0d180a03042f6803f08ea3ac469786a109a93b0e38084b71835075e0eb82729d8322ac0a34ebf8aee2dfa75ecb4307ea2c4275dc93711e13ae644789510db93ad675a822f0ba21a2474e4eb78c1a12c42e64eb5845e12e474e4eb3811a02441274eb188ea1cac2cb8eaf8fba309a151c2a30556091a22ec45d12153ab623a86e29d571b0c5bb4ea987320e0454d4cdb8732336a753c6230fd13a962bc86cf116d3a8e2bb85ba9d4315dc45b4e9f85ca0ef40618306833306642274e9d8022003401c4e9b807e093274cc03f09a9397e36187a31cbd3a5e0f486e29d2b1eac3804e9386ce39ce1728e728b1f0c243ee858f0dbd3a460ee81e51b613a3e634830898eb030463a8d7a9d1b15e42bd8bec9d171cac6134e89820604ea6bdc5ed1af53a1e0608a968ed71dac02c897083a309b40e84e8594fe28e45f94e838e662d32740c0b50b5539fe08185ca9cfb084c1078bde9cf7069c2274e798dd61b9c14b82049cef353c2b84e7582060d02739c3bb03ca0c12738c46903b61baa737c2331cdb005c0e98c1a9cd739ac5af85d7169539ae2ea85dd168939a624f8dc69ccf0ffc1974e658aa212ea731c77b0dcd39862a185709cbf1b745ee875517e13976201840117e5396e1c387ec9cb3186c7284e578fea2eea72ac55b09a5375e53a8dd69ca70b944854e5187321fb2727c85d115539361c387ea9c9711dc2cb4e499c920db41b18ab89c932afc1b38adc9c8f391c1ad836715b1391e55c8351157526761db899c9c8b2e3c5c0866d16dd390e175832c9c8315142a784e89c7f036c1ee83189c7b03bc2df4e3b9c762aec1b88a9a9c770d741ad8a969c732c243a98b049c6f0dc401f824e9b572ea43948ad69aaf1e2c035848d0dd9293615c82bd03b1152e01d80370b99140e2a585029493153c25f46f78d921bda522c3f707fe2be251dca3b14832eec3a98ba894772eec5188ba8946b366c3a986da94631b0c36d4a1994322ed43a98ba2945b2ea456b8bb31b562c42514c029004e0c6a512c1a1021d2886392872f1749013604a804c943b287455d8355152d28761b58353153528663a8875d1741285658289bf15b1284655380ef160128362d581790b4d2806084834093e300ec01c870a937f07a461649b9960a0e1c55549ab86360c6414a8206934712442d3499d85ca0d7c0f483048fdf185c3f7499b83ce30924c9c7131aad00664fc8018931727844c5498993ba26224c3c9d5130d26164e68984930728044c1498193d226024bfc9fd12fd25f6502897c92e727644b9494f9392253a4a5c9c31295250e4f88942925b2714496492593a22492484c9e5121102264df8088806b009401a404d804a0132024c0250091012e012804a808702340214041811a0102022c08d0089010e0168042808300b40204045805a0112044c9b9011100460088088801f003c044400d801a022200cca410031262e5168018931328a400c4987944200624c2ca190031260e5248018930328d400c497f948a00624beca4d003125ce5128018929f285400c494b941a00624a1ca3b003124b65088018924b287400c49099462006203fc07f003101f603e8018807700ec00c40398072006201ac035003102060408018806f00dc00c405992120162002c909000901d64a5807490c7252c431492192962492440c973110121964b9886490bf25cc42f485d9316217245fc98b117d22664c58898912b262c44a4879931621e2486c99d124123564ce88d4917b267445e48c39336230a45bc993116d22164c988849217268c4c041d193460742480c9a31201223e4d5888e920b242c48248a592162292471c94f1285117e4be845e8fc726243f148b9930e1f8a45bc9830fc5223e4bf87e2911b26143f14581925a160222fc90d08bd0bd647182f483a322dc0e848859172074203ac88f00e92206446807480b3221402c487f90fe0162432c88100b10016432800490c7)))) (q (q (ReplayFast.packedGroup 6 0xb8c76789d50696002c00480071862278407790211e8203042ed9003064e24dc18384c30cd618c447689731982187480950039d9e400c4ea44c38aee176c06084c2a043273461889e101de0b8c76789d50696002c004800713060f1481085d30c2618744ee89d9018215dc261cfab060e23944768d051982130a810cecf13aa001c004800b13060f144e68c3113c20b8c1a58027204218c449b8f919f22262249bc0c10bb624dc6be50219d9e27541e289cd1862278407782e3069600ac01385af13ba03042ed8327060e19ac4768cc12027046c0d386b8a007002c0048007078a0edc7e989829b9717c46e54fd38ff22492767d003000e00240058ecf20411a8606086a09d9f0024003800b204627f48008a051d9e262480980270016002400386131f233d944844ecfa04627f48008a051d9e174c7e989e10baa176c7c84fd38016001c004903512e640c44a585ed13d2409c7e950358ba617a42f88f9193d23e444e14ecf9d9e40ac4f6502f823a36b4198502b805600a43754d6b834e0b0c6b54ecf8012001c00580292006408c4fe8891129e400450289cd05c63b3c4ad88ef205624b41a681e9061203044e1903320253b3e0048007001600a4801902313fa22444a79001140a273481789c3073240c44ec8ecf20522712819c6211f213b3e23a82e3137a26dc00d834d03d21cac6138f551d2e1b1c36280c301763b3a818c3991c0140be4e68009000e002c0149003204627f4448894f05c64004502834f018240ac4968f5512e600ac012882f105a27a44fc902d8c3a3fa27aac1e90e563d52815c00b0012001c1cb90299fd63f4a811d001140a20ac8114405880a03ac1975027805600942b790258c0a13aa811d0030016002400390218ff2260a80fc8b90fc6242c63e88ef131e166c18486d70fcd3fc64c489090056009c7f84907818217cc4de801b1ac2166c0b3851307970f2c4328906a03b23ec4cc87e6a0373cec4c15003800e0024005900320333eec4c14f9187323e4280ac00b0012001c30386210c3a27844a589d9201f11d47d54f418016002400389890c263d02801c9d12002273480a900f1392406480189fca03340044158a04a01f28140058009000e403c415897ea01f403c1df8a0507fe0bac0058009000e1fa430386130c4227844ee894b01de03047d04f91804e00947c850178c423e4280ad001140a404e41789e888b31164278501191f60cc2807c351069e27f480689c29f9b3f3447c500d8732308a805c49f1bdd26a639289a8a007009c01490029ffb1c647fe5009804e00a4803c3df063940162e987e6a0070e3418d5001801600240038fff8ffa24227fec7950d92323a7fdc5d911e13fe6287851114c13fde0b3816311e13fd630685ca9fe7089420783449fe3193c2d64fef8f56337236acc6d12161b542cb4fed837e11427f5c02500523f9a7f4c56f09d53f9e16d82649fcb20dc4ea40898f761ee40444fe38c0e33527f0c7010e0e1edc1194db78d82085472188f311ee33246518d0d18161b6c12684d50dea1d3416185571b6d3f7e36286c717d91a860f486a106113f761308265055e0b827c0c1e91f013f6e45281209fb320f45024f5588ea309c18487dd1ea93f5e49b859e9fab0e6c3f64eeb804e00947754fd3905a00627e8c5570cd618c40d386ba9dcf3b9c1844fcf91723f364718dee9f97127c6d043278aee176c060832710d93f262ed893a9f8f1924484495783d2255a7e2c0c31f8711dc2378be89f8317542bb886d17f235ea7dfc9e91f7b20f44ea4fbb8fee24227dcc297062d36fe2fe85a88ef307ac6df47778ef21ddc0354fb7842a1b2c19880f110b93ed606c83189f67019c03287909b8b16f46e286f893232644269442f842a03bc24f871f007e37bc4a089451946229447d824d023e10bc1994fb18942128c5ef43e787ca0f9c0354faf865e3eb647d87e29e5715dc2ed8f2a9f5715dc2ed80c1126e166a7d4c56f09d13e9e23084be9f4b15bc35f4fa38bb635f27d0c32f17f72fec47949a98d863d3c4d44f9f92aa23a436e8f9d8fbe0c127cdcf4f0db5260653c800f001a26025fac1e317e93e6636382e7121531ce1838c730b313e5e0cd810c85530cbc1548330892f15f424b85bc9f2b08a41c28260816f02dc1748306995716a42d5817b19553e4e0078011006d3e460df81409f1f05dc1f84f8d82f60fc27c5c48f0ddd3e263d587029f0f076c6164d138ace344a7c2c5fb0bca2dea7c1c61318a13e061848c691ded29d624686e693cb192453a89e49eff024c04684d514cd3df632c865d0c9229d44ee8c7f165d27964f28dec9ef715b435f4f79837e0dfc0a04f77889e1acc3ed4f7585b2113a7b9c0ad01b93dc616c87d698a717647514271838e09ec13849c78e422b2a4e0c01f003a271c6298ee713813a260df8e8881eb15dc05d859101e93a261bf8e889edf166c7b6cc7d11713dae0df86b89ed30d846ac4f678aee2b0a7b2c6450b513d8e0b081ae9ec31c944d44f5f8d8635b27aec6b91eb71afc2a285729eb31b4442e49a983d226a27abc3651af13d56639859a9ea718743f44f518c261fb27a7cc0511193d360168031146e3d2e0f4824a9e93025c04d8bd90d751e1e3c287869e8f3acc0f48a7a9e8b06fc1bf844c9e871fd43fb8b869e7b11c4266462d8c5a3cf27a0c0270056) (q (ReplayFast.packedGroup 6 0x1f9a013c061001600240038ff113b240ac4f6800b0012001c0e1897f0e4e022423a857700c226244e4802706921f9c4c78c6d0b3640844c3900906fe3b3c4a7402780c2002c0048007038625fc013904113a9009e0058009000e070c4bf8973205627b4393808908ea15dc03089892012253c013894b06d203043f3802999d6166a013c009000e002c0309009129e27a40e1897f203627e481589ed0e4e26240138025037e04dc014892d06ce317432140299392009401482db04b60cf42284643a05627b40058009000e070c4bf8727011211d42bb8061101226244db801b03d20d9c74b904f184e31e43f387df0d8e02ec061898f10be1b544a385170c8525ce66b8060838727240e18e4d1385070e004800700163f644a7902b13da02242bb89890182070c496836518f1070e64289c880c3002c0048007130601844ea8843109227f44f489730c2618744ee81c313b125ce00480070016260c03089d5109227a4013897313b23e440e1c00b0012001c4e4898300c2275442189fd03860e14496837b129e0e1c4a583490112262481589ed0aee27160608c7892e7001c004800b130601844ea884913d2211c4fc802b004a3fa20e1c0070012002c4c1806113aa21244f4884313fa28a44a781c306c20d7c4e189c50c423ef20e1c009000e002c4c1806113aa210c4fe8a29129e21244f48831140a1ffc4e882e5078a3d444ee902b13da40543f84061800e002400589830112262481589ed13920184502882b105e27f44f48f83070240a481989dd145224b44a58577129e0d940608c7912e6018e30e87f080c3272400380090016260c4c4902b13da3cec4a789cd12fe01841a4837d125a1ca40f487e7131e239c616903880c3070c4f489c9082602242d8806300c2001c1a087ff07e211347a28195021d070e4e480070012002c4c1884118aa27f2044c9c900c601840058009000e262c04489e91fd6260c4208849105e27f44c38a050702104c514903d1b76070c22687ff07e13fae003800b0012262c04489e91fd641144ea4feb800e002c004898b011227a44e6897f19af20d480949cd98aa2722044c009000e002c4e480890032335c4fe860718a227344ea4cd780160024003883f2036260a044c0090016001c66b8987139202244e28dd986fa3faa6ddc9c90822241e08583408113002c0038009004a272466b89871aca252c4c4902b13da08ec6ec897f0e520dc40448a051056241c4c187e70bfa1814804898f13ba27644a78cc901823d52044c0090016001c66b898713921a042098dbb20b2022441449078016001c00480251392261c6b2894b06e240ac4f687291312009c41589830fce402479f898f129e27746648c6d11ce07a40608309061a1f7c3f082e50dba0a244834dbb8012002c0038cd7130e27243408dba9bb3002c00380091392335c4c3860718a1335e4e4902b13da002c00480071bb2260c421883113fa28148018607204e277466b89d90ff6253c4fa83c50d863ef4496835f1ada0b9481c4fbd93923bae1c287f09bb31fcc5028837186227f24c4c9c90016002400385d320ce270c834897f1312262c775837f1f7926260058009000e41a44bf85d91bb22622834d0671386174c72d89c8a0cf174c4e4800b0012001c6ec89dd0bb617c42f985ed131625cc4fe89e9204e27346288986939b002c0048007139937662e98dd8a0cb00fc74c89e109a1418e0cd810ea0c31f2435d4c798e5611d463c8f54a0bf07ac186505d80560094273505b931e3324613505993920024041810b1e81415e0858346a0ab0f2405e830ca053002c00480072051414e0dc8450a0a31fdc4c14f5583d23d543ef8c26a09f11b436286dea09b26dc00d82e905ce2fb2825c5670fa141260d6811aa07b27243078eeaa06b15dc2de42e185620b82811c37f0206339a668c1030c12334280dc83320253f9615d82349fb32724013802906f60c6a7a0c235068d28962e18a249e772724013802906ea0c6a767c0c1129527260038009001627247f24d319aba16f2177c2ef0af6242a4f0c5310ab9273600c88472035272600580070012272479d8a049393002c00380091e822724013802906360e4c4a58391125a408c2e9903d139a00ac37589ed206a278407790491d9e27a4309861d13ba276469884751fa20cbc17590389fa300fc47988f711f231b46868cc111c6298474c811f1fa23a8a6c0c1a71b013b3e005800700123b3c7ec89d4a0933b3c4ea89cd0016002400383f5207140d600580070012408c76789d50c0e1fcc81a89e8a08f18c435b5045907a404a811d0230fd227f2821c5db10d9408e7679022a08320dc809503d9e8227241a48a28a0731ffc4924fd9909240e27a0cf4113d23b3c4ea8fd90fe640f281fc87f117e07ba81ececf1e8227a44ea800b0012001c81ac84913053f1e7e386b69e8340d47a089c3207718843f44fff8c621ae279dcecf13aa3cec41889829fcb3f947ff8a049dc307947704fe580160024003897f1d9e3f9224dc66f093616e281acecf0016002400390349f7b3ef44ea50398fe6260a81bc865128e190a7a0cecf001600240038f41206b25fc811c9d52043002c00480071f7b210c80d4f419d9e2754003800900163ef44c18f41109227a27decfbd20271fcc5024fbd9e8227a47678fbca00718046ec4f41939a) (ReplayFast.packedGroup 6 0x16c03d805f15021c4442c8a710cda177424f89530c36022c5288a5d0026005424885ad01a63bec10488030fea0f9c1f88c4e94bb297404f8a79186a34e252ec61b10b201dc0878a8114e2027c53c866d14d2177424f8a51103201ec34b843100f2017402d805f1df603742d68491002e118c10483e70702339c0aa862f1bad0f9e540807914ba08e470883e718c1268e1718e2492a7189c3698d6314ca0254536843100b6017c4a3c9470b52396466a80dc928f00544d148598862016c02f8dcd0c02307466d8cd50922215e00a80dc8c4f02546228a6c812b027c53c8d39012a2a046b18a6500f201dc03d8c3510ae31bc77d8a55128e36443f487eb0f560e643138a510e560304534885912a5189e0f4809f14f20d241c0839914ba294417186a11af229a44728d8717ca189c5384947903219a604f8d3314f1025603d807900ee358c5328d7d152230d477d8857128e1fac1a48381072e297452a809505c61c4c3348d369afb027c4178a78928f027c53c89471a71358e04f883d14f134de36086f497b317547624a8583a6081a52cc7611b09254e6c38a70928f1e644a98a889243099413181d304111a2e33685e11806357471e462d85562f721ecc01302a9027e1ec809f14da365c548807900ee01ec3168613151a20ac4a38a9487b3027c6da8a6c813f365c54883d9013e2a54415862d0c422a321d4c18d0b750c8e31e84710b2d0bd605a81cd81ca04e204fc3d91b2e2a443168621151a027c41f8a88813f3d141ec862d0c422a3430f8a690aee174c6cb8a910136026404b87db0fb21d343c987b30f5a1a2c5408a85093e1c6c6e386f30cd6257c4b28c0b0d7631b464d896b1e66238c4ca86310b2e1d0439f85bd0fce1664408847108d607341d4853909e2027c6b1832312420bd21eccd9715222964546882b07b129663168bd914a2365c548809b012e10c430e86bb14d219ac52c8a95106229942bb85db00f201dc03d8c5518de1fac52e8a5506920e34077886d007e3bec4a280c1114a047252cc66b0aee176c7818d3714ba21b449e8c6d0b2e35f4234847514b229f46d28a811b122a243f588471ba9369637587eb04020d241c68a55085e299269bc5770bb636945328847151236245408d67127a31b43f58d7d1a6d25361aa80c1078a0b8c5fd8fbe8ceb21844a686749fcb03041864fd981da19c42dd4fd386fa37d2768c53f1da13f1e0fd831c99d31cc401f836b19d136762348d0297b32f64538809b012e36727dfc3f918053ef61b28faa9f4f0c6c05689b69f271d4c36e4f0380f201dc03d86351e0629e2734c5e31cd131fe3918c7e9f2319ac6828d6693270d344c94f49982a35da7a2ca710d023d2279dc90b11e6300a04ac099012a082c10a8a55072e098a794c93d10d93c0e33d8dd69d9f125474a4eb585ce3c0a74ec0d90b5137b62748fa709d537a61ba83189bb30ee457b4dbb85b61f4a1f6c72b03d20fb44ce4d8186863f941a04d75802a037a66bc31b062e05dc66b4d5787aa0f5c0354d4986360c5c37486eb02ee149c66bc29900d533161c88393009105461e8815102f932ae2f28e6898ff1d3c6ba4c1d8c02169a5fac52902f601aa5e9c7b50cfe1552524c8170b5a1b9418e4a2992aa23a47ce86de940b15bc30886b693fb089c381487d8eca21f24c2ca5d001e0034008898493f30b6c3ed49f58c8a36fa4f8c9ed168220dc5e349ed9056210c5a149718e061c04255822f00751da602c89710ed1252e528800f002200344a549e993ba0cb4197821501de2ab24eecb751e522c621f3c099012a097a003c00707cd27660038f928f0f001c3c34777800e1dda4eac007195527460038e9c939b001c75a49c9800e355a03fc00700fd01f6003807c806f001c01b4081800e020201cc0070071152e003854a8077001c01d49c3800e27c2331c0070cc51e2e003878a937b001c6f64771800e1dc24dbc0071bd126260038d4892ff001c6624973800e31fa329c0070ca5253e0038c1c80d7001c03549479bae026c04b8bd28517149c2484273851609ca4a1c3df087a05c418c492d82e2113a382c7f30ff210a236ac319063a0e44103464388ee11bc5fa42a38f561c120e1c56f09c902262de853b0b75018610982a30de900ae07685bb030e046a013c5bb1b02046a012c1e703be2fa200dc1e305ce0c22005c37d06890026077811a800f001c004800b139201848008a05005625fc80d883713f2261c6ec8009000e002c0309001140a00ac4bf8027106a27a480d89f90ade009404485b1125a006c82e8a491f8d006e0048007001601848008a05005625fc41b89872012253c81589ed004a250c387898906ce1f9c4c78cc917b607a477b851511ce31b441a89e9004e02244de801b0c22187c4ee894b018211bc184830d209a3fdc1448d84805727240058009000e00ac62a8986805740045028027107a3d4c4f44025a002281401389c9004a27f43f48c550c3a3efa012c089200228140138061131240ac4f6802b004a002c0048007203620dc41a89f9130e27a42b7900909d6253c308861f13ba252c2bb83690182070c3d589f50d86407c1728fd283870024003800b00c240045028837130e40244a7883513d2009c012802b203627e42b784eb0c3e252c1b4902b13da26246fc87d105b61d343b7892d13ea1ca40f486c310de))) (q (ReplayFast.packedGroup 6 0x278426a50bf80d612342d349b7936e037c0328206a17b1c0c1188c1ca1770a3c16f45438a8612ea85cc61520e616a285bc231083a0cfa85acad715ea31c45d450b3872a06fc09d50b18e1e0d443f350af8aee258a7fcc2af05bd3cf67fc8f3c9ac71e6c3648d62a15b035418c50ab8c3e29540818e751bce342c54850a987ba0f6c03550a781ae01aa146c387070a012213bc28d04ed3d461c68f50a14b07d437550a38cb61dc2850c1f3062d39963818e650e0d427e02484e2a13b0f441e7806aa137426c565871d173d426e387872915992fd65d3872915a9016e02d8bf4998b016c6624d4980b63522003c05b000d276602d89d88f0f016c3c3477780b61dda4eac05b13a9273602d89cc9393016c4e4400f80b6003a006c05b0019004602d80108cc7016c331478b80b61e2a3b8c05b0ee1351602d8d449313016c4c4497f80b625fa4b9c05b12e5194e02d8652929f016c4a7404980b60122025c05b0095305e02d8c1680d7016c03550998af215ec60450978f6a12bc38450958d821c3c36d509380b61944326806aa123180c2d5508f82e63ed26dec5e31b7942363f98f229f271b0c7c9508b852a0822844c3831ce93bce02d80111de5421e02d86630f1d335e02d820119761bac2938cd6a10b30a45f2905d0fbe0cc2841cb03042a2e4a6abc05b1aad420614a817b07dd41fe06a838b063104362e485d10c1a043277ac05b00223bd26d1c05b06861c1c6d18702a0fb41f441f8841172d41f65cc8845177941ee41f8843167941e62e580ad021922461fc83ff168222445944ce199c23bda2acc49d0ab2134a83bc2bd04653c9679285bca0eb16a42d68611092141ce02d86570cb601aa838cbc710722e6a837c83b168141b64288b88a0d7016c007800d00222492834c9f11785419e5898837164d418e02d848b1dca1b9c3758a0d0a520a5c035505d842a1c7c37c5059872e1fc227dc54908ca13ea826c109068d29360fa8a4c8337005408740b1833602c25e9c4b90ace2f4a824c82b15e541162f7872708ea1332820c4ad0b9140f61ae8ad8a073085410b81eca06706fc35e42cd859a1f5a434c6c310d140ae16c8452a053068c35d49bd80b61f4c3e882d90ada26f44b98816a04f041c03e50218e9a406e2ab87d084b337b402d825900913bf62a08efc92370ffc175891aa02b0ffc1758334a02703e403e5009905e2bd2801c82d15dd40064188af49fef016c35681bd0ee21f5a7f9c2251a953fc611182609fd7181c2e44fe990622b72761c4751d853f2e11887029f7f0ffc7d8c90b135a20827cbc54f15213d5623a85d70aee1b046b38f0312793d16577882d15e93cc623a85d70aee1b0424f87111e0624f44af8d6710361bca781ccc918da1b6c40585969dff016c2b7861d0fe21adc1cc8397009213ac27484611a793be623a8ec5893e3b0e38889a0887b10f435e4e9195b60bac56c4e85963e07a455e4a15942a2aea058c0b102a9370e39184750bd2370a73ec7110e1a2d4a734c05b001a276204fc1e9013d38de77c8b809c4b150428c85749c0304042e54da19daa36826f5c0c106c24122608c5770baa258c3f184a3094223ec6084dd585c615dc07780c10bb60d3c60188f311f231b466088e30b3218c40134bfb97f6300a6e6c05b001e004400689829b6b12fc6d2c4e709d2147c2494da3833e305a6cbc04704c9365602382629b270af44e84d918216172a4e8c05b13a1190e1b2864286a717941a94d8f86aa3efa193c2e3064d28d639a8a348ef31d5c3bc40f5818203d2350c72b1ea9190e39586a0804b0084012442f8042190a1a9c353085d36260198fb09b0f00847484d7d806239f26b1c71b1cd10c9e1a783269a73337476149ef93de3a1253ac77d14e934ce3928f3093371c4c4cd4ce78e6638da42ac6c910a933663898efe99871c5c7e54c7f8d8631fa652c7b713f9321e1be8ff298c317f479f41d7856a075a139c1d504e5313e0588f96986b139c2a184ea930f016c007800d0022261a60ecd1713852a5605890629387016c0068011001e270a548c05b19b1274600789d0951b229449c4a89870e3802540c63518e929f60ed84690ddd29e64c788e712b929c624585ac94db0bac1984a6987fe390a334c6351bd504ce00981fb136d027e1a58d9480b7027c099805b0cd1027e6d1809e94cb00fc1b5824e94bb074c383409f813e2a2252ac10306f20d0a528c10306fe0d0203bc01301b9016e02d8a7d0ef601da04fc09f1b1d228e01f8ca51af101ee4db8fa70026360203bc077152101e6060834f060d01de03d807900ee216c45142858c363f52140c2850502091a4a9c20b190d251e8088966914735f454a40e3869a07a474b8c6912b9026e110833e8133004c0714097871e186406c8e2080b7016c54a87f3012e2a2402d8a950da6026c04c87d90f5a228a42dc7fd1bad216600981d3136d189e1718330886323945f28e42812f016c04b8a9487cf005c25d4097813e29e44228d92812b082c381405f921624f202ec7b30e05016e02d8a8d013e216a02dc627012a29b42188d6314ca1b4c02d805f00ba251a045c3311986092a02ec09514da1804538809f14f201743138a691ac6299440c8c6f14aa1cac0458d33013602643d587d880bb189c534809514da10c46b18a6510321b4c04f8a790132025c03c807700ba) (q (ReplayFast.packedGroup 6 0x485e118833e9cd71ff483740e38eba038a5e8ce6b168e2f445ad5215863a0c5c1c980de9bbf08546ef51f9a34647e456d521381fe39a2908c0ef1ccd474e73a807a9f0b474c7c285e7168d483e30a8e9ca41b27447348344a417153c25e4ebd9d7a2caa904cb29163a18d458b5207932a2adc6868e98a25744ac5e25205905e2c7275fcebf16d9064e33e81930c5d480e356844ea40305f4035419383261aea8ffc0d72171002e01b8039001547f657a8363168547ee5ba886d155941ee83d8b7b16d2176c559507ba0f62d6c2f38aa2a3f30f145894edd90ca3b720b4c16d02d147de58c8aff16620fd44ee51f595f6359c58351f3893e1b241758962925b05dc49651f185d62c328f7c0ad006d47b61a88369153547ae5be8b6b15e632a455a415382a601f28f4d07d0cf6449a8f3c7fd224d47960fe8316a3c715dc7cd51e18a9a33328efcb1307f22bda8eec1b91f49476e1df83aea3b31734056854aa3af2df45d88d6716ad3a466e88e9084570d0419f8037045639a28eac3ff15f9474e55285e31541471e3db91c6a3a31ff48a051cf96520ffc58751cd96520fdc5a051cb83d22bca8e4c7bb238f0b4c3eb51c58c8a34f28e1d1c30f321e5c5d551c3975a1e6c5da51c18cf2155215bc2b705620a6a8dfcb0506a22ba2755ceab16e546f65be8af3161e268c55a51bb833e39a25cbd1b923762e5c41d8b34a37720e441e8b3ca3732e745e08851168546de56b8af51e3a2ada8dac83710662cf28d9c64b00d546c65b5857716f9396e3108e5aa35f2da45bd8b550bae2da45938bb716f62ebc578857714c21b241728f6c8c9f193c3229070a33b02148ce51ad963203bc54e51ab97722d5c5be8bb119862efa8d4c7fd234f1fdc893507b8be617645524dd596d62df45878af31baa2ad2426c84d17862ef44238b3e909b41ec5a0884d177d46961bc831aa3470efc1dc8adca34342a418c519fa33e2e6c41e8b40a33f20c44178b34a33b021c2145125a24644928cdc2eb1f3546666ab831ca2cf2f148b38bc2a32f3dc4035519597722c3c5d88dd315a93ff65958bbb16da2f0456b8af517662dfc58882e51ff9464e2f185d91689462e8c58b6c9d973b2c57a51918a36118c24749dd95fe2774562518fa1520c728c6cb2715e20b941d6518b96b2175c5bf5189819e02ca8c3d14916262c6457b8b1516422af41a98a9ca30b021c21051838f3620828c0c831130d3a167428ada9adf2ee45878af316fa2ec455a879b134635bc410517f96220d4457a517d893e26828bdc375135512ce2e585c91cd20424259803aa2f32cdc4188ba8a2ef1aa43eb515d810a45728bac461097545ce5dc879b1761448e8918b3d10922e5a5e8c5e916e12f365e68b0d06962cfa5e6cbcd17a145c641a8b96a2df2f045ce884b178944c65e39131178145b624f90aea2d71ff48a34155815e05528b4c9050fc53ff62bb8ffca24f449c764cec9178a459e4168bbca2cb1ff4834515980ce01a41f7506fa2b241bc5e35159a25e45628b1d1631d9320ac7645163978e20cc5df45c18b8212ea8aec1a3033a4574317515f9432457c5d3516185620afc3eb506fa0de2efa897c82d225d457e5dc874f177d45764008ccca2b72f1c8accb43108e2f028abc1a3033a18ba8aad14d01b607dc035415582d60552804d00915cd273e17289ce81c70efc07151538d921bd28a8cb670aee2de28a7cb650d922d8a841d083159141c68999070a29b42a48a5c375062d452658c8577162d44a68948b60a28f1fdc8a0514587163ed28a1cc1514753bbe7778bb6a0d344048345141a28244fe89f8bc3106a2e6a8a0cb9d178a21045e3513da27a44fe415882f173144f65ce8841178944d689a8bbea2772f1c5be866d173544e65d6849f16a541c68388bbea26f366c5d086c9173d44ce8998bc1226b20bc5cb5133905a44c64228b9ca25f2f044188b3ca25b2dfc5ce866916d944ae5bd866d173144a631a8b90871f0c5c18e838f01bd449e5df8bc710662f0a892cbbf168221445cd5123908e211459a5121a242448c55185e116bd448e2ea85db155144865b88b5b0bda2a9283ed07d177e2f0c4258b9aa23f137c88ec51f091d446e2858640a233302419651178e9e44563618f9aa227127c2bb84cd123a22e2888c06700d20fc2887c3fb07fa2f72669c36919a54436109879f0de925f6007897ca217147c29286be9b431b246d05109859e441e2078450a20b20fc881c7f7178d44064f690ff967e20c45e250fd94c22dba28cc47b09ca146423350ad80d642a485650fb83e63fc287cc5252151346e2b78d1aa1ef184483150f585e6223a879c1070ba143c62348c70a1df07f418f50ed8b92172c25c81011cd1424606c9090a1d70aec11950e986fe0d12873c5ff208103762d58a0d01b94396167825aa1c703fc1a250e1896e00ea86fc5f30bde2a8286ec41f20ad435e25c8411081e435a7e9c22906fa3f4a86dc973102d3f4e6d18fd29d9320fc5e0497d801a00444be41ab83563b2286cc41115220dd42078e690685435e00790caa1ab1ed43db8e68a1a72d0c4268bc0a1a31f643e8829305b9433e3c587d4a19b1ecc41450cb896e12e4006803aa19305cc0e0498b80220034007898aa18f210c5d850c58f72364a4ecc9d91051430e43a8044a18305e406f49d98f761ee44ec49e189a2) (ReplayFast.packedGroup 6 0x4a6494f8ed91a6639746c288210ce2221a9a7c99f10214d3696c86c1105a1d745b68b591d7e11d47cd476193fe2a3c5df8ba716ae2df43b08799977e1e645e352e3a5c62ad24c9c75d13254d2e5b68b7f126e2ada9a4c2bf0851470e8e1879517754d1e24f8577268b085495d499193221bca97fc47516b145f6147829106391d862bb84750bae494c8be895f0ec21d7c97f52d9905a2ea289ccb2516f245445a9913915622c2c6f792d91279466e23a919aa6874cf459553418c3a335299fc84516394cf64168b24a66f2ecc4178b92a4af2c841758b750bae2ab41ac80ef1fa227a26c5d3370d82127c7988ac315fa495c55182eb20ba0d646068d8aa57737bc07783592576251299dc8e513394ce64188b2e9f9f0bac7e75337958a2d6c57f8aa508ea17c46db533586ca35b2999c1e9111e2544613533188ea36da67ec47506320c5c05a81db19f94cbe0e980389ecf3d9c562532d97262ecc995c82f17614ca64178b949b6f00fc1ff83591b6d4c9e5ac882f16954c965af9323905e2db2990cbb317624c7e4188b38a5ff31b497f8a60a63b2cc44188b7ea6372dac597931990622db298bc831166d4c5658b8b6515fa2d845618ae10ea6264a283c50712521572989cdc504160cfa8ead1d5162d4bfe97f859aa6232dfc3cd8b76a61f2d943cd8b6ca5bf2ca45ab8ad516824b7c58752fda26e2c845d592fd17614c361478295089d4c2e2ec8b66982717646098ffaa6132df44208b70a60f2c3c982c84116054c0e594884116394c065c9884117614bfe0b29036a5fb2e7c5b18b75169e2c1c3a9847505d6478a97dc56d0c8e38b297cc56d21514bde592883f16514bd65da883f17714bce5d6883f1761368624f8da0a5e30d3457852ef81de0d6419852ed85ca36827d0c0f101763e82750cea116f54bae5978add1af22a7a8c2c08523094a5e2899296a5d30adc21051a18712468296cd15125b22c2a973c2d508914b965948b6b16fa2c3c2bb82eb111d4b8e5b58b7d1f462bca970c7bb082a20a296fc49f25bb377c606905ca5b73bec1df906a93270bac1df8992a5b30bac48552d786ce26fa957cb6b0bb22df253fca7f255e299a4cdc75713354b562d689ab063607dc84943298df20ca444752d385d60eb2968c1bd0d754b3e1ca8450a4c7019493142c1882a0b02966c0fd006d43e63608c25085e1b6a872cadb06d22a72848c2bb08953a768488e9d21f2451210fc21f21c9357e1a88d5ea59705c40b98318818f02940634ff3881e3fca964c81708a606ec4bf4e9d8c323a72963c06b03fa453287ace8d21ea2fb2962c7f720d14b0e20188208333068c0cc52c185c61b040f4834d1ba6163c4af52bf85ca223a7fbc2d30f623fda95ec0ad03ee360295dc8fb06654ae630a8f6aa56f1e0c1f08816930300444c052b5a13a102422752b3897a17222c7ccc911ce163c48549cb99a603044e5898e84b70e240fe825a80170df404d8a0100154ac658e82e515cd4abe049808d14de127c26950458a7a14d482252ad90fa1f7419152ab8602166a953c2d7254d4aa616d83892152112a953c38907b6112a6d8c59f0b2e030c6d852a5872a4a8e0df8452a54306e4625529f8f4a128c3794ef5801a3bd294ec56b0a554a6e3d882d308123fdc227422b86ea12b425490d9140208aa94cc2130f4e34da94bc5170db54a563b98f70a52711dc3b286daa52314e422c528f837e346a487c56f0c0a1ada23cc90f08f14a363228a04a51707a47c952898b2a0c32943c0e5023d4a16254803aa1bf437c55185fb16894a0e86c8340a50315b4035436f86da0dbc54b527f81a616b293ec0fb006d37ee36586f28657178c24f832b1bf549ee570835115f9498e06d92628a1f2184495850e8a6714cc2695271831e49c293cc1af024149de58791cf17fd49d61df82e507553ede3668fb6a4e70d9c1b88a988543084c1505271830e047a287c4d109a6143c2ae526f8ce22082936c50500d526d61f989b4a4d746cc8a05269968a18d45a542c18f760b4c160526796ae127c5be52658f721f5a931d0930b5949861c590ac9de700347794dbd8aee36f28d9c6472365497e3049032a1d3101c874523b881248ea92ec5a70b5a036431548db910e236c164525b90622ee26e7c5c90c12373a92cca451d7948366f3920c9eeb3dd403552259d7e489292bcac3042a2bf292ac831167547062b391c0a4a71b0464e52518f7220a2927c03b006e173a926c7f720e145c64199170a4971ff4838524997a22ca45ab8bb116fa2e6c5878b6b093e19b417590aea48b49145795247871a0c5a922cb5716d62b545d38b9b0c862ad2921cb030c6a2bf290fd21f172949065b38b7916160c9c558523fa47e28c4576523f94623a5c567523d96a22b3c5bb8aed16ca2abc2bb9237138948ee169844ea473467c5e38b9d10922d0a91bc5d70bb62a828dacb690aee2dea6c5cafd1b162a8a869d0d3178a2ef441d8b3ea1a746d48695235909e2f1459f883d1731213e4278837106a2cd2427cb9d109e2d0a919cae103d22b0a918c3c51ad948be0778626a45b15dc6b3522b96122ddc1938aaea45315142a987d6a44f2c241fc8b3aa44b2ecc56b8b5916fe2c445a18353156d488e5d6882d1765472e8e58ad4a4432cdc3a98b3aa43f18d45b2521d974e21045c8521b8ff6449a90cc67d0c5d))))) (q (q (q (ReplayFast.packedGroup 6 0xedc1728b6b16fa15dc5d8825918b2321472d8ad5156a3c7440088e517721b244474c5984b21d845798b7d16d62ec43fe8f5310022d0459483b70aee2ee462c86c9156a4b7c699c6211fa91d8609a82590ec21ff47a98cb1195234948c38a45996234949128a451a662ce45978b3115f22a7c5969347157d34ce6588d2510624892692c2010722352267fcbb317761b247e74ca98c4233fa3b0c2590ffa3d4c3b08e4d190a200498e937519522c4c5978b2d15ba2d0c59d8abf0aee1c7c17286c91a371e6c9a84ca9a6fa4c642bb91a32226400462cc2e51ed2239444786c924b62eea3b0c7fd1ea64c743b0937493270d2c1aa8a988ec33a443f587e906921884400876116262cbc54f8b2d15f22b748d18ed88ec33a443b08b1716562b6c57b894d15391d868d193190ec220c458847618aee444c50a88f311ce3ccc7b48aec8e1b07ec60d443187361faa12cc7fd247104d62188c3104b22e9c5b58bb1165210c434d8b7d026a1ff43868b570e221d840e082eb18aa2c3a386cba70d822ca477f861d177e1fc4386834907020e341cb92e515e634cc56a88e51ce504d612c8b6b165210c43fe906f16fa2e9c5d8813516ae070417582e5161e0a366588af28383175c2bb86c11da904d630e87f1026a070212cc259186210c212cc259051a2e8c3fe92d8851b0964654828d04b2264a5f3c2eb077e0d3c7d549938ffa488a146cc5918aa1b042188c5904b20a3473e89930fe20e341cc8e9122721ff49a649938d8218845f3428d8d8210c462c82590c3a1fc41a4838d072e3a443fe828d1e8a1f8c4c988ef137e2b42654d33d1bc9316612c8e6a97cf44e441687fd1f9d2856175835517cd0a368a8882d1d7d096621887eb06924c5412c83811dfe0e341cb839918623a441468b1f160a2dcc5748aab169a03bc1df84c2851b3a441468a151632452456d8abd153a2c5491b8d8a851b2dd491b828c942b1b0450a8b4715c649145624a158d82349c2bb9237111e242c9b3895111ca245449e895f26ee4a4c62c8a1514fe3ce46209021221e2b0478a8ade851b2dd45758acd155a4dec5a74259886230c421887eb262a09641bd8385070e0a3458f8b1922922b6c55e8a9d0bb6362c4dccf5316290a363f58259051a0e1c1c2837b08624c548d189b9173e2dd45758acd155a15dc2ed82e51b163ef45a78469205926e63f5825906f6468c1c28321262a32a459b89b916e62ba4565857705ca3c744728fcd111d32a63f487eb04b210c430e837b070e4c541a487fd2646400456e425988621fac98a834904b22c8458f914916262bdc3608ca90c420e4c1cd813515b63a4455e9231162932a65898b1916422a746548b150c3a1ff40e04ca98bb611d424f83531bde2af449e839118da32a456d425988621fac98a834904b22e7c59c8b0716ea0ee41fa82eb0aee346c6928c03155a0e6c09a931f1a4e2ecc3fd92fc9a4b23cc4858d9b0ff64da268dcb75069218743108b4f155a11d47d58aeb0722349c92b8acc84b310c43f593150692096459b8b0516e60fd417585771a3634941cd813515962d3424f92dd1f9b20c489b87fb175134961a48b730aee346c55585db01de300c47988f91216238c89b85bd0ff6127c0e08b4c9a3718743108b4d1556127c7e68c0284b334943f441358ade346c35b813509d613a423091c4838315bc35e86b702ea46cc0e08085010609643ed87d90ee61f0a692c6c108621fac98a861d0c42349459887fd10623f3a692c5d30c3a18849bc86c106921a6c3fe8fcf148a4ddc74883911a494dde2bb86c1121623cc4af8c0320422bea98acb6326ee0e041c6839710024c529bec83116554dee2bb8d8b86ca2712692d37b0d8234947e78d8b168a34fc5508afb158215dc17583ff1f5f03bc1ac8fae9c2b0b6c131826503a6422c1048453052e38529bdcb611a822c145558b4d17522b2c2bb83ff268b127c9a2537995360bac9b34fcf9d7e2d645bf8ab71622127c7e75377965e20c43fe8b6ca6eb2ce49b4c83117654d9e3608aa1154a15dc76aced520414c8e17291a326462cc454f900f16594c8e36082e52226030418388e5111e20c475f511390622ada1a5c34b069e2a7a218c7fd086130ae6158d68886310c491c5083a2d237ca6c7c2eb121623cc6c74ed3852a01aa218cc3f0fd60d241cb838107324cb47698b9b17222c745ce8ae715922c0c84189bf07fe10c2769ce9122261fa43058ed2a2274c8c9b3863526d140862bb86c1111a301423a871124a6444c36d8793204105ae1a78c10815f02bc0b580dea6e71c4c7c9537196564814594536f8d8211d47b6536d8a5214843ed5245877e35b2769d24526463b4c9b5c82f16553b4e417936520122ea456b8ed316b14da6748932326ce4da48a48adb1d0a31d454e5367978e2df48e79366a6d34024417936516222b5c1a6934aa6cf3a444ff8a47151e2e9c5878ad522762bcc360834d18214d961df9008a6474c8c5b553638fd60e6431287e8a6c31c7c565535fa64a2daa9aec37b00f54d6e57a8b5915ae190c55b4f6d9eda165a9accba9166e20f45c8535796da4d565af883d165d4d4e1a6836515354d4676a8c9c9db303bc2614993a68620b45d48ad713262c42699cb2913fe291c5478bbf174e2dac56a8bc716fa472c3cc82e50d8215dc72987e3111e257c4d688ef12a2) (q (ReplayFast.packedGroup 6 0x2ca458e87fd26d505ae3fb866b02d646bc3fe903117a2468c17291c522da2d5a8e2c57705ca258c24f9326a35f1fdc5b587fd264905ae3fb866b0ffa4d7c62a912102d6468e5bf8b71105e2df20b5c16b15522e6c58183bf064d05ae17291a313fe2a3c5238bc7156a473c0b58b0ea34715dc172890b105e24f48b2cab710da2c4289cc7fd207f1fdc91c4de59bca2dfa7b5caa9107a2ada4cec3b705ca3da44ce8a968233148c2ba40a7826a2ebc8d187f7026a04648b29139164e0b945bd8b690aee2ebc5e1888f116e2234497899f11ca25b460580a710022ef45938bc3077e2a2c4fd8bb70ea21e546618811207e2d543188ab30c3e3daa053c801014d29f60608f2b14fa0c2a053d13922ca04d45b48b2705ca2dec2bb890b127a22dc4b687e3120a223c472892f02322e945d78a43151627ec5db87fd178a1e6c8d7903f156606fc94786b90d762d5497d85d30ace127c884849b0b7a207433889cf24ea050c053826d04d618bc44584fd08aa217281fc3bf05ca03047d18f1d0616202c31e863f0e8209ec136903ea35f44e48b2813516d22dec17b86310c9646cc7d1878b05b22acc71387d3037e4a3c3e191af057e11a422782950ddd04668b29139026a2c9c3fb81188c5b25bc446411985ca2ebc5e183bf02321ff48b3411996d22dec2bb890b127a2234605888f113a239449781c116aa4a3c2b78ab320f6030478e8f2b1f460c1c1858ad308ee18c431f834903b61b5c31682db0d7603a413281a7007a04628b2c7f722c9470e30f81b70d71459609a9164a3471b248c3c801176d44e609a916a86571c6c19549cb8bde272a7aac7111ea92fee1718bfaa0ff0f7483f512f8e22494a882c7c52209446619780f301e244627e8c5db1fa1397e3d08e5e9e7b175c79e4ce18e26338246dc09111b5373e25b8dce9f9315dc7e45085842a4212889c7132531362e2f88d8a90e717bc439510d8d924432669c5fb19a542ae1bc90aa9bd717b46f549cd84622732884c5d72459096e16a825aa20b1bc48e150c38f063dc2843c2e523b5411e1be9108a05b1c3c3f34e898c123a22810c8332209400629490869d6b0d9c75a4ffd874e49624c9c42b13253f3e2849290979b0bdc5e64fcd86ea34627c2c7e51f093ef640c912e8b83153c2e044598a12116202dc29900b518b66208a8b148627ec0ed81e303d207ac5698bf11b0a0b6c5f68d9709422acc37c86f30b7a03b43164d97872a365a7a2c181028d3c563cf821922a53bfe8fd8b069dab2d6c5978aa3142a2bf2739cb7f16562adc5a18ebf16220bac7d68a149cd74d2c57a4e05a6b62ea22b8c7db1c4e15c26f2cb31107a2dc269fcae715ba20f457a41358fee04d2615c30711474afc47242599c0a2d6a09ac13518621fa43f58259070204d43fe8399072e0e3421583490b62182c8388559a65a3a443e288010ab22f1c5878ad517722d5c38f9277181a374a2acd32d1d2240249928559077e39aa2acd0090ba615644178aa91a7e2e545818ac91e3a1b243cd871f185515665ce8a4b15262adc5ac8bbb16222b5c8db80c10d92085438f803f11d6228c8178ca31a1a302c0f280eb049a156488688da8e331c6438f871715a11c665a987191581377e3b0820104ca098416782389adf2c0c6ef8ac89a9309b42864cff90922e72413c57f104d1d860fd8d48826b1d8461f8134910f149437341358ec231543b081351d2235bc34d900d110e2ca44ff8a8f16d62df45798b0f156a176c1a780ef0ffa2f1c8e78e6717f623cc1dd83bd18da3e8c8f58513206d221e4438cff16f21ff44168b7e99ff221c3fe8cff26863d148068ed51d220efc6f283bf201a2c447398ab708d2176c060834f01de1b9c75d84c30eee18c45ac81bd0c3a1ae276acb6d1cfb20b45b34cff8ffa221c9a187fd110e40344ed8cff2006403474883bf1bcb20b45858ed5156133fe8068ffd19fe286e1cb806293b7276c5b64887a01a3a443fe8801110e2d6c58c8aff15c62dfc55283ff077e03041a7830711ca2f9463789dc910f1ff48068e911bca39f452f8b21162e286c8a48adb15ee2c8c54e8f330bb603041a780ef113e23cc49e811d080a0aa431385bd0112221c10a849f218539f680687fd1bca3a444ed8e7d15d62c1c55683bf1dab0ffc5fd4e7da01a1ff46f289db0aee3a4473e8ad915da2a641ff8f330bb603bc479893d065e16f41a4849f0fe2187456f4e7d8aee40341df8e7d15362c2436487e311de3c746378aba9cfb0efc2bb900d07fe2fec55786c91e6623cc4af8e7d0c3a2a8424f8c6f20ba2a5a73ec7f120b20d244f48a9697f703041a78bfa93b73a445b189db14d6289c5708afd23aa2d949878aa3077e268c1a788f311ea239c4808f33135e02dc61692750afa20840e3826b0cde19c45ef4de59d222cac5b68af5162233fc55b83bf0c3a15bc1a79047126d35be6f287610ffa2f1c89d8801239e2ec45dc8d6f0d9240c49244de58ffa20046f293369ce72db457a8b1117ce2ada6f2c7fd1bca39ae9b58b1c9bcb1ff46f28b71105e2dfa6f2c7611d221ff499285771bca3164417900916062e5455483ff1e6623cc4d14de5973a2bd45dd86350d92223c4978d7b156e31661cc87ea8ec304d412c876116d62df42bb8c5916822df45d88f53196232a45ab8b0f156a34941a98ad498b31d845a08b2915e6) (ReplayFast.packedGroup 6 0x2edc5d2875317854cf6393872915814cde113870887db1b0c1f643538d82251c3f08352a65b2ce454f8b31165a2afc4a38af8a657251c24f87dd1bdd251e24f821506b203bc4a3905ca65312ec94c5327983639e41028069091d4c8e11483852643368c6fa49b7936e26aa98fcb19162e452457b904315394c766a6800ea6333afc96053158e9a1ba2989c54f0aa61c02988cbc117521c8c5ac42b985660abc38142b5856a0ae4381530f96fe2bd458889a3156d4bf623a81e9158148de91b8a60a58b3e4c96252fb8dfe1f522eacb6b173617545be52e5a5322a4460b8702a5bf00e401d8706a5bb01e455452d98022003c92452c59d5a2d42960cb6d16b22bd456b8ab71b162ea2758ceb117394a663838d930e014a1e2a685490e01385638185510e0d0e6e1cd8d94826b427422640f58ab203d433b8805026919ee30e9059201a38520b5c6c90e8103d62ac87e5100a05ac07a8c3f0cf548f6693928716992e8691e8ba0a523383c3c54c01980234cc0255287a6c22e7a93bcb39157e2b7459d92c115f1496e35787e8a4b32df45b58ba716ae2bcc56a8ab50aee362a92bc6a90fd1495614b8208a07f40fc5875253802e39e281fc83115f12fce16592b4950719248374a7b8096099251ec8930dce1474035407985c601e2449c6eb052e1b9a2acc7fd1126310c449903f249a336c63787f7100a10ac2d88c55187e1fac3f483490ab127ce4f98a3d15062fca4f5c9eb146e29ec5f9478f8a521e3a924c03b006e1742922caf3161e0b8c5798b0f156a48c61a78d789bf7040c1c38dfb1ce948b6168922b844a098a6b7cb1d1ade2cd28e2cbb1174e1b048e252238fb61f4415982dca3f71f846c551e98ea62bb28eac10b1cd147163888c26a2f30b44131516da2da2d142f68aa0a2db17a42fb8aa2a0d713a4273851f0ae9400e2c483069fd322ec0f74bad96562db45ce8af505ca381238cc719175a2b343988b4e9e874a1c2e84ea383b64d72739c03f1cbb030481746558caa194c3c381ff0dd137ee548834296eb00dc01c834296c71df46fb4a8980ce01943c74a4580ca080c4a748f1894237ea44cc63f11e1224e3f2880511311e6622982b1089919ee09a867b15ea1fdc579900301ea2b845718aeb026a19e43358c55201a47144008e9115da1b2475140f581ea2c4c09a867b0fee1e6459540f5826a19ec5b188930fee4c8409a867b01ea1b2483781350cf619e46548a89100229145dc40f5826a19ec83781350cf619e46548cb11512291469280f4951318742b787f1198a37b2449c893167241ac09a867b26d1224e5b187f7026a19ec54481350cf62dd4360889296eb2dd409a867b0cd632c472e8e7316822c3c1758fc919522ad2739c57710622be46548a9f0bb6017a72ecca91ce52dd63fb81350cf64c6a5b1c1350cf62bd47f487f715e5226644c916a960f099413082af047122660539139187e1fdc57987fd2011224e8bc8ba687ef2aac582832790da357450a40c59126031202fc2eb00be21b214ec74d0fa503d696f8b7c814f029c0b58b69175e2c9c193867d0cf23bcc1fb80f50d821b245d28bb71e8647a4120c2d30eda1ec43e940f585ca2dec5d78ea112da26943fb867b178a19f433c8ef30cd62f0c8f483bf0aee394c49e910916aa0b9444788e5135a257c14e8a43151627ec169856f1bf21f6c3c987b10e9a20845db88110e820ffc201863d0c7e09a4136888310fe3974463889909464a7c07a86fd0616090410d43f782d6029c193867b25890c9e0b587fd178a1fdc89f416b814e05ac1fb832716421b244008b2293b72ca4595883116250c9e33d866b23aa1fdc4ed8bb1077e2dd45b1866b201a2ab41938c55160d276e3fb82f70d92276c806916ca3ab1fdc33d93210cf61b248ed880123a9476e4008bbaa3ab49545dc43f7814e05ac33d83f7176647548358b6316ea15dc59082e5111e23941df900d155a03046768306a3ab2ce4418906b8fee2ec21fbc0a702d619ec33c867d0cd60fdc59591d50fee2c5c835914916320bdc8ed8b15093e175c8578e910702103c1a0833f01ca0894989871f1579476e59491c52679475659587f719332c4c3ccc83116510fde3fb82e5014e05ac33d86790cd60bdc1fb89db19322df45e385771172242c47189ad22122d5c30e91c50f32208462891cea38b40348e24c9985ee19e433d866b07ee276c1728c9923f615dc45c88e3221247548ed8b52a3ab0b941df861d201a47543f851fb96fe20b45bc51db905a2d628eac2f7072e0e04920882d23a9326617b83f713b640341df82e5238a3a8c5bf8aa518aa200457f931107fe326403c4ea38aee48dc45c896311c6127c7518aa118aa03bc57d51d59d7e32848db51c58c3a15bc82c8e15809237b24edcb5b16d63154400900d13b530061cb8e1520b10fde98d83f715132dfc4ebcb3110622df21fbc57713ae2d045e383f71ca626b4410880122e5275e2bb82e5077e22e444787e311c6239447d910913ae18848e28831165a38d454487f1157e3ff46008af8a38b3a9c5ac49d7a35e20c45968a9f0c3a03044eb8306a35f2d0c7b48ab6a3472cdc7b48aaa82d705ac3fb91a30ffa4cb28d1c6c90ffa1fdc4008bb926522eea8b6cc5510022ee41df922a9bc31f645e8cde10fa505ae0b58b930ffa2ecc3fb932a82d7029c89c87f702d6))) (q (ReplayFast.packedGroup 6 0x2c1c6cb81fd00d607cc1ca804704c604ac1ef839b019604c499793b5043e08e234bc3df0c3e137c26d8e250632119c0658fba8b9f0f7c583839b0c32187c1ca82db0fee25fc96489f90a42199211cc47b0022129c68f412b8736187c31180970256136c83e82db228233dc6ed84e6843f09442e7823882570e6c6878131160e1a5c10f80870c3e188c09584e71b2e0c541624d0f960e1a5c10f80870736187c3118097072a011c877812b0abe139c2728cf71a552c1e04b839501aa06ec7054697812e011c1ca81b5026e020c1cd861f0c4604ac6cb84e7062a173e2088dc889cf0e54023903504c5087e1cd861f0c460e54023821f0196003487782cf04c6364c83e856b0faa149c272421f808e0e5410f839b0c3e188c83e8039872a011c9b0806b072a011c16d856b1b2a139423d80388737025c1ca8047027a34746878e31019606d434b839b043e173c58384e7160e0e6c04b8e31036a4a62273cded09ce41ac28f936100d52c1e04b8e31008e0e5409e80cb073606d410f803b0956004464382cf160e098c18a8a91025d173e2e784a9249d0e6e71a839b012e011c1ca813d0196347483e8395008e0b6c2b282631b2e13a40e984a700711a5e0238e410d2d34465c78b8d105a2e2234bc0971c6206d40238395027a032c68e8693043e4a1402380971c6206d468e8696843f07cc10f800e8d2f1734349c6930ffa1a5a1cdc047072a025c09e80cb01b2343c07c8fbb07be38c40da8db5094e0044167839b1b2a0aec688439b812e011c1ca813d0196036468780f91f7638c40da84a700220b3c68e8e21082a2a441cd8d23830a2ef46918b989c43025c7188047072a04f406580d91a1e03e47dd81b5094e004416783df025d36d60238395012e04f406580d91a1e03e47dd8db500d6377e0fe82d51b2d36d623d84e69b4b1a3c2e44d0f872a03540dd8e2097d3096c035438f87be1132093c57716dd03e60f983df071d025e07c8127072a011c5f48085020203fc0da8ddf012e343c00b8db49a1f049c1ca8be9036a388407c80ff008e067c583831508992fa607c8127072a011c6878e21276606fc6358be91cd212b472084a70aa24ebc00980fb1a3208e4131843f105245025f4c127276603e41ca8047059e365c13181f3044a2fa407e84a90b8e4922687c0f9024e0e5402380d9019603540918d0f23de4b9c27384a7095239a408982cf2455343e00b81f30ec2343c00793af095a3692973d1ef08f642a403582d5276d03e60938395008e4f0407c8e69095e4ecc27480cb0a8e339466e811281f30e5402390fb024e03e40cf81b500fa388425580d509d2139c28f90a925ce01aa9e0c227059e098a9dec2510e0d423e2578d1f8abe1392095c2db20f9049e1ca86230c3e049c0958d1f1896423a68fd3bd072a04ac30f862307be41f416d8d1f1b2a32cc20b8a90a77f0e5468c53bd824e187c3118395277734648a053b99c6e2e329dbd3b504c6112419e8238a76b021c04182cf04c62a4422453b3872a011c71084e909ce06ec28f90efa15243bc0354be98472021c0418be8a75f00dc08981f304420982847cd1920f934ae29387db224d2fa625f80150225292620a8450941b187c83e4519895614621aac5470aa61af2051c0a302c62fa2142c2850c2e122c506428581b6019484782850b5241cc1aa4285850a32c4588435581b601940339239000e198c5244285850a2adc2c18d2b01de423c5a183550c262e740d685d316b21fac1c88ad7007e047c44e8be5142a378a847c38d1c7d0a16142804d01b60e4c30d908f02810ace9d886e7010e0acc9d787d0a7631b9c71387db275f137c73b53ad8b96040496c53ab900a2e3a9d4c42f0b354b3e07a8b1aa2e31ff458d516f87e606fc9674185a2e245ba0c1c18503060cba97fcb6d25fe2ea2396c72d16d14e9e57c8b37153e0bac69853a58d86466a9d1c2930532113a9d0ca9d00f22b6a9cfc64b23664e760ff894ea737076c53253998d862cda9cbc1b5259d4e560089328a727119425d53918c5a1cfa698cb31167634c4601538f96e22c0c5ca8b3515522e441758a151a631b0c7d6425996b62c5c57e82591a623b529c6c8e30b793fd63bf87d49adf04047fa4b939ade2e4a96cc00d25b14d2e10a824ca06b365c0e9823895df2c2c1a88aee8f1f1b9c449878e9eb321fc3678f58875f2fb442e8d85115609a41dd8147075d18ce3198d849c9f393c0a34a21806600bc81a8a2a938f28844e38ad28e431c845de8ba30e4e2d4a390c72126962d52396cb5508ea2e92086c01502191c86390872c821b12a4086497592ea1ea29c5c94f03fe01aa44dc02f11354e262258451213a42a414c817307e139ee1da8e7a969f4d6c5a793878e4e2e7a097c44f025e112a9c2c28f0fa94e0e118805ca7031e2c67d537f8706011c916439f808e37b20f8c1f104be098416a839ea6fb2e9c6798bb0a45f2df455a8af3161e0da49174bcf979a2f3c578503da3da40f454c537b83fe0972718c3951c614de60fd86eca6ef2efc57783bf16494dd65dc86c3174d4da62558466a6cf01242724cf196ae2df46788ba6a18f302c4ca8cd29e87431c59c44c7892a131c7a14e1f85aa387a9b0c2d703fa09929afc04b04bd4d760fc86e8a6b71c3c38d8b4ca69b0b4c6f0472d8e5a2d329a5c723174937260da8dc8a68f) (q (ReplayFast.packedGroup 6 0x324465880df1fc10f565988577274d0c765ac92ff15ae3afc5dd8b2b1752290439582eb2229049e09388f313ae326476a8df305d615dc8b44127920237cc4ed40df9d2a1fac1a487e90c2632446588c31195230fc00981110e021c1c3d987b51b26082c09383ef07aa19f4402842301be0c741da91590262307c0a18ca7196f3af47fe91de994f329c48ccaf912322c42653c33311e6240496989da983f19f431786b103492fae71c8b0e8667390c8d6833281bf02bc06f817103490f5608387e90c2630fc6548c910fd6004c1f78c310c3a174c40383d514b302d437fc9d30dfd29065208bc693a72e0c5c68753170d24ee5088b6e91232d5c23a8ba68dff052c219cb8316ba2b1c5c3843316911a7e23a8d7087ab0c748cc83d50d3d0fbe1f7831d07ca001c34fc56d24450fbe18880df02f2205a093c7b30f261fac1a487e90c2618742e98c91196230c46548107187e1d343e483ef0ff21fdc4bf8781000e197c0d9831d0d7602d4335812716862c445bf8ebf156e0c9c5954127824e2cbc57e8b5b15462c5c175814b1275049e09386ff1ffa20844d788f50d3e2c145848abb08662bea37fcb1f162a2af459184338d8611d43958d7087df004c7d9921505320fbc1d388051bc6275c4358b57156a2b545878b6b11222e9c39580ef08ea3f441994107820e005c0fd87e9086618743098c1a886710cc38087b3020e07ec374877b187e48e2219c10703f61bac6928d4d002e30fc3f484d91836331c2a184bb03271ed4868414b824e2d72083c107187e32c464887e91fc2118425584b50dce1dec0a586131cee0f5c86887b32471052e0838c9119623f843f584610dd61b9c3c5877b0e9a0c3c1898f0f096a1194255849506921fa42e98d431a021b4c61f82f70c4a1bfc38187b30f6e1f249ca81b30326201c0a5817d0c6226cc5ac8bc7168642d45888b7f1d7e2adc01f8def01de24f44a28c9b114a2044219811e8327192c0c949b3971a21ae4188b328dff041c6488cb11fc212ac68087e91a86189423086e70ef612543698c3f05ee082c11986ff05760f5c92b882910d620145c78b6f16022d745638b3316922a9c09383f9257521ae4358b59216a2c445bf8ebf156e3af495d486b93ae21ac81f491990622c3a435c91910622a7c5968b13157e2cbc7fe886a92332d5c55a8ad516d64734435c57725751d7e54e8b1516322af48a492ba8d3f3ff472141079a4a041c65887e91fc21d7c30b861d09b2398c34f475f8a8612ec1eb82331c291a7e6928cb11fc21fa46808107187e189426d83d70466017491c43d7857234ea083d2df1a121d7c0839299001a364c25882b9186237821d9c3d70765041e6848d25148a30fc041810705ba1a7c429886b19ba39dc867475fa5be1c0c38387b72196041c429886b0f161d7a435c1492311214e3418cb68ebf12c46848d25148a30fc73b92228ebb181c91c46e3951a048234fc1070dfe08cc87981a3194d18de581883d15f118ce8f2806a8bd316ac06e80ad002a307c90585cc86bf186c3f6409f97520bdc260886b126625545498a4b14062db497f809f178a1c9c2f787e722fe0da455b85e90b360d7c18180c301761b7c7568fdf0ebe29622f4cb6d126625545498a4b14061f7475f8c27171e078c0f5830319a23a342cf8b9d0c6e4a5c6c2435f8bde21ac39387e706ce0da44e9842b123224cc4aa8a4b1406166c2cb830301761b7c7568ec7101621dc4d9804110a61a7c26a409f89824bfc5b68ba91266027c1af8b9d0bd207a40f181eb15ae1b8c5b68a931496280c75f8e8d0fd2183c55b80c11b9618dc31945e992662ea45b684c125fe027c1af8b9d0bd223a44aa8c271a6a2b5c37187e11d7e1fa43078ab719da35e2371c59b018210c455b45e98fba1b0c2cb8bbb0c6a37221afc5e909822db45d482f712aa0d7c5a18c0115ae40340f48d351d5e4b022f4c09f09824bfc5b68ba9126625545498a4b14062f0498885e9178e4ab43ae86db0dc61f7436386c503d62fac2cd4dc98fea2f1a2f4c95516da2ea463f8e56813f2db42f88ab70bd22e74260918b0ba62ea4474809f19b6348e6918b42813f396c66d8fd516222d0c04f8ad693a70bdc39385ef23fa1f9a1afcd2309824bfc5b68ba9085623a44aa89d31a662b5c1af81e91a6a3e7461349d391d224cc55b91af018217c44e94db581ea2e3a695c0c10be2166a691c3c5076e2f1c3fc8b2a9a3f2c445d982150c4d3476101806a9a1f0acc2b888170fd60a3c12b844105b92c1e0e98e64941b1dec67d4697a7562caa2e7c499093a2f7a23fd16d169617c4554439b8da2242a11cc4d9091e12ec2d18dbe843f1194098d28709f904ae255847f09c903e603587871bed025e023839527820b6c6408d9713a206d404b829508a5025e023803905b60e546408d970446025c0da806b272e114c0cf8177026d025e03380690ad60824244878b25f6139201cc395008e025c58380f9278243ec6ef806b02560b6c6408d97026227440da8137019600e4255932e826315ac84787b50a4e1f52095c39b0c4628345838ddf00d603e41ca804721f60e6c2e78697277e032c7dd84ab08f6139207cc12b0b9e0f7c583839b0c32187c3118395008e087c16a82cf00d64efc065813101f23eec11c8d23082e113210fc12b07be0e540238263043e3f3484884e6843f) (ReplayFast.packedGroup 6 0x2dba1e5c6c30ff62aba199c14b103232dc6e887e5224239141e58de526ae0ccc31b834b1382327c50f8a6316722cd43608c10993f20647e48f6a86672064722814b0fd60d241998aa7166a3f245814c5f954a2b145a38b5b1b162dca60fc7fd1711305e5c18725158d30363fe8b8a86f30de473a40fd9a1217242e580fd02024c7487049f18d0220a24c5c61f008e3ea248cc9191315037625e8c3d002a03724c5c98b13e12dd63bd8cba93a3074c119498b8fee2cca4c3cdd3181a00a24c2cce5149a08a45ea8c17033e0d0a348c6910d1e00324c1c02f0062189c50b438f87160e3a4c0c395193d25f63fb8b0092971cc46518d0d119e317c268492581ea2cca484cf6900f22be242dc41f00190fde17b83b7060a0fdc4ce92328a970bdc59b8b2f03d215dc65092ea87ef468c5b043cb96e62cdc1fb8b1e8657149c2d342a188ea2a82144c7fd170900ee394928a806b0c24182816305120f2a014c35b042a29a200cc7df05ce0ba442e8d7d11161e9c37a4011931a2f9410a835b132a302c38e86f50fbe0cc4196818d0d961bec7938d0519460cac07780f11b122fb479b82a0801f334c0608028801b00ec6eb80191de60044007800d1056414200cc011001e003401a801910b625f441690188077216c4be40358022003c006898310b625f48c0885b13a20044007800d006a320c01d8c3f1df500ee01d88051bad109e10a834d05c603bc9958d5d0c4d00ee21389851dea0d3417182f712fa003c008800d124a0ffc01d854b1cb2262c4a589a311e6239c48487f71b9a4b6c18380b5183e20bc4c0403b80762dd2213c987084d2dd607a8dd6930f0e045ba4427930e216c4be84270ff23af2213ce6913a2109c1a3454b8c02152a01dc00f0022003401d89d10e0d3cb630e8fa896eb0044007800d16e93c962c983089e3715bc2714ed58c223cb24c1c9830fee375a75fc57d0d9e242a75ec8311b993ade07285ca9d5b3ab45cd4eaf8ffa2e32756c69b247130860d08c21021d39de28f85250d75398e30a8ede9cb725fc06d8c609caf2db431a8bc69c73040407e931d006d2f461eb82b90f6e2f4271ac5c703424a62712c70120ee1c1a710c8491701382e75b8cdd020243526fbc7e106d20c1a526cbd5096e08a470a8ce5209a4b7c6f88a4d23a90c9e5888b7f16da2adc5a18b2b0bb60c9a6f6c55109d1377e39487e7182a3e4a6ecca730ffa2a4a698c66d19a32c44654c7fd1601329e38084b719ba34e40e98253264d307e3098f6494bb1ff455349b7968624663fe8b32902b29043c1c7fd13a51d7e13583aa8dab2ca44028b8c87df425c73440ad935602b44db41939922064a1f2c8052771064e31880df187e0fbc1f281930ffa2e345c087fd0d17212459941938c620fbc1f28192886711847f043e5820e30fc3f587e90c2e10cc1f28311102a001c911851f0b5910ce40b878312fe1e0406d85ad0daa005c24843ef81be30fc1f7843303261fdc5c7883d166510ce3fe87f327710fbe06f83ef08471ff45c043f9a71e2c721f7c0df03261fdc5c043d583261fdc06f8c3f07732ccc5c0883d171d0cce5538cb7163644841998af916862cc49d382eb1d2a125434543339c8a37941938b00832730fc06f923882232dc42bb8b5e81bf041c61f8ca9186232443f487eb0ba6187430980df002a005c0c981110fee1fd40a583ef0e9a1e0c40a86d5063b02d421942bb96e62b1457f8b471d561cac8cd4111986232c464880df002e0aec7f084950fd60d243f486130c3a174c6548c3f02221eac381820b1002200c580814b196e0c7419988f911c6275c50885bc863b2d645888b7f15ae4aec55b4111986232c464880df002e0aec3f486130c3a041c0888b11063a0c4e1d38de285771ecc381823305760f5c92b8828824f3afc3fe814a8223041c3f486130fd60d246588c31195230fc40c8313100a246408891b12672452440c8cb7077104463f48613187e32c464880df002e3f8424a8313100a32a42e98c3104b2041c30e830f1032108c0c984b508ca005408887eb06920f543db83f90022307c0a1814d024e0ed490a43d5903232dc7f084950e06082c1dc875e862730c465881070fd2184c64880df002e3f8424a87eb069218742e98ca9187e052c18783d5020e32a46188cb119221fa430e861301be005c7f084951032115461f89190ba6052c1878b5d17062d24189893d13ae37bc553431388ea332463682ef064643f431f8a2f14e62b1c4e980250dc10c3e5ab8ab515aa2c3c5b58b7d174e224401f8def0e563c6c268419381be32c464880171fc212d424a8ca91862005408887eb06921fa4309861d0ba6041c61f830f0626081c8be82970fa61f6c3d987b70f56155c92b86af0d6a004440b8193100a052c2e98b5d17062dbc5a48ac71422329a1fcd37507ab0f5458286c316110f563ef83f910620f521fcd22707f24e621eaca9f1a622cda0c9c423196e06940a181930fba4dd412c8919063a33441dcc83107a9064e65b819314ba37641dc831c9bb32be46ec8b0e877333441ea83b9156a2df46e4c5771b1d334658f8b1516322af48a491ad194f1cac23a8f2487730ee41ea4a5d9232049c18e4193965e2dac57e8b6d162e0ee409340df8fd218746488c31187e064c06f8a5d1962324461f8c310fd218747f081938976150c043819281bf)))) (q (q (ReplayFast.packedGroup 6 0x2afc5988b1305ca152a5fcc08501061f0a5d6c0070c0e1fcc5d6499d8d862cec41e8b949147228c4ce4b93957a0b9455c4aeb952e2b0c562900f1571295654f8add1b162cba059c0b300f9289657b93a1162d27369d38b1292873b345744333829639145728333064d137e20b844e87db0b9458b8d8b1539041659582e515e900de082803687d3182c2d88b9515ce2b245a58d41166a0fb458e42579d22095c16ecb5d15ca2e0c5538b491de62b1a159cb9d1c0a2db212bcad9160a2aec5818ea915f6190c57e405f907a2e4a00ac3ff2305001e3f482dd0ba600543bd86e9051e076c37384690fee1fd43f987f9000e1fac1a48257040a0acc00b83810732110474888170c6216846a3860b07d239140a584df00be3db44a18aed0d922baa02fcb1716b62bf48a7805e928731d45fc8b0289bf2a8c5578aad0d923db216ec0150ef61ba414786e70c26279440b80070fd6095c22082052446005c88f40158ef61fd43ed87d305ba020c3db82bf057a1fdc37386e908d2076c3fc80070fd61fa41a485d3276230c430986210d5e052c88f8817002a0ed408783471d222b9418288e511da223c63e914f1bba166a16ec77b1c4e1f4c3ed87f50dce1fcc00387e90f86137c9d886130d5e0b72157c2bd055e1f4a159d3b105661ba23c8c60b09623c5c2a9903e86df29540818de713990b1629482970ee21e2c3c840cfa3ca41fc1b78abf01f638ec1a48c2115ae20ac4198ad515a20f7c68c8317058a0b644f28b7512fe1dec3e792cb25a2033c54286bf144a0d0a162c3df062e3464162844b128606e486c897f0ace2dd468787d713ca43046eb92bc984341fc1b78abf1c7603ec1a4817315a220fc90a417388260cfc0b99189105243343dc8d93046a06e40e98451229a01ec3e686570d7505ce2098cf705a64b848838f0508961a0435686ab02e61a9c8e48c210f163f847d3507fa3be2afc41b884320fd48563f98ad4a3bf03ec8ef8ac924162b5c415883315aa3f74568520b8ffa2b1a524c2d3149103ee07d91e4a0572b3c3a98aca9c9340ac4f240fb95720da454b8e49037e391c1a480fb15ae20ac4198ad515a2441c6f3800d0ace40ac4f2920b0d7540ae1f0902aa41719e456351fd902e10dc914510785a6441a4ecc88f12a224bc61383030b3503ee0df841308a21fcc56a883f15a20b4c6f38341001a03ec34289d8a3cb2b248efc841106a41fe56a87f315ad3f760df838b07be114c83f82d912fe27945ba4d43837e187c35f42a185422a8a687c659102d2dd61ef8816923703bc1ac891b10d925c61c882011976099414982011fb91c3600b870c89b303d45c643e98dd21b9c3f48f5309b24ec438393bd051e25c410242dd85ba1fac3f4877b0dce1ba43fc881707d2343c24791df08c2094c38342dd8fd61fa43bd86e718aa479463793632762350c2208d47102d0ace159828f05b9001e5ba877b187e1fa4522800727620acc16e400793ca488c40b856d000d4476067807c89af135c88e51e58ef61ba462a8c3f18de26f46188f530f6e274470a51df8ef61ba481d8f531862037c3f5839d1c2a08bc1028295051e205c92d87daa3131a148c4519ba3362db28d6ce790fd60e747538e25264e12d48ba51a3841638528d0c4611c49466e3fe8b5ca3331db437442df889a114c15882dea3131a1c0064cdf8976150c66f51818a9e45f60d0800ca2d34e3445c512da25a0df45a18385178a210c8acd08d178d44b61149320a1c70e0c8714e65802e399270ace150e0e39948ba925292e3005c009932f0dd11ec63d787b100191f06009886712e215443e051158c22181409350ff832e06541a350fda3662e2a7d6c2eb1f5a390a87dcb81105e2e3a821c1a300193f961e28fe497f32b9c5b88aa91f462fe482150f3a0da2cca86fcb8110a22cca86acb33107a2e02068c0d100f9433e1719230a193105c20a800ca17f10e486450a58916429285ac4ab212311f42705077a1fe2f0a835cab10bce2de2828c4b7209b172433f903f8b9a38d42e450359f0a2dec55985e516a940a683990bea0331ba43738203091a01aa7fec0db0cb616a269ecd3d0d6d3f362e98fcd20f617242e681a11fa13f9e4f286be9fc30a5c1034fd1a6264a627e6d07b09623f2686f8ab316d217c45aa4fbb881600327d4c06b0cca0b549524f6b956e0d745884dc18346370203fc3890102149c28e85230a5249fc03f83df062e3ed40f9807d26d2119c02584b521c24f040068c71187e4972638c1b9205211323a4c833171101fe04085270a5249fc638838900fe088c0f981d90c661e243a487028c670b6c12e407f80fe02042938c710a3a0e2403e93691ed6036418a804b18de3f9c7d4407f87120c6418b80d303e618cc03ec07d00fd18ce61f80810a4e31c41c48fb50a3a4da429485a70632034c18b81f308ce438402593c1096a00343198fa9a4361e227cec8af035d18ce1c487eb254218aa040c3891c7e42a4319407f810201fc0064f6b87120c648d0805b0a4e16b27b4d0730d7d3cde4008b8e9df74274205844e9c6306fc30f8e309deb08a47c44ef3818217c40f4834d05c635e463486a09d7b0d346b64e758b062024896893911de450417283bf05ee316463791b69cd320ac5c74dd78f6e1ed40064d5d8d761ae42b78628993f3c049378bdc982325cc22646378ffa) (q (ReplayFast.packedGroup 6 0x5263f2818481a71ff4810407d81a601f2084c14900f90386084807c8193032403e40cd819a01f2065c0cb00f9027604e807c8027004c070410f8026043a089c013022539b620f8a909cbf1c7456845638ac612b42704e5781ae196c24585ae9c9b211c5c44e3ba48a2daa704cb81108a2e22702c8010ff62e3a6fdc7e90c3a41c26f2c1bd1eb911fe8b6847f16bd377677f91f50b76359c0778aa0943b287454f8abf06b22be26e4c1fb03b12ce659c8b31153e2afc57c93451659363e61f906e9ae72f1c5948b0f16fa2b5448d8ab4855b114c156844c9a7f395c5ce4d318c6a35ea0a7c14f00f934ae3b0911d06311ef600687bd1839342e3028d0a9a4714a4226844b02ea0a4c03548698e5221a2156c2b1217500461ad8995131a00446058be51a0a421482e80f30fba1f7c7db8ed1055a222a65dc07f1975346e02690169a3303648d24d01842a0d343898f4a98bf307c5e04b3d983e317c5e08b3d106232de79a8bbe98bf307c5e08f35201a44d2610c2e303d23ae25d6ce4d17592fde206844c975b1fa42188ea70c3634048d68e6d1c29280600b84b71c490e1e1c3860f1cfe2f5c5fb8a0117592fde3078bd7097239fc0d18dfa975b43842e38df09743068c9724b9383b63e525a2ca110fee2c8e3fe907120de184c82c4aff98de28443f4861322712bae6eb870886970d2c54d8ad906c22be256fc26304c2399416b8208955b2c0c6988afe942331bc50887fd0fee34cc91c47918f223372508cc6f0ffa28443fb8c312471284664880f50ffa20143fb8aad009628441c282291f2a3544732828f0411284698d8a1115ba2bd456d8a9912862b8c6e48ad8942332dc5088b2b156e2f1c97f8b7f17ce2c42508ca111932275c41883bf165e2a7c5fd8af8955b1ff43fb8a559ea648e2508cab526ea2ca48d88b7d1682363c5874a09a2be2e9c9ba8b6b156a2efc8d88b7d15e62d5c44885db1ae527763fe924c8ccb336c33249c597762cac0938b1105d627065e0931117524bfc88b499d95ce2e445a58ebd1605264e25b870092a70fcc5ff48a3800e48e2358cb17153a2c5455e8d8b163d19960038b968a9721445c0434b93260d2c56e43f9844630ba1fbc2e511710fd67218b1a87db2a5c23a8d2a87731ac472443938cba25ca199c3f51f590c9e6348d7883a3083c0e842dd80d2019433292b684af1f843ee8b49158e2a9c58089471709092e3d887d6835344dc485405f85ba2c02003c7f70fd2017c309800718de095a003c7f70fe61fa402f86130fd6001c1c683b8800f1fdc0038ae51706001c3fc87f50fd2174c02f86010c361fdc3f986131c8a1fac1938381211a06a43ee8eab0d86152a0d4c7e900be180430d87f70fe6184c3f58327070242343fc861706921fd43f28b0116363a4472283ff03522a945a38ac50e5600fc0f4833311e6092c4ee43339992239c36f86dd061211a43a680b50b5a198c33082d90ae1092e46589ad0496254c41041a99d22174c4e08e45154e0ffc2e98f0901de23cc47c88f5170e2e045048ac7145e29cc66488e7198226bc395803f03d21de46c6811f104206a472f43278fd2017c30987f704af4354846405f8fd2174c3f587f50ff21fdc3f9800704ae18841c983990c1e188c1c384311c8a4d640a59357211a2c6c4ce8cb71d2234fc6f28e53064e23cc91e805f24ed0c9e4ce8fb11c1242ba12bc7e90ba61fac3fc87f70fe6001c193825706f632441ea923d171e2e0c5a48ac7154e2c6c5ae8b0126622e1212bc7e90666181c19387eb0ff21fdc3f9800707ee2eb412b87e115ca2e0c5c08b49158e2a9c3218b5c84af0fb41c0825687db2e0c9aa8b8116922b1c5728aa707da190a1fbcc6f07710cce19387eb06921fe43fb87f3000e052c19983f715ea2dfc0828ab716da4bfc9608fab18de348a1fbc3330fee052c3f583490fea1fe43f9800707ee31bc6428e91196e2b944e683f911462d6c58c8eab01820edc4478bf69147052c5c38b0111462c6a1fcc7f7154d0fde19987f702960c9c3f583490fea1fe40038ba107ee2a645518aab152e2a841f686c30e564cca1fbc007064e1fdc0a583330c4a1fac1a487f517421fa42e987f906a60fdc1c08e911692228c1fc8b0491473c244798b231215189662f8ae287f32b6455d8d8b15f90fde00387f90fd60d243f485d3064e1fdc0a5833306a61fd45d083f7169a2b7c5a28b2d0d86228a1fbc0070fee2e0c00387f90fd60d243f485d3064e1fdc0a5833306a60fdc55f8ab917260edc57543f78fd60d2419980070fea0c9c5d086c30ff21fa42e987f702960d4c52a83f715c24afc99d43f78fee052c1998d8b15c90d4e56d8b17163e2af44e28b1486671fdc0a583270fd218943f583490fea1fe43f9800706f6037c648897d071a32dc89b923d244a273419983f716322c7c55e8b1506a62c821fbc2eb1b1e242c47991f686672a745528aaf15422ab41758d1a864f1fa43f583490fea1fe43fb87f3000e182c7a9814b1c8a0ccc1bd838d196e0c9c4e6883d07f10cce7a987e90c16174c3f587f50ff21fdc3f9800706660fdc84643339ea61fa43058c6f190a0cca1fbce4502960d241fb838118422dbc74888b911c628442dd4c2182963aac2a58b238d862e0a2a5cb0916462b3c48d8aae87ef4d644ce854b10322c6c69f814b05ca32841fb454b95ba) (ReplayFast.packedGroup 6 0x3f160dc87cd0ada3bea343c6871f893fae404867b14823fac62a8809203719ec80d50859062290283fc33d0e15417633f904b8d060032817c809102b20ac40a4b258f6a2c923c1c7831995406e5208f2d906248826d1d35b270d1a26346868900192e7e3e98e270f851e0e404835f0cf720243c1435f905e29021a9c3531012368c3098cd510120d7c50c861320b201248158f8317d635ec5cf874d1eba331c1bc8427051a15bc796867b0aa21f421afc7e510124d1c1af8399262e20525f7c8091b450d7e404835f268d2dde16c90728973239c1df82e51d7e2fbc183439b9bae412c71c43538736403462b8d7b06a63d4c146435386de286406f8f5d1012130460084b906a6214e40289d28973202411e8379077e0b94405893687372864404874d1f6a0e6c25c8e3910a617145bb87e9268d2dde50c874d073612e471c8fb510123f145bb4853901228647e28a4110a63fae41593469f8b105c866439b90121d3450c8fb51fd64d1c1cd85d09f6b19fc3418e38873728643a6839b034219fc71c439b94321d341cd87b520950e6e50c874d073638e66eb800d05a61f4a1cdca191012067c8668b7685db0bb41cd41f383e618ca6e6c5cd0b9204047e84d19896e12e471c4cf19bae1f52665cccb172108f63c1823c99971d4c5ca423d847a33b49a38b7790562902279c61f1f490de65bb875316e50d7e1af8da286df2d943a98b60851b2d443a98b4c847b40bc146834926ea2e9c56a823d15e6472c1b3934720622d5c1af872b16d622446138959180a31f466d8b6b16fa46c42eb859b05fa223211ecad5069208f45f5835b1f8908f68af8349051a40bc3f58783047a4a0c07f8dcd220e06fc8a04245881e1044006423d847a1e0c146902f22be0d243f582450aa64a3c8a04245a2be15943a687d0847b08f43c18bc6847b0a34817915f06921fac11e82451bce375c9a393750e9a0dbc90b8c8d067e0034117927d096a20648a0902f0692457c67484f32382274a1b7cb5716fa178c6f38dd717ea0d245d387eb21b244fc2b387d7086e3ed45b591b119f909161b789d2847b01341a4828d205e1fac11e83791aca104c8a0423d9762457c1a4828d174e1fac5ab934717ea2b549ba874d16fa178c11e8b6b1a3203640ed82451dee11a496a89d2848b2d5c5be849f12a22564614891d19e2327412187932036134a11ecbb116ae2df424f8ba711220914678823d0486332c8e2424592be2594664891d1dee0914268502f8692417456a902f168141761a4902b20ba40bc59b505da0560d243a98b3b205f0db47e2c7eb268d368e07a89d2851b0a348158d7b06d64884146902b1af60dc49a38da318aa2faa7aed1e915d10a366d18beb15aa2ad41b8934706ca0a326d1cda315aa0d6455a4da3a0560d646bdcaaf0ea62aaa674d0a9089a112c0de8c9985b201aa5ebd18910512e4e175835b10d12c962b287d0855f1ecc3748703055e2742590c5fd0972172226fc1b909bd2c6681991c923112c5e3bf8cfa9627368c19f4af78c122f5a3d2c7a518b52b6e0df8980944b0b649d187da93b73fec2cb8ed71f8926e62b783d71bae30724c2c38513091ac68338ce906a71fa459283530c1645245908623153a187458e8b1713b62c4c61f8adb1af624e4452892f1a0a030458c85d318aa1fac57b931f06921a74004435386a6188462c8c9886a7001c5948b25162e2c844dc8a9d00963d7406f860715b62c648a48fa3127223bc1a986b118022c4c8fc8ea9172628921a9c9b91eba037c56d8b21153a2c9458b860716323e8c49989a5127223bc0038b2906a62c4c8fc8ea91022076c98a43539eba181c58c89b901be2c941a98b169ebb2c6c3fe8f5c98670dec117833f18663ede0cf810e96432c8458b8b2598ae2c7483f8b25000e3edc5944f5d800e4dc2738c1d304092c862c18b210d3641749044da79b4e256a590cf5d187e2c82674cb2516361ff44168b2a964326e47ae8b1d1626037c5908b2492970dac01f8ca3129639c467440b981d202e4546c59b151a0472590c84716521fcc5904f5d963a3d746188b189ebb3d4c3f486211eba2c4c1a9cc5515b62a740608b150bae15dc2d8858315ee3a440778adb069e2c544dc8c6f157a0d4c7a5c03f234640ba64ccb1313b7276c58e4b2190762caa4dcd1711371276e42488511e9517a623485e893734b3c5908b2b210a001c59490af13b62bdc4178c99163a184c82c8abd1cb226e466a8ada93732c6454e84271371276e842800716522cac96789db1f0648124edd085000e276a857ccc7259d42169a190669e973d2c594507fa67e419e594905d8fee2c6a826c1e31f2a3e6281fc1bf06fe1142810c5d712b231f4530501786fa112a807d2d1037a154c0cc844f057e00327f2ccf90ef625cc374881703fe27927dbd17126d53e9e23a8f2a9f430ba405d83089f2b1f743f0858e9ebb3d748b88b2a9ebb10ac64c906710763d2e0038b24918f231c10e47778eee406279ac18b0322463278bc5ff20c53c260dc86ba8ebf0bac42e8d991116443c3af4eff896218148264ed1806e04240594ecd8c2a16a476f80cc8d4f195c83986a717e53af63048e7e8dc71b8c2cc4db78e2236da187d1b1061d37762d88ddc8147007c051400f8be6003a219c01708653aae1718fa0930f1c744c34ea986c23f920c2c6591409))) (q (ReplayFast.packedGroup 6 0x1b0c11e8e9110a648cc31a9365133a2b2211ec6010c0e38dc11e85590326213440287bf18aa0fa2009c84d1c6e15643db86891a8a375c0bf8193100a1ac43188809264e306c00981db03a6214c87f905718aa06748ab83eb232205f451e4853901234fc9218e9107fe20bc9b2932520122aa453b89e7159218fc31e935312ba23945f288ff065e0eb41d580e7028e09a476d484d9012209663792388f7f20243038601105e34fa3c7c46f0dbd1c66209837f037e40fc22682911ff20cfa38bc3df055a0c5a385c56110991bfe1b885fb007e312218dc31b0406275418c46378cda26da2b0c80920de094c891451f893e179471e441f900a1ac21e5c85700ee4762071cbc717522c4457a80e317810e763fd8852866701ac83986b70a3e169a187c7ff0d610b1e15f91ba84a7094c3f4425983720032129c7f304b2094c64887fb0ffe1ac419983f31032181c30981270c4218dc1ce8413058e2d945518afd15862d8436182eb1f5d0b1e1638333073a10548c48417001a1efc129838d082609643fd80df22be18dc30e8c911a5220643038613024e18842e983cb016a0c6418d83b5217e42a40ed89d10ac21c2c35d84950c620c3c40889a50e32255449f92c5169a37bc58243cb84a6187464882590ff6181c30985d30ffa1bfa1cec2c704a6187464882590ff6181c30986210ba61ff41ce837b186629644d5439d8ba6181c30986210c3a0ccc3ff82c70ff6094c06f8c9104b20fcc50e8819024e27343fe839d104a1c021cec4951c9a0c3a12cc2c704a6037c3fd87ff0666187430986070fd61fcc1bd838d1bba46149728ba10e2e45d40cb878f0d75094e163833304a6107420f800d0f7e1fac19b870284a7094c16387ff0d620ccc1f988190c0e184c0938621073a1ecc3f587030692082c12c8a9b15560f2c7d642598ffa2c0419982c7073a1ecc38084950fd60d2412987ff1d221fec35883f31032181c30981270c3a18842e987fd00be31bc599825913d20edc5fd863693d32b8c4a180ef15bd0e763f582530ffe0b1c3fd86070c26187431085d31032049c7488349073a3d743f98a088e33188452e439d96f22ac45858bb5174603bc3618ade84a70b1c3ff833307e6181c309861d0c421ff43f587f30e3246141ce82530e2e37547ae8b8884a71ecc02e870104a645d43754719882a31bc73747179a9e15ca163c6070ffa2dbc3f983330e2e107420f800d0ff6104c3ff86070c2618743108c85058e159c3dc90d0858f1ac440c81270ffa1c644f48bb116822d5c55a8bb9177e46ac56a849f25da259c1638af310e23a8c53249e99c9a2cca38bc7ff0d620ccc1f988190c0e184c093861d0c421ff438b8a1511e624f465489e918de2bea4f4c819024e27a45608a9720162b324f4c6b105d61ff44f48359154d28563fe8b010ffa2e1438b87ff0d620ccc1f988190c0e184c093861d0c421fec175890b0d923cb4557894501de23ec1978a1506b231bc5674afb954e285650a89a31672349456e47178ffa2c042e986070c26188430e833307e61ffc35882890e2e206409382eb0ff606a238bc819024e1ff4479893d0e2e2a8457d8a1505d62cb46018c6f06b22b0238bc49f127616f2199c7ff0c6e1fec40c86070c26049c30e87fd0d620ccc7f58dff0e2e2d248158ae505ca3682815c7c5190a1c6238bc819024e1ff47488b4920561c5c5c2502b969236865c28da1170d37fe7f58dff0666184c30e86210c0e40ac7ae502fa6a62a641ac8ad89ebb1ff48178ac718de3d72817c7fd047640bc116ce151cde021c041822d26524a642308e78a05f08ec02f4e6f9cde3852815cdff06661ff43f583811eb9406e7e58bd69fd70ccc6ff87fd108e1fac1c68b329ebb211c5994f2d96a22abc8058b089bff1ff46f6c7f317193776648870d1c492b7e3f1916911f612546ff43338ffa2e243fd87fd170e2b7c3fe833317092b7e3d98bd710521aa41eb43338d6218dc40c86070c26049c30e86210ffa1b2419987eb06920dec1c08b3315ca0b9495f83b711ca0c1c45ccaa701822d722dbcc85158d0cce3648819024e174c3fe83330b6e22e43f188e311f62c0456f8a9720162b0256fc6b118de2ccc50a8aa68b6f1ac474882eb19222aea199c7eb0d921bc43588819024e1ff41a48333071a3a4445c888d0fc6238c60588fb1bba19ac4148793160208542db86fc866708ec36486f106662be4175932c86671b245808215066518de3038636870b32c41c2822915bd35ee62a8d7a9b23101c19f4d7b98ae2c0c4178cd099c320bc5814ccb9bda1f0a650c4a921212fbe33f90e697571a0c6c842ab8df20aac379423d847a48844048baa97d7202411e901a97571ff48424a1994363002429c7fd170d0336066813c902b0b6c2f44783a0e628122f4c56f0fb50de67b89072847b202411e8815268d0d7e83992b886a717f406e85c8851b0e2416d84131fe6356c5eb833f0372431211ec85314321e0c3099059205620247c18beb06be0d4c3a98bab042a08f46bd8c451ea20a347ae803f084e07a41bc85e919c1286672c885386be2fba33dc2e3194201e21b7c61b0fd10d7e404902f268e0d7c42986b086bf202481793471fd62fac33d8a4107fe0d7c665836f1af64034796436f901240bc9a38a1901be3d741df8c5706de3fac5f58bfb18620de21afc80906bd) (q (ReplayFast.packedGroup 6 0x1ff45e087fd01a62f143eacc6f02a1194e3fe8bc7063e18c45018a4b1bb246cc13c82d90efe1f4c3ed839b0f563f142b78bbb16562d641df85ef10e6263c6368c9b11ce3b5c4088c2d1d3e1f543ac8d86863f1ff41a48a590ca61ff418f8af5109a19544e091b3114527063fe831f15ea21343f28655178e1dfc76448a38fca4502329c7fd063e2bd442683490dd207fc32991b30fd64502426c15115ae0d9c5e2431f8692285418f82030ca62134451805b110d0c7e4e0831e94b31fac5e24a1582f22854101806b0a52221a50ac349062e270602d86e8914721346ab805b21524204374484d86920c623f7cb1106b62b5a3eacc6d0b2e242c28a8f588ccb1b1c178888e856723040f74285a42e484c1a0415f82be058c09041ad852a05dc03541ab9bf61fe47a987f702a21ac40d581ad18aa310c0a58e4522420a1441c8b0315922aa448d8b70850b2b445588b0b12362de20d6cf53136d06ae3118f531ca226da0a8c2b302a206b40d58af50cca185c24587ef050a33143c584eb0dde15ac68e4665835a06ac57a81071b6906ae0038bc702a206ac5ce8ad70cca2d0c3f48c552062310c2e9861716224d4c55b8b7f16da34fc17180c11f823aec72286a3877e107a332c007178e06ac67f41ad835606b445181ad03562e5a0d6c151188605448188ad7175206b457a81e902a206ac5ce8ab706ca0acc0038c45178e2db40938a8127560412159cf23035641c20a8c15115ea06b661f89c082a32b5c5ac8665156e00fc0d58b9d05662dfc2ee836502a22db409380c126c62d0c0d686e3171e1fdc69f415195ae199455b836516b200fc0d58b9d05662dfc2ee8f37013e2eec0038bc702a22ea469a81e9251625444ac895b17ca330443888ef049e0b0c91c8d7b01de0b8c601811f060a0fcc73d41519e6e027c0038bc715ae199455b836505ee2d6401f81ab173a0acc5bf85dd109a1f543a6878b247231543f48b11142a109c07788f311f22ecc64d8cc11c2a047c08e89cd034e02d45c785a102a21ac49b286a31021213679b809f000e06ac4648be514b11f5679b809f15ae199455b82f716b206ac5ce82b316fe177452e8967123e1f545d98a751c2a1ba40e98205051e15c23eac09f177600fc5bf871f093e367c42684d309a21e4c62a855708d22d0c3ea86ef05864e6a52ecf37013e001c0d588fb14b3285450ecc552471285656b8665156e0d9417b82b316fe2d64588842701de0b8c5d991a3066107e60fc806a8ccb06ac4ea80070c17316491c45f7939a385218dc0d906350ace0d582b30cca336c91c42b39e46331c5b68b59156e06ac5ce85f7178e34fc50a8b110c160bdc17180c105664eac35883e9077e23b44748c7d134a167c6ce8810942b31544e04643a3f6190a305caf5198e2e3c07a83d50c1527060d588a3237126de4518b96932706b41b5811e8f2b027c3fa90708357315c3f48db515ae3d4c5ac8621156e00fc303812716fe174c5b687951782001c5e38a931406292c1ea8af5263203041b28e151326273449c893308d2229447789a501722a340778b1118aa08bc5a19327078a06ac754845503b63b84374863d133b1d34408499396fe2bd470a8f2b08d22732426cb1116fe179442687dd128f1f844a3484d96fe2c44077849f042a37bc6e289450fbe23ec4db47958f8a1e523dfc1b91df51e56702809e81c7001c3fa809f9e46182c57a80e3134a2584474893317762f045e390710e162dfc3ca8b6d0f7e027c6618bb3109a31bc5a183c5190a34cc58882e3235d21362608b7f15ea385483789cd201a11a47958ab68f7f41c47a98b588f2b315c838470b986241c2305cf231b1d038e0718b6d18ae2752076c0ed01d22f7a071cb8f249a038c8ac45618be22132071cbbb17821d442b080e310222e3c40286b1077e30fc57a40e38ac2203c5c788050fd630c462a8f53201a30fc1a48b7f16223a445ac8ab71db22bd202fc9930e16017c3ca80e304a61efc1908bbb0c161e4c62b8c3f1d960b8c7a9812713821c046378703139a39bc04391748f7f038c1298795162231544ce470b90121c2a071c0e30f7e21144c9c79513261ff4881499393262e32504c7f3171d27a630b906293ab3c8c89849cd8dd6074c73c49c5a4162b5a4dbcb7f25de2c42071c4231d61017e663899d0fd60e641c08c43136e0e5c694838d0f2a038c02f49b78f26182c4ce87030fd630fc6638ca6933b264c31a906f13271fcc3ca8f22909b030434f463584a64492305c7bf0f2a18d43fe8b850f7e1e5431a87fd0c151efe62f87958f2a21343df8bbe909b1e5440c884d10a63b2c7de881b18aa20648998809167a3444402937718624902429cc3f1f79213640c8c5722651e563cb87950f7f1fdc5c48797170d1e565dc8845105a2e541298bba8d13094c7044635a20a2eca305c795170d038e3fe8b4515ae1fdc40292ff22621ac44e280e31fc6456a2acc0d70b5d0fa61df8078847b091490b800c8027181c40490710c0e180471b88010c0e180490f8e370ab2064c305860f109a2014358926900261c0c4c9823d0f7e08bc5af8aa915924ac4573932706ca0efc7af9128847b38dc2ac87031a12064c42688091a7e49a4921882f264a40245e88aa9159227447798d392251004e30086071c6e15646eb817f243e064c305860f109a201435880132252) (ReplayFast.packedGroup 6 0xefc17281d904ae0b5c4f882891e66049c4f682cc85af1ff404f841305990b4652189fb17bd0b3652c8b8a84af076450a87d10e06406c2b38e6c83b328540ec89f10d021ff404f8b8b108624643e892e1082e159c96c41d9873a1ff417281d91e662e141ce809f05ca076448586c3142a095c3e887d30e061c042b3856f05720f9c119425780ba1f4c6dd82510dd22e944218b3683b3285440c809f11ce0efc172812703b21f443e987030e02159c2b782b9097645d400680170d0e08cc5e682d7060e41cc78f4237813e239c5c58ac725ae2e0a0ecc819024e285447383bf05ca27b440c8127073a1cd450a87fd013e24044738c9b077e202417282f7074e0fac5e68c2d060e076c05a82cd10520fcc93a89cf04ce050c0ec8a050b5216b430a823704ae1f5c14d856d0d6a480212bc2d105ae10840cb8e77240108de3ee825683b318c4839881125d20a6c15b8beb033e0b5c3768485046e076405942cd9032049c3fe918914ba16a435282cd20e529763ee86150c2245dc1688257a65a095c4218b7a93db29748c491c90d4a1aa435685a913da292252ec829219232bc2b382d9087e41cc35d4a5990862cca50ac09f0ffa18ea4eac37f08264b8441487b92419254e16d837d04c918ee5c585b790822e0204fc09f0c362e0c31c88e70b6e35ec72c8c6f0642279c4df8ac68b6f16dc129861b13a916de30d85b7171d18e630d85b7171e186c04f8c9b077e202412993b910221fec5f5461b813e16dc3fe815110022bfa04fc61b0ffa16dc3f4809f02a2239c1df880905ca18e43098b9d109231bc5a1463982a22db469f86210c75027e2db861b0ffa054404f87e911ce326c1df880905ca20443a6863916da10c431dcc6f235d18e63fe86130c2e254c59192390b5a0b6c24685708c37239c64d83bf0c3620443a68a588c37278c50a8b01145e0efc2db87e9171e094c5c087d511ce202417293b90c7618e4300861b16de2a9c424834f016e2ccc6378ac71dc63afc3fd8b8694b31fac37483491f0d28562db8b8f18aa094c4eac68b170116de4ea8c570b6d279e17b902f15760d3c54b49d5942a20c44178b3513ce28cc2db890111ce0efc62a8c451cb2331c5818b4b15522dc46f983ff01de0d3c2f29275134630b46c680b7038e23e40ed8cc111c6275424b8ac910ba00fc4558f45023d28665998c551601285640c91328b6f239c1df8a5d0b6e28544178c550fd62c0c1cc92dc942b388c2dbca5d0b6e03d417b8a59142a2d847a98c6f18aa30c41164a1594b2297447382f70da620b45b3900d14322a8c50a83651585296652e85b701ea239c3f583bf05ca0d241cb8399070230b41838a1503b6030455586eb1ea6296252ec8311032202452e923894cb18743038621165a2cc47d38a9e94bb2cbc47383bf05ca1fac81d83491ab22a7a52ccc1b002e468250ac3bf05ca0c1c61682f7137e3a1c91945b79062206447383bf05ca2d7459990fb201a2a9c1f48f1d0b6e2c024f6c3491c1926461388073028d1f563ea8a63106237623eac7d514d61d74545808d011e264462a8c45198e396452d8a6714de293c6ec80ef242217946d749d5a0b20e5c16d861b0c2e29ea422c845105a2706549825314ed264672c8c6f149e0d945294953816a0c2c0ed86e8909f127c3cd89908fab1f543ae8a8a8fab29cc4738dd9106220bc5318a770faa03048068a4e8fab0efc172830706921f546118a4e8fab160c07a836507d2294c9918a5a8ebb20ac6ec4655891618442d5464f8ffa28ba22ec45b08b9188e28a851310210f3e16981bf2546114402d916081a701a40328666813f1ff41e7864f0ffa0f3c0698b11013e201459587e90c462adc32a87f7178e41c45b681511436181c61f92ff16fe2f9c57a46558ffa0f3c5418b968c471ff43f483cf0c4227521e7c7fd01a62c4404f8631000e2f1c1e78b6d01ea0f5440287e915ea2cac32a86210c46183c97f8e75247119563fe8af5000e2f1c4028b2b077e04140a887e9156e0d3c7358c6f0eb9194e6d78626879f1ff4322831f82a2001c41240d38ffa0c7a04fc7fd013e034c18fcc8502a1034e3fe87f7224e45ac8d980d30ffa2f143fb8bc7013e1dfc16b89ed1c4e1f6c1be82450d661142069c7f70ffa45043fe87f70c96034c3c5912681a71ff43228b6d23661fdc5e3809f01a62cac18f8af5020a0efc329912705b2389c12283ce8ca71ff488043cf95ae2f145e39101224e0b6481f87db156e46dc2b785f311ce2d644c78888863f1ff43fb864723662f1c04f8203229a4402069c7fd23661fdc04f8bc71d92440416c8407079e3dda04fc7fd2206034c3fe809f0ffa3b22069c8090ffa034c329831f15ea2914935431f8ffa034c3298bc510122ecc588831f05c619548a091b30c8a0b643bf8b6d0fb615bc5ac85ef0e361f9c4c68be523661dfc16c87db0d66192c3fe80d317662c4418f939f129e2b5c4a9930c8ca71ff40a8865301e919563fe880901a6195407a91008cab1ff4322923881a71ff40698655178a213c3fe80d30caa192483446558ffa054432a939f013f200404f46558ffa054432a92388ca7424c328939c81a71ff406987f70faa1ff48a087fd2366192432582030dd220043c5809f224d034e3fe8b1115ea0b8c06987f70faa2f144e08645273e2db43298ad693831ff43ea914681a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3c0a3427186fa29620a3c82b013e2acc47383bf05ca0c1c06080b71c36029c34d820900421f544808c9b161a37cc1ff927504f60a74408864119360efc17287d5013e0824053882b11ce2acc70d80b7060e03045b48901161a37cc1ff9275038e09ec14e88110c6202d456982db03b60bdc1d38505054622ac46b814702fe01cc79a8405001a09c447a89af104200543c98baf1bf2089c9af42a39486008445f885d03de11543699074853b2b4c16d81db0e9a36ec40a804b04be364c0bf82890eca1ba45d2428980423b72053c82b0ace08240ed809f11ce0efc40482e505ee0e9c559829d16d2030478e83e9060e2b4c586834905b6099412e87db009608a4144833d1716342c053429d813e2acc2b3820903b624044738c9b077e0a745868df3069e050c53d82a3174a26fc56982db1a421f6c3a688110c6218bc5c5429d83b60a7456981e9174a29ec151c5670546389c37782d9091a41cc968806a853b0b6c1be82651c52012c9468b8a841306cc04f88e7077e202417282f7074e2574185834907d644048a089ed04120a74559834f01820d945868b6915a60b6c52c8e271c52159c151c77f0f1641cc968429d841206cc04f82e5077e239c4ae830b016a0fac4f68809228244041a481bf053a2b4c541834d161a3a2488380ff001a0a8c4cec5671936297416c86c514f643f471646c58ace4a3c6a185530c6226743e842a38ace18547bc9033009a153c24584e0853b20240d9809f228244040df820905ca0efc473895d061602d41f589ed1486007c1a487d51202326c16d898114ba0fcc93a89cf02b602840e7800d15220afc120937b0fa62edc3a6826904da204411b90b916d108de00f863d0b1a08dc43f41cf837e2604521817f033e42cc30a860916d22dec2bb890b039e3b0442e8ebf05172edc4008b8a841306cc04f82e5077e239c4ae830b016a0fac4f68bc5148620248a09101003e0d244808cc905ee0e9c5d289fd161a37cc1a6834f02b602845698ab305b606fc228919d041205fc0cf90b30c2a18245b48b7b0aee242c7cc86c51c9d082655981bf05b611449518ba5016a003454882bf1b2a0a2c36186c104122edc5d790b3054638e431986090976005c92a428b9566365405a829d0c2a09743e9925500b6005c14585ae853b2e94396829d0dc108265d286c30d822edc5d782a31c7218cc68c8299022608224fec2e5013e06cc1df88e712ba0c2c05a83eb13da2e94404914122020d244fe8ad306ca2acc0df9107150603fc540800c950704dc09d861f00992a0604f81b311ce0efc4049141220225741f589ed174a27f4569836515660d242b38a5d05b243f40df86bb14f719e45c54a5d837e1a9495149fd8366027c17283bf11ce257418583eb13da20248a0869b2202007c1a487d51202326c66482f7074e0b6c4fe8ab3018202f452c85671c4e1f643a682890f5e355440886e107e62edc311927504d2190252cc2db048a114414481b9102a0034025922c93fb027c0d9910107d60b6c1df88e712ba20248a08349138527b6404914122020d2417b836706d220ac07d917f156e277e16d89c38a0206fc9518949848a1a962b38e270fb238a402d90608d0b0bdc1b380fb06a22c0c57c8adb23d9140616d903e8843258437e43eb8366027c76443e7813e06cc40487c5224d06ce3fe809f17161ff40d9839d907e2e2216bc9fd17ad08de790890a83b329248c441b38ffa027c16681b319360efc0ec874d102218c450a823723121eec169839d0fb10a262259111271108de64d83bf03b21d344088631142a0e9c97082311052105c209828884634b8411b41b38366326c1df81d90e9a20443188a150ffa206404f812717161a044218b3325c208c411bc7b904b24182118c7fd19360efc0ec874d1022027c5c588431666285440c81b3024e1a0431888e713e20b5c86485670d762c045ae81bf00f22a9a0d9cc9b077e07643a68811142a1ff417281b3046e210c48582310d0227c43fd82d716660f9c9708417170a270c5e98dcf0a3a1402118c2e503b208dc4858843142a326c1df874d102206cc31887fd05ee2ccc1f38b8504ae1fec5c386c317061c0c380878b07d61a148c4931d194a0b4c1188e791bf210cc66f43eb90524b442b392e487cf1b243608b870eda2e0a1ced189082a148c3e786a90d5a4e8c035892d0b510a2600685670d76108421f87d884af1a1c48c4237813e30320d9c6310f5a1ecc3dc87bb0f92462400686bb03661e2c0d441d98ffa027c5c581d90f721eec00687fd108608dc20b8b32846f210c0ec87fd04ae08dc5998a150f7646243dc800d06a606e44a4828886a718247004289942a1eec8c487b90f661ff447383bf05ee0d4c55388b91bed095e0ec87b90f7600343d9839d0e6a285447383bf10120b9417b8f3303523d0c0dc86e903b625741a4836708a20b6c07d423783b21ecc1ce87fd013e0b345c28a150f721eec006817f0ffa20643ea88e719360efc172823716020d447c38256846f20640938a150f7646243c987fd13aa0a2440a8783162e08da144c3e716dd095e09387930e6a0d4418380b5014a095c30a911505120f9e5a48aa70e36431c6cf42899456277c09387dd0c2a44545528b470e36334c4ca8c0b0de637f478a85ce84af16a431886e917d620420ecc39d142a1ff440c809f11ce) (q (ReplayFast.packedGroup 6 0x2ac5e082db013e2f1417b8145036602ac47383bf05ca0c1c05a81ef156e03045b68057016f3d945c74057836602ac0ae8ba911ce0efc172830703de2adc060820903b6326c34d814700421f544b58f370dd22eec3a6881100ae07840e481c722361d0a02bc20903b606cc1f380ab178205745d482db077e332464d809f178a239c1728307039e07bc025825f156e2d641058953162203045b685fd16fe03bc31388fb1332334c5d98227129e06f405b81430dd6168405a817d0d4a00340bf8f37177617ec47c88e3092e02840a38a4b00421f5448081e500ae0eba0f7c1b307ce02ac5e0815d077e332464d820903b6027c5e288e705ca0c1c0e78b59016a0b6c0a3823b00421f544808c6d037e0e5456d8a5d04ba0fcc5489275033e071c13d813b03de174c30a860911822db40938323110505760d980ab077e332464d820903b6027c5e283e71782239c1728307039e2d6405a82db0e4e057455b81bf072a2b6c52e825d07e62a44122820b033e2c4409d832d0ba640720aec2e50faa027c0d9820901560f9c5e0814703c6239c1df8307016e02840f58cc91936076c5e281cf16b21c9c16d8021022a03042fd804b16da1f9c132825f131a0df41058be51622189c196815d01d60fec5bf82890bfa0a7440881b90d063ffa0e7c0b505b62054667874d1b2e204455b863101822db432a8611175216bc8ee84691bae42545d940b791ce0efc1728307016a06cc1f380ab1782027c5e282090faa240464d8cc9075a421c1f98267038e0a9c13d8adb156e02dc0608b6d039e06e414d8815199e1954308874d1bae2ea44088bb30c62425423485ae853706f40dc83f315b62adc16d802103b62d6402585fb04ca097c1be844316220ff40ae8b7f0bfa0a745d490290f160a6a14ec20b14961c9c3f38995131a302c5f2862701ca0a745d98223044e432c2e6429d8b9e33ba0e7c8e7060e2b6c55b80c116da02dc16d845106fa2c440e78b8e83cb0a2c16d8bc503b607940ae8b7e8517205402d818083cb36fc318865b102207944a78ba883cb1b4c79b8bea839f0b6c5e28645030205745bf86770bfa1ae20c0c6111f49057655b80ef0bce08ec525802103b62d64025825f0416189c47c88fb11c6266424b87e717da1c9c7f4414783660f9c0558bc1013e240447383bf10120b94880914105b6051c1838d8d02b62adc8b783ac828f06cc1f380ab1782027c88082db101245045e282f7028b0d241b4917f13862ada055c1b3013e4404104802103b60f9c0d9809f0faa240464d8c6d077e202417b83a7014e20ac5de9141037e051c56982db072a260495183f3222249d44e781c704f606040ae8ba503de22ec4608a5d04ba365c54881a3028a220c31181cf01562e2c0f28b690c7a16720f2c6452571073e0df898105b60e5412e8a5d152205fc62341459486055c0a2878b17da2e2c3778455091e19148ae415d9202027c1f38bbd037e2b4c4c083f3139e326c1df88090da607940e7815d10222e2c400934683cb24041f989cf013e0b94055890b17161b0c8c341cf83020824480809f07ce2ef40df8ad313020fcc93a827b139e290c3ea8c9b18da0efc0e781e502fe068c14488110c621ae495c85d304e24ea45b442898eca0a22138c6150c1246d20f2c1bf15a626041ca82db14ba2a420c0c2091202027c1f38bbd037e2b4c4c083f324ea273c0ed802105ca06020e7c09f15a60e5410481db07ce18cc5de41818142056c05a81bf13020e5416d81cf14ba2a4412e4147901206cc04f914107ce20ac52180a7041200843ea890111ce326c63683bf05ca07940ee814706920dfc1838b0d1be60ffc0ad80a124ea06045aa82710ba618543048b6916f615dc19188651106361445688d909722642138c3bf0faa027c1f38209014e20ac40481b32282239c172814706920c1c480837f161a37cc0ad83ff24ea028414580b503ba07945218c9b04e2204431882371dd109c652187590e7209c46c3890a84734c544084181837e2ef42b7861f1f4a18c4408874d0fb60b6487e4147813e06cc10480a707ce20ac5de8809228208ec0df87d51202239c64d8c6d077e0b940a38b0d1be60d3418380b502b6028454180e51cce23e447181810ade4a3c30f86c51f4a0f3c8be418184762a0c0728a4300422d5402681410ba618543048b6916f615dc24b83231dc1051e1df8c9b014e027c1f3882b177a20240d99141047606fc883814705ee0e9c0c0804d0472159c52e899d05b218547b44239837e441c122800d207e113407f82d91f1e04da0c0c1bf1012187c3628fa5048a40fc22682d91f19051e6b2804d251e1b1482540a78366027c4049127013e202489f842b04120f9c04f87d5077e0b94053882b1566051c0c08ab31936076c0f48ba511ce3c745b48365060e02d432a8b55007e02dc70d82710a0a4c5440886310a2236fc5c58b7b206a3ba42d68485047246645db84fd0dd21e2c14e8baf10ce053c90c9328853b1c7c364884e8303027c1df820903d22e9447382e51e3a2da41b28307016a19545aa803f016e386c0ee802112022c346f98b8b16d2290c34d86451dd227d42e98b7b242203bc47c8cc111c6047c24b818117da3e72138cb6903d20794521869b0042326c7708b8b0c8227d44088b7b1d7e1da20a3c09f10562acc053880905ee0e9c5698271161a) (ReplayFast.packedGroup 6 0xe46378839118ae03d21c8c7fd06db292c5198839147e0cf6003882f148d0c7e3fb8a2e853b16c42eb8a208537464c5a385ef16b5099e5c48007171509363758461183508e62f08e10846f1a44876420998de2cd20f2c63d1c950076027801d10f20112027c29b1516013c52981e5151e0c7c6378a6283c3159c71486b683bb159c00641c98cae3dea0b9c56f1bb64624667881505b61ee400681b909be016c35d409185b60242049c78112e502461ca8d94811f1c9c3f3408d8ada292420b9189001a1aec294926480e327940de897f16e901be7248fa4809f37640278a8b03ca0722036c3df2295014e1ba817313aa46240df9106809f013c1f34051818217c4697404f863e298c036806f00a201c40278053012627bc0f08a5718ce023c533871f011a29fc66381dc811b01b4037805100e2013c029809313de0c7c53181e114ae319c0478a670e3e247c438808d18aa296a046c06d00de0144038804f00a6024c4f78091011a0d349a5408f80da01bc0288071009e014c04989ef011a023c8188c4318aa293c9a98a6f14b603bc10a865283c30c7c61f8a6283bb03d453941c788fa169a049c05100e2014c037804f00da071c4f9823b0122024c12681db041227ac361823715161ca40ee8a870e9e2f8c4ad8cc910e225e475987c706b60db41b887971096296c5318a4f15261c6453b41dd83ba2a3c028805300da01bc038804f041227ac11b8a8b0e5209340ed81c703c2295c1b384551e8d07860ee8a8f00a2014c036806f00e2013c10489eb046e2a2c39481c713e61b0c12681db04ce298c1ef82391d66232c6518cc9132a1b74144874d03c2205c53b8fdd0cb23f3211cc26714c60dc45278fdd14ee1fcc41a8a9283bb0144029806d00de01c4027820913d608dc5458729049a076c0e389f3012202347c9895b10e23acc124834906b60db41058a5b14c60cfc20981dc846f071c028805300da01bc038804f041227ac12681db011a023c67682370e4a1cac5438a671ea629dc14e889f0fd23a9c62285d3149e29ac09080c104710a766368007151e310c7538c4514de293c53585771a6208e614e8a56846f0144038805300de013c03689f30122024c75988cb119a33244bd8f93151e001c543805f0e9e1f1a104c24d03b6071c1048a6704722a2c19e8a8700be1cc411b8ced1d6508de048809311a2233448e897b0f8e1d343f486e70ba608da19ec2391516001c083833d151d08e611c8a87072208e4543820914ce1ccc12681db1d66328c4ca887314d629d424b83ad1525125e11c8a87106e20d44158a6314ee2a3c1f5c6590ef6436a1d6c7e70ba617ec2f185f5149e29bc53b868101f90e46126836706b60db41b88a5714b6298c52782031bce49846eb8d4f0efa1f42104c3ad0476093410483910e0e1c046eb87b703a61ecc54989d115160fac41b849714c62a3c0dc8411196a1296986820487d720d453b43919ea6001c3808a7707222a3a104c23b07d62a2c4f48208875b08ec1d68a87094a082411c8a8a841308240d544a5875a071c2458cfb112640042528f13151512961d683eb950e08e641f883304722a3a1d6c4ab049a08ec1d68a8b1ea6001c0838a77151e31141c88703139a074c37284d7270a08121c8c7b307210eb625283e6849b0eb454583eb151e20fc543824d0e66299c252c84114ee125e2b7882b10862a4c53182a38f661a1c1eb8c1c849b0eb454582a314ae0d9c1f58a8f107e2a1c048808d10562a4c3d987ff0e06297c1058021119609321f5c3ad15160a8c52b83eb150e0d9c028807100a601bc027806d038e3c344f581e90e523acc22ac8cb1946265414485d30ff20144038805300de013c03689f30d86332436f846911ce297c172858f06123a0453543eb906608e21d6c3ad07cf079454743ad85460cf652b831f14c633b419e4391905e2a4a19ec33d14ee20bc6ec433d811a023c8068f5318ae293c5338a6b018217c4090889f0faa297c4028a72863f212441889c085470a6c545829d150e211454782a314c620ec42889c085470f7c923429d800e037c61f8a8f14ee2124531429b83ca1d7454742898e521f9a133c843151e20dc11cc7f3152507862f585f50bf2177c5358a6703c2293a11bc4691efd082640c8dd883df1db478787ab10021d2c28d84fb1d2907963fb8a7283c33a7453741dd90562a4a0e7c253107602aa0e4c82b151d071e4008a7283672f1c8b9937c82bb3c9c1078cef0a7a12920a8c1b90d66092a0a3c38b2545051616a806a81c701ac8398cbc8157038c7a980aa81c71fac0a88c85162202ac6998ab7016e1fa43038b7f01de038c5e38b6d16b20d241c8839715ea2d0c17183c5098502de62b80ab863e1e5202bc78b0efe47fa010c3bf10120b94473809f036602ac02b884d22820c1c05a80211b1a3a7c55b8b6d0c2a02da010c8e7077e0b940d980ab00ae213418380b5013e2f1456b92d7175220248a083e7178208240ed8c9b171e00843118145102218f42888b6d0caa3d945ac85d30c2a1ccc90387e6828b1d648cc8bba804306cc05588e7013e2f1402b8ad725ae2ea41df820903b6326c11c82090042239c0d9809f01562f1402b8ad71d261f545c7880922821a6c1df82e5109a0c1c0ee8a4b0c8202ec11b91da80af06cc04f814500ae44020a2c1b3013e44f202bc1b307ce))) (q (ReplayFast.packedGroup 6 0x15ac30680e502020cc447988f711f606a4605899902921f9c24a8bfd1b4a1a4409291c90252149c27141258fca00345249140821b0e2c18b810d00d2048c01c87e5024a081c0eacb6320f904960ea81d3024a048c06c88a30d221f94160907c82931f746d98ac6824b0364091860d0fca05242e48d6f095a0034970907c821b03640a4838b021a1a4420a8125037601ac165844a824b1a4420a838b089904363068e9d071617246b7810d0b9612b4966800d0ec24b84249857509d6049418c41498246228a096c1230fca4742091c7f707be03643068e9d07161fcc0a482dd063249843c0856b102e1494091838f22c21c140d18e00824718340da812d0246138c2e584ad0d2905263f9814881b3102c3f9840b0ffa0e4406c814b00720e2c19e84b9037e187c0ec84f325ee0bac48582ad2152442c2b48d4300b61fec97a86c3183e20fc3738ba6855b1ff416f82ad06f6113406982b723121ae2279c3cd17ed12e63fe85b717190cf6067840b01b200e41c587e5131e13cc19e802f20f9125e25c8ad4867b0e2c01c80cf081603644c784f3127a1ff40a581bf03b216ac3f38497067a4bcc38a8e5e867b1d8419e8e25019612543b18a8289e713cc0ec858f0b574abc41f930b16f1163e3f287e7138e2b441448ba289e71f945e4921d0fce0a245fa84b990822b2206cc61901b2451485484870b55102e20584b90fee228a25cc40b072212e42798b8f0fca2f240a5803911460b7441a8ac90ff21fd49308b1d172a2d8c5c98b9089e70e2c3f280d9277512e62058148892f2b143978b78881701bc3f2912700de13cc2b48d430a52195c30f81bf22161af425c80cf0816201c5b1838b092e18c4037861f037e00e43e884e10f56460484d813b016a2e3c415855b96fa304c5b5440b8716125c03784f30ad206fc30f86bd1a8614a41e6844d08160034288c5530fa113ee5b5882b16d913ce30f90a9228a12e40df91631f4a034c93044b98fca12e494791a689730e2c3f286790cfa00348d484978c3e06fc2b783cf1f490e461c58497161e0e44983449780de2c0c41a83ad8fe62c42037c61f00dd0e0658087fd0701033e067835b075a0f9e4be8b0e875b033c1ad9305019e0d6c30f806f161e0e2c1c841d9837e07621c8c1bf105620fc5888b0b03b307649474381906a2c42067c039019d0dee229829305bd0db60d1869886d706fc1c586b907ce350c33f8569001a42a43cc434b8ade40cc1e7905c80df06fc01c838b00de1c5a19ec4ab1c490c7e0df84f2851715bc6678dd703720a2c14ec1990d7900b60168a43063e291c41583ac832715c440b82d90cc5027e16d8fe48067379c018cdd7217900be5b18a4524c100b6017809f145600b4682803314660a741a58a26805b00c4511809f145600b4017889d0326287c19e8a1b2682187462b900d141e284c6288a2714164d4c06085db02390cf6327836c853b00c46228a22832700cc519864f107a292a019c0311ea6288a018c09f145600c42ee803280630c7c523829d0062282c0c98e59108e287a018c64f1496027c51580310cda00ce5198c57032500c604f8a2b053a130401780330b7e25046518d0d067a284c0188a331caa1c8c24b8a3680630a740c98031005a3d443098a1f18d6283c1b5837a867b00cc04f8a2b005e16fc4a08ca3053a064c018802d1c22285c19e8a331f06184c50f8eeb06c2283c1bdc731119d0cf63278a4b10720a761d68193147e315c19e8a328327027c515802d0066289c2eb819314160e4451b847506f628cc14e89411a1a13443958d33141d0dee5138391146e11d404f8a2b005e0e0451f8007148e19a41bd892e870300cc1c08dc28723064c505839118b2287a1c8c1931416027c1c88a3908562eb21c0c02f122a0dee682834b97b20eb20c9cced013e28ac51385d70326287c513809f14560d2c25c419389820454025809f1456289c2eb8577072228e42158193146e0d2c509810712e228fc507894b12823ce21a5c577005a00bc060811d113a341479c4193822a027c5158a270bae15dc016802f08ea2a340608a13032632445074193944e11d404f8a2b0bae13041c88a39006200b4019872b09a2245c48f8c6d10e248dc4678193147d027e016802f0066027c51b8c4314460dec5058381143e0d2c507872b198e289c2f8847509a2247c4528993186228ca1a5c38106f6282c1c88a391886288c018802d005e32449918a13198e285c1a58a2705c617c472e438198de0dec5058c431446027c51b8a0f0702181c3008a33144e190c25ccc3f14250e066218a23013e28dc395837b1416335450983651e9a232c66484b9142e0e0464a8a2709af17c406086a08973027c6218a23146e1cac1bd8a0b06ca3d344648be5006200bc313437b872228e46218a23013e28dc018802d005e0e1c3078ce3142e284c1718fd5141e0d3439581e90115027e3f5809f0702287c1bd8a13072228e41c38a0b130a283c3c88a23005e1fa466385d30c0e289c5198deb1142252c4248a3f000e291a04fca2f072228e43fe8a4b0fee291c04f810710a5027e3fb8a470fd60d24509898311e6027c20f4497872228e40168033020e28fc398855b141e43c426744558d1e49421f3c683238508061c48c6304020f744a743ad8c9e292a1c8ca2f07221fdc52343918722290c3fe882b1495) (q (ReplayFast.packedGroup 6 0x2e040048ac700be2e0c3f2826707be1fd45728b8703d23d844ad88ef12ba0d241b287ed0c422a9a187c427061e02aa216c7d70ace15b43df800c863b200c3fc80131702002402f89d3085a2b942308b33071a0f347a88fe319aa0c649a0814b0ba60c72230c7f9171a10c641880aa885b1fe45c38b8d015621ac02f8b830ff22e340048ac700262e040e7928b12b623bc1c2c009158e017c5c181e91ea6315c5a48b5d201a2a9c1b291fb1af1073e0048ac700be2e0c39581ab9ea62d22009c0ab0cda1f9441c826680131f94004826718de2ccc2a58c6f166600243f281cf04cd002600981ab001210b49dc401388622e140d580092772094c0558b8d16ba017c6488d3315ca2a9c23080130c3a2dbc025838518022c044a68b3288c306ac00493b904a602ac2308b8c886306ac00493b904a602ac5c6843116de004c230d05910d510c60d580092772094c0558b8d08622d2450d886a886306ac5ae80092772094c0558b8d00be3cc45c141ab872e31bc59981ab20d90e5e62b8b80801300245ae843117121fa43f58613072e437a218c00916ba001c6378b8d0fd22ccc3098e20801300242188aa6801300246488ae4885b094c68840098012176c2f68b6f18622e02213c9b301550f1659988310156094c71040098182017c5c187e500122d246e58935180a0f145c6826718fe1fd45c3400998de2ccc230892f12722f9445288ef18862dbc2138361018200244d1842d00f111867d18c4316dd0f1649c88ef18de2ccc1e28079084f3214580430f96661f94334405f861e02ac02f8b330fca109c3348b8c884f0c3c055805f10d50d361c88694861f094c5c0805f16660c3c0d5c00703550c3e1298b8100be43ca0d5c8491719017e2158a190356017c61f8ae483570c3c0d5825318de1fac62a8427171a0d3470490cd055e1ecc68a843b0efa39843ec434d987e1fa463788230e021c0c2e084611399017e0d587fb061e2d246378ac7170a1c7c10a8427171a0d340d5825310322e1c3648de3142a23cc4af8e4322a61be41f9879300be127c4148b6f0d221a3c9a644278356094c5c087e50fa90c3e0d58c6f188a3a9c6218aa716de30fc62a8ae51602279c3f982e316ba094c5c693b9126e0efc18741ab88561f940d58267187e286457288271ea620f20d5c7e518de1f140d58426904f1f94213cb8b015631bc2138b850fd61fa461f8c5506920e642e98827170243ec42244279716316461f8ae516922e2c6378ac708562a9c4238b6f084e2862423cb8b015630c45c0882f108b20e41338b8c907b2e046228ea718862d749dc8aa716de39147e0482795ca2c041718aa7158e3d4c62b8c31169222e449d8f4a8fab099c41c908c8d27021c041869284370dec462821a827306dc8098138832728340c947c7960e1ba23ccc35917fd1e5e03b85ac8f2b396c68741938ef629d44b983eb03251e460cd807c832b0654224476b83463e5a3b4c0e11b011d8e03e85a88c6b18d4837475f862a16b2330c6610f02121c94e475d844639923a5c33b016514de0328ff5051e253a297c5370a5e134a3a1c89506611cc668e914c883b107442d472f80b616b2392c0db231d1c8e0728e668e3334246eb8fcb00191c5e246852a8e2b1ae40ca90788d8b2df42fe8b9a8d432edc576835116111a66069888e8d2b1d6c3ac82ca8ceb303489542df82e2035c1d082de8ce7391c56992f116190ca64c68d05132a302c19485bc8cdb20bc5c641ab988a06aa188c31506220992334c83b04cd19561c882ca8bcb1c7c2f242d185a22b522f2c49f042a03bc2f283591bde37144a287df20210b465be8b57156a109c57940ed95aa20bc564404f809e0b42016c02d009e03b2329c04f005a276a327c02d009e1d7a008c02d009e0042321c04f005a327a2e7c02d009e173a051c02d009e028a00cc04f005a0062320c02d009e3f0a01ac04f00690ebe027802d075d18de016804f0ce9188e02791188c1f013c44d460d805a209a2fcc04f0ed517d601690f48be3013c81b45eb809e00b487c45e1805a236a2eec04f005a19ca287c04f005a143a2dbc04f005a36c22d5c02d1fbd163e0279098804b00b40278024885f00b4027842e8aeb013c6c4456b805a3a32279c02d1d8d138e016804f1e0112e60168862800b00b40024497805a217a249c02d1b31102e016885c872300b45f6438f805a013c5ee437b805a013c445436b805a013c430434b805a013c4404075805a013c03a433d809e220a02cc04f00b10cc6027887e85bb013c5f842cb809e3612160c04f1af90ade0278c08855b2cd431b8b30840f258449f851f225e2aaa0ecc82f0155075638f8c9c83534cf47418aca82933e4c5d38b6b26ea224436f412d95a62e945d79373176d04a63dd89f0824b24a44f041238c3e4d9a06cc3431f6e0cfa069d1f1164d033e75789b680df0e2c06c80cf021a01bc3f291e701b2033c3f280d2821b06fc306834b1f49034e03781bf0c1a3a7401c838b06d6034c1a5912705be30e42b490a8819f036474e8391019e00e41c587e5024604b408690a9079a07541da87e520fa382c3f2914126021fec98182eb243a366c24b8215213615ac9dc860d024a17342e584950d2233bc8e4895f18161d346648c9b0352265440886db0fce161c5b54125a6060bac3f2914126021fec24b82152136) (ReplayFast.packedGroup 6 0x2afa031c01304a61fdc0314013823e3d4c06783990292022c08383d515e6047c5b58013174e40c455a8c4301822df48d885db1ea644ec6378ad523960d9410682e50da90b46402805e841b0c244728d05111e16e476793748293047c621811f0116004c5d38399178e2df402f88050d62109430e906f187e41643f8900d18a2472c1a48ab5161e38ec6499210823f0e64031811f16ae022c5b58013174e03d440286b1041a2bcc1728c8515aa472c3958801177205244ad88ef05a20e1c7ab8ab485a346c4168420d9962047e3f4811f0c420e64305411f8732018c0458b6b156a2c3c1b68ad506b21fa41b786072362174c009889116ae00fc5be80ef151a02fc1cc8bc70bca2ec405c869b174e3bcc57989ff100a083435891cf1ae610ac1758e671e7619c447c84f3198222c40d7811e86df004c5d38b5701162dac587836d15aa2ad47798af30732017c07a83d520e10db6009808b171a200450842d1974e2ee49ba8f4f029108361cc83d520dd041e1cc8463011731145ab8cc7041a2c3c0098ba701162ec4360836f156a2df40838ad5128e1792106c20d18ae2e6a106c69b07322872045c013174e041c56a808b0e5631145ab410798de041a045c399178e022c5878c5718aa467a045c107187e022c579410798ae033a045c013174e07a4171836f156a0d6423089ff0fd2311466385d316ae2df401f80ef01163b9c105820d017a3e245dc9375020e256c3f186df0ef218341b64107956a2df407782e305ee0d6419088a510e223bc47d811f049e0c146b591bc8027109c62b81070c6a041c1cc8bc700260b448e6401388f2109c3f5834920762ad406f8af316d6041c5a0801316fa0f9402f88050d620edc1728bfb1f562c3c2348c850bed11e62138c5709b1109e083842685a3201403142398732118a083c39900c60b445d8810718ae396455a801316fa0f945cd839922762f1c62a8c6f187e1fac5878af31c2a0d24077820b0472189c24a88f50e0226bc3c98805239e2082168c1071cb2004c1f28c5518de30fc168410780262df41f28b5716d603d440285d7020e31bc61f900d15aa1fac62a8af31c2a2ad41a48b0f1d22082c0778e72820f004c1f2936280270f945ab8399178e11e46188b9b08fa2b5400981071a122bcc6838ab509ae31543f48a010c022f4460d8b6b03b6274471d8703171a23944768793100a319466091cf10421a740284013873230c45cd8cc70025135e6188426802703d4009447d873230c4412447987321c2a231c0f500c5118662b8425873241c21f2cc431ea61094231810715e627a48d88b6b08c22c3c5be8399173644ec2ea8479019e40c455a8d7307ca3f0223cc39918de3ab2231c3991bf511861cc8c5514a9109e1cc9238884b1fa430b84d8883f074c11a42d185a22c3a1e2c4630dcd0e5e3be8886855b23541c742098176030c32a40ed8972231a053c809014e0ab491c88490845029e1cb842b078a02ac417820910120e5c1e28e45015620bc61f900916e2207407680a7188a40c4402932515521ac4958836526ca24dc5fd8c552485029e1cb80a718aa2ab2053c39726c60e5c1e280ab187e4024722882f16e2207472c8aa9134623cc053841e878b0e5c1ccc7fd00bd0e5e404867522822104211436d88e60b2a097c39704ce1fcc32c85d30fca1fd440b85a70a4e0e64097842502e23e92097c7e504ce1fcc32c88170ba6169c29383990fee25fc03590d3052604bc835883316fe179c55b412f9a864ae4097854506d90e6632c85d3206a035c4bf90d3037e3d6c95c439784ce19641cb88170f0e035c76a8f84872f099c3f986590ba6169c245848d12e60e5c2f18b7f106e2cc21cbcb2d106e2d621c6c7df05ce0ba436f800508f10e163c98cf284cf099c2ef8b810fca47443fb82670bbe2e0218ec4af0aca13a2133cb7126121fcc41a8b7e819b011c1c1826700d630d423e8261044249f4066426184c20a3c1314267890e157c27541cf97162ccc1668837035728245c6405f80c637b4004868900c5002603182531702001c5c6868b039e2b940048ac704ce2a9c1b28007171a018c0d5881900be2e0c3fd8de3170e26fc634928a84cf336c81880631cb2094c9b141cf800e2e340318253039e2e020d5c06304a62e04004805f0fca305c1338b8d03562b940e7cc3f0d1506ae02f8009182e018c5638b830e562d247538aa70fd60d246228c430296094c3f2826727722d745c68b8103d20f1463a87ff18aa3742031c0131702073c05587e50356099c5c6886b03562e2403180131702017c5c1839716ba0c745728fe319aa0e3406f93410296174c5c28b490d8233f218ec39716ba004c5c08009158e017c5c183851ea640344758b49154e3014187c36509ad06ae0318013170202ac02f8b830f8a20ec6888b330fea2e1c36181ab1fc633547a8838d0ba618745ae814b19fa2d220d5c01317021fd45c3831d0d620024563805f17062b941728f611352256c47781ab0c26181c0a541ab80122b1c02f8b8303d21fb41a48399061202d479f88b880c70c3c61f801317020c3c0048ac700be2e0c572806311d630148068aa706ca0e5c5ae84d703550e5e009839680c7109c5c6831d0d620b940048ac700be2e0c0f4830f076a004c5c08c2d06160d241b280b500c6346c5534427861e0ed418e86b10026)))) (q (q (ReplayFast.packedGroup 6 0x18540e490a92289095612a81710692017c5c5883f10560b345c48b8f00a62c041ae835b154e2b1c0df8adb05b6312c04690a884eb01346b2417182e22b92066c6190199095602f863a82e3017c31d805f17160da4553835116020d9c5638363166606fc02f8b8b107e20ac8238b8902e22e3a128c05f107e2e2a0d8c497116905c68c489d482df017c5c585ef0be62d240378aa68257088c0fa84d70876097a08cccfb02321dd4831861721ee45043fd8119823233ec245889302de400453890a502e2019c54480d10fee04ac9b44171a0c6122c449816f0c2e43dc07c907c82df33ec08c90630c2e122c3bd90f70dd605bc26d81710f6645020b8c70304a21f620b7c11909161bac67d87010e0e1f2412a412ba50e13fa08cd0630c2e43dc24586eb19f604643bd812b03a601748a0412b825633ec08c877b20c6185c87b8f17084e4502095ccfb02321e2c24584e902de04ac3d993831cf21c0468b800d01b612ac768416f99f604643b6878b0ef6122c44984e9025639e406d92630b5a201c0b7817107660cdc20d8dd70e0505c615a8274825733ec08c878b20c6186430b848b0dd607ec1178d4d074a1c0c84b800d048a06c43e5892d0e5e113a08cd0630c32012430b848b11261bac67d811902561e143ba87870cc616b406d80d1035a05c43f982df09d21f041d282b90677103c22742dfa0c6185c67d812b0f0e122c44986630b5a1e1437590d301b606b416f412ba0c6186402481190c2e122c44986eb19f613cc0fd85030eee1d1c06d85ad00b605d40b7831901661c0c19d90eb1ff2113c1d14119a1ee122c67d812b26d2150408c450389161bac0fd889319f6400454485ad147a4da403e44f3a0c6186424588930dd633ec7388e7909e64004544879689e733ec3a3870289d32c4c24588930dd633ec114822f1ce2418c30c804909d2036c03e851900d513a6397831889b30e2466b44d783ea3fc223fc2db0896312c6dd81971bad11f638d8d9e88f31b0467782ab0435118623c8b0f19522c446708c5708c111e6654880900c62c0c0038b0b10722c42231c46d0db5118657e800907cd109e3d9870321d608cc34990cc884b1b243808bae88471e2c7b843f7981a44021f6c5670ada4aa48548c4b032e06f45488be887ab17bc3a6876f0ef62e1c5c187270d863d243f343998c0a0e621dbc3711d350e66258886720a203842e6438782ce17c2146c2d30f962f5a029c28d00a50aee20a8417001a10dc02d92648543205456d8628830b15bc30886590d7e06143fa92b70b5206f442b806b0a06198211cc56f0c2247248c487830d7a0b640dc8caf0019083624586110ade056427581ff0091056630890731dc90336066937f001905261ca8e2a81eb0dd42b68567048a33a206fd0c313c9033e16d92a4814f06fc32c861503924adc85385a881170b6c9488dba8013033c0048253015620c404580df070e2b7459b8399167608345968beb157e08b44ac8c7d14ca256c47787f1069226fc05340df8012094c0558831019e022c1cc858314222cca067c3990116002412980ab105a08342c180cf142232446008b88819f08e40048253015620b42c180cf01ea15dc8a88ae301be052207ac0cf00121fa431082390732022c5f58253015620b4106805f18aa160c40286b101ea094c05582bb02b2037c5a98ba31a522ed49d28b0a82b3250c55c8a9915b23a44817811f87fe3cea067c0090fd2188411c839901162fac12980ab041a160c17b81590c4a047c407805f100a1fac3588c55069218e406788f315564844582411f847200243f4862101160bdc106811f02b30024310808b041a1a6c2c187e102961a8c1db411f87322fac0ac89a510220efc05340cf85ca160c06783f7111e31f44a888e5023e07a478e82a10dc10ede2c187dd0aee3d9c5a38d41266a2a920acc9330b0618940ac8fa3155508e66188008819f1b0c5578acf1b162d42045c00918620b44067800904a602ac4188fbd101208344eb87e90c422a7c0a480df15ba08e470a89cd08d23cac49c88ef0d6247e4172808a8473002412980ab1062033c7de87e90c422a7c404820d165a275c0a480df15ba1fac1a48c8515f20b8c07784c323f220141ea40cf8b0608e41068009076e033a1f2c40b12450f566378b32876f002412980ab01be214a1ccc80100bd0e1e0048253015620c42c18fbd01be24921b7d287272505e60bc86be86db06dc07f813e82b3255449988e902b2047c0f4836d01820d942ce801b061a3e8482a83c70c810db60f481590b062a84150872b1d2e1674613904f0ece1d943638208845b11d43958a30819f30c462a80ce841b3d4c00441d983d2433a004c39900110566011801f0b39044600b84bc8013076400440a785a21ac2004c05f02b20024621814900be160c08880a716e2002440487fd100a0f543588ae70c7224f491c9031224240c4554886d06d900261068c5900110566404924a801308340048c3f15cd0026025858308fe2aa41068b4b045a0e640558009100a1ac41df8639113e23cc0ac836d98aa2c0a0acc2f70012201495886b1018210ac1a78079080a399c1ff8e4311ca082c47f8c831be62b246978159031206bc45488b0845b108c899420d873210c459a41498b0608e208fc3ed1581041e1978dad0239033e6378c570459022e4848f1d190a) (q (ReplayFast.packedGroup 6 0x8458d882b171e20a45eb91c90d5a48ea12bc0eb1712037c5c6842b00be2e2c1cd82571cd1094603680eb171205140b980df171a017c5c5878b037a113c1468e6882e7037c5c6806d00a62b9402f8b8b170609440b98b4905ae0b7e4c78021163620ac3ff8b8e82e709440a280eb1712037c5c6806d00be2e2c0298ae5199e2b1c0b9898f199200849458b1b170e39a4414929b17ad05ce0a280df171a09540758b8900da017c5c5828910562e3c4f88bd716de0b4c2f38173089d09460758b8900be2e2c39387291692333c563414581be2e340758b8900da014c57281450ade15b45a4909d163600844c7825105af095402f8b8b0fce20ac2f18b8f13e22dba128c0df171a03ac5c481450ade2d24036805f17161c6c3998b85158e20ac16b8b8e828b037c5c680eb171201b402f8b8b028a20ac5c7828d0fb105ce0df8aa6828b03ac5c480df171a01b402f8b8b0fae0b4c5eb8e6881bf03ac5c480df17061dec4de40df80da03ac5c4812f028a037c4de86ad0f9e113a06fc14501d62e24036805f1716014c57280df102e1d343b7897f170e06f4361844d089e1afc1a482db0ba62b1c0b8c2890e5207a4437414581d62e244b9856d0f021f42097c12f12e619742b687810d7611143eb412f825e26f44bf87cf1c1d04be06f881725a225fa075c251171a017c5c58833211901c64b98c11089606f40a2406d80be2e2c0298ae500da05c41a8836706d22e345808ac7154e104c1228b8f00e21d22049c6590cbe279432e83e11f5101c616d85670fae024c067406d80be2e2c0978b8f01d601b40b980710fb22e22038c12f00e22e3a0b9c12f171e0fcc02f8b8b02e6091458082b116360b7c4b9856d0e910b7e0298ae505c6017c5c589e3066e01c45c4856f05be2d242c187f507d6029c6878b8717062a9c3a6897f0d861c9c2fd81570fce263c4c68cc91ca62f9451887791abe300c239846d00b2039c2c043378cba148c40b42df96ba017c5c5856f16920f544de42b188123eea0b9c05f1716159c3a4412f80da105c20a800d0fe62e340b987d9025d05ce02f8b8b0ace0e72036c05f17160ac40368173082e00342b38b890fe607f20b9cb8f00da017c5c5816f0f9e26f4075406d80be2e2c0368b8902e607f641f8b8c82e742340b7c071171104be1288b8880db10fc21b82b100be2e2c16d8ac700da46245c7812f170603ac06f877b102d04be02f8b8b00a62b940f4872910562e3406f88170d7e1d343b785d3170e0a24361886e81d720ac5c6406d85b62b1c21f843b00be2e2c0298ae50d7a1aec1dc8b8d1cd20fcc6dc840d16022c6c6e8802111e60b7c5ff820b0e062e12029c05f171601b40978b8910562e3c02980eb170a1ecc0b7841502e60b6c21d8437062e2744381417381d62e1402f8b8b00da20ac5c7812f17121a1c1668c3a82df04bc5c4805f171601b44158b8f01d62e1434382cd0f662f5c1698d3a81d704bc5c4805f171601b44158b8f00a62c0412a80eb0f261eec3d687b923122e1c864800d0d9206e46598ac70e3a35a460589950fce174c35e856d0f9a42a426f40eb825e2e2402f8b8b00da20ac5c780531602095419b8417082a0b348c480eb05be23ec4cc816f05b610fc56386bd0e3a40120b7c05f171601b44158b8f082a46240978b89082e0b340298255101207f43eb87e70ba605bc35b843d16ba196c02d82c5062d03ae0978b8900be2e2c036882b171e0cdc20b82cd00a62c0412a8215158e0b6c0b9820103fa1f5c5a48b830e9a1b0407588f311f633244cc8d770fce2d742fd82b5154d03ae0978b8900be2e2c036882b171e014c5808215158e08045c186c102e62d242068b1b05d6432429684152312105c16683f304aa278c19780e5074a2dbc92f8c8b154e2d7407584750b1e3e6a1d2c6230bc6127c2be832986521f9a19bc12f1712017c5c5806d10562e3c0298b0104aa20a45eb89f10cd60b4c5b781fd074a2a9c2f387e7131a2f9468283370a3e08545a48173158d0e961c581bf14910cde5b78b0100be2e2c553893b1c2e38ca16fc3f3081a0fd2166c5670ada003485492e1082a0b4c901428f882233a211fc2db0712112a0fec12f1712017c5c587d91c2637e48548b49028e1ccc02583ed158d04be128806c824b060c0d7406d971a4234036807180be20cc5c5406d971a01c40368b010fea2e1c1668b830d86017c5c583df17123f743fc908d154e2c6c803831707122b1c4c38b8503fa04947e68795025d04960ef8b89211a1fe458d805f1716261c5c2872906ba1a6c4f18b930512263c4ca898d199234345f2921114d22dbc11f87951dfe2d745a4856b1b5211d409241fd80be2e2c3948aa706ba1fe458d81fd211901c65c683df00be2e2c8468071102e2794147883317120b7c58080f50fb501c6846805f17161d2414b82cd10263f7403882df12fe3f845428b01037a0dd407a910701b2417496842df83b61fd45c382cd17061b0c1ef805f17163f743fc908d154e2c6c1ae8071158e1ca44c38b8503fb07f45f2921116de1e5477f8b5d1f9a2d2482d828883fb1ca44a8898d05121b743a68d0f1f9901c61ef8c4b03fa01c2166c05f17164234166820313ca2dd43bd8748859b017c5c58f0d0e910ae6040865701ea3dec35b82b90872026c24087628573020416d844b048a0cac91442b5837e) (ReplayFast.packedGroup 6 0x13a60038f3489cb001c83b44db800e357226bc0070e41125e00390348903001c7e64461800e3f220f8c00703e11156003872c887b001c9a3443b800e3a8221ac00724b910ce00392348863001c7164427800e449a20dc00722cd105e0039140881b001c83d4405800e44fa1fac00720d10f860038f2e87ab001c6aa43a3800e0e8a1dcc00715a50ece0038b98874b001c4fd43a1800e2cfa1cec007176d0dbe00383a086a7001c5864343800e2ef219cc00717850cae0038b548653001c3154313800e2dea16fc0070c510b5e0038b6885a3001c57842ad800e2aca146c007175d0a160038ba484df001c5e5425584be0e54025425386de1c02128c5e7156908e62f1849f065107f62b484e4819b1ea41b58976816f27c422a87bb001902ae340837d05b6104c6ad92e108aa0962031c04707061ff42b7861f23120db435e86b709d605d429280cd0ccd004e2f985970b3202fc3204009830a41c2003c007187e07f2003c01300c602dc00482530156001c73e4013830a05cc838800780a607f463780b7000e004c00481fd0472403455187fd01560b443588ae1004223cc561836504a22d6c9088c5508c1094661882398ffa08e405bc1fd05a21ac46638e5900a61ff43fb80b7002620bc62b87eb18aa40245b88aa90692118430d88f3242108e6003801300124c92118c80100a507f61188063001207f462b8b2e846305cc4db41fd84a610c403141cf855a09ba0e3c17301d506ae32880528327277402941858fee014a0b9c7fd00a505be294832a8297146c2d64145900a014a07cc6b1164d03ae0558bc481bf0d0c42c8d80813f0f94278405f85d2102a029c0531702017c5c588350c7606aa049c375067d02362fd8d2c8117071c3b1405380a6017c0e740538116014c5c4805f171642340fe408b80a605ba036c37f0509014e0368053011a022c5c6408d8f921f2c3c0897f12e6197c807408b80da014c3e5805f171620ac5c787bb0f724624006823100b6137a029c06d00be2e2c0458b49102a2b1c0468b8d0126027c318808d171a022c5a4881500be2e2c0298ae501be263c63680f901d608e473440f9811a2e3402f8b8b01162d242b7861f163239a2075cb5d00be2e2c2b78aa7009222e46b085f30b3e052c234902481bf02345c6805f1716014c572808b1692205456383670ade20ac3f38b8f0ba608e458c8b5d0be62a9a04fc08d171a017c5c5805315ca022c5a48815158e0d9c2b78d43154e027c06f882b0fce2e3c2f9823916b9037e0468b8d00a62b944c78021163602345c6805f01d62e2a04fc08b169202345c68815158e01b402f8b8b01271c740b9408d80be2e2c0298ae501162d2440a8ac706ce15bc04692b7102e350c1da83d307c62a9c0c28b1b16ba0b942f98f1d11ce263c14480f9170502360458b490ade3bc44f2408b80a62b9402f8b8b01162e0c393809f171a05145c286c10326023456381e9012619645ae8c27182a21ca049c05315ca022c5c1808d158e07a402f809f171a064c5c58727102e436c1da83d30ada2c6c3ed895d088a239c7bd898f20090236045809f171a064c5c18145170a1b0402f8b8b0e4e01b43c9805315ca024c40b83b507a62c6c04682e515b62a9c669898f132a239c6058307193a02d445c8c6116dd0236045809f171a2e0c0a28b850126205c1e990db05b601b415f825101be029c21a808d034610a2049c05315ca017c5c586310cb2024c5ae8aa708ea272a06fc06d0116027c5c681931706014c57281b908721ec440b80df170d0946045809f171a064c5c1806d00a62b9412287af0aa62e1c06f88170872029a0c9c05315ca017c5c5835106ce0da45808ac7154e14040df8093048a47f4053414580da014c572805f1716375c0a2835106ce0da45808ac7154e1044280414580da1eac5c38dd70372022c04f8b8d00be2e2c5c1872700a62b9406f881721b60ed41e9856d1ef62c6c4fc85d3158e1f9c0f48a7881bf017c5c5872713c618c432c89e516ba09e42f784750fce263c6648c6d209a36a42db40a79c3a436a04fc05f17162e0c3938e6900da1ecc0a28b84811701b402f8b8b014e1ccc38d8ac7170a1ecc04f808a814f037c5c3805f1716014c5728251171a1fcc3fc8b8f1636064c5c2825519a62a9c0df80a716ba17bc3f3834906ce392456390db04af0b6c67c42558d9201b43c9805315ca017c5c58995131a265c6058be51982367c8a988550f4a2dbc24a849904aa0d441b48b0115ee2a9a12ac20b00a62b94172806d00be2e2c4f18255154e17ec12b8b01051a039416b8d4b158e00fc08e80b518c222e216bc2bf048a0ce482e85470b920ee440b84390d750a362e88347057e417212bce67080a039c15b42558c122bdc2e687231601064e0298ae50ff22c6c17284c100da017c5c5809f1e1a064c6eb86e7158e076c5ae836710e6263c473895d06120ed445c88171bce10cc6a3425180da017c5c5814502e72e143d98e68828b0954036805315ca017c5c581450fce20ac66985e3171e2a9c5b786810f761ee41a9800c828b017c5c5805305be2b92075c82b0625037e036805f17161fd43d6808b9cd22e32036c06d01d62e240a2817301162b1c06f8b8d00be2e2c1288257170a1c7414682d716920cde2b787d0851b094403680eb1712051406f8b8d00a62b9402f8b8b131e))) (q (ReplayFast.packedGroup 6 0x1ac05883d905b23dc422587b506fa3d02235c4c50019117e16982bd0fad0ec684e856d080e36441a384431ef6170c35d40a1828a02821a6c5670c261aea0c5c6cf0b41056e91d800c82730fcc56d40a182e603ac0c28339087a0fac30780d301f204e41a9864b073a1d341d8818b0736028436786d10e721d341cd861703721d643ad82d702b6240c4058933069a02d400f82d1148a1b9c73b90a900d6182c0a6817c869b0b5c2ce84690dcd02861ff87e3120a056c39b80a11f61056e1ff880d0755028645b89af0fc62414447892f0c2e1d643ad82d7074a1cdc136826b101a202c6f985a517c20cac22f8f6d0b3211ac0ad80a10699117e2e98e0108c1062e1d880f906a603ac1ff839d030a0ce43ac875b087a0fac30780d302720b5c325869b0e9a0a3428d86c91e663ec4447888d0fc62034405895f135a24bc4828df30756062c39d826d04d616942d885dd0a761bf442a821507722054100832b05a2117c23584cb003e166222fc59d08be007a2d2c66b05ae0e94189866f0c860b740ad85990bae1034247d28f06550ec60c28339087a183c32583eb01a604e416b83530e9a15dc189860d0762123c681865b066e47842d2465b8c1a123c06983532322169232ad0a90ada497a2d2c28d0c1a03e407583ff05ae1ba432d81bf055a195427a8cf907de111422380af0b4a0c64168465587fe01ac9c583b90caa1e6232dce7700d60b6498687d3057e2e7a247c6e71dfe0e6c0dc8e772716280424743b18c9604e416b8577062618343ee8185067210f430783eb01a603e41ce83a50e9a055c0de860b25a21a5435c856f0ad618241d886e707364644210c14d07dd0ec61ce826d06a603ac1ff828d0a36085c32d83ef0286313c1d885d112061254210465b89da46443a286ed12da076c442465591e6008452282d08b7317442dc85c88ca30d3c15645b98c120394156834f065d11962328f108b4b03e40a180b1139e172c481860911d20fa415645a18da2007a09cc13909bf06140038338827304e41f5c5b90523061419c41398e9a0d0c09c86e683331b2424f916882730d0c14883530c961d3424683eb067204e42fe861506260ab40cc909d215203e41688021069e23cc90881c683330cac37485a10b46123426f82d900d606f40be81c7033205341cd44df9c4e1f4c3ed8ccd0d521ad422782bf001a122e0ce83ee82730d0c246864b05221d34245813901d6169465784df001a1eec3e945a585b20b4c839806b231206f435c413982720cac0cc86e886df06f432d844f0d720fcc6bf4199903212340cc82db1b764e2c5cf82bf1c1d06660ed8819051a12342428353073a0ee438f82151ba6259c43881990fa62e7c15f844f089606f40df901906dd066616182d9048e01ac1a48d2b0a0104e624684850dd20e6c0dc81990cb641cc2d2938b20320b649ae804d08a604e41b74199873606e404186b90d7e06647da87cd05b6150c4e887088917192c1a1874d091a131c2d481ad0dd10d0e0c2843c8523192c3a68611091610f41a186591a1e15bc2d4817701c60a443ed448b8c9618440ac848b0b720ce432c85a68c9b2d8c52290ac82234b84314800d21ba042c11a81110ba1192e32081c68c93389494c810b0b9918ce5008d450c321c6212ac2db04aa18ca323c707096e30bc68c9027009607d412f436b86d6013c4938d488c8b061420b4641830a101231cc6390ed10a9e10a92ee839f0a9c0e7463b891a1d7c4e4463994ea35d231ac36505590d0e1ce83430e9e0a12317d07f0ba116e61ce875106850836364879d18b505660ac85b92701056610681590efe3bb2315d03d15b6140220ac501082a0b3c1a48fed207918a63dc8db882770e542298177027518961728c2a8c4708bc58946218c0a4174820800c8c3b183475e406380c60fd2307c173043706141fa40018df20aac10d80010c1d176e82e8ebc80071c4c0014011893e004205cc5db0171054e33f8b2080a7054c029414f829e014a27cc4f900a5186e3268052829b053402944f789ee014a30cc68d00a5185e33e80528c2719e4029460d8cee014a305c64b00a5181e324805289eb191c02944c78c8a014a262c4f500a50ebe17283ae82bb131426340038006057223fc38908fd005e00b87c68023178c0084601810e2f4215cc3890571156e2ad8338817315ec05c45ff80ce37922fbc2991f7117b69178338876f149451640e38c22038a104c733076d02361b8808c803f007c104436386c61a12091c12309c100b6469802c8bcb1ccc37f402380461902036c24500d9177e2ff8ca08bab17ec44445cd86ea4a0a2e0c05b1a4516e630c8e568ac718142b145b78f6a345a2c7c38921dd16060348bf282070e0c08145698982368a162c97f0589157e90e82848aa7439407c454ba55e0ce22a3d1bf0509151693d82d68a8345fc075452d97ea0ce2292cdab01d5147e48c83a0832f065c85f40fb81f60ee2130c0470c3e0db413044339bae3392130c229008e0982081c103192d0fbe317805285c305cc2194261992e098491683ee84c308a46a8826105c237d2031d37f00c50fde579833906c62d02003c00707ed146e0038eee8543001c1504425800e109228cc0070d41140e0038bce8a03001c33944ff800e1a62069c00701a5013e003804e84e3001c138412d800e04b2279c0071e15) (q (ReplayFast.packedGroup 6 0xb5414c92a480e30cfc038869b001101c62a0833f00e20d8e4198aee868301948ff4071867e01c43c3842680e30ecc281833f0a020d240338427010e02143828070867f08fc280850306920b6c3bd8173067e0d0416883b3069e297415643418a02140c16d823f069240f41a88a5d15cd0cfe2a0869b08090af61f983ff0892427407c423f86a608fc15dc2bd15dd08fe6688353207a0d2411f85030a020b6c9518835160508fe1a98ad9207a140c11f8b0b06822c0c1b181bf0576150419f80a792e60f8c1e9897f072615b48ce91612086029a15dd03d0a0606fc20a91892192159c15d86ba86830e041a942bd82e60af219fc82b161d0cee30485ca847f0d4c11f883307590af64198540847f08fc1a942a181220b6c15e84e70f6a025a131c2db010e159467884e6836b06d46eb423f907e2c3a0a4c78112fe25cc0a4417b85ee0d9c07d416982e6109a094c12907d5044690b8110825f125424e85c90c0a0caa094c01709bd02de30b84da81571cac78340a1883a04a200bc0ab05ae192c26380ab05ae13f432580a10e9a051400b80b7081e091421c843f0ace343c3eb843d0a9a1c5c1ec40b7830a192c00b81b901560b5c27e8a050e9a10f41cd80b70bfa172435b8edf0ace12f205bc0b7073a1d34325801703720e6c14686c901560b5c0a280f901420c4c097800d02e60b4c075844b04c60dd4168412f862602dc1ce874d0c9610f400b81b907360a3436480ab05ae13f495c814501f20284043862901d6098c1688375229608fc6f4841f03f61e441a240b78e9a005c22287db073a1d34325843d002e06e41cd828d0d9202ac16b84fd140a159c35a812f1dbe4aca00bc0ab05ae13f43258145140a02841ce874d0d761ae405380f50ace17f421e8245016e04bc364828d0dce1ba400b917517aa129205bc6bb0ace09142b6844f05a60f62055c4fd0c9602842c180b7015605a435d856d0ace0914227844d05b20b4c1bf806b001a136c085814d034905a605b874d0c9602ac40b843d09fa02840dc814501f20e6c0b48413081e10fc5cf4169837a160c0b482d101ea08fc398834116c610c20b4c39d051a1b240df82ad037a069c40b83390b0600841df889f06761adc15083b900a20cac0b483130aee05ea150c33f05410cee0df82ad037a069c2b7856d065601ac02882d9202e0ee2055c64b0c0e02dc32580a10e9a02ac1cb839b048a06e42de844e815710f405b84fd0c9602843a6844306560f7c05585bd0fb62e7c359833a8b7b0b642d043df8b7a0f7a2d0c4f50b4116f62b685670d66091422782d90b43182c03543df851a0c4c24f85d70aee0e7436486310fb61f4416d82d30f260ee40ea895f12ca31b44718a610b7a11a407286ef083e0f7c12283468887192c3a6856f066e1f6c169844302e61f0a221c74d07bf182c1ef41698ade1f6c1698815251e012419b80ab0c0a332a05bc169016d0cfe75e837d102a095c0cbc04b1c3e01aa0b4c64b072610f43a6833e816f02840b4858309fa192c3a68343016e0e6438c84110372042c52686bb191a37c46a2856d094a3e2a05bc34302d213f432580a10e9a02ac0cb80b71d7a0df416d8441902a012c9168b9e832f103c21b8b9e816f02840b4864b0e9a02dc3e887d30ace0b4c2208111920e003205bc74d0c9602842c1816906860d0417b83b909fa02ac075851b051a0ed45fc80b705a60af481f87db19f20ec4156856f21b603e4060836506560ce417283070e3e00844728111135a23fc27492c2816f05a427e80a10c961d340068a51028a065a055c413016e4b8405586e9083e415a088c3b905ca3c74475896f18160e7414686c9065605ec2bd85790222083488680eb0a360daa1a0c2d106ea03d48e9809308be107a0cbc56725a21aec0cb8443088a0d043eb80b10a9a0fba0bdc0c106ca18920b4c4fd0c961d340b485670b421d34325816902f60f7e71382d909ea01aa1cbc64b0ace1d343da87d082d3160c27e80a10c960e743a6812f09e61b241468169067f05ec37483971da505a61cd81b91bce136a097c313025e15dc0b4412f8c960b5c09783df21520f741ed843d0cae18ea097c2d70e9a192c097865920e610f414a86e8825f0b4416b814501f21d3432580a109fa0c4c0b980eb048a281409790db087a098c37386e9002e45d414a8bd5040904be122856d22221aec097833f0b4b06e46eb433f848a10ac09789731efa1f0c2b680a708be110c19f42638a360a34050864b073a10f419c815900420cac4af849f03aa32fc1dc820b06fa0b6c56d804b04c505a627e80a10c961d340b482d101ea42a427a85a18d7611143ed416982d20e9e0a280f882d30bdc18983b50142091427e864b0e9a0e9c17292bf125e23942d0843d14fa0ab40df837f207e441c16c800d07e203fc0b481a48b43160c1da89730ada197435d86b7037e0a841568f1d077113f60c284fc8a77185c309800c8a23174c717849689fb192c050839d0e9a132c14684fd048a14443c9879b0fa603ac1698bd68a2302843a6864b09fa0e7419c84cb051a1b2430b800d05a61f6c2b780f50d5a0cac1688145208e03e41dc802112be0754306831289fb159c28844cb8c2e0e6a1ecc3d9048a159c35d843f1c4d0f661ec83ef09960f1427e44cb8ace1534968919687b30f640dc814d1ee90f66006856725a2) (ReplayFast.packedGroup 6 0x3ea20ac84d06d2104c55b4103909a0da40818ab6882706fc82385da88130e044c741b1807e023408e81af01d206c2202c62d0e810fae0f183048247125409143e59b4e1b72066c53f019900962bd8579132a302c4c78cc905960094488856b184e000a1f1c4a10aea102c135879f124614321efc6c30eae079c36e43d9999231b448592ab0dc10f56473900312150f4e6d487791d3e15ac16543b3a6fe176a047c5ef011d0eb625883928753422420c85da872f12541c9c60d0b910a8616b83130aee1034150438589624cdc82e8be087033324636890b2556309a1b3c01f0be23aea150cfd9055901d61bd807512ea0a8202fc2e700bd0d8e24a838486bf125423c416382c60c121a8c56908c50d3e078864e868313dc03e433b8a3644bc146433590561f9c579836915690c960758ab716b22ea457a8bbb14821c9c1b48c5d146107260df861503910b3e18f8b77207d0b1e3a986c301d625444c686dd00761f9c0ed8ad70bc6179c16d8b591b2e2ada14ac1910751036611780d8847f0d4c07c80d31f7d05e6094839d06560a1416b8455204208b209dc06b24c20c6416f8178814f13d42d090a905b21dcc0a8845280e3428403e40098012013e0b98644801305cc09d804f062605a400480710a02140c1a481bf102a322456d832b076a029c19c823f0c62168426382950a8a175c1638a6112662694408823102510b1e23486ef08a908fe28181690a0200246dd804f0a0605a41a4850100e232240df817315b6029c19c82d10226427407c8021135a46741f98009102a15043c982bf10420034335819d0d724ae41f785d304e213b48c8823f07aa1b9c142423f8f26013c2818169069214040388c89037e05cc56d80a706720b44089909d01f200844af8009102a0cac09d8313047e0b8c45b896d058e0a343d58519002e1cfa163c49f22d20c9437e411389ea044c888413b82e608c409d41b58ece07ac36e413b8a061404038800902d20b3c6dd81b50692140c2808071001205a416782c702760b6c6dd87db0ae226046eb8efd0a42068c24542c785b62b6c6dd8a5d1bae0b1c341833a859f150428c804f02d2140c00b85b1047e0b44038828d0a361b2416780f9066a202401083bf080a20bc4d681bf0c12005433586b90c6220444d3899f067f25bc47f873f0e8213a429c826b0bb90cd60278290859f013c16787f906710b3e2a085010a0605a416d800900e2202420281bf15b61824158840906aa10b209dc5010a0605a4004813b00e105a60c28168854337f410c86cb081508666fe86f50de608642e742639bfa173c37d41c18c1205220ddc097010a098a0a4d05d275904ee1508dba809f08fc1a8817315ea0d8c280823f06a205cc57a80710a060d2416d804f254604ea027c23f06a205cc57a804f027720d4573404f847e0d440b98af500e2140c31581bf014e4122004c071047e140428180090292013c1a8817320922bd2027c1730a06140403880090292105c281850100e200240a4834905b606fc56d92a305aa016c02783f102270d34158404f80e20d242818501009e151c004823f05a20b8c0dd82db0312052495182d50576151408986090626174c02d81bf06720cac7d983d10e8e03e4010891702761aec2ab8921038200f41468e07099d04ee35487d882270b6c951805b05aa2b6c0df8f7b0d721afc03581a30ace04ec548825d2116183408942bb837e18540e4834100d506ee1a4850100e2013c004850305b606242348455037606fc951861505aa072402d855900d506ee281850100e206ec004421d9a124b920a4c2db029106ee16d81730292105a0c4c04712420a5c1324071847e40f432882d0801305cc027818909ae0aec11f82d105c6151c3a685010a06109c00482d5037e01c430a827108aa3e6c3fa84f2831305cc28082bb009e140c004861f03121fd420d4189837e06243c4419387ca11620c4c2d50f1a148c7f3407193ca3f9c2ff852300d5013e11f804f06a205cc57a836302e62bd43bd9048809f1d3411f85010a060b44171834f055a05cc2a081930ef61e2c3be876d0376146420280cf00b605b4027866b10361ae4830827107de13b423284252721013e3a681930ef60ce40b985410692140c280807105a208fc171834f0f161df43b682db055a06ec15e8519080a033c1da82cf1022260415880f9004226b44798157074a08ec41080150f26146c3d087a3067e015c2a2818924ea240c45b8ea50da21c0c4c0820b15220cd40bf819f0346013c19d80f1062506263d1826904da1cf4841863d0596229c4618189043a0cd219fc1730a82064c3bd85030a0201c4168823f069e1e2c16d82ad03761014067805b04e2015c35c813b0a8a38d419f42cf83261dec19c82d100e2140c280823f069e0ab43c581bb06920b8c0b985410efa1db416d82bd0a32260415880f9004226b420280cf00b6055c3bf89a5133e24cc47f927504d209ac16788210e7a22dc13880570d721514306833f8aee0c4a167c2d1004226b449e8503047e0d3c1568501019e016c18f832b074a19ac40d835f0d7215142e9860904e20c8c189849b05ba190a0c9c173084e08fc168834f055a01c4280850306921e1c3c283e3067e064c32f92a5059e0034638819f1c6215ca19fc503047e0b441a782ad0f0e06ec1f18349089901c60b9807085ab))))) (q (q (q (ReplayFast.packedGroup 6 0x61420689ff156a46c45d88b7d06d2030438786c1205a0a54609898f132a26344cb82e705d231b46058d05198247ac94f8fd908de006402f8493116621dc41b80451ec6048204bc2db06fa119412e87b1044a11e2044c17301120c3c04b4103830a139204bc1d901d60b5c1688089062615dc04b85d70656040c0048353046209820b3c88f12a223940b34261830a0b8c1428339025213cc418888f074225444cf88e5063e18c440883b5019e0ee40f481679e4a1b82081c1d905ae0c4c04b85d7065615dc118818503b20b44142808902ce0ee419c812909e6040c13080f9064a001a15ec6310699025e11881d905ae0c4c2bb82d1050a022409484f3012e0024081832b07060ee4395848b0395040e0c283490672040c1dc83e1063e0c9431880f9077e044e95f934e812f06140ec84f302520b5c189857701d60b4414283390112025c22a832707720e0c1a982e310620e840df82db072a2b6c0678113057a427422180f88707061427483f4864f061419584f302520b5c2bb8285067205e4395863118420d4c0038123837e0d340364097830a03ac19c861f0246011c18e8831012e0e82091c1850ade0c4c2bb80eb06720ee40f4832706a60b8c418888d0742301494786e10cd611a40918962864f061419c83130aee0ee413080f907ea0c9618f837f00da101c2e08b2484c34afc47289be83b305cc0c284fb0462061404481d90bde09847058b5710562d62130c1850bb2152c4158b7e83b3022425e826103b20c3e30482f59b9a3464158c60d0b95098617a860e83b3098427e818504c22fac25e808903b20c3c19283f510560b6c1ca8adb1776049c97f8b1114ba0fcc15886c305c6110c5954325905644b2187cbeb03521f9c4c78cc9258a4bf491f41d9830a02240ec882b09ad09860c284bd01122df45dc93752362061413083f705eb0024274817a84c306145d3869b021209844488b570e4e10240474261830a07664c584af012e0fd20b3c383020504260c28ba713fe14b456a91cb0fce05c4434898f0eaa1d5c1738cc918da239c32986df0be216540b389ba82073f4c130408982e60614044810306720a1416882d7055a03ac0848fef06560bd400483531f12082c40180f903b223cc53442f5830a3fbc19582d1050a0ce477a8803077203e41b28d8b05ca0efc3ee8d6c8213061408180eb05ae0b441568339025204241a9883107420024279828501123bfc19584551de60ee40ec88f3074e0fa4534843f11d507660608c6d11ce372c40780788213040c15682d705a20224084836106ca0e8427483b8821306141cc832b05a20a141fa84e9077207a46c5830f0fc20c9a081c18509f608c40c28503097a040c04481090ba60eb42304109830a04243068be125fe0c92084c0091056061434d89ff161e2ee455a80c10c1a2f845ab872708c6023a081c18501120e6423084bd09f60e640818ef5083206a43f3898f100606140848b1f00422e9a084ccc9021200847428abd153a2c547ca8d8a8213061455a8b57061e2b52081c1850732040c08484de8207040c2394109905606144ff8bb9156a2d5c1b4872705ea1b52044c1090012076416880eb06a608c417182d7062615dc1568285081a04a41ce84f30112242c79d881f1e5107660c284fb030a0764281cba709fb20ac5d441d9821213f470284bd021213f43d5882b030a00242068b0f0a060fd466781d88a070614206889116ae47ac675808e83b3061455a852d15aa0cd461b81d889fb061425e84fd09f514064158b6a89fb0024280882b17522eec0938ab716221b0c27e4501830a2c3c5d39375156a46c427ec2e3052913b64158af48213061408483f4899f18fc0114473a25a135a084c40d099e0a1416882d7055a0c4c060857709d20ee4239836518f21eac084832a89d30b6c1be8465086511ce27982d7062615dc15680c1050a10341dc836518f20cac2b784e90fb21f4416c898908e60e9a274cdd7082206e430b84db144a1682267c185099e3bd427487ab021315bc2db87011f123f2c3e88245095608bc3de8771021200dc0dc86170349133e0c284cf0096139c274d25910564c62273c2db1aa5133e2068fd3083212f426784d7830a2f1c5d48ad7177607a46ef44cf830a3f4c20c84cf10562ee2267c1851fa6133c26b84df90562e9a26bc185081a1b0c0b8882b15a9133e2b7874d164a471c3ed800d05b2185c0dc85a109b512f657a84b1830a4122245c2fd0d3d11ce0f482e5257e25444728e8b1af20cac18f82ac87a7426c4dc81a885eb1b0c3f3898f1992239c82683d31ca50a562f980c1203d031e0f486c31992239c1ef86df12ba0c2423983bd0e86031a13ec90b111e23cc4728e6705ea0c220e7c37f0219072e14282d708aa478a044c313055a03bc17182d7081a03042bb890b0fc63cec202893d11de0a541ff808900360c1c13e81ce813f44dc1d2828505a20cac16b8455002e0e74156828d0a361c44518856101823b0c4a889590af615e424e8c2912d231f437b87410e7e372c0e5850b013d11e6656800c88cb06e4208845088c7263c6648c6d11ce36a43bc8dcb070e01e2224c2b1089d10f6497893917ca23bc53490cf041610f2221c88d1f5a10fe602820b0dc210f60ed8254885b18442754425890a053a20fc6d1075d10761228110883702d42c74419a4e6) (q (ReplayFast.packedGroup 6 0x3ac00c8577062618342bc857b0e221b04060858d055a09c473f8353003a1b6c1fa8c0524be06fc4d385670d7220442d083b5077e0b6422480f8803b030406187670eca0b7400f8897209a085c4798627065a063407b40198e221b041c0936f052a223c7cd8f6f122e257c31e89510ece02ec3d28c2703c6006200dc7110d820b5c00e801b038d00763f082fb05fa31ea00dc1850e221b0416b87e105c60d4c19c801b18f21a7c63d83b90e9a04a40ed8831012e0e8200dc18505c60d4c16b8339016a030415680071e623a24189400382e60224000828d05ae0b4414280eb00060d24004801b003a15dc18986050c1a2eac1c982b11cfe12a425682ad01c200341b08f05081e0e8200ec18500120d2436082d705a20ce4447895100b206d400e4059830a1b0444788e506721c4c1dc80591ede1b5c418830b07420ed41df82db0896101c07c4059816a0304156861f008e262c1d9813d092a0c4c0729168803b061419c82d70d82223c49781e512a2242c4af88cb00120c8426082d10f8a00742cc8631000e0d24360831f055a0d941dc8815199e0b6c3a687930dba380c69b401d830a1b0419c83a50186030405d830305ba1b7c43b88dd11fa008c021883106e6444c10782c90491006e17283a6800706140448001050a0a3436082d705a20ce402c80030ece0f1c0f5830511d623944748c05111e2694370858b1021000e0c2805900020224146828505ae000c38983b901d615bc26086c105a20ce41d2869b07ea20c440a8ccf0f26024415680c102a2181408481890c1a243c35e86310b42069c3b9839d003623ac476896f18fa330460c859f0242142400e401b818235e400d86d70ad6167c43a8939008a3f6a0c4c0c1111e3dbc47286d71af105460c282d7055a030419c83a5062615dc485888f052a227c49e892f03ca0b7400e88b1054249e2048c2db072a062202cc18500020224146828505ae000c38983b90d820b4419c87e105ca0b8c07c835307ea205416d840706fa06249c4844b08a20ab403483b5034e0304490803d0dc6048431f889f00b2239c82f4059830a0b9c174802305c60d4c17280f90fc20ee4260881505b6101c1be874d207e4e2422883d9055a14140d3889f018200740904003830a0a3416882850672024402c83f50212000c3b383c703d60c146348c2482130614302856f06720f2431f80c3060e23a430689a5121e1af440885a10e9a04a416c81508007061430285b10ade13043608339074a0424306928f121e1af41568631034e03040c7904d0036227c4af88eb0242301494982dd003a244c001418f8af615ac01182cb0b3e31dc9494059830a0a141688091051a1b0419c87e105c60b9c174835307ea073c15680c100b2063c011842f0ece0f1c1868c690bd5063e1e4863f031e16620ecc631001d016602c859a8123061414686c106720c4c2bb83f50122223c4a8892f11ca076414a85eb0ece042214ac3c90c7e030c63941098d82223c49788e503b225442f58109101a0faa0ecc0bb1dae203c18341098d82223c4a885eb0046202c7b64091830a1b0419c83a505ca0b8c17382e901f20d4c203809108de017c08480550ece0f1c0f585eb1f3e256c4d288ef25122042084c47708de0cc400f8109079218fc0c7c939126623bc4d2830d0db22042084c331003e2262048c57701220ab418f8adb0c62255c1dc40918aee030479580599ae224d43a68c05102a1b7c0f483b880330164165892b07221574236849909990006000919b030a1402000c173030a0004281400f8c1a243a000c185097a022400c8b4f0002003c1c186c107ea20ac5ac92ff0bde02444c7902d082a0022048c5ef199231b41c092931aee309c2bc87671016078c00f859e801f06145a78bc716ae22442f783f5001e1f9c19a8349001201060df91070bb5003e0c28bb10d8217bc4ff869b131e265466488e7070234348e28d770af615e40f481e303d618341c88875001e2ad4020925f0aae1352007c18513fe03044e58df70a2e0e1a000cb4f053602441c186c110562dfc0938b5925fe127c7aa800f0702245c49e895f131e13446de8c4119de1f9c858818f04860002048c185178e46c45ab889117622df43608381127a257c6b3881b225d00660ec8019030a0fd4306928e803312f40ec8091011200641d681088123183c0bd928f131602443b58ada821306144158a0317662dfc09386c10bb240b44c78cc918da0084826890b16560b8c1fa8b11063e101c3188adb0ca6336456b4019830a076425e801906920fdc0bd8c89063e016c40a4019830a02245d886c10e1e2df48d8854b178e076425e902d131e26544c68cc9209a242c6058d0505c64a7c5878109003205fc33887b107ea314c0df831f06fe333c0728a830c6202d42ad401985c6006411d835f131500660c286c113fe2b548e5878f003104260c2869b03662ee424a898b0211076626084bd01121a6c14a81d8875b1c3c1c1c82b17650c9e70d8330852b18142b7829517662adc1b485f3018240b44cb8cc10c1a0ac435e80e5034e046a14ac82b030a181455a83690be608c414a43258c0a15bc48786bf1fee417214ac185176240b44ca8c0b0e1e09861cb81b283b3061420681d9178e2ecc55b81270e1e1b041b480c11ac20a54816863f05d2263c4078f0311ce10bc18641d99056) (ReplayFast.packedGroup 6 0xf404d8b59010e1f9c2e985e30bf62dfc55b81bf130203f4341821c810f2d648968b1105c62eec3618a03131e263466488e712162f943bc8a3b1f2621f422e81db03c60954105832d0c4e0fcc0548adb08160c9c55b403d97762b5c29284d72516174c4ad8c0500c623bc4ca8b5925ae17542f18b2b156e2dfc0e48153213a02f2003c18507ea109c20b800126ea2ee401e80070e4e026c5ab4007830a109c1fa8fd3178e2bcc20b8001010e1d3405087e7000e2d5c2fd8ab505aa0aea003c1850002025c003825116f902860c28af3161e0b8c4c7898d19922f9436e81db01360954105822701ee189c2fe905d1d6d026e2638090810f061458782e305b61a6c6dd88150fb6389c3c98dd70f6e2d5c7e28b29239e021c3f385d30bc617ec5be81491569021e0c2898f131a242c6328be51042399c33580e50b6a2df436285ca807b06145e38af307ea109c20b800115aa472c296803d0dba05c44a8895b0ba62f94477806316ae01342f185fb16fa2ad40a98d65037e07240a48b0f05a64ad44fb8b29016a073473340638ade018c04d907305320a4c3ec8dd703720a7201ec18515aa27fc2c1874d0eaa1d5c04d8b57009a00f43f385d50ba6178c55a8b7d037e07240a98d6502922c3c16992b505c62ca413e80c711e6399c07282b0807b06144ff842b0f8a263c4ca898d132e239c6518cc1007a042458784c70142021c2fd8ab482130b8c0b189f681ef061458785ed02720cb202fc18513fe10ac171805f161e237c8118ab5007e339c141829e81c31adc95c86b9096e15b40de84911ee616ba050c185098e021c0508ab5137600fc0af40978c2215bc85a83f9012e0e1205ec1bf24760702050c185016a02f455a86151ef1026e031856f1de241ca01ec185177e239c66485830bf20cf419886c311c21b7c14f8469007a026c5ab904f007e017c01a80c7111d026e2b7842c812f31348138dd6812306042d28cce811308c45f5408786fe06fc30a9107069a0db400640638c220c7c8ee80491bae0c74023cdf9003b0b4c006401980a60692000c173030a000421340079fa602440dd400389ce012c11484330822438a000c04f030a000416b8003000e0d240048019065611842eb83130082176c1fa8087014100660c2800700120004168801907420f841b083b900c60ab200cc019000e000c00082d705a20a140448047003a0ee2023c00700120d2400185d30086205466782db081a01642329255052e1ec404d898903c2091200ec18506920a34360833903d21c4c1b282ad021a0c4c2bb888f12a2239436f86dd0b26203418540198ade001c00480030ba6000404482d105ca03e400c83a107c20d841dc82ad0752011c4c5839f09d639042538d3c8033000416882e501f2001c00480030ba6022400d818505ca03e417c82fb0ade0ce41dc8365055a350c318880302520d5c096400782e6000c00082850112001c22a821b030a0b5c19585d706260a3438884610ba61b041688339003200741dc8adb019e0fcc1da83d511e6025c05a830711d6301451a809f84620e7204bd0b31d120394197835280330b9417180f920460d4a003c08900060004142828d0d820b5c168800700321c4c1dc821b102a025c3a685870dae059a04bc1850002022414682850e260ee400185d30d820b5c1688339102a010c3a6840d055a030404b81db00b20d4c04f858501c20efc1d340e1860e33d4408409f830a0b5c16880c10d820ce4447867b125e203c2ce405985b6333c1be846500b2097204bc30918d21b8202cc2251b2641748204019830a001c2b7800101d6022400185d3050a0a3436082d705a20ce400c84690b0e164c485888f12be23944188309074207a41dc8ccf06c6138200cc185000e02240018001050a0a3416b82d1003200741dc83f50087024440a401d8d8207a477b8f8112a216244474019830a001c00080890006174c142828d05ae0b4420682ad01823e041dc83f5102a333c3a68793072e2682003c00101120a34142800300321c4c1dc82d105c60d4c17280f9030a174c19c80070037101c40a8ccf05b60df46a585c108ca07846c94019830a0b4417482e709820a3436082d7074a0064237839110ea006c00e811500860fd4171835305ca03e42038adb207e0ee416181e907c900760c2828d00360b5c2c98339081a0ab402c801d07e9016617482e7184a256c477830d20aa0f1c011401d85c60d4c23482e903d210bc1dc8157102a333c7f985630ee21f0a00dc2e501f2200c0944019830a0b443f080eb051a1b0416b83390032006c36d895918fa1674418863107420c7c0ec840c80370b4416b828d0d8200643f080eb0e9a006c081831f102a18c41dc859d03d224c200dc18505c60d4c3f082d7067210340ec859d126a301436f883100b20e8200cc18505c60d4c07585d306720e943e280b5018603042c8830105fe0ab436f8a2912b62694438881110621d343b3876507ea0b7440a8f7911ba0ee401e829e800700041428089051a1b0416b82d100060cac22a8711003605cc0758019001227642bb83130c1a3af41568361074208c404f4019830a0a3438886c106720e9434d87c501d600642bd8579003a025c0f1840b01c207ac0c7863d066103861e4863f1fad025e7478c2680b304a43a681db03d2025c1dc401d830a1f1434d83a50672))) (q (ReplayFast.packedGroup 6 0x131c070823106a60e7400a92110cd64ae41564197800e191402f8159032e456405480a1013606cc38d85e30fce26546058855035b08c407e4197800e19140a2805f02b220ac5d98af516b22dfc595871b0bc6008443d40e185b6095c263815906fa02440df81bd032d02461a6824508a1006e3b6801c800f05cc070800701d6013c14280010036086c0488043877200f4395832a8037038400380eb009e0a14000828d0e221c4c19583b90436010c156801b06a60e9c16882e3052200841ff88f31806017c189401b809e0004263800705220b44000804f003603e401089ad199e0df416d84650f620e7430881ad03c206d66c981ba8037184400d40e18436001c07580e102a104d620381bf03920dfc09a41ad921e15bc667866b20ba177c00a82bf0369038600382d1050a0a44118839d038e02441dc81e9039a4a2a048c007009e03841898001098e0b447e9809106a60e9c17182db052200841ff88f3065a0cbc601820b01ca0ab412a861503924a940d690b2838f001c118812905a20a14148828d038e0ee40f48bdb039b256c4778c2d074d071e1188007009e038400084c7074e0b6c003828d06260e7402782d1050a0a44000802111e6257c19d86f70656082c308831f03c20ab40dd921106a50386070800083770b6c1be8245207e09741a2844b08ca043c84540e180be00042fe84c70c1a3bfc1c980e1056106d60058352830b061436241b3830a499a0c8c1850365063e0c2855a831b061471d4189830a22420c0c185236105c60c2938882cf06149ba4163830a47120afc18525c5055e0c2854a82a706148b94151830a109a0a4c18523ad04f60c29194827306148e7412d830a47aa08ac1850a5904260c28fb281fb06145dc40dd830a2bca063c185156902f60c28b6a815306145d840a5830a2e6a050c18516ad026e0c28b7c812f06141f84087830a2e9a030c18515a9001e0b981850a0605cc0c2841702e6001a007c631063d001e0c28427030a0fd411880070002003c02fc5fd098e183401d92b9140a1adc2b380dc806b15bc6678a0709c1003e003803510562ecc3878bbb15ea003c5bf82c718522f94682805f131e40b42f385e3156e010c5ac405f8002131c5bf8bb30e1e2eec57a8beb226e1a6c6648021212a3094595846903b6078c02f8b5908fa127c2f18351041a1e7c677820b00c2033c0e4909c80c32dfc16d8ab704ba00b41be85bf261e064431b405f830a0004308856f199e205402184e10b5e15447d98857097d00d6118818507ea109c0038bb115e6003c000803518162654816805f16fa0614263860d140a4ae404d8b5680bf06142f385e3156a010c5ab4035830a001c1fa842717621c3c00780010366125401a803b8bfa0e4a01ac185092a001c5d886c10e1e00045be92670c2215bc40a804309c21d3455a84690bce1b6c60a902c801f06140038001213600d4007803b084e0fd44158bb315ae1b0402f88cb12be263c81685d300c22dfc0438097009a2d646698ab71aca2c441db84c91a01021e3c987b11ad22eac58840618bc6179c5ac8ab70ade4a3c18f90730ee63dc43c987b11ad2068c1678b1080bf20ac0108696803b1ec43e887d30ace007201dc4ed0069003e0c28035000e426c000913709da109c1fa882b108620fc5dd8ad709ae00ec0f4895112b630146148be510e223bc4ca92d71656017c5bf80612046003c55b85d516b101865d980611622347c171821517fe35a40c68305048e0a043ce85e0801f131c007405f8bc6179c5ac8ab7098e0c7a01ac185000e000457991cb178e109c1fa8035030a2ec4419805f10062ca202fc1850e6a2b5402f88f3131e00a48168b0f0ba6021c5be8bab0f62028404bc3252146025a050c185009a2d5c6b2809b99a62ad204bc56f06f20c92043c1850bc6179c5ab8ab500c74a3c18f82cf20e609143b982d92451017e0c289ff1992239c5ed8ef71d26257428a83bd0bf100d60c28bc7106620dc1fa84272396001c5d88af3213600048b980631652021c2fe803512be26b40d991951a6e1254811820b0b92417435382d307620dbc1e58dbe806b061403180870bfa2ca45dc8ad5176227fc84d85831992239c5ed8ef70e9a1d54234803505c62c3c20390231756012455a805f132a17545ab856f17de3c6c006845f068e171c2638a0480bf06145dc8bb117b61d5477b89ff1946302c0d9845700be0e32043c18516522ee45e3917315aa2ec484d8b7d010e257c4c781b3232a40b493384070bce025a043c185165227fc2c18cc911ce2f6c3aa803505c62c3c20380871816265481685e30bce2d5c04bc2cf1569021e36081d511e20e32031c18517722ec456a89ff2136021c2fe806312be0982031c2e50d8233244738e5317b63bdc4cd895d0612116c3aa83bd014a018a043c18517722f1c5d88987161e45cc4ff8b7d010e257c4c789ad036640b493385e70b662ad441083f3059d021e17286c11992239c75f8e5317b6266c4ae857f0eaa0ef4031c33103a2102a003c1850002001c5d3855f15d220ac421883f17522cdc5d186870ffe018c01e83d3163e2b2c5a68021131e1f9c2ea85d30bc62aac5b982370d024b82003c23102e6001a031c7b30d0e0b6c3ec8ca503b900f63088062800f06140008417084e0fd4003882b15ea00f416d80870e4e2d64308828a810f) (q (ReplayFast.packedGroup 6 0xa03bc22722f100ae6eb802b037a01da015cdd7005601de3c587d10fa615b464c402b8c160f441a6815a8007086c068807716fe456457a8b2b0042263c49e88f3077e0414003800f0c8a03745dd8079156e179c0158b590baa2b5c0018b1101de130c5368b6d0416063c33586171c7a1254575402b96fe4564010893d113e0efc501856f02322db409380c11f5624dc14a830700561894289863111ca1b3c368802711fe03a41d7407981a2001c322800f01ba2eec03b8b7f22b22bd45958021131e23cc1df810514061bc40bb818d16da049c5ac887315ae000c56d8b1107e6390c755820b04aa076c61688e511fe4afc1d586cf0da209ac076407781a2456457a8b2b0042263c47983bf020a280c003800f0de2191477f860d1a120c3c5ac804b156e17ec2ea8ad70436095c16d80031c0a329403b8b11177600345b681b9018201e447288ff01ee174425b821f012e0fcc095819d0756390c04e83ef04d609b407686310af231ca04bc44f034a05b40298097044607c207bcd09194a00340728647041629b2068c4b1001e1914068821a80af29d4263861500ae16a43748ecd01ae07e2068c69b000e10ac06e810b105632e404d906701fa034405e818102ae06ec05080f7018e062c030800307ce04e421e8bfb02be04b41de83bb08e217c20c5c0c105ca1754399898f131a265c6b088e71d7e34146608e191d6a3f640d840f79056001c085809b01ba419c06880bd037602840ab818105ca03f465c869b01ee0184439898f131a31b44738ebf1ca62f946828e9f1d261b4424d818b0c6217c423881230b360f9c05d8e6714d2124c0798211071d062e7fd8a6108e2062a07bc0a120ce0b9400380dd01fa026c65c86d30476000c06783e702720ed475581c111e624f407b8e670936082c079825503b6257447288ff257e1b3c368864e83830b9447389011d7e0bb44ae83ab097209ec15941bb8ade16dc1eb800d0372185c35d860b0b421e2c778418d8ade4a3c18f86170c1616846eb842281a3026c0038a750232131c05085e3031a031c06885d500c2000c9c583e7037a48441a688f911c6063c33586171c7a375c0068495266d063e2638a75271606f41a68119029b4e2c652800d029a0fbc098825320c20f12068c007031a031c08c80a1098e026c4ca898d19462f9490883e709d23854030820b045e17941048e7903b60b0c242894f037a03440a7874b012106362638119037e4ae402b8e631d9a0d3430b86e90976074c5754177898e4ae402b84ca8217001c06e8eff0c1a01dc41580bd20ce028400c83e70272042c47288e717ca263c7338a6910e6039410580610ba21c0c12b8255096e087c6eb81ff03ea014c2d083ee8217001c00c83e71dfe028403b80bd02ee3424085887300c20b6c652800d038206e4063818d00f2076c1da844f049a3702085c2e51dfe0284306869b0f8a26544c68d0d18ca2f947338a6901ca082c15885d10e0606ec30484950f26375c03080c7104205fc399803f042214cc28740199a1218342748719048a18cc0dc810b1be200620bbceff0ba60bd423040778c1a131c95c85fd1b7e414415886b923de06f403b40dd83de1db412082730dd1026620381bf06fe43a48838137089a08d40bb8098813f4b443c54051a51e06fc18f86130c2e16842c0800c801f051404f8645000e003c5d98af51656041410d8b6d01d64564010898f003e2d641df8197027a2dfc0938bbb0bb21b243f3888f0c4a1c7447280c115ae30b455b82db03b6365a00fc71b0bde1f9a007c09f0c8a001c00f8291074a0b4414682d701f20b94010893d12be26b410d800f0656014418985770bae127c24d829504620e7400b851b0d9232fc202888f054a09a4497864306460b7200dc2db08ca006a028c29105a203e401089ad11e60efc17282d7051a1a6c00385b104620e7400b851b0d92014441080dd055a030418388eb067e239206ec60d037e182473f86b906a616845ff8a6905b20ee4105839526f501463068291077e0b941d2840107fe100c1a98ebd055a0304183862511d6239447485790af625bc47f89a506d61d0439f881109de09b431f83ae801f0a441df82e5051a065c09e8313073a005c2bb86c9087618944d280c11022003c156401f813e191402881c705361a6c4158cb901ba02a405e80a10136060483381b30e361f9c4c78995131a31b447389011ca634346828f3d1d3e1b2c3669109103a07341dd85f1003e063a0e6ce9f05ca32e44ae836704f60eaa0e3c051013e191410d869b000e20ac65c80dd015202f40c0906702ae0b9409e815301fa1b2495f888d125e23944c6896f1d3e1f9c38e8061102a1d343c587410e7e182c134831f02be142c2f8413d8ade1db400d85e90372185c16c85a10d75014610d84b1000e19140cb8231013e20ac65c80a9017a0284833815301fa1b2438d85ef05ca1f9c4c78995131a265c4738e531816319466085790af61bd43d2820b03760134030813d0582359420180c71042061c02841bb832e183416d81bb037e18241ca86b926f616820ddc04b018e360c12f41978c1a243c0cb860b0f15065e306890f0b7a17a204fc09f0435038605480a10136054c23e80fc813f1914003815900be05140cb80f905220b44075828d06560c4c010849f11e6257c4d680e107721c7c42a809e81c3) (ReplayFast.packedGroup 6 0x2fac5dd8a3b184a11a42d685a7016a18445ac849f06a2083467782ab038a00b408d85bf030e18da028c66b0861010600086110115002630882b8800f002402086450436054400380a920ce021c05e8051000240b400f85f3014201bc063405180060f9c175808701521b0405e91591972263c4c68cc912162f945348029042e01842b588bb00a202840b18d77050e40e2028c001071218344878815004b17dc2d0400784360104004882b17662db45d48007000240b400f85f316b201bc55b4007800620ac595804116220bac5d48bb30e1e1b04501800916da054410d8645131e2634664890b17ca01447218bff042e2b5c2b588bb000e2d646bb8c270ece40e2003cba90d822cac58882eb131e242c00380252692333a028c995181634345d48bb30d822db44c782ef05d6242c664870f14061f141f983fd07f600945ac92ff043228d48228074804b00045d486c1131e33249498c9b0c1a280c2d88051121e18c42d0881104f24a9c1e1802515ad0166000860d037e0e2c30480a70d710146000860d17d618142b78007064a1af400d8447014d010600080090c8a0144054906722b2021c05e870f043605444198375008203d406385f30fce263c664805b212a3094234818903b6181400380590456427a02dc995181634344c78cc9131a015e000800306ea0104063808701521b048ac8cb90d36003c050818902c60a1c1188153032203f469b84990eaa07142fa88bb125241940f64051843613f41c1800100121914010837502a220ac0208b6d156e17cc3f3898f1992003c04492ff21290086137909b169e3fcc0038620803b000407a837508ca006e3a6824b17d5003e0008605175608ac1c9400b800217f47fe8bab00160914207867f1a2612cc199865703ee4532005c00101ea0dd42fe8ffd012633a4034816f0666117c82e40098c8a17f426385a70c1a0544689803b140a30f2001c2f7000305a4307804f0016000c00484e901f60004939863505a1000600180090016013c2748349001e06fc0009107007a18540e4804d02820db406b8dd7001a01ac2b382d91ee21afc02d92a2801705cc00180090692191402b82d1003a0ab41b2836107720e8416d800b0036095c220878b02e206f412286a508a5002e322805705a2000c00e800b062603ac148828500a20cac118833b12be0514010855280a300041688003055a0d841d0836507720b6c667861100a2131c0f0405180060d2400482db08ca06d200ec21b0016015c189828d01d60b4414886450d36000c00483490f8a017c0df80fb220e0074028832b009a018c16b806d1936008407c84070132113407f8803076a003409482bd102101b62bb85d70e3e127c48b893d12be3c6424d867110361bec10982430a1d018e0df91070c2a07241b68141001a035c2b383550f16465a028c645003a002c02b8313051a0b441488159063e0b5c318857700a203e41df813d073a04a4364811280a30144322401d8c8a06fc02f800b00ae0c4c07582d10522000c004834900020a1430a813501f200844af89ad00c60cac026833b06da050400e80d70ee1018e167928f00c60fcc335851b1041015e25e864500060da40bd860f00be2adc001836902f6183c02b805f85b6000c0048adb019e06fc4a4400b80060024322806d05a2002c1d083610c3a0ab2005c2d1000600241a48041055a0d941dc82db08ca002c02f800080db01b425e400b84ae002c025922d1c3e4174006806b0ace182c968400b8ade181440a800b00b21b94270406d800619143078009082a0d24020836900af20ac063400b895212b4122800a800705cc00140198e3608e200bcdd7217a3f2c38082df001a12d42a785430d6e1af43e881750f15003e27481bf06fe441c007808500d9003e6eb800d0e061c042b3822f096a1f4493e878b01922a0a003c1b90ade1a0c30286bc8007051400180eb05a20a44003800f0c8a03e417283bf012a05fc03c832b003218c4263860b05ae1e2c02b83130bae3aec2bb80bb0186086c14880f9077e0b941d280dd002e0e7440889a5133e24cc75288b711fe0c8c20f40578b420a4401088f3012e1abc41887db05b20e8200cc645012a185c00180eb0522003c02b82ad00320274007800305220b4407c802111e603ac02b82ad0c8a025400c831324220d4c00380790436185c06e818f0372104470a86b9045e39e425284850b463b444a740198c2e0a4416880f9004223cc1df82e5000e025c2fe82d7018220c418383a111ca037400c81b911fe1aec1a98df30ada0ffc0a185b9043e0fba04bcbab05621c8c1a940578006001c322800f05a2025403c821b000e0c3c0db80570c2e020c04280dd024610c42b6814d1cdd01e614880f9077e0b9477f811906260b5c03c8631126e025a03cc1191dfe185c075829100f2027641883a10372136a04ac00305a203e4003800f0c8a027404a860b0f160e6c10d4095801e375c001829105a2008447980eb0c8a0344156809506a63f2c006829105a2008447980070ace3424309831324220d4c3818ce504a61c0411783ef096a053c29b8205129d0346001800f1bae0a44168802111e603ac0038645061e015c068800d1f960d4c04ac09514d103462b386130862086a04ecdd7052203e401088f301d6337418990bd06a6484404bc2ad00f3063410d4003828a)))) (q (q (ReplayFast.packedGroup 6 0x4c41f793131c6a0684994405580aa05a203dc34b116a049202ac001000a023c05d8055012a02dc38680291056191456b8b5916da21cc2f7898d1a0a000438680290176013404485a1012e02645bf812700ba1e2c1ee81bd0146136c335916480bb1b9c8c8807a8053000405d805d0052020a008c00106ea0044208844c813302ec3068a01013201ec1f7814f0f15025e04b809c8023000437390a91a9e120c3e887b50022375a03dc6e701120e6c30b81b900f639dc03540bb89b20002041c2330106180416683d6816f001402a808f015b000453a90a9011201ac06d8fc7197601b40d585ad063216a4242838b029e0ca40598d090b8a192204ac08903de075c7c4408f82e6054410d823100aa02544158ba916da2d6497f87272286023a051c0010716051c0df82d305b20d34226800d033e185c09b843101aa4a0204ec00106ea03d421886170c2608f204cca01026215b428e86bb03720e6a04bc0010c1a0dd407a86bb0372375c04b811119d213145e94097a1ae18ba04ac0010462015404a8097013206a43f3898f132e3324660882b0c8a2d645bf89c514760ad42638469156e16b401f80b5011a04740d380e501de0d342e68b108133000400282db00fe19143ed92f908fd025e0008267056a125a04ac0010c8a0ad400580938c1a131c2fe8dbf0e2a0ac2045c437191901560b9815102e6015410d4089948a000203dc5a10c2e108202ac04f0ade00141518001009e001401e805500de120477f882b16562dfc0938ab7162201ec5d48047800229145b1806b0c16011a03dc00105d608c45dd8b930d862b5c79d8389199e0b6c1f990531bad011e0008a4516c601ac0de8eff007a01cc1a68dd7008d01d66eb839b1bf2042416982d900d60034293908e80e706e405b405f8002333c2d28c4a807b000401e807f1029015602780051fa6007c1cc8033007a103400b882b14062cac5dd8ad7024e2adc5b68ba90a4a377c14486c310d2079c0ef898f05e631b478184cf0025005e0008fd3007a00cc1ba8399002e2d8c147403180020dd43118033015a0c5c2e68fe1164900a600087b306ea33dc6dc90b7034246047e8401f80020dd43118e950b6e00c42558011806e1732003c0011a121922002c17304360544000801122b2419c05480050402018400380bd0c8a01541f38029130e23ec07e8999027a007c0504055800200140089067000e191405e80a901ea016c031802301421cc414d809b03020152003c001015208040309159000e0f9c4c381ac80230544000882b1656280c5d9800504022b5c38e805f16220bac0398b6d0c8a01d45bf81270bb21f9c4c780111e662d6409e8bba80eb2b5c10a82eb0e3a1f14501842b032e2d64026801f0bde26544c68ca31a1a302c5f28bff14da0fec1fe80e500f22adc03a85e480f300040df838b0c1204fa03ac20901ce00fc13f85e104c614f429a84d280e701b4322405f800220ac0028bb3000e2db4322802300b603d40318b7f024e2d648c5873100ab007c27a898d1f2210c2003c05f000e0152033c15507dd0196000806700ca06f41ee813a80b7018c02d406d80d2000426381bd07ba036c0be85ad1f8e1092034c0010f164062031c00106ea019c0de860b19d20d34122405b8002080402d8049046203d43c587310bd20cdc27a848905a607f429585490f85017e00080f506ea38fc263878b0e6212349bc852b068216b202dc00106ea193202ac00106ea38fc3c58731091a186c67d8434808b0004855841304e9008e00082010c1a0dd430e80f501be01ec09987690406168496887310162006627b83ee800f0004100800706ea38fc3c58731091a186c2d693790c71001e000838b0c060c6a002c21b0002001c01180a920ce4564043809b0d821c3c00283e7106632dc322802d018e0ad4037818100320282016c5e7203a4842002c0010046021c054870f0d82001c04d915920ce0dd401680bd0302055c3f3898f132a26344b5890b18163194682866505e619140a880f5008a0004054809b0d824a7c65c849309c60014493840b02ae060402d80a700aa01440a4405b82a603f4321826b0a190156360929f19720c7c0638fd906f61e9c88982ab104201841f1866b102a03f49688770808b1284478881b1e3100b60008023010e02a43878007013645643228151056a031c2f387e7132a302c00083751c7e131c11880e10c22038c02085a900d24552011c001000e19140a8882b107e2ecc5018b7f16562ea4360870f00462c440168ab7056a01bc093801916b100b617585e701de1f9c4c78995131a242c6058be51a0a15fc2be8c0314da0aa41fe8217056e15d43798e3d0f3a0332011c00110562ea45d9870f0d822cac0038b7f10820544322837501ea016c0938b6d0bb21f9c4c7898d199231b464d8f0312161994949846f25fe008c3188ffb000218c42d080a704f22fac051881080471c3c2ec87e7131a1b043328a0308de17d44578875131e242c17984931a0a26546058c4108ea332494989971982326c636842b063e2adc0118073004e015466c8767078206bc02288110b2a0482013c2cb0c7e004a011c47508de1764016838f18a6009c93880bf008a3364011405b800220ac5d48bb30e1e001c5bf81510c8a0ad455b85e70fce265c660898d1a0a2654605898f19921b0442084c70462) (q (ReplayFast.packedGroup 6 0x40468c8dd70e01007e0028349003e000411181f2803f000416d80391a12007c6eb8de0803f007c25b86190ba1007e00080cb00a602ca009c21b001200141a486451fa6004c010808c802700240028fd3006a004a00ec001003e01d404284110b9a33a401b847b0956070a009c82b00c20dc40634009843600040028349003a02a48339159008a031c1b8835d00c20f9c10080870e1e002405085fb0c8a002c01680010302026c05e82db08ca03d406380a10bf602a410080870d821c3c65c8063008e03f40a980e1011e358c9a8895f0eae19ac17982f118da10c43188012808f1ec43b887d6805b000410080a1001602f40c48001001602f41008087018e419c3e2802d046224bc49a80fd1852301468680571461002e00080810cae0ae400582db08ca02443558067190e003426283ef02aa011a033c10f152a066c8f7814b07dd0026000801d0152001402280c706e2018410080870e1e0d741f382db22b2419c65c83490c8a119440a8ccf0e9a1e4c3d880fd001202f42f9806701360604047c6c1011619bc338806f12be33cc69b820b04ba076c75c8c2505e60bc44a8896907c501be6648c0700dd022e3608dc709461284037893d12be26b42dd8d37136a2082037ccc912d6242c36d873f05e60bc40c940679fe61882004c00900010116000801d22b2419c054800506920114050871b006a0f9c1ad82eb00c2080404386c10c8a0ad4064807b013606040d9896310364d4201ac005069200d2022c00100de00d60108644803b007400280350139010600082b505a60b6429d85a101464be42184035803a191400283490042023a019c0010042018c16982d90a76168403584db00e6111400684c507de02bc18c40318002131c30880410b4e16a424391548043000407a81bf220e14ec35d84f50b4242a416c8146803b007400280210115009e00090a92552312c8ce82bf04b100960008611102a05bc0404021800200740108645000a0d2403782b515b6322414d83dd215213d42b684310cd6185c21491610ee220ac5d98b2b16222dfc5ac812723e62eea00ec0010402191416d801d004200141a489df10562ecc5bf8ba9156e1b0438785e70062049c5b6802516b24bfc34f8f03022e24f46de4025800200141a48645102a00940008645004220ac16d80050692119466787b117761e4c40a8201003a2ecc5bf8ba900622db409389df156e179c38786c11656280c04880330a0a149c28e802712be00d437a86ab04160fbc54a8376804f31b44b58f0312161d0423782f305e209a41c880268063000438786c1000a0d2416d846501ea131c15c8031010202443558b59093e01144a88c290de61e4c3eb85270a3a019c2d64045800a0d243879095184a11a40ed85ad04ba0554112846b07dd00ce0318032804300140108045013b20ac3f74045804219140028045011f20ac046cad706e22ada03dc0010c1206fc56d8c8900f6068c21490a90ada0f3c7bd40218042191400283490c1a01ec045c82b1ed500ee30685fd098e00ec4878d13187a169a03dc0010caa3222010c00104020b6c32280050692002c022801d08ca00847f9862110562ecc5d48b6d25fe2adc5ac86c100e31b6c4ac8c7d005b00047f9802d20ba0114005806300aa18c427a841b1b950156000806305b6024401984c507de02bc05880479bd210e46464033a58e0002018c0010102186c16d84870b5a169c01883150622097426e822100fa13dc23340318002020430d84870b5a01c427b8ff308ce129c2e68245032a0032016c00123aa1732002c1730009001e154818300f5001602a9067000a054410d91590c8a001c0188033012a03f402383e705d6028405d80610e660134044809b0bc632e405685a103021f9c016898f131a031c4808ebf05da2f9468280a31cce126c1da80f3069d011e002803102a20154833821b22b2191400380a500670004001809b0142178c65c80870e4e1f9c4c7898d18da2f9401983e705d600b473380c701e20ad405e81810312242c530859b0b560594062403380023f4c0308375013602842f180870e4e1f9c4cb8cc1131e31b401982b5098e031c06c803f135602d4046808f023900ce04d80bd013a06243188a6080630004322821b02a20014018802f008d00c60008055000e054410d8645000a00f40c0809b22b220d4833803107ce04e403782eb018e3cec11881668063021c01e818102ae02f465c8fd30066007c0308115018e03f41448869131e265c17982f1199231b466083df1b52004c00086310066031c7e9803d02ae02f465c85f100e602fc0b08dd7023637e4072808b0061001e02a9159106a191410d815120ce001406183e7019a02ec50080011dfe028405d80610e66022406480ad0c1a0c3c2d0870d1836031c3f3800703b600fc4ca849519463434269824f0aae0b0c04f87da819b3bfc05080c922b2021c39387e7132a26346868be514d2399c10580e50002021c77f80a10b62183415885d1030a182424a80bd018e012c0c480ab00c20e2464040c9800217bc2fd80bd056a031a061c00106ea0306684841c8053000405d8029055e1c340fd878b0efa1c9205bc001012a022453a806b01b606ac2d68485010608bc7e38d4d04ee3722052c089015a20d405285a1012d023e07281a7069a173202ac0551086147a041c14f0166) (ReplayFast.packedGroup 6 0x12c00783b9028a0014048806900060b5c1a98359007e02e439585770f8a03e406983ff24223cec47988f70b5633246368d0d12524ab4832400f8006000401682db015e021c3ec85a1006d0036002800b055a000c16b8007062615dc004835302e603ac11884f3001a0ee41ac814501f2034c08f400d809e0004118800b000e000c02f8ccf102a00e46eb898900e5002e0348005000e0c4c0278009050a000c000801f006a0ee4005832b009a1cac020809d008a015c03b80d30ada13d421886170036011c27981ca8017007c2b7928f063e0f3c29d4007800a013c34d800906a610ac142800305ae000477f860d0656115400582ad090200341dc83590e5600fc118839d025208b44a8895917ca31f4660891d01563a6424a85570a6205742e881a701ca1aec08e8631017e165c3f08006801b000477f800b0096183401682db015e021c3ed87d90b42375c0dc90608017183400f81bf0c12497c35c856d0b4201dc16c92a280130014001800100c2013c03180c1015200841898fd301b200cc1dc804908ca011c00e81790c62025a001c0030002022400a90730012002c53a806b00a60464009800d001e16b4242808300ea1d741d1401580160b82007c0010006200c04a400d8002000c08c8145016d002e0008003023202b2001c173028a086c002800d0772191407c80eb00060ab41428001007a010c195803f001e0d4c06983ff06b20054189849701de300c08388f30016131c11880b519920e742d684691461005600786450006024a007c00d0c8a000c000806101820364040807d01520004263800f081e091429d87b5096a13e42aa400f80020184060806701362a540cd81a100310036322821b00020b6c7e9807f1b761f6c2b68026800705cc10d81730005002e00282310685000e0528644800305cc0a2821b000a03e40018313000203ac146809f077208c41ce851b0d92002c16b85770c8200341a980d3047e0ffc10a8fad191e19ac1ac871f091e0ab2006c00500060c4c16b85770002027c1dc828d00c20084031805b01520ab4050832b09ea1c7c0288caa80170014075800100da1902001c21b028a00141468001013e0ee40758641032e0cac38f804d000603e4011835301a608541ff8231073a146c6e98c0f12ce0d6447d82ad202a039403c400380761912000c00502060514002800b05ae191414682850d8203ac07c800d06a6034c1ff800307721c4c10a800f062615dc4858c8f1f5a257c28d834906b21be400082ad093e0c7c195400f800a0a3410a82850e260ffc16b800f073a04a428d8dd3181e257c1a4835919920ab4116810d0655003e00282850e260ffc3608059055a1e6447b8c0b1ad21e4c007832b08aa11846db400f8ade0c9494a85a08007001407580f9001a0d4c1ff80d300160b5c14682850d8208ec118839d0252146c0078313087615dc4b689af09fe10147d8873f12a209a4136826b0cde190c45e890d00061164370400f800a01a404880eb0462146c094839d005a0034069835300160b5c322828d050a1b0403d860d001e0cac22a804b0e223b0c0578f9b146a127424c857b12a230a44b486f71bfa1cfc105840b010a248c2d084f125a249b2007c60d199e243c27a8026801b0244002806901f2002c16b8645051a0a1436080eb0f8a01840108231073a04a428d800d07721c4c0078313081a15dc04586710cde01bc4af89ad22261bdc478864305822434179843b1f3625b47e78c18801f00140348091050a1c4c15682d70d361b04007860d065611542308ec3045a04bc24c895112b230a44b4891d1e4e306474c85f50a0d003600282d7050a00541898ef9065600947f9806105b61194010853b00aa0032012c81500c202342d04015800a018401082ad05ae0a14360800f06561154388807080170514002864500760c4c05282ad098e03ac14680f900160d4c0698231073a146c0188015135e23d410382a7065600941dc4031800a02441ce82ad062603bc14280eb051a19ac3378671140a0cac24b833b0332259c2be857f11f60adc80a400b800a01a407c803b0626029415684c7050a0a3403080a9001600c428883b90656349c01f8231073a04a428d833b1d8a257c4b28c0b12d624740b58c1904d614bc22c890d1362190a048c005074901a6002829080a7014c03440098bfa02440044005828a0012000c0a7000102be1f68000815303d400040a5856a0002050c7310001027e1008000813b051c000402f805e000204dcce9000101f603e800081233ff4000408f8e1a000203fc07f000102362fb8000810f4d84000408584b60002040d17b000101de854800080eb1d840004067991a0002030c3750001015e1ee800080a7036c0004003800607b2022c3cd000100e61ed8000805b0e24000401f87160002009c001098e483a002c173000a0542004c5fd2051001610d8009002600b400240098002007c0098009000a0d2416d8645006a00e402583ed0fb21f6c6eb802700fe14a40dc82df1ef500e6000805f102a333c01e90a90a5200de0398dd6806b000416d8039056a2b6c64490a90ada384c9b68dd7034610c200fc013000a007c016c7ef105601841ad83e6803f00040048005069202ec16d801f0c8a3bfc02583ed00ee09943ec87db20ba1eac6eb8109058a3c2200fc009002600141a4807b003e))) (q (ReplayFast.packedGroup 2 0x3e027800703760002006c00500120c4c003800305ae000424085d7005e0caa005c009009e00040038003002e0184054808f00ca1e2c1cd81b9002100260018001000e013c77f808f018602242d082310131001e0b9821b000a05cc075828500060004004804f0d36001c189800b055a1204006832b08aa) (q (ReplayFast.packedGroup 1 0x140758005001a002c1a9800305ae00241898577009e000400380bb077202242d0800f009a01743c58057037a028c26d82ad00e619ac48d802b01f1) (ReplayFast.packedGroup 0 0x2e605440b9821b0002001c027800b000600a434389b88007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461640 : (runProg 6 (evenMask 217) (s2461640,get4 s2461640 0) p2461640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h45 h58 h59 h64 h116 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461640 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3936,Z886,Z886⟩,Z1549,Z2252⟩,⟨⟨(R u71 Z310 71),Z3376,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4004,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,Z2414⟩,⟨⟨Z507,Z3591,Z507,Z507⟩,⟨Z1277,(R Z4068 u45 45),Z1277,Z1277⟩,(R Z1903 u69 69),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3835,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1408,(R Z4132 u45 45),Z1408,Z1408⟩,(R Z2086 u45 45),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z3954,Z926,Z926⟩,Z1581,Z2268⟩,⟨⟨(R u1 Z373 1),Z3436,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4020,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2450⟩,⟨⟨Z553,Z3663,Z553,Z553⟩,⟨Z1322,Z4084,Z1322,Z1322⟩,(R u70 Z1946 70),Z2658⟩,⟨⟨(R u71 Z730 71),Z3874,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1425,Z4148,Z1425,Z1425⟩,Z2154,Z2820⟩⟩,⟨⟨⟨Z162,(R u64 Z3276 64),Z162,Z162⟩,⟨Z955,Z3972,Z955,Z955⟩,Z1624,(R Z2351 u45 45)⟩,⟨⟨Z437,Z3495,Z437,Z437⟩,⟨Z1158,Z4036,Z1158,Z1158⟩,Z1799,(R u57 Z2490 57)⟩,⟨⟨Z579,Z3721,Z579,Z579⟩,⟨(R (R Z1371 u89 89) u123 123),Z4100,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1988 71),(R Z2722 u61 61)⟩,⟨⟨Z786,Z3903,Z786,Z786⟩,⟨Z1490,Z4164,Z1490,Z1490⟩,Z2201,Z2856⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3324,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1001 u116 116),Z3988,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨Z471,Z3550,Z471,Z471⟩,⟨Z1213,Z4052,Z1213,Z1213⟩,(R Z1846 u116 116),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3787,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1387,Z4116,Z1387,Z1387⟩,Z2039,Z2766⟩,⟨⟨Z850,Z3920,Z850,Z850⟩,Z1522,Z2230,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3942,Z896,Z896⟩,Z1562,Z2256⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3384,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4008,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2419⟩,⟨⟨Z516,Z3613,Z516,Z516⟩,⟨(R Z1293 u58 58),Z4072,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3841,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1412,(R Z4136 u45 45),Z1412,Z1412⟩,Z2121,Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3262 u123 123) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z3958,Z933,Z933⟩,Z1586,Z2273⟩,⟨⟨(R u1 Z383 1),Z3443,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1127 7),Z4024,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1774,Z2466⟩,⟨⟨Z558,Z3689,Z558,Z558⟩,⟨Z1336,Z4088,Z1336,Z1336⟩,(R u70 Z1951 70),Z2662⟩,⟨⟨Z746,Z3880,Z746,Z746⟩,⟨Z1433,Z4152,Z1433,Z1433⟩,(R (R Z2166 u105 105) u122 122),Z2830⟩⟩,⟨⟨⟨Z188,(R u64 Z3280 64),Z188,Z188⟩,⟨Z974,Z3976,Z974,Z974⟩,Z1634,Z2358⟩,⟨⟨Z448,Z3508,Z448,Z448⟩,⟨Z1187,Z4040,Z1187,Z1187⟩,Z1808,(R u57 Z2499 57)⟩,⟨⟨Z607,Z3754,Z607,Z607⟩,⟨Z1375,(R Z4104 u45 45),Z1375,Z1375⟩,(R u71 Z1997 71),Z2730⟩,⟨⟨(R u1 Z802 1),Z3908,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,(R (R Z2217 u105 105) u123 123),Z2888⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3331,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z3992,Z1013,Z1013⟩,Z1693,Z2381⟩,⟨⟨Z478,Z3566,Z478,Z478⟩,⟨(R u57 Z1226 57),Z4056,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1850 u116 116),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3801,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1391,Z4120,Z1391,Z1391⟩,Z2048,Z2776⟩,⟨⟨Z860,Z3924,Z860,Z860⟩,Z1528,Z2234,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3183 u58 58) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z3946,Z903,Z903⟩,Z1566,Z2260⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3390,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4012,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1742,Z2427⟩,⟨⟨Z524,Z3642,Z524,Z524⟩,⟨Z1307,Z4076,Z1307,Z1307⟩,(R u6 Z1920 6),Z2650⟩,⟨⟨(R u7 Z706 7),Z3860,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1416,Z4140,Z1416,Z1416⟩,Z2130,Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 Z3268 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R Z3962 u45 45),Z942,Z942⟩,(R u64 Z1597 64),Z2329⟩,⟨⟨(R u65 Z405 65),Z3470,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z4028,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,Z2474⟩,⟨⟨Z566,Z3708,Z566,Z566⟩,⟨(R Z1346 u59 59),Z4092,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1965 7),Z2666⟩,⟨⟨Z768,Z3884,Z768,Z768⟩,⟨(R Z1454 u61 61),Z4156,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2170,Z2836⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u64 Z3284 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3980,Z978,Z978⟩,(R Z1638 u128 128),Z2362⟩,⟨⟨Z454,Z3514,Z454,Z454⟩,⟨Z1196,Z4044,Z1196,Z1196⟩,Z1823,(R u57 Z2506 57)⟩,⟨⟨Z616,Z3775,Z616,Z616⟩,⟨Z1379,Z4108,Z1379,Z1379⟩,(R u71 Z2003 71),Z2755⟩,⟨⟨Z814,Z3912,Z814,Z814⟩,Z1510,(R (R Z2222 u105 105) u123 123),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3339,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1027 u5 5),Z3996,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,Z2401⟩,⟨⟨Z490,Z3572,Z490,Z490⟩,⟨(R u57 Z1234 57),Z4060,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R Z1874 u5 5) u45 45),Z2594⟩,⟨⟨(R u70 Z670 70),Z3817,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4124,Z1395,Z1395⟩,Z2059,Z2782⟩,⟨⟨Z872,Z3928,Z872,Z872⟩,Z1532,Z2238,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3211,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z3950,Z916,Z916⟩,Z1571,Z2264⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3425,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4016,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,Z2434⟩,⟨⟨Z549,Z3654,Z549,Z549⟩,⟨(R (R Z1318 u89 89) u122 122),Z4080,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2654⟩,⟨⟨(R u71 Z721 71),Z3864,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1420,Z4144,Z1420,Z1420⟩,(R Z2140 u58 58),Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u64 Z3272 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z3967,Z950,Z950⟩,Z1616,Z2343⟩,⟨⟨Z425,Z3481,Z425,Z425⟩,⟨(R u71 Z1152 71),Z4032,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,(R Z2484 u128 128)⟩,⟨⟨Z575,Z3715,Z575,Z575⟩,⟨Z1354,Z4096,Z1354,Z1354⟩,(R u7 Z1973 7),Z2707⟩,⟨⟨Z775,Z3898,Z775,Z775⟩,⟨Z1485,Z4160,Z1485,Z1485⟩,(R Z2191 u59 59),Z2840⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3319,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z994,Z3984,Z994,Z994⟩,(R u1 Z1647 1),Z2367⟩,⟨⟨Z463,Z3524,Z463,Z463⟩,⟨Z1204,Z4048,Z1204,Z1204⟩,Z1827,Z2560⟩,⟨⟨(R u6 Z635 6),Z3782,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1383,Z4112,Z1383,Z1383⟩,Z2016,Z2761⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3916,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1514,Z2226,(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3353,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4000,Z1057,Z1057⟩,Z1715,Z2410⟩,⟨⟨Z501,Z3578,Z501,Z501⟩,⟨Z1270,Z4064,Z1270,Z1270⟩,Z1889,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3827,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1404,Z4128,Z1404,Z1404⟩,(R u57 Z2072 57),Z2786⟩,⟨⟨Z878,Z3932,Z878,Z878⟩,Z1541,Z2242,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3149 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z3937,Z889,Z889⟩,Z1550,Z2253⟩,⟨⟨(R u71 Z311 71),Z3378,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z4005,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2415⟩,⟨⟨Z510,Z3593,Z510,Z510⟩,⟨Z1283,Z4069,Z1283,Z1283⟩,(R Z1904 u69 69),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3837,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1409,(R Z4133 u45 45),Z1409,Z1409⟩,Z2117,Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 Z3251 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3955,Z928,Z928⟩,Z1582,Z2269⟩,⟨⟨(R u1 Z376 1),Z3437,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4021,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,(R u64 Z2451 64)⟩,⟨⟨Z554,Z3665,Z554,Z554⟩,⟨Z1325,Z4085,Z1325,Z1325⟩,(R u70 Z1947 70),Z2659⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1426,Z4149,Z1426,Z1426⟩,Z2158,Z2821⟩⟩,⟨⟨⟨Z163,(R u64 Z3277 64),Z163,Z163⟩,⟨Z959,Z3973,Z959,Z959⟩,Z1625,(R Z2353 u45 45)⟩,⟨⟨Z440,Z3498,Z440,Z440⟩,⟨Z1163,Z4037,Z1163,Z1163⟩,Z1803,(R u57 Z2493 57)⟩,⟨⟨Z580,Z3722,Z580,Z580⟩,⟨(R (R Z1372 u89 89) u123 123),Z4101,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1991 71),(R Z2725 u61 61)⟩,⟨⟨Z787,Z3904,Z787,Z787⟩,⟨Z1491,Z4165,Z1491,Z1491⟩,Z2203,Z2858⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3325,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1002 u116 116),Z3989,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨Z472,Z3560,Z472,Z472⟩,⟨(R u57 Z1220 57),Z4053,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1847,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3789,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1388,Z4117,Z1388,Z1388⟩,Z2042,Z2768⟩,⟨⟨Z854,(R Z3921 u45 45),Z854,Z854⟩,Z1523,Z2231,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3172 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3943,Z898,Z898⟩,Z1563,Z2257⟩,⟨⟨Z315,Z3385,Z315,Z315⟩,⟨(R u70 Z1089 70),Z4009,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,Z2420⟩,⟨⟨Z519,Z3620,Z519,Z519⟩,⟨(R Z1294 u58 58),Z4073,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1413,(R Z4137 u45 45),Z1413,Z1413⟩,Z2122,Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3265 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z3959,Z935,Z935⟩,Z1587,Z2274⟩,⟨⟨(R u1 Z386 1),Z3445,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4025,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,Z2468⟩,⟨⟨Z560,Z3696,Z560,Z560⟩,⟨Z1339,Z4089,Z1339,Z1339⟩,Z1952,Z2663⟩,⟨⟨Z751,Z3881,Z751,Z751⟩,⟨(R Z1450 u61 61),Z4153,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2167 u105 105) u122 122),Z2833⟩⟩,⟨⟨⟨Z189,(R u64 Z3281 64),Z189,Z189⟩,⟨Z975,Z3977,Z975,Z975⟩,(R Z1635 u128 128),Z2359⟩,⟨⟨Z450,Z3509,Z450,Z450⟩,⟨Z1191,Z4041,Z1191,Z1191⟩,Z1813,(R u57 Z2502 57)⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,⟨Z1376,Z4105,Z1376,Z1376⟩,(R u71 Z1999 71),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z804 1),Z3909,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1505,(R (R Z2219 u105 105) u123 123),Z2889⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3333,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,Z3993,Z1019,Z1019⟩,Z1695,Z2382⟩,⟨⟨Z480,Z3568,Z480,Z480⟩,⟨(R u57 Z1229 57),Z4057,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1851 u116 116),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3803,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1392,Z4121,Z1392,Z1392⟩,Z2049,Z2777⟩,⟨⟨Z863,Z3925,Z863,Z863⟩,Z1529,Z2235,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 Z3192 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3947,Z905,Z905⟩,Z1567,Z2261⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3412,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4013,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1744,Z2430⟩,⟨⟨Z526,Z3644,Z526,Z526⟩,⟨Z1309,Z4077,Z1309,Z1309⟩,(R u6 Z1923 6),Z2651⟩,⟨⟨(R u71 Z714 71),Z3861,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1417,Z4141,Z1417,Z1417⟩,Z2132,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z3269 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z3963,Z945,Z945⟩,(R u64 Z1603 64),Z2340⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3471,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1146 71),Z4029,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,Z2476⟩,⟨⟨Z569,Z3710,Z569,Z569⟩,⟨(R Z1347 u59 59),(R Z4093 u45 45),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1967 7),Z2667⟩,⟨⟨Z769,Z3888,Z769,Z769⟩,⟨(R Z1475 u89 89),Z4157,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2175,Z2837⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 Z3288 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,Z3981,Z979,Z979⟩,(R Z1639 u128 128),Z2363⟩,⟨⟨Z457,Z3515,Z457,Z457⟩,⟨Z1198,Z4045,Z1198,Z1198⟩,Z1824,Z2541⟩,⟨⟨Z619,Z3776,Z619,Z619⟩,⟨Z1380,Z4109,Z1380,Z1380⟩,(R u71 Z2004 71),Z2758⟩,⟨⟨(R u65 Z821 65),Z3913,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,Z2223,(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3341,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),(R Z3997 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1705,(R Z2404 u45 45)⟩,⟨⟨Z493,Z3574,Z493,Z493⟩,⟨(R u57 Z1235 57),Z4061,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1879,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3823,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1400,Z4125,Z1400,Z1400⟩,Z2060,Z2783⟩,⟨⟨Z873,Z3929,Z873,Z873⟩,Z1534,Z2239,(R u125 (R u121 Z3132 121) 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z3219 64),Z35,Z35⟩,⟨Z919,Z3951,Z919,Z919⟩,Z1572,Z2265⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3427,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4017,Z1105,Z1105⟩,Z1751,Z2435⟩,⟨⟨Z550,Z3656,Z550,Z550⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4081 u45 45),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2655⟩,⟨⟨(R u71 Z723 71),Z3866,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1421,Z4145,Z1421,Z1421⟩,(R Z2141 u58 58),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u64 Z3273 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3968,Z951,Z951⟩,Z1618,Z2345⟩,⟨⟨Z431,Z3488,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4033,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1794,(R Z2485 u128 128)⟩,⟨⟨Z576,Z3716,Z576,Z576⟩,⟨Z1356,Z4097,Z1356,Z1356⟩,(R u7 Z1976 7),Z2710⟩,⟨⟨Z777,Z3900,Z777,Z777⟩,⟨Z1486,Z4161,Z1486,Z1486⟩,(R Z2193 u59 59),Z2841⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3320,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z3985,Z998,Z998⟩,(R u1 Z1649 1),Z2368⟩,⟨⟨Z466,Z3545,Z466,Z466⟩,⟨Z1207,Z4049,Z1207,Z1207⟩,Z1830,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3783,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1384,Z4113,Z1384,Z1384⟩,Z2028,Z2762⟩,⟨⟨Z845,Z3917,Z845,Z845⟩,Z1518,Z2227,(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3372,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4001,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1720,Z2411⟩,⟨⟨Z503,Z3579,Z503,Z503⟩,⟨Z1271,Z4065,Z1271,Z1271⟩,(R Z1900 u69 69),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3828,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1405,Z4129,Z1405,Z1405⟩,(R u57 Z2074 57),Z2790⟩,⟨⟨Z880,Z3933,Z880,Z880⟩,Z1545,Z2243,(R u125 (R u121 Z3142 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3150 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3938,Z892,Z892⟩,Z1553,Z2254⟩,⟨⟨(R u71 Z312 71),Z3380,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4006,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2416⟩,⟨⟨Z512,Z3596,Z512,Z512⟩,⟨(R Z1291 u58 58),Z4070,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z694 7),Z3839,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1410,(R Z4134 u45 45),Z1410,Z1410⟩,Z2118,Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 Z3252 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z3956,Z929,Z929⟩,Z1583,Z2271⟩,⟨⟨(R u1 Z377 1),Z3439,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4022,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1768,Z2463⟩,⟨⟨Z555,Z3668,Z555,Z555⟩,⟨Z1330,Z4086,Z1330,Z1330⟩,(R u70 Z1949 70),Z2660⟩,⟨⟨Z735,Z3876,Z735,Z735⟩,⟨Z1427,Z4150,Z1427,Z1427⟩,Z2161,Z2823⟩⟩,⟨⟨⟨Z164,(R u64 Z3278 64),Z164,Z164⟩,⟨Z965,Z3974,Z965,Z965⟩,Z1627,Z2356⟩,⟨⟨Z442,Z3501,Z442,Z442⟩,⟨Z1168,Z4038,Z1168,Z1168⟩,Z1804,(R u57 Z2496 57)⟩,⟨⟨Z586,Z3724,Z586,Z586⟩,⟨(R Z1373 u123 123),Z4102,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1993 71),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3906,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1494,Z4166,Z1494,Z1494⟩,Z2205,Z2859⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3327,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1003 u116 116),Z3990,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨Z474,Z3563,Z474,Z474⟩,⟨(R u57 Z1223 57),(R Z4054 u45 45),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1848 u116 116),Z2586⟩,⟨⟨(R u6 Z651 6),Z3791,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1389,Z4118,Z1389,Z1389⟩,Z2043,Z2770⟩,⟨⟨Z856,(R Z3922 u45 45),Z856,Z856⟩,Z1525,Z2232,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3173 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z3944,Z900,Z900⟩,Z1564,Z2258⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3386,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4010,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,Z2421⟩,⟨⟨Z521,Z3627,Z521,Z521⟩,⟨(R Z1295 u58 58),Z4074,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),Z2648⟩,⟨⟨(R u7 Z703 7),Z3858,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1414,(R Z4138 u45 45),Z1414,Z1414⟩,Z2124,Z2802⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3266 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3960,Z937,Z937⟩,Z1590,(R u125 Z2305 125)⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),Z4026,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,Z2470⟩,⟨⟨Z564,Z3706,Z564,Z564⟩,⟨(R Z1344 u59 59),Z4090,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1958,Z2664⟩,⟨⟨Z758,Z3882,Z758,Z758⟩,⟨(R Z1451 u61 61),Z4154,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2168 u105 105) u122 122),Z2834⟩⟩,⟨⟨⟨Z190,(R u64 Z3282 64),Z190,Z190⟩,⟨Z976,Z3978,Z976,Z976⟩,(R Z1636 u128 128),Z2360⟩,⟨⟨Z451,Z3510,Z451,Z451⟩,⟨Z1193,Z4042,Z1193,Z1193⟩,Z1820,(R u57 Z2503 57)⟩,⟨⟨Z610,Z3757,Z610,Z610⟩,⟨Z1377,Z4106,Z1377,Z1377⟩,(R u71 Z2000 71),Z2753⟩,⟨⟨(R u1 Z809 1),Z3910,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1508,(R (R Z2220 u105 105) u123 123),Z2895⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3335,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1022,Z3994,Z1022,Z1022⟩,Z1696,Z2388⟩,⟨⟨Z481,Z3569,Z481,Z481⟩,⟨(R u57 Z1231 57),Z4058,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3805,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1393,Z4122,Z1393,Z1393⟩,Z2051,Z2780⟩,⟨⟨Z866,Z3926,Z866,Z866⟩,Z1530,Z2236,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 Z3193 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z3948,Z907,Z907⟩,Z1569,Z2262⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3415,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4014,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,Z2432⟩,⟨⟨Z527,Z3652,Z527,Z527⟩,⟨Z1312,Z4078,Z1312,Z1312⟩,(R u6 Z1924 6),Z2652⟩,⟨⟨(R u71 Z717 71),Z3862,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1418,Z4142,Z1418,Z1418⟩,Z2135,Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z3270 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z3964,Z947,Z947⟩,Z1614,Z2341⟩,⟨⟨Z421,Z3472,Z421,Z421⟩,⟨(R u71 Z1148 71),Z4030,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,Z2479⟩,⟨⟨Z570,Z3712,Z570,Z570⟩,⟨(R Z1348 u59 59),Z4094,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨Z771,Z3896,Z771,Z771⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,Z2183,Z2838⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3317,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z3982,Z980,Z980⟩,Z1640,Z2365⟩,⟨⟨Z459,Z3519,Z459,Z459⟩,⟨Z1200,Z4046,Z1200,Z1200⟩,Z1825,Z2547⟩,⟨⟨(R Z627 u69 69),Z3778,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1381,Z4110,Z1381,Z1381⟩,Z2005,Z2759⟩,⟨⟨(R u65 Z824 65),Z3914,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2224,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3351,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),(R Z3998 u45 45),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1707,(R Z2406 u45 45)⟩,⟨⟨Z495,Z3575,Z495,Z495⟩,⟨Z1237,Z4062,Z1237,Z1237⟩,Z1880,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3824,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1402,Z4126,Z1402,Z1402⟩,Z2061,Z2784⟩,⟨⟨Z875,Z3930,Z875,Z875⟩,Z1535,Z2240,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3221 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z921,Z3952,Z921,Z921⟩,Z1578,Z2266⟩,⟨⟨Z368,Z3432,Z368,Z368⟩,⟨Z1110,Z4018,Z1110,Z1110⟩,Z1752,(R u64 Z2445 64)⟩,⟨⟨Z551,Z3658,Z551,Z551⟩,⟨(R (R Z1320 u89 89) u122 122),Z4082,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2656⟩,⟨⟨(R u71 Z726 71),Z3868,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1422,Z4146,Z1422,Z1422⟩,(R Z2142 u58 58),Z2818⟩⟩,⟨⟨⟨Z141,(R u64 Z3274 64),Z141,Z141⟩,⟨Z953,Z3969,Z953,Z953⟩,Z1619,Z2346⟩,⟨⟨Z433,Z3489,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4034,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1795,(R Z2486 u128 128)⟩,⟨⟨Z577,Z3718,Z577,Z577⟩,⟨Z1365,Z4098,Z1365,Z1365⟩,(R u7 Z1977 7),Z2713⟩,⟨⟨Z781,Z3901,Z781,Z781⟩,⟨Z1487,Z4162,Z1487,Z1487⟩,(R Z2194 u59 59),Z2844⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3321,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z999 u116 116),Z3986,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1650 1),Z2369⟩,⟨⟨Z468,Z3546,Z468,Z468⟩,⟨Z1210,Z4050,Z1210,Z1210⟩,Z1834,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3784,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1385,(R Z4114 u45 45),Z1385,Z1385⟩,Z2035,Z2764⟩,⟨⟨Z847,Z3918,Z847,Z847⟩,Z1519,Z2228,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3373,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z4002,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1721,Z2412⟩,⟨⟨Z504,Z3582,Z504,Z504⟩,⟨Z1272,Z4066,Z1272,Z1272⟩,(R Z1901 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z682,Z3830,Z682,Z682⟩,⟨Z1406,Z4130,Z1406,Z1406⟩,(R u57 Z2078 57),Z2791⟩,⟨⟨Z882,Z3934,Z882,Z882⟩,Z1546,Z2250,(R u125 (R u121 Z3143 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u125 Z3155 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3940,Z894,Z894⟩,Z1561,Z2255⟩,⟨⟨(R u71 Z313 71),Z3382,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4007,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2418⟩,⟨⟨Z513,Z3602,Z513,Z513⟩,⟨(R Z1292 u58 58),Z4071,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3840,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1411,(R Z4135 u45 45),Z1411,Z1411⟩,Z2119,Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3257,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3957,Z931,Z931⟩,Z1584,Z2272⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),(R Z4023 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,Z2465⟩,⟨⟨Z557,Z3670,Z557,Z557⟩,⟨Z1334,Z4087,Z1334,Z1334⟩,(R u70 Z1950 70),Z2661⟩,⟨⟨Z739,Z3877,Z739,Z739⟩,⟨Z1428,Z4151,Z1428,Z1428⟩,(R (R Z2164 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨Z187,(R u64 Z3279 64),Z187,Z187⟩,⟨Z973,Z3975,Z973,Z973⟩,Z1630,Z2357⟩,⟨⟨Z443,Z3505,Z443,Z443⟩,⟨Z1181,(R Z4039 u45 45),Z1181,Z1181⟩,Z1806,(R u57 Z2497 57)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3746,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4103,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1994 71),(R u125 Z2728 125)⟩,⟨⟨(R u1 Z798 1),Z3907,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1499,Z4167,Z1499,Z1499⟩,Z2214,Z2882⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3328,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3991,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),Z2380⟩,⟨⟨Z477,Z3564,Z477,Z477⟩,⟨(R u57 Z1225 57),Z4055,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1849 u116 116),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3792,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1390,Z4119,Z1390,Z1390⟩,Z2045,Z2771⟩,⟨⟨Z858,Z3923,Z858,Z858⟩,Z1526,Z2233,(R (R Z3076 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3174 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3945,Z902,Z902⟩,Z1565,Z2259⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3388,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4011,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1741,Z2425⟩,⟨⟨Z522,Z3641,Z522,Z522⟩,⟨Z1306,Z4075,Z1306,Z1306⟩,(R u6 Z1918 6),Z2649⟩,⟨⟨(R u7 Z704 7),Z3859,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1415,(R Z4139 u45 45),Z1415,Z1415⟩,Z2126,Z2803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u64 Z3267 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,(R Z3961 u45 45),Z939,Z939⟩,Z1595,(R Z2324 u105 105)⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4027,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,Z2472⟩,⟨⟨Z565,Z3707,Z565,Z565⟩,⟨(R Z1345 u59 59),Z4091,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1962 7),Z2665⟩,⟨⟨Z763,Z3883,Z763,Z763⟩,⟨(R Z1453 u61 61),Z4155,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2169 u122 122),Z2835⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 Z3283 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z977,Z3979,Z977,Z977⟩,(R Z1637 u128 128),Z2361⟩,⟨⟨Z453,Z3512,Z453,Z453⟩,⟨Z1194,Z4043,Z1194,Z1194⟩,Z1821,(R u57 Z2505 57)⟩,⟨⟨Z613,Z3763,Z613,Z613⟩,⟨Z1378,Z4107,Z1378,Z1378⟩,(R u71 Z2002 71),Z2754⟩,⟨⟨(R u1 Z811 1),Z3911,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,(R Z2221 u123 123),Z2901⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3337,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),Z3995,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,Z2399⟩,⟨⟨Z484,Z3570,Z484,Z484⟩,⟨(R u57 Z1232 57),Z4059,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1855,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3806,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1394,(R Z4123 u45 45),Z1394,Z1394⟩,Z2054,Z2781⟩,⟨⟨Z868,Z3927,Z868,Z868⟩,Z1531,Z2237,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3210 u122 122) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z3949,Z913,Z913⟩,Z1570,Z2263⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3424,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4015,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,Z2433⟩,⟨⟨Z530,Z3653,Z530,Z530⟩,⟨(R (R Z1317 u89 89) u122 122),Z4079,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2653⟩,⟨⟨(R u71 Z720 71),Z3863,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1419,Z4143,Z1419,Z1419⟩,(R Z2138 u58 58),Z2808⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3271 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z949,Z3965,Z949,Z949⟩,Z1615,Z2342⟩,⟨⟨Z424,Z3479,Z424,Z424⟩,⟨(R u71 Z1150 71),Z4031,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,(R Z2482 u128 128)⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,⟨Z1353,Z4095,Z1353,Z1353⟩,(R u7 Z1971 7),Z2704⟩,⟨⟨Z772,Z3897,Z772,Z772⟩,⟨Z1482,Z4159,Z1482,Z1482⟩,Z2188,Z2839⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3318,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z3983,Z988,Z988⟩,(R u1 Z1644 1),Z2366⟩,⟨⟨Z460,Z3521,Z460,Z460⟩,⟨Z1202,Z4047,Z1202,Z1202⟩,Z1826,Z2557⟩,⟨⟨Z633,Z3780,Z633,Z633⟩,⟨Z1382,Z4111,Z1382,Z1382⟩,Z2011,Z2760⟩,⟨⟨(R u65 Z830 65),Z3915,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,Z2225,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3352,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z3999,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1710,Z2409⟩,⟨⟨Z496,Z3577,Z496,Z496⟩,⟨Z1269,Z4063,Z1269,Z1269⟩,Z1883,Z2617⟩,⟨⟨(R u70 Z676 70),Z3825,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1403,Z4127,Z1403,Z1403⟩,(R u57 Z2067 57),Z2785⟩,⟨⟨Z876,Z3931,Z876,Z876⟩,Z1538,Z2241,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3231,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z3953,Z925,Z925⟩,Z1579,Z2267⟩,⟨⟨(R u1 Z370 1),Z3433,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4019,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1754,(R u64 Z2449 64)⟩,⟨⟨Z552,Z3660,Z552,Z552⟩,⟨(R Z1321 u122 122),Z4083,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),Z2657⟩,⟨⟨(R u71 Z729 71),Z3873,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1424,Z4147,Z1424,Z1424⟩,(R Z2143 u58 58),Z2819⟩⟩,⟨⟨⟨Z161,(R u64 Z3275 64),Z161,Z161⟩,⟨Z954,Z3971,Z954,Z954⟩,Z1621,Z2348⟩,⟨⟨Z434,Z3491,Z434,Z434⟩,⟨(R u71 Z1156 71),Z4035,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1798,(R Z2487 u128 128)⟩,⟨⟨Z578,Z3719,Z578,Z578⟩,⟨(R (R Z1370 u89 89) u123 123),Z4099,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1978 7),(R Z2721 u61 61)⟩,⟨⟨Z784,Z3902,Z784,Z784⟩,⟨Z1488,Z4163,Z1488,Z1488⟩,(R Z2195 u59 59),Z2849⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1000 u116 116),Z3987,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1661,Z2371⟩,⟨⟨Z469,Z3547,Z469,Z469⟩,⟨Z1212,Z4051,Z1212,Z1212⟩,Z1836,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3786,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1386,Z4115,Z1386,Z1386⟩,Z2038,Z2765⟩,⟨⟨Z849,Z3919,Z849,Z849⟩,Z1520,Z2229,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3375,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4003,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2413⟩,⟨⟨Z506,Z3589,Z506,Z506⟩,⟨Z1275,Z4067,Z1275,Z1275⟩,(R Z1902 u69 69),Z2639⟩,⟨⟨Z686,Z3833,Z686,Z686⟩,⟨Z1407,Z4131,Z1407,Z1407⟩,(R u57 Z2080 57),Z2792⟩,⟨⟨Z884,Z3935,Z884,Z884⟩,Z1547,Z2251,(R u125 (R u121 Z3144 121) 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461640 ok2461640)
