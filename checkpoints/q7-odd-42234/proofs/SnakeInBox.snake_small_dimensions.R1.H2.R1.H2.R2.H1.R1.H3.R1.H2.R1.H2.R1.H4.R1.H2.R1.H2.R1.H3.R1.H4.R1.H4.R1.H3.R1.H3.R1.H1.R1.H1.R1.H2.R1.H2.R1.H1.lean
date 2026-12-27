import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2195263 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11275378728) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121808009) (lf 118211393167559) (lf 130307766132963)) (node (node (lf 663569) (lf 11275477032) (lf 663569) (lf 663569)) (lf 12282388643) (lf 14966989007) (lf 136904835670185)) (node (node (lf 3246879176145877762056) (lf 109963242962996) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12416622745) (lf 119311441748119) (lf 140203773485263)) (node (node (lf 15235063971) (lf 136353804124246) (lf 15235063971) (lf 15235063971)) (lf 140200551866527) (lf 53332555767885) (lf 8523833451))) (node (node (node (lf 1220741) (lf 15436128358) (lf 1220741) (lf 1220741)) (lf 102816082649251) (lf 3837319128084159971336) (lf 4353927054535982596134)) (node (node (lf 1220629) (lf 1187936) (lf 1220629) (lf 1220629)) (lf 99517816152213) (lf 6107603027) (lf 131407411765419)) (node (node (lf 7969822186296669536392) (lf 119858981978166) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399583387) (lf 53332287348809) (lf 958547)) (node (node (lf 99517145063587) (lf 16912449632) (lf 99517145063587) (lf 99517145063587)) (lf 103366442483872) (lf 1826911) (lf 4686022498755334094910))) (node (node (node (lf 237585) (lf 12080021511) (lf 237585) (lf 237585)) (lf 12684992677) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (lf 105015777091735) (lf 8043744303020015894674) (lf 68727060930661)) (node (node (lf 10805813403) (lf 128655343566906) (lf 10805813403) (lf 10805813403)) (lf 16980091067) (lf 119311441764553) (lf 8121131109)) (node (node (lf 56627600613411) (lf 139653681234026) (lf 56627600613411) (lf 56627600613411)) (lf 55530236715075) (lf 1144036915530088654) (lf 8121098337))) (node (node (node (lf 647185) (lf 15301927012) (lf 647185) (lf 647185)) (lf 1450033) (lf 13758980293) (lf 66527500738633)) (node (node (lf 100615582834835) (lf 100066832859176) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 121510330671253) (lf 1957999)) (node (node (lf 12819095707) (lf 117661971955796) (lf 12819095707) (lf 12819095707)) (lf 34638576148511) (lf 122610379350219) (lf 7986798679)) (node (lf 6715398561535624495238) (lf 7822338331541218279556) (lf 15772459235) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 13422862408) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 127007486173379) (lf 130307497681061)) (node (node (lf 1712273) (lf 12215001142) (lf 1712273) (lf 1712273)) (lf 6863008549520194945170) (lf 16040714443) (lf 1117020816129196200)) (node (node (lf 119307817394327) (lf 12080382004) (lf 119307817394327) (lf 119307817394327)) (lf 136901614280857) (lf 118211661586583) (lf 1144045712696983758)) (node (node (lf 12013887651) (lf 125358956118106) (lf 12013887651) (lf 12013887651)) (lf 12819341497) (lf 121510733455565) (lf 8255266875))) (node (node (node (lf 188423) (lf 1089648) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 128107668906183) (lf 131407277777123)) (node (node (lf 46732801122323) (lf 15436226662) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 5839151171) (lf 1071986469458493610)) (node (node (lf 32437539397651) (lf 128655075131446) (lf 32437539397651) (lf 32437539397651)) (lf 102816351084699) (lf 48934106505241) (lf 974899)) (node (node (lf 125906229436579) (lf 15301738596) (lf 125906229436579) (lf 125906229436579)) (lf 13356277955) (lf 53332690001951) (lf 17114579134))) (node (node (node (lf 1286289) (lf 12483354682) (lf 1286289) (lf 1286289)) (lf 1433647) (lf 129207314784459) (lf 66527500755045)) (node (node (lf 7822230220957683957892) (lf 116558433779736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642742935) (lf 4280059004650550607892) (lf 130307900350669)) (node (node (lf 10805813397) (lf 139650460008506) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 119311441666201) (lf 8389566549)) (node (node (lf 56628540137507) (lf 138555109113976) (lf 56628540137507) (lf 56628540137507)) (lf 55531042086981) (lf 1144036915261587614) (lf 3219847))) (node (node (node (lf 1695889) (lf 15704580202) (lf 1695889) (lf 1695889)) (lf 11879702697) (lf 14832771277) (lf 66528037642281)) (node (node (lf 118209782161559) (lf 117659019165736) (lf 118209782161559) (lf 118209782161559)) (lf 66524279021593) (lf 990909030104334484) (lf 69826572574823)) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (lf 12819325103) (lf 122610245066955) (lf 4464643554372395663416)) (node (lf 1384489) (lf 8412670172896167501956) (lf 15504007363) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 14362386518) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 8486430125394151096454) (lf 130307497435301)) (node (node (lf 12013707411) (lf 13422960712) (lf 12013707411) (lf 12013707411)) (lf 4279914871868140961828) (lf 8781650092566125297862) (lf 4501501009324950700074)) (node (node (lf 101715631349909) (lf 12080513076) (lf 101715631349909) (lf 101715631349909)) (lf 136901614182553) (lf 972895731106496662) (lf 1144045712428351662)) (node (node (lf 29139809902627) (lf 136354072559706) (lf 29139809902627) (lf 29139809902627)) (lf 12819308705) (lf 139103053766813) (lf 139104127525053))) (node (node (node (lf 1237127) (lf 16912523388) (lf 1237127) (lf 1237127)) (lf 3288703013) (lf 8560262142083443769540) (lf 131407277777063)) (node (node (lf 46732801187861) (lf 1187952) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 14698586323) (lf 62129722712165)) (node (node (lf 102815008776339) (lf 139650191573046) (lf 102815008776339) (lf 102815008776339)) (lf 846779546229620890) (lf 53332287332377) (lf 811059)) (node (node (lf 125906229502117) (lf 128658296356966) (lf 125906229502117) (lf 125906229502117)) (lf 13624729795) (lf 69825364451359) (lf 8523849841))) (node (node (node (lf 1417349) (lf 14228185172) (lf 1417349) (lf 1417349)) (lf 16040468655) (lf 129207314768067) (lf 62129454243913)) (node (node (lf 47830433718291) (lf 125354526933016) (lf 47830433718291) (lf 47830433718291)) (lf 855785096552431766) (lf 119311307530437) (lf 139104127590605)) (node (node (lf 14832345237) (lf 13422559304) (lf 14832345237) (lf 14832345237)) (lf 16980091061) (lf 136903762026649) (lf 7852433461)) (node (lf 127004935774371) (lf 125907571876035) (lf 1859683) (lf 3178765))) (node (node (node (lf 1433759) (lf 16644104312) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 15906611405) (lf 128108608659657)) (node (node (lf 7895918115861830975622) (lf 126455112319016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297269) (lf 4353854988144777773126) (lf 61030076833871)) (node (node (lf 10805829789) (lf 138552693194836) (lf 10805829789) (lf 10805829789)) (lf 12819292319) (lf 999920078253801626) (lf 16711876792)) (node (lf 3837174995301750325256) (lf 56630151028807) (lf 8634112179769926238370) (lf 3187075)))) (node (node (node (node (lf 172037) (lf 1089632) (lf 172037) (lf 172037)) (lf 129204361732267) (lf 1646665) (lf 1062975421309026468)) (node (node (lf 14161207443) (lf 14362484822) (lf 14161207443) (lf 14161207443)) (lf 101716973740197) (lf 114912791199888) (lf 130307900334251)) (node (node (lf 119309428007061) (lf 102266795671606) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559979) (lf 53332287348821) (lf 4169459615997977296944)) (node (node (lf 55528357437477) (lf 15435874400) (lf 55528357437477) (lf 55528357437477)) (lf 104466222612656) (lf 995415378645057692) (lf 139104060407996))) (node (node (node (lf 110512261243017) (lf 10200743943) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 117108525670547) (lf 16912621692) (lf 117108525670547) (lf 117108525670547)) (lf 4353710855362368126998) (lf 14430134467) (lf 68726792478821)) (node (node (lf 837756402579759250) (lf 119859250413626) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 66526963769417) (lf 1859763)) (node (node (lf 8412526040113556504708) (lf 139653412798566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15235375299) (lf 140202699612367) (lf 8523751521))) (node (node (node (lf 1679533) (lf 14630838362) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 5167996997) (lf 57731273269289)) (node (node (lf 47830836371475) (lf 136349643374616) (lf 47830836371475) (lf 47830836371475)) (lf 31339772813337) (lf 117112149942421) (lf 1067481769849749676)) (node (node (lf 10805829783) (lf 13422690376) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 1117012018962432152) (lf 8121147447)) (node (lf 100617059360931) (lf 117111747322053) (lf 6913024067) (lf 3162383))) (node (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 5302214727) (lf 128108608430249)) (node (node (lf 1253401) (lf 138549740404776) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 4353854988144777674774) (lf 69826438291503)) (node (node (lf 1335331) (lf 125358687682646) (lf 1335331) (lf 1335331)) (lf 105015911309487) (lf 53332555817045) (lf 8523849851)) (node (lf 92919941079177) (lf 98531217785703672605851654) (lf 4280131071041755430948) (lf 1187845))))) (node (node (node (node (node (lf 1204357) (lf 12080685108) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 127007486189767) (lf 128108474425541)) (node (node (lf 1187977) (lf 12080021521) (lf 1187977) (lf 1187977)) (lf 12282388627) (lf 16040730831) (lf 1117020816129425608)) (node (node (lf 88520954929301) (lf 116560312827956) (lf 88520954929301) (lf 88520954929301)) (lf 16711622837) (lf 122610110881991) (lf 140203773485231)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (lf 140200551833775) (lf 68725987057749) (lf 8523833435))) (node (node (node (lf 1351813) (lf 15704342533) (lf 1351813) (lf 1351813)) (lf 129205167055019) (lf 3837319128084159954952) (lf 4058752127208773959718)) (node (node (lf 29138736029715) (lf 15301640209) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447589) (lf 5704933443) (lf 129207851638955)) (node (node (lf 7969822190145161576584) (lf 12214599734) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911276715) (lf 66526963769431) (lf 958515)) (node (node (lf 125905424130211) (lf 17046683744) (lf 125905424130211) (lf 125905424130211)) (lf 4765294659) (lf 53332690034775) (lf 140203773386943))) (node (node (node (lf 368657) (lf 12080701492) (lf 368657) (lf 368657)) (lf 15906218149) (lf 129206509478091) (lf 1071983720075411622)) (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (lf 101717107859607) (lf 1744981) (lf 62129722662989)) (node (node (lf 10537361557) (lf 12483166266) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 136903762043093) (lf 8121131093)) (node (node (lf 56628003282983) (lf 16643981424) (lf 56628003282983) (lf 56628003282983)) (lf 55531042021443) (lf 1004422578034032798) (lf 3162371))) (node (node (node (lf 9961593105864873607174) (lf 15435874311) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688745) (lf 14832738507) (lf 66527500738601)) (node (node (lf 118207768879251) (lf 102265856147496) (lf 118207768879251) (lf 118207768879251)) (lf 31339638497305) (lf 990910679573217476) (lf 62129856929895)) (node (node (lf 14966579355) (lf 119860995244116) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 122610379350171) (lf 7986798647)) (node (lf 8486285992611741450374) (lf 8412634141899923931268) (lf 15369789635) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 14227767301) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 127008023044291) (lf 130307766132933)) (node (node (lf 3025491222364862709779) (lf 12482723857) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1482805) (lf 14966972615) (lf 1117020815994978472)) (node (node (lf 101715094462601) (lf 125356405981236) (lf 101715094462601) (lf 101715094462601)) (lf 12416524441) (lf 122609976533143) (lf 1144045712696983726)) (node (node (lf 15235113123) (lf 126458467762266) (lf 15235113123) (lf 15235113123)) (lf 12819341489) (lf 139103053766869) (lf 8255135803))) (node (node (node (lf 319495) (lf 16643981317) (lf 319495) (lf 319495)) (lf 1053944579064430763) (lf 128107132035269) (lf 128108608643271)) (node (node (lf 29139004497941) (lf 15704342545) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571364) (lf 6107586627) (lf 1062978719843958954)) (node (node (lf 120407194837147) (lf 12214730806) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221098) (lf 66526426882073) (lf 1007715)) (node (node (lf 99517413531813) (lf 136354743648356) (lf 99517413531813) (lf 99517413531813)) (lf 13624713411) (lf 69825364451415) (lf 140203706269886))) (node (node (node (lf 1417361) (lf 13422362631) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 120410416439491) (lf 57731273498697)) (node (node (lf 7822230220957885309060) (lf 117657945423896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 855785096552530086) (lf 4280040988602572242964) (lf 130307900350637)) (node (node (lf 12684894365) (lf 116561655005256) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 136903762043033) (lf 8389566517)) (node (node (lf 56628540203047) (lf 139654620758136) (lf 56628540203047) (lf 56628540203047)) (lf 97926090784102505085681668) (lf 6510338141) (lf 3227907))) (node (node (node (lf 1302663) (lf 917511) (lf 1302663) (lf 1302663)) (lf 11879686313) (lf 15906513101) (lf 62129453998121)) (node (node (lf 118209782145171) (lf 119858042454056) (lf 118209782145171) (lf 118209782145171)) (lf 12416639157) (lf 990910679573102740) (lf 62129856897103)) (node (node (lf 8191210140627843104918) (lf 128657088397396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819325087) (lf 122610245001371) (lf 136904835801273)) (node (lf 3837174995301750325284) (lf 1630279) (lf 15504007331) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 14630469637) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 8486466154191170060422) (lf 1062977070778040516)) (node (node (lf 14161191059) (lf 14227767313) (lf 14161191059) (lf 14161191059)) (lf 4279914871868140961812) (lf 62128917192777) (lf 131407546245347)) (node (node (lf 119307817394325) (lf 136351522422836) (lf 119307817394325) (lf 119307817394325)) (lf 1531963) (lf 999917878962077846) (lf 62129856946257)) (node (node (lf 55528088969251) (lf 138553095848026) (lf 55528088969251) (lf 55528088969251)) (lf 12819243169) (lf 139103053717709) (lf 16980476124))) (node (node (node (lf 1368199) (lf 17046741118) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 99516071190675) (lf 16643981329) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 14295916739) (lf 68727060930667)) (node (node (lf 120407194820755) (lf 109963645616186) (lf 120407194820755) (lf 120407194820755)) (lf 855786745484361882) (lf 66526426865737) (lf 679987)) (node (node (lf 6641602578041397330052) (lf 15435956326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14161600707) (lf 122610245099727) (lf 8523849825))) (node (node (node (lf 1679493) (lf 14362001415) (lf 1679493) (lf 1679493)) (lf 11745452199) (lf 981897982156300482) (lf 62129454243881)) (node (node (lf 30238650343447) (lf 126454038577176) (lf 30238650343447) (lf 30238650343447)) (lf 855784546461073558) (lf 119311307530389) (lf 139104127590573)) (node (node (lf 14832607389) (lf 125357748158536) (lf 14832607389) (lf 14832607389)) (lf 16980091053) (lf 136903761928345) (lf 8523817079)) (node (lf 100617059377319) (lf 117111747289283) (lf 6913040483) (lf 3195149))) (node (node (node (lf 1695903) (lf 16912449543) (lf 1695903) (lf 1695903)) (lf 3959857203) (lf 8707854109071898132676) (lf 128108608659625)) (node (node (lf 7896026202252887867526) (lf 128654135607336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12416639145) (lf 3468384250458863616022) (lf 61030076833839)) (node (node (lf 10805829785) (lf 139652204838996) (lf 10805829785) (lf 10805829785)) (lf 17114325175) (lf 990912328639266970) (lf 136904768684216)) (node (lf 3837174995301750308872) (lf 56630687899719) (lf 1876069) (lf 3219847)))) (node (node (node (node (lf 303109) (lf 15301640197) (lf 303109) (lf 303109)) (lf 102815948431523) (lf 40136939708425) (lf 1062977070777794724)) (node (node (lf 12013756563) (lf 14630469649) (lf 12013756563) (lf 12013756563)) (lf 101716973740181) (lf 114912791167120) (lf 130307900137643)) (node (node (lf 119307817394313) (lf 109963377180726) (lf 119307817394313) (lf 119307817394313)) (lf 105016045559963) (lf 48934106603593) (lf 974965)) (node (node (lf 55528894308389) (lf 15704342624) (lf 55528894308389) (lf 55528894308389)) (lf 104466222612640) (lf 1135028616763703452) (lf 139104060407996))) (node (node (node (lf 6198790635083801870468) (lf 10201653272) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 8560262142083443753096) (lf 1071984270166999238)) (node (node (lf 117110136283283) (lf 17046683665) (lf 117110136283283) (lf 117110136283283)) (lf 4353683833214512447510) (lf 14430134419) (lf 59930565189709)) (node (node (lf 981871590655615122) (lf 12483035194) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107381) (lf 53332287234073) (lf 1728691)) (node (node (lf 8412526040113757855876) (lf 15704391786) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8338874188302428700867) (lf 140202699612319) (lf 8389599345))) (node (node (node (lf 918828892453732484) (lf 786439) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 6241755205) (lf 66528037642341)) (node (node (lf 47832446984211) (lf 138548666662936) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 121510599237829) (lf 1135037413930401964)) (node (node (lf 12819112095) (lf 136352864600136) (lf 12819112095) (lf 12819112095)) (lf 9298010295745849426076) (lf 1117012018828214424) (lf 8523800679)) (node (lf 127005338427555) (lf 125907840344261) (lf 6913024035) (lf 3211535))) (node (node (node (lf 139273) (lf 10200743953) (lf 139273) (lf 139273)) (lf 12148170915) (lf 7449862223) (lf 136904835899593)) (node (node (lf 3246879176145877778452) (lf 139649252048936) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 136901614297257) (lf 4353854987594686316566) (lf 140203773485287)) (node (node (lf 11208532131) (lf 126458199326806) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 68725987057755) (lf 8389615723)) (node (lf 128104447402149) (lf 113812943986883) (lf 3984965149814424109092) (lf 1089553))))) (node (node (node (node (node (lf 1335429) (lf 12214902838) (lf 1335429) (lf 1335429)) (lf 128104984289417) (lf 127008023060679) (lf 128108474425509)) (node (node (lf 1319057) (lf 12080783412) (lf 1319057) (lf 1319057)) (lf 12550824099) (lf 13893198023) (lf 1117020816129425576)) (node (node (lf 101715094462613) (lf 117659824472116) (lf 101715094462613) (lf 101715094462613)) (lf 101716973658265) (lf 122610110881943) (lf 140203773452495)) (node (node (lf 12013854883) (lf 139652339056726) (lf 12013854883) (lf 12013854883)) (lf 140200551833759) (lf 53332555767837) (lf 8523833403))) (node (node (node (lf 1613957) (lf 15704563818) (lf 1613957) (lf 1613957)) (lf 129205167022243) (lf 119310502125765) (lf 4353900032388126785574)) (node (node (lf 46730922074131) (lf 15302008932) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447573) (lf 5704933395) (lf 1071986469458690250)) (node (node (lf 7969822190145161560200) (lf 125356540198966) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911276699) (lf 53332287348761) (lf 974947)) (node (node (lf 99517413499043) (lf 126459138850916) (lf 99517413499043) (lf 99517413499043)) (lf 5033730115) (lf 69825498701915) (lf 17114710238))) (node (node (node (lf 630801) (lf 12214255623) (lf 630801) (lf 630801)) (lf 15906349229) (lf 120410282221763) (lf 1908841)) (node (node (lf 6641530511650192507012) (lf 102264782405656) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015642841239) (lf 4280059004650550607940) (lf 62129722662957)) (node (node (lf 12684861595) (lf 136351925076026) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 119311441764505) (lf 8121131061)) (node (node (lf 56628540153895) (lf 16912449648) (lf 56628540153895) (lf 56628540153895)) (lf 46734412161093) (lf 1144036915530088606) (lf 3187075))) (node (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 15906480331) (lf 57731139051561)) (node (node (lf 100615985504407) (lf 109962437656616) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119913) (lf 990910679573217428) (lf 69826572574827)) (node (node (lf 12819095703) (lf 14227865684) (lf 12819095703) (lf 12819095703)) (lf 69823216672799) (lf 121510733439179) (lf 7986667575)) (node (lf 8486322024707362447494) (lf 8412670170696942895236) (lf 15369789603) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 14228168788) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 127008023109831) (lf 130307766132901)) (node (node (lf 10134659219) (lf 12483436602) (lf 10134659219) (lf 10134659219)) (lf 64324987297813) (lf 16040714439) (lf 1925227)) (node (node (lf 119309428007063) (lf 126455917625396) (lf 119309428007063) (lf 119309428007063)) (lf 16711622825) (lf 999917878962176198) (lf 1076488969238724782)) (node (node (lf 8338730055520019054755) (lf 128657491050586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819341473) (lf 121510733455517) (lf 2072701))) (node (node (node (lf 581639) (lf 16644087928) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 128107668906181) (lf 128108608643239)) (node (node (lf 46731190542357) (lf 15704662122) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163571348) (lf 6107586579) (lf 1071985919098699946)) (node (node (lf 102814874558611) (lf 136351656640566) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844221082) (lf 53332287332425) (lf 1007699)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 14161584323) (lf 52232909938719) (lf 140203706269886))) (node (node (node (lf 1679505) (lf 13422878792) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 129206509461699) (lf 57731273498665)) (node (node (lf 1237015) (lf 119856968712216) (lf 1237015) (lf 1237015)) (lf 855785096552530070) (lf 4280059004650550493204) (lf 139104127639757)) (node (node (lf 14832378013) (lf 117661166649416) (lf 14832378013) (lf 14832378013)) (lf 12685058221) (lf 136903762026697) (lf 7852564565)) (node (node (lf 96218610196643) (lf 139654889193596) (lf 96218610196643) (lf 96218610196643)) (lf 112713432342723) (lf 6510321697) (lf 3326211))) (node (node (node (lf 1433735) (lf 1106032) (lf 1433735) (lf 1433735)) (lf 797232803100295312) (lf 14832738501) (lf 66527500509225)) (node (node (lf 118209782210711) (lf 11275075624) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 1761367) (lf 62129856897071)) (node (node (lf 1318945) (lf 14227996756) (lf 1318945) (lf 1318945)) (lf 17114325179) (lf 999920078253867210) (lf 16712007896)) (node (lf 3837138962656239321096) (lf 47833655337027) (lf 15772442819) (lf 3342673)))) (node (node (node (node (lf 873787397950718084) (lf 14630821978) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831877675) (lf 8486466157489772093574) (lf 1062977070778040484)) (node (node (lf 10403111059) (lf 14228267092) (lf 10403111059) (lf 10403111059)) (lf 4279896855820162596884) (lf 101553901350691461298487312) (lf 131407546245323)) (node (node (lf 101715094446217) (lf 138550545711156) (lf 101715094446217) (lf 101715094446217)) (lf 4501284810151336230954) (lf 999917328870719638) (lf 7584210993)) (node (node (lf 55528894275619) (lf 139652607492186) (lf 55528894275619) (lf 55528894275619)) (lf 12685090977) (lf 139103053717661) (lf 16980476092))) (node (node (node (lf 1630343) (lf 1187847) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 8560226109437932765320) (lf 131407143526567)) (node (node (lf 117108257235091) (lf 16644186232) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 14295916691) (lf 62129722712141)) (node (node (lf 120409073901723) (lf 116560715481146) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 48933972287513) (lf 4501537042519412064306)) (node (node (lf 8412490009117514285188) (lf 136354877866086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15235342531) (lf 140202699612375) (lf 8523817073))) (node (node (node (lf 1417373) (lf 14362402902) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 1053955576194228418) (lf 66527500755017)) (node (node (lf 47830836387863) (lf 128653061865496) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 121510330785989) (lf 1135037413930598604)) (node (node (lf 8117414157133615939732) (lf 126457259802696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091037) (lf 977398781112287384) (lf 8121147495)) (node (lf 127005338443943) (lf 125907840311491) (lf 7181475939) (lf 3244301))) (node (node (node (lf 1695919) (lf 16912539772) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 1695823) (lf 136904835915977)) (node (node (lf 7896026205551489900678) (lf 11275206696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12416639129) (lf 4353854988144777773078) (lf 69826438324303)) (node (node (lf 10805813401) (lf 119861129461846) (lf 10805813401) (lf 10805813401)) (lf 17114325167) (lf 999919527894007962) (lf 136904768684216)) (node (lf 97318121824421) (lf 56630687883331) (lf 59930162274341) (lf 1089543)))) (node (node (node (node (lf 565253) (lf 15301910628) (lf 565253) (lf 565253)) (lf 129204227498147) (lf 3837319128084159971396) (lf 1892455)) (node (node (lf 14161240211) (lf 14630920282) (lf 14161240211) (lf 14161240211)) (lf 103915996995749) (lf 1728595) (lf 131407411962059)) (node (node (lf 6789122479188201341064) (lf 116560447045686) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399648939) (lf 66526426882133) (lf 1007733)) (node (node (lf 55528894341157) (lf 917600) (lf 55528894341157) (lf 55528894341157)) (lf 104466222547104) (lf 1135028616763637916) (lf 2089087))) (node (node (node (lf 7379382255801213173892) (lf 11274616839) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685025453) (lf 1663051) (lf 1071984270166999206)) (node (node (lf 99516339658901) (lf 17046839422) (lf 99516339658901) (lf 99516339658901)) (lf 101717107957927) (lf 14698569923) (lf 59930565189677)) (node (node (lf 981886983952629915) (lf 125356808634426) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107373) (lf 66526963769369) (lf 15168323762)) (node (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 140202699579599) (lf 8389599329))) (node (node (node (lf 253969) (lf 1106016) (lf 253969) (lf 253969)) (lf 16040583343) (lf 7315628109) (lf 62129454227529)) (node (node (lf 47832447049751) (lf 139648178307096) (lf 47832447049751) (lf 47832447049751)) (lf 31339772715033) (lf 121510599237781) (lf 9298226494919463764140)) (node (node (lf 14966595743) (lf 138551887888456) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 1794139) (lf 8523800663)) (node (lf 127005875298467) (lf 125908377215173) (lf 7181459491) (lf 3244303))) (node (node (node (lf 270353) (lf 10201735192) (lf 270353) (lf 270353)) (lf 12148170899) (lf 14027448523) (lf 136904835899561)) (node (node (lf 3246879172297385738248) (lf 100067638165556) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 136901614297241) (lf 122610110882003) (lf 131407411994831)) (node (node (lf 11476967587) (lf 128657222615126) (lf 11476967587) (lf 11476967587)) (lf 140200551866551) (lf 68725718605909) (lf 8389615707)) (node (lf 128104984289447) (lf 118210990497987) (lf 4280113054993776934948) (lf 1187973))))) (node (node (node (node (node (lf 1597573) (lf 12483338298) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 118211393151171) (lf 130307497681093)) (node (node (lf 1450129) (lf 12214255633) (lf 1450129) (lf 1450129)) (lf 12550824083) (lf 14966972619) (lf 1049465172316979368)) (node (node (lf 119307280507029) (lf 119858847760436) (lf 119307280507029) (lf 119307280507029)) (lf 136901614280873) (lf 119311441649815) (lf 140203773452463)) (node (node (lf 15235080355) (lf 14630518874) (lf 15235080355) (lf 15235080355)) (lf 9371806279240076607646) (lf 68725718556749) (lf 8255266907))) (node (node (node (lf 73735) (lf 917509) (lf 73735) (lf 73735)) (lf 837765199746654370) (lf 128106595147973) (lf 4353927054535982366758)) (node (node (lf 46731190509587) (lf 15435874321) (lf 46731190509587) (lf 46731190509587)) (lf 101716973625493) (lf 6107619411) (lf 1071986469458690218)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 66526426882121) (lf 974931)) (node (node (lf 125905692565667) (lf 128658162139236) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 69825498701911) (lf 17114710206))) (node (node (node (lf 9887797121271134814212) (lf 12214919222) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8707709976289488486564) (lf 129206375243971) (lf 62129454243941)) (node (node (lf 7822122132367603810436) (lf 109961363914776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 100617327796375) (lf 3394597273064513765396) (lf 139104127639781)) (node (node (lf 14832345243) (lf 138550948364346) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 136903762043081) (lf 8389566565)) (node (node (lf 56628003266595) (lf 17046683760) (lf 56628003266595) (lf 56628003266595)) (lf 55531042054213) (lf 1144036915530023070) (lf 3195139))) (node (node (node (lf 1433745) (lf 15704342535) (lf 1433745) (lf 1433745)) (lf 11879702701) (lf 14027432133) (lf 66528037642313)) (node (node (lf 118208171548823) (lf 116559507521576) (lf 118208171548823) (lf 118208171548823)) (lf 66524279119897) (lf 972894631594852500) (lf 62129856929839)) (node (node (lf 14966579351) (lf 125358553464916) (lf 14966579351) (lf 14966579351)) (lf 12819325111) (lf 121510733439131) (lf 2039929)) (node (lf 8486322024707295297670) (lf 8412670172895966150788) (lf 15772475619) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 14362001413) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 7896134315035445444742) (lf 128108474179749)) (node (node (lf 10403094675) (lf 13422362641) (lf 10403094675) (lf 10403094675)) (lf 2213861519564692815892) (lf 16040845519) (lf 4501501009324950700106)) (node (node (lf 88520954912905) (lf 128654940913716) (lf 88520954912905) (lf 88520954912905)) (lf 16711622809) (lf 999917878962176150) (lf 1144045712696787118)) (node (node (lf 1351717) (lf 14630649946) (lf 1351717) (lf 1351717)) (lf 12819308721) (lf 139103053766861) (lf 4612235521360850026556))) (node (node (node (lf 1122439) (lf 16912449541) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 128106595131529) (lf 131407277777095)) (node (node (lf 46732801155093) (lf 917521) (lf 46732801155093) (lf 46732801155093)) (lf 828761849185206420) (lf 14430150867) (lf 1941613)) (node (node (lf 120409073885339) (lf 138550679928886) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844155546) (lf 66526963769429) (lf 811091)) (node (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 15235326147) (lf 69825364451407) (lf 8523849849))) (node (node (node (lf 1286277) (lf 14227767303) (lf 1286277) (lf 1286277)) (lf 12819243183) (lf 129207314800843) (lf 66528037642343)) (node (node (lf 30238247673875) (lf 10201333784) (lf 30238247673875) (lf 30238247673875)) (lf 828762948696850582) (lf 121510599237843) (lf 139104127639725)) (node (node (lf 12684861589) (lf 119860189937736) (lf 12684861589) (lf 12684861589)) (lf 12685058205) (lf 119311307448473) (lf 7852564533)) (node (lf 100616656707747) (lf 117111478853827) (lf 3579091739248066953248) (lf 3350935))) (node (node (node (lf 1695879) (lf 16643981319) (lf 1695879) (lf 1695879)) (lf 1466419) (lf 15906480325) (lf 136904835916005)) (node (node (lf 6715326495144419672198) (lf 125355600674856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 48934106488855) (lf 69826438324327)) (node (node (lf 53328528793625) (lf 136353669906516) (lf 53328528793625) (lf 53328528793625)) (lf 12819292335) (lf 999920078253867162) (lf 16712007864)) (node (lf 3837174991453258285064) (lf 56629748359235) (lf 15772442787) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 786437) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 8486466157489704943750) (lf 1044961022799544484)) (node (node (lf 12013723795) (lf 14362001425) (lf 12013723795) (lf 12013723795)) (lf 4279914871868140847124) (lf 114912858317001) (lf 131407546245291)) (node (node (lf 119307280490633) (lf 139650057355316) (lf 119307280490633) (lf 119307280490633)) (lf 4501284810151336230938) (lf 1777753) (lf 62129856716849)) (node (node (lf 29140078370853) (lf 15301640288) (lf 29140078370853) (lf 29140078370853)) (lf 855787295642878112) (lf 1135028616763703500) (lf 16980345020))) (node (node (node (lf 40134926082057) (lf 1187975) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 8560262138234951729288) (lf 127008828350631)) (node (node (lf 99516339626131) (lf 16912449553) (lf 99516339626131) (lf 99516339626131)) (lf 4353710855362368127014) (lf 14698602707) (lf 62129722712109)) (node (node (lf 120409073868947) (lf 117660227125306) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504349) (lf 66526426865689) (lf 1859795)) (node (node (lf 8412526037914533249156) (lf 138553901154406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14161633475) (lf 122610245099679) (lf 8523817057))) (node (node (node (lf 1679517) (lf 14630469639) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 1053962173398221003) (lf 66527500754985)) (node (node (lf 47832447000599) (lf 10201464856) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813353) (lf 121510330785941) (lf 1135037413930598572)) (node (node (lf 10805829787) (lf 128656283091016) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 1117012018962530456) (lf 8121147479)) (node (lf 127005875314855) (lf 125908377182403) (lf 7181492323) (lf 3326221))) (node (node (node (lf 927837191354318982) (lf 17046683655) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282405043) (lf 5436465223) (lf 136904835915945)) (node (node (lf 7896026205551422750854) (lf 136350717116456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711622839) (lf 4353827965996922093590) (lf 69826438324271)) (node (node (lf 725166411895472272) (lf 14362083414) (lf 725166411895472272) (lf 725166411895472272)) (lf 17114325151) (lf 1810525) (lf 136904768684216)) (node (lf 101716168335525) (lf 56630687948871) (lf 4280131071041755430980) (lf 1106053)))) (node (node (node (node (lf 1122437) (lf 15435874309) (lf 1122437) (lf 1122437)) (lf 129205167038635) (lf 3837319124235667931144) (lf 4353927054535982596166)) (node (node (lf 7748434236364146507923) (lf 786449) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996995733) (lf 5839167571) (lf 131407411962027)) (node (node (lf 7969714099905612644488) (lf 117659958689846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399648923) (lf 48934106603545) (lf 958563)) (node (node (lf 88253503491431971867082756) (lf 16643981408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 104465954111648) (lf 1135028616360984732) (lf 8523604031))) (node (node (node (lf 7379454313395251101828) (lf 11275395112) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906250925) (lf 12175256455500821782594) (lf 1044962122311188646)) (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (lf 105015777091751) (lf 14698569875) (lf 68726792478765)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 12685107357) (lf 66526426767385) (lf 8389599349)) (node (node (lf 30239321546787) (lf 138554169589866) (lf 30239321546787) (lf 30239321546787)) (lf 46734143692867) (lf 140202699579551) (lf 8389533793))) (node (node (node (lf 385041) (lf 15301640199) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 14027432139) (lf 62129454227497)) (node (node (lf 87421443301523) (lf 98967321215016) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136297) (lf 119311307415701) (lf 1135037413527748780)) (node (node (lf 10671579287) (lf 139651399532616) (lf 10671579287) (lf 10671579287)) (lf 34638576148527) (lf 122610379350227) (lf 8523800631)) (node (lf 127005875364007) (lf 125908377247941) (lf 15504023779) (lf 3326223))) (node (node (node (lf 401425) (lf 11274616849) (lf 401425) (lf 401425)) (lf 12550856883) (lf 14027448519) (lf 128108474212521)) (node (node (lf 3246879176145877778440) (lf 102266661453876) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 12416622761) (lf 119311441748167) (lf 131407411994799)) (node (node (lf 12013838499) (lf 14362214486) (lf 12013838499) (lf 12013838499)) (lf 140200551866543) (lf 51133398294557) (lf 8389615675)) (node (lf 128105521160359) (lf 127007083520195) (lf 4280131071041755185188) (lf 10201636888))))))
set_option maxRecDepth 524288 in
private def p2195263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ee2a18a7985ee1dc253bc40514d129d61ee843a94e719bc3b64a718d8e1e52537c54d0ed911ee1fb84f108f6187a536c3eb09e129ae181876e94d312bc2a0851094cf0d441d04a6584ee0bc41674a6386a21e52530c7450ed1297e13983390521297613882d70529296e236805a94b31d341e385fc94af174c2fc4a55869a016a529c78714a3128439a4a3588c628d2527c4af0a86143a526c6170c2a11bc1f04a43891a290a525c707091a01da524c2250d591a462ea86b10d21291e0e886770c7d29162ea86b90d1d290e12e8076948317ac00a4a1f8dc62662190c32113361dec4d08a1f147f0d043cb4a3d838a188251ac4650f25287e190899b0f02268c3bd89a10f0e261c450885d1032163c2c8805b069228d451c87a9143e158c51dc217065d28e61c0837f00ed28d651a828710ba206414280150e760c844cd8787130e1e044d185b9089615d451bc3250f5128d6190899b0ef626843c389870b1e228440c859100b60d2451a832b04721e5251ac32113361e041b689a2946717ac39e4a318bca1cf2517c0dd01b628a2516c4c91457233c0578908945307240e589e593ca0002508c0a109910c861908a2b1345282604b873c940b12d439e4321942226841908a050446089410f88a110ba20643c18a09130e11442278449140e005403b805b026e0a1c2c88a289457281419086a10446228442e8a2b070201dc24387a49457281419086a10f4d28461908a050446089410f88a110ba20643bc877d1346261c228844f0892281c00a807700b6284409b82870702054c1964a29865a05a42b74a118642281411182251142217440c87790efa268c4c38451143e00543edc1370add0c86502822510ba206419087db0e76281c4c38783134628441b6832c944f035c15c4a23838a0ada510c0d709e9284640c885d140a08943ed8a07130e28443c189a3064e1e9a508c81910ba281411287db140e261c3be89a1064228923edca050446087c450885d103228443ed89a30ef21e0c4d08987026a04dc097807713fe27cc02d86a50b1e123c2b647db94222814111821f1142217440c8a2113421df44c38135026e04bc50f87db13fe016c2b684710d4928865028a1106520c845108a11114220640a389f306421e52508ca23142215d44c387830f4a268a511ca05064228442ba89870efa28944d04a218f321a6439e4a11864228141118225043e28444c387830efa268c4d08a231442289634b879494471a643ca4a218f4e284e191873c9423228442e88190ae6287c4d18779134228442c8805a8643281411182251142217440c83211426268c1a089a10efa261c5038575143f16ec2dc8076943b1a7c3d34a1b8bce1cf250cc6190c2619f40d949fb800206744fd4a13940a0c84112821f1142217440c87790f0626844c3834b00b628462c78573140f12fc25e8014940b228440c8a05140e1cdc39c83311422284c4d187790f0626844c3834b069215cc50ac58f00b5284e5088a05140e1ce419883330e6e228442e881907020dfc3ed80770d52285c4d0877d130e16e42ba4a11940a281c39c83310666228442e88191412268c1c0837f00ee110c2278a12940f2814450885d1032281c4d18a190fb61ab450a8331065e0a141438a110029285642e88a1140e268c50c87db0d5a1a9c5028819142e28544d0877d130e113c03b837f14160cca50cca0713462814450885d10320e0419783330e760a141438015142a1aac50b89a10efa261c2dd8574942f0d2c4f94a159142206422884471427261c3be89a106960d2402d4a07940a228442e88190ef21e0c4d08987140e1144504833114170a14143801494131de44d0834b1415281e35589f306961644198873b0ae52816450885d1032281c0a28a05026a04dc4ff8a0d0fb6268c3bc8a0b134227cc5044a0d8d4e1ab4122846500b528165038145114220644c38a0d0efa2812503c8a11032281c09b812d130e1df44d08a0f93e61e52503c81910ba27fc5078285064a0054503898714261e0c0b187a91345281e450885d103204d40978a0108a227cc35689a10ef2281a507c81910ba27fc450832b02c2283c35386ad08ca284400a8a13025e113c02d8077048609640c64a13930e04ec3be81470f2e2682508c8a110ba1144226898700ee1e0c1bf89a2941f0584450885d1032097403b87010912268c50487790f0626844c3812f13e528364c3877d134228244508819028a0d2402d8463130e1df43c989a09417228440c87790f0626844c383490892016a504c8a110ba206435586a90bda17bc00a81370262261c3c18a0793461f6e381870100ed1f4e3ed87c9808e1f243e94a0593e62682501c6e30c411f0e3e18000940317b422886aa93ff17b42f7801493fb00044fdc0470f861fc43e849f98cb617e24fbc5b90ada27d624487a493e71b3c366805a93e3113c2dc856c93df09e419d832c93b31ce44ec49ed880a14324f5c3c712a127a63b0861e93cf112c1dd49e580c61f1c3f987da93c71f6c03149e184ea1cd24efc3af07561a924eec1d10c7d276e074851093b3075c31f49d787ae139a4eac9690c9e25b24e9c9d312ee14e44a649d38a46149c4a849d193a226ac4da8647138527464e889a50c9e26a24e8c6490cb626ca4e7c9cf13a22584291896493a314bc28e8976939f25bc4c08519133d) (ReplayFast.packedGroup 6 0x1476066851d11312e8e066889900ca20dc04680f7156622d428ec51d173f127c5cf4ba1809a01242af8598973f1d5c27a4b9b90fa2e6c08f4b9d8eae1d9445a82f111112e5e28f8b96973702845b3409380921ff404980c8972f1d4459b43b78f2601a4033804b076e2e5a5ccc06900ce012c3d387a50f2a1e4c5cb8319076f089c0c4818b076e1a925cbc069009a1aa435385610772114a5cac3c709892e4e19a829097231ae42fc4b8f893e13125c6c1810e792e2e370861e9713021c04182fb16392dd628b8b750a9a225445085f3009a012c36c8b670aee160c5c3c79311712e1658488a0970712fc09c4b818b1615b25bacb7511212df65be88b096ff162c45c4b7d915a2cbc5bdc5d516f52dd64568b2f0baa2dbc5ba4b7b8d6217e25bcc0d711112dde37087a496eb2d3c2fc4b6f8cba22c2330c2fb059d0a3e28b80a1051e21f45b788950e9a1984598c54b0aa62cc444c4661914222d44568b2f051e21f45b788950baa2dd444c85491122198452c4b75916a22b4147887d16de22543a681190baa021c0428757093e1edc45e8b73873e0db41b9888d169622225b8c3bd09952dbe08c85170aa21514060854f116a2264450888511221d5c3308a610f6e2ccc45e428f851e2d6a5b6c3070edd2d9e24f84c8851f17cc1478b6696d709d45b4c49f0e692d9e026804b0db21e525b2c1dd0c852d8e0ee863e854b013402482a493f31d044fc4b5d88aa15d2152c4dd0b310a3e45682a50d7222e41a88b5d116a0cd40508b2f051d0a965ae88b5066a028459782a5051f2214173828e854b1d0445685d505520a942fc808701061914331821111012d764568b4f16b92d7e2f8873c96bb2d6c5ae874f06a222125aec0f9165e22b42ea8b5d0c8a17e25aec0490ffa2d7459788ad0baa2d7c2fc4b618dde187a5afc6650c96220454d88a896bb22442a680cb054a1dba598c891093e0f1c2654b2f965a22d4597830d060622040cd8884965f22b40c785d5165a22d45978b311102066c4428087010a0e841a88b5b96aa22e25abc27505712d564588b518f7e2282598c0870106081c10881bd0c8a19dc4588a0311512cbe59688b5031e22b4043808501062cc459788850336220418682110cee0e7c454875b0ec622f41b98888965f1c6c2ea8303165e22642a5854316922d441a88b2511712cbe04380850eca1d745974b4d85e209dc1554b31965a22d40c788b10c8a021c041865f0cba220444882110a8e0bec5a68898965b145c0c788ad010e02145aa8b5711022cc43a98759117a22241798b2c96631d042ea8b5b05aa2cc43b44b5b810e02140418207042206f4322876907420d4444282db1666222445e81d711522d66377862096af1d0404380850336198c442835116ae1da416a83a096af0d4404380850eb2222417583a096ab22e43dd88b08947128c25289fc96a709ec13e801496a301243fe82ab056609f40634b4f8d6222c25a6c76511112d2e3c489e09693151c2a18891078e22523e3c7f30f8d1f4e3e98062968f0fac27b4b4581ae0aea5a1c30704212cce043808505b62cca5a0c7550ed12cfe2bc84c48fa31f440234b3d86da0e7259dc5170a8e154c44c8b3990fa2cde24f87c5815e13223e1c7c50f852cd61f984f096672cb44444b318cb622c2597c889117a2cb61b9839e965702bc1494b29878e17da550c4b715410ede39e83b7163215943c94b278e521c6c057819b05c60a52592c6b90bed2c8e1d5846107cd2c86258856e963f025c0774b1d83ae083a544c35515112c6e23584670c252c6651a8452962f1e943d4837714852c5623683e096272544588c54712ed2c3e23683e695f72bec58788e50cbe254a587c66b0cba23ba586c9790c8e25ea577caef107e23d447280770ca21c144784aef961a19ac32c886d15de26ca586c84d12b201dc329870512a92c2e4af8665135d2bee57d89a896072bfc36886d316052c2645887b911792c1e410881d160b177c30b4b03942a016c580c3550f2d2bfe3c9879506a6285257ec9850a8625ca57dc9590cca23d257cc4b70aea15b428a80950b2204e250ac59114292bde1b987a895eb0d441564af3880618ea578c73709cd2bbe3828076952715145494aed84d60842575c1a1039b07341064ae983ba0b3a573c1bd056d2b96120805a95c70c243b74ae1837a0b3a56fc54b0ee52b76184877095b70d5c3ca4ad987e6187a56bc5e10e791f7e13c833b05551f3e03187cf0fbd2b5619c831694bf1d2c52f4ad38e721a9a568c2d50ee12b3e1d48410959b0bc43b94acb868e1e62564c3510f2d2b1e1ee8612958b0dcc5464ac38dd217fe2e9861e8bf717ec38f85fe954f0d9c5534ac183ae18f255fc27f06fa0cb255ec5bd15771c143d24ab9880a18ea543c1d7150d2ade12c8076956b0fac30f4ab385e21dc2558c3030ee12abe1ee8616955b09d415b44cd8d022a12263c4c70e421332555c27f06820cb2554c35105d60e6a553c27f05992a961ef805a954709dc17882cc954316cc54fc44f0ae92a76369805a953719dc54cc30d0edd2a5e2a18772952b150c3b84a93895e1442548c5470ed92a3e1b689ee951b09dc17582cc951716dc28a4a8986a6016a543c27705da0b3a542c3070ee52a0e3a08768950316d428a4a7f85060a0400a4a7d85ee1dba14bc75105290a3e1478723052d)) (q (ReplayFast.packedGroup 6 0x29d25ffcbff1823032c45087a51611303e2908c0d87e6302e249841c980709e439e4bff854a032c033804b00921ff441b8069009a30045d188b5180a300c60387110cde184c30a8bff0b320f5c26a84530e7a1aac604ca0b044d301e3ca877107121ea2601c06700d2300a602c06700d21b1c601ca730e19300603380690bc2177c3864bff80d20134009817d08a61aaa5fdc4af0a192fe62ef81af0ce6185a5fbc74d1729299e04380850606299a5fac00f002613025edc5d50bf12e7633986128fbb1f740314b4f87e613da596c35d0f410a9628b889d010a020c024804d114216641528b2d169e04742a2854f0aa20b5444c8891116a1d5c5fc8a61060222125a7c8a110fa2e8c45a85431132129c2d18b4f16112d5e3b5839e969f150c44c851717c22e72596cb2d117a16940668517169e2264253875d09e92d3e2a188bd0f6e22d2596c4cf01962fd44468bf70a8215142a18891116a2fe45ed87a90f4a2fec39e85d116ae22a437d85df115a22945a78b2d17fb1d042fc4bfb80ca20dc1628b1e96af1d543d4835d15ee03345ab888897b72f6c57b888897f3199c4584bf780ca20dc44c84a70b462fdc5fc87570ec222d4454855101e21ea43d2809705821cf4314876e97f32264066851709e92fde44c85a3094e033428b88890eca13d25fac0cb17e70db43d44bf18eca2fbe25385a309e92fb625789ec97d7004409b8b5c97d310cc4484be78e76114450083290ae92f960428083061215445ec4be3894e28825f0c087010a0dcc5efc2f7073d0a3619c878e81972d6c14680cb00d201942c585c297ab066c0f7428d851a22f45ea88b90f6622825eec27906592f6e042808305aa0b6c170888510fa15145ecc0c102492f5e042808301d20bf40914bd5819601a4032858b0b8d2dce33b8880851b22c4024804d0b6a167445080cb051a2dcc5e8c7c111692f3e37185d70c3d2dce2578069106e01243fe85430ee21db45b9888106221a0433e830705f619dc5e78511159e1044273801101892f3e0328837009a1ff40778011011a0f8c2734b738a861db432287711162228425780490ffa2dcc5e888a50cf62ac44488493061e21f429d8037179d2f46454876d0c8a1dc4558888503362f443d38bd387121e543578bc497a3221416a8087010a1e8c17b839d11120cd4138829096e7150c3b6877105aa12bc5dd866f114a0bdc5588889110a066c1388b72979f108c21083bd07d6139c288808d01892dce0438085009a012c3fe8291052a0cd40508795073a139c36c87a307c60eac50d801316e50a3645880cb114212bc5d188b50a861dc43b6828d114a1d3c5588884851b191416a866f0cf619f445488911102124c558888505ee0c3c444887d038a14ec01b81ef08420a341f580fd019a14425e6c6e10f4d2f2e3e088a0979302ec1584bc796661cf25e2c74f0336295a065c04d0092032c5c285b50b312f0e0cd85fc97831a7c1994bbf8a962b725dec66f0e212eee04480831773101433a854708712ede2a38772976b02bc14a4bb38a6a0f1c2634bb184e21cd25d3c74d03360a425d0c3c70bf52e7e0cd85fa9677174c39a40f58e8603d228ec5e70d4903d629b8768819701a403285c9009a01242cf806500d2170c2b088a10a3a2e842d080cb01ea04365cf88b481eb22544508577010a020c032883700921ff407a810d001e09ec14080c9110a03dc3a8811d166b2cec2aa410d8ede1ce444c8519093e15dc41b87fd166a22943a68baf16e61bec4548bab112210a421683bb021a00525b9c73900ce012c3d386ad0646089a59ac8990cde19ec4548891076f1d8459a40f58e72225444c88a10a32127c3b580f50aa62b8c1888891110a1d4414783b7114a2eb430b43b7893e2e52147c04b0ffa05fc0d940f5912a22644508519093e21f42aa80f5110a09dc5ce410d84fa221407ac7511675032e44a88991142146428e8ba1093e168441b87fd0e7a032c3a187510e9a22d444288a50bc6179400a80f506120bc45ce887c81eb1dbc33d86050aaa02cc15740cb97421cf42e8806500d2170c2b188951132147424f8087010a20dc3fe828f11521d841db85e30bca178400a88ad0196155c5b98119021a027a065c8990ec2225424f8065106e01243fe8ba7061e0c0c17b80f50196027a5d3c087010a2dca1dbc8a9112a226445085190a3a16840438085114a2eac4488ba7174622d45d7876b073e0e843d1836d0f220eda599c00f002217c2147c73d1436177c52088a5051e027c5d788a5112a22644508519009a012c45886d90f2a0d444428bb1116a155c3ab865b021a2ccc3b44bb196ea1dbc057830f10f92ebe3228b7c975b0ef42624bab8ec2127c59a4ba78112020c5d38ba9876a0ebc21a4ba78112020c0348837009a1ff420b83e70869290641b87fd0bd2290228ec51d174b22d45d1c8a1173f1f04458451d8a3a1dc25ceca2111112e6e0cd829494431d94510451d8a3a225444c849f0b4215dc4508519173622145598b9d06122224510887c9737225428c808501061d445cd8b398ea2146459b451d913222542d08577114214645cf88b50a3a22145d1875116712e7e44c8519019a2e7a5d1c085010601243fe8ba301c20bf40648124974702140418065106e03dc046830f02491476042808300ca20dc5d1851d116a2acc07a83090249) (q (ReplayFast.packedGroup 6 0x1a045db4c9183fa0e7a3bac6810ee9322e179827f0596074c5538851112a322c4b98c8f8f4e1ea4247816700ed3236253896299171ed44b64c898e821d144b38903190f06bc3ef4c8587b6184a641c0cd05a11b5e199832b028a283236ac6d500b21b5a5e3c09d178d32062e9875b0dd2188263fc1d7059531f613a8363062d31ee63d875f0eca261263dc91f0eba24c263cc7570eb2247a63bc9b90eba25ea63ac1dd05a531ce02b80550db131c6258858b0f2e2c84637c56d048a051451a805a98db05940b48a4e96c717ac5b14c6b81ae14a427b4c698b2a164c02d4c6785fa1dc2632c519171d318e15782ab029e031a630c37101ca0b3262fc76318bb175c39a4a4d949a316e012861698b3174c5944c578bae188262ac1a30c29314e1e3857918a31d342624c4f84ea1d8c5114ab780662ada626c3750f4d312e010802509cd312629684a11729311e16b8ba6988b0e143d44c43815e0402620c27304e2246261fc7510e9e259a61ec5d714a530ee257854309c928e603b8a39186d30e61c28c378b7e1ea261ac87100ed30ce0b285149863129c39a4c2d8ba617544d84c2b828a15ca5a5c76516951fc60cd85f88fb31fc43ec4c2784e61cd2612c3ab08a9308e4c8854d129d304e1f98c118b46301a604c0a101f93016010802509d12eb61528ba496fb09cc1484b51819a13da34ec37d05a50a961528b5b0b16225460288a50e9a22c434e88a9180a302420e82a516b6162c45080cb0aee229432385d3112a1d8403280490ffa01345d688bd0f522d446088b7d0c3d30461f38b2300220ebc25e85750e7a0c9409c4bad893e14642d38c07175a2df2603c76109e130164508b0918122d6c06587a5180a301a604c8b1083a0a945ad858b112a228428c869d11521d840658577170a2d445338be1110a22243a88b3710fa154c18788910ede124c1f98be90ca2229433e888117ff07143134be98c8e30d25d7c6c50bf12dfe1388a2696fb022404183eb07e62fa25aec6470bed2d4e147873c96a31b8437487a511791a7634e80cb183e2e1259ac7fd106e2d4a53ac54d14e92cbe194873c95f31efc45c4a7f8a42127c5fb469d854a22b434e86450cde19d445288b1112217543588a070b162254520c74d1651281e5a888b88d3b1a743b649ff84fe1cf234ec41d054a281c2ef88a50d3a2d6c2c589ff11291a7650385df114a0a9434e8baf112a1d1c5bf4a07940e22e4520866f114a1d1c5d74a41809a012c50386db116222e4024859f09b615343098891114a1d1c32e8b7c940f1074152858b112a1a7427680490ffa20dc3b789ff114a29043a888850612155450386170c2a0f443c88bff0e7612fc06382b094831074152858b112a1a744ff88a50ede1ff441b8a4114fe185c503c2990352281c39e4a7f883a0a942c58895093e145c2bb8bac948315dc20e82a50b16225434e876f09da22141878b3493ff1dbc45888ad0be61d345978b750d6227fc44280af10fa154c188889115f62e824ffc3071102197c5be469d8cde22943a68bae883b0a9406580650ffa20dc44c84b7174622d45ad8c330a96107428a869d0e7a2c7c61289ff184622a24ffc2a516b6162c44a8899174622d4619854b096e1a7439e88370196107428a8065163e09dc44287510ffa309445685d71482229459789fe948320dc3fe806501960a9444c8b5b174622d425b869d0e7a107428a8c330a962c7c61288ad0bae29fc13f8af9075610f44468789050209dc0258a1911621abc505c6e30d1d27fe2a388911692192c2fe469d9132032c5d188b5054a12dc20e85151866151c4488b5b0b1622542e88a0b11521a745ae85e314811a7606582a5113212dc20e85150ffa20dc4ff80950aea1a746084b5d896e145450588a90ba2151c448854b112a019441b8069009a2d740778c31148322943a68b490c962cbc2fe4a0b80d2013452085e716b9107644c8ba3116a30cc2a388910a2e228441b806907d6282c1da84110bbe22c445284930839282e1f582a5113212dc06580670ffa20dc034873d184e2224604857518560c941948a0b185a102c4548c130e221ab2609c8bd0ebe22645d188b51866151c44888ad117a1bbc2eb8c13116130261528899096e2d6c5d188b507d630cc2a388910a2e2284033804b0ffa20dc034804d076211544588493186e302436388a5083b2d2432e841c986f151c41b80690762104402684550df62c22613cc27186e29fa619c0cb054a22645d188b516b630cc4504c37876215d261ac3c7083930ce5848771096e143c032883700d201343d487a505820c3c1c480ef163e1e545ae86930e792fb62a08bec98131cf435286a708a206246044c318ffa20dc00a8a7f14612d76008809516b930be3518332985b032c3d44c2b80ca0124614c09b027129fe3fe883714fd309e032804904fe0a0c09c4c25896e1454075827f05022be422880149847019c034873d058e0b1432187a90e1d30862ef8c1c983f1bec3d24c1d84ee1cf260bc6c116512ffe3fe883716a61cf25e9c30b072d0a96450810d182e2ffc15280cb183622f43b686450f4a1dc43d488a5183a22a4533830d110a2f4c4404c1d8096013437d86d907121e5260dc8a10f7222c260cc6470eb62b0a60bc049009a167260acbe511092ffe024804d17fe1672609c6510c3d29d633d80890106) (ReplayFast.packedGroup 6 0x168c4ca421984321aa26a0c5bd0b7e0032240c481091610e269fcd27076a144236bc2250dad34f6061834f055934ee06b84f89a7305740bb4d3787be186269ac25704b60632699c1db0c8534c603a84871a5f1ab443882269a5b1dfc3bd89409a57122c24383ba9a5301ac03785c29a4f00d401885109a4b1efc46b4d238902126a690c5291441347e3be877b13192d662eb875b16b134760b18138964b30b45924d1b9086205468cc5d50bed33f667e89bb0d7226a262dc02318b5345e24980370841345603885c89a27008c01082ae8b8b17bc13d873c8b83171403985c09a2301bc03585c89a1f1dfc3bc89489a1b12cc2f6873c9a17059c0784d098e5a13d2683cd071a1214e429f88ce9a13254429e88c69a0f267c46c853b12b533c61ec843299d733c46754d0582ce03da681c5e90c75287e50f899a9a03197c33489aa99ff0ab4159827b036900fe041803e99fb1acc36089a699f7000c002828899e333c44bb852b119d33e62f685ef002933de66e859d09c53376273815109c5281613e8a048197032c2c48cdc99eb03ac1664cf38efa1dfc49c4cf18a4614f44654cef90b2148c42a4ced87560f4c66f4cdb801e09f466d4ceb933e260429288d899d3242448285231225339e144803100660b42672c0570271338e01180210565338601a80330c85337e35288710dbd21b60be886c94bf066c52f4cdd8ac21634438805a99b702ec66cc2af055a09040da4cd787c6138a62cc54d155719d43b94a5388a20eea43cc54d10eb19ec3b948718d4a08e4356486d846a06ca434c525144121963a68a5290c31d3462c485d8a362eaa00ac82900292156408885490a320344284847900a211a418c83110c9216640c885c909b20b4430484990662162421c825109920fe40488489077200c42148378ffe20ea410c821107d205640e88368fdf20043f747e5900e1f923f0c8150fc11fde1b38aaa80ef1ff403b47d78ffa1f5a017c01f005d00fe00f803e8077007c01d403d803e00f203bc7f700ed003600680768017002c03b4009801201da00ac86d0029215642a801490a3214400a4847908e0052432c8750029217642e801490c321c400a485990f20052426c8690029212642680149087210c00a483b9076005241fc865002920de43080148fdf20fc00a47e5909200523f0c85900291f5e41b801480db01b400a406b80d6005201ac035002900ce0198014805f00bc00a406f80de0052018c0310029011e3f2804680031f9400047d58fca1f823e5c7ef0f95011e3eb80468f9b1f5402340018f9a00023e5c7cb000129262f78a4899ab1d8c3134a538baa294a62cc64b18b111ee3b0847a945f00a45174a29805628a25e3c09b178d03d617380f497d712fc5f54b17806a2c5a635c76518d531d61888cac98c30a0463a4bc585ea3182525c64d17890fe601a8a4a84cb01fc132419f8036067a1e5c02d07f1007600e83ca948f17ac523449581021252522c77b14892ede33d8bb699a70c0c3ef4c8785fe321a5ebc54b17ad2b3e01a8ace962b009458a4b898cee2e22587c025161d2c7e0188b1e8937022424d4417806a105a207c035081d104e01a8412882b00d420a4411806a10421f2c02507c900fe017803e8933022424c40c580420312063c021018d032601080c884db021c136403b805e00ea01ec02f007905de0428176948700d452140ef806203ba078c03101e103ce01880f283cb00cc0f241e18066078207bc03101ed0f8601283e08377008c0dd41e78066079a0f1c03303c50f9e01283e687c700941f143e9804a0fa20dcc023037106d601181b4836f008c0db41b3804606ca0abc08502ad30962308c24964700945914cd18072048a667c44f0ad9333622786aa9997125c2194cc9881a190a4eac9d506da331e4b98cc592da330e3dc89649983113c2f386fd0d4932c651088c89903113c24849d592da27546588c80997f1ecc4b24cbd8072049251cc1bd194d27564b68a3912d22754323896f12ce32e61868c8e993305041cd4c81953625ba3ecc21f0655018e3ec80629473259451c8c9912dd2e2e11c822895a716ac25384f0958715ec4b14a399532320448e8a3912c21d94569894b0cfa19dc4b3896912da0fcc5c58ac312e52e2e1f985d30eca2e2c3d34ca784e21d9406b8ca6947325b444a880d147225cc1868cb919771ec44b84cb986821e543cb8399073608fc238814d00b528e61868851112a28e42a58770996f19f43b94c898ba6259a569cc81123a322416a830d12de0c2c46482ff15a6240a3e3c7c700012b4e3a2875912ca14f43b447f395a60caa3f3c7f30fcd32ce1a0879499170b6c3b44c899902247464587651966232465a896f191214ac1708768996b1a043b74cb392da32b44b78cb18f822592657c6b112d532b63408ca4995700e408e4ca9830a060c1954ca785b20aea652c5530ee5328e11a832a99431d8c0e485db0c4128e63d387a9091e16fc51c826907320e7c19f8176993f08941954c9d87fa14422fec3bd0bf9322e645896f1937259464cc7c112d9325e2da87ac992b12dc39e4c8b992625820abc157028205da640c2f304fe0b2c0eb8969191625bc6408c8f12ce191c4b64c8185e6322c4b78c8f190225b2647c67d0edd320613f82f3154e0b2c0de81d712d2225442881d3191e25cc64089669927)))) (q (q (ReplayFast.packedGroup 6 0x1cd2745c003000a001c7478e8b10613a7e3f08599094e312c2a68517076e202274ec5a10b4e20cc74dc7a91d170db41b98cfb99f639fc7454e998c963a5e2e989e987e627a268bc3f31a2d3a563608014980b000c0028007180a3a4e4188e8f9d1e2062748c6450eca127c0038005000613141e3881d0cde19f441087ef07e60edc0e285a116ee189a747c007000a000c746c7bf00293a2e1818ce29d13146424f8a20980b00140018007180a20cc40c8e878f720052742c6fd1a5d3a0e2438572980b1cec6028e8315ee0bdc1b98a7d14f21e9c2478e851d0e0394084807704a20e7a743c021003e0b4408e825b02e601da742c2f700a2013c0018d0b1a721554168839f0d02096c1364e839cfe1e5a740ca21106d39fe002800306a20d041444e7d8e76150c6254e7b99f60d446714a278eca289a73cc6e313d12f6e0ce8bda9cef1b2c364805a9ceb030415646dd80ae015436e4e738ec213da735c7611cd539c61f98c6a9cdf0ecc23f84169cdb0d5c1ac805a94b71e543c9835706b2296a572c7950f2618540a98ae49cd70fcc734c6590c49399e2c0858b0f2e1e4c1a4834b08de016a719c49f0a3e38ca732c3a9082d2e4e5c987949cc7292c4d74e61865a08dc1994e5f97ba0cc412a8b8a9c8f06bc30a4b7b8ba21cdc72385f688b31d3c5bd42918bf21cc4148401d88b2007272ec3210f1624ea72dc77f1cb30c8449d49fb9142002c0048858832b06544fd4e5785e20b2a72acb170a19394e3a8833905251f7e18087de9ca3057c0774e4f83ae0bec1064aa589ca139c0a98aa494ab34f452a4a038bae280a697c7391a5d38a61ec8e289c9b002c00680309c9714442458ace9c9314fc29489809c8f0ef42714e45819a36a2721c08100f6108c4474e418cb623ba71fc0af01f938f611e826c9c77109c1d483e29c6314a47184b7b83362dea71cc66f14f938de05084ca97ab009c0158bd510bd2a763688a9c96c337140cd88a28fdb175c5b04047808e1fb2361c3c90d862e7a71aca890f2d37f62ef8dfc9c6702bc2654e3187e6187c39784f09c0b0a0470245db8cde18520e0c5db03821882717c3ab1c5b11841f14e2b9c0613a2578c54d0cf60f7457886168953128426243ed87da12a2714c4af0a82138a713c5df0d113896258858b09c921d62a988749c4711842b94e218c2a186433d83e096570b8c5954e1f9256235c4c78de112fd12a625484f09c3b19bc3b94aab8aa62aaa4f6c54713d9386e23f84989c33124c6d14e178a9a3792704ce090ad9385630c886d0d55384e25f82830e7938464de85d51355383e06682b89c1b0a04705c5ef0e7938260b185729c0f077c3214e0583b20b2a701c143011e0312700c14309d137fe01680271aca212a6fec671157137ee36387989bf30fac2104df78d8e18626bcc2751af137d64428009001a002c41d4ac38b062b0a6f9c3dd160937c625784e69bdf002c3f74ded801621326f5c6c114ad37a62a185511195379e1ee861a9bcb0f742714de387ae138a6f0c4b70a963652252c4a5015213226efc7710cf61552615c58b0f261e5c2588c2b18dd377648786e51221376e3cb87950da628526ecc3c7083d375e4ce86e5133537562f086149ba7177c6b9840b149937460c182269b9f36dc4f98afe9afb154c6be4dcd893e26126e5c54b18cd37262d38da89b8f07742068da49b8b01ec03f81f297af222443e8bd71131370e2a98a789b8325f46ce88d49b7f151c6b04dbd93521b944d34dbb8baa25f26dcc30f05ee230a6dbc591160136d60578db3902236743ff4db191a236744bc4daf8aa635826d6c65f0bf136ae2f7821d0d4d36a624f84f4866f09cc19b80b10525369e0ae839c9b4b003400480329b4700dc2114c7188161562615c355151228d42378573185613a2637c7970f2631bc2b745818b161e5c3c982450962301463885810d8e1b4402d8145029e15cc2748da1890e30922c0c58b0f2e1e4c12284b1180a31c42c0814f00b628d42b98c2b811e34722c0c2450962162c60284e509d2153423783e300b60eac61544a38b0a16043e441978322065c2514d9f8af212843e24d9d8a9611e23e2c5310f8912b625687ca9b37150c3b64d99914e218c3e94d97895e15146cac0e90a1d364e0e181c113c9364630b8613048606ca6c7c0e9059936263638d8918d21e4a6c6c1c516b1362e17b891a9b131b4c2f08795048208dc30c86a70d560f5c2448b189b0f178436387930f2a184c2368d8582a616626c1c1e1002605ec5264d819afe259428d89509aff1464290894a9afb19ec3b64d7b861e1dda6bcc363057135de246840e9aeb255c40488911ab935ce2ef866f0c7535c625983d7077535be2ef86129adb20b445a8d5d137935ae2a88c669ad3154423c4d6782da0e7a6b2c4930841358e2a68d618cea1db26afc5d50e6935766a885950b2627cc6adca890f2935662a987709aaf265c4bc85a31311227644e800d0012002c3f04d558ba617544b486fb12d5354e17e876e9aa31e4c3cb835513e5353e0de81f08fd30a040f14479861e1dc21e5ca35077611bc2368792800300b423c83cb00021fa26a6c581079213126a5c9070b4624126a4c96512c6168c4b04d479a8e0b7c17288fc9a8f237c16d88e09a8b1e143c189389a87350c6a289870b5625da6a2c5a50b4e25d26a1c9a3130a) (q (ReplayFast.packedGroup 6 0x30dc42a4025800e0014001880500a20cdc40e884d104a20a432280250046196c3278b06904b00140038003103a21342768cef0e8a0b6c3ac8768903b0ddc003800500061ea42d085bf02ce057440c88110ffa21a441b48098cbe11623fec021003e0c3c08e47f5815e394a19bc051066e13be1bb87a8866f001c00280030b7616fc73e40518dc2201419b807504ae0dd438187070fea01440038003000a208400a8805104a175c3fe884d0c9e1d8c029845509de2ad467144ef9a26193c24e8721000e001400184ef10a2316c62547fd893a008400380050006008c65c87a90fde13bc0e2885118962bc42a188091cd62042028c82500a21cdc3d48eb51b66001c001800510421d8c00a80170ffa20744168c5d1d5a20c475e8ebb10761d444288c4b0b02150c2e1481d800e001400187bb10623aec40e883a80a3001c00180051042209475a8db30dc20144012805300463a3c3b185d7004a001c002800300463aec30b883b0c8a20744168cb91d6520763b1874518b91fd640283370e0620940038003000a1c1c410805300a220742f886d90fea36d4402833704ae1c1c003870300ea209400285f10fea3ad46d98e549d6b005c003800500061dec3c488311d7a1f9272ac81d000e000c0028821100a395475a8851096212bc2e14eb58ec61d3462e4e55802e1cf23fac017093a1cf2277c007000a000c250849f0fe90cde4028051000a01dc247848d0912120c382870103ce08a472a8ce3000e0014001801510420cdc41286e100a2014c6d98eb50db63aec277883a866f009400f8007000a000c3228651066d13be0038003000a20842eb87a90ec61b84003800500060d7475f88011972213468987450572187c3b480cd09de145c28988549d7f1d8c0e28eb7056d3af61b6834106553aee00b802100463ae61a882b09a27005c16a82db1a253ade00b82d505ae344e68988029d6b1d8c2eb8025003e001c00280030046186c3228ead10621e543d4838b0712081c759ca3d0fdd3ab63b185d7002e0084011877b1d5a20b462e874b10060c0c1574ead8ec61cfc39a4db3800e001400182751b660db43f24ce3809e000c6714e8f8db6186273ec7e1094e204272ac0770e0220940028705000e000c4108489091a123c4028051009e014c40e86d91b6a338e3d48ce306da04e26dac007000a000c3d4836d100e09d43c48c5f0e8e1d3c4188a63100536ce00b8007000a000c13a82710fca200c19d832a99c712743fe8007000a000c2ba87e1094e128442a88511caa14542a280ee98b7145c5a04017800a001c0018017109a00543e08818973709441364b938a92143a406c30b1a711fee18e82268feb21542da87e0898f074c1b782d0866f10d441f42bd82d2058c197429782ca047200bc01710060a5c6718007000a000c00a835110621efc40c4297802e0c0c40142958ec60ada00bc2bd002e1db40038003000a152c41b876f1cfa203439c8c5b103a0b540578b9a832f066c14b4017857a13b400380050006131c40e867d0fde2e4c00a866f10423a3c41887390046014c73e8e210d8e209437185d71b6a2024322880d0ea209bc6d980af1d5a0f14759827f100e005c13785770f2e0cd414940178a6a02bc3a884c90ea21fec3fa8017052a0cdc0cb4eb3900a3ac60e28eaf8ec61882756cdb510120af473e880d09da36cc29a8007000a000c263881d0cfa1fbc00a86451c3220625c9c2e31b65131e6da88090c8a000c00280071d1e20c415e8e7d101a1d4427683c71b6602bc5c982e3100219dc41085d3098d2e4e6da8809057a39f440683c70c8a000c00280071d1e20c43a88b930cee20842e98eab106e02bc263c5350bee1abc3c98577098d3aae2a58ea986221dc25c9cdb510120af473e880d0c8a000c00280071d1e20c43f7819b078e1d441378b9f0d5e2e4a6dac003000a001c15e85470cf61a043b8881d0fde066c16a82bd1cfa20343a884ed04de36d414a4ea78f4e16fc2de837500ed3a963d8801497371d441378007000a000c1868b9a9d47152c6bd4b9b97361fba74fc76516753a76057875105253a6e1f98e798bae39e2748c49f1cff147c5104e7b8336197c14842bd857a3016602883299f710dc70d843a980b2064003800500063a1a15ec8111032000c00280071d1e20c474e82bd04fe201473d8c05101a3a2418787fe980b204415e827f100a30140018005000e3a3c41888191d3a1cec2c58c4b0aa21f8428b8cfa9cf7204415e8c05000600140038e8f10623a6c40c8e9d0ee2145c73d88211cfe162c2a687e110123a2e25383b69cff013c02985990b7216ec2b1807706fe1e9c1a08257065d39ee0018005000e3a3c41887710a2e1dbc4088c05057a09fc40282791076206474e85770cde19d440e88090e9e39ec748880c9cf7145c00380050006162c2a887e119f72f8c41b42bd980a000c00280071d1e20c474d873b009e014c74587a7091e33ec37d870700ee16ec0b38599189615342078e7b057a1dbc31882d0857b1ce415e876b0c7d39ee39c805100a639fc73d87950ed6316c36c4cfb800600140038e8f106220446028e9b10323a7439d804f00a6208467d85bb1d3d3a860e287ee99f720440038003000a20843b08c051d1e20c474d8e8b0f4e123c403826f00ee170c381858b104a20343c485d7093e33ec13b883b0ea2) (ReplayFast.packedGroup 6 0x3bd61d78eb29de716846034ef1873e0db41ad4a0981322822777c1250246023407b4eed81821392732c4391cca10ea775c2eb05593ba633986de9dcf0d544f94ee585f61dba347c6b10d1d38b64ef8e2c9dc70b3c40282cc9dc3054458a8edf8022031a76ec2250d553b6615782ab029e3b621a2c27905560d0e1a1834500b53b6e13d85e5055e0aac30a8617029e11bc76cc24500b53b5e1428287108d3b5633b8a849da7155401d84349da314a41db4ecf8d622ca2765c4af1d953b3625f85b7026615ba765c54309c53b2625f84bd108d12b6238815300b512ae25584ac9d8f0d243ca4ec593e60d643cb4ec383aa18f2760cabd1d7e209475e4ebf8e0e313275ec8890016002400688469d7709f42f3827b19c209dc13c8d2f08ca0eac1d8864303c22fe436f4e8389623a0c5904eb790fa002c0068009106d3abe13887650e9e2cea625c73b189539be21d8e6f086d3a060a780c49cef24041db89049cdb1b8c4874c4f989e1d9415b82b9038a035c4694c4f92f6313c49b4e67885a2c522b4c1bd0cfa229433b88a90ba619142b486e117c23abc44445698096013433e86d90cee019c03487a50f4e0dcc0f38013030a17bc0c186ad0ad21cf252dc0870106082c3b582068007000c52d4e4d8006399a52ac00314a9385e0018e6c9be3000c7264a9d80062a726edc0031ced283e0018a0e9abb000c6ae4ae580062b92552c003154931be0018c6e9b9f000c6ed4dc78006373a57fc00315fd36960018dc69b13000c6d24c2b800630aa6a8c0031aa1356e0018d888daf000c36b406d800601b2688c0031a21032e00180ca80d7000c0354031800600c2673c00319cd01be001806e8067000c0194d278006349a01ac003006933860018ce09a7f000c69f4c69800631a2631c00318c52c0e0018b029513000c5444a158006285250cc0031431016e001805a941b000c50649f3800627ca50bc003142d34a60a98147065d30661f98c18905b385c4168d291ab61cec6f8854d0aa23acc3cb84e9029e3a02759c46f07c53a9e3e080149c2f000c4168d291ab61cec3eb84e308de0f8c70b89f31d4e1e5a70bc73b1a523acc2724c13894e304a416c0031a521cec416884d1c2e20fc74988551ab61b1c42180150fae2a7439c8033006a3acc274860b0c7e208475ac6511d353ace0a78796905b34a46ad86d1105a0052756c46508a93a9e122873b0db231cc1ec84e309d2153c740c29f018934a6001801510b2162c7408d290f7221244fe8af717e60a22740ce931d01356e3c985930fae356a749c0030e763a4a6adc0031ab53a8623084528ff708dc3fd4e938a86349a747c145027108b61168246963308d411349fd80060d440368b1913fa0bfc136823f0f2927f60018b1906a201b43eb8ac90f2a27f411f847104da016c36c8151035e0aca73ec4710f292c661a8879700060d4458c83a10fae39f4507801500d61e5454e84710db2090c1598177022621645588e818f82213258ccb19002939f600a83511caa0e8458cc303163139561a8814d0f2d394e0a4839c9c9f05340bb4e35828e04ea6fbc5e70df6190a58ccb19109927f64fe8df1909a372600a8b198f8221624fec0030fae27cc1ac80150d8e205436686cf0d5e00cc018803500da00bc0378a65108e06643cb8595142a054442883e709322c6441982791a5e1b8437d88210ec6174c3238a41107e10d431086811d4120ce15682b1060e06d20ccc01510921ee442c419587920f0c0ca41938332064c4fe482d80061f5c3dd8e35106120a61b9881985e60b4207dc0d701f5065e33a8a7c802f02bc0cb40039052206400187c10f7220b441982f7002d36d637d87a69b67057c07841978cca065a689c5b70a1d338e208851498b7168c278407781da0b4a00bc003002e0dcc57b807702ce0b3203bc003002e0dcc57b82cb0f4e096c03b4c37894e30da625c2cb059e0dc407841978336065c3988a5895c303345704c378b5613d2608c58318c930161be87a6960f129c6084af182b205da03bc48f00ed2ad63ae8dc890d319dc727481d8ada123c35248118e02201e2dc87ac900b09640f14803821205da2b4c56908a520061b987a6892b17846fb447788ee12523ffc3bf13f91ff6250857d09911f862a28df089831e1c39a443f8c561cf21c8c22306fe0cca1c6c6770ee50d960578196866f071465340538cf62a42027c1e10c8500963af836501a60ae2011c58b003f12c427440078ea2367a001c00318090016090817301ed000e00380050006007c7494021874a10fa00fc0250f4e0cdc00180251d4e341440280211a2620b400280071d7620ec16c87ff0ffa3adc4008a9b05aa007c011837503ce0e4c1034021900a009419b8ea71022000c68285a1000e0014027884d0fc212743d3837506ee01dc2dc84c119de3a04010801f00a61e5c26781210722047a029c021003e0e341c4811c809f001400180071d7620ec1388ea71022013c02987a706ba0dd41bb80770b72289c3ff8d690ffa16641c687968fc3201419b8025000a000c0038ebb10761d143ac8271002e1cf43d385d106da0dd41bb880700ee16f42dc88110fc21e2c6184337804a1e92028c0dd09e900964028051066e00944018007000a000c40e884d1032001c00280031d761ef4418482586ee30da012c007000a000c0288377004a))) (q (ReplayFast.packedGroup 6 0x22a444084ed08320214041806700ca01240348df50ff222f41388763038a01e415d887d019a152c08f8093019214440088410917b22844448be116111fe616b8bd68ad30d0459e43a3815e0b641494263811232e445240878092021c0648085010601941888f1516920472043c089114a19f4043808304c50a460608305055d098e0d78b4283ff02244528069054a07fc27483d70fae103c52341ff8112229402481ff0aa2137c5fc80c483ff02244528673009238745428311018906461888772813306140f040798ec6071413888a1092614ec01b81f103de0aec6d1842104c606441d183f100f1022604488b1174a0a942f9804b009a1b7c79a4089974a0a943cb83350ff22d5439e8b3103fe022443e806700ca01a44588b731bea02645a3877105aa0c4473d8880813301a4033806511622dcc6fa8ba5054a1e5c19a8b3103fe15a4440819b0cbe026416a8290813315a40258c1b117a2e941528793009a17cc36c87f916aa1cf4044887d010a020c03287710ede04742a5855301321a1c07b8b7d86e636d22b4cc1b117a2e9415287930ff22d5439e808910fa0214041806506221dc43b7811d0a9615a404c80f716f30dcc1654b738ff22e94598808910fa0c245f28ae315ba2254322855311222dcc157818f17412dce5d2808910fa2b742a9889117ca22541e385170ff22d5439e849d03fe38da598cba5054a1abc78d8b868ff31fe45d2808910fa2b743fc8b730142022443e8ba517ca22540ff851716612dce044887d174a1fe4184827d17a202140418065023a04945a4c54b01ed1fe660d88bd174a0a94044887d0be6019c032804b00d237d45a487930d5e35a418788951e2a1dbc2a9864511220f1c5cf88811e561fe25a4cba5011221f460d88bd061e22125a3c4d301252be60be81b49503153c2724a5b81420aca503c4b71501221604380850096012477883a0906b073c165420b860a153c0608cbc83ff022443e8741182a22d2044c089116104361b687a68113281c08688a90c8e2eb45e588b50f262b24357810d1152174c07c8c1b117a019c03280691bea1d3c5258a570bee22040c787f903fe0bec04441ff8be6021c0418049009a082c52d868111220f1c44a8f2919ae0312044c889077a04344548b550112020c033806903ce07fc00981850eda1cf428b8b49093a226420b80d7086a39cc1f988908ff3021c041876f0ad2081a27bc00f02f6318a086cba5021a2df43fc8b891e662222086c83511222be460d88bd09ee1bec5b980a1112a2eec44c849f021a22142f9826f0e52305c5cc863917a22de45a34b998cea2d54044808300ce013431f843507ce004c5cc81e0982f04344428835112219d45b647f9906a22445dd88990ff22df45c488891e5e2d125becbd116f92e661788cd896fb13dc41a88911776226433a88a115f2225429885f30112020c033804d11123cbc06b8f310c72078421a801307cd13de57c8895106a22445dd8899093e19d40868885114214c45aa863b09ee19d45bac2f10edd13de4448f2f01ae13da086c83511221fe45d188b5177622640868881171222247978f331173035c5b7410d983622f408686fb116222e457c88950e9a0b8c0cd865f176a1cc42fc410d95f222540578835112222840868b73912a1d342f98089010601345dd867511322dd4790843a95f32be45d24b6f84e20aea57cc8351ac62242446c747182d20d65d188b511622dbc41a8a9b1102306c45e8087010a019c03280691b6a0e7c456830308b237d241acc1b117a22c4450836d111a2be460d88bd174622d45f088891e662eb4033806500d2299c54d8df511021d3c5be47f99e5a22445b78b7280f320d403c87f901a6033c4f24b7396e622c245ccc1b117a1abc78d8b9911712dce4508f2d1122124c0de8b551e6e190c1f5863d0a7610843e0803716e622d279bcc1b117a17cc5d6804b009a1bec45886d91e6b22843df8b8696fb066c52f8b7d11720cd43cb4f2d9e5a22245e8c8a111622f4460d8be111793cb679688b11142035c44c8bbb17a113de1f5840509ee22625a3cb5511422eec33a88990c7e14945a34f3385ba0b844408a9b11693cb679781bd11423cb444a8531174a3cc644a8b55177619d444c863f093e2d1a797c7650eb222645dd88b49e5b2e8c6b188b49e5705fc0dc4f2989d6139425983e29e4f0ef46d14f259ad22ac40624cd7802212d466b4f23802203125ebc2e317ad3c8621c83a907cd3916722811c9e3f174c3104f1d84ee395a78dc6c111612ad628c8ab49e331d7c2e9864d147930563a6874f182a225278bc3b1082116ae2d583b699db0f5c67645878e221a9a1e2c7490b0e0f142624f15810a020c02481250246023406447e9859a1fa41684f138e922e3a788c66f0edd3c3e25e873c9e1b0bcc63f47db897e1f6a785c1a905613c26228856c9e0f2fd45184f05855e02346314f03876a105a780c13706613bfe39c82f305993bf605a85589df71b042fb4b258e8e2c9277cc3af07cd3b3e3a6865d1d9d3bde09b857298030ebc1f14b3d810e021459e4b55980217844528b5511722e8c45a82a50f26179c45486930bde1abc3cb80870106019c032804b00d22e143d38a6717c20e246fa81b903ce081c525888098032e14025804d16aa22e45d188b5054a1e4c36c86010ede30043cb83890f4d) (q (ReplayFast.packedGroup 6 0x1cb413d82b1031e06846d688e28e5b0c4c7628f291a8a25243968bfd8e063132396c04906263b1453189f31e5235144a486c7127a054436787910d5e1cac39687a70f4a05a4798848714ea34bc2f38833056225144e8818f17f91cb602483131d8a298c4f98595126a24ec7948d4512923cac363893d127205340a886cf0f221abc38086fb1e6224fc43089330e5a24dc2df87a902ca1f044a288330a8e1cec287472d9e66168c79b838502ca1cb279bcf330f52059c79b872d92321cb44628301195633fa79bc27705a60ac415681f703c51cb63968a209e6b1aac3528257044d3cce28b852f0a62251456e88c49e6301240058009001a1f92797c6a51e5e1aa2189c35106253cbe2f78f2d84aa089a189c0490f163b1479483130f2a29c450786cf02a2053479589870f82264418183a1056633fc101876e9e57250c3c5898e9e5301242c785911c2e283a762c0491d8a1e4a790c049068e283c3cb81510559371e0248dc69e3701241ee8de50c26185c66e84710486016a78bc30d0ee139a60e28e68825312141d88452814f19dc31e408b8f921f1c053812901153c5607582d29deb00440784ef18e0e1eb2676c15f19d93b76338863c9d9f10042864e7f85c223f20cfc1c50392067a73dc37706ea37d2739c861120139b63d889109ca3127c28c84f09c6f14b42624e3383a20832718c6650bed37c637785fe9bd71bbc78c4dd385ee0b2a6e8ca2111f936ce24f82f7061e23f473f88c09b33035c7394d9388a2103a6c4c3f30bfd35c61f9864b0bfd34fe4868c5f121d34ee47f827511f934ce23184549a6324f40cd88e29a1315d42b68147027133d602a859e99db025409c4cd780921ea45ad87a498fb192c3238958983701240048df096bb174c5ae4c17922239b44864ac3958625942be8986982b038c064812497cb25b45f0c86112b12f6e5e789be97af14645e8c64707e60f1c6054bcb83a60b2a5ddca2111b52ed63c58eae975b059c5a44ba587062e625d1c5bd17431c043d24b998e061e9a5c4c51917552e1e12e870c970b31d446d4b7f8092002c006800910612de620b8b73886e10e423383e696b705945214b558af21f125a9c03904212d2612d82a580920a925a3cb2711ad2cc63608a4a86cb0b8c1b24b258cde2cc2346c68d16492bce16c8af2956f191c55b4a858d7a2a123f6c75b0fd91c2e1418cf48e1301240a1805a8b371c2403a870a8b2f165c02b859a911b1d1c77d41938cba223200dc01b0325065600d8194968700ac6c947f584e61fd259ec7611c612cd63a88e32966337f46e94b2b875e33b258cc7651a112c2640f8d988d1f17543474af38eca2dfa55bc7471bd51b0e32f86c2950b1d3c5ed47c58ea21f121d3c751165500061d3800094eb123c6984a678eca34ea45ac7371a7d22c62ea8ece8ffb1d243fe48ad8eba30da252c751094922a62f58d32914b1e1463e44c78bde3b721d2c2f3098d00761d2801c9143178c6b8489984a6374244ac4851e2d181e3038ef48ff706243fd489182fa2c62444c0951ca1221621b847f08752206024800b00120034410487d95e610722b4c0951b6510760248009001a002c67043ad80922ada152c00b1b110a3e4b889cd156a260a131c1b30c31022617e887480932d6c5d188b504c60bdc444830f10fa02244528049112229d444a867b051e0e245c287a90eda16842a38e9111310a3e5d188b5054a1e5a131c089114a01244488ba3116a07fe33d876e80d30f74274406785d62de2032c3631559013600781a918c5012e142873c80932e145d2806516aa01240088013075a1cf45f082a5009601340338a850db62b242b4828880cf0a943c98b5a80932e9404488a5197222045f08889054a019420c8067009201341f081ff04c61cec04c828f00d2182c3c988850ed613940488f2480d30194026841907c202244528b5500d2366c30a8899081e2a1431f88ad115207142eb8e6a84c70194026841907c22e945aa82630eda134439e4263974a0194026841907c202244528cb9110235a443e88a10a760ef43228e19116107fe04488a506062ac459a876f09be183c1574087895e1cf2032c8b100ca2f2c45a406596aa022445280650c26012c0268a850db6185c043841d1132019c03481ff0e1a098c5c28b550f4a1db43cb876f09fa0a8c5a941ff810e226403281ff15362d5404488a50c2e3644147817b0c7e1cf43ebc4ff0ed907fe025804d16aa022445280650c262a1453386da810f019420c84ed161222a45d280870fae1db45718554810f106403284ed161222a45aa8089114a185c5d28b3100d236445c48889167a0fac2078011076607fc44a8087093e31ac43e4b3d811222945aa863f03ee323a598cb5500d2004c0bd840f0c7d1f5e025804d16aa02244528613150a1b6c15287970c2e1f5c27184e90aa21cf404882a11d011f5e5aa8069096a12cc20787d702f618fa584c065011222945aa8613150a22c475a88ac80cb2e8c45a864500ca226404488a5116219bc4548b55161218645428e9b11592c2604488a5116218341528f34950b022445286c716b522f613f837d05951fe62d384f880cb0194458409384ee03a417782ce810b003c06240798ea22ed2032c645179622d404488a50cfa19bc276841d1d9601e4032408384ee318c782800f1dc501e65338b5a80cb) (ReplayFast.packedGroup 6 0x409e2d38996a04b0aac1588305018d408e2f5804aa0431d1c3a48966a03f407c81088c90a4a2592810c5190a3e233a80fc97712c214c4465501da03a1d943b1897aa03b247c3b08926a0370c6c3cc50199256405e3df8922a02b183c2f2828500260f8423084670ae2124419384130c660632809cf33138a27243e089a094531d4c496876513010ade51482b6a023015c02c835a9e1312f4784435f86be0d844f1500f835e0bfc1594fcd80163f32806c26906de0e7a3fbca1506a616443fb8367026a402e1cc839d05ea05da804c74d0bed401e3a08b40a00b12c47418c250ae5400e2c584b11b9e1e4c3638a9d028a053c7418573184a13a2800cb8f098a12844ba445f879a10d422f83ba9fff016c1a68f9e9c6706847194ffd88da0d327fdc73d04f609f401a4ff98bbe18ec321867303c13fde0d582b29f1b24ac3e0892298f31f04495475981821f823aac5df0ce618f23a9c7550eb231e43a989311d823e327fac25903c11d5e2df85bd05491d563ab87551ee921f62ef887c9fe70a0c140882c9fa320244bc4cc98bbe19c478d47558eaa33247e84ff191da19a44ce4fcf8b7e16f47f881df1f9e1ce41408fd90c853f3e0ef82d31f9e142c4544ff1850600240ef8f1499932bdc2de85bf199203ac141800907063d4a664c80115ee16f42df87071a8233247f7c0150f8227ea3aac7551fdb26643e089b29fd71e4c7f4c79706aa2a727f3c0e905ea0b42767c5411d9d3f960bb839e9fc700f41034fe187060e140064fdf89ce33740624fdd83a60b424ecc67907fe27627b1c7051ec53f6e1c280e505a13f6620580349f5f03b47d74fcf80ee0b4c78a8faf1f6e3f640184077870a01da7e5cfcb1f9d3efe206837106de3efa7ecc40b0c853f463a98fd09faf0d9c1964fd581d63eda786cb5b1e193f4e0d18a4c9fa3271c3e089a29f9f05a4247825d1f9b002400688489f97123c0b4825d00153f2617582ce9f8b03ac7e24fc786e20eb413b82eb06de306c1674fbf80163efa7e2cfb70e793f0e37f86fd18353eae2df80ed070a01c463086391f56145425d806a9f83114479a4c7f84ee0bb463f4fbf881610340048034999307742f5800b0e0a33227dec00d0012002c42a4ea793f600240058ea69b4b077c6d285149f770d3c0bb4fb982a2031a23bc41f08ee108a7dbc5eb0bd200c2631cc63018e01540da4fb5847609b27d9c48b0f493ec60d482ae9f5f1c143838c1a9f5b06c476c86189f57350425c8514991719246454fa9893e1d7439a4fa7849a09b27d2c4711f4a0e741cc814d061e016c11c8157065d3e96238823f00b634a4125826c9f470c341cc839b04d6053402d4fa186ee1e9a7cfc0bd05590d361a7834d00b53e7661d8ecb029e11bc02d4f999f3215ba7cdc4b116423e662b6812f0892016a7cbc7370d5a21c444c4f95897a12fc4104f9395c62b742a986869f23150c5fd47d986921f627c7c6810a9a0bec3b94f8d8eaa1d644934f8b8f121e1c49c4f898f2a1e4c7c3c5931c2d3e1611b822a9f0719d43b74f818346185a6bbc63d1aee18fa7bfc1a90c313df62e187ac9ef71cec0d2835705613de638387a69eef07740e786889a6f3ddc1ab83591a6d3dde39d82b11ee2135c54e87989eeb25fc7b9c7c112ed3dc639d80c305613dbe19f833d00b521f6338887c9edb0d2c1a4805a9ed71e5c3c9834b153934de39b805b153a34da7b4c34918d13d9e1b382ca9ecb1d1c3a5890a950302d45404ee7933e15e44c8404980923b9a256c04909593b660248ed8868b01241a24ed380923b4a76dc0491db5000e02480029c9b01247264a558092295270bc0491c2d2a760248a9c9bb701246ed4a0f8092283a6aec0491ab92b960248ae4954b01245524c6f809231ba6e7c0491b9d1606024858095ff012457f4da580923692615c049185535460248d509ab701246ad46d780921b5a005c049001500260248008801b01240064d4180923502634c04918d12bbe0248aee960701245814b1780922c5a544c049151128560248a1487f301241fc403b809200ea01ec0490079290e0248a4280b7012402d4a0d809228324f9c04913e5285e0248a169c6b0cc419581611c693d8e20186409ec301241528009001a002c01a86409ebf01242c6858900b53d7639d84b3096a0abc0d080309eb703040a5814d1cea1cec2724b918baa2e427acc5e30bca21327abc0491c2e1e5412182b09bdb01240068dec986b01242dc85bb18693d560248f550b7e16f40044f55809216fc2de800b1a8221327a9c7a716920b4a7a8c04918d21b6a7a7c46f08e213a27a6c049035e391c30b846f1db13d2e49181c513313d263b18bce9e8f12ec077434380920d0a7a2c24504860aca7a1c0bd060233fa218c0490cea10d4218855300753d0602489f30d4d3cfe28685150a9203ba79ec04906960d2418d805b142a11242b84def809200346f74b5b80920b3c31f8b5b0c793cee24484b70aea281c2b68f39828e33b2799cf331e6f1eec3de899c9e67267c3df89c29e5702340774bc38c9a174c3a78bc29e431ce431f8d031b5b096c0f04d458506003c53282f1011a3362626c521076d1cb62c48572862701247628a630d8e1e444f986cf028e054418982791e420cc4158822505fe06d2189c04906263b147948a631e561b1c49e89f302a21e44357872b0e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc1574f659eca42e2698cd3111fd42f649882db122d42ee37787a0a17326b43a78914a16f16cc00680091a4d42d621390b38752103a836c68d02460ef4322900502c241b42dc8375001a00245bf8843102a1ae43a38d18a14b063c67e8c2d214a42c43a385f6a163254c4d389a51d6a25e2852c9bb172226a2836c68d200a058483084b10ada11841d5906c8d1b1e4c3468123214a41aa027c677009d42be0048014a15b14b44bb50ab906221267528848a1530c9439e50a78f5e37b2852d021164641941de8645213a00340048b7f1086205435c8d1aa06b0714501468d8d1a2c8c09190890ae604dc192908b00d91a3609190350f261a32851c7b71339428613b8af4a13f271c4d187c113951a36591906513ee19148358b23213a0ef4672868ca13b16e42b6902f897a12fc037468da05e15cc2b8800d00120eb45bf87370f46210c40a86430d193396006800919ca0f9a0c9c9af12e627044af89cd138e17540c9509b9d1e1e6281ac793206942663a687431355425e84b87850f02250284bc9490f122702848c7532122272a81acb23024642242b9856d206a41aa84ac9c5212723e44048914a0c3023c83050918eba2602845c3af0e7940d66968071206a422432283830b6a404c33a908a9a5b34b44a38789137d422e810908b128e26fc4b889b7125e260c847c275211b127c62f508b985a0ef467e8bc721160ebc036508ba03a1cf413785f712f22da44b35089897a12fc036507f92e6257c4dc885d130941ae81c89cd138a1ee44d0503587ca0fa40088ce493ef109c1d483e4824727dc091906b210240d283ed06f12621d8c4dc49f7824641ac840800b049e095412e907d0bca183c353907f184a40144fb814502821e64809876b0741421e4d988f51256235c19b897ea107420c39f874b12254216281840ea10727243a28914a10305a40b08b2085830b043b8507f8962003c2729061200941e667e9079135941f683e85ef20e541f6038906b0962004c00790050272418402b906da0b60f8a835c123002641ac83685e50c1e41ec83e800b026a05a42b88c25089208941f086a70ce21c4283ec28504b208840c6507b86fe0e04005506da0d6048c591906d02d240d283cc9bf0d62271283bce9111b141d639b8799063615ca836c571026a40d61b4800a9be340d46f8506b824641ac836867b205141ce12e82550d4d41c639f874912dd41b6091801307ce2c8c8328057001e04e42b8906d0ae612dc2e44df19be22732837c75b0ebe249a836c3750015408681089ad0e9a25c2835c01307ca0f842f2860f00ae11844fbc9f720cb05a40b0857093ef003c00583ad027209542b9873b031910be1c283830015048e217812313ee10b403984b1001e3a0c2729061828604e24fbc42f13ee048c8329060a0d3412c488506793a6256c4c08521133d4196258807300ea0e1c831c5e505021cf2830c073085e048c009800f07c6015c09c8e82a0bf242482ec7b3122d27de09184b113ed416e21684e4a0b309cc56a504b921a24144878eb512013dde3218441830a1cf2091c013209617943078f770882388481440c98242048c0a480c8a09b1d4c8268980a0af25b424f897ea0a725ac2eb89689e973d2c476504f896e14327bbd04b0c1e1794217807500e6004c007904f070e414c7bb8e2100ae04e42b885b3091e1a943c9867b205740e481f4f77885e412c0398075209e0e1c30785e52056123c3528f7707b6404c5448798a0ab0d34828c2eb05553dde140801307c23ddc828502b80e6003c2b88139028a40aa829c2810c1e179403a8013198219c40ee83e120a3063402c822aa09f412c30785e5085e01cc009800f205e04e402b81450f323884809504d8ea61d844da504b885e01d40398013001e0f9c59183e500ae10b409c902f070e29e4814502f8b7215c263bd02f18ee2612823c36d1719405639f8741135937c63bc8781137d319e1808e7497231d1c5c84b8d98ce2e344e487b71341319e4d189cb0f7a27325c6c7af0f66267a3efc2b10fbe031a217c28518ce12c451882852052319c2588a331d060c6c3cc812f064e0db400790150b66121c2638df1085a10bc1ec84e5171a016a6f8c6451be240fe4ae9047138937c668289c7136626ec4d4897f207e31dc6f85015850a40a463384b11d060c6c09783270026003c2b68441090a0f8c02d8f91085a10bc2728b8d971a4052824c9ad136e23e45e18914a08b27344c185a71341409e8138978a08323ec4d789b91662245a81dc9c712fe169c4ce501580e6091c1c7839306ce334c77780c498cf40a41b680132076179433d860f07c2405402b84610b66131c025849d0f26168433d867d007e19bc007904118ce145c821904512ba411e4c189bf1d6a26da822c67b0cde3414821c97f136640fc6035041a07225744c189b71da2236a81fc9b307e6256281dd02906da004c1de864516460f942638675185a40e43c9903a98ef1d6c63b4c2d985a269c2eb89a4a07b40e481dc9c5137e26b44b886b1201140e668289c70f662672682c7b1206d319e6338d0519a60c3c0648120a06f1efc4d150358ef21dec4e05033925e40c674888daa05f1d8463b5015a05e183c2f2836d050a004c1f0901508c2131c2b8859b064e18c40c6502f8bca0a1464a502d9302169c4cf502b8f32404a814c7932025) (ReplayFast.packedGroup 6 0x3d7c640858b077a1914835858b02d21e8c2dc80cb00122dfc2e88c0a999b11b45878ef9002629d4006442b824640f42c5842b20d5320610e800b0bde3332215c1230636388c81e83cf1ebe162c215846d1c760ef4322837706ea320433a906d0e02002c82c4c8199021c0480a4c81990236ac5bf80091c5941d62c59012a0db32046d5905996fe00244408015102a174c446503d96462c3c00884bd0fc940565bf80092199388e2368e2307d121261a682ac86372124091831b1f97162c8354e23896238bc1f180110fc9333e2c58b8c870f01d41c3484982460c6c2c583bd0c8a21240b487a30b6a16e485a83ad177a0dd4006800916fe002c605c815111a00525dec5d10c8630b2424c31b0962048c424801115030eac3f24849863612c434681230b16163423683e30696212480986750f4a12242ba8bc70271284e4d08523130527c680a89ab0e8e2722424c68d184a00243f2c3190ae91a360398161184a15d21a5c25d0f490c6e57f831a858b0b146ce8b1e86370ef4091846d16462c3c1f4831b0c8a0d2c33a8c2d20790d2e5c6831b80220c6425e857502d216e41ba800c8633051c0b081388247048c34687e50636180c839831913e20f5c258908114260d2c86e806f171a19bc38888490d4d284e258834b0f46284c353434b89622c841928ad6863337ec1a4834b0632016c23086aa93e30c6c60589f10cf62e324f8c9f10fca1a3418d860320e6302c8648ccf091e2ef45c649f198161a3418d86030c1e1f9478489f1089238845c6484986462b5a3bcc34305610c6e3f2905909621de43cc834906960c6c711805a8ef3302c82c90810fca212454090dd0d1a048c3bc83cf21551de684085a109620d747178ccf0ae61b842478fcb064e2dfc3bc86ab0bce22043ad87a098170db43f24a819092416484084b10fca1a34091807504ba0dfc1bc8c0b199e38bc2168427150213947958a690b91410682089c69093416484087e50d1a048c78487db164201b440a806f06361e645bf884902461a343f287db1e1201b4037908116420c6c3cc8b7f0c8a3c24036908100de00cc01a8df71102174c3a383bd1df6005282cc7e50d1a048c59190651dee27c46058ccf0f463f2c247800d20b241d435583190f3141661f2806f1062429c797c6750e21333e35286a90e6e0c9c2b94c0b84ba277c03649f18ada15c439b83270d551f963c989f11e5e0f5c09183dd21021a343019073077a183c1ef87e514ea002441890391e5e420434689f10c0641cc09183bd0c1e0f5c1ee83df0fca29d4004883f006a0eb432285b51bee21544fd888107e6148460580148fcb12c4839835d0c8a2c842b68ccf024e418409c844f0fca13940a285170f3220c43bf906d070e295482c8df4a0db333c41f8031006600d42b6844f140e37dc42a8881002a0fcc60589fa9e5f1a344f8860320e6048c797816914ea00340048ce50cf60054836879316fd41b60b480090f7637b282dc4b7216d3cbe34689f10c0641cc0918f0919ca19ec7978ccf0f263a92667c4bf199e0022797c16100d612fc2b74ea5906238b642687bb002933968648ea507c127c63c9906d02461a3467290810962431c4f8801100123a0c247906120b638b24f8d06d02461a34672908113e212c4797842d079e42dc6884f2f9c5e15cc09c805700aa300479a49f1a0da048c3468ce5210212c44f88b7f02461a34672908120da12c44f8800d0012205479890c70f4638b42168f2f109a1a043b887ef05aa297c1818df49e5f00348654e2d9c5a3cbc1f150c7896215b42b78e2f20c2416a836c1230d1a339484084b100ea097410c89df1c5a01b4216842709ca41840468b2114d20dd42e450478e8a1d044854ce59646419410c8ce5205e15b453a848f1df23cbe02c8f2e99cb2c8c672800d0ae60f9c39b8ea580b23cd210cc25d04323cba346c7930d1a3a943019047096242a4802504782461a343078ea5218e41b432290470cde19f433d90c921c641aa872d07d108e210c00a87ef206a2082871cef706fa427475e800d110237bc421801521c31d8c81a5047a08e3a9286fc7db218215b2863c07504aa093c8448c251dee15cc036831b025e0f5486350dd8012121c77bc4bf1ded3a963c98ea497930d3413e8bc894ab09dc1758a55055540de4e69037138d436e4a489c112e6245c4dc8985126209cc84650d9a1b225c43a88914a1b31d2c3a48902a11f241447f88fd121e240c847890ca1af1454286854b1111435615990610ae53a96752906aa1a71c3c20e4ddd9bba245a867c427209d432623083ab07c13a963468123219212c41ee83df200a41b4830837506e61a34307860302463a9439e85b90f46026c20e8289069a0acc80783030d1143261ba837320da180c86790c8a1a30d3415850cf9a5a127425e84bf205e3b2441888430fca214413a8749219a19bc62f8880a19b37b4865c7bd13f5432683683bd1d4a16e42da800d00122dfc4fd8fbd10a23c4e28c85831e25431e123805aa18b1d0c39f8970a11725ac4b0894b12d23ad44b6506d80e630948324ea58e7a15bc2b6809b21811a36091868d096242048369005026e0c6c1928799218215b41b4836d1d4a422c6884ea58b663f340068ea516fd430e497895d136e23e4735c1c51cd5430661283ab00dd41b63c9906d20d542fe7ec8510a173)) (q (ReplayFast.packedGroup 6 0x44b421684270d02333c3b88d6905aa0c0c17b9135136e23e44c18915125e0cdc46d51359a6244d44d288f114be243289ad13511ea25fc488892b066e235a89ac7bf132e23b448486c1173d44ce47a913194be2442896c4b11c5e0f8c85b80570e5a16ec2dc8d1d0dde2e645e34d31927a34c449f8ab7128544ae13b82f121721cf40c08cd89903441467284b1012e180c307867d0cf60f7c39e8d690f521e9c2dd85b50b7244ac6408a79225a3d7c2b09131207e404684387bf13321efc4a889771d6a266a640cc810ed640446148c990ae5421e8438910a263440410e8009051144be4ab903511c944b625884e521d2024440382890e06002a895cab106060d3426f82b2a0231dac3d487a7100e16ec2dc8703224e0024005828899cb025c8828ce507ce0f9402b8059085a1a0455887a90f4e40442dd8b9b07320e741878176a15b2cc44814ce5a20a025c301860f0cf6388458a90c900ae30a439e87a90f4e16ec2dc908919ca1c326c0cd81129a42b44b05111a222260a894c2b105560c240634c298e7615cc7048c28a20b33348824bc99792434413d884ca19b0bd469c8af6992f333c64b848d082130364db8983138a2684606895c9fe73fcc39e452ba19a3924295894ca24f0a9460d82d0a24b122c2085117897e445a04ac09500612a2e25b8a8aa247251c49d8583126937360b38dcca05b40b44e5512182be14526e6c15f0ae120766e6897284cf113c40e424784ce091a40cc03100662062176c27705da0aaa88fcb4905a130962b785730b72309288ec97b1442234a88dc97d2233288446a51178e760b4c1529113006532660a28c989cd30fcc734511592360edc49351138e76076416950c59336280c4cc50898e7634d48444e53829e394a838d071218a2722888c9770b062582672d0c919ca44040054807984a43cc403510f84ea24b2886c41d11523382885c74f052544260468030a20f1d044b351059816404a881c2ff055d440635282570d550b9e16d82e711853bee2e98efaa1ff01c438850fd8e0e075432150fb83560aaa87cc7b1125543de1348398a1eb09ec51941238246401486784e4a1e7122461250f18246401427285bb20c143be4d5874f122543b61ce83990602393a875c511011a349a10ec5ef043a1aaa78ccf191d7943a62b690cf0ae5439e4c189b71a770edc4ae4c41988234ea872c2cd059600c40ec8c1aa1c70d8c48e4e25a00a3894867c16320c143364658527118d432e4cf88d90a6225ba66dc94706c624ba002c12519b6001285bce2f07c611b42b650a983362452605c7930fcb162c58746ef801204e218dc1570739048e2b690c700e63092065c0cb0dd21b944d840cb93661bbc4dd4097812e032c60584bd0d1a0ebc1d581230fca162c18d906aa09f0c0c15647e5812e032c60584bd0d1a0ebc1d5812308da0c6c3f280551966167a3f2ca1520d5032e0658097024611b4854904f0c06183c3378e211ebe0db43f250a9824611b406580970c8a413c301860f0cde19f471084b106da27fc39e8287050a4392827c12308da025c1f3858b06da41aa18dc4bd209e0c6a065c097019642a4605c3af075612f4355907313be0c9c2ba8169181542a657f90a8a16b3b1c50a50a9812e032c25e868d075e0eac85484bd063542a65c6904f86fe16e40064fcb924a0b6c4854e67843e1aaa18dd0a90ae9032e091831b0b16032c5c6468d82d21a326ddcdbb12f136ae301873c999f16d4827477984f21de218dc12301960c6a3f2d073043e1a9c355844f0e210c6e6678b0e845b059460d40cb86da025e091846d0196180c307822d20e6025c18d87e51f96388218dc013063629d40b4800c9903136c73347e59b56025e11680cb0c0641cc307812308da42d418d80971c4212c42c684db1ebe1cf41b98ab106ee32043f250b58ac21e8c352501585560acc13e80c6812f048c116831b20ea025a3f2c28918522a7c004431b897a1f9204bc097139e08b4065860320e6048c2bb83bd202a12fc2b286a50e020ddc005831aa02b41cc23683771606167c0a38575089e4052853c7bd16fd0c6e7de8ded06362142845c73d0b8a09f40354097845a032c3019073024612dc39e87e52116136c7af850f02ca025c64080308fcb004422887e4a1172c5473390ce845b032c1169081960641aa836c8fb122e0e9c46e502b8f8a23726d5c0cb199f2c0c5c64b8f938627d63dc899e845b032c11683d707a20ea4009801113ea05a4091855f0c1e180c2368577077a16d43d185b90e7a3f841d682890c86000c2cf815102a60acc80983092116407c81f8749171e0e3e4bb82c58f7e25fa116c9f50246157c06586031b560f7426d858b045a0e3c337902b02d216cc39e8411058a14421c7c22d0246333c6d5422d824636ac7af858b09b6032c4fa81690c1e16e4809877106ea0e241c7800b045941662d9800a950309ec13e8d2693eb048c4fa8011097a2a0282ac2b105560bbc063503d818e0c041554ef982a2054c15849f5824636ac4fa8fca870f01cc1c34e2d85da42e24fac1231b56163406584b10c061a3439e8c290aea27d46124e23869a403a6d5c0cb0c1e180c091846d1c4233365819012885709dc82a431b8e862e3a10cc27518bd032e091831b085605a42b082190196277c605c48f0019032e18d81230856158410c8169199a) (q (ReplayFast.packedGroup 6 0x1a1c1e7833721aa3dbc119839ca1e308dc35550dd938a1d1c4d450d59ede0cba852c6b11495428e473896b12ce202448148219cee24322afc95713622eac4b5424782823d7c04b90550ac6157c3378dab07ae0cdc123828710b2005442a90dd1041426661f89030e9a242a82acaff202540a62dc85bb1ef200327cac26b101b2a241ce880d07311ed63da90a294770d2451d4efb84ee41521a1d099220e25ba123c28504360cca0a0c343002212f41d583af048e05042b6456b9f2a2452123c7990ae6382439e831f1d1d05061a183ab075e099c2b584bd0022025c123906b184a16e42dd8d1d1d1e003402a81411df640a4340909b873a41265cd87a6a053309468e80570b6a16ec2dc83bd0c8a0fa487885170aa21dac01e87a71ef22d241288687181a42941034efb8b7612f461280111a3a015c1d580130c1e36ac81482f71df540a61448303069a43527f1c30305553c962d985b700193046247870e848f0d0c1d583af04ce15ac25e8097077a19142b98e09025e41ac2dc85b5001a3c947978f7920f23d946168c11048e1a046c08c0d0bee3e664cb87bf13513e564b888f9135a0d9446d42479e4a004c0db8687079a091a608c3cf07a635a43438f6f02ae3042797c27906760c0c125c32b04960e62792c60f07aa091e7b7824700b53bee64c8d1c9d93394c792456b86860eac25e80110ad6404c2b98e09213537364a5853912c93046134839c972328844674b45923a2d14464456ba0260d0c1d783ab097a15cc2b58798848f085c1234b2f83362e42591c53312a115ae18f873c87cb07845ff4267897a3824133910100190d0e04b879306861ea48354343866e40a43c98b230686025c1de85a10ad6368477b8e09165e16e42da87a7169230441428a33001636ac110832b0e7a3dbc0c083e5085a1a041ec877114f20c3c8248c2f0f7e242447689991662265a617c99d143b25fc4b6892b1d12235a1f2ca1d07c930464188e8d10b12cbe3c9906a943b1a1c6b48269061a3f8a2c3c92912fa3a4446a456b812e0cdc764856b20520d0c1de86450b0e30442da8dcd10b2208442a8015107620c486e874b1df620522c3c097066e3b247ca8a1d012e0cdc76490291646121c6178e2f0cea161c39e4a1d812e0cdc76490291646180c33782670b0e2b5a2b5d02916460cdc04b8c9f0f3215ac3ed856d1f3201b4037821f0fe61ea43888f2f0cde38ba2b5c097066e327c8148b23068615ac60885b51b9a21644108855002a20ec41890dd227615cc5978739143a0caa89ec3290d5544ee40a8e2f0d022cc43f750dd877a191433d8c0f107d15ae04b8337193e15ac7cacef721552cbe59786aa8ad715ac196828721553b26263856b08c130be39c856b185d327e1428c9e8b0f0a1c18e806d0b0d118614284609b9b16ec143813707224372651c1350665325e143873c9823025c6da4bff8916123c3214b23866e0d0c1de84b1097e40a464b8bff07ca2c8c3408c11098e328a608c7931821346e138892b10122382651c83b102a3e545e187ee982341ac81484b117fe0f9434083e700b2325c1a18097077a1e4c0dd84b1097e12dc39d87371a3630425ffc4b12052325c25f84b70e761cdc19b80970c8a19f433d90c91946131c3528033107e00c47ca88550fde1b8416983f30ec22ffc7644ca38f2640a42588c970cf6025c3228ca31b9a41aa872c931215309c462f4dcd8c1e1cec39b8d1b8f521e9c2dc8d350e19328e25f84b7107e3e5442a80151d36210a64bc66f0cea0f92605d0a911f12dee036806f00d6434a4fbc9c50dca27323bcd115123d1186112833286870cdc04b827908c227dc23684e11ebe0d0c651877893ef1184258833704f2025c3228c0b13ee2dec21684df0a861dac71783e3216e0abc39e8ef71c1201640c081b5107e01b440a806f10aa344433b88810ec21e9c1f986e10bfd2dee19b8461096227dc5658279077a191427280bb16f61cf451980150bce205441886c10e8e346a5bdc4610962139405d8eed066e302c4fb8279012e439471783e3216e1cb45bd8dcd192e34426e6c5b3082237344448510992f302c19b84610962300c0c08cd296f7168425884e501763bb413c8c970b721cf46e68b7b107e2164410883710aa211c89cc53b07e6299a5bdcacb0c8a131c81f907921621d1c5bd50b1a16226a2872c0c313ee09e41ec834300b60cac39e821b043e17c24fbc2791b551f7e13c833b18cd118619b8279012e11842368b0f0686183c5ee8ef9026e1f7a230c337012e11844fb842d07ca3bdc1f080570c1e1f7a4fbc337012e118477b8acb077a43941f389f700ae302c89c90ab199e304289cc33b04f20cac0be912898234084428883110b2304442a50e5866e183c6698c0a969f26dc4c18b4f12b9373655182f11b9a439266ac91d0e9224ba640c3f319a91f7e13c833b0fbd302e19b8acb2025118613c846116460d0c307832b17ba1de409b8709043e086c86043379902302c19b513791c2249447e8809125144d66e680f09a2b01d468a512d896243a4272510583be0b2a672d1091dc5320619b9003066e441433d8b150f25109e46f8a3d11f90cde8359105012e109c19b866f0cea38bc1f183e500ae11b42588c290e7a18a43d34427a20a16043c9879508da2c3c50a82410c06388219bc097220a0ef43228ce51902) (ReplayFast.packedGroup 6 0x23d451e892aa3c3259474ac7bf12d937be0108def0d0241ac74a8f98a37b00248de4e958f521e941ba83770e020024005800d1d2a20fc4308850a3af250c3df893a9bdf3e642e9906b2306407432287a90f4a0dd41bb86e10e02002475e8a3d1bdd460e57b906aa26b1e7483550e38f0a1cd2002c0c1061215440024fed8a86187a52dcc410e6929661e38a5914b6132a7b9d183055539a60bd80329b9323b44bb8e691245187e25b861f0a1d295617885c504ee44ac39e8ee30bda442209ccd6b14aa16242b89135027205845514b41933226e43d989b694171ecc4a847eb92ca1f3e3d989728d0b00440774683a1c624d230fc50d112a1f52010c02105c3371c809421586ee002c004800d1b91022e13a85d3093e17dc1e483c30c3e188465083f7039628bc04589e28043404c0cf802116061a120cfc4b10b1631ba010d013171e19142ae86830cfe3ce46168343199e41340cf882b10de22cc4a289b5137a25bc4c089ab1386267c3c4849f0d622bdc4968bcf0bee0fdc1fa83c91406282c0e58a2f004213d43f585a90f9d067e79c82e11fda2bdc7c6819f1ee60852170c9430f8224ea0cfc2e10f12067a170c9bb0f82266a0cfcc2d0aba08543e0899b132e1ac40cf421593522d0464582e11222235c8eb8ac8833f26744cd899712ca1b8c2fb8bcf07920fdc52b8a0314161a446458021042a067a341d01316061a0a79cc7a51e721ea28ccc6d1233146ae7e091aaa3bf0b5c4894f399e762e1a3eac56d1e7215d22b2c8d901ae457a0cfc7eb0faa067a10eca150aca1b3c10e51dd86ea0ddc6f651dba09a2da44c041a78da6069c30c51d989121152513c97d144e2352716c1af1c59450625f84bd205e45028ebc039232d47564bd86e312fd474e6398798a3a301cc008844b027215d28b6d16d22ed1176491891d11fa1f14461445b88b611728e7c2ef01e145a62468489077601ba7e0c07300e21c3279dc48d1e753c267848cf508a23c248b48fc09417175c5054e958012002c74a8814a39b0bfc0d082b290930bfc42451cb86ea0ddc5bf51c984d60e5a8e3c05708e22e0a8e2c97113062e5c48a514f870201ac25f914ea387118c2ba51c192d241545a243158efe0c52830cb21003e05848304ffd889e3ff28dfca4b11ed45e64539179111d46f6005800d102946ee8dd895284cb158c13251bb934a259c5d58978a37325a44b08d89129546de1c187a6999f145c4e78ccf096e16d466b850ea36b16d40b281610aea458c8a551b386160e7a8d8c37f0dae01b2863d0c7235f12c42b7906109d1099e2f6845104cd336e02a8cdaa35b16d43d251ab86ee16ec3d546f9897a1be28d4c0e300612e3e84f87b5171d469e2c584b10f2e1e4c1a38e1708de11948d2d0e9003d06562e98194a34727cc2c891a1942e1e5a0caca57032a17da29bc53d0a6e25928cfca1504d60e628cec13700dd466e16d892aa333163c3c9519785fe0d442c78a15035609ac8bf842b055609ec0f3919584b20e6280ac2ff06a2162c50a859103564052794cf291d893ff64388f9a950315243ac8ffd079e2a028c9c7b113393ff63ac918d1ffa319a8c8c14902960ab265dccbb12d9463e4bf87b1130546362a78eeca317292c47d5189850a0cc26d3c1691b4d461e3578a4a970715b45c18570a30b127c48e5183831e29628c0c00d13f545fe17f81ab040d45f65998c96a2f724ec1398908906b0a0441a5179810201ec44b83f3084145de25884e2a2eb01bc22a4a5b831e296a7e0c0130bda3f0242cc8510b0621628b9ce170f2d1b5e2f782850dad45c62638c9f08923dba8a7c287229d3e6e7af8f9aa2df336c02d4e59801237ba57cce170f31294e3c28e588df317b452941c383861be478f445d88ba17da312c02d0056189211ac23515f145b600f854f1c053eb602c8faca2d702ec00f4dfba2d606c450a8dfaa2d7090436385e10352385c2248f34a2d315d40a38ddaa2cf03840184ce584ee186415785e30bca339276cc60d0d923b628b2c0bd056517662ec861ea2c71454214850e9c57455c7af8e2aa2c3240c16d891ca2bf0b7415d51518bc2307266dc4b1018645425a1c0a31685288e4978cdb14450c5619c8273062945763058096a2b70cf411c832aa2b342a44964fd784fe3f5a8abcf5f164145564ae83f31305454e192844b0ae93c061438f00a2a33d7c274514f826e1f6c730832d0aea3d7c0a984630b3d45360de8a02a28f21b48a381b29fff0c047ff4ded801237b2293c00b001a00247de8527107d3b5e13f8ed6a297225428a4ce3801a306c67147e389c613a4060855884cb39847af406380c61f8c1324dcd8896003267ac05919e92c8e6e6852f16452f765ee833104aa08a28a4c2d704e201e28a3c241065d451625e800d026a15d28a1c8e912f625f448f81c518ad4506036870ca27f1d4c4da87631259441e4b28493129542364b2899b211a248a82ac8e7038a24720a0cc570c4e0fcc4ab40978282025c3d48336848f06ac1574141828211b482a8247012e0cdc89f83e90d02441a89fc337012e050482a846d048e19f4883caff220d44ee4bb8909166a233a883c59f00aa05340a9909a866f2bfc8354247a0aa050423680970b160cdc12385b520d50cde337867507c640a4835424782823d7c2c684db20aa158c23680970ee2091c6b4830d1a72)))) (q (q (ReplayFast.packedGroup 6 0x90402d413982721f3c16a830d05ee0c3c2b589a1132e24ec4848a5f11d915ae620856a818f023c0a180c69bd709bc3998a110559288e51188f8947b26bc47d88dd147a24c2587c997134623b44cd8deb12451f3e010876e8ad715ac3e78b0f174f1ecc4a44b0f8f662c3c82f89af174e23ea61fc965172b47e44844b0f8672417a3e7c7cf12e1187e18785550ed904e65358021804204e42c0861f160604e256cc93715b224ca30fc021161e187c3408fad1b0244bc09c87a90f4a1b843228af715fe0c346e38377203a1abc3b88c2d170e15542449015238e15dc50a879123a209ac1218319074215d408d849d040e06f47398c3f0c4225a44d28b9512a939ce48689031ce6242a5f0cbe1136547e64bb8b97119d06060c08910a3eb23fc4048940a3a32f1c8324b0f8d0e187c09c80210f521e9457f8b171b6e371c1bb8b870912120c80a8a150f2208fc8f9876b061e00ec2198b0f097a47428f9c7710742154c0bb5065802212fc8ec8574a02b1ea43c98c7320c9387e2c78a151c2e090c3ca461f82722c0c30f4de181d63b8a44ac94b0ea2240230fcde10272008480a8e1f0d02225430f876b0a9600f450a858f15fe2a241358243233e081c8f6c3a1070e056c1d64ead95fe371c7565183922e23ec1b288dca02b37848978c41027200843228e1f0d02458c80a8c4122c647d48f851639286271c4d9896d13521e142e9874d2305387e897813923da458a6f0c02123e604e470f84b71bc231bc8fbca150b22163c17d8a8904d6467c1d0837102ed387e70f91f1004247cc3408e1f202a04e432291f58ba631dc6e3860523ea261456c895ea3eb1ee44a88e9712ed47ce70f912f027247b68f691f1935e47be3dc8996a3db371c8da87b9122e47ae47d8809138146d647689091012266a8cbccc312e5387e897802122c61a044b689a9122226cc2e9874d1286271c3c2827312b2008415a81390aba460c27684b71c3e02bc63785771765460e4e38fa912fd458e8b189b2a2d7151c53c5163a25e04e44d4891111ea292c3578afea2870fcc2d38c06a25f04e40108117225d40564dc8add8f72266208bc30715fe2b2480a9197142a2b7408b8f44a0cb41945c1512f804204e485bcaff060636dc1a88ac9142a3e4c1218f45216e0aaa87fc67d05e20ee460e50b78122031a09cc139206b26dc7f6c9b319031efc4cc4be591ca47b44744bdba03a450a4fdc8e115e622fa0a0c2d705c6230a09cc021027219ec8358fad0c8a460c80e8141138a25744c183f31ae22f6a0a0c021027219ec8358fad230645740a091eb0f7e1ea43d28b1706ea0ddc38086f913f52dde0e28c80827300845f28139149e3e4466b906a827300843228b770d0241ac09c89c511f2260c3b08af7125e35c481a89be9b1340742134b77827225744c18761135a19146c48b7720d504e67f6802117ca41ac09c9183216e435e3df8976a16f1efc3d48d69124624241ae90ab95e6233a7f6c02117ca41ac09c897f12222bdc4958d690f52235c1ae8af29f5b12dc8da4f099496239a44ac4b70ade15b444a90d697c325b45f089a89caf09640f34def938a1ba44e64ce580e643fa66dc4710dbd29764b688f5135224ac46b8911147b066c0578a5c9417245c3eac973130a091e5cb88dc830325fc4b68b9711ad04e651e813922ba41ac66d8021060628f47af8139004206c42c48246827328f401087d50d020c1c09c81811416336e83087a8941728f43ea8021060e16247af81ab048f1dc41a684dd056506062588246827300843ea83070d0204e451e864520fa060454a8c2d207e336c0658a0b15b2463a66dc9c712be26143028ad883030084183868109620604123ce2f216e025c2b683d30dbe13847a2418180421a047f683070962336c672818122d609f405d82471ebd339637c91d108291f5651e80210d0e1534558460581961b8c4e041818b8a42aa09cca3d00420bc40c0915d0cfa0ee4258827705e23eb47af84e30aa245ac7658cdb00b618140d4861908ca04e2302c27705e23b8c78480f0877318143008ce4830309dc01082f1147a12c483591630e7a37bc36a8b33012e336c1dc85f1030e06045328e5721720e1406080f0877309dc39e91d107723f843ea8aa29bdf1ea43d28ba50e0237ba784c27700e20dc40f18e56947b00845f2867b20d628f46b88f39207d28f68358be523063c2479c8141804219ec322867d203a1e943708a3d071e050480c81c5225e47b675a88f2a3d325ac8f4894a9e132f942f0918320d6008433d91ed096e187c784873d0a963fec8458b1f140d47b6835802117ca19ec8ae91eb0f4a1c0c38084150df21efc3d4837713f547ae58b87a90f4a1be41bb83750e0242be00590aea3d33ad44b04a3d9376175c51e4b5196a23b8a026c27b00992f965f2906b22c712dc01091630d0246d63d48f390f4a46d45d1825d19c5458e25b80210d0e151c8b191e799ae14328f2d10919b1478e1e3895ea3af36344954def870a2d2460d8a6497cb40845f2894712e2260c24f8def20d634b44df8af7043224ba606c9a1130614644ae83c7181937be5f2906b1ae31ea43d2870123952f968eb8f990042478c340906b1bde41e45f28af70f4a407437087bf12a235c44bb51e3a0d637bc6968645185a408457b87a5203a1b8451e87bf12ee248c13a908c947b) (q (ReplayFast.packedGroup 6 0x3c2408d893712763cc4586830f0ee2154c5c489329a7724ec594c7bf128d2c3614588c5161a42146db8176961b448c5cb411b8b7216ec78487510b420e9c07c830f023625fc7de83750f4e09443818399066a34ec5818aff0ee236c458686af0aa62ca44a64d3b92fa1e244bf875113064444359878e82370c3c3a8849f1a762c0c3b787710aa61a1c08d91b52301046e18787710aa6145c3b7864515fe1abc581828b06ea421413487a702362d241038c07031e0fcc52b8952a36b2e248d84d3b861e0a2c69d899d134246041ba87a70e0621744a88c7510ea46d47cc4d3b893e0c3c28c8a2f0ee2154c69d43a78b7616e42d0828b074e371c6db8d39210a1c343d3837323963ef2842caff1b8e2c0c1ba87a704a20e7c1ce830d15120d4c25681bb08ca42148fdc573178e3a3a8e5ceb71d223af21d3d01f074e46e64bb8c83858a260a1d3c751093e0e9c5bf91cb0f4e2d2438189bf169624bc6d482f719050e9e24f8273067236a406691b9119e460451083a712460e9447651b98b062e5c6924f0992da467c1ba87a70dc209448f68b0315fe36dc4b386af0c8e3c240bb830f0ee2154c8dc4f09873e0c3478451ed92ca25b43df8970a2ff09cc517917f1399471e46e8a211261470617b8373224d467e004800d233d46c6004800d001620fa8cfc00b10a1460e371896a9dcb1a04772517f8f0a3ea28bbd0970e69444e0088013051139e6235849896d3002c140842f22261cf2517c77f04e61d2c5b441ad84d606b437647c9a3ba1ea2362c3db00b50c6609c89b50632172e2e98ccd13550c6609c89cf133e26044b7849f136a4134459882b13861ee4809909f15ee2c0c6e3892d13a226f42c2847b1cf2280c18c83f5145e12942e584f48b0b1d4405885850991128e3a88d4d033a1f2425180b109910676362819d14ad022e3a6808a824712c40914de1801e37821dcc603077138962c58e24a0b716dc82d4fa587063e92645c74119151e463c88cb29e870d3c7a141c38eb6070a870c65321c13e762568f9c9e2b0a0c78a4d5ba006356a8b6c6fb235a179c6da8abd0f4a16fc1d68643083a0954356907308ca04a215bc7610572037406d82b681171d9404551638eca2da274bc65d1d2d06563a781948247048c2714db3860636ca6f5c7231bd543fe61090fea2bf18748344de18506378288ec58b22d90ee62ef83b89f9f12b48cf406380fe018a125c36904952f7613c8bdc9c4b38948444fa58e0e3f3a7bbc5eb1eed322e3b18c8a8f231e447d24f5780b23d5a7a1c0551e85397e13c8e5e9e5f0da479741c38c9a070a6a6c74d1a99445e25e91169e43004c7904d879ab6361a07ac75301e92a062578a80a1b71c0c8d850a184d645fa302c61d0c093e761228f9c96cb17ac5b24ecf895e3b3a76ec5df1db94036179900ca00f19248034f5188e23d42609c52118251cb6258872c9af31d7c6bc508f8ea629823b4c7530ed1069e2f281a6a113162c8bb50858e6e42227d8c2eb214114ae3b3852a9dc3122c8424ea184f63ec26eac4e11dc12d4e1d58ea0895b091425641c78f921f444f181c70f851bb61858b528c431b1c6ea41c78dda071c31043198ea2270c4da88b310de27444d586b1032904e609c8dc7063140562f086c70c26405430a4dfb8bc21b1c6fd8614a0db26e44e089c71d6a257a82fc75116d13b4e88e89268fcb1f944ce4bd188ca1b625c1c1071dc5288e4b98bd1138d0c660108a7d02720c645818139004231bc3b6876f0f261e5c12284bd096e31cc36c8a3508de11ac5c18073082e0c3c1868ed2863304e458181390632008482f8ae3212e310484c8d9d1446436c3e787b922c52f464d789851372268c5e8895ea0bf04e4010905f16da42da82fc319027200846208a2319c71f3c6638b0f174f1ee45a0c9a91222235c1b288f4961f460c4d74a23942a2bfc11f82430b1e2a24186919f23da08223f2c96d12fe235c495903b1d111f3e5878998863304e46e3813900421db4671876f0f521e945c38fc116062bfc186830f162e0e242418489238e00ec2aa8797086a474418c87e5097a15d209cc7cf05ee04e479c830f061a0c0c16a907d168231045d38a2313992e9e620905f0fd641b419c8ba6a0db417c83687b3119e0e9c4764f3980421db4671c7a51e721ea45d1870319c53b6e76d86590ca223d276dc9590ca623926dccb35035e35c6108820d04d2079a59ac1a91db521660e2915e82730084535802114fa310486c8139136e25c44c1892f093e41ac6b88d2d18be26fa09cd06b027200843d487a50eda1dbc65c8b1706ea0ddc1878555166a1c0442c4b35861e00ec3708c41203a4364696870d211e120c21a83bd166a2f6e4bd897f11d2194c5ed4b35861e0b548e0849f166a36e48fcc8d518be234a8c9c5531af52e9e5d3893aa2970c3c3b74859801a39ec7de800b00123adc42c8b9710a13a7616c8e9ca267354c2aa512f8352293280ad0c91b13440444886aa9a6305340b5401785c6005a09cc02102722bdc3d286e11a62251c4db8971135a35c44e2892f0ba6191c3b7876d181a3ce413a82d506060c3446d8d89181601e2698c7cf05aa0c0c1868d311f3244cc3df86c11332242452588ec9f5b259c4818a5f11cd30364db89c50c8e152c2a98c0c99c712dc2a38ce302c205948a585749ce726848c989a28ad7) (ReplayFast.packedGroup 6 0xcec18180d906da1dbc797839904063ed206cd0e70193070c3b3808b019203641b687a923561e9c2d085b90dc22d2438688bd04a208bc147849f048e26644848997133a26844918e99166225444768c75203e2e42147c96913aa240c4b3896d12e22cc4473424786da1ea42d08247061e30bc3df9032848f41e41b6877107320e7c19f8177181a154c3df8be0845f0db41a08a3f0b1e046e7d1879081b341ac06481c30ece022c57f8341147e36dc50a823f0fee03644cc8997133a287c3e78e97061a3f3c4a883a106d631d40bb40d98ece022c51f8aff142a08fc3fb80c9038603644b489d512ce25b44b5897320aa191c5ac40d98ece022c51f8aff142a08fc3fb85770192070c24f851901b2245c511811b061e40aa08dca3f15fe285411f83411b6e0e641b591f281b3426461687b913761e04488822f0f7224aa064c1c30ece022c6e380d906da1ea419383910b0a2ad42d0877f001a46048cf8c1b0d3a002442e8e89005e46c475b830f0aa6032206cc1c31b8e39cc65d80d90b0614643d989172082288c1868cad048d03660e18cbb1ce631dc84c8767011626dc48a89ad105e273482288b710e627146f78b8912ba0a3c08d8e9111b60c3c06c88f90d0232ec6068772851f0bdc55380cd051d070e0e183030ece022c13c833b055a334c0d88c8721022ac41b6909b02262e62251c30f0aa9070e3b3808b102242041b691ab19721ea43d385b9169222f40e18d58864325a44b68ccd12d5070e58190350ece022c840881123560db43d387a90b722d2445e8b0321b2070c4848321094641720e1c49f0ece022c840881123560db43d387a90b722d2445e901d0b422c0c86c8519107e1efc48889bb038624aa45ec2f7117920fe24f8915137e2eac4ae867b1afa29f446d892f01ae09c458c8c5e906f26644d987b9137120465818767011632a4840836d07222dac2c288110f521dfc8cf800d1d7a00248c085a117123a2441f8d7d106d32a62f0836704fe0bdc1d38e13154e0b2c0188ca922e20cfc6ed477f8722002c83d877e981b30344d64d5992d225b44b5891d199b43844734c07860e323a5d0c05700aa1b6a5cccddf0edd2dae1c88ab507021f344404ab5872220443bf88808d3b0a940068c1b1d7a3b5c34e47cd8b722e823e5ce6104511b0e13f82ca8bb31d841fa85d88b0b16ec1c087a8894709c449141c38bae1dec5d841c19b9e46647b640d98c8e14642d3849f180e0fd41fb819d0d86128c2c28ab5038607043e689e301b21f2a330c27f0cc129265998e128e5742d43c943918e560a1c09b83908eff04d423080710b761cc48a741918d020642398c45122891cae381822321b617b42afc4510d590c9e2dc8811089e1c04524902f213a15d467a8cdb064e1aa21d3c5ed1e1d08be1389162823743e449740dd8efe1e144e6408b874e273c08d8913209a26044a28ccd011624b413b82eb20262b241a88e1f0555022e4da89ab12de267c43788b31056157c5648dc715fe270c4e88a15137a1abc11786e3011616a406e8da88abf26ac2e9834312de2dac4e443a7823635641d3899922fe46d44db43a7823635645cc917f20d6175c2e987310e5e1c7c39581390b7216ec1d38ab1027216e42dd83030ede449c8bb85170b42372433d855f20bb42345fe91808abf2e242af8bfd2361372628b8925132e2e2488c4b999ab245fc09c890d121224542eb890f20ba16e42dd8e7b173237d26accd59121a045c81a4d599ab2045c6e4906aa1cf045c83550b78cf629aa65dccbb12e5421653e89189f772e444914dc9822e04e42d085b90b76372469dcd3b1285045e5818117216d372689383030ede2ac47dd91b9203a145c24f9085191e19ec8738749203a45446e48950a2a3127c3bf8b89123646c413a8c5f06ea2e642af5085893e40848a8877f210a27844915151893e145c8a850858f7e4212893c30306e63c742e59126a2a324bc4d68c0d177544664a98a210aa62342842c49f0a2e24ac42e8a2112b2154c46b4fbb95620c0c8cf896d06ea1e9c381825123d20e7c1cc85531f752dae3bf8b6a9ab324244888d591b671ee448b4d598272241448889031212146424f85a10b7216ec6fa8e77223236dc84281771b66356288cc7bf1229417e88c8928996b0c1c65a4a55a2a229522e5c25b0f4d046e08d89b50b96046c4a2896f04e641344c091fd20be1e246e389bca3fb09cc3a889c90efe476a7eec2f91fb9472e4d786c71381438e340876c863319444f4411b8632046c8bf90e3206946d63df89b2a1c745fc83585b90b76438c8bfcb031b8e30b28bbc97d17fa3ef2871c5d7145e0dd43d387031d1b26fc4dd8cc78f7e266a517c009001a460400588039d1a2dfa1d3d05317fa467a08dc319023625a44bd893f0ea2127c13983a7137231dc87143a78b7216ec44083750f4e2d2412883a7203a0bdc53c82d107320e7c0a58802874f16e42dd888106ea1e9c38189b1136625ec4b4893f074e28bc66389b716062692663c80911e222c463a895482370c6408d8cc722472614888c9770f7225fa663c11b198e3c264a1893b1b631ee44a44cc7998e127c3a8811b18ee09cc6d8875122fd36c66e39176998f046c6634b0d8f7225ca08dc5b90b76046c80e876105ee0dcc53c8fbd0f4e2d2412882cb05a20e7c14181091a15046e2dd85b90b42))) (q (ReplayFast.packedGroup 6 0x16d43d38d0b223d1f3e2778d691dee0c343b885430a9a1f4c00687ce8fa70c341ba87d304d21ea41cf814b1a713bde258873d09de35a4761837500da1ea43d385b504a23b5c20a856114d60a241178be507ae36425f2d087216241e477b8be511e13bde7788a4b22bd3bc64d88809121915862588687114245742b084e909c6394c3b58fe49daf35a41e7854d15623f7a761ce59001a220475e801521c2210a756c37305ee1fa2277c5bb09dd3a7637f8ec29d2f103c51e4e87949a36440d9805907c139b60eb82fb1e1937be49989430cd6238a6efc8ab076228f2631cc6319b1346649a8933127a25041e38d189b7b1bfc3564803809e161402780c906da08bc5f98f79205216e48c0800b0012200a454c0130016103c38388a89a2b0c245554c878bd60a14005907b0e0e321a688c37f1ef12e2e55d800a83330dfc778412f88d21262027c0c9025e013c2f485eb0bce066409a81690945042e2ef8737080a151c1d785110ee6042c01d41998192013c0978b8b0b66066400483691bbd06662f585e903312e2e064804f0bce17ac2f4812f1a2a34448358aff06822e2c7804cf5946a3bda330ce91119d128e038806b050e1f2a10dc4a30edd013e097804f019205a46ef404f8cc204bc064906b1bae28fc1b383690ac6434c608821b0916013c656c48b091e18ea3e5c7cb0665328e4d788b112bd325e4858979124a2bcc4684beb922225b45bdc9a911ae23d400b8958968b328c4b64a5d968a25822cfc9590dca255a2c8cdbd135d159e40488e4851f04dc14787da864b25c44d08519130504be064812f00ea0c9439b85e90bd6179c03781370fb615d4231856719ea167c11481531e01159e09783250e6e03242f585e900de04dc2ba87db08c6179c03a8f6d1e022e2c19b4325a0d60c94142873d147e159c10dc2850b1e28547b6821b06610c966f7812f205e297439e915300dd04be097906a851f470c5f5421d947a0eb4521863c825f37bc064812f0bd217ac1b5836923023f340048e86825f37bc0648a5d051e004c1428a33192a04bc10e83250cea103c1b5910c864b37bc064828f050a28cc097821d0c7a0dac1d6421d84ba1c3a097c2851e7a08741128799066204bc4f9428f94ba0c9425e828f16f50c9652e85910e7a27fc19285751b8e2dec1d88cad04ba09643214a5d897e325a2c8ce63097a1cf470583250b2215d452e83b119c5398e01980350c7d382e2b6856f026a28f41d880348863100c21849e78812279a6f7c0c91bbf41ac6ebca9b0b35373e84a89ac9b9325443dc89589b1b003400581569ab317a42f581569a67242c1388924903725cc4af881b122d338e31f863b04b61c3a666c3ff1e4132b6387804e99532674606c909181a266a651c6e512d532766eb89a294ff25fc4d48a7f12b1321e31e81db0306328c7b04c0d91da20244cb4be78f8a232a52ec9f317cd28f631f8b490c7522ae24484850c7520d631e848d0c7d208e20780330c7d206e4d788fb002e237240cd18b135d1fde09c88da8fdb004c6c847d3861a43da3e7cfbd2362220400a8eb510851e468c2891e8ddf270487289168b6f09c474e41398f62235a08bc6170486184a06cc311196d032606480d90b6a2fcc09c40d9a0d6420406486ef0a8e03643309097027216dc2d084b715fe045c6db8d9d14f2438c35786f91a7241f450a84ad047e0e741ae8791137223ec73189168f23032c3d046ef8cc2032406c81390b6e12dc840906b15fe045c6db8d9d1a721bbc62086f9142a12b411f83a1061a338a37cc79706a62f448fd46ef9b3a36dc2db85b3096e29e453e85050d0e0e948fb8f250dde3ab42b946c3922e39b448a46619b8e41aa2c1c82310ce22ac3e944079036217c45187d282af00d4018851481b341ac06c8157019212dc6e38b030b3636748be836b06d2101c2a38c0d20b2160a203c1570192367406c859b06d612dc5818dc722fa03bc1b48ab5080e0fac28a85b31e4a002c75e8fcd1cb222046c68842880f036455a8dc70fda036408b8b0302ae371c3e780c91b3a426452e87b9147a245a126c2d900f10366064906b061a2bfc1a08a3f1b3a28547e7826b01b1055e1b3840704fe0bdc0648d8f0d8612dc4ff818703c60934129833302ae0e7a2cdc791147d101e06482f7154e03b41b3870b0d8609fc6c784b70cc21fdc41a82a51032112c20385750ada04bc8fb859f08d211b424886f90b35070e07482fd0386363a641c1d3041d012e2f2804a86cb09c41b24c0d9a4e03bc64e4811850a382a330c2fb0fee204417d87f70cc12f865f0894b0a62231a5f0c52d0a7623225e5c439086e119c24c4b998d022b7e1888ade96d719f41838db896b3265c4ce89511162266a58cc2fb0ee92ad676d89b311e219ac4aa4a2385f6323a45ec5751a6615ba3bfc77f135d22264048916907f0bec64946618b6616dc28282a50cc1160e25b850f0b06222407785750ade01cc699482fa14625b21d7c437075e2dca3f6c96912e61fb44b548118b6616dc005905a8fef09fc1bc8bca8eff245c8f589c68e57249449486b11255160e25b850d0a1e0ec44448574837709040dd43e98a8e438a19fc86112bd0c9e23783e8851f468c39541c3875a0b3a064c767011603244bb81c3045e320a123c14b02ed070e064912281b30e841b58e4e81931d9c04580c919a6) (q (ReplayFast.packedGroup 6 0x3a6c4b44a3796b22592088c39d02220e62242c4850ae907661c181d905020b4a147c88316c221fa00fc28f003d0b9e33188f485c319fc7c0402185ce39fc460401f803e0084809900305c1279e13e82ac915319c42ef8116890b12141d888bc833f3f040cf485986163342411d0e113691f6e8c085231f791eb62ef873c86732714488833912850b862c591a70f261e5c17082450db1062e0c5873c8ef726fc2ea89ac8adf0ffc1dd43918bd217ac03642e189620f64232911d0ae5007e00f828f80420b820cfc1610f59007e010801f033e404a146c77b051908be01f811c84432a7402d8799048218520ccc2850016088483d832a803f008400f901282470e0c7ee401fa006008483a81230b76007c0108199200a404c5e38e8f23a634720ccc0212026048c258802321d21e4c3cb824517a1048e010907516ad007e091801f0b6a307a091c01f02460a3c3828707072216d40cc85df09621cf42b6856f21e608bc04d91af1fb244821c8c5df09621cf42da804b050e38ac0ab4133826622f2091c199051e048c00f85b5096215b42b78e2f235e3b340af8d591516143c20580350a8a476402c84b10e7a09ec5f2428fa35a007a091c01f024616d401084b1235a1c141478d5920ea15bc7058135190d06662c588228247008483a801f0b6a12c42b6856f1c5e0664091862f2242431a091c5b50245066625885b50ade15b40cc87db026a37345c58156803f007c37d87a5003e1bec2f385b90b7610741c88451081e37dc1d68db48723179c6de82551b690a262f485eb00d508be009817f23b2119430c401f8042007c8094123a0c21eb200fc19f0b7216ec454822f0bd2007c2dd85b90012048c00a401f8b7208bc2f4840f003e16ec3838641075a1e9a117c01f0b7616e451e821d07f21e9a00fc02120ea00842dc85bb1152007c709421788ca1e62091c021186a16e42dd80978f82460200fc5b90b7622a410b8021012e17a42ef8859024601b477e801e812f1c1c2dc85bb1152085c01084b1012e1cf4144840f045e4432144c4b107ae0a2400f8e07076243a204bc217072200842dc84b10d161b5487e8097081e0ec48d243918e0e16e42dd88a9042e00842588e250e7a0e4487e8e070d160a24416822f8122026c117428980220f5c3f18288872312c477083a9076243a401142178722085a20ec5b90b761072314d0a72301085e01084b11a22066410b85df00961cf414386290b161e943828e2b1d4918a6258873d146e15ba10bcd11042e12c431480971c5e2e0436a46298042279c83a8d110332085c258856d0ade1f6c21e81350c521e9437087051152291442146299c9a1cf42f5862922ea1eb4232901a9c9b0a1441649e79a22066425885e913ce38ae2c2800c9a2300842dd85b911523444709cc35174200247f74cd78bbe0f5c0258cd70e7929168de8a4516fd335e1438e62842f085c0cf882297a705cc5e9475583aa1d5210bc21716af28fc411c0212025085e1b685b90b76321c7af85890ac6099486a8739050e085c5d088228e63293c66b8f90872312c450d86fb0bce20441c8828716ae33845d087309ba702441444d038762340a696c6770edd33e61c18f7898570a045194c258c5a0b3a2b4c56905a52f962588e2a974316e42dd800c96af12c42dc8701089e3ff42ba85ed23392cce2f08f1a95df02d42734ad98e8e25e256ace2f0d52181e71786070d592a7e2a88ea890b3181c04b48559c9a42223e9c4b10b16469c3cb8e4d1d0213a23e7c54d21c508be2588c25003d0086010822f0ac316e455d422f80423afc117844b89de28ba010c22f09de12c422585d10ac201d42dc8bf315ee1ea43d28f3900420d743708701091229ac3b7876d1a5a15d4186854d024e2f6c57790c318821f3c49f8ad512191f3e620915f203a2b5456c45618ac2112c39c822f09de35a4004837517fa1f4c3d487a7166616d45a48251100e374c3e748078cf629ba3e7d03f0f9e29ac80847cfa07e215405d90108ac313bc25885610b722fcc3e74561900e112c11784ef1ad23bdc42c83750fa61ea43d3803b0b6a0944781856100da179454f854d17963b2442a4a9f8d0e2a7a2b0c44b1ad213bc4038ef710b20dd43d485b51e061e9c12887d3045e12c42f18ed70ac22a7e5358be490b3002c42c422f845e30aa42cc00d0be232e47614807889633e42f685ef1aba20c40378bfd09de1f363df9180889713bc258873d0896003c14287cd001616e43e7c7a5091234223e6c4ef08961f34258873d050a16040bf827b0502003c6b483750f521e9c3e985b504a21f3c42a876d0a9a2f9430a86171742201c26d8c288f9f394c06247cd97fa1f34005444b89621cf4277844b01361f3c42c85b91d061e942c4906490b312c4277844b0e7a026c3e782870b0202447098a05002235a400488bd06ea16d43d387d304a221543b6854d17ca364426d900490ab12c442a915d0daa025a42ac4e909ce393c5ab47cf97fa00242dc8a9e889713bc25887cf0b7201bc2258bf31a111f3e258873d09de35a477b87cf17fa00344408e9310aa2164152802f0fde0c3465c87710ede46f42a686450ba646c44f486e10f4e0db41448d2f21421124717916e90b33af46b48eb7001a3a4c42a80d70ec609bc42c4f019cd60fcc3978c6a9a2f14943298d169def13bc57b837305ee) (ReplayFast.packedGroup 6 0x3413483510221037e01c830b0062048405980c103a6055c4fe835101be016c0d590a104d610ac376867903ce096408840df879a10cc24b8e7908d21e62018c03101be1a0434e80e11502074c1d7835115920e4e3ca820b88e216620e9c30b017a05d465e40e181be00c4185803903a6038413b820b072602f408183af06a2055c77d91090356080c02d8397079a3f1c1fd8cca875f037c34090128727074c06f86811f62404a105c031061603047ae84e7109211b48c641d381be1a04018830b0072074c77780f7020631120e9c0df0d020c2c0b9816520260d441cd41cd8942127c4ba4157834209ec1a8902481bf037c018830b0072055c03980e701ca05cc6dc820b039a004c5bc41cd82ae00c41858173197a00e406f80e51ae20594154839a82af037c018830b0072073465e8ccf099a055c60d840109020fec2468ba1001e09f40708af503ce083c1c987ab1719055e0188ccf01be0c2c01c82690dda083c0d081d3170e038c1fe85090a16055a0e6c0df00620c2c01c80c1016602f408181cd22120ebc21b83fb07fa306c07b82691905073600981a1166a07340058ba108022dca1d7d109079a0d3402d826b1a11037e018830b007219e47198e0501be306c2018ccf087210dc06080b32212120c1e883af15822ae407b40df8cf20c2c01c8e330062037c0b2817300d632f41ff80bd087210dc2338107869a472402d40318aa600c4039845f1b9900c601c830b07ce19e470281070212306c2018031069a381c15981f50c7e1ce44244e07869a0e82018c3e70cf200e40188db69c0b0754134820e9b9b041c1f38679061600e471981090566339c60d80df02ca01ac7db839707fe07d431f4db78806356624b84348063041c1f38679061600e47198553079a00c4622c27d15d72bd480949e7931e26745f7897e87cf0f9c18581070a920424575839b06ee0dcc4f380f695d7154c22fc35120250f9e18581070aa60f9c159835117190f9e1858553020e1524622845f171a0d3457a8fb104fa03dc0b28bd304062bac1f34c458e72311222fc553171a06846ac80310a92041c185803906a22bd47d8873b01ee05945e9820315d6117a6acc1070aa60c2c13e8c4487cf15240d781070212153c1858039069a356421a83e7002203dc0b2839a9ab3152424c80731ab203dc13e88489ab309dc4244d0999ce083c1cb82c903cd339e03a807104d2083c1d68396999f0c2c01c8cbd087210dc0ba846719170d347fb805a95d70c2c01c8c8b01c610041fe80e700622bac60d4b8783ce01d40388b8699170c2c01c8b6d191609f413b827b1ae203dc14e816502e60e6a645c30b188b2bd45c64be5a31e26125d0c03101ee06840e7820c9717007c7be4b87882e004407b4a499c2e31a43cb4a3b860634f2092c0c3061215447ad8124940f12844ca4843922e25241398b030b0203244b98a9b161d0d1613c82ad068a030c121805a9077350c51047b58a8a276a0c4c01f0d5a06246978f2d00ea01c47be46f98bc2376c30c81b103523cd4231805a8d3b007c5c745bb8f6a427a2dcc97323c626ba2dac23f048a0e722b0c1b10c29112e00690ae883b0df43d44255801a00240058842811708644a2401f803e022c22580c91b6a1bec2f387a504aa1072225d0131b8e022e04584b70b6a1e943d4825d140e35641b68f3a8117007c04585b90192158475f844a8b73022c809458585be13be32b8768842b05cc8d9408b803e022c10a84ef0192158467c91c089df022c10a8b0315ee0dcc2dc85850f4e2d242778a4917c913be0458af70b720dcc3d385850e1a28ec12886f9160608545a48a4915fe36dc68582f507320b2c7028a89095a30a42228ce6842b16ec622408b803e022c064856109de2c0c54d8ebf237a3964004800d0016210c4fe8015101237d20e0cb8b12fd066628b8d611b01022e581869d042a066400f808b199e46ac0e08ac906a21e5450a823f21da2b242c78a151b6e387c1a891ab1606007c3d28b8723a21224684873b228240f47bd42158ac23afc3d4821523b91a760cc801f0b0a022c2dd8b03199e1a741ba81c115920d443ca8a15047e43b20e0cf8d03821f044d48911191626ca0e0c90905b6070234ec5bb0b722e8475345858b7616e475f8dcc8383266480389968333007c40181c1199e16145f983410b7216ec51d8199174246f46f6869d001222044fe8c8b1075161600f88030ac2161475f8bf31b9b2e847538dec9b7b3eb449a4d938cee2db26c6cef92251188e0de8622917b04d445e45378a6e232429788ce9727039c5c94a07896e05940b08485140d357e13d8c949ab300246c64d1d83060782688c6ed02f6079a680c5eb19b133460d783050555199e333866911c90b9e64389c305ce26a2643cd011c8223da4f5c96513d6265a61ac01107fa3cfa2d4c9990c9e2672028c5a900a12f9613b82cb239e0b4a3c4c7891abd103e207864297a319bc2ef8a3c86b7179c33b8e9c84ab007c06485e70e0616ec2dc85b504b2095410e8df70d5a19d46c9414b87320e7c7b7834d048a052c1ad46f994762c0c1ba85bb0b7246dc88b8b4904a20b4457f8db7219a1be4256839c94770dd41a08a3b0f2d2f1e42e89b297171d944954b818baa2d2a5acc27516af1d9439a45678ace254a545d10712d928ee50a8563147529164b0896d1296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0068009002a095404b8dec805f00d472c82551bda195c017800d0016002432482a5106227f46fa82e50ed10a961528fcd04aa1ebc6f645338d8e178470a42a5806a396412a8ded0cae00bc60d800d00160a9400486490ed20b5416f8655108d112e3398532806b460412a8ded006a1edc7e640358c5200d4225464f89421f12314cc1b054a20a475e864904aa37b4017800d001600243b482db1bea27f4314464984aa37b4006800b00121cfc3a2883113fa37d201ac2551bda002c0068009006a0a94322865b0c9e46f444085338bbe18fa12ac00d0016002400a82550c923f3212ac00b0012003460d82a5116a37d412a87db108d09560058009001a005438a87cd10a2007c12a853301c2361c38687a48e2b003400580090e2a1fbc4288a988e2b00340058009102a005412a88810c8e14cc7de87610e2921462998fbd04aa22043b0800b0012003400a8c1b054a191445a8df50fb63af442891b10d0219ec72c88150e2b071416b819b03d707ac38a8f1e90a3002c004800d002a1f3412a88810a663ef41f9801f113a129c01788510e1a3bcc3d24851803e227412a88810a663ef40058009001a35748c0852710a122d60058009001a28ba3e6c7cd16fd0956006800b001222d47e68a930cee396412a8df5145f27f45174a93916a3f34005800d001229ac6fa825515361fba45ac00b001a002400a86498f72460229fc7610c4d0956006800b001200d45e88815002a0a946fb82548a6719248c0854b1d6e002c00680090a66214400a87b90f7e3f34418801f13fa14fc44e47db85ee19561b982d08c930034004800b1a4e12dc44e853310a246046ce8ab11d6e14fe0038df48a67150c29945278b462172017c44b005e46c429f8517001a002c00485331f7a14848c0402f8c92145c293853f1ac22204006800b0012201c40a85d30f9e396460d803514d23ef4017918101c214943d28eb70dc2370c7588ebc8c93145c29f85271ac222043e78e59001a002c0048807102a306c01a8a691f7a3f3437491810a4a3adc6e18f1884ab202412a453f8016003400488510a4e14fc8c08531061e3ada29fc5170ee2149a299c4af1a4d149e6f6800b001a002401a8c1b0c9246c429385330a7e21445498eb68c9337b4005800d001200d460d918119de14bc5348850805f145c005800d001200d401786450fb6220445a8ded0c92195472548b58a2e2136322876c8fb7191428b800b001a00243ed876d10991f6e00482a50016306c00680350a2e19143ed88b50c7d392e8de91b1086e0f74428852f230139062738e3388da30ea717c30b07360e841b98377040a03dc08e4ca784ee3d32254cca70952264a715c50b02ce28f2105cac914c631cc1054a8d84ee0c0c78e8a8d03ba333a622c27704f62c7c7ec8c449c4b19dc13b8a871faa39b270fc5df1ae636b66d6863e9c2706bc308803b0875382e23682b11df213842cc4e0785f632da6e6c4ad02a617b430c846d075643c402d4d7189660f5c27484ad0c31356644d801f117534462d385a31262007c4904d098f7224c2592c4a71da107de6b9840b1bfa177c3378b2502f607dc7434ce780aa167227cc75d09f10a262f58289072201bc7b04ccf99b202346314ccb9582260a40ec81d003e0732641c3c72001073664181cd12c1329e4ae83c7135932364b088c919062882642c3c70cca4022641c1cd191931160b3850c96e712bc288850d02ce2dca5e9cacf1e552ea63c0878313192e8687d805a970f150c2578b8696f3150c25787cf1b361dc454f867d0cee0c1c17d8aef16f22e1e7258a4e96f3150c2578b73159f01cc0b38acf1f212dce79580ef09ca00442c983e295df12bc2738fdf011a004452791250a212b0606b87650a4a2fba52cc551096a2bba4f2c5510ee1212629a84ca8fbb06c402d46ed82f635da362c3ef07e2279215dc0cd0575170e773896e89572b0c4c989a10af225c222acbe112a214d4467443989561f72219c74d14b10f3649b891911fe329c46243af9156115210bc16701c1079e0d686c483a711b42cc415786ee0872083c3ff07a210d206fc05b153a3212018c0df0aa6404c219815700b6041c18580390cf238cc7028439006202cc4fe83ff079a10d20abc1070cf2074a083c43301be153c1858039075e0d440f3842d0852085c645805b0166044c0d590a102ae041c1768e56842f0d4418585c315ea473413e89fd0a12118c10b45c38166055c4fe811306a20c2c1f382ab0e721cec1e545098e721cec1dd43e784060e820f3c3af0866037c2a7830b0072079c135826900b600c4059815713fa10e41e68ba9086a0ecc1f3873c88bf0ddc1cd43e784ee0a846b8403186a200c4185803915ea32ac8e6827d02e60f9c4fe41e7875e0d441858039041e079c7d891950769079e21986ed0356016c0d0830b0072083c1d7835101be02cc0898e6919ce079c1f3443986a211a4235879887f702cc4fe43e7879a00341fd8d5883cf07d41f381e6886700c418580bd02ea32aa1f3c37117a50ed618580391a22083a1d7c0df0aa6404a0e9c1ab04d61bb206fcc7501be404a088c3fd07f603862e1801f0b91037e06f803100720c2c09080b30182074c0ab89fd10b205cc1fd800d04d20ed41d980e1075a081c150873c81c300c442c80390616048405980c103a6055c4fe817307f6) (ReplayFast.packedGroup 6 0xdb41b3883718ea36746c08d43094241f40be88030ef21b742d9890110ba24122d9c4a1196609c43a887350f061e1c2d991ca8dbb174c2eb91bb14e23704609895682373dbc08d4639865a456c0a3805a817302e4035424d84e20932046c08d1fbd020e2a5876b0a860134337827701063b8c307850121fd14de8c88176878b1d2425085350ffa13141e280ad014a1ffa295c225231100be1bb8375005d117e25a84b300d61cdc170c3dd05c1103e2f581db1a6a18f21fdc5111c5614321f2c52b13022364294895a87170d141c588d907ca12d425984af00d639240d4895b0ce237ca1f2c3450a2e0f921c5c38b0ce2341a1c5c3450a2e0e2c1f2ccc91a0d07562ef87ad140a07521c5c4b5096612bc035852b035237ca1c3c8dd0dca23521a2c53721950a5e1f28008852332b451e41d5988a0752100c5e70df6211c6fb41298bce1194094840e83f70dac19541f58c7607ec321410386d60022036c2ff06a207d408186cd13e61b3c0ba80bd1ffe0acc8e6827904fa01ac1d0839b04d2080c100829700d908267ec863b22d2338a037cfd90c8601bc1d6410f93962604456899082070bfc0fa834506a200cc104810f04ee075c5438c7f1f620bb408183e716b508261a8801f159211c42cc8151201e31ca087c1f506a20bfc148867318e6082413c8ac908e2322c02d826b07420e640878173070e0eb48504209852219cc17f83510556090c10443458e7217a42f583fb15e90a460fa8291048606bc104c2090db10a461a882ff056602f4564847100b609ac108810f074107d61a882ff03ea09f457a82ab016e090c02d820988e22b22103c63d106a1c3a0facd9306a20bfc0fa82b3201e0ab48e68279159201ac2388c8b029a0e846398269040601b422f8b8e83eb00cc7dc8ac883ab1cec13d90be82e312fc25e806a814f24842bc892280df05a4619406d8bce00246ef8e8480670bfc019806f08de119423881f5014e0d4415581a100d617a4259856f0776138c7ec806d14d61f8a036c2ff06a239d403640a7806601bc237847103ea2fe417f81d502e207440d085eb0522063436a8697014e18f433c803d040e0e2c6da8b8c83eb02ec25a84e883ab00cc17f82ad055602ec0d0817182e201aa036c6770ab101ae035806c82e300cc259806f08de2fe450d86d480df0bfc69e834d174100ce17f873904f609f40198e6303ea01bc0b883d708de1b7464580c105420d120b8c06f006607d45fc86d480df00cc0fa827d04f61ce4731873b05fe1dbc0378bf918e6075436c8c8b048603040b841d58e761ce423284710ade18e20b8c6d904d60844104803d03aa0ffc2b7863b11561c3c00f845680df0bfc1eb846f18e61b64645824301820d12019c2ff0cf219cc019846f00de05c46398c8b0182375456441718e1205c2037c6790ce611bc1f186d51dd22cac0b88631018200f485040338ce619dc33c827d04f61cec39c803300b2119423884e901820a8401e86390daa1bf4284908b00db01bc03680088dfb19cc36a82ff0c6618bc10382691d7518e613e827b0e761ce441683bb1fb21f8a019c6730cee19e413e827704f209ec17f834d00661b5463986d9105a322c13580c1007a428431986310a12181c31c869d08ad18e6039838702ee0e5a303c73b0e72007c22b8d2b0f4900ce1a6867904fa09ec17f8171018603044f9805b007a09ac85081d50c6600cc284844d00120e840ad814a83eb05c4150827b0e76030c4f980c10176179c17f8e63068a07d402d826b042200f41ff856f081f1a5431d434588de0f3c02d803d15d907d62f38e9d0e7601642328ebb077615bc31c803d041905c62f3840f068a3a740b88f4f03e90d1639d84b50966440c0d08e6283eb0bfc7a28e230dbd05c620782ff1e8a179c36389f300921b346348af5056647341a2873b04fa20b444884e9079e0ea4303863f0dfa07d45a4817102aa05841cb440f9aba103c33982ff1e8a179c66d86df152611bc37e84e90012281439d84b322060684035440f8ce619e417f8f450bce01d437f81d51542336c36f846f09d212cc257840e95433d142f386cd18d22bd439d86431c7613a2549c67305fe3d142f38cdb0dbe3aec237910309d2068425a84b319c128be27584e9095e1562095c12b0ae516e67b7836b073916ce2f989950af21284261895f0b7238da227caa1089e16cc25b856d028e1bf42f38cc110e227cc66d49fd8f8a241245ac9970cbe23b244ec2ef1b1d22666568e2a910300447ef485182f60782423c8990d5920ce00f88330d4e1a947968059025120ce00f86c90d9604a479686ac906316fc2de802e90530db42cd4825854a29aa40ac5e10d8e1fbe3c986130f9b11b457247b7870a00223d7d18312d91cfe63484d71ef51c5623784e28e13030c4f9464989c61394237870882fb0d1c3cb864902fa007c32bc58b009d19261a387950f2e11c43148279001e1924507805b1cbe023c7ab464980aa0544419417d868e1e543cb84710c5209e471a823918d2016c6c6815102fa20ca240c481179518a613c83470f2a1e5c5388a9d0da6051c77c81a917b90ece6bb83b30c7d0a961818a6306a22b2401a835114c60c0c7c98097953a18348b24035806a0e6c3d4814d1a7100d61bb83751c9e0e8411f826c802b2ff45d18825116900364a986b112ad002e65789668013)) (q (ReplayFast.packedGroup 6 0x283c3678cb4817b000c0ab874d23de00d200ac00302ae1d3401a91f10006408484c83510606005420c842515621dbc507855519ae02f40ba8f4304fa38ba00ac003006a055c3a6801523e10b465d18ba51872002200ac00321320054212400382ae1d4400190d907e22d4465c88df112a208428f88fd15ee29e417b83730b7e16f428282d116921e9a410c7ff157a39ea28fc03502ae1d4448790e112190fc60ab87510006242458388210ede24141f888c10a3e1c8417b8dd096a3055c3a88003121236cc01a4b07920a352c2d3801f122d20860ab8751000624141f888c10a3e1c84337867b10410fc600190d902ae1d441f888df0cfa0c4463a8d2d102a41a21f8c1570ea2000c01a89091b66055c3a8800307e223f40448d8112121c8400f8d4b1aa619bc4104895991631fa1f8c1570ea2000c6be889507e2086c4864601830a211a1f8c751120a1c7c7354003a16e29ac00181570e9200d4337867d136e23e41f8906b06061dc40418cd521c200544df43f182ae000c3a4895d07e2236c29a867d11f219bc4db87210e3e1c6c4c18e6b07e633541788277009a2d421f8c1570e92000c33789b712ba2efc4c1851b07e6055c3a480c9132626dc58389a080070fc45358bbf000512062408bcb0a1a144c0398f468907151c33d8bb9080a37f42418bca853f004c2f2912e80070a7c2f2827b03522c341ac8a9d0006186214fc303053e1804531429f87e22bb439e827d00d609f414e8b83053e3ee43cb4b8385662e0c1ac8a9d0f250a76306829d0f292e0e1598e17095a0f5430c43f187e209dc178835114fa3ec453c8cb9055619bc33d81a9170615521f8c3f1012f0c241a88a6b012e1e521f8cd3d203e0fc43ce87211606350c7dd87b9006934f61f8803519c71ee44bb43f187e215846718a6b180e25f43378d27a3aa2f6a671c3f1130a301c5ba866f05490fc61f88ae38cde29aa1f8c1571416301c41242099a8641fa01ac99d02ae1d244e2874d13521d44488874313862b8c104898f0b4600d45df897e841316840be801f019240ec2ef866f192a12dc6af83f11bf609f44f68a15041243242b6403586060d44581898f0b4a271c5648c8f006a298a571c1570e9227143a889110e86270c3a689a90e422b8c46b853119c61914337867b0cfa26cc47a8303054a15844e3904313761dc404191d699c7055c3a189c30ede055c3a189c30ea20c0c4884bc7925628844bf4ae382ae1d44488874313860c243a689a9177e21d44bf895915c619bc5e34ce19582236a665cccb11b5326e3c98d850f29311602a8598983717940d94b4384f609f40354b0d8f2a1e5c54e860d1df1297605e82ef05592916705879882af326c0ab46f9886a10dc73c855709062ae205bc27d016e0ac22b0c6290d8e3b14538800302a61be21f8c6d30ac1055e0ab896c82df06f43f64157a32e25bc0b78c45084a177c33783f10ffe2af40ab43f182de25bc1f8821a884b007c810820b21310fc64b7816f153619d46d783f114fa1dbc53582d52132436452e85df037a18fc2128b051b2205fc60d416f92de31144b48ce302de33144b983f10a8e154c6708a0386e633fa1f8cab10eda19ec84c416f92de25a4671896d188a2594693894b11ce194c4b5880b11261c6c3b787710d0e145c5e78a03148a0fc41f781bd20aa367404188c9120600dc0b780cd0fb62c320b7c2e301fe03f40b78b429a4f239c622896b05ee438448e4cff8f521e9c7e08cef891e0382670c8c919c2239a671cc451972408484c80c904151f763ee82aa99c3415448e82dd14bb1c8c38d8a5c99af0c247cf4c45988a47b2660c149195f0e6c1d0824f04d931166228c7f2132385c7628a0f195e311463f90991d8a385c507814d02a21e54367830319fe0e841018b6c996b05441818cb519fd32be0a88303056531fe2f086c714e21e4c0a9805b048237347104c45a3da311484c8c7f19171b343c98a3508da14ca63fc67d102931168f686cd14c50a1e143806a966715345994c3399ae36423f6c8350c7e35dc85987ec9417268c581899509da130c505895f0436304c4dc421b8cde086c5394a0b960626542bc84ed098619ec6be8a6b1415306e3388b051152177c65c8b030e7a29ac4038dbf17ea06ca5eec27906612e862d287a096ff1a9c356846508a52d6e00b896495db12ec25c806a95430bcc55348438aa20c240608120907715446bd47d58af226523bbc7770f9e25ca3bbc30d09861ddc3ea80c9009e2aac42147d58986324c3bb8917134626542bc8c750fa91dde3408307192626146968c751dca1ddc46e89310a2e153440e80c910752a4e4ac87b112b92a1e649803c8fc71f8c4ca4a3d92b231244d4412f825e3992512c007119528164608ac1120d27f651282bc915728844fe484797ea28ca41bcc730f2920b655e87ff07020dfc00447ff957a1ea47bc87fd8b7e00223f1c00711b916ce4018597068232cc2388fa306da16cc4ca8779930e1c263dc898e8dff3a2446645b39006165c4ea8a9b196611c41a08fa306ba0db41b3907d106e1abc2d989a3133a397437487a1061a350c6498951191e21844cb45b393aa16cc401859702fa32cc23883411f460db400386fd922e1b763dc89108b67200c2cb8cb308e20d047d1836d0b66235c3dc88dc8b6727544018597153632cc23883411f46) (q (ReplayFast.packedGroup 6 0x3dac63486d31d8d13f65d489c10f0e265212cc25903c9132e51e898e897703345b74017895e12ec25c87370dfa233c4b289511212132c4cc84fd11da005c4cb866f149a39a43eb863e89fb0c3427f44cb95da12e425786fd133a31f427e89a30eb6259422a8909119e02bc52980030e76127483584cb19ae266c62d82f714f214048a682ce8997259400184ca8dfb13f425784b70dfa1d4425787090f7225b2384c4b70e1213f437e87b9182113fe5768a4709fe0e32265c9eb099532d646b89110fea250a3fbc7f711b931fe3c3899298fb19143288edb18fa33544a94c5b924642a44cd4c518e021c0c0044bb9885e10345b244fd853e352c25784b715da1cec24e87371abe2ee427e85bf0b7a1db43b880090c8a0c345fe83750f4e1b8469a818f18fe31444b58c5b11a931fe4668963120e24848a488ea98a3000c3c38c51121a244447e8c5f0f7e3104414891498a31e1c628891d04e2342a628c57918a211742eb8426977312bc6af8d4b096e2ee465a891c9773352c3d4837706ea00245d187a517e61b842578d5f096e127469e86391882000c3b18c7f19722ee21a1c9110686242a63fcab51a16109c2eb8c7e884f1d8c7588427117e001c4754d5f9a9612bc00184b7093a26644c38909124639741388d7b10622ff46af4d7b9a96248c13884b7130e39742578003093a1ea40178ba31abf317c4cd4d4b94f213f457b47d58faa25ca69ecc5112d1342e001896b12d2317c48e4cd79972356c2b0c561112933562f28fd2996b2484461800711f9322e4c788d715bf001c4884a878cfa2b7c5b58307150d31fe46a898d18b7001c4874c5191a6262c4cc8b551219304600388d69047208c49c47578eae3042624c27704fa3f641764c399aba26ec3dc899a984f231429d893a9797350c7684bc38e9e309a5dccc2d0e692eae16682cb1a16003c0f140e5801203941b887e89707130c001857918912e061e38bc296e7253c250894a96b7232425088cc969314342888b7302ce3cac2734b39923e129c4904b0f930a129c4ca46838d0625ca554c4a114b70f1c2968c50948b1cbc6dd85d520bd281e542806293eb129c5c048378af22ce2411c8ff126a001c462409f813e01aa410ca2111811f8e6168a5a8f9b268c3a8c7e312e51d0e48488ed12a22d6c46746f9961e25ca31ccf8b12821e2c4c64629940e25ca2e1c0030e69147e1b190ba845f08bc2aa44258f9a1e4a1fdc5470cea10144f6848f07f50d0e48088b112050a9e47a88ed0f7223ec14fcebf157a0a7c3ff42a38f520a7e1bb800883a709dc1668aa902b214da0d7c471095a18e20abccef0f4d02de47687c111e900d600184d70f31000e01a800320e2055c3a1875112260d440d78343016e1b440e986190e722c320e9c003068641c405b86d100ae00d40ab87430ea2244c1a881af22ba074c52240b782ae1d0c001875112260a7c13e827b0e761ce4151803500060d0c05b860b20e21b4c54e81570e861d444898351029a0544711851f13960a9c8ee909a854f01ac69591690f490a7e0ab87430ea2000c48981af20e20d0c05b82a7153902de001907102ae1d0c3a88a63122500d6001907102ae1d0c3a8891306a21e540ab8743006a000c1a190710ea2244c0d7829f06a22a7405b8f590c2e0f44035827b054f3be4151c00302ae1d0c3a88913159241c214fc621137a0d4414f82a70da22a7405b8f5900d6185c1d4842b0546109447b42a386a20a7401e82a2884b24b40f4882305db36b431d42a78c2a186c2f18b150f310a8e1a882ff05da0aac6dc873900da18520e9ca9d0e7218640e98798853b0c148b241af8006055c3a18751122641c41a1862905460a742ef81af06a23afc56487951f6a214454e860d106a05348ee839c853b000c83881570e861d444898a6302ae1d0c3a88003122609dc151899f0c52007c4c8829d1302168c4e785c320e20d0c01a86d1153a385c52e8557054e256c24985cf02da0dcc55442a7835e00ec308860d0bbe1be470984031cf10a8e00181570e86267c314801f13220a744c085a3139e41c43a88913068606bc4da8821175609dc4ad82a3054e2a74304860d0c22297460e803b0aae39ba151c1570e86000c14e8981133e18a400f89910ea2244c1a181af139e208413b81a90e360a8c77180cd17dd0a9e001879520e10a7600190710c52007c212834302ae1d0c3a88913035206bc576829d104209dc60e8ad71eb218246f080eb05460a9c3cc809f028e04f42df819e9043055c3a180030ea2244c1a181af11ee00d44da865310421c7c758892c853b000c1a181570e861d4448981a915da41c40d787ad184209f40358fd9053a3c82410c0030686055c3a18751122606a401a86e1104226f437189b50bbe20dc4fa8ff9169226045768b5188163fea5a4c15700061d0c4cf86e1068618a401a8821137a1b8c4da88370ea2244c0d789f510a23b744ad852d03523fe41f5801f13221c8438d8c5a93eb18a41b98bcd0c5120de0ab8743000600d441089bd0dc626d475f86289043000c83881570e861d444898561068518a600181570e86267c01a87b91395147e01a800302ae1d0c4fa442580060d0c0ab87430ea2244c31490708727194c75840bd87261e5a00ac359106d000e0ab874d000600544a9909920420fc421280bd135d0fc61a88d5114c6) (ReplayFast.packedGroup 6 0x38c6a88dc70aee132a071c04f167e263a06cc0e31f6d0316009840b1c3d01363a989c3138e1d6c3ae875f136625fc495804d00df0bf4074806f0e762ba4576406f85fa152c6ca89db081a03140b4806f0e72070a062c70b096d01be2a589db081a36540b481c314860a04141806e809b271c3af892b0eba25fc3ad89b302161d4c4e180d9009a005c0dc85df0cde3efc1b8863f05220b02026c0c5138e1d7c495875d12fe1d6c4d987531386389402687370bbe08ac5ba404d938e1d7c49580d906e21d744bf875b13663efc3a989c305e20314076866f009a18fc1488aed05830b246d240ed8ea6270c4e3875d12fe1d6c4d9875f1256389413b82f1018a25b408589590e4a26a457d8f7306a241aa06cc0c5138e1d7c495875d12fe1d6c4d9875313860b0416180d905e209dc7128aa31e3a1c2c78291050a0203b40ee83af00d63ed4004853718c635cc0d8916907aa016c1a7839681b3271c3ae897f0ea6270c4ce82c1018a25b4085895911ae14d43af892b0eb626cc393871b122206e405780d90bbe19bc5b18b711b210b0e16089c70ebe24ac3ae897f0eb626cc085875313862acc00b81b90a1a14442ef866f11310b064e3875f12561d6c4d9875313860b041618acd0c663c72161c2c1138e0b0c0dcc7531386271c3ae897f0216005c48880c512da1d7c495875b136606e45bd42c38eb626cc3a98a7313850b064e3875b13661d744bf840b018a25b43af892b02161d4c4e18507133a31845518fd912221c2c78a80d90ed618dc7438b7a818b271c3af892b0eba25fc3ad89b30ea6270c2a184af06b619bc1fd82c31b2e3e4431982c11e3a3f7c71d805708da031427242c1938e1d744bf875313860b0c3af892b149e150c16042c3938e1d6c4d9835b07f60ebc3a989c30cde26a433b88f50c8a1d744bf84af0a861d7c495810b12b2113c0398075091e2ffc206848716ca06f428887b500d60b2416182c711ae0eec1e980370bfa244429b834d08563ed41ce45fd8336142e17181ee889f271c1ad83fb0ea6270c3ad89b30eba25fc25785430ebe24ac22784b70a2203b44e3875f12561d744bf84af0eb626cc1ad83fb0ea6270c33b866f089e12dc3da8543135223d432287250e3600240ef8f1d1222066c2fe8fde896f3f642858c60889f0ebc257816900120974615806e87f71d4c4e1875b13661d744bf84af0a861d7c49580eb0a2218cc7df8f1486b7271c3ae897f0ea6270c2a1875f1256087617b8772838305a410e410b8ea6270c0e089c70eb61d743af89b312fe24ac33a8547080a042c53484af01d60ebc1fd41c1838226cc3b0897f0ea6270c3b1916b125507063a989c30382153422741c18ea6270c33a801f12da0d6c0e0844f0aa626745ba8c8a889f1d4c6b089c282171d4c4e1875f02162c64495435b8ea6270c2a3876d07d219ec47a89a912da1d4c4e1835b12fe07043b089b30cea2dd44888b2711ae0bf4652435b8ea6270c2a38dbf13661d8c3b8892b05e20bf45a3891082171d4c4e1875b0eba1d7c4d9897f125619d4202810b16c62bb41fd40d992da036446b8a990cee1a0a06ccb9912da0d6c4c785790a9603640018a3c86b7152c06c80c9096e103c227835b00111a0e0648007131d172656c89828aeb30b483680cb152627a43d889b28ae3248c688891e897f19dc3b64133896204cc2ba90c11fbd0e362a8831186220e3225bc4b70a96039c68943fb87f62ae20dcc67705f6324c615803d10d22c7411d81b8897b013c8354133897e0044039813288cb05741cd443195360322207c04f079b007c835422b85e209dc6158c630e7a18b46a2412784f63122027c22b024e163c50a85810192007c0278b0315fe2a2411f8a9b07220bdc1818c41079a2d044b6439187420e640ad8e4e8457049c2c78a150aee1604064801f04560c3c5818aff1b3a1dc4544823f0e120e840898f4503760a244b68a7f1339049e093858101921c2400f8127045616045818aff0d5e2b241c883cd85121dfa1c8cafb122225b44ac89a911ea0f1c5cf42898f723032115c5811b5e03220ddc9731382328c4e34127837612fc2c080c9003e013c5818aff15361abc6398797159231bc19a8a89146a11bc23585731c1230a40938ced0e7a0a24620822b0df20a9c6628ba71212265c6238922862f22c4499422b85122a6c18b8c7b1536206c57d82891882000c1158d1885130bdc6128a7c8457174427e828914fa08aa18bc4310b910a262e884fd0c5a08ac17b82ce8457170c452879083771604064801f009e0a241d78b0315fe2a6c6398ac9185232540dd867510362fac3dc896513d644ea0ddc58101920ebc144801f009e2c0c57f8c7318521cf425e806b093a1e5c64a835315362b240dd8335000613f453e876f0eda103c63d8c4105aa145c115818d037a0f343bf846507220c5c09385710b421e8439a905f0baa1642232c0030d060d8c3cf8925123e29147d4431798820c5a1d7c5e90bd601aa1c8c91f155a24da144c289066f007c19b42898b02032400f8465051219bc36c82450f2d0a261c88d0305120eba1c8c4890e1e476403883911bbd160632b858089fb13f400f90971be2195e00f8657100621543cb85511eda33d43e94709862234b227ec4fd1a3e31fc4df44fd89fa046c31c46fd8a4e25f208dca3f19660db4238811a89ff)))) (q (q (ReplayFast.packedGroup 6 0x109a293cb9711fd109e4a184bb085e109c49d85270aaa29e448c893f1266109c49b83f3097624d40648939094231ac4624427926624ec49f8651097624d4064842f0a4e1ee44a4822f1282175c3df86e3128e206c65c882505ee109c48c481b89761efc4a380c90f7225242178527191e209441144bb885e24fc40d88e309760bdc49d88791286149c4628a9510d224ca42ac0eb170d12661ee8e7909322b1c30d8059183512ee21784bb060621e44998843118a250c40d88e3127e24ec42a854310d3345c49b4855956212ea421c42f0a4e24ea25dcd69085e201c499881b11c6246447f82d7127e07143b188c51e0224dc2a18aef09762e1a40dc30d103520de00f8ac11271206e647842e8fa7329c7168b350eb3178c035442f927e10bc78487d310363e3c49982fb1276007c49c87710a861d6240dc9190fa63c2400f8939085e35a418688c50ee2150c49d87f1958224da085c10b1f0e3b123e9c7d312751f5e1de8aee8fa7238c49e8f09085e250c3df89471aba20948fa442f9e1234ec21780c90fa624ec105822b10451f4e217893b0fa623fc11789370fae08ac46247d7926a032441b89388fa70fc4217c0c9127224d449e89330fa610bc2bc893a885f10bc49a47d3926614b449d442f878e12842174527927e35a449a80c9127236746be89370a4e24ca3accc13126d18e63ac863881bb251c06e801f19e51ed649c893b003e36c23cfcb4305611e461b982f307311e0669b81a902751d6600f9096806700cc72345cb8a86038212cc01f131e03dc1838771133a145c2a1897f04fa2f8a0f2c2590b960792316c62d03ba1d4609d873c8e4f268424989c4851b1d1c14641c78c4a071a392c74f0fe107ae32381ea89f3169c27c451f8f02147a0cfc163033d1c0e5a191e4897332e480944178972105a100c6fb040101463b280508df312e461a41998332273a251c13109450676323819c8d972bb4875463382e2437a305c27b0c650b1e25882c68bfb09dc52e45bb84ee227228ec6fb0a3914fe2598de28a271d9c2dd44b593b202ea141cdc7009d04ee259828281770a0409d406b817601aa096c12d00d504c6098806a81d703ac03540b5816a01aa059c0b300d504de09b806a8137026c0354091812201aa04ec09d00d50a0e25a806a811f023c035413b850601aa008c0110275003e007813a81df003c07740f1801e03c2283cd25119d140620085490a2512764c989a10b46260a0c4c6c7045e41aa0a5ccb90111047e268876c81ef03b446b40898a0203dc3b6814b01ee047c363850701121e7436585e10c8a19ec5fe8771062a08bc136830f0b42062440e8d81185e0e243d386e10df212720a5c22f029511565f0845512c9052e36586c90295105e6a0850c81ef03dc117cbfd062a2e8c2df825481ef105c08f80890d96376c36485e101ee052e5fe826d029503de2aa8bfd02ea0c3c18a826d195e0e7c0a78377045e002407b800f14e9105e28b80890f3a17f428386cb0d921b1c2f0867b0aa6151c01d881d17fa1dbc136814b062a06241c487a70e0239e429f83bd1b2210d400984168a7f12ac00184c523d910be00184c4862b2ff43d287a90e020ddc12a418997fa369c0048cef14ea121c5fa81890e79052e5f9810d1ede369c677411f823e19ec53e411f85a229e404486cb0d921b1c2aa82fd17fa0dcc136814a8113376c2f0811f0112021c257854305020a0c66e83d71d25022608f85e10a7e1544044873b096a12cc035842f14fa1dac18a87a50f4e312c0788b69090e0df47cb442f8e061c042178a7d0ed62eac3d44089823e022436585e113fe1cf4706828300d6182c3808695082a2282305c1890f4e11347f0453f94f2047a18ac3850f4d0226044867b0a9a0f7401d8e6f166503ce50480f2823f17f46ed86c7100e182c01f8ab5062a1ea43d386e10e0233bc10b815d093a047c84390d70a7e1c3e3df89508a7f32041f9853f0f7e3d2a08fc0bf0aa2047a24ec9b7125e23e44c18b7712b90c566ed860b100e17f436586c70bc20d746b4836d17fa0ddc00487010f4a1684243908703121ab439e8213093a0c544db892f0e1723e44c188db1e02257218ac8070df2132c18a89091182149448246f9a1ae4074769911509ea0edc06b88c68d072f1c46b4663860632ba31bc923119e28844bb463383520632305c543095e366c3058cdc8bfb1b241a683030d96376c535867d0c1a3304159458d919e1694466456b925e2eec4c1424f8742093c1cd4507803e1406363906a8997309c49940dd81ba343c4a3428795ae0a161428286896f11c41cd8399029a08fc02d427d89da168c13e903a889f1d4c3318a828403179c438820088570d44036879487f739f4564424f849e3ed21d7c0c115920c047c48f4518d10b0627e8313112903b66b4822b12b236744bf80ed13660324160435b857604821a7cc1312fd0b1e05f858d09c90b0e370853e84fb007c4c7412581820c242a8803f024a2f64421815905862efc07b800504fa0f7c73a856b055d0b0e42183090aa22f640ac8a590eb203da160c98f18262672115c55308f1070e2e98bc28373042c1a48a1718d21e4a085c7970b2a283a076cd9d12fe0c3c6b48f1112da26a40768aab12b20f1c4e2896d1e262672076cd9d061e1dc44ce85171f0635a482b896d00063c444d48959078e) (q (ReplayFast.packedGroup 6 0x23f2387cc69095a1c3a331c01506a234e43cb87950cc60c0c3874005807e25344be88e91b7625e43588c8512c2001440489050f5f2b247c48351060631a4387c23f072100164bc88e9000a202448246fd8dc2200419b45378dc61ebc37e898c866f0cdc4e089c706c219bc2c885d50d6219d44af867711f6018c64289731ad623744e388fb01f20bdc44481d384ee074c49a83710a6d0cde4e089c706c219bc2c885d50d6219d44af867711f6018c0278645193a32144b983371a86261458785210e4a377409291c6866f23ec4448543095e257c24988fb177e23745a480370a7637e2031c0630c0a19bc36a83368c0b3a34031866f20f219dc49f86e10c0a264c4d689c50ef623e44ae89f7190a25c435fcd6911b6268447c89ad10122454558854313061afc560892e8c0b018c33b86050de323d43df88ec8c0b018c33786050baa3e62302c93f0c0a1c3c4ac4605a0d6018c3379079127e181407b87bf119e35a451b46058dc219bc33b86450de218143df89868d7f0c0c35f46058cde24ec302493d8e8e3e6249dc5170a762ac43acc9970de7202448446058cde19dc32287bf132e1e944048909156218144bb854312ca27ac80446058606168407c84ed094e28844918ac502ca1812378c6e11352263c4ce8c850a7625b43788b2f12211bc64ce80f915620c0c2a1897f0b46129c510892b0d7f0dcc56281650f5618160b38ef50e05180e66389be8af71efc47c43618c0a26e2031c93d00c50ce64aa86e312ad018e065894100c624aa146c75904b3180c2734063936624fc4ac80cb138e267449d801f131e15ec4dd85d70c8a1b8408681ff00c623d433e9079135229044b68259051a305a031c6e10196271c08681ff13661d8c4dd85d70de21bcc4ac80f710d624ec01b81c505ba39ac4bf894306721afc556836100c607c24a1c0030e96150c55889108673256437080cb138e04340ff89bb1366175c735897f0ec6267449d801f131e15ec27e89e1094225b42a18ab1067124fe37086750cf61a040658c2d20f224fc4d489bb138e437447a89b3128624ac08681ff14962444558854d0a8e475440e8b4a928724fc33a80cb1283271c3708800927f19d449ec93b0f7e287a49dc9b7138a1b8c4df481b903644aa062c66f018924e63378d6e926f19e458e493586a2093c155457595f615d2499c5430cde19ec57748a5914a06c455284e7055a0f5c5a148a5855e2294159449987ba19ec2a6843b086e11fc24c491987e614a453348ff850a1eb2462c6e10e2e353c32148a58e7235c45a1489d914a0d5e6348357113922963c088a5153a030c1ac84e90c220f5c3cf48a5918a2294471c7590c320aa43cd47598bca1d62462c78109d222961ef8af8913b16546348a9d03622274158873916860f5c30c489d98d206c42ca8a9d09c218640d3875884c7016436882629133263c56f80f68d973c8c04286ca87c73cac34283e309cd22560a7832e911b08e419748719a4e25f2434c0110509211e39a8d1b04e224a2116c25d0459210e2538d20906f263c404898c906309ec42341418282230416e88fc83b71fb43c7807500e2076c74b8bd1075236423c7cd830fd90f162be83c486730ce43c7482387d617fa3feca4b11f916b625385ad01aa13d23f8c51b1d9e2e4c004472f8a860bf41788aee8d73150c55845278a8a2fea090c0b50241146e2de87fc899704d44f743ad8eba2b4a164cb6501d60b242f4864285230eb432040d98996144428680e701b20a42265c73713ba2bb225fc40b017512ee4cb86b9133510be6ab91ba870b0dbc1b88008862f3f1c2dd415f9aae0eda04ac09502be003a04ac09502be0042126c02f10621ea20ffc1ff062e19d41269084862f3c241268919128612ec49a81ff19f22df44a0842f1e620e143ff8317127a19bc8998a72885f250c25d893503fe2aec382848b062e35cc49e424d849a07fc33a8933097624d425f842f0a6a146c4628d9d126d12fe25d893503fe19d4499866f127a0f1c32289430e5e128444689390506251a217c4bb126a07fc1268675126619bc49e83c7000610bc262424d94d612ec49a914b118a093449b842f0a4d09368a588c5056a12ec49a81ff090229ac47f84bf11c60d94126893c897f2a6c0ff44818a8e101424084bf0075093606281ff0bbe12ec526818f2296231449a824d11fd120e5db8483061a00ea25dc4cb11fe07fc69d8d5d12862a6c4a088e3097635a446281ff1a760a0c49c866f14fa366c49d87f11231132e0ff84cb10460e361c68d150249208e18188c5099624643b88543126e24ec41b8f08899707fc17888231086137c62c8ed51bde238c6b588c5077a24cc4a1893b09963862421c1ff05e231646b588c51046210c28b8d931266250c49d8493077a238c6f78da290870bc485c8277055a090462c8ed51c3a06d400981651c660f8a411cd6b03fe2acc2a1882302ca04ec40d84e882cb0bc413b81dd02c9208e1788943127609dc26e82ad217209046348b28903709dc615873d0bd201aa0b2c2cb14ca03c60b280f0885f10bc4a147b58aa23c8a217c93b1b6224ec21789350aee07fc00f89390af6251c3c9879715922a6c6ae835511fe238c4a08a9d0977202449e41b382f606ca217c93b0af21ed44a144278cde40520ffc8430976032449d81ff0606208a0ffc42f03fe) (ReplayFast.packedGroup 6 0x270464e8d430eee164447d85d50d62197c39289171a2a237429291c6864b001406d8047004a1b842ef8d731dba100c14882bf141625ca15fc7a503821e9a0c8c6e1004a036c0c08005125e12743b281911ae63b741f58291064a13c2148c54d19920f7409d817b160906464df8181093a264c4d080db000a0a4462c854d057e149446d81910612373a15fc92f057e0a2c6e78c7517750afe15f89a08523264c49789a112e20a4415fc9151a2a3382148c92f05163a245c28dce851325e43a78904837f25dc49190ab121106ee3d287a7070605a43b78009057e122c3204005804a0604002861f0edd001606d8a9b004a036c41d8181008e1b8400285df0c7a06f40df82d505ee0c0c0dd85df0dc218f46b9830303e642cc2458b1683e7185c0bd8d90837723744c2893118f622e46ee400580c6011c01281bb11ba233c5358a7d000a1efc46d41bb83e6018c0238025037623ec4768a6b14fa00142bd41f395f60094535800c83772bec0c080db00c6011c01286e1006e06ec0f98c9d122e124c29d830303ee37e431d41f78e7217ac2f4806b1a0107ce00f8a6b14fa1db44828907121223f4583851717c506ee0318047004a0a2c0dd89af132e269c53e800503e626b20ddc02514fa0a2c57d8063008e25040dd877f000b06040318889000906ee14580630f7e424c4df4181804a366c06d81bf061e009417b84810302011c37080e3037507ce3df8758837f00943b74181804a366c370802501b6177c31e876f060607da071c76d0f4a1e9c7d08abd0a060a4206dc063008e1b841b087a50f4e276c071806301b61b8c02383610dc21e9c1ae80250ede29ac53e830d1269038e06d804700c60d84012876d143e007c2a585510aa614dc19c40db804a1dbc187804700c60d8437080250ede0b543d3835d0f4a29ac0868a7d06ea0c344938c410a36313c4784063804a011c4e386e114d61db43d387a50ede3e844ce801f131e03b44ee897f01c2250c24582bf0c8226cc031854d18262562031c96d0af20602023c79d008e03dc0268063138a013c06d80cb1256038c0df897f01ae30da0dfc79d008e018c4e28025193a013c0df8b4501da29ac64541bf804a366a071c04701ee1e740128c9d0a6214945a28d9b12fd032e0128a7c80c71e7481c40518bd217ac03540478dca180c02780db0dca1e74012876f14d60c3c6ee8387008e2d140038c9c808f009453e879d0eda145c3b7830f009e036c6cd8d4312fa129c82f402580a21e7401280471ad2018c1c380f680c70144012804700c6032c3728c38819701440658025008e1e7433785910cee13f44dd804d0baa038c2a18a79156237743a7884681c7014406586750b3e1e74031866f009e036c01280470cee23d464e853b006e16444dd86f50dee01344358d690c8a25fc07182f703a637740cd82e303e616b450340e380c6013c4a1402580a21e740128289137500960288063009e036c2508b45094e1ccc06586750b3e1e7433785910cee191437286f70dea21ac41388af01ee23d44bf80370a86038c6ee819b05c607bc53c892b004a06fc21c40e380a2018c02780db09422d1425386b912fd036e4c786e51319011e0288b450f3a036c6ee804700a2032c33b88f30cea255c22c88d5006e14d43ce866f0b220f1c03189bb0c8a1b84211841f0e2e1c4c1f58a410ba22ef446281bd05ba07b4494818f06a22d32023c051168a000c3ce80cb0cde164433a867700c6013c32286e50baa209c45780f7131e23d44ac8a410a6a00dc1e386bd0d76038c26284770afe011a22cc05101da1e74144c7b91939036e0288b45019619bc33a86770516036c02880cb0cde19dc14443ed99660d0419bcc730179036e0768b7a80a311644f089f712f6018c37e8927066e26643708fa10f4a038423a901d0b42046c4fd8c41009e262c25389b313621b9c43188a7103e13f456088d3045635a419c8d7f00062fbc02883ed01b6278c3e385dd0e6927de4f084590dfa018c19b804f13f6305c4fb894293f7013c1528307180e082c5648a63153e1c3a4fbc33700c6116437e86e3125227844be804f131a287c37087a706ba2bcc46a822b18260ce24f0c6e1066e27763d387a513b70dd428d49d98af228f219cc33912b1116637083370f4a11644a4cebf0a35198e3588a4088b319d433786770dfa018c37083370f4a013c3228663001a11644a1c0f7131e24ee4ce897f158224aa006c95912ae23944a9800d127e2402331c04f1286198a22cc0630cea19bc33b86fd009e24ec22c8943824a082a22cc64500c619dc337804f12862634475898908b2241a4a1c6fd0cee19bc4a19136928f202447e494380c60cdc37087a71f421e9437e86770cde19d40708005094e13f449d848b06ba1d944a188ef1a66242c16b89471ad2170a4a3c66f0dc225224a1c64500c60cdc37087a71f421e9437e86770cde19d407080050eca129c27e893b09160d744a188f3121e0b5c138894712932b9c5de49478e9e1d9437e84fd108d250e3b284a70baa250c46f874f1761250e2ea86b1190a1c946b48902928323b44cd899708b2242249fc5d50e4924ee03183370dc21e9437e86770cde19d40028663181a222637087a706ba24d44448c96926b243c479892905ae09c451348898dc21e9c1ae888913f6237a444c04f1012200648388c11582))) (q (ReplayFast.packedGroup 6 0x38e07184431165038e0218061008a017c020805d0362160c45780e30d5e1ac417488a281c706c400288af0b5a227c35e88b7115e06c4027889b02021ee445d8ebf0ede0c3c29e88971b7e1ffc071851b157a005c1bb822d07f2145229ec4a70b4614f22d6c07f0102191438c453d8ede1db453e830f0a2e221c510887a85d3177c2ed4101820222cc45785ad116e0d447f141018c6e14f405082e900f601f42fa835105560c04080887a8beb0b541a882aa85d30ba444f453d8bea3ae445b42e98a5e14e429e85231126223c35d887a836306c4377428f993202520d8c8af0362089e11388b2836306c43b78d5d050629ac1878893113e226c441800710f506c60d886f7116506c6377828f05aa06c42f381e905d20b7c172887b110e220c1a88fb11e8609dc15589f3178a08d437286e70c5e3d0237bc6ef03d222bc37b8883113e179c3dc810b1e5222ec18a822f17fa1bec5be8fa110620a5a37bc8af113e0a3c16b888716fa1bd63dc80248ddf22dc35ec89f0f7e22ba35dca81112d18de45b85f58f7a227a147c443116617d4147851715610a3e0f481b10c8a0a3a2fac64500fe01ec6a78443116619d44578043008a017402f8061008206c420386451b8a223c2f3807f00f6020472184210bea0fac32186e10e31110e45782278f82227a0efc3cf09cd06c6338866f116619140d8888305ca423c44786bd116506c633788b30ce2223c32281b10d7a077a0d8c66f11660ba40d8887a83bf22bc31b88b283631aec33788b305aa0b7c44382771db22f14373863103ba077c3728009055e0ab40d8833b069a089c22186a88dcf179c3218fc3059d1b962f3863103ba077c0598009089a1a9235dc671111e19bc32283eb11661aec35ec539113d1aee03d8081084118de3b487bb0006356c45b43ad931e0eb44bf41bb84ee3baa012c1bb00490ce633e87d2804b009419c8777206d0ce64af8973134600948358cb9067118ce05c84e88c53261c3df898e838332b40e0462187ae13441f8461f8f4e3ab4380821684b31cdc12c4603873a09b45cd807500e22e2a2eec30d196d16b63df889e812709dc04988051b1d167e2a687748b23007c2bfc28320d515ee1e78f2309cd14de00f869d004a19f434e453182e218cc6d085728a071cec7858aec89ef2fb453b816701dd12563638a71102a12543c98dcd0cfe2c52262d1a10f2504ae0b88153029e04ac228809e897b02d42734141802617bc0a04481a0d21d2c81f44778482053c02d43f181761cf200ac43914d619d4064906b06a20fc400a80bc88eb0e1454644599132267221cc37920d5108e2f086150c2621b41ed83d10281107e6a18c7b0f410de6581867b004a35f453e8053039a350c80f86830f7218da104c5e10c421b1c6c4861316a60f6c1e8807511220502012c20906f219ec012881520d50f8e142873c86f308241158379122e009481b8d5d05061f321c3c277199a2d0a1bdc54715610de6104802507e241aa1b0c4f7199d082610481bb83760092104c20912e6268c4af898520d6282c19cc283135e26543ea8aa88577030445242099b3a257c4d1820912e641ac1418025132a1f542b08aa9135d082653d88dd12be0ce41f582bb11f626e432c8037134614ec10442bb85760cfe2a18a72867312bc2a189a312be237429d88fb1f2214440b38f2b09ce0ef44e3866b1c310aee257854306720aec7c8851102ce3cac720433985760c9625785431f2214440b383e2857723ec58588dd12be00dc4d1853b07d608266b289c6837735748354193816a13920c0c3d7050d058615d8b8682b7058400741418d4e1aac244845280c70cac1bd83790011011e62d8998804b0094835804700c626e402789a31b3a26145878d43045631344af40db8cf60f7454b81150fc1018e4e080471372013c4b989c711ba036c47d8063138e013c46e80db007623ec4d18d1712be15340a08ab1122d05064e388fb13820a2c24c90a5135d036e3bb8b7912be26145878bca80c726e457e8a7921c224c2023c04f132a25cc4e080470cee19bc03189ae81970c0c1a883990742056c72a817680c725cc6b488dd11f6268c4e38809122e0c0c55881d315fa2b044984047809e29f441d8d9b0eda26145878d430a2e471a012c4c3004a12f4535876f122e0c3c3e6402589860094023804f019219d40c94047938200944d785d5138e1ac44d184c3000613f431487bf139a018c47d8047190a24c44af867513721bbc10c817d03fd018e4e089c7004a26bc35886770d020cfc4dc4047935e17544e386b111f632144af86751372206448b82f10456074a012c9a3098619bc33d80c90c521f541048025122e367481540258cde19ec06482090c5240dc4dc8003138213f40be81ff043224c433e8083156100160c080db008e0094370800500c626144bb801f12ea1e943b681bb1b5e16847d085170a9a247c46580e1103a258403a8cad1ec615e42f581e116da22aa031c0631536036a031c0cb000a036c01286e100c63274476810d14d629f40ff8d631b5e24240a089650fea233a031c0630f7e032a0c8c98911a22b0449240cb808e0c940658190864b007c02789cc832300140c08047004a0644537881c83231b8401280db030200140c883250f4a1e9c0b480e100ea32b47b185eb15360782192c325000a060406d8063008e) (q (ReplayFast.packedGroup 6 0xf1215bc041056d071e02081c6832b0104013819486bf0104013835e8037009c020801a8743009c3e34313804e1f0a188c0270082278a174c0410fa10b7e16e87b111e90b5e2ba903e83f70cec0fd4141898e118c0a040f1859e03c416542bf82c633ba02fc4fd0626017a125d10f1289082e3b787710a8e1a1a06ec01f0415017e02f80dc83bf2d0c0ef4227812a144206cc351195e00b456d403180620c04289801f01b206dc1a880bd0f2a05d401641df81660ab20dbc767202506be3b38769190e062647a844f1351036618087670a9e03040158aea805b0e8411f8cae80572d0c39d80c103bd009e42d802710de1f0443540298cf210142a480d8804f00ac4318029109619d442d8027003e29ac42b88411ac6213c0038daf1071009e013885310b621dc2d3875d005a0624728884e831300ac43180291ac6212a014c02710a600a4016885b0a42062443b801f10ae129c0db84f28313009c429885b0a4200a401684f8804f00ac4318a9b0056218c6df884b0312217c013802d107a19940d785170a86376442741af8056218c6df884b0312217c33281af10722ac442082e317a906be01588631b7e212c0c4885f00de152c5df884510820c4441e82d70cca2f520c4c02b10c632e4435883d10b636fc539884b0a2e19ac6ff402b835e214c113802b0ec621146e5885b107206240298a23109620f429d86591bfe21aa0c4c22700561d8c422885f031220f4326824b05aa0bc45ea88408497089c015875b10ee216c00f8857035e214c54a8771109e151c2bc8aa910950626113802b10b606bc4298763108a372c01682fb107e21ac54a84551096124c5f4884e8057089c0d788530056062442f864b0c9a212c1f4883c831306bc4298227005619146cd884f004e00a4029876f0eda212c16a85170a96196441c883d180e38fc420402b835e214c113802b005a18942e885d70ba6219c42f81890c4e1b8412588770dd221aa125c7a70f4a41cc28d422790de21ac3e0885a83db0cec13c8bf30496146a0d7c1af10ae129c3b08029005a13ec0dbc5a310b506c61ba85b4835f1d84014802d003e21dc0d7886f10b6148c3fc41af803e21dc141886b0f6221ca0b7c5e50bc612f2045c047121101ee31c89b5011626f2030c9610af225da02fccf30f16264a02ecb071211011633b80438bce1bec31d8fb3057d0106457804111761ee444f404180f621fc22188b30d7a22dc457830d0ede1a04447805d00be010c0308041008a05bc5848c8f080e174c3b885170c8a06bc5bc822f1126198c2c141afa2f205be22188b300f62a6c43f41258e6e0eca080c35709d20f7c1eb8e170f3d038e22f8de4810306bc3ca407f84fe3d9a03ec27706a2414203dc07b115d019e13b806680f7089c03d816f117501ee35e88b700f6224c03f80c91136128400181b1111e017402f804300c201040228b09115e194c0f4811b104a222c441878b01c6228c2b085830432221c03e8a7880f7227c0d8888f00ba017c02180610082011403f8b09115e07a403d808110f6345c35c889681031544559812480f704040d8888f00f614846ce889680f706c402e805f00860184020804500fe2c24457865322f215440d8888f00ba017c02180610082011403f8b09115e194c03d8081095e390c21083bd07d61f84082c511020a1dc2080c1b1111e017402f804300c20104022807f161222bc329887b0a76345c44b8543020106c602e805f00860184020804500fe2c2435e88b7115e194c0f4889f02de22ec6ac822b104a21ec44182e30362201c5b041b18006367c449416f913e1ee445741019c861f5c8bc407d80fe01ec03e851722f2152c2a1887b11260b8c62140e380ba017c02180610082011403f8b81161101fe457822701c61ce40218061008a017c020805d0362160c08088af000a01fc04081b6820307a4080803b03da22bc335865f111e228c241849905d104061878daf111e22bc33581ed11060404071873903d201fc03d8b611c3a19bc2a5816f03e106de0db871883db22bc0f68226845b0f3c27141ed915e038c39c804300c2011402f804100ba06c42c181e900fe020400281b70e3219143358387111d06de35786b10d66228c45b866f0fdd0406071810111660b540218061008a017c020805d0362160c3b78f11080e22bc00286b10b59040617282df110609dc44340e380860184022805f008201740d8858301c6063c08084070baa06dc45988af0d6227e20dbc043008a017402f80610082040420380e3031e06dc0f68dc4836f010c030804500be010402e81b10b060404203807f010206dc32288af000a1ac438c41b78086011402e805f00c201040808407036e07b632f88ae836f0b5408080e3031e07a403f807b03da06f411685eb0bd206dc66c87030166299443d82dd110d08b616a87730a2e04040f4807b010218fc41a83eb0842223c62c8aab10f60b8c16e888308ea221a080c0e3031e04044478443116622bc3358dc505aa3c42080c10101c619c42ef818f03d208b44598d730c7e096c53e8850845b22bc33885df0cd201fc03d863f037a07b2080c1e908061014457822d05d2040445942e99126225c03e808108721e746ac889f0af2168c28c85ce845b08b46b188b2845b22bc201810181c6063c334807f00f637140f682d505be06f444383850595) (ReplayFast.packedGroup 6 0xd601985df0006184c08b86170da231a4765809b006a13a204dc5df027612cc0bd8d631aed00d623b879680670cf401990ef0bbe420c21e8003006a12bc3d6857501360f7c54487970343165454e84508137000c30981170c2e2a74634817f0c6500d619e803321de177c8418003006a06841eb809b1fe5068619e8033210643bc00185df0c26045c54e8c69160100d687785df2106000c496803503420f741ef83d709b213846bb8221088202e20d0c4830006184c54e80bf099500d6496908321de120c00185df006a04ec04d81170c2e31a40d1817b09d61fb42a784ca8137000c1ef84d50b7100d649690ef0bbe420c001873d013600d40c2817f155e35da04dc00309fe444a01ac5df0e7a000c04d81a109d20f7c54481a1006a1e6454e817502a9068600185df0b26165454e8ae4806b120c2654033800600cc01a87390bd601ae2f4806b0319049e0d0800300d6385c09382b083431cdc001859309d213941ec8558831b091475c8af505fe049e7ab81b4806b00cc19e8003006a06840c681a51302049c0d58a48834b13b419e8033006a09dc0d08483031a2d0c00187210e3645cc63481ab070e3c848338a6c83432d0c39d843d0006164c1e984e909c614242b780c118e106360198e1703420acc01a833d0e420c0417f818c8343000c061805b006a0a6c0608b430e7600cc19e843d0e420634036826b15f20844270856f0079063646c8277125a0e1c09383e50a7900d601980030e7a00d40c68e170562135c564418d806a0a8419e80030e7a12bc4c0813b00661c8c38d8593031a06f40e881dd11ee24b40d084eb018215920d0c00309a63ae20c6c0030e7a04ec01a833d006609144d5818d1f12270c31e86e104261c743668691137900d615080030e7a12bc259813b006606840bd81a50c7e35dc63484a309d6030406182a90076016c01a846b0875128e1f58003067a12bc4c087210e36176a150c33d00061cf425784b3027600cc12289ab02020ef426a82a1031e05ec6bb83d915f21abc2fd42a18006136475c803393e2177c19e843d00061c8438d803309461cec5a1812711420f5c4c083eb0c2e0a6415088a50bb7145c24184f08947000c39e813b094613640d483df21a1132e4c08721099623622c4cf890005132e6758a208203162408084cb153a000c120c5951fd10406080858909960cf432289c30fde191400185df0f261e544da8c690ca209046f3895a8203162426580030202162465c85da86970384004834b0f51176e00184cb0c8a16244038d9b0eda2ad42ef87ed03e60f7c26d85b995121e5a0d3c4eb09ce31a40d3813a81b7036c24c45898c8a0cf4001858921de16e45378afa8b7316e44d485db12a6194454d89a48bb71f3c00145b9800619143a789110cba29bc48045ad9582267a2c4c4cb067a16242d68c87138516b62c4842b13a116263228003109a15345b68afa8b0704ec25781dd024915d620588a08997132c809453d930213ee2418a208997132c3a586450006213428b85430aa213ea298c7b3004913ee3908a6b14fa242448288c111fa2c1c51044f992a219644cc44cb8c8a0cf44e4876d067a272426589b7000615344ae86511389132e19e89c90006132c4d6884d0a9a257432e90dc89970cf44e484b9000623e4539854d12ba19ac4e2433d867a06da1c1c3830f6d131e30c8e270c35128e0018737027606a430b449b80061cdc7bf813a890b17846c48618867b0cf400181010e8a24243a2833d06d609160018101848a000c1ab81010f35114600184498f261e542c98a8886d71f0448842459c2e0f7c368824482032a7400187810186040216bc74105ad0cf63a089a905af1f044cb42658bde1aaa122c0030f020d5c47184e88203040430884e8846712b425b418b826e14c209ac5e30bca02ca080cf7101860402034c45f00d104ce06b80fc8257126c36a8472823304ac0098245026a01c4258801f06d6132c0c587cb0e72046413f8b2122ae12142c58589067a435411982d702e60564099851504ca0e621cbc9bd121e0b6c4944265971a0c342a6876b05da099216bc36b026a0464590858921aa0b5c8ab411983160dac265812b002604d4258815d08923824298844509d2138c2638f6f21aa01541198f2302320e5a224c15d06d604d47af858921aa0b5e11985b884cb0b5c5f2418b86d604ac09a84b108a238243968f5f043e4352095c1350256455c142836b1cc104ae0c58285096205a40b38265025638220c5c4b1050a01cc45e8169026a0ccc0c584a2825704d41968e6108921184095805a848b091434e44c7802601c42588f5f0452382415e84451edd091609a80710962012c1228f5f22ae38240b484c709d213cc222845100b608a40a782bc89e7012c14384a2898f12c41eb82872009091609a84b1048a0f5c14282870d1a3982122c4b1009604d41b58e610e7209e408b867d228e1864122888c824703a40918f54897b05c409b85728907267c4c0902d0b46007c4c844759a8e23dc8ef892c8273154409c44238296108a227c96515822322221c905094e241a203cd5d000a1e82202c6e915b90ece6c3867d0ac108c6644896883e3164c6348a890da61e520f7c1c5006e0b740f781f1194208c41d943f986260ba21e2c8c912c239c44a54041894e2ec2013c02700821b121d9c0270082))))) (q (q (q (ReplayFast.packedGroup 6 0x40608081a102ca00ac00080030e4207543a382210f7e1ec4012822f1332233c4cb8977100e39c44a841d58056059408081e90342000421e80030e42236c4db81d51562145c2a1854d22aa36644c141d5936e0ad40018f650bc2052c40386a50d561c2c43684af045e186439e8ce5163e2e1a080c16500560004080871f000a075411087bf198e43844cc422180061c7c86e809b1366201c55889590a8639ac1c741f7934a1d1c4db41d59d6226da0d0c02b061e000c4f2802a816b068405a85e3143106862a88309044105960018d5d02c9062e4a785a312a10596000802b02ca06840688cff009e000c2288d6900d60dcc0c541a180560594068800100062de46cd87310d0e146c115845106ea3e7463987a71a7209441ce418d9ed21e4a0c5c289034606920b2c02b004a0344001845100d60a6c3dc81a480d735a4035413381ee256429d904282570af42e3412781b6150c2578aef1b3636ac5c38acf163d036e5bc849901b600ea087c10f07ae1cba087c4af0e5e418c42a410b81760b4a015c33d005643bc84180d1800611441208a9c806704ec274402b800600ac4f88f8900660bfc061cac9075e1c3a019c003005627c40198ac900db1cfc09d4033867a23dc01589f1000226d400180330e720d4463389c300da11446b6870f05d64384496406d80562b244f840518b7a3b3a019cc1d067a270c001802b13e20cf400089b511ee00cc371810b137900ce19e892d000226d4080871f1d6100ae122901280470164673400180560cf4000802321de3fac841402b80460cf40008003210606848774023800200cc3378f650cea000c6b4802b004629e40288289095e10fc5a440519eca000c6b481a50506068a011c02b006619bc0008003034a0a6c3b580230c5a0b2c1b986f4805700cc33780011eca000c6ae845118e635a40d286750e721cec015876b00463fcc791870f09d21e5c1e98a888057000c7b28d691aba29e401591130e76000c7598c7309ce0214048402b9eca0a6c08d86f480470694001854305123d9414180031ad2068a000c033087a000c015806d000219bc33a876b0cee150c01a802300a21ebc0b2406b81962b2411f8c6880a32d0c3b5866f0cee07dc2a18ebf013201443218fa10f4a10242e54051968618bc382850906960f4c1bb834d08ca1ea2011c0030a8600d40fb873d0ea228ec26884cf09a62b2415682af069a08d40b280230daa1bec506402384ca11cc0958d23157500060158033087a000c00084af0316008c5a188a10a1227c426d83d322e5008e0018001095e43d43d6873d00d627c2000c33d00da2364415802b0a2e18740018981004604ec0bc85590832120c390871b09ea13c40688000804701b4015843d0006008c26f80510e7a2d0c2b785588047030c122806d004609dc39e85eb0bd2049c036802b006619e42ac402380da00ac2ac833d130201b4061802b0066000c21680230521030e036802b006627c4338855880db00ac0018551202600ac00185510a9e00cc12280c30d160d4403687988187091400180c10b2631a470b81d4805700cc0018ab10186091408780c102663bb42c98c691c2e063401581d58d160c147fb418d8186000c08781331dda164c70b8c668267030c122810f0006030409d84b31ef631a4275813307b245ca099ceb30b11043e5588033067a000c0878981095e062c288813304ee3f12099c03315620cf40878981000612bc0c580c3048a04cc5a4418b8c562d42099c00301862ac419e810f130213dc5f68a7702ce3cac58f818c821f2ac42768ceb031613b40618ab100660cf400181d504f20d1c158862d0266043c1be8569157d0ac619e8ab1125a13b446c872109f50a4619e892d1322236419e85ac83ab0cf4558843d018607544c8818b0e362fbc4cf41d58006162c896418b867a2ac446c80330006033406b892d04ee18b47e44133800612c42c5908913fe286c2f585e90315030e558833d000627c415888d90716075439d813b0352030c14890d081870cf400184af130227c409d81a90e7600cc338895b0ce623dc01b85df0142030c26c849b1bb604cc496862d0c160aec07e82d505560b2c19d836f1f090aee0668fc882670b7409941d5867a2ac401989f10ce2256c33988f70562236401b838b000630840ea892d13020b7406b8c0900061394273846d07ae183c5e442b1956227c4001830104410a4600183df09d611c424d422181820aec750813a82cb00942e4872102ca1d1c46d895d208a14a42b5416591a224944a990271a4100d640d8165027500ce0198a6b006906ae4d0874b121100d601a8f650bbe00cc0018221056206ac1588033006a08847b285df00060a440f983d707ca128c04c844103c1128e001858307e1110608f8a3287cb01d40388e968563000c6cd80328553026439e4221806a0882150cd9b0005088625c8f64842323e43a588de8357201c3f6409b938a1d2c4884035806600d40d582110442026a14dc9110e9e26a20d1c21303460644560874f118109f6477874f11bd026e00181a51b360a240d1858101350886001883b0065084e483874f13110846535803283bb09f44bf41b580ea1cf404c8834835729f401941a5932e1d3c48441a3924a1d3c47e409b83221d3c5024035800600d4019809b09b61db204dc003006a0f7c2ef8b010441) (ReplayFast.packedGroup 6 0x2d9c7488da91a9a11ec1e180a1014a02b449080d52172071c0c78bae8377145c29a84cd129d045e05780791312045c5d9894e822f1a0454c4089822e184c21d808916361b6a044c613087610dc3648e1a80f332e447581f70422253c03c898b0cb208840dd85e1011208bc4ba83f3048224840e282c301c33e84352848701c109061178bfd06e6187a0ddc07903ee06ec0e98920844307dc18a81bb15ee24820ddc98d0422253c65c88eb00f2262c32c81f7037607143b1890714d60a943028c5680f3084403c419f8cde177c0e080998cde29f45358a730bbe32e475f87ff033e1e3c0f0809903e6134451941bb837618a44c941bb851608440fb8cb90ece06ac0dd421183ee32e44038d7d00a619ec0018963039a23344ba8a6b14fa241c490827104222054160898d1d22317c2d0898b15761ea458b837717a108464b184ab172d07de3bc802480f332e43378a6b14fa3c4418788cd1242241c2ef80791b3625d451c87ec80f332e43378a6b14fa3c4416a830f120e248413888cd0bbe258c10d80c5149a063c03c41bb9316263c4758991032a26340dd81d386e62bdc53c87a719fe146c282825b0fb506ee87089208357177c3378a731d7e29f40cf81f303c20264212801314621b4426883e0833f177c33787ed0c7e146c58b41959ab60eca077c509050901ee03a807101c1006e3ca879700f63afc07784831302065400d8a9d0da616540a6896f01e224b40cf87a3096e180c1859076833f007c7d080e109163fe45fa8f7681e30dcc25b82f30c05006e03d81951d7e03bc00d89bd0f2e1e54238801f18e6384436c80bd047e369c67787a706da251475f80ef032a33bc3d383731452007c4c88981094e120c0cf83af11b233ac078419f93561e1c5e18912832b2aec3e440ef957a3d543e4407b803626f43cb8795003e26d40ca836d06ea0dcc89f824b00f603bc7aa8b17033e31cc29380bc833f175c00f89910f0e034454e859514a225ba077c7970f2a006c0ca836d06e6092c89f89bd136a175c00f89910f0e260425380ef01a21cd2077c7970f2a006c0ca89bd136a175c1b6801f13222604253807b06e6092c89f878718e602f41d790ef0e6901ee3cb8795003606541b9892d003e264446c807b090626046758be280f71e543cb801b00f606541bb837306ea007c7aa8b1701dd01ee0ca836d06e624b400f899101a22a742ca807a81df1e5463980bd095e145458f80ef0d0a2d7a03dc96f094201ea0cac4b7137a270c4da86e30bae065448982eb05fe24b41c988f6832b12dc00f8991137a1e1c23881951356034454e86d30b2a05344b7839d0942067c1799048833f45644da4195936a1abc2f98c730db208fc2da819502ee0c2c8df41959f82369c3d5413f803e4354195819f10d1006e3cb85770f2a1abc6ae8a71141e26ac09f814d0036244c0d089d1136a25bc4cf81ab005e2e8c0ca41ab803e2644250839b136a174c39287c511ee0c2c46c4195939e12940ca41a1983e36d41b691dd02cb121c24582008037007c4c88d5d12de12843cb8a0f02a204fc53889ab0aee1e5435789c303762ff400d89b50bce10ac37d916d183e3e8414b8bf50b89006e4b780030ba6191c2fb83c30792295c0c782b306020bfc1a288d911ee1324052801a82bf05441ac82ac82b3177c376861481e3288449640eb8f7e2562065c15905990236178807d0196080c0e9403d9af20092015cbd3170d00060018001005605940d08211011a3d9401e86b912ba236c4d0853b03ee1c842e480eb208a0eda075c95d11b6268429d801f035500f60b2808d007a03ac0158001042206843a389530e8e23447b281f7000603c401289970a76057c35c85c882bf1c848a140f191a23d9417881f700061c8400f8997152a14ec0af85c881d724943a3892e811b00f4046816501374064497408d834200ac000843d000602342f29063095e026c0a586ab03060bdc14080f08137000c015808d20c612bc25882110342059400080eb01360bc475084d30ee1026e110809a811b00ac17b808c84431d2c82540eb8e42236c4db895d13061274768408d8006000401581a1042203ac0b2808d0cfa381c19c84810bc2052c310861283571c84087c9b712ba260c24e83b6811b000c000802b03420844075813b02ca10f404685e31142307439e89ff082a01d42468d2f090102360d08003000200ac10880eb01763b8c066813b07e2023408783b916e9043e28b821102ca000439081ab021e1d2c4868b071ced043e108816500021c8438d8b4e811b000c09d8773021e02ec1f88dab1dc60a340468258821f000c2f183d7183a2202075c13b0a86043c70380eb0bc60f5c60e8aee81d702ec0758ee2842300ac0018807005600f40b28211125e000c2a68ab31ec90846001802b0a9a00f40b2874704223d9455989248423201c001410187ba10dc21d847f1e0639bc78d403d82ca00ac001803d1eca201c01e81a100021c84110874b121a230448081011ce22412080c03d005605947b28101042219f41504221800600ac110803d0a8605947b281010bba0842110c16512ba00044db81a111b61c844c1915518d507562368e3b064900f60b2802b060600f449e906b02ca26840d088db0056000c00f8993152a2b042e4403d80560c0c0018101056a06840b2800110f200f45b586f111f1)) (q (ReplayFast.packedGroup 6 0x3414117800503dd094e2618455003e261c25084c31586000c51641ef997223b402989511b3a233c26184550afa128400181ef0992248c5158ab301062dd2122cedf00aa3302120c9091202240c5c1890a8477115446388c911a22d6c62988ce8157195c1a080aa8443230c48d8ed1124d08561a1890e842726944788ef1136507ae0e28ad103d50006000906a842338b4771420d803e179c37d863d0c76100c1ff8b7f039f094c68e4001839e000400f820d125e2dd43b68d530a8e153446d84ab2389083600f8079039e00044d0876d0a8e154c66541cf800219d434089b711f227140e7892f041a43844df420f8ba63ac2106c1cf125e268400f8079045e12744c1820d0ee20c3c670420d8002073c497854d0aa640c44b841cf8002043e33a86810cf60bdc105805f9406090418a400192ba043c02f89ad000218740e7822f20f207dc430897083ef2a546cd81dd861a1a1a0e7c10f0002257446d801f00f212745928982800326dc0e789c512ba043c02f89ad11b6077427e89bf000a41e43bd868f00022a6c4d6865d134214ec00f80790bf2302c5358303152a12744c184a714421afc497863100cd07b671e839a83bb073c087805f11b6257402288f9006e27144d6865d134214ec393842107d637dc0de80d511f22454605850a839f2574087805f1342236c29d801f000612ac2548970821f25744d0801f1ad20c3c00184ab12e214b408789b71e2212a2087c01f00f235a44b884a112ba2684296861d1b3a043a02fc8db138a32e447c895d1342007c03c81cf122a29ac57180ad06062ac402f89b703fe345c4c1822f152a020c4df800312e224bc2508218839f26844ae88db0a7632e447c89c50cd61c9c14581dd136e345c4c181cf1b363c9c49941dd9342007c03c81dd000e25c20eeccb911f225744e2866b0e4e2b8c33785df13420cfc4c187ed0a4207cc1de8d691b46236a0e7c9a1003e01e4255864f12e1071e49d88d6837f01c41c087ca837709ec78541b7a046177c3378c32816307744ce4095828a0252054c0a901620fe20cec0c9096229520b7c99902de25ea0c7c99b12fa05be2d385a3004a007c03c412f8f1a41ac1c785a10f523ccc2d083730ae20d7418a801f00f2168c4cd812f133205bc0c5899d21c223b463a868114d606fa0b7c3151336007c03c84a707e63ad463580f6825f16841ba837715760022090c3770429038e82390ee8063145c3b389d3139e33ac7ba85230062265c1ee81b7034e02fc54e80e31bca05bc2c9861908ee1e52071c1a709ae1e4a018cf750a46267401887bb142500c67ba8523133a038c0f480310be61d9c4e78d5d1819038e7ba85230a2e274c3b389cf19d623b407183d90242063a078c73709c9038e3b3901302421d9c67589cf1eea148c47680f10a2e13ac05f805b025e266c4e980e3132e00e43a9899d0cb606742358cf108760fac33c8bcf133106767ba852311da03c43c9412f9eea148c28b8767139e23b40788ceb1e6e284c0ce84eb017e04ba0cec1211eea148c28b89d30ece273c4768ceb07b2063e02d80bf02ea0c2c65e41219eea148c4768121036d04be4f98792824303c41a9879681e31d9c675830b0ece273c0788c69202503c628b89d30ece273c6758121006233a47ba85230ea609ac4ce818f133216a4078867f0d3a265c0118353033a248c09783f70dd617fa0cec35304d61e44289412f9332205c13882db1aba0e6450f835d0bb20ada078c039025e01d407883b4831f09ac02c80390ea619e449b818f19f6248c0de84e104e20b6c1ad4121817e053465e40318ece33ac01889d281e300e417c80f100b622141e7818f039e459c090418f841a08ec10740f187b2125c21d40a39b861a1c6a9407983ee18a44c98987014601e44c4818f1aba3544117831512c615dc4ba81cd0b4203c42568a89146a14741208a5b1242253c744822b119903c60fb818f062a168411789750c52264c6a88d5d12c6028c4c38795017a1b3c0a680f1005a248418786fe831f028c4758079131207dc314899301f620dc4834117866e1e5207dca6300d6029406e40d5862a29ac55880ad0a9a1a1c6da837702ca172a056c303151e2fcc0f682bf021902ae17b8aa706ce0a3c7eb40a586060d4406c8ec5029a02f2051c0ab131e028c4b180a50aee01e44c4830d0ede3544340898d1162253a055c0a309560292051c0a3153e2332051c9870f9e253c54d898b01460c1c54a898f12ea02b401280ab0dc22f343d285a106e644e449040ab80f23a644c440a380f2262454d898b0f9e253c05182fb152a263c4ba80ad004a0dcc5e68e98814701e4109890713121f3c4a78a9b1316192c2e989870a7603e40528577102624844c7802b12ea067422d8c0f077a0f0406a80a1014602ac27482e9027605e418940d585b2173407d402b9d9600ac61d40ad80f2262460c830d0159029654c8677131602944b187cf129e01e44c4898f0cba0c3454a897507e630643148025132635744c681d31e922482056c767129e308c3ba40a5814a233463a894f131e261c03c89890e123aac4c58bd712e902964c38117120e364c4c786f5022e241c05285a10c52264c5b6831513f502964c586291326263c03c8989022e241c0dd83070e9a02944ba8c93129e0f1c5ae86af14c5029632385d30e9a204c24f876118ca) (q (ReplayFast.packedGroup 6 0x3afc55d82a283e30d041b68bf30f4e27f4677413f868235741b68a3f0f2a31a42c98595047204fa0dfcba317fa09320d9c6c714e22a2451a83db0909069e0f88fea82d31be48d44129993e11840b1800f828a003a093c163037d04561b9865502ce055a03cc98f130e01e43e08990817304ec11680b8812b0ef45ae406384fe018c04a8332820f09740b4848f0011040e1b481028127024c07483170b763efc5768d2b0a290226022800080d319c42ef8ac707ba2c140448f1b0a9a069c09380690d8e041c08a8b8d0df623fc41981f4822b19c42ef8ac700d21b1c0448f1b0a9a2e3433885df158e01a40448f1b0a9a1a740d3812714361bec094875510fa04542798d2e80d3022403488ff020f19c41ee81a7160a0ffc08381f9089504560d3867107ba2c141ff810703f21902034c1a707ba2fe409386710bbe2b1c4548f5100d2045425a8dd2834f19c42ef8089034e0e1c39e410781120f7433885df158e041c2b7847d1cf1069e33885df07ba2c146c8817f022b177c39e808987ba22a43388b050bbe2b1c22f820b03663b740448115034e13ac4038f510df62e3208ac4cf0ce2177c5638fe90a9a404a044c4d308be0f7433885df158e022410e86d1007633ea044c4d308be19c41ee85df011200ec08a88752025082e1ee813b03522c12093c5e505c102e609d84e309ca0f6405c805a814f04641338285026e0ccc74182230011026e491809918f224b204cc09b0132249c05382210a9a049c492820b11c23574558872b0ff908864958923024e029c04c89270416238411e88c312361a1c68b8d9b123d049e04d80a70132249c11e820b00762384461892b1246080448d8d17123e00ac1ab8126840312642a683dd06ae1e0427140a7848a0264105891d008a24bc11e80c9014e2484250882508b9026649589230402082c80b87b9125e24c41bb87a902ba026418180d88133248c3dc89310402405c4978fa10df624a41bb82831242082c470823d118623f440489250132358c003891c8403082c470892b202e24bc110828312461ee4498834b02361c1455d8487091608046b98929124a03ec4a3422192563b04684892284172a6c4918221041624ba110c25916f208841418b38844309645bc857104b22de448f823d061a167c1104259923a08f4493830d19721dc43b789250d02091448d855510c208bc395423d9ad2000c48e8045125e0c3c11e89250ee2145c2a9854b12360f1c14180a720010916498892b0f72248a11ec30f10ea246c48e87711e22152c493857110ba247a0abc15715ed087654e80bf034d08364eb828683df0acc15582451685076e2ef866f03b5017e07688d713520d9447a404583de09941bd805f04b224ac11e89b30ec609940f7821d008a2a1c47a8ab5038a08bc0028c571375011612c8045043a007c106807884a7056c19842199236255410c895681c30c540a585e101c233bc3d18173010507be0f780450f7e24420f7c1ef043a007c03c80451b3a001c28341ef84a6017c097828103de0a0410e801f00f2001c0224191832225e2140c05f047a407410e801f00f21df425087491186234c460827105020a2e59d88d0850332e446088cb047a234c02f88c3203a04bc10e801f00f21df425080450e923abc468827b0bae23540518b89118d09ee00f80790942230c5d888c0847b08f4132c12f04a6017c02284c30f7e30ba11ec29f0439020e187839f073608f45cd40778c023fd202fc25300bd01be03782fd19de354c3188fda80bf017c10e808304f601dc13287aa84f73e9428d40778e0a1c1c7d78383001231847d58aed00ee12fc28a426587062ee42068aed05921452041c05f09860bdc53c8f830aa9017e10e808304a6130c53c805f0aa909663df804484a701143df80ec80bf3b9402f408394f2020c10e854714fa2bdc343851b0a0a0e92041cd9d1972011410e850714fa01fc53c80830f7e244465a82e311e902be48080af118d08762988044841b1d244ec420b8f7e24aa0f7c9051d2223f2022c78d008a41aa051c01f0cf6108a022c04504ca007c2618ac3008a09640f7404583de130c3c680450d0219d4739820d0416248c1788277158a019c05183608417083426181ef008a19d4064807909421a04558830304163e4c28b8b11025e2e42106c1ef008a19d44cb89990ba61a044768645133a1b043928908808b26744cb86c103de130c02280c913322b0c2e9864714d6242439288ed18ea438c4678b97162101160f780450a8e2c442a98253119e04bc74840458f1a41ac10e84c304d62b0c13d812f12ee26740f78923008a083445a89411a2a1982106c1ef1daa31d45ca4045808a083213dcdbf03dd094e53e892283df130c0f789eb04a61d244ce826b15861ec44d1822f1b024002135c78d079907be13581ee84a707bc129826b84ca40e2129c2531336265c2ea84bb098627ac6c089510e9209ac2188e3111d909ae26187491586320a129cd9d03df1e340f783cd00f107be4ce82531212396c3a484c309421ec44d18ab114d602b42aa81ff045e266c51b866f03de266410c892284a70a2c129903880ff043417b841d00fe2a9c2478bac84cb35f44a8830f0986007c6ce8f111b0207344bb812f076e266212cc67b00a629ac61f41ef8f1a07bc25c88ec83df38e44a8866b0986205c4cc80c9130e) (ReplayFast.packedGroup 6 0x275440182790676334c827823517ba0cac0fd80c7028600440ad80b2808332cc020817d0046285c4f986cf011e13142bb85b3029a051c02b873d06622bb434b810d100601fc0128943195e0c3c3dc8c3e80af27cc26281470d8e285c03f873b01721a5c197825d017e039c0558073091e123402b40ab8d2e1a54142802310061c4409580aa81cf008c4018079017227cc2628147142e1a5c19780bf004a1e0c1ae86e100fe107a05fc70104c902e64f984c5004616cc0208a17011e0a142cd83230206113435640ab8e76102c4f683270a11023e39c823c80af143428a854b163d01060208a1713e614ac0a384c48083008c401822502821e4a011c1b90156008c09d84b10252000418a903880470104055881100ae02e414283e3025a04dc098869f18a20cac011808f0b2641aa047cf6d0b39008e40880b900ae023c1f180f1004604dc020813118a201e403f8099037204e205cc057015634342f68329017e1aac1d580b91a52380205cc0571a1a0ca42f680bf0d560eac2238811017209e411081b90b3902fe02b8d0d065202ac05f8d2908e227cc000826b0b3902fe686827900ae02fc27484e302861ed205fc3d307ae039c02d823f01de02fc27240ef9a1a015c18f80ab0aa20c6a073c05503721b7a02bc0410156087c686827900ae1a5c19784ad01ce0f4c86a40e789d2138c0a787b480af02ac020821f1a1a204402b80e701e6139c27481b901dd03ce1e9810500b503be2a680b90002008c686804109b6167422380ef091a105437d903881cf02ac020821f00ae02fe68682791ad23c8a05cc1191401029e3d9800080af02ac020821f0bda2044011807f0172053c0a880bf02920cbc053879901e6088c35080e7079e0f5c26f805681cf02ac020821f1a1a008c0778cdd091a153420a80090df6052a05cc0ab0082087c05c83ab0d4234a427440b98156010410f8d0d0bda008c355831d01721534073851d18a21c0420a850909b605540ae87a881cf008c03f80ab0082087c2f680b90aa203cc40886ab023201e4686831d220202642e080e70f3204e600080250a2e2f9409c88ac81cf136c0a680ef02d6123412a40b98156010410f805519ba139410683cf18d2015e00090390a3a1dc40ee876c80470104055807f095e204401180b900ae04b410f4057895e150c66e80570bda0f3c1eb83ab07520c9488085110a1a0b1c20b80e7091e171a05cc023095e204402080ab0172016c12c81810326087e1428bc107c5064e25780b900b6096468682791b3a3c8a0c0c08f1a1a17b4223913c8173008c25788110a8602ac10f80b909c630ec14081058e720a141d58e66817302ac2578543004602e41a4821f00b20414730828514021672082c0ab095e150c01180b90692087c02c8811063e099c2ce40b9843e0cac1978739050a399c50083b1044d008e2578543008202ac34982870d2e3e7460183e3065e02e402d89f3020a008c2738d9d1c05008e2a184af075214342b18022820b150c25784e318760ea40828e02817301546948648808302ac03f86d70276060410f80410e720a1405c854303260a1c02d8cdd079e0f5c1d48d9d06490a1e238871483271a944ef844719ba016a0a5c5c102d502e60c0804106520a1413c873901561b5c08c8223027601fc6ae810d0b8202e42a880f30326137c7918057029205ac004844d0d4a03bc204814b19bd064e03f80410e7202ac36b813b0302087c08c828501721544079810d0b820ca4111819309d20a1c3528447089a016c6988254850f02ac36b813b032613a403f80410e72060410f8119050a02e42a880f3021a17046ae832904461a6c23880ef00b605340b580090812052c66d419380820a146ae8b2a8173357459584e319ee11c423186a4808302ac36b81810232088c10f813b00fe34343a88ad70bce1a8c143832d051a064c02084e309ca02e46008467221200ac209810d051e1704248816b04a901066ae80ab0dae060408c87510bce0a1c2e8813b15ae0434020413981ae04e2020c543000201fc80e8079015602644f78f650efa2f9402086c2851f0e543b8428d8302087c6348001021a40e2143c18101561b5c3a885e70d4604ec68681190446087c096808f0262016c0048259051a11b423484e70a9a0a1a146c0ab0dae1d442f3813b1a1a023c0c0821f025a016c12c822302620024351811901e213a42a68467050f104c24887a70b810466111821f02323e6c7af8009090e3a0c25e8329074d060605586d70302099c39c855f0509099e68681370665060605586d70302099c140cd0d011e0cca133c267030202ac36b813b0e7209e414286ad0756138c2a88f231c062252133c0ab1a520a0413389f30b39099e7b787f283030604133828188e2118c3544267815606046948266830302ac36b813b09ca13a42a6818115a9099e05586d70276099c1f18f411656167427442678156016c36b813b0e7217843ec859d01e213a42a68ad484cb0e041bf825481570db46ae80aa84b3150c72040aba072000203fc07f0155064e09d8551032502ae81c80aa84a70004126c0450fd5091622c896c847b17b434c812d066102ae055800080c301843e2422d84a60caa110c4e30f6a13a210ec5f10ea108460ff8944841700944e541f985de09dc70b85fd0fb904d62f285df026a459c177821083eb)))) (q (q (ReplayFast.packedGroup 6 0x932046c6750132009401e8283045606643b681cd1a861a0c3dc8b911625022e02f822b0192350c012801503fe02641b18c7b01e61e8420287e480ff032464640699962258202fd16b1b7e009483780990a8e3c5c5588cc500be1ee448488ed132e066c0f5899880bf017c488403d807a01a42a6807f01162ac46df8025012a00043d9808c812b36fc012854d002a07fc1418d5d16f2036c53c8079011a026483785a50426147c61c408b9ac601fc2a68be51aba29e478b887080ff153400a81ff15621dc4871880705aa01fc482897f11d225e452f8001101235744be407f8a9a1db43228d63100e438c5588a79013208bc002821300fe02ac47a407f8a9a2ac487188071ac608bc109807f04fa23bc47986b1012a15348718ab1100e23bc53c80991ad2358c11782130ec60014257876d0c8a337427388230d9501fe2a68a7901322ac487188071ac608bc1098c2d000a1db43228eb080d300f44a6810d12a2256403f81a70e6225240fb403d807a25446b1854d09da03cc3b882f7061a0c0c187803b00d2023400f8079094e26744cc88ed132e0694484808b0336357455b8000811b15343b882f701320c344ce899911da39cc8708d5d133500f601e808d0a9a29e2046c03d05ee02fc6ae8d691aea29f404680eb03a604366e4802481d724044ac8a9b1e22159a05fc0eb000100f66b4809909da00540ff8767023200ec01e854d017e0a0c6ae820115621dc46b182d5023e0d741b1810c823f01e404c801503fe09d427689431002289c560811b917e202446840bf813213b400080bf003e01e4082c7bf038d035e2e988d2817f000400a81ff004a1fdc06b82df1af100f604c81190eca239405f88c701ae0b740828015007a07fa08cc30d0b3e02fc46380d717e2164403c41119aba27ea01ec01f0079043667f820a820b2fbc03c40f3802a07fc3b3878b0f0a03ca081c5d5098104063d291b70a3503ce03c801f041503c62eb84c081df23a44be8fd112fd034e05f80d3119502fe29080be81cf36040e689611a920eda069c53b1299031e00f8078817f149446340b98ec60a2a05ac23b00f102263b882d10aa9021e00a867b0411013e6b5838c809715dc5fb40238096008c02785430ee207dc18681a711da01fc47a404f804625344bf88e912ee0c346b4876f119601fc67f89fb06ba241416c804e80ff1efc000404f92fa25fc407801503fe1d8c13a82950572009e0e481cb0ca21d8c06780d3004e2f3a011c02300973574117838f0001008e0f482b5004600040028bdb03d2366c0d386868047012c27c899b000a008a025c2c5009635a4692404b838a1d8c07c82dd0a8600540ff8275156205845774023838a1d8c62b4015810e022403f80150096407401184fd009e046c2cd8005004a350c5964089816a16cc4ea8a3f011102d605a8087810e41aa05acf170aa20c3451f870f196502b61f3824e810f012c00a802306da33fa034c54d0cf60402025c04b00d2150c043808f800201148f040879006008c1f6406980d2012c00a8023010e013c0be8d9d068228fc2cd8cb3022e31a46368c73095e07dc11c808f0af608b410e408780d2012c00a8001008a021c4b68cbb12d2239c4b380ad215902ae10789a8810f021c835408f895e005403f8279050a2c7c28883fd07522bba043c4af0096005403f8bf31ad207dc2df8087050a2c7c0888510810f04345f9851b04ae35a41b680ad095e0ccc1958e0304b23dba034c0690a863c5a034c9d5008a00042d9817d100601e4025807f01320fa47558797066a090403c85b70475012e65c804b100601e40018015004613f403f800500d21284022800102fa20a42cd808b004a41f41ae8ba080d3012c00a802300fe0c8404c404b895e150c025801307ae14fc66e8069011e13fc043408f89ce016414380b4810f008c207859c80d3150c02584af07ae139c66e85e318063c8a025c4af009612bc03491090a86139c1428dab1b3501a62a184af002a293c288848b100e104200aca9b011e02ac35780b90bbe0054337807f00d224e41eb80bf050a021a05fc5df02b21fb41f281e0817302e405586af004633f43ca80008173008c05580b919fa0004357818d002902e605586af002a24e41ef8f6e815702ac337801500d2177c0478a9b036e12bc092811f03e5005e467801712a102ae54d8015004601fc6b1840f015612bc2a1882d1b3a41ac2cd8b49081a040a055ca9b002a358c57d8023011e1d9c055820b1052000405987bf128102ce48889bb135224fc47a40ab953600546b18afb011e008c03f80a392861ee44a0408f82fa0004056903880e722fc56088e8802f04bc4218976802b005c00a80450236000202bca5b12f1005e00a8045000205f4401802300fe2a6c6eb83410206045c2ef866f06f2086c0da8ea3002d005600a882d00833314012401580fe02644ea8041002a240c4b0880311ce008c4b5807912da20244b38d7d089d00560568014808301040be80ad000232fc012404180fe2754473802312d6240c0ed8967101225b2011c0230082000402289d511ce01cc047896700ae240c598896c811f028c0478024814701fc04c80730c3a010400080450046275440180ad045e028c0e680e10789023e0208001008a008c65f407380820004022802312d21fac37d810c80af010400080450046) (q (ReplayFast.packedGroup 6 0x1e40d38001020a005a015c4431041009e005866f14fa32e400684191b36177c3f681bd01323c4416a801503fe007c0128c7b00c9002e2c8800b007a00ac28b800d083211e45f0400b806e00f40158903008e00fc4b6800b045e1bd2005c96d0dea25b4005800512d600fc6ce88c9001a1064545896912ce192c118880b0006074c04c87631496239c1868027179e0034325841b0bed009e16c8763001a192c00a81ff04e6315c38c802704c20ae407f835d1acd011e01b803d0056011c74a80011972065402e81d300a5017601b802b12da1bd401e405391ce003420c8ab5000a25a47588098808f00fc829822f004a0654053403f92d2003420c80e68057003420c87670056011c105803f1aba069c0e98005185a02644a180530632008a029c767008e082c01f8d5d03a6026401e802b001a10646b480d300f205bc4bd8be311a500fe0158001007a1efc03c803f1fd9011e03c803d0b4a00ac00684190f7225fc2538132807f0d3c006402b8a8629e401e802b004a41bc04c80790b4a029c00a81ff06c603cc203402b8a8613b400684191ad229e46cd8aef013200ac0ea8023034e3fb4000403d806e003420c8767007a13b44b289990a8600fc105802314f2026201fc5431ad229e400a81ff01320d8c4cc875b0a8645ec484800d0832233c57782d91c1e2e1a01ec03d001a26644bb899b0ec20fcc01f8bcf133900fe4cc800d0ca2267201ec03700f200344b2899912ee35746b484a70002233c0978ed0806f01e40068419098601142508001007a26744cc8651006e36044bb876107e62f3c4cd81951aa2012c4cb4037801a0114000803d133a266432880151212130c00180790942106407981ff1b3a11544678a2b007e00943ad81c3132e32e42b088ed008e266c01b82e305ee2f3c1f580fd012a2b84862403f8986266400180f3045e074c62d403d898609140228001007a00342618003083200fc029872900ba08bc6ce81d3022e026419a8763016a0e8c486405d8986003420c901d05ee0dcc53e8af703a6022408a81570d0e07f40904053807e00f4029822f001a14b403c857909861064554842e80a700f403c84c300061284079801503a61f8a01fc00d09260114000803d0986000c03c84a1002a32e42b081d301323104029805d00be018418784c3000612840068419007e14b42bc8871099202842e7816d1c89018604c84c3000603cc8fc8e9110e101760228001098600f465c8561000601e4250801503a6310407980991a7e15e46ce87c523f1014e0228001098600f465c856100f212840e98099203a1d8c6ce8d3c807b00943dc8458805b1ee44d4400d805a25444ac86f5007a00b44a5804500020174117800d060629ac06e8f1113f5003602e822f005a00f44a58045001a231c00a81ff00a609d415a800105062dcc00180f3120202bc16c8293066a045c65c81ab04310176016800d118e014c01e894b008a0004141894d03163a42006c03d005a252c0228001050600546ce914b0c8a01741bb834b00c2086c33b81f501f605940064061807a00b44a5804500023674141894d002a07fc0298275056a2dcc00180f312aa3a7c4a98cb901c2086202ec02d007a252c02280011b3a3604187914b050601e44a8857916e6000c3d387a9091e33bc10b8173073e020c1028a110239014e01680991b160dcc53e8af70f4e123c0298d9d00de055c10b807b022a05cc64887e880a700f4016809914f20dcc6c580890aaa1ffc0e9402d805a014c04c82f7021e1dba029c053005a00f402e86810cea021c030882515623e4c0008517008a04bc03f4061807a00b43ce8087103a014c02e8675000608ac80f805f00c220844824061a03e000c3ce881d00be01fc15a901d003e01e4030806911950186748806080bf00540ff827500bd01860308976810f36742a38771007a00b4029805d045e19d42a38ab10d0200540ff8275003e01e400180f305aa084c0438117066a20bc2508d3f0b6e02e2043c015010e000202ed19315220172043c0451b79017600a81ff04ea1e74001881d00ba017e2d083150119017602e879d103a00540ff82b5003e000c02f80010ede0c340438117071230bc3d3808b12c2259c4b58d551695022e15a858701de3a4408d40878f3a2074535805f0002407c02e82b50006010c6a8901d00fe15dc5ca8be700d30ad40798e9104f6035c468405d8f3a2074535890500ba240c484914b0a322082029c02d003e1e7401e8003002a35f433d805314fa29ac40e80991882017c000808700d2023404589051d222302046c0f30b42063c0fa8c5f02dd022e53e8a6b00d21e7440e809900be00047f58577003e01e461f8a2514d61e7440e8a7d01320054620901f000601a465c801f01e61d9474891f90bbe13c41f58e1f0c7e061478340698f3a207453e8099203e007c4b088c91a92288202fd01f008a04bc034402d807a00b465c8438805b00f40458ee514fa017c0cb8c7701920094129822b14f210a404a808d005a0d4c1aa8fa700b220140098bf5030e0fc2055c01503fe09cc36e917a80b30bdc1668af117bd00b617b80591aa21e6c0168c7302ee0dc4065405987223e9c02c8c44812b0bdc39c873b01760f2c5448c9b017a1e5c0a6802c811b407c064807905ee0b3c06688ad19c6279a045c03d00be022c0468001007a) (ReplayFast.packedGroup 6 0x41cb4089800211d2043c00101c5020e00082e68037000400d407f8002131a03dc001145d01de00081a080eb000409140738002092a038c0011c2101be000834480d700048ed4069800244fa033c001212101960008b8e80c700048414061800228a202fc001209901760008d0680b300046b64057800223da029c001133d013e000882a809b00042ab404b800226f2023c0011259011600089c2808300044e4403f8002256a01bc001130100d600089ce805b00042ad402b800225ba013c0011225009600088d880470004344401f800226d200bc00113550056000868a802300044e8400f88020ff41c1810a801b00044ad896f10c226aa005c00b00e201d41be827f003e30147a9825700c5002e0068aa104fe0df4169800b0e7a061c0f186351809002e13f837d05a6007c00781e30306002c19981630839003e13f837d003e31843e5809d002208a41958145001d00461be8c6104fe007c02a800f8022049c20e400d883a059c28d8cef1809002e195800f0665001680980018ece003420c800b002e0014000801504160c5454d819f01a9005600b80011aba44d2000c0050056009c04c802b002a0094011859100f207fc01680010f7e25fc4dd89a921ba27d2016c00b002e01ac531402b80162b8c002402380160014571800b002e00944bb8005009e233c0118099004f2a6c01340238b2201e4006852900462f8a013c00b002e001402780250069001600289991366009c000802d0de9009e0028fec804b002c35c80168047005c0058303152a1684002816f03ea04bc0158d42800b00140068419004607a430e80270d0e00dc000800b002e0c0c54a838e800b003420c802303d218740138687006e000401284ed0a5204bc00285371d1601e2002c00d0832008c0f4861d004e1a1c01b80010f62002c276812f07e600942948659000900de00b889d0015009e535800a800b2cf448c83ad000a067404c402380460096013802501ee005c6b487b9119d009e006800b002e007c03c8d691562233c6098de88047008c30e8027006e187401384a70afe01e2013c00b002e0c0c00f8079005a129c54a91b8804703e430e800b002e0c0c0068419004e00fc5358023152a0264474806704ee0dcc0fe8a3b00b100fe0138037804a002c00b8303152a4442013c037004e009201bc4ed0c3a00b4000812f1da20032016c00b14d6044400b4027801a14a4013402b85060002013c79d001a41ac14185ab00f1005e00b800b06060034076808f050629ac55883511b3a07343228517005a009401b803f0cee009c21985d315b9009e0168025004e00aa01fc00b011e0d441418027014a045a01bc041005b002c047835114d60a0c0138017060603ec05e8175015a0a72013c017011e025c005401780160c0c00b8045000229ac1a88027197207bc3068a62804f003420c800b002e01140008ab10aaa009c11780dc804f0094013802b805a265a013c00b002e01140008a6b004a0a0c03c84a1001a1064322835108aa0c0c21985d30baa00ac3dc8283001626cc01389ba80570a0c00589991336009e54d80a4802f2594005800d08321d9c4b68cc504162ac45358555045e1efc000829f13f5002e0068419002e00ac01b8d9d050601e40058a9b004e0094001801503fe02ac66284a1007e109c33785df1e2229f416a8099018a0d8c3af8a4d1d0e05e40bd82070492011c2d285af0b62163440b8a2b0622212415c83bf019e0e82023c00b001a106400b8027004a00ac54d80371b3a02ac662803f0cde29f404c875f002a07fc1b18427000a03cc3d0403f96821ee43a18996806f002c0158a9b0506009c0128017001a10646c081cd043600fc4a18cc30f7200da01fc00b00562a6c0068419002e086c14181cd004e36040128a790aaa03b4661803f006f265c4768909001a20244cd804b1aa100ae8358027804e02640058a9b002e003420c829f03ea076c2d0802b061e2fac01b90a30116085201bc00b03ea0a7c0138a9b003e005c2f386fb1b6a3e8403b8bff069500ae00581f51d7e0a7c0138a9b003e005c00684190ee21554015837700ee0d2c2458df7001607d414f8a9b1d7e005c00684190ee2155401583770696122c0838027003e01dc07681db15f6073400a8c41013201e400180f312822ef4851857916ae015a015c7a7007a05cc677402780160bdc14f8036802f16446b48027002e00ac1448f651aba0a6c0d28047034500ae00b800b00f2009c00a81ff00560bdc029804712fe24444d489bb094e09cc01b804d0f11011e013800b007e011a029cd5d16fa41aa01fc2f70ece1ee401f404780162a6c00b8c0c807f00dc105402b802e002c54d800d08322bec03c8027008e357401580a3004900ae03c80471aba026400b800b1536003420c8afb1ad2009c0fa84490b421abc01f894101a600ac03c8053094e03ba029c00d0832034c04c807900e6446c4048190808f02646b48027001a00041c7812f038e129c3df8d21119d00ae0158904807f005c006841915f602ca01ec1ed073d00de53e837303ea1e9c3188114804f150c013800114f20264005829f004a1d7c00a81ff06c6005c5bc8d5d000a0a0c03c80f3174232a2013c0170016150c00a81ff207208bc54d877105aa0a9c7cc91310f7e1bcc6634017801a1064005866f1076366c53e8099004e))) (q (ReplayFast.packedGroup 6 0x146c151404380ca018c07180c70ea6265c49189651332397413884a1167500560fa829f1d7e1bec02185e703e23e8433c80090916005453a402f8f8200ba028cd5d089231cc2a080a3006a1b6428d809f1a7206c2017c0651aba02442248c730002038c4cb8999011a12bc02e80510a82028c01780351f2a1b6202ec4af200e145c02e8287006a0c2c054851b06ea08ca048c00100ca038c14f87c1011b00c43a989970cb62982044c8cf121203d44b240778602036203ac0031366244447a807d09dd01ae2eb806a80b708443c58b5880831b1c3c98a7102a6178435386a5046e28d402d40398ea600c453040159bee1bec0e880150c7500d68f3850e805302445af400f8f72082a006c4a70f0e01143dc820b00ea006a000c0b700020302005c151001500060008a89001a02ba005c549007230540564001816e0224005800f00720b5402085770b2611b40018097000219e40148e051b6e00dc01a800916ce05cc0508cab042e07d403240018082164c04b80c9094202dc007808d004e007c000807704221e2c03281b3037e0264757803680ef00346594001816e007c0348593012e03242508003011a009c13880f1000101060068792801f003c04a80b7007f01143dc8052801f031405b800d007e007c659800e807f00342248097018e02dc044829f00ee0184000803f0bbe02ca01fc0b7011a009c1388865013100862ef8b9c801f031c05b82110f1603140068449012e014c2bc803f0a5a1284031808d004e09c43b18bf7002e3fac00d8a89146a11b42428c5d00010036006800b811a00840058026801b019400280c7016e010401b84a700c2029c046802704e2021c0068d5d00b201c4260400d8082018406380a7001e02dc046802704e20264357809710ca012c03b800d003d010606380a7016e023401382710132010404b829f00d2007c43281bf0095010602984af0a8a0104024c01b050e2a22007c0b7004e029c043808d00ca031c02480010daa01c4065829f00d2003c01580a31512006a007c787001d032e03280c7009200043c380b7014e01c4046802704e2021c01b80611861012605b82d5014e0194063808d004e09c404c8087018a35744f98049012e01dc0ba839b0942007c1b681bf042200dc3c58e9e818b02dc060c053008301143df8040816f023416d80e2815b152442c40a7811a019407182db000a029654e835500350236023808d1245027e05680a304d20dd4406407982ea031c01c80a50cfe3fac05b8a9d00b6037c03c8469087610d465987370e72178c0898109162e033404f408d81c61f048cd407d85ca023203ac34117860842007c4a11761002e16c8024800f034c02080e5002e069c025807d003e011435a86b701a601042eb80730416031c3c3800b00a61abc015857900d6003c01f852d000e007c0228651018e00ac250800300961b8c53180270066011c0348bcf07de1324650801880672bdc1b98101014e3f9a007c00b00e6082c063804b0f0e01f400f85d700d6034c02086af018201a40078007804a00ac063805314c6001c013400f8096007c022803301d2152437185d70a3601d40ec805715da194c28883eb0c46003a019c54901d200cc28081d90e1a0e0c3d540c180e6082c00580c700961e1c03e801f0bae00ac25085c280d700ac001806a80fb034c02080e5002e177c357807d016719cc3f7407d80fa01cc10580d30082039400b81a70bbe031c3578feb00360a7c544846d0c32024e131817f01ae28c203ec6af01a603ca03cc5e518a901ce3ce806480672bb46ca850f172605a2005c0e5002e036c005803301de01cc1088273004e02cc17a802b04de014c1a88fb100fa07e466880a10352077c1ea8093006e00d406080c50196032403c40c18e4615e45b340338d5e32cc077400b81b6039400b86af01da00cc3ef802704e2011c060879900150306072801701b603b401987df004e09c40238341001500ce137821100e609cc17a80271cea03041a68ea107be00ca076c0e5002e03b4108827301f2009a076c0db0fbe009c138804701ca005c27f800a81b7039400b80ed008e09c401380db01ee03e61ab80ee81ef03b40238271004e01cc35780f681b703b40238271004e01cc35780db01ef2b2c07740db81da011c13880270d5e036c079ca630081036e3c680da81db03b4077c0d30081002e005906a81b7036c063906a81db039400b86af19660844139802705d60d443cc857706ae00ac0378dea819f0e1480540cd82c6033a03cc0cd219e01e2072c5f301c903ae3e2802481cf199c47a866d12b1039602580450d62005a069c04b0d660112009c1cf03c21a9c35680130d9a121c06940e3804e0dac48440d185a207c40d9408184de31041a0808080c7018c06880868127004c04940b38bc602ca070c55d0b31036e2ae859681af15745fa40d58aba115a069c55d08a5033e2ae813c80f315cc03c40cd8ada01e2065c44500f103262c78078818b05c403c40bf8c9a083a049c2ef012502f61d5860681770dcc0ab40b985ea0392054c5b90009006600c80a8816f19fc0f340b59eea00da059cb43026902be3ca8004815b12bc3f840ab86a20fea053c25b0ead029633f81ac8147164c714409d8b52014a04ccfcb002d025e8b0802a812b42f4105408f9fe2014a046c0b700ad022e0748fdc8003) (q (ReplayFast.packedGroup 6 0x9c003804704e200043c3801b014a317c5448353003e11b400485df053e19c4049807e80230d0400d400f801600ac0138001000e011c00b8065018e1284007801300ba07c400f8037176a0842007c00b004e00040258057001b005c40480448013184c60d861a800f00b4003800900a600040138065018e069c7f5801b005615dc54484a1146a11b4299800d006603aa006cfeb0012006c544846d15ee0dcc3d3848f000201d410b85df18c2098a003c0090002015c041801700ca00c404380270336003400380710bf1003657b83730f4e123c063879d00a600045d28d5d1b6a017405c881d00562d540124001805200040308067011a017a000c02900120004007820b018e069c7f580a50062006c045807915120d04231846d04220084242878b003e01ac0254001801200540048017001a007c2e98011005200dc0278045008e00bc003804b0dc601cc10580c70f0e00c4013800104e200640438bcf13d217dc261813f07ee0fd410882b70d1e0d7c3f3801c803300240238031004e09c40008045003e1b8c2e9800300562f3c2fb83f507923284542801922160cd400d403180120d4400d402f8012011c00b800d003e174c014803700e6082c0638d5d03e2129c001805a802b022c01f820a801f002401f400d801200a40298017006e011400a804b00e2003c063842b001a038a00ac01500c900a6032802901160a7c0344029805200b6004835100360192014c009004e0194063806301160a7c02e8047003e012c13885d70f0e00a40d3802c80530024032829f003e017402580c70f0e175c013808b008e09c40318029005b2944015402980ca017414f8009089212bc00d804918e6014454484ad0a8a00a2004c00900ca002c05583511592031c017800301c201540a8814d195e3ec403b82d500de00c401a802d007223d427789b2805b0194017800b006203740048ac90156031c070814d00ee00b4026806f00760d4402a8caf05aa000c531826f161a3be43088cfb01ce1da201cc003008100d600580651592298c05580c7005e038401880dd007205441a881bb1f6201540048ebf03ea09b46d382968063002c0048065159202ac063802f01c2053403b806f06a2015465782d50006298c36381ae805b002c0048065159202ac063802f01c2053403b81511f620d4402a8caf14c6017406e850300721cf40188b4307520f4401680350a2216fc58f40398e72182477c403180ca017414f8009001602ac063873d16860a6430b802307fa0eec05e848901a900be004800b113a00bc16a80390062062416b80908073002c032802f05d6298c5648c69048608fc03683af1aba02ac1a8829f00721e9458b80350a2a3f0426e8b1f21a100e628d85bf06ea43b2004c065001602ac56480c705fe00bc070806500162b2453182ff04660dd41bb800906da0d440af81510e72403c8e68c7314ea31443d2402f8186298a005c06500c600bc01c800b008600c403a803d11ea26cc2c2892a80eb0dcc05d87a71f8220540688022807b038c01c800b00fa010c018803c8087002c01c802f034e010c4ce896d0a5e01d2021c06500ba038c005807d007200bc0d38043006601bc01e404380ca017401c802f1fd6069c03180c700f201063e08923133239744b2899b0942317a005c03900ca00bc7f581a700c6031c3ce87530116002c40e8079008624ac4ce89b312fe25b40588e8911ae010407889ba8083069c40a804118a21254101812080870194045800b0062010a03ccc4106da0202005c065005e022c01c81a700c6038c063875300ba002c03d892b137626cc4b682711879002e7f581a70a2e01bc591830b00f2002c65e407b80ca022c021c0010072038c01ed08f0f82027201cc065005e3fac2bb81a700c6038c75f829f03ea00c401c8373011602ec0ae803d05ea010c05a87c111ae2cdc4b64043811e022201cc065005e07d42d081a70f3a0a7c40e80310bbe3afc07180c70ea6000401c804312fe13c484783eb0c8a0bb431f80d70551010e032829f0072000401880e3211e1f04047403980ca07d42d0802f034e0a7c2ef8feb0aee19cc0e087ef04660c2c61f87c1143900be01c8065012a010c1b987a71f822bdc017806301c633bc019807b00fa01bc0d7407b86e61e9c7e08af719de00cc247870d04a211242578c73019e2a2425680a3005311bc03d80851e4600a2021c0e3005e01f40418095008626a447a899d0132025c4b640998a5e423a04bc9b3230e1122021c0e3005e01f4031809100ca02540218449007200bc25781e5012e145c14380350db2146c11f823906ea097c37087c10136265c47680bf1331025e071802f00fa018c0d7403981c600bc03e80830071025603280e3005e01f4031829f012300c40d7401383ea3afc06386fb0bce3e840098bff001100be032802f01172bdc1b987a7091e02340488fc10e1a33bc0458269201a091c3c8409185e60dcc57b87a7091e0b445d28c511aa2085c0ae8233059a3bfc1cd87fb0d56118c544408d85e62bdc14f81d7022900be017800101c602340088753133a02444b6852f14c10246017899d00020194071808d0022423c0188539095e01444ac403980ca038c02e8038811b0194071802f125609c44d48063018e1d4c14f801512fe26ec2538102805f00bc04880438f82010a02ecba317fa) (ReplayFast.packedGroup 1 0x1401680010016015c0138003034e003402c40038016001c000800f00ca0044001804b002620540d980228007002c0158065018e12840078feb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2195263 : (runProg 6 (evenMask 217) (s2195263,get4 s2195263 0) p2195263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  intro h64 h96 h112 h120 h122 h123 h125 h173
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2195263 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1777,Z2568⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3982,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1257 121),(R u71 Z1993 71),Z2693⟩,⟨⟨(R Z553 u140 140),Z4051,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u96 Z1413 96),Z2200,Z2846⟩,⟨⟨(R u65 Z828 65),Z4129,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1576,Z2340,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3928,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1041,(R Z1824 u164 164),(R Z2616 u179 179)⟩,⟨⟨Z421,(R Z4000 u112 112),Z421,Z421⟩,Z1303,(R u57 Z2070 57),Z2742⟩,⟨⟨Z577,Z4068,Z577,Z577⟩,Z1462,Z2228,(R u57 Z2917 57)⟩,⟨⟨Z873,(R Z4145 u112 112),Z873,Z873⟩,(R (R u96 Z1639 96) u128 128),Z2382,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3947,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),Z1880,(R Z2645 u123 123)⟩,⟨⟨Z463,Z4016,Z463,Z463⟩,Z1354,Z2112,Z2764⟩,⟨⟨(R u70 Z661 70),Z4085,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1511 96),Z2251,(R u57 Z2948 57)⟩,⟨⟨Z902,Z4161,Z902,Z902⟩,Z1696,(R Z2429 u112 112),(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3966,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,(R u70 Z1938 70),Z2661⟩,⟨⟨Z503,Z4033,Z503,Z503⟩,Z1385,Z2161,Z2806⟩,⟨⟨(R u71 Z726 71),Z4113,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1546,Z2304,(R u57 Z3013 57)⟩,⟨Z945,Z1741,(R u121 Z2519 121),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,Z1784,Z2574⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3986,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1263,(R u71 Z2000 71),(R Z2698 u120 120)⟩,⟨⟨Z560,(R Z4055 u112 112),Z560,Z560⟩,Z1417,Z2211,(R Z2853 u120 120)⟩,⟨⟨(R u65 Z835 65),Z4133,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1614 96),Z2360,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3932 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1053 u69 69),Z1833,Z2621⟩,⟨⟨Z431,Z4004,Z431,Z431⟩,Z1312,(R u57 Z2078 57),(R Z2750 u125 125)⟩,⟨⟨Z586,Z4072,Z586,Z586⟩,Z1471,Z2232,(R u57 Z2922 57)⟩,⟨⟨Z880,(R Z4149 u120 120),Z880,Z880⟩,(R u65 Z1670 65),Z2389,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3952,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1110,Z1886,Z2649⟩,⟨⟨Z472,Z4021,Z472,Z472⟩,Z1365,(R Z2140 u170 170),Z2785⟩,⟨⟨(R u70 Z670 70),Z4089,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,Z2258,(R u57 Z2952 57)⟩,⟨⟨Z913,Z4165,Z913,Z913⟩,Z1710,(R Z2433 u112 112),Z3320⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3970,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u96 Z1194 96),(R u70 Z1946 70),Z2665⟩,⟨⟨Z510,Z4038,Z510,Z510⟩,Z1395,(R Z2168 u122 122),Z2811⟩,⟨⟨(R u71 Z732 71),Z4117,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1562 96),Z2313,(R Z3076 u188 188)⟩,⟨Z951,Z1745,(R u121 Z2528 121),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,Z1795,Z2586⟩,⟨⟨(R u65 Z402 65),Z3992,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1291 u154 154),Z2005,(R Z2722 u181 181)⟩,⟨⟨Z565,(R Z4059 u120 120),Z565,Z565⟩,Z1421,(R Z2220 u123 123),(R Z2857 u120 120)⟩,⟨⟨Z847,Z4137,Z847,Z847⟩,(R u96 Z1619 96),Z2365,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3936,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1069 6),Z1846,Z2627⟩,⟨⟨Z440,(R Z4008 u120 120),Z440,Z440⟩,(R Z1320 u122 122),(R u121 Z2096 121),Z2754⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,(R Z1479 u125 125),Z2236,(R u57 Z2927 57)⟩,⟨⟨Z889,Z4153,Z889,Z889⟩,(R u65 Z1679 65),Z2398,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3958,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1146 71),Z1895,Z2653⟩,⟨⟨Z478,Z4025,Z478,Z478⟩,(R Z1373 u123 123),Z2145,Z2796⟩,⟨⟨(R u70 Z677 70),(R Z4105 u112 112),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1520 96),Z2265,(R u57 Z2956 57)⟩,⟨Z928,Z1722,Z2488,Z3372⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3974,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1220 57),(R u70 Z1951 70),Z2676⟩,⟨⟨Z522,Z4042,Z522,Z522⟩,Z1405,(R Z2191 u171 171),Z2818⟩,⟨⟨(R u96 Z768 96),Z4121,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1566 96),(R Z2326 u125 125),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R Z976 u148 148),Z1752,Z2537,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3924 u112 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1034,Z1799,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z409 65),Z3996,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1297,(R (R Z2061 u112 112) u120 120),Z2733⟩,⟨⟨Z569,Z4063,Z569,Z569⟩,Z1456,Z2224,(R Z2882 u184 184)⟩,⟨⟨Z858,(R Z4141 u112 112),Z858,Z858⟩,(R (R u96 Z1635 96) u128 128),(R Z2377 u112 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z187,Z3943,Z187,Z187⟩,(R u70 Z1093 70),Z1850,Z2639⟩,⟨⟨Z454,Z4012,Z454,Z454⟩,(R Z1345 u155 155),(R u121 Z2104 121),Z2758⟩,⟨⟨(R Z627 u69 69),Z4081,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1488,Z2240,(R u121 Z2943 121)⟩,⟨⟨Z896,Z4157,Z896,Z896⟩,(R u65 Z1685 65),Z2422,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3962,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R u6 Z1912 6),Z2657⟩,⟨⟨Z487,Z4029,Z487,Z487⟩,Z1378,Z2152,(R Z2802 u120 120)⟩,⟨⟨(R u71 Z717 71),(R Z4109 u120 120),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,(R Z2274 u112 112),(R u57 Z3003 57)⟩,⟨Z935,Z1730,(R u57 Z2502 57),Z3382⟩⟩,⟨⟨⟨Z315,Z3978,Z315,Z315⟩,(R u121 Z1249 121),(R u7 Z1971 7),Z2683⟩,⟨⟨Z527,Z4046,Z527,Z527⟩,Z1409,(R Z2195 u171 171),Z2824⟩,⟨⟨Z792,Z4125,Z792,Z792⟩,Z1571,Z2330,(R u57 Z3106 57)⟩,⟨Z980,Z1769,(R Z2563 u178 178),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,Z1778,Z2570⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3983,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1258 121),(R u71 Z1994 71),(R Z2694 u120 120)⟩,⟨⟨Z554,Z4052,Z554,Z554⟩,(R u96 Z1414 96),Z2201,Z2847⟩,⟨⟨(R u65 Z830 65),Z4130,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1578,Z2341,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3929,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1045,(R Z1825 u164 164),(R Z2617 u179 179)⟩,⟨⟨Z424,Z4001,Z424,Z424⟩,Z1306,(R u57 Z2072 57),Z2745⟩,⟨⟨Z578,(R Z4069 u112 112),Z578,Z578⟩,Z1465,Z2229,(R u57 Z2918 57)⟩,⟨⟨Z875,(R Z4146 u112 112),Z875,Z875⟩,(R u1 Z1644 1),Z2383,Z3257⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3948,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),Z1881,(R Z2646 u123 123)⟩,⟨⟨Z466,Z4017,Z466,Z466⟩,Z1356,Z2117,Z2765⟩,⟨⟨(R u70 Z664 70),(R Z4086 u120 120),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,Z2252,(R u57 Z2949 57)⟩,⟨⟨Z905,(R Z4162 u120 120),Z905,Z905⟩,Z1701,(R Z2430 u112 112),Z3317⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3967,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1170,(R u70 Z1940 70),Z2662⟩,⟨⟨Z504,Z4034,Z504,Z504⟩,Z1389,(R Z2164 u122 122),Z2807⟩,⟨⟨(R u71 Z727 71),Z4114,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1547,Z2306,(R u57 Z3014 57)⟩,⟨Z947,Z1742,(R u121 Z2522 121),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,Z1786,Z2579⟩,⟨⟨(R Z391 u137 137),Z3987,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1269,(R u71 Z2002 71),(R Z2699 u120 120)⟩,⟨⟨Z561,Z4056,Z561,Z561⟩,(R u96 Z1418 96),Z2214,(R Z2854 u120 120)⟩,⟨⟨(R u65 Z837 65),Z4134,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1615 96),Z2361,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3933,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1054 u69 69),Z1837,Z2623⟩,⟨⟨Z433,Z4005,Z433,Z433⟩,(R Z1317 u122 122),(R u57 Z2081 57),(R Z2751 u125 125)⟩,⟨⟨Z610,(R Z4073 u120 120),Z610,Z610⟩,(R Z1476 u125 125),Z2233,(R u57 Z2923 57)⟩,⟨⟨Z882,Z4150,Z882,Z882⟩,(R u65 Z1673 65),Z2394,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3955,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),Z1889,Z2650⟩,⟨⟨Z473,Z4022,Z473,Z473⟩,(R Z1370 u123 123),(R Z2141 u170 170),Z2786⟩,⟨⟨(R u70 Z673 70),Z4102,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,Z2259,(R u57 Z2953 57)⟩,⟨⟨Z916,Z4166,Z916,Z916⟩,Z1715,(R u64 Z2438 64),Z3321⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3971 u120 120),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1200 96),(R u70 Z1947 70),Z2666⟩,⟨⟨Z516,Z4039,Z516,Z516⟩,(R u96 Z1402 96),(R Z2169 u122 122),Z2812⟩,⟨⟨Z735,Z4118,Z735,Z735⟩,(R u96 Z1563 96),Z2317,Z3098⟩,⟨(R Z973 u148 148),Z1746,(R u121 Z2529 121),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3921,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z1796,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z403 65),Z3993,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1292 u154 154),Z2028,Z2727⟩,⟨⟨Z566,Z4060,Z566,Z566⟩,Z1428,(R Z2221 u123 123),Z2862⟩,⟨⟨Z849,Z4138,Z849,Z849⟩,(R u96 Z1621 96),Z2372,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3938,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),Z1847,Z2630⟩,⟨⟨Z450,Z4009,Z450,Z450⟩,(R Z1321 u122 122),(R u121 Z2098 121),Z2755⟩,⟨⟨Z619,Z4078,Z619,Z619⟩,(R Z1480 u125 125),Z2237,(R u57 Z2928 57)⟩,⟨⟨Z892,(R Z4154 u120 120),Z892,Z892⟩,(R u65 Z1681 65),Z2419,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3959,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1148 71),(R Z1900 u69 69),Z2654⟩,⟨⟨Z480,Z4026,Z480,Z480⟩,(R Z1374 u123 123),Z2147,Z2797⟩,⟨⟨(R u70 Z679 70),Z4106,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1522 96),Z2269,(R u57 Z3000 57)⟩,⟨Z929,Z1724,(R u57 Z2490 57),Z3373⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3975,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1223 57),Z1952,Z2677⟩,⟨⟨Z524,Z4043,Z524,Z524⟩,(R u96 Z1406 96),(R Z2192 u171 171),Z2819⟩,⟨⟨(R u96 Z771 96),Z4122,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1567 96),(R Z2327 u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z977 u148 148),Z1754,Z2541,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3925,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1035,Z1803,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z411 65),Z3997,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1298,(R (R Z2062 u112 112) u120 120),Z2736⟩,⟨⟨Z571,Z4065,Z571,Z571⟩,Z1457,Z2225,(R u57 Z2914 57)⟩,⟨⟨Z860,(R Z4142 u112 112),Z860,Z860⟩,(R (R u96 Z1636 96) u128 128),(R Z2378 u112 112),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z188,Z3944,Z188,Z188⟩,(R u70 Z1095 70),Z1851,(R Z2641 u123 123)⟩,⟨⟨Z457,Z4013,Z457,Z457⟩,(R Z1346 u155 155),(R u121 Z2106 121),Z2759⟩,⟨⟨(R Z628 u69 69),(R Z4082 u112 112),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1508 96),Z2241,(R u121 Z2944 121)⟩,⟨⟨Z897,(R Z4158 u120 120),Z897,Z897⟩,Z1687,Z2424,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3963 u112 112),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R u6 Z1923 6),Z2658⟩,⟨⟨Z490,Z4030,Z490,Z490⟩,Z1379,Z2154,(R Z2803 u120 120)⟩,⟨⟨(R u71 Z720 71),Z4110,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1532,(R Z2275 u112 112),(R u57 Z3010 57)⟩,⟨Z937,Z1731,(R u57 Z2503 57),Z3384⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3979,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1251 121),(R u7 Z1978 7),Z2687⟩,⟨⟨(R Z550 u140 140),Z4047,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1410,(R Z2196 u171 171),Z2843⟩,⟨⟨(R u65 Z821 65),Z4126,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1572,Z2332,(R u57 Z3110 57)⟩,⟨Z981,Z1773,(R Z2564 u178 178),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,Z996,Z1780,Z2571⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3984,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1260 121),(R u71 Z1997 71),(R Z2695 u120 120)⟩,⟨⟨Z556,Z4053,Z556,Z556⟩,Z1415,Z2203,Z2849⟩,⟨⟨(R u65 Z832 65),Z4131,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1579,Z2342,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3930,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1048,Z1827,(R Z2618 u179 179)⟩,⟨⟨Z425,Z4002,Z425,Z425⟩,Z1307,(R u57 Z2074 57),(R Z2747 u125 125)⟩,⟨⟨Z579,Z4070,Z579,Z579⟩,Z1466,Z2230,(R u57 Z2920 57)⟩,⟨⟨Z876,Z4147,Z876,Z876⟩,(R u1 Z1647 1),Z2385,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3949,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),Z1883,Z2647⟩,⟨⟨Z468,Z4018,Z468,Z468⟩,Z1360,(R Z2138 u170 170),Z2766⟩,⟨⟨(R u70 Z667 70),Z4087,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,Z2253,(R u57 Z2950 57)⟩,⟨⟨Z907,(R Z4163 u120 120),Z907,Z907⟩,Z1704,(R Z2431 u112 112),Z3318⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3968,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1187 u32 32),(R u70 Z1941 70),Z2663⟩,⟨⟨Z506,Z4036,Z506,Z506⟩,Z1390,(R Z2166 u122 122),Z2808⟩,⟨⟨(R u71 Z729 71),(R Z4115 u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1553,Z2307,(R u57 Z3015 57)⟩,⟨Z949,Z1743,(R u121 Z2523 121),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3918,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,Z1789,Z2580⟩,⟨⟨(R u65 Z396 65),Z3988,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1289,(R u71 Z2003 71),Z2700⟩,⟨⟨Z563,Z4057,Z563,Z563⟩,(R u96 Z1419 96),(R Z2217 u123 123),(R Z2855 u120 120)⟩,⟨⟨Z840,Z4135,Z840,Z840⟩,(R u96 Z1616 96),Z2362,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1056 u69 69),Z1839,Z2624⟩,⟨⟨Z434,Z4006,Z434,Z434⟩,(R Z1318 u122 122),(R u57 Z2083 57),(R Z2752 u125 125)⟩,⟨⟨Z612,Z4074,Z612,Z612⟩,(R Z1477 u125 125),Z2234,(R u57 Z2924 57)⟩,⟨⟨Z884,Z4151,Z884,Z884⟩,(R u65 Z1675 65),Z2395,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3956,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),Z1890,Z2651⟩,⟨⟨Z474,Z4023,Z474,Z474⟩,(R Z1371 u123 123),(R Z2143 u170 170),Z2787⟩,⟨⟨(R u70 Z674 70),Z4103,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1518 96),Z2263,(R u57 Z2954 57)⟩,⟨⟨Z925,Z4167,Z925,Z925⟩,Z1720,(R u64 Z2451 64),Z3327⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3972 u120 120),(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1212 u120 120),(R u70 Z1949 70),Z2667⟩,⟨⟨Z519,(R Z4040 u112 112),Z519,Z519⟩,Z1403,Z2170,Z2813⟩,⟨⟨Z739,(R Z4119 u120 120),Z739,Z739⟩,(R u96 Z1564 96),(R Z2323 u125 125),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R Z974 u148 148),Z1748,(R u121 Z2531 121),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3922,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1013,Z1797,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z405 65),Z3994,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1293 u154 154),Z2035,Z2729⟩,⟨⟨Z567,Z4061,Z567,Z567⟩,(R Z1450 u157 157),(R Z2222 u123 123),(R u64 Z2868 64)⟩,⟨⟨Z854,Z4139,Z854,Z854⟩,(R u96 Z1625 96),Z2374,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3940,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),Z1848,Z2633⟩,⟨⟨Z451,Z4010,Z451,Z451⟩,Z1322,(R u121 Z2100 121),Z2756⟩,⟨⟨Z622,Z4079,Z622,Z622⟩,Z1481,Z2238,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z894,Z4155,Z894,Z894⟩,(R u65 Z1682 65),Z2420,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3960,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R Z1901 u69 69),Z2655⟩,⟨⟨Z481,Z4027,Z481,Z481⟩,Z1375,Z2148,(R Z2800 u120 120)⟩,⟨⟨Z682,Z4107,Z682,Z682⟩,(R u96 Z1523 96),(R Z2271 u112 112),(R u57 Z3001 57)⟩,⟨Z931,Z1725,(R u57 Z2493 57),Z3375⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3976,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1229 57),Z1958,Z2681⟩,⟨⟨Z525,(R Z4044 u120 120),Z525,Z525⟩,(R u96 Z1407 96),(R Z2193 u171 171),Z2820⟩,⟨⟨(R u96 Z777 96),Z4123,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1569 96),(R Z2328 u125 125),(R (R Z3103 u123 123) u128 128)⟩,⟨Z978,Z1760,Z2560,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3926,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1037,(R Z1820 u164 164),Z2594⟩,⟨⟨(R u65 Z412 65),Z3998,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1300,Z2064,Z2738⟩,⟨⟨Z574,Z4066,Z574,Z574⟩,Z1459,Z2226,(R u57 Z2915 57)⟩,⟨⟨Z863,(R (R Z4143 u112 112) u120 120),Z863,Z863⟩,(R (R u96 Z1637 96) u128 128),(R Z2379 u112 112),Z3211⟩⟩,⟨⟨⟨Z189,Z3945,Z189,Z189⟩,(R u70 Z1097 70),Z1852,(R Z2642 u123 123)⟩,⟨⟨Z459,Z4014,Z459,Z459⟩,Z1350,(R u121 Z2107 121),Z2760⟩,⟨⟨(R Z630 u69 69),Z4083,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1509 96),Z2242,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,Z1693,Z2425,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3964 u112 112),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),(R u6 Z1925 6),Z2659⟩,⟨⟨Z493,Z4031,Z493,Z493⟩,Z1383,Z2156,Z2804⟩,⟨⟨(R u71 Z721 71),Z4111,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,Z2276,(R u57 Z3011 57)⟩,⟨Z939,Z1733,(R u57 Z2506 57),Z3385⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3980,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1252 121),(R u71 Z1988 71),Z2688⟩,⟨⟨(R Z551 u140 140),Z4048,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1411,Z2197,Z2844⟩,⟨⟨(R u65 Z824 65),Z4127,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1573,Z2335,(R u57 Z3111 57)⟩,⟨Z984,Z1774,(R Z2565 u178 178),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,Z998,Z1783,Z2573⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3985,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1261 121),(R u71 Z1999 71),(R Z2696 u120 120)⟩,⟨⟨Z557,Z4054,Z557,Z557⟩,Z1416,Z2205,Z2850⟩,⟨⟨(R u65 Z834 65),(R Z4132 u112 112),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1586,Z2346,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3931 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1051 u69 69),Z1828,(R Z2619 u179 179)⟩,⟨⟨Z428,Z4003,Z428,Z428⟩,Z1309,(R u57 Z2076 57),(R Z2748 u125 125)⟩,⟨⟨Z580,Z4071,Z580,Z580⟩,Z1468,Z2231,(R u57 Z2921 57)⟩,⟨⟨Z878,Z4148,Z878,Z878⟩,(R u1 Z1653 1),Z2388,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3950,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1105,Z1884,Z2648⟩,⟨⟨Z469,Z4020,Z469,Z469⟩,Z1362,(R Z2139 u170 170),Z2784⟩,⟨⟨(R u70 Z668 70),Z4088,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1514,Z2257,(R u57 Z2951 57)⟩,⟨⟨Z911,(R Z4164 u120 120),Z911,Z911⟩,Z1707,(R Z2432 u112 112),Z3319⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3969,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 Z1191 96),(R u70 Z1944 70),Z2664⟩,⟨⟨Z507,Z4037,Z507,Z507⟩,Z1391,(R Z2167 u122 122),Z2810⟩,⟨⟨(R u71 Z730 71),Z4116,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1561 96),Z2309,Z3052⟩,⟨Z950,Z1744,(R u121 Z2525 121),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,Z1794,Z2583⟩,⟨⟨(R u65 Z399 65),Z3991,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1290 u154 154),(R u71 Z2004 71),(R Z2721 u181 181)⟩,⟨⟨Z564,Z4058,Z564,Z564⟩,(R u96 Z1420 96),(R Z2219 u123 123),(R Z2856 u120 120)⟩,⟨⟨Z845,(R Z4136 u120 120),Z845,Z845⟩,(R u96 Z1618 96),Z2363,(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,Z1841,Z2626⟩,⟨⟨Z437,(R Z4007 u120 120),Z437,Z437⟩,(R Z1319 u122 122),(R u121 Z2093 121),Z2753⟩,⟨⟨Z616,Z4075,Z616,Z616⟩,(R Z1478 u125 125),Z2235,(R u57 Z2926 57)⟩,⟨⟨Z886,Z4152,Z886,Z886⟩,(R u65 Z1676 65),Z2396,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3957,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1144 71),Z1892,Z2652⟩,⟨⟨Z477,(R Z4024 u112 112),Z477,Z477⟩,(R Z1372 u123 123),Z2144,Z2788⟩,⟨⟨(R u70 Z676 70),Z4104,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1519 96),Z2264,(R u57 Z2955 57)⟩,⟨Z926,Z1721,(R Z2457 u176 176),Z3328⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3973,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1216,(R u70 Z1950 70),Z2675⟩,⟨⟨Z521,Z4041,Z521,Z521⟩,Z1404,Z2179,Z2817⟩,⟨⟨Z746,Z4120,Z746,Z746⟩,(R u96 Z1565 96),(R Z2325 u125 125),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R Z975 u148 148),Z1749,(R u121 Z2532 121),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3923 u112 112),Z35,Z35⟩,Z1032,Z1798,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z408 65),Z3995,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1295 u154 154),Z2038,Z2730⟩,⟨⟨Z568,Z4062,Z568,Z568⟩,(R Z1451 u157 157),Z2223,Z2869⟩,⟨⟨Z856,(R Z4140 u112 112),Z856,Z856⟩,(R u96 Z1634 96),(R Z2376 u112 112),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z161,Z3942,Z161,Z161⟩,(R u70 Z1091 70),Z1849,Z2636⟩,⟨⟨Z453,Z4011,Z453,Z453⟩,(R Z1344 u155 155),(R u121 Z2102 121),Z2757⟩,⟨⟨Z625,Z4080,Z625,Z625⟩,Z1487,Z2239,(R u121 Z2942 121)⟩,⟨⟨Z895,Z4156,Z895,Z895⟩,(R u65 Z1684 65),Z2421,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3961,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R Z1902 u69 69),Z2656⟩,⟨⟨Z484,(R Z4028 u120 120),Z484,Z484⟩,Z1377,Z2150,(R Z2801 u120 120)⟩,⟨⟨(R u71 Z714 71),Z4108,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,(R Z2272 u112 112),(R u57 Z3002 57)⟩,⟨Z933,Z1727,(R u57 Z2499 57),Z3380⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3977,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1246 121),(R u7 Z1965 7),Z2682⟩,⟨⟨Z526,Z4045,Z526,Z526⟩,(R u96 Z1408 96),(R Z2194 u171 171),Z2821⟩,⟨⟨(R Z787 u112 112),(R Z4124 u112 112),(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1570 96),Z2329,(R (R Z3104 u122 122) u128 128)⟩,⟨Z979,Z1763,(R Z2562 u178 178),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3927,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1039,(R Z1823 u164 164),(R Z2615 u179 179)⟩,⟨⟨Z417,(R Z3999 u112 112),Z417,Z417⟩,Z1301,(R u57 Z2067 57),Z2739⟩,⟨⟨Z575,Z4067,Z575,Z575⟩,Z1460,Z2227,(R u57 Z2916 57)⟩,⟨⟨Z866,(R Z4144 u112 112),Z866,Z866⟩,(R (R u96 Z1638 96) u128 128),(R Z2381 u112 112),(R u64 Z3221 64)⟩⟩,⟨⟨⟨Z190,Z3946,Z190,Z190⟩,(R u70 Z1099 70),(R Z1874 u5 5),(R Z2644 u123 123)⟩,⟨⟨Z460,Z4015,Z460,Z460⟩,Z1353,(R u121 Z2109 121),Z2762⟩,⟨⟨Z633,Z4084,Z633,Z633⟩,(R u96 Z1510 96),Z2243,(R u57 Z2947 57)⟩,⟨⟨Z900,Z4160,Z900,Z900⟩,Z1695,Z2427,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3965,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1158,(R u70 Z1935 70),Z2660⟩,⟨⟨Z501,Z4032,Z501,Z501⟩,Z1384,Z2158,(R Z2805 u120 120)⟩,⟨⟨(R u71 Z723 71),Z4112,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1545,Z2303,(R u57 Z3012 57)⟩,⟨Z942,Z1736,(R u121 Z2516 121),Z3390⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3981,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1255 121),(R u71 Z1991 71),Z2689⟩,⟨⟨(R Z552 u140 140),Z4049,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u96 Z1412 96),Z2198,Z2845⟩,⟨⟨(R u65 Z826 65),(R Z4128 u120 120),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1575,Z2336,(R u57 Z3112 57)⟩,⟨Z986,Z1775,(R Z2567 u178 178),Z3904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2195263 ok2195263)
