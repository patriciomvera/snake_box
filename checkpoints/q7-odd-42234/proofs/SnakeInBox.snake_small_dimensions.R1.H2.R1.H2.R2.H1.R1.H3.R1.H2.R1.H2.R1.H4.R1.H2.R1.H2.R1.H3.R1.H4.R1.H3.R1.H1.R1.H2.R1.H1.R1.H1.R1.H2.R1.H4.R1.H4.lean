import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 125356540198966) (lf 548883) (lf 548883)) (lf 102816082649251) (lf 1744981) (lf 17114833121)) (node (node (lf 1234000593027235859) (lf 16644964464) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 855785096552431766) (lf 123709890928845) (lf 3391797)) (node (lf 120409073885339) (lf 8523341855) (lf 131407277777063) (lf 3441009)) (node (lf 29140078370853) (lf 1663051) (lf 139104127590605) (lf 11274616849))) (node (node (node (lf 1122437) (lf 139650460008506) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 999917878962077846) (lf 3547567)) (node (lf 99516071190675) (lf 136901614280873) (lf 69825498701911) (lf 3506497)) (node (lf 6241361941) (lf 5033730115) (lf 136905372803303) (lf 12214902838)) (node (lf 8412526040113556504708) (lf 5167996997) (lf 132507192058031) (lf 2031761))) (node (node (node (lf 237585) (lf 131955757547606) (lf 237585) (lf 237585)) (lf 11745452199) (lf 16711950553) (lf 3162391)) (node (lf 100615985504407) (lf 855787295844155546) (lf 140202699579599) (lf 3359067)) (node (lf 86441664369572614550798358) (lf 15369609413) (lf 1630363545496281162) (lf 2064517)) (node (lf 127005338427555) (lf 15906611405) (lf 62129722499121) (lf 16644243480))) (node (node (node (lf 1433735) (lf 139653010145376) (lf 1433735) (lf 1433735)) (lf 1387141674337476628) (lf 53332555817045) (lf 3424547)) (node (lf 88520954912905) (lf 139100905971885) (lf 1876069) (lf 3424613)) (node (lf 6509830173) (lf 14027382981) (lf 59930565189709) (lf 14630838362)) (node (lf 6789194545579406164104) (lf 62128917192783) (lf 16712016089) (lf 116560312827956)))) (node (node (node (node (lf 1597573) (lf 16644489270) (lf 1597573) (lf 1597573)) (lf 837765199746654370) (lf 1531272257522401300) (lf 16980582625)) (node (node (lf 10403111059) (lf 17047683198) (lf 10403111059) (lf 10403111059)) (lf 3825655849) (lf 139103322218653) (lf 3522869)) (node (lf 120409073868947) (lf 140200551866551) (lf 127558852591782) (lf 3252619)) (node (lf 88255274378863047984037892) (lf 120410416455883) (lf 9298240007367613317292) (lf 12482723857))) (node (node (node (lf 73735) (lf 125358553464916) (lf 73735) (lf 73735)) (lf 12685025453) (lf 53332287348761) (lf 3227913)) (node (lf 117108525703317) (lf 1116994424628641944) (lf 69825364451359) (lf 3342661)) (node (lf 10537361557) (lf 13624729795) (lf 15638257833) (lf 14630821978)) (node (lf 30239724216359) (lf 6241755205) (lf 131407411994799) (lf 17046839422))) (node (node (node (lf 1286277) (lf 123159932829786) (lf 1286277) (lf 1286277)) (lf 16040452263) (lf 52232909840411) (lf 3424537)) (node (lf 118209782145171) (lf 4094124085) (lf 9371954918371161194654) (lf 3490139)) (node (lf 10671579287) (lf 1630279) (lf 1630363545428901930) (lf 10201653272)) (node (lf 8486285992611741450374) (lf 14027448523) (lf 13577312605488242360368) (lf 100066832859176))) (node (node (node (lf 1695919) (lf 16644866148) (lf 1695919) (lf 1695919)) (lf 103366442524820) (lf 51133398294557) (lf 3227943)) (node (lf 7969822190145161576596) (lf 1135011022429913244) (lf 1603338648727093284) (lf 3359079)) (node (lf 1008894837821472912) (lf 15638143175) (lf 13429720636300764741676) (lf 15435874311)) (node (lf 8560118009301034107016) (lf 15101206733) (lf 16980484317) (lf 125356405981236)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 121510330671253) (lf 138555110064352)) (node (lf 29138736029715) (lf 3825541145) (lf 8265136760400524181660) (lf 3506491)) (node (lf 981886983952621714) (lf 140200551833759) (lf 62129454243941) (lf 3416479)) (node (lf 125905692565667) (lf 129206509461699) (lf 62129856929871) (lf 14630469649))) (node (node (node (lf 1122439) (lf 16644735060) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 136904298930391) (lf 3260685)) (node (lf 7822122132367603810436) (lf 34638710399003) (lf 123710025195679) (lf 3440973)) (node (lf 12684894365) (lf 46734412128323) (lf 15638241449) (lf 15435874309)) (node (lf 88859811120685952352403462) (lf 14027432139) (lf 140203773452463) (lf 102264782405656))) (node (node (node (lf 1679517) (lf 16913219674) (lf 1679517) (lf 1679517)) (lf 3288703017) (lf 14832853195) (lf 3195163)) (node (lf 7896026202252887867526) (lf 4094074925) (lf 1843297) (lf 3408225)) (node (lf 14966579351) (lf 15503777987) (lf 130857723322570) (lf 12080701492)) (node (lf 89462576903014139050622984) (lf 13893198023) (lf 16175194289) (lf 123156577386536))) (node (node (node (lf 401425) (lf 131956831289446) (lf 401425) (lf 401425)) (lf 1499191) (lf 123709890977997) (lf 3457321)) (node (lf 1269787) (lf 4228341815) (lf 129757943210180) (lf 3457387)) (node (lf 11208532131) (lf 15638143173) (lf 139104127639781) (lf 16107233392)) (node (lf 58827831877675) (lf 1745091) (lf 2089087) (lf 16644472884)))) (node (node (node (node (lf 73733) (lf 126456320278586) (lf 73733) (lf 73733)) (lf 7315234853) (lf 12617996333166656798742) (lf 3219847)) (node (lf 29139004497941) (lf 101717107875993) (lf 53332690034775) (lf 3375425)) (node (lf 2214830101) (lf 1441185969646010416) (lf 132506789404901) (lf 10201636888)) (node (lf 125906229469349) (lf 1053955576194228418) (lf 62129856897071) (lf 15436226662))) (node (node (node (lf 9739988966106397196292) (lf 123159664394326) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879702699) (lf 136904298930389) (lf 3211535)) (node (lf 47830836387863) (lf 105016045559963) (lf 140202699612375) (lf 3473749)) (node (lf 8117414157133615939732) (lf 11953940561512599404548) (lf 9150666052579048063144) (lf 16107217008)) (node (lf 100617059377319) (lf 14027432133) (lf 9372026984762365821102) (lf 123155503644696))) (node (node (node (lf 385041) (lf 128657893703776) (lf 385041) (lf 385041)) (lf 1482805) (lf 14967070875) (lf 3522845)) (node (lf 84628054252200188107194376) (lf 103916399665309) (lf 12986944728738600452128) (lf 3514795)) (node (lf 2214846489) (lf 127007486173379) (lf 1941613) (lf 14228185172)) (node (lf 97318121824421) (lf 16040714439) (lf 1040439) (lf 16912810024))) (node (node (node (lf 1450129) (lf 131957099724906) (lf 1450129) (lf 1450129)) (lf 105015642742935) (lf 139103053766869) (lf 3391789)) (node (lf 10404224882845128286226) (lf 4228309039) (lf 1062977070777794724) (lf 3342701)) (node (lf 1351717) (lf 1044949476048404616) (lf 139104127639725) (lf 2064519)) (node (lf 10994520702001000833058) (lf 1761427) (lf 17114587327) (lf 116560447045686))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456051843126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361715875) (lf 48933972254741) (lf 17114800369)) (node (node (lf 10134659219) (lf 16913399920) (lf 10134659219) (lf 10134659219)) (lf 104465886920854) (lf 139103322218709) (lf 3424565)) (node (lf 102815008776339) (lf 96114251522628260181950494) (lf 128108608413863) (lf 3457393)) (node (lf 55528357437477) (lf 58829979623499) (lf 139104127590573) (lf 12080021521))) (node (node (node (lf 1220741) (lf 117661971955796) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 1777753) (lf 3383707)) (node (lf 99516339626131) (lf 136901614280857) (lf 69825498701855) (lf 3522881)) (node (lf 6241624093) (lf 13356277955) (lf 16175145191) (lf 14228168788)) (node (lf 8412526040113757855876) (lf 7315497035) (lf 140203907735759) (lf 2064401))) (node (node (node (lf 368657) (lf 16644751446) (lf 368657) (lf 368657)) (lf 12819226795) (lf 16711884953) (lf 3211543)) (node (lf 118208171548823) (lf 103366643761306) (lf 140202699579551) (lf 3391835)) (node (lf 10805829787) (lf 15369674949) (lf 1630363545496281130) (lf 17046683653)) (node (lf 127005875298467) (lf 8707854109071898132676) (lf 13577312605488510992432) (lf 16912678936))) (node (node (node (lf 1695879) (lf 126459138850916) (lf 1695879) (lf 1695879)) (lf 1387139475112755220) (lf 53332555817037) (lf 3522851)) (node (lf 101715631349909) (lf 139100905971869) (lf 1603340847951945796) (lf 3457381)) (node (lf 6509830169) (lf 15637995717) (lf 59930565189677) (lf 15033171975)) (node (lf 8560081976655523119240) (lf 62128917192781) (lf 16712016057) (lf 117659824472116)))) (node (node (node (node (lf 1204359) (lf 16912924726) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 14564368533) (lf 16980517089)) (node (node (lf 1237139) (lf 17047715966) (lf 1237139) (lf 1237139)) (lf 3825655833) (lf 139103053717709) (lf 3408183)) (node (lf 837756402579759250) (lf 140200551866543) (lf 1071984270166769830) (lf 3449251)) (node (lf 99517145063587) (lf 129206509478091) (lf 1957999) (lf 14227767313))) (node (node (node (lf 188423) (lf 126458065109076) (lf 188423) (lf 188423)) (lf 12684992677) (lf 53332287332377) (lf 3178765)) (node (lf 117110136316053) (lf 1116994424494424216) (lf 123710025195735) (lf 3162439)) (node (lf 12684861595) (lf 1630403) (lf 16175145189) (lf 15033475168)) (node (lf 56628003282983) (lf 7315497029) (lf 140203773485263) (lf 92369177608216))) (node (node (node (lf 1417349) (lf 126458467762266) (lf 1417349) (lf 1417349)) (lf 16040583343) (lf 1558297154291458122) (lf 3490073)) (node (lf 118209782210711) (lf 4094124077) (lf 9371954918371161129118) (lf 3539291)) (node (lf 12819095707) (lf 12027664488512300269574) (lf 131407546245323) (lf 11274616839)) (node (lf 1384489) (lf 14027448519) (lf 13577312604388730732592) (lf 102265856147496))) (node (node (node (lf 927837191354318982) (lf 16913301604) (lf 927837191354318982) (lf 927837191354318982)) (lf 101167217803412) (lf 53332555767885) (lf 3375401)) (node (lf 7969822186296669536392) (lf 1135011022429847708) (lf 130307766132901) (lf 3359083)) (node (lf 1008894837687255184) (lf 14564253833) (lf 13429734148748914294828) (lf 15436144742)) (node (lf 1400875) (lf 8855446076609906966672) (lf 16980484285) (lf 126455917625396)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 990910679573102740) (lf 3162371)) (node (lf 46730922074131) (lf 101717107974313) (lf 9298167940976811344028) (lf 3277117)) (node (lf 1286173) (lf 860289795624386718) (lf 57731273498665) (lf 3359103)) (node (lf 125906229436579) (lf 129207314800843) (lf 62129856929839) (lf 15033171985))) (node (node (node (lf 1237127) (lf 16913170516) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 16711885015) (lf 3293453)) (node (lf 7822230218758660702340) (lf 1414164371881812010) (lf 123710025162959) (lf 3375445)) (node (lf 12684861589) (lf 55530505150531) (lf 16712081641) (lf 15436128358)) (node (lf 96218610196643) (lf 13758980293) (lf 9372026984762366017742) (lf 116558433779736))) (node (node (node (lf 1679533) (lf 139652607492186) (lf 1679533) (lf 1679533)) (lf 7583703085) (lf 14832853147) (lf 3244315)) (node (lf 1253401) (lf 4094074909) (lf 53332689952801) (lf 3440993)) (node (lf 14966841503) (lf 14430101703) (lf 130857723322538) (lf 12214255623)) (node (lf 89464347826477860678582308) (lf 14966972619) (lf 8892402629997261095088) (lf 126455112319016))) (node (node (node (lf 663569) (lf 16644882534) (lf 663569) (lf 663569)) (lf 4228309031) (lf 139103322218715) (lf 3506473)) (node (lf 50031738724379) (lf 4228341807) (lf 129757943210148) (lf 3506539)) (node (lf 11476967587) (lf 15637979273) (lf 130307900350669) (lf 2031623)) (node (lf 58827026554915) (lf 1745043) (lf 1720444884026638398) (lf 16912908340)))) (node (node (node (node (lf 172037) (lf 131953878499386) (lf 172037) (lf 172037)) (lf 7315365933) (lf 14564384919) (lf 3227907)) (node (lf 46731190542357) (lf 136901614297257) (lf 53332690034767) (lf 3408193)) (node (lf 4093911069) (lf 1441185969646010400) (lf 136904835916005) (lf 11275378728)) (node (lf 125906229502117) (lf 1053962173263995074) (lf 69826438324327) (lf 15704342545))) (node (node (node (lf 9740061023700435124228) (lf 125358687682646) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702695) (lf 16711885013) (lf 3244303)) (node (lf 84022336846697872777953286) (lf 103916399583387) (lf 122610245099679) (lf 3490133)) (node (lf 1302559) (lf 14295802051) (lf 1925227) (lf 2031621)) (node (lf 127005338443943) (lf 15906513101) (lf 9372026984762097385646) (lf 125354526933016))) (node (node (node (lf 647185) (lf 131956428636256) (lf 647185) (lf 647185)) (lf 33538661720085) (lf 14698504347) (lf 3359007)) (node (lf 84122774184073) (lf 139100906021045) (lf 12986944728738332016672) (lf 3539297)) (node (lf 6509830175) (lf 127008023044291) (lf 62129722712165) (lf 14362001415)) (node (lf 128104447402149) (lf 16040845519) (lf 843863) (lf 139649252048936))) (node (node (node (lf 1712273) (lf 16644915306) (lf 1712273) (lf 1712273)) (lf 104465954168998) (lf 121510733455517) (lf 3440941)) (node (lf 102815008792731) (lf 4228309023) (lf 1892455) (lf 3285391)) (node (lf 55528088969251) (lf 1044953874094915720) (lf 139104396091621) (lf 17046683655)) (node (lf 102815948431523) (lf 1794243) (lf 140203706269886) (lf 117659958689846))))) (node (node (node (node (node (lf 1204357) (lf 128655075131446) (lf 1204357) (lf 1204357)) (lf 129205167055019) (lf 1531274456747122756) (lf 17114800353)) (node (node (lf 10403094675) (lf 139654083887216) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 123709890928797) (lf 3473717)) (node (lf 120407194820755) (lf 105015911309487) (lf 130857454854342) (lf 3482023)) (node (lf 55528894308389) (lf 58829979639883) (lf 8855504637150434525356) (lf 12214255633))) (node (node (node (lf 1351813) (lf 119860995244116) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 53332287348821) (lf 3178761)) (node (lf 117110136283283) (lf 136901614182553) (lf 69825364451415) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 13624713411) (lf 16712016103) (lf 14362386518)) (node (lf 1368103) (lf 5436448837) (lf 140203773485287) (lf 2064529))) (node (node (node (lf 630801) (lf 16913186902) (lf 630801) (lf 630801)) (lf 16040452267) (lf 9150593986187843240088) (lf 3375385)) (node (lf 118209782161559) (lf 104466155389082) (lf 9371954918371161194702) (lf 3440987)) (node (lf 10805829783) (lf 125908377247941) (lf 13355938164705535279146) (lf 17046741118)) (node (lf 127005875364007) (lf 1695823) (lf 111225344864161882050265136) (lf 139648178307096))) (node (node (node (lf 1433759) (lf 128658162139236) (lf 1433759) (lf 1433759)) (lf 1387141674136010772) (lf 53332555816989) (lf 3227941)) (node (lf 101715094446217) (lf 851282596235411612) (lf 1603340847951945764) (lf 3506533)) (node (lf 123705863954589) (lf 13356277897) (lf 62129722662989) (lf 15301640199)) (node (lf 8560118005452542083208) (lf 14027448525) (lf 16711884985) (lf 119858847760436)))) (node (node (node (node (lf 1335431) (lf 139650191573046) (lf 1335431) (lf 1335431)) (lf 1053944579064430763) (lf 14832803989) (lf 139654890127584)) (node (lf 1269907) (lf 3825639465) (lf 139103053717661) (lf 3359035)) (node (lf 981871590655615122) (lf 140200551866527) (lf 130857387475110) (lf 3187075)) (node (lf 125905424130211) (lf 129206375243971) (lf 62129856929895) (lf 14362001425))) (node (node (node (lf 319495) (lf 128657088397396) (lf 319495) (lf 319495)) (lf 15906218149) (lf 136903762043093) (lf 3195149)) (node (lf 117110136348821) (lf 1531963) (lf 123710025195727) (lf 3211591)) (node (lf 14832345243) (lf 1663171) (lf 16712016101) (lf 15301640197)) (node (lf 56628540153895) (lf 7315628109) (lf 140203773485231) (lf 98966247473176))) (node (node (node (lf 1679493) (lf 131956025983066) (lf 1679493) (lf 1679493)) (lf 3288719401) (lf 1558297154291458074) (lf 3522841)) (node (lf 6715326495144419672198) (lf 4094124061) (lf 9371954918370892693662) (lf 3318163)) (node (lf 14966579355) (lf 12027736546106338197510) (lf 131407546245291) (lf 11275395112)) (node (lf 22542605918217) (lf 14966989007) (lf 16175194349) (lf 116559507521576))) (node (node (node (lf 139273) (lf 139653278580836) (lf 139273) (lf 139273)) (lf 103366241058964) (lf 53332555767837) (lf 3408169)) (node (lf 7969822190145161576584) (lf 1135011022027194524) (lf 128108474179749) (lf 3391851)) (node (lf 1335331) (lf 15637995657) (lf 132507057873125) (lf 15704342535)) (node (lf 58827026571307) (lf 1761493) (lf 16980353213) (lf 128654940913716)))) (node (node (node (node (lf 1597603) (lf 123157785346106) (lf 1597603) (lf 1597603)) (lf 7315267629) (lf 1761367) (lf 3187075)) (node (lf 46731190509587) (lf 101717107974297) (lf 9298167940976408625308) (lf 3309887)) (node (lf 2214830107) (lf 1144019321196232862) (lf 62129454243881) (lf 3383707)) (node (lf 99517413531813) (lf 129207314768067) (lf 69826572574823) (lf 15301640209))) (node (node (node (lf 1368199) (lf 139652204838996) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 14564384921) (lf 3326221)) (node (lf 7822230220957683957892) (lf 1414164371881811994) (lf 123710025162911) (lf 3391829)) (node (lf 14832345237) (lf 55531042021443) (lf 16175145129) (lf 15704342533)) (node (lf 100616656707747) (lf 14832738507) (lf 9372026984762366017710) (lf 117657945423896))) (node (node (node (lf 918828892453732484) (lf 125359358771296) (lf 918828892453732484) (lf 918828892453732484)) (lf 7583703081) (lf 121510733373595) (lf 3277083)) (node (lf 84628054252200188107210772) (lf 11658617006051033448476) (lf 12986944728738600517712) (lf 3473761)) (node (lf 8191210140627843104918) (lf 15503843527) (lf 129758144315562) (lf 12214919222)) (node (lf 89464347826477860678582280) (lf 16040714443) (lf 1040487) (lf 131952670539816))) (node (node (node (lf 1187977) (lf 16913317990) (lf 1187977) (lf 1187977)) (lf 11437260579666835849238) (lf 123709890977949) (lf 3522857)) (node (lf 50031738740763) (lf 4228341791) (lf 127558718357668) (lf 3539307)) (node (lf 11476983971) (lf 1044953874766020804) (lf 130307900350637) (lf 2031751)) (node (lf 58827831894059) (lf 1794263) (lf 17114718431) (lf 139650057355316)))) (node (node (node (node (lf 303109) (lf 16644522042) (lf 303109) (lf 303109)) (lf 90673421238059478307651620) (lf 14967038103) (lf 3482023)) (node (lf 46732801155093) (lf 136901614297241) (lf 69825498701915) (lf 3440961)) (node (lf 6241394717) (lf 1441185969377509408) (lf 15638257893) (lf 12080685108)) (node (lf 6641602578041397330052) (lf 1053962173398212802) (lf 132507192090855) (lf 16107044881))) (node (node (node (lf 11342651529) (lf 126458199326806) (lf 11342651529) (lf 11342651529)) (lf 12819243183) (lf 14564368537) (lf 3293455)) (node (lf 84023517546408279781031942) (lf 104466222637226) (lf 140202699612367) (lf 3539285)) (node (lf 2214846487) (lf 15369543875) (lf 61030211084363) (lf 2031749)) (node (lf 127005875314855) (lf 14832738501) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 9961593105864873607174) (lf 16644833376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363464596172608667668) (lf 999920078253801626) (lf 3408159)) (node (lf 101715094462613) (lf 139100906021037) (lf 12986944727638820388896) (lf 3375461)) (node (lf 2214830105) (lf 127008023109831) (lf 62129722712141) (lf 14362402902)) (node (lf 128105521160359) (lf 8781650092566125297862) (lf 843831) (lf 100067638165556))) (node (node (node (lf 1812111379) (lf 16913350762) (lf 1812111379) (lf 1812111379)) (lf 104465954168982) (lf 139103053766861) (lf 3457325)) (node (lf 120407194837147) (lf 8523341879) (lf 13208364209916567142438) (lf 3375473)) (node (lf 29140078338083) (lf 1044953874766020744) (lf 132507057823949) (lf 17046757502)) (node (lf 129204227498147) (lf 1794195) (lf 17114833145) (lf 119858981978166))))) (node (node (node (node (node (lf 1335429) (lf 131953610063926) (lf 1335429) (lf 1335429)) (lf 129205167022243) (lf 1531274456747122708) (lf 16980582641)) (node (node (lf 1220755) (lf 2064632) (lf 1220755) (lf 1220755)) (lf 3825655861) (lf 139103322218701) (lf 3506485)) (node (lf 120409073901723) (lf 105015911309471) (lf 130857454854310) (lf 3539313)) (node (lf 55528894341157) (lf 58829979607107) (lf 9298240007368015970476) (lf 12215001142))) (node (node (node (lf 1613957) (lf 123159530176596) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 48934106603545) (lf 3211529)) (node (lf 99516339658901) (lf 833265998702641304) (lf 52232909938719) (lf 3227973)) (node (lf 10805813403) (lf 1614019) (lf 136904835915945) (lf 14630469637)) (node (lf 30239321546787) (lf 7315529805) (lf 131407411994831) (lf 17046683665))) (node (node (node (lf 9887797121271134814212) (lf 139652339056726) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 1794139) (lf 3408153)) (node (lf 100615985488019) (lf 1548349) (lf 8265145767599913156766) (lf 3473755)) (node (lf 12819112095) (lf 8412670172895966150788) (lf 1630362445917274154) (lf 10200743943)) (node (lf 6715398561535624495238) (lf 6375989323) (lf 13577312605488510795824) (lf 98967321215016))) (node (node (node (lf 1695903) (lf 131956697071716) (lf 1695903) (lf 1695903)) (lf 103366442524836) (lf 51133398294605) (lf 3309861)) (node (lf 7969714099905612644488) (lf 1135011022429913260) (lf 13134568226422339960868) (lf 3539301)) (node (lf 1008894837821505680) (lf 14027382921) (lf 62129722662957) (lf 15301927012)) (node (lf 8560118009301034123400) (lf 15101206735) (lf 136904768684216) (lf 123157382692916)))) (node (node (node (node (lf 1597575) (lf 116560715481146) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 121510599237829) (lf 139654621692128)) (node (lf 1220629) (lf 3825639449) (lf 9298167940976811344076) (lf 3391803)) (node (lf 981886983818403986) (lf 140200551833775) (lf 1908841) (lf 3219847)) (node (lf 99517413499043) (lf 129207314784459) (lf 69826572574827) (lf 14362484822))) (node (node (node (lf 581639) (lf 131955623329876) (lf 581639) (lf 581639)) (lf 15906349229) (lf 15101272279) (lf 3244301)) (node (lf 6641530511650192507012) (lf 34638710399019) (lf 140202833862875) (lf 3391821)) (node (lf 10805813397) (lf 1613893) (lf 136904835899561) (lf 15301910628)) (node (lf 56628003266595) (lf 100344827939109294114947140) (lf 140203773452495) (lf 100065759117336))) (node (node (node (lf 1417373) (lf 16644784218) (lf 1417373) (lf 1417373)) (lf 7583703087) (lf 1558296054712582170) (lf 3162395)) (node (lf 7895918115861830975622) (lf 33539064504365) (lf 9371950412022486253726) (lf 3375457)) (node (lf 12819095703) (lf 14430036163) (lf 130307900137643) (lf 12080021511)) (node (lf 57727112241189) (lf 16040730831) (lf 132507192107217) (lf 117659019165736))) (node (node (node (lf 270353) (lf 128658296356966) (lf 270353) (lf 270353)) (lf 846777897163456660) (lf 123709890978005) (lf 3424553)) (node (lf 7969822190145161560200) (lf 1564735) (lf 130307497435301) (lf 3441003)) (node (lf 1306066984232058915) (lf 15638077637) (lf 139104396091627) (lf 15704580202)) (node (lf 58826892337187) (lf 1794261) (lf 139104060407996) (lf 131953475846196)))) (node (node (node (node (lf 873787397950718084) (lf 125356808634426) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 6376054807) (lf 3195139)) (node (lf 46732801122323) (lf 136901614297269) (lf 1826911) (lf 3350935)) (node (lf 1946378261) (lf 1144019320927797406) (lf 62129454227497) (lf 3408255)) (node (lf 125905692598437) (lf 981897982156300482) (lf 62129856897103) (lf 15435874321))) (node (node (node (lf 1630343) (lf 119861129461846) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 136903762043033) (lf 3162383)) (node (lf 1237015) (lf 105016045559979) (lf 122610245099727) (lf 3424597)) (node (lf 14832607389) (lf 55531042086981) (lf 16712016041) (lf 15704563818)) (node (lf 127004935774371) (lf 15906480331) (lf 8855513644349823500462) (lf 119856968712216))) (node (node (node (lf 253969) (lf 126458870415456) (lf 253969) (lf 253969)) (lf 1080961229026328720) (lf 14967070923) (lf 3440925)) (node (lf 84628054252200188107210760) (lf 103916399665325) (lf 12986944728738600517664) (lf 3490145)) (node (lf 1318945) (lf 15503909063) (lf 130857655943338) (lf 14227767303)) (node (lf 89464347826477860678565896) (lf 14966972615) (lf 1040471) (lf 16644374568))) (node (node (node (lf 1319057) (lf 139653412798566) (lf 1319057) (lf 1319057)) (lf 105015777091751) (lf 121510733455565) (lf 3195179)) (node (lf 50031738707987) (lf 8523341883) (lf 129757741613220) (lf 3309933)) (node (lf 93469629776035) (lf 972891882010476680) (lf 139104127639757) (lf 2064391)) (node (lf 58827831861283) (lf 1761475) (lf 17114718399) (lf 102266795671606)))) (node (node (node (node (lf 565253) (lf 16912957498) (lf 565253) (lf 565253)) (lf 11879686315) (lf 122609976533143) (lf 3514795)) (node (lf 46732801187861) (lf 101716973658265) (lf 53332690034719) (lf 3473729)) (node (lf 4093878293) (lf 1441184869865881632) (lf 128108608659625) (lf 12214255621)) (node (lf 8412490009117514285188) (lf 1679437) (lf 132507192058063) (lf 2031633))) (node (node (node (lf 6198790635083801870468) (lf 128657222615126) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 136903762026649) (lf 3391763)) (node (lf 100615582834835) (lf 104466222637210) (lf 140202699612319) (lf 3359063)) (node (lf 6375596059) (lf 14295867589) (lf 61030211084331) (lf 2064389)) (node (lf 100617059360931) (lf 15906480325) (lf 62129722695761) (lf 131951596797976))) (node (node (node (lf 1302663) (lf 16913268832) (lf 1302663) (lf 1302663)) (lf 1387141674337476644) (lf 1810525) (lf 3391779)) (node (lf 101715094462601) (lf 139100906021021) (lf 8302034753247350751392) (lf 3391845)) (node (lf 53328528777241) (lf 8486466157489704943750) (lf 62129722712109) (lf 14630469639)) (node (lf 128105521160357) (lf 1712209) (lf 712759) (lf 102266661453876))) (node (node (node (lf 1812127763) (lf 139653681234026) (lf 1812127763) (lf 1812127763)) (lf 101167352037526) (lf 139103053766813) (lf 3375413)) (node (lf 102814874558611) (lf 8523341871) (lf 131407277777095) (lf 3408241)) (node (lf 55528894275619) (lf 1044953874766004360) (lf 132507057823917) (lf 10200743953)) (node (lf 129205167038635) (lf 981902380739608722) (lf 17114833137) (lf 123157516910646))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a963a286b08d2f1cdc357468f8e3a1a9233ec7190d2d19ee399868e8cf31cbc33e42398e3619ea0d0c7290cf100c6010803080f300940d0406b847201e201fc021007d00e60368038807701b401d4039805200e201dc0290075003e007806a801b0034035400b801601aa00bc771002d1b663ae80168d9b1d6400b46c98eaa005a361c779002d1b063ba80168d631df400b46af8ede005a352c751002d1a5e3a480168d1f1dac00b467d8ece005a33dc74d002d19e63b0801680c3018400b405f80be005a01bc037002d00d601a8016806300c400b406380c6005a019c033002d011e34b804680bb1b3402e461b8df6186a001c7090005199638486648c531c2431446778e1e19da320c70d0c8118fe385863e875f1c441d746598e2219620b7c71102dd020638880808cc71c4436146618e221a3a0a0c7150281197e38a86c08c7b1a9431e41258d4a0492326c6a50c99197636c86c8843b1c1410e43af8d5e0eba32dc6b1075d087633e821c8cb319e410e46578cf608720b7c65f02dd18fe330816e8c7b198c0b741418cb6050231ac65d0281049632c81248c63195c09240818c7e020202ec63d00b9011e31a80468c5f18bc023461b8c62011a001c61b00050266147809891eb00dc4a648ad8a3a253a1f5c513123d06c601b88ac831300740c440bd805602f205dc02b017500b601681b0869700bc1a5434d805e0d3219cc01f067100e600c80388077006401d421f8a5a22e20d0c221034101e603c821e86bf009c47a4169806e0d7a03dc07b07d502be01180ae8167008c05940b1804602c205ac023016901de03b8168807f00c401f416b80ee05aa452c0371149033601980cc819f00cc06740d1806603420e3c035038d095e03c8256834700940d1416780ee059a0e4c03503910d1e0138346833f00940cf419d804a067249cc3b312710ba601382e8843f087c12b497d82c60a3c18d497b826e12544bcc05305d925de1ae850c92eb0e4c2d385508de31c14378497386ae10bc1ba46838e161a0a376c7110dd913e61a084f892e3053415f496f83fe0af231bc63700b925b6112820a8c67011c36686328e071c0c38286d48c2f185c00146a78e121a9a4b5c205057906860b981a092d305d415e49678b1617ea4b2c3e909bd258e10382bc92c30cf42784349865e0d241ef837692bf0d04278457f858a0af409586388afb15fc2be46ab8e1a1aaa4aec1bd04f5256e28b891092af255c2ec89598bbe211a4abc7fb0bae20324aac8770bae20f24a9c1c305052546028804f0b09253e1aa850892270af416183071225253618388a4929712342458054890f121c244805485cb014402982e492930a74062894b01da0db44a4494b825e059c0a3827c9293108413e827f0bf2237a4a3c153062925162128404928709ac1338133016125060c684f291a700d4469493f8eea01aa49ec45d065a0e6231bc70d0c6d24ee389825e92730c941cc493786120a0a49ac2550b9524ce28884e28d6f1c2c35b46e18e161b82324c70b0c9124c604482be925f24a434f492d8a4a179a495c51b0a0d24a63828702917b147c27a46bb8d7622f413049278ab61392492c011002a0ffa31dc63b00b91b5e36c86d692470a7407649218cde1b4a48fc18509c901d603d8075123b0d5c292843306f9246e215891982c6135a48bc09d04c52456300849092270234086491184aa170a3d2c5fd0f49243e1fe810a921b0a6c13f490b83861432351c1c30a11188631086a28ac30a5c133415d8ac20cdc271409982ba026406a46178e1e185a484c163063d18b6316805c920f085c109831e920b056c17d831c8813027420449038a521412315c62b008d230e04e84068c2b230c27146138c2a184a480c09d04c123fe0f881f7089a112c07980f7070e0e0c44e42e9864a0ecc1a342e785d2013c17348fd837a079a47dc3bb077213c247cc5a10382141a47bc5bd06ae223a477c35d11dd23d61de8346885b211c2168834914311fc45048f386aa1412478c1b504fd23be2cf850491db070c13f48eb8932135a474c1a50a0d239e22185e691cb14b42f346bf8e2a1afa471c2a30bcd1ad635a87110da1238614b85e68afb15f402a46758c4219d2337c70b0cdd237e0a982470629237614d88db8a6e179a46cc34309e1235e18482be91ab0d5c28246478d02191a469c24700d5234634d86818e221a0236fc7110dbd192e36c864a8c9f1c3432746518e1e1942338c2db057d187630e8670919f160c02a48cd8a361412465c1bd04fd23261ab8420918f146c2f348c58a6e22e245bc537116d1a2631086888c3f187c35d48c388121b8e37187050d71230613188bf8d7622f636c868691771c4435a48b98866179a45bc2a10bcd22d6274871391461a12346c7150e2519a638486688c47188c34648b386ae1422458c29704fd22be1ab85250a111ba638a86e8914b0f6445248ad8b620f6403548ab840e155a454c55b0a85229e0db85270a111bae38a86ea914b092c0354897912e000a451c61d0dc5226e00181871135228623e8054913f0b7c44c46398aa6155c11783b700a918b631c8619808e186431646138c26000a44ec0031137011c309870d0c5522662bc857700a9225e02e86170e1e18e244ac63900b9224e0db8508912306f4284488f90d221cc2888880911b20c4421842510b9) (ReplayFast.packedGroup 6 0x10ac21287190d920a7446140238042002400380050d861ac42118a0109060fb4392873d08461c8439584290e320a7401140218e4200240038005004a008438e8718809716a451f40218e4200940048007000a13240028009000e008434987330d621abc0028009000e1b0c08f86070876149402640278292033a010c71b004a096406981cb0556179404e867b0e5e012c38d81850d261ccc012825901a6072c1558009000a001c29289a30dfe19b4013802106fe0f7c50281e90e71281633d872f030a1a4c399804b04aa145c2e481d3137b162c47449a38d02098a38dc0250e42002400380050e360a6c357474585a2061c12e425184a2060c0e947238bc60dfa38ec29d0d5d1a4e0048007000a1754526873c8cfb1a4c39544c98e3a0a5c35741a181960a0a0a2c1c904922912012c009000e001401286ae8093058c06a40258012001c0028025147a1caa012c025145e1d12011c049004600840a24025937a002400380050d62181c00b84c90d1e1c8450287230096230c33e809d02c6068436986db0c92188406a80b704fa0bbc18e85d504aa1ccc012871a834300240028007118619f40b181a1000a001c0048a0513461c8a0d0c009000e00140d04a05948e1d141f689bd8bae1c92461c721086e26f2025c007000a002414284c90d1e012c146823880971cf4142853700960024003800503d100963908021004a149c502423d847a095a33dc73d118619ea4c8c2470391230e0138025132119ee461873d00120014003867b0baa28a211ac58d0b8508ce11a823306311c86390873d000a002400385d9149b28b43a24a4b85b609b24d3c2d1134d084e1098318949308141624a47918617f439e4a458482154a521c24b062d2906102830b0589267e169899e93ef149c2f341a189ae12740d049a388c206861fa81a09187002400380050d611aee04e84270d76230a349c005000e002451e443980fa03e2091c61b0d25047e0048007000a1b0c21c89f6823b0bd44d1411b863a046c18c4119823e0c6c08e8119080d047e091811f080d28fe1028552947b182435841e98c0e1ac2025c04b004200940f281e90476095a51dc25503a526f60118021137928e612a870a946f061428b825513f21a7418c414581de03ac0a28166809b009c010804d146b0dec4ec837e94671094518c16311861ad426b4a2f800a001c0048a2d8bfa1ac2515c5250a0d28a62fe8744944f22fc2024a25866e0cd444e4a238aea15cc02a4a218546287e0558268943b0cac1e5816894370b84171805494330c8c0b44a17857e088c1624a15857e0b0c121896c942706642794a118a2e163c2718a0f92b61b7c37f4a0d852e22c413d8083060e033a505c297052a1d4244dc309057905fe0bf889a94130a5c13d4a07898216bc2fd4a05837a0a6c0f2409181220982501c00d001e00ca500c023004e104a4ffc24f063124061478900924f145c0c2892693fb01cc03885c8919f160446749fb935606143ca49f98dc213924fbc023004e1c8c241841293eb189401c4997866e15944cb49f388ce10124f8c5210bcd27be14881630639275e2b8851d13ae154a4f6c51d11b127ae2b389e98c5218ba4f3c6210db504860b0812109ad279622188e493c714b4279477980e61de24d8c28f1361278629288d493bf0a74496c4431259248e06284371245277632f86ce93b70bdc4c1c2c9130527661e5807a93af1b6427949d5813e101a4e9c3e309a915ee28c857b09e5274623289d092fb0bdc164897c93a303cc22649cf8a0a20f24e6c6610d35272e28e88d4939315c42f749c78ae213da4e2c3f51085270e28984e89383003435749bf8cc20ad24dec0c501d526ee04b84068fdb1fb42c787ee9373216c2c78858932b26544c749b7865e13d24dac637112a18ec001862b132a26a24d9c175041126c616489a4935f0bc440649ad8d76101a4d5c06d00e2075a4d4c33108092196433858f10c90b3e16789a78302097a4d2c09d12fa234413049a3859226860ad831a933f027c130499d801e002c01a499b8a860e8c2a449998aea13da4cbc18509cd2656236846b0c31264e04e88c1131d264628d84f4931f10ac46147978f2e1da4316498d8a6622124c5c4f509e208b40ce4989818a09f24c3c2550df52616440858f10f5260e12a828d063126060548412843b060c165825103e2087209ec0f71139045632f86eb11fe150a03fc13d00fe045407c4563906a175c411421d8ac608724bfc46b066e1012412c827104a1264411494d85921c3a424c94d12fe2124252883892ff12742508836929b2184423849910a51df61e683d706f915fe103857e8ef30f8c1f0862c868b0d1427b4775848a09240bb4771838214323b7c06907a6155c38282088ed717642ea88028ecf16342a0476180ca1332264c025004609aa262c4c900ce13123aec06300be13323acc151019d1d5628b88688e53004439443698a0e0da4286475190ba210c21487c08e9b01440854749806e00d428647418aa21c142c4473790121abc0ba827a8db305cc36c4729814a1c5613582690456067a388c43b12591c3e146870d830a097a385c2f105120c62384c43b11c91c162a882250aad1bee0b18291063d1b66110819c8d9b060c27240178e72005a364c7250db11b0e39186cc8d831c8436446b18e821b0a357c73d0d81)) (q (ReplayFast.packedGroup 6 0x1ee2584c839104610ac3da4b078c421b9a582c2b907122aca15cc45d057217ba281c50302ed2c0e1f7834707720d8c1ee4b0185be015257fc4b1028e137a57ec00b13812bee0a7814905892be6123831695ef14ac46c46a5801a1a924c6c55910da0ba41a38551077221fc1be855b13191a562d285fa86071a541814a7f94fe0c7257ac51f0a0d04f6079813c95e7091c0e34af1898613043614aef8386254c13d80c10555107e493855b141d03260e282830192107c3b84aed8d06195a575c461131d2b9e14c8ae695d314a4554c5af15512b9e18880c105010d6e0658ad08193068414180c915a20d6c01941a1862206821adc35b0a191a96005800f0d492b961ed815304960032571c5a90b4e0f0a570c0cb0622254c1fb83f900bd2b7e149895c8d93003c005800d0d91232e14988ca95bb0b343bc4adb87860c3c50885fa95b316ac2fd4ad78c7202c456ac04f033d2b4e0e2830f04f52b462d785b107852b3e1a98420959b0c242fd4acb8aae1c144d94ac98632234412f4ac7853a0a6c01f496f85ba25ba562c53708760a6c2f34ac39086177c404422384460832560c9050ef12afe0c684f4957b09544f74abb8316099a101c20300192ade0c782e104d90d1655b82e105c60d1255bc26d156e103438d85ee95730b0c0a5810c956f02b41364ab58a3a23ca559c5ef15630b7c16e8054955f0b7c38d4aad870618b21a2c0550e360d12555c3b70b11085e2d785fb07ae1432109c21704252266086805502960b740fd82bc80eb01d444c489f80ea227a450c0751141233e03a88ce913b01d444e48c380ea230a002c07500091c6e03a871a8e3301d438c457f80ea15fa006c0750019002e03a800a801f01d4007494980ea252233dc0750cf515f603a857c91eb01d447a448780ea121a264c075099106c603a81b0807f01d401f48a580ea229202ac07500a9120e03a8482845301d411441e980ea07a2011c2c3057a052c0114aa986aa142a553c5d711152a9603a86c30016003c00680370a1511de03a847b08ee0152551c12b02192a8614c898881230a3c0484a9f845a09b24e0c075001e270249fc075097a12fc49f4a9d934e186254dc0750cf6161a54cc0750332284c27a83bf114103361fc80cc85af01d416b4a9780ea14941bc8375088600fa54ac0750452154a53ac07504fe142453a850695270c2c15e82450bf525c60a98970952309240e3448580ea12042428054951f0ff41fd86b0951b15542a8824504112a2e121820895130f441948396872300541c8820a950f149c2834a858a5222ca064c0c905052a0e00980ce950316c42fd44398a3a141a09fc44f089604fc21c4a7f82b61de253ec1c50a0d29ee11582bc8e3b109424c84d4892b205c0c287ca8793013c24a43c380ea002c38e436786ca0d9c1e143b187920ec403d4a31885628c20dcc1b904f5012604e828f009129e603a800d001e002c3584a7786f60df41dc834694eb053c4524a73830a264a508c2490d8701d436145b58ab628422d9c07502520152249c5b300d216d2247c48f00a2124a51bc28d146d001e00e80068013007400447978e621e5a4d3c28d134d265e28b89968d9b144c366476f87b61dba538c5a50a1926ce12089b2804b05cc01248f391e629ba013c089004d24c615f8283029224c40674a6f80ea002c007800d0cf929b63eb81bd10e5234e03a88d28d8700343614a6b911629a62eb884494cf067427b4a6584aa1a0434d86fa94c7193435e4a61853a279252fc011032618e252ec28704bd238e21b88e294b71b6415e4a59865a0e5a52bc30904f52956062829504fd02be00880ae8f5318e450d801113391e9621a837e8f4302ac14f826a80eb01d43d487a50f41294e0b9819e85ab0b6c2f7412382460b52528c2070aa5293e45d8404949b00440b886388f33162c4f043a7875a0e9c26e40758baa175c3d080750f31291e0d18176948b118426b4a3f82e2067a3c7c5670c5501d603a878e947b0a8c4964721849e1c82517c31702ea0b12514c19304d9288e0bc84e49123147c4484a1d84aa0c7a50dc26b010618e20eec28303ba09f2502c5151221280e1be8a1906fd280616d82bc939b156c2a0499d84fe264413e4995802602c2385c2f10e16252e4e682b29287081c2aa48a184d6099c09988a0919f099c16bc2d705b20152461c26b04ce13cc27a8133077e22861178054913f0a84151803e913b00fc1bc4899878204dc02a454983ea15223c3c1bb0a0d1b063c3800d0016003c360475d803e007427347598a0e14141a881c3006d1d2605280ad02191d16212809f0e661cf635a84068e73022c3ac473382c211b426b472f84f609fc0a780ce8e570dfc50e837a8e4b09ac04386388e43094c3164005800a286a38ec00514051c6e00288ce8e33001451146c3800a26722bfc0050afd018600280608d2700143ae405f800a017a019c0050065018e0028062806b001401a4037800a00da33ec0050e9119ee002894a8afb00142be4487800a121a31cc0051285132600288a080ab001402a4483800a18e2114c005113107a6002889e82ff02740b1874501b22654313803a823f0ecc1cb404d8452095a012c2210411008e096810c804309a413682a1033d002619b833502fd001e0c1817b113900160048007000a1abc01180210cfa1c840048007000a) (ReplayFast.packedGroup 6 0xdc608384bf06e12dae08384b108b92d262968b0c96070aec100837116062d22590cb2100192d8e5b1810b16612d2625f800c968f250c3574b0d961a0412597c4ed06820b5c59782bd057e2d1c2d94b2987660ba416b84ed057a0afc59781090b6607fc0fd8b28820b2dc45b9859b0bde04141728b48820b0fbc5b98b710b3604142f782e10bc60bac01885370a4a2dac292853496d7282451f8b6b0b452de65ab80ce8ec301a43b04b778bb2202a5bac1c504f52dce17581050a4a2bfa45ac5dd10190bae08288b50a4a0baa45ac5fd02090bae1f782ea90070bc440142eb820a0cbc2878b71068e0ba42998537103e0bac43587d90fe6061445a894c85d7014c1fe82eb033e05cc2aa8b1f896e21d444187d910fa2c7c12a858d0dbe1bfc2e14b718a5a04125b7c5db10e90bae02882eb16db09b413382a301610416082851d16712d0e1708b429383017c4e04b4387fa2d0a5b5c9890f512da613d80dd05052d9e36183c3050102260448032935f26bc4104b6585ee20625abc151029211725a8c29304cd12be2ef883c86e317ec5ab845c837f1ecc4c387cc828706fc141410b8eea2c8a082cb51110e166c1f783fd068e0dbc174805106e2042c0a1860f0216221c1f782e9095e15542cd83f5006212fc22e8105158512be443859b07fa0fbc1b782e9068e01441b8810b0286017c1fa8b510c1e019403382e9006212fc22e85fb029216dc4a98ac28217221c1f782e90b360ff41a38051021611741fa8b65095e2c925b2cb510c1e221c1f782e90b360ff41a38051021611741b183f5097a17d458c8b6394de1dc433e41438962050a5b0c551048a15525afc0650b752d7634a8975097e17d45388553048229ba0a1c45d09be050c0854b5b832a099a5accb1b0fe12d5e1ea893896ab0bf43fb4b0f961e22225a9c1fd0aa904160a48105050605d402f4b5190f20fd45924b4f850609ec14a8738969b21743e0842b10612d2e0c287f290f317fc443459b88f20d7a2cac59b0b2a163c437459b90e2166c43c4b4987de0d1a5a3c1fb0d5d2d1643088350fea28c43e2447588ea01525a1c26d04ce0a540584b41826a04dc1364b3f852609aa018c031167b13b44f1c51d13c62ce61fa8b18965b0a5413542b98a66183215bc479110d00c61f7803107f60d7a075c069062900c601880eb05722cb44e482dd05be0adc02a83b30aa92cbe16b826c81d72ce407583fb0a5a2cba59dc3fd00bd2ce6075803107de0ba45898b3916560ba4007834700a62a3259cc24b0aa100c615c8031165a2cde2f78b3585ba0b7c1a08054966712ac4444b318b7229ba597c3fd0d5d1fb63f687f480632cbc075803116460c52018c5f900612cbe03389391625088e16482b4806303ac01883fb07fa2c8c02f8312824f01a41894031857213b4075831107f60ff401a803100662ca413f845d0446042c095812713c609b41b8853101ce0aaa15cc3ef05712ca649c832500c5125624a87de8e9b022406742b981d60ba43a68b2d057217e45948609165d2ca63a682e9165a2ca459882b90bf22c4c30784ad15f92cc63a682e9165a0ae42fc80eb0c162cbe1fd83f507fa1a4a596c0eb151d2c6e14388088e9b0ba458980eb16520c541748b1316561d3458d4b2b87f60ff4031474d801e002c3a68346965303ac5914b25964a2222593c8730baa2222111c08504452c962eb884296470fec1fe8060963f2c7c43542eb80a2014c17545358ed614ae40685dd10ed12de29a886a8957176440440eb87de03ac25b84ab09da2c74591800d020e054c22e8939040e154c28e852b0b752c8e1238b21840205da58ec30b061a0032255c4b701d60054197834705d2014c4a18363163a054c00688d304020c2c25585370a662c8416a8a469643222c435887d0fb216d44414b1f89c614d643e855b110512ae0a9800d060a0c2c10088d3110e0b540bb81a30a6a2b0c255860e963b0ae422e8107001a092c185877115ff222c2ea8874896f03ac1b7836306e22c74276852d0a5612dc49c8b1f001a2bfc0a98b1f001a053c210860f04ee2b0a58fc24b0486154a58ec0eb06c600541a382e916260144006824b163a0fd43b885a2963b00440858b1b8bf2117258bc621157912de25b8b1382a6052c22e44b7801a234c121817684ef0c44187800c81d70fbc07542238252042a075c4b700d2019c58984ed162e0e241c989e306e20dcc18a80eb01db180444340eb80220bbc44385ef000a0c4c111817704f209dc0758b1b106103ae07580ed025e02d258dc81d10ba1f044d887f096332c544214b17896e019c0348315162613b425b806700222c0c085812b0bde278c4434b158bb621ca589c4b700d2019c00a8011068e0ba4028810b062a2c0e25e845c8b472c544aa8846896f0fbc25b8533096e14ac25b801505d2148c1fa85a312aa22222d1c4bd0b462c0a25bc3ef096d2aee1508aba96170a841334b0590ea26362ee880a896f2c142968b0516160054177834705d20ee44a1837106e60d8c292853709262c4c25b8a6b05aa17bc163898d12ab17544aa498d910a1f6c436898d146e1fd258ac5db12a92c4e4a18b1189260f72587c84309422172582cb0b160a12b43074b05960a221a586c2d5110d2c2e25e8b05110e14b41f78015097a0ba42fb8b0296132c2458587b30852209a585c425084e))) (q (q (ReplayFast.packedGroup 6 0x1834529851b0366019c034894f06aa2ad41e78a5b152e0d045958ab112d1296e0db8b2a91870f541e885048583296c55784f08367294c28d81b31186005c16048c38a36040615b879b02021c6c59b84f0858315c45c188c30bda1b641608554836711fc461879b020e06cc59848c38ae2272459a84f08f37117449e83b3118506e60dc83c30f3506e614d81b8976b21d443588830fe6283c3ec49338dc624ca590cbb510d506ce1fe806500d20fec03081b3031a2c8252dca5b09e92f0648682c4977f177c422490d87fa08041fd80608f370a6c48688d304f91db63b284f1076e01523b2c4f5045a13c239ac2490aad18b639a876d0f3618b2396c72d0eca1e543164bbd867a262a121c24305852eee303888a9773058c3e143b986fa0dec1dc807a967320844d7883516722182413c815104e1ee43f382c912012ede21988dc976b21f43f98883083e1f6219dc33b105d06e618281b8976721c43e98bb18ab6256a5d7c28705121f1a323c647009111fe23f84c90e36065a5d6c22b034523c606288f091b70a9421b88da926f1f6c53987c48d87163443e452f96ee222a22ac051009e161a16bc2a305ad103e29782a115310b5e16b88cf04d2066c0538054802f15c420784f7002e13ca160c45505811b0636183c3126e1b025d5ca1704152ea617c824f06392e9e530880a974b29844064ba38c4a18ac01c818103ad2e8642d860710bd2cf62e1892f063d057e0af84d6941f283c1f5417f8d6e1924341817e9483093c2e14395861a2cf2084c3950212290259ec107163e0fec59d47e1888614dc59e43958b5a08143f083950aad22ae1c985ab11562caa3dfc3470f7d239e29988e6973f21145cec5df10152e6e22088e4973318243f94b978a622a625cac5df10012d9e14d85f903722d9a5c9c86d0ae221fa5c8c609103d2e3e48087c4971b2e342d185fd10e92e362d185db17112e2e2fe881e971317f44224b878c0e207a3a6c9bb0e992e061dd807a8ccb1de426d42658c5618bc3098665012e0984132828d03112d1e17a82229687159c0c384e495b7032c56d489980222262397c3f50e5d032618780c88e7316f439c417f851e05fa23dc67d08f52a6e0278b42934b0a3c4d249498886252244cc899021d25562128b80819316c4064474588da1d12024c42b00911c76230871c8fc316b43f0473989f62d1a1e0c3c115350bae15682ea872301a41c8441d8be22552192c41d0e71047e192811e80eb08bc03a4b8580de01c418f4b838ae213ca5c0c09f08da26b25bfc3fb0d5d2df60ad84d696f7165c44a482990522c625b9c57108ea13ca585c199161513e62f584f900092dc60cd84f2832f065c2794b398f8a26c43fa49b796721f8a461c3b709e1109e0c988c28813027421386b70d0610244db825c96c32d84012855496df0a8c4f24b6b8ef213724dbc179136d2d8e5b78844943b0b24142816313620274178826110161a0414d869b143a1f62397c3fd07f61cbc594863896bb021409480b0967b0a942f34b399022208c41c89b10f69294e59c8829967a17f45ae47e9830a2b2235dc7d510361fbc529828d0d7506fe31081be8f77205c3f4886d105221543dd8b5f85ee26c25aec3f50b452d2e2ec87fe95832b0449a4b3d967a21d25a4c06716bd1efe1e085888d77210441786bb0f7d2d1e2ca858d10fd2cf61fa8b2f8bb62112594c17100692c36060828288a31324228857916a52c0e2e18b018dd61bf2559c583032213da546c3d50731049e033812694f70c3c2fd4a5385921fba4d0c3930e091d061c98740921f01441e086b0905b162c56647e1861615fc030474d89ca00242714131840e05da097c12f026209a2121c243057d1ac6487845c8d2f0044058468f8072075a33ec06f00e20c72275c4eb12de2c022cdc0050bdd13ae15f82bd020207fc02a447b8c32048c4d0889488ef0884529447588ea066c26489c888eb08ac2b88193000a0e3c54640bf817e00ca238c4eb0ae62282137c0a704dd11be36c855288a70c1c182800c881f0b540cd84c8879311c423a437394f606721a3c053079100c615f82c30486082a00bc0310a4a005c4438b3d07f6166a018c017077a00c459e83fb068d0bae17b89ae856f13242298a1681df21cc2ee8808806319e417582b7002e0fb401885e308de11e423b841108f6103c1b98a17020e059c077874d04fa2c1233cc3ed0b450cee3e6882d1052107c3f042eb86760baa15bc2b7002f0fec00b4371853a2de21b7c3db0b710aee15d855486c7041c162423987ae0f6c2864105964207040064017802e14941fa85a3002e0fbc11c834700a601442928105161a00c42fe83fd0d62178c176896914ae2c1211cc52d002f0fd400b8b18842f2d2c3ec401787de2acc1a3805306c60ba41b783fd020a2c3429185290346221c2f780170c1e2d1c5b583fd0a062d8c2568370802f0fbc1a38053161a14a40d1852306c60ba41fe810500622d7410b868f0cf219f400b82390d2e162c20f450380c2018c02f8b3086e30dc422e83dd0576140a1b8c50107b605dc15d845c842f0dc45818969042e2c82581cb03058a05dc22c85010bf52ace08283411566221a58fc20705892c361f7810500622c341de835f05ae14b415f8109165d2c36082803116520ff416a832f0a1e2d2458685330a6e14943588943163d) (ReplayFast.packedGroup 6 0x84c1c443e590d2095c068830d02162a9443d42578bfe095c440438988f6048c126831884af0424068830d02160fbc22c82ef1062223425f873b0ee6217457e887b101221a43eb85930ab60a2412a838905b609641aa83c5055a14340e3817502e2095c1618a4b07ba023c1ef83e50c2a172c2d983370e021c1c10786b70c42046423d43898fae095440482890ee61cec3f88a8f146e1a7438082d105a62b0212bc45b07122ac4161410b88b214a44794101836e253a068c1090bf616bc068851d020103461fe81090bf6162c2ff8459152e041c0858a170ce20b1415f825702e605d416f80d1097a2ebc58e468f910212fe3aa87d6897b22042948ad688b30fd422c8a5302122a042fe830f173d11664e28459162912e6165861888b310540848a81061e2b0a0ddc2550d1d042625e84bf021229e42fe81ba838b146c52d41bb927e04260dd810908b2294c2d681c51455116608485fd09722e7a084c4b9021220a21b1c57113c62e0a084c879110e06ec2d688810212143c48688e70fae154c2b8875482130fbc41884b9108622040dd8109103a21743cf873b0b5a125c22c81c5061e10e443483630fae09545a787f10e8a0b24146894d030a1a1434088a30c3a1a6c4cb81d70df600e44f5891e86c70d8c0dd445989722b0a1b1c529121906ee0dd860310f206ee22c81bb040317f444141bb897212f422c83ef14a61c3c3ea82d9097e06ec5698787040220ec28b87ce8403080428b8b948403177c3e441bb97860d8c28781bb0b6208021b1c81706c6145c3e547d588b21c3c1f782d914a612fc25e84b91782210440d87d515a62f123eac8670fde2d9c3ea8185129a1a1445185fd096e13925b3c84116ce2f162ef8806978311645e08bc38bfa21f25e0c45907de294c25c82d917822b4c5c485df16451e1e52985b10f0d2f062d88525171606ec100ca7d17820bc42ef87e310761f3c1648200978320043ee87130f9106ee2d881bb150d2c8e2fe880a86c720445b383628e1f1c3c5294ad3852e2b4a22cc4b908b220a2387c5b10e1d116625c8459158607141878b4e8e1f10e40e08b2288b312e441484b90b62116443d88810fe22074164870f10d210e40e28ac28e1f16c438786851146249c5e0470f8b621c3c5e0491f8b62247c5e0c7870fad1166185845890b3216442a87e7124e1f4222cc45917812aa60de8aa8975f00f40f14bab861e050a4fdc78313f61e02484c81512121ec255fc531157d2cde28e8764953f064c27b4a17861a041c50b43a98b36001454f43a587520e9426a47878a521e1a44ec2e50bdd14e629c889c872b0e5457e49998336266259ac29504f906460c884f292731c6c02a85ef045613ca3b6c8c3127213c422a876c963b220456bc87b10d22a963eb841f0fe12a5e2d78afc951f1b8427281850fe11c4e4a68713124d28be441880b175e2862194c3290a09034608380d094331f64435881f0fe609540c289b985922b224bdca190771009e013828292f30a343d5493d887622da486c5a90f0d1d062d3874091f306f414d8a7512b91486461832914b5140e56b871486c7177c3fb43598b52155a16cca53006a0d6403384bf061a041c34a86050bfa0ff41b182bf058a0fd4281817505b2282451e80d086c7041c186810a86b3294c292803506b212f4529836307fa14821b5c2a106d50d8e0068b1d0b620d8a290c03506b212f452985210bea2a92290c5b100c20d442824359806a294c25d83fd0a4a0d62097c12f02cd12ee1858a8086b3294c1ac8035001a16bc4794359806a294c1af835905da2a0400743598b5e0d6428242018ab628da085c065047d00d601a8a5304021484349810b11f2003425d815302a2234e4a989568217294c08582008d270f5c1ed8504840300d452988d30d261164100806502a62c7c2dc852506c51a4e48683fd006a0fec1fa86090d252436469803514a61164547820100ca054c1628b1f02ea16e45154201801a0804162852505d908fe5d582c4847708fc11d850691cf0904122850691a700d4529823900d2019c5958459038628ba01ac03507ea182453548a5910a1f6c4ad886c90cb219443644df86c2137a281c97b127a01444bc41b387ea255a085c52106e100d6085850314a600d40348067062e070c0d9447d88fa117231cc3d507a2242a23ec47d09922ac42cec1fb0585140e595803489d71494529437187f60ff41af42ed94b6234c4528506826f092c2dc403594a6042c01a83f508a6255a01ac3fd06e20fec5918033006a017c18b85e304fd042e1fa810b14a6148409b806700d2167c47941378c0e0ff4529852109d623e41b1800d0b3a041c50b82bf058a05cc0ba82ed00a204dc49e42ed85da282428182a301a303440b581548a07239c31c44eb87fa294c290837187f60d7e01a80370a1106ce292894e82170fd4085806900ce06cc529852506aa23cc1e7837116560054453835f152d0dc60858a5306aa0ff41fd806312ae070c485895304f60f541b842dd883e21b2085c10b0c190ade2848505049216e2085c2b702150aee4dc8860821713ac0d98a5307fa0aec29283fb0a060d8c2dc890d02160af416e8a0103450d8e28381c102ea0d8c55244eb94a62abc4ab436b8bce0dac0f342bb89d615dc1c785ef05761172598c5790bdd2abe14d895c94b7142450885048367)) (q (ReplayFast.packedGroup 6 0x1a9623c80348b67013c09a802081430b6c1518269014e287c16c80a1086e099c0b982210bfa16cc3528065041608a431a805500ce181c1c685510b76110c364c9f7118e11da352c10d04860c5c15f463580c6018402f800a886f0b6c21b45b38bfa0b6c15182690142029c50f82d904ce09c431a85b30fc22e9423b463585b628041618307021916ce16d82a304d202842fe86350b6628f420e4635947a14d22d9c2a30b662952253c2db04ce09a43948477015a10de55c8a00814b0b6c1508abb16b609a418980a5015a15dc50a810d00ca052c1058a0086db1df41dc412f91c610dc09780c506da10821d2c3a508090f0e2c68a04844708a42f7415988c2264a01bc00b15f9003e07a815905ea129c05c82230c69002e007800d001628b401b86a50bae1b2201bc433006e17f453c4037801e002c00683f5006e0f0c21084cb0c1229e203fc07f08991f5602781ff15291efe21788c8890312044b2479186ae0c9c53b478f87720f3c1be470f893a28c20a3c503052e1c3a097c2a3124626240a3812e8f0f0d5c48e89e1079e0ada3b6ca910a111d5601f837e88230ef41368b41082212423a0c95910191cd63c8804d0f4d12e616684b88a07140c30389f108662112281c6070c062a9a041c7150106140a387c6070a5d1b0616182bd0296290a175c9af05d62d5235dc2fd0ff91abe3da89191071036653180d88ccb1ffc24e87fc8c972ac415f46478aca1e3a30ac19b00a9119634189011069057e232815e8b670fdc59482668b13214442f8461106515162598ace8a4f101c047871489f3288405585ed000a133619f8412898f149c47c44bf840222121ccc8c3073112f64d9873488ff054422c437986a20cf41bc447d80aa1c6c4af447b90662114428846111d51166263804d0999093612682f313dd105e28e84f0878b0a6c1e2880d0bbe0fd442343c585420a6c40682a5050a214c1af8861071f1824445435f8fea1f1441a877b0e8613440b1846115d610ac4458b4513261af445d8607093e1a2431086d1110a267c5d4890716d50d1e46e8ac5088210cc529883510c2211c38e885285030d1c05b87f510420b243e284d114a620d45c786810d36181c59c828f02c622144d2831f05de095414081bd0fb50d1e3fa882105920d1c1f78834868f1f143238b8e862709a446780ad045a0152145c3ef006905562fa85f702a903b614f8b96809b013430280ec845f0a2c3e042138b5a29ea0e2c695061e084a084c51f142503b6076804d821211640268a53038a169411788cd0626084c1fa841686270d54529422f87de013416c84590212294c0e286950b4a0f14301835f06260fec17785250a0e0d1c5898b3b071e0ff40db817502e2154c2c4804f045e2db416c8a2e868f0d1c3df89b30aa50d7e34a821306220e4c4ba890f0e8107161fa83ef009a294c1e2835f0a36180c3b682d908b2105c53083fd0eb216bc0e2831106e223e44a981c316ae282413d845f0d7620cc42f881f0f8628743f941c58a3623cc0d881c486bf0fd402683c514a6180c292835f0b1617dc1b8841711f2070c5048b20882f0f145cf435f86be0f1408485fb06222e7a1f2cb4116d90d7e1af804d14a611642fb852511e50d7e0268a5308b204242fd85af0016003c006852506bd0f162fe804c872b24bc55e42238cc2088a026c3f50099078628c8504809b01340f088290b4a0e541c989a10aae26cc1aa850c872b0134084882908b2084c56143898a52141a167c175038d084e34a85a5062229ba0f0c04d08b222ac1ca404d809a221a0bbc19306e104ee08d8a7e820f066427c8b5081a30884105404d905217fc4408ac301a204241f7888d08b22174418884310f6207402681770fe2041c16487d7051a2554109813b15fa16bc55a413b8fe21f5c14683fd062217ec2c58aef0276143c0f0421385920bcc0fa894b130507865de86ae827704ec12a82c90ee61cec0f0869d0d3e1a0c49482cf0ef217220f0c2550df61f04060895316fd013640e885d0212116443481e10fe2013425f87d704262bf42d7835512162caa157c55b0b2607d44888b011151095e04d8406842709542ad83110bf6162c48886ff0e0e1bb431088a902161f0455e82af0df508364bf86e302b9013656f83110099078640e83ef106213ec22c81090e261f5c53681e1051e1f0457380db15f90786164885d12aa1dcc39d81bd01b62bf409d831115ce17ec3e0858b02c626c448082f30d0a1a1c378864b0dae22a402481f1082e1992083c89102320f6408381b082ef2b0c1fe80d108b20fec0bb8b2b138105de1f781c3032605dc54d820c82ff22440de811915ce06c208cc1bd15e90136465804d0785042e0608b34809b17fc1f7804d03162caa06dc1bd15d1013646581bd167e2d441498a1b01b601340f041078a3e11fc3cd80fd0e36227449c40d1821217fc1f7845901a209c456683090b1616bc36081070ce2235c162823f156217ac0f5817302ea254c23e83b314ae030427b82ab1102072c1c0888d0e761e7c42e883110f621a43f887c10ab605fc377854481a31164068830d021617dc55a410b81a20c3422c8a970bfe220412b80d1061a042c1f78459106212fc1f2886904b20c3417782ad111a1cec3b9879f10ba2bf443d88090fae0f142ad828912b61c0438386e10d6e18840ae84e50232) (q (ReplayFast.packedGroup 6 0x1f32145c7dd10021c343e441f9886614941ab860d0bea179c210835b15a2030c15340858ab6145c48887010dc213940bc86ff0dda27342da83a10bb21bf434685f3078e22a43ae8661083e111c254849d089202140fa82b5058e0a2c17f85610f061d3c0fc42ff8f3e1dcc0fc428b8f0a1d4c0fcc4b9112902162ad851712221c0437084e502f217642eb86ff0dda22a40f585f1030607e4042881d0c122052042c2db14960b0c0428129086d07e6443880b15fe211442f84310a4a23820c1c41f0fe21f7c0c1828b0fc9060e20f87df10b20bfc180874f0f06145c2ad89110dfe1bb445489cd070a225433b88ab030605ec0fc428b8be20a2a42cc5170ab62444380841f0fe21bf434686e10be2072c2f985d70fc621643f283ed0069216629d84e1093a2e6442c48ab8ab624444fc87008edb0bcc17a82cb15b910462b889c706c6104214fc76d0a0909be14f826e9147084c3578b4e913b197437948678a3a0ada1b6c58b139503361b683b90842019c06643cf886614b448e835713960f3c1dc484d96c2230c08f482985c61c6a040c0b70101205e053829504d1104620885ee8fdf013448a40a38146017a30ac58316e111be30a826686f30de41a8807b079e23321afc7ef05b22ac41cb89c907aa0d7c23747ef8aaa2d8436c8ab106be27221ffc53714a60a5c13587a9010e25241ff46918a5a11f21ebc65d0d2105461eb8151006d1df6270853b0ef91ede27884f316c21b643d7c11f07aa154a3c7c96302562c7a3becb9311150ae615c85e68a0300540088b290a0213ca3acc28d030a268a3a6c1a5035a203414e80c504fd1d2614e898914aa237c097472980221a8c3ac83d90b711c9e220860c8667185c19986188e47154c1ea85548d93169c4bb46c187ee0fd435dc5530aae0edc1cb46af87f20fdc02f46a5860a29222cfc2550a2e074a285c2970e5d140e3ed87f5004220843e284010a061d0414b872f056103ae03380ea856309540b1842b09a2214c42484d70da21b6c3318621089a1bec1588abc8a071fd42de84d10502149451e843306ae00fc3c78504894711844294281850220d4562836b87da255a140c401078a10041b5860910c2128c5298035125a0a02251c8c506d61824424850286d70dac49e883486d70a84200836b094621da281c50314a618243f0885310c211842008b448a071004496860910c20dac5a2846110a600d4140436b918a00843a081958a0628f429b88cb15be06f450d814f032a0c5411e824b06d6142a251c4fb0bfa10042ea83c5118a168a1afc2d9091e00842fe835f0fea17643ee85d5098e1faa1afc2d906be123c2fe886116962edc352435f85b2117c24780210c0e1a9435786c10bfa0d7c251843311ba17642cf435f90a61f14147835f176e2032251c49d109a1edc04e849d051e058c215875f0e4e128c21988dd0cca1aec4d282d305a2101c35e88bb0c421b445d48b6a8d83236c35246af85b2123c2fe88350d4a17645db87f88d4b0b6424785fd0042117c42487e1168a16ce18b8563109216cc31ac5d7107116ce2eb85a194621ed218bc5d70fc5052e16182bd02960c5a1dac3b51511167e3ee8a310f5d153e36f88bb0e990c2e186830b006d15362d680a0898b0a5c2138199094e2674470841b019d129e14b899d00ca053c0e48a08881b081c16143dd87e60fc402f8343157d0eee116819e868f1f142eb87b4822316940888a7086571c0c2e3431387fa018e1fd805e80c31ff423087fe80bf017c0318061006d0afe2d0859f006d089643585170fb108862f38ac70ef9071e14a8988837305c40e34139861e0c445548036822326cc2ab40b1809a02c42a985511516014c54440b1809a15cc2ba8a891516155a050c4c3098200da03bc311006d00c633d840d156d008e08880770271008601083f9004600842fe860901420b6c01883f3106e20e44248b091046118435786d30d6e101c0478957014b0a5c134403185b617f401085d7010e09a42ef82971019008e2fe828a8043181c2fe860901420b6c01182d500420b6401880a504ce09a404780b116ba254416182bf0a9a081c2a784770c6a088418381b907ee0cac5848a0d098a0f740ed81bd07be089443b85d7139d089611285d7106a2184429834708c21cf2112c5d5108d088611085e10656141429a42218d9214d2052c03100420b6401182d50c0e17f405082db05420a5c44f85e30bca02941368b6d16ba254416182430a9a081c0e385070c6a0fdc193872a814b0b6c1168477033e280416186c1086e00540a5805112a20c5c2ab8069072d00c616d803104d21794052403180460b542c1857105b6008416c85fd01422d741618031002a297c0ba829707fe22bc29a40a581420b6c585803f00460b541348a4b0bc6064c277863506560dea010c02305aa0b6c010871b0b0202b41898a4b0bca13bc20940218442008c16a860705b6089421d80a500aa161405682070041029605083bf07760fbc052803f0e46129a112c02305aa181c2fe860905b62804161814b044a09a41f78748844b0b0c0a58297113e178c2f286c1062e2be40348b8107da141c501422180460b54027822507de10da011c5fd01420b6c2f486a5004616cc33d8221081a09b22d9c3e502e6088431a8729026a16cc13485e312c11ca6058805504d200841de85e309e1) (ReplayFast.packedGroup 6 0x10cc1ab89e1007e03f20bbc81f0bfa05dc41043758a3610ec1a1837b06fe0d541ac414f852e070c13d88b1019f053c06743159716208418a880f02ef0fb40bb436382e2067218ac31508c20b96409804d05ca2082101c2fd0a4a00d4303804d1042206c4e4836316e60b1c10183c702ed080e3ef817905fa149402688210f960954146820307ea1fdc4088a610f622424204869c86e30dfc1bd83cb06b32e0446c43458bb22e2c41042fd90322e2c17e431597222052189c43f0bcd0bf62ea882085cf06f414142d7886622dc01f852506ae0dec1f68790855f0d140c9816484ef12d406187be8497025c131411b8a2e0954482811b027618dc32389348427070c0b240d981b2101a0cacac50329080e14382fc810b163c04241678a2e0aba088c5a5022104ce2888b42821f03fc1b8410d87de1cba081c5a50aa103fe228831280bf03fc02f40eb8206017a046c08d00bd021e043805e8117022c02f401380260432008c011021d03a6008810c819f004406740b3852228ea058c3ed07f21abc1fb80b104fe09f45d58b2904ee2bc40598725016b0d4c21a842081671abc058827d04ee02cc18883f906120fb410f80b50732059c075843501d103ae026884f10621fc440e885d0f820b2436040b3816209f41fc830904fe1abc5d58af104ee0bbc1fb8b2907da03ac13380b281d702c413f86af17562bc413e827706120bbc1fc83f716520fb4099826b0167087c41887f1103a0e641a9885d084226c421a87c08163106c35783ed018a297c47280cb07ee0fe43e088310fe202cc058881c8167013413883090e6e1eaa058c28f013a013442782c904c2221c343861f15d6180442e407b81d60c54125867680eb108426184c10ced008e2308b7c801b01a403284590425002e2b88aff0ae22c1400680750016008c2968433124a262c19e805f011617944ce402384e215c45d3803f001a01d4011892500f614b4302800b0aea15b44c5897b00d216ac3b782090bf6155c05883b106f901ee296802300ea1814005800d0ada0c24492898b12f6088456c402380ea1814005800d0e3215cc2b8856d0d5e298401183090f1d008e1fc80b3091e1564173802300ce068452c8acb0b1601ec0b4cbb910bd01ee3ae88830fe621d43ec881f04aa14541648b3c80eb0fb403a8a610a5a10ec1a1803f0e5501d6302800b001a1c642b9856d0a5a1c2421d8343054e262c27a83ed07e202a40b9841300ea04b4206807b06ea2a240b483d90aad039e054843f01cd0706422885f0932214203dc07b079a049c56c416587e60fc402f400b801615c4582400b82ca103c2ba8573052e11c44508427094e267404584c500be0b5c196800b061e12f4451400b8412002c2d58556831b145449a41658ae215b40b28b9b0c19059614b8b04801b15c42b6800d031903f62d383b880c7028c134400d876e0ff4031800d07ca1c6407e8a530a36116c10185a71596253a006c57507921c64529851b06b211741c9854b125623340e0844102e2003427a816509bd0d6625884ad08ae080e005820306b107060e0843887cb1f341dbc571110d0e66217854482231c14088437187e2122c33d857916a607f4391839686cb02ac5964329853a110c06281c7133a0c24229854505710c962f489810e350bb6171826883f3149446a86050bfa07e2170c29d018a23b4357415382a60bb2100c20105c22212100c20111010b8644085d50bae17644388841100e0ad629281b386ae1a8c3574101806a04020c6c04d0c190406026888a806b0fbc08084c9031a00d417081b28323140c430418d82021324529851b0b0606441b84035856a00d40268280806b01341f78035031a0b961fa8176831b0404239818d009a0fbc01a82f707ea175c4db42b5820211cc0c6804d07de00d43dd845f0eba0fd415a423b8a3618520d9c3fb07fa0f940c7805e820304040c6ca53009a24b414e81b282030ff408041778bae2042080c3ef14a6013401a83250a36040438d89390bde13cc0bb82e48203294c192851b009a0634080894f038606ca080c60714a60c94080803f00a2182403d891d009a0ca41928a53031a146c5bc823b0f3603f417688d28477181c5298325031a182428d804d0ec21ca44ab418d8a360dc2080c60714a6146c02683710a36063408081b7114e2afc54383650b7208ec0f143258c0e0fbc5298329009a00d4304839912a217bc095845d064a0fd41fd876100be251c4694399809a0fbc01a860914a60ca41fa8b7907320fec02f895712a62c4c18a4399809a01943b086b08653181c02683ef14a613ac19483990bde00d417283f50a16255a1ccc60714a601341db85250653148419483988a430f542dc8a8d00ca14823e6c3ef05b11f1e01b80c308410bf617e8ac88f5b218441a885302b21f123d5c2c515460af23aec75d12f21eb23aec28f05221f1a386c5d510551b0657588bf12011a363e1885f131e20ca33bc6af04061b022dac5ab0b5a00da1aec27706ba242a251c4a3106912a624e816314890f161f683c7118a17f41e2829b0ed510de3de884b10ae2bac3f54431836e2a121e3c357114e1aba1d0c813101e1ec457587de86df2bc41b74301870a2ab2063c94d11a225f2019c0c700650ad615a863510c10ad62b182ff056a175c3f18a730f690bfe49b87f4856b1f1c3e587ab16be))))) (q (q (q (ReplayFast.packedGroup 6 0x238414b84a7133a10cc54140cd8c1214b45b7803f12ae10cc1a780cc814b14b430a81930d220b8c05180a503261abc4ab4101970615c45b084f1023e0d0419e8069004a0f52043c7db071e2184043852d1776221408080fd106a053427884f306820cf4445815316de00840cd819308ea001401f87c500c62d8434880a309460ac454480a5086603320a9c7db17762214043852d0202222c12a814d09e605e4278833d06820e3c07e87f506be0a3403187b705922b2452982eb13be0fd415c414d810e2eec3be810081fb14b4306857111b1021e5dd814d10da03f443b87db010e1fd4442810111160fbc0d686e707d615640a98063116a0a7c2f78bad05be059410384830e460ee20a9c0870fea1f6c146838f01fa21dc436818510c20b244a685a30d0a1a0430e869b0b3e261c0a941ad8fb621b404387f501fa21dc0a68101111622141f7828d030a19d4344859f129a06940d68063101a097414fc48d0cf617b40ff891284bb10ec14f82c71562097419f808f08250a7e2f78579034604c40b2414d8fb6021c3fa828d0299054e3a687c4829b1f6c43680870fea03f441a8a53071e222c30388850a6a040443084a310ee144c0c282ff053a09542d1874d076e074c031866d0d02253207ecbbb01fa222c080838f110a149404387f510da21843ed8165029a277c0e187c5129e054c03182c914ca25320a9c207009607a4183414d86d603f60808885010e1fd43ed828d0a4a21b40c2838f07ca0d5c21980fd11aa0fd4284829f0b4e1eb40d28a110b3e030c33684210d02054c0a6894d163e018a1f2c38f010e1f6c15c89df12ad0ae644287f510c21f1415c82d900c60b24232869d130d0ae6430884909462d12043c2b9010e0f6651e82d6810f0ae451e8741052e1c4404342b9871e14d42d1829708660ae4303802102021d241f686af149a22c450480cb00f5035e0b1829101ad021e14b814f010d0f562a9855507aa0e5a1dcc7750b750c1e15e82dd860e0c1401b42b780d2019426742818bb21ff20c8ca6102021dac221852d118e255c1ab8787056e037c34980b4825f0a044454101871e04044458835025e064416e82810fb50b7643b887f079a221416e886d0bba2e9216ec43f0ab6283c27c87f4832320d40978877079a221443f87c505021f6c0c885db085a00fc1dc87f506e20b721dcc877110a1f6c28a886110fe0f3429a829102c62384296886d0ab6170c59e8701058e1b84511856083230954442412f906a149443f83cd050222143ed812f062600fc1f68165029e1fd420f837510d904be1f6874082030e3c1dc8101111610040c8828107b221b443f88850ab621dc3ed8515079a14d4507812e87b30a043ed819108022184251888507b2212429a8a610f8a2d1415883e487b30a043ed8861110a10cc12a853511c229843fa87c5131e1af4357864d0c42012437d8abd016e0b1c16482ef00c625a41414191879a221443f840110c2128c1ec886d050206441fd844314c224b44ab89cb079e0d5c06f82b707b610821fdc861094600fc5a283cf10910f6614087db0322107c3fa41918502096451e819087730ee443f838f0a5a0f34445853707b2149429543e58042018a1ecc40110da22142ad850f0a4a21dc1ec812f8fea008403182970fb621842518853110a156c3d387430ef6256c38086fd0dc204542728497109205e409787a887b31f6c43683eb0dbe1bfc45243cd87b20884302838e84430f341ec82211712211a1e5c139155d0f261f98438857701a40328459097508861e683c907ca0f641e5858b02020fec15d85fd10fa17f44ef816908361c4421d8ac5050a0a5c56387d90fe60dc44358927030a1c4c37380630cea2b34184859f04420694213c47f0505106e42f89df0f8610a40e088330b1211ec51986d30db61fcc35b8621080e023c05282c7130e1f64204c13915bd0aee1ec810107f60f341e483e50576222c424828113be1f142048835094628cc281440987b20f2414087db13be1f1414883e504aa00fc15d887f079a1c4414b87ed06e2219449381850e261b9c03186750c42167c37d8abd034a0b1c177893087fb17f442843fb973a0f341fcc5fd12ad0fce1a1816502e213d2189c29d06250f363cc83c987ca0f641e685fd07910f9625f83d98402163c1ec85d7107d0f663cc859487970f2c292859487970f2c2fe88850a4a0f3639c8876879714941e44329865225221e4c8750d86220a1dcc03511150ede0628989133a081c22980b515ca0f4c2ab43a18a5223f21c9c0f1089d0dc61a1852d08760dc21a2c0530b02299a18ac59916f5021e38a8725010e2b544ca42fd8c0e202a025c04b02ca250c103863908a600dc57d895285cb0a5450f423b91261aba009c013029203a2009c0890292004a0bbca7504f503fe40e8063903e1824172881501fe05dc40782fd068a1fdc4ef87b1088e018c142829705361f7c24a83a10407027446040ff902a111c17e83450fee277c3d885250bce10cc2fe884900c60bf429283450fee05dc407831501a610ac0b18a3109ae1f7c369829705ae053c35b88f90a4d018e1a287f7170e05dc407831505fa29843d8881f0bfa1824410881500c61f7c07f870f102503fe40f860902ee203c10180ff0069018e530851b04760a5c54c8691084e00fc02882e306f2018a07ec52505c2) (ReplayFast.packedGroup 6 0x6b42ea82b5109511d62eb8086835b06b404344718bfa11962ea808686f71d94278837f06f623ec2c3437b89e20dfc1bd857313b10dce36c837280170f1430383ed00151166034806508b111762c9830082bf27444ee815e88b707d40f8830088af2b6c5044451808e1aa2221c5fd010d11060c586f70ad110fe08a86fc87830d0c384852d0e56104c1ee83c0806300c40b243bb877609b2013c309004e235a195c32b09b510de209867b156605921e0c0e5007d03f646c848501fa0f0203bc30f00ed10b60b2819309e910965b084f6880323bc15f8a7d006d0fee0ad838c87e710f420943eb879a2612186c85d10862c3c24c804d109d0bfe18680ea83370754075404180820bfa014c0290082066a0a6c04102990c56014804106290c0602080290601046e020802902350f9602084b887ab00a43b643c9805201042a74333808200a419943b98052010451243b5805201044da413b805204ea132c029008209921c7c04117450e3601480410e4104f601480410279048e020812286f3010454e41158052010408a400780520104003400980520104004435f80521de219ec0290c2d000e0148002861b00a430942e38052010444a427b8052010431d41d5808200a431b405d8052010402e41d18082186a0c5c0410c65011e020804682970104317414780821862075c0410c55035e014804111fd033e13f80cf04f501ce2ab83d30d7501c625984b5006d00a60148772805f1404284402b8a520d5c11d4029805600bc0a5875b00521afc038876300e61d5c212818a80e701c43b180290d7e03ac3b4852502961d6c015802f028e1dec026875f00e6106421485df01ae1d1a0a3c14b0bae1d6a06bc3130ea500a60a5875b0052177c3a9402980e207443ab864501d61da4292814b0eb600a40158763084a07543a78a3d052e1d1c06b874b0796051c010819483ab07443ab864501d61da4015804913be1d1a0e8c64501d61da4292814b0eb600a40158ac506261d2c3a380710ec610a406b418b8832175c03982e30ef5052e3bb85fd0ef603ac3b485250bb206cc3a940fb853223c2075c7730baa1dec2fe877680e7129424c80870c0a1d8a038c6090eed01be28e83570a1213d40b886ae80db208c230883880cf0c344b189710bfa1a543578b1880bf081c0ff80eb01f60e3402a405b80ca019c183814a80b3014c4d94057808200644f4803a8083016402b80410bae1e32020c0410f0223143cf405980ae01043c0879f053617643c2405786be1e7a022c05f00a9010e3d0818b02c901063cf87a3071e015c02c804300b60104022806d0baa1e5a036c79f00de010c022805700b2016c020806d0e5a07540bc81d100e2145c1bc40718086016c02280590082015c316807100e626ac33787010f46181c3ce83cd0ab617120e8c285125a0a443bf406d83aa0ed419e851d02f2072c038806d00e61e7c4668509049206941f981b90f16002c0d98a610be218143c6877f0e6a1e4c148871d124207421dac3570f1a1e7c2eb835f8f4e17f43d1433d86be1e7a190c51d079217344f641d58f3e1e8c303879d00de07543c1804300b6011402c804100ae18b419e87010dc2249c3ca851b064213d21c7c5fd0f4d0c8630381cb06860c762fe800a83ab0c743bf87a30f3e01bc30380210f3a1e2419e82910e0e188433e81d506410de63ce835f8c0e1e8a19ec04300b6011402c804100ae18b42de83cd00e201cc2e389fd0ab2156c28784f30f290c7651e879e83ab0b1c5c24101814e185423e406f80de1e8a07ec3c90b4a03f2037c06f0f2a0cf40e581530f3d005e5c18101002e11d20a9c6070bfa07540a983ef001507562b884f1170600845b9884c80df0cf43cf806f050a0a442f384430efd01be3cf835f0f3a145c038806f06f2008430487890f26075418e8b8505ee0b1c1c7873483ab0cf4038806d0d3a1a7c337892903aa26f44fe438f80421e24038806f00e60e3c2ac85cb0e021c1c337862113560c740bc832185e20c821c7c0210f1201bc03985ef08be17f4043849d05ee13644f3867c86f30cf41af879d0a2e13840e5807100e61e0c4fd866d0c3a19bc340869f0e0225345c285cb13fa1e2416385590b161f542f785050aa213241da435f8c0e1e7a19ec5250f3d0c862b08784825f032c5714087825e021a0a3c1470c190bfe3b9873b112d0b8e026875e857329544c8898885630f8424d84d4853f28a435741bb89e21d942c34023893e008a0cdc61b0c5e19540018321027d053631786290375033600a83d480f7293403d8a08801714b4066814d0336087c153829f0366002a14fc0a50336033401f8aff0a5a1e1a0cdc087014a29a20a6c52d014a05345bb808683230fa41a0837e829b1c9c47040cd94c20294297400b8a5a002c529814d09e502962968087014a03340a9819b0322182401f83cf0e1a182401f83cf04ba0a7c35b85d5086d0a7e36985d50f7a212c21584a884bb175442b419b810e02940668609033616cc31a856308c206b62eb8836833729844ab4153970615c40a6c6d909e21ebc2aa411f8b421f8a066c0a5010e182416c83f500c60bdc2eb895714c226da052c52d004202945b98034814b14b430a869105c602942b084f5067a09b40518b6f007e182449283cf0a69029629686150d2201445b7803f032602943048379019a)) (q (ReplayFast.packedGroup 6 0x10840d68072850f0a6c462803b098e09fe2fe8245883a021a105c5d50415084e3f1806d1461082e01d8607079a063c42b87eb10de12742308a310f7a29840c7885708c228c43de803b0c0e21c4431841f0fc21f4a025c4c7009508161c68287063e2ea4168819a8407021c44441ff870e0e0c17f41e78b26290204cc27f149a2672048c2d30132024405e41cb852a001440b846e82031474080829e81130fdc0444013852a0c2440b88d7002609f20ddc6af040e1c8a0dbc48d03cd06b61ed8b49099506660d6884e832304a4525413782ca06dc1c4412b852a19c45ae8a4a824306142cf405f860e04ac1624045840a07fc02f803707160e4402240fd85f60b8a073c24504921a9415e812b0505039609081ca81c717dc28e88d501c217f456140e18076221a057c8e7041502a61a18b370a3a02a419080af086e104c07e8886815f02bc1f6843b158502be1908213015214741ee828b015e00fc070843b055503861a18b370a3a10dc209848506f502be05483430a3a0c4c21e8437110d02a61ee8343166e147427a828b06c610e445688d90816038405780e301522da438c8077026d038e28e88d907ba0d0c59b84f505160d8c21c840b01c202bc10988ad007e0dfc1ac80e30c120aaa071c203110d03861a1857d0b9e02a43aa40af88160f741a1851d05160fb446c80af064a066456140af88160f7428e8343015e0dec01f80e513ca221a057c51d05160f7446c88870c0a1c2405782a701ca038c06e80e70e3102be20583dd06862cdc28e84f505160d8c21c88ad07da0fbc0b288d90b7211540dd82b7015e0644070848084271474109817685170d0c216405d80ba0c0a137c0611011072e1af84da829b063c3038370814b0b2c1af84dc80c3029417e8061029a14940e588b9054e063c0e041cb9646255a0ccc2a70e21053640583f9078e029640585fd0a690186137880b0bfa14d4496880b0bfa1fe40e587fd031e01844058607100e0a943e4825505461f7414287ff01a61c7c4068665014a20040c2851705d60664156824b05160b44169826306d6100c19b80eb029a193c33686730cc61b5c226802301f10dae4058607054a0a1415181cb101a029440088070f9209543ee818505d6066414582c706d6145c27487fd101a1fe40c7866500c21ffc36e86e50cbe187c226894501e21fec20686ae8517202c30380a50515066615287c9050a066440542eb8fba1fdc17589b883970fd40e5426f84de202a066c5ef019a05921b5c807100a0fac20f426f8bfa0daa0e5c04d12ad06662f88607100e14d4342861d0a4a072c0cc80a51002167c2eb81a511661fea0ccc5f106d500760cc871b000a09ba00cc019003a075a016c02d0cd2052a1aec38308ce112a07dc0fb0d5d032606480a086b716bc1ad807706a3254c35743498b4a1a54194c35d0d5d01f603e811701f108961c3838303e20bfa0c7c609007700ec4458b77031e0ad411242cf9386100c3ac429d866e27ca112c03b15fd085e0b686ae84070fb40c7c03b14d505a621d83c0807700ec101818f0c0a217c02681ad14c21f0c0b486031106089445c828505362b1c14b87d90fe60dc4419842b15d6027435e86af0c9a188406a8abd130e02dc17782c705920a0c4b4881e8407080c01dc03b1609080e01d8875165e063c4358605009a22e4142829d05360a5c3e187f3042e0fb42c4883304061a32112cb63007700ec51e8603031e277c3f0822508f211ea112c04d0b4a141c282835506a21aec0fcc241059d00ee301818f0c0a00ec0e081f9087623845cf41f98c0a063c301803b038221140b48883009a106c5cf41c185ae22e444f83ce807718140b487c30c06220c3f981c107da00ec0fc41c18c0a013442281c10b120ca42d282248653181402681c10b1221145ce87110c06063c30283cb158e0dd423d4225831e141c2ef821310150706302885f0f862114214804d038205a43018883031e135c5cf86d30796106c33787d9007e0dc4435847b044a085c2d288e90165063e2928875131a149443a818f165d09ae0b881c8831f063c2f185330a4a21d4296886b110614dc3ec850f0c0a217c43e84b708f60f0c38087070dc2188427281790ac209ac163898706521f0a0c7c5e306921abc1fb83ed031e17d42fb85ab08ae09f20c7c5370a4a14b42998605076e0ffc23b818f0aae2aac2a943b7861215fa1a4c5331106149443a85370a5a143c302885f0692162c2cb8599076e207c184857f0d5d0ede3ec87f3051a21ac10b8255055a0b244a68a190d0a1a0417a861d0d3607540eb898713e90d2629b87d90fe60a34296886b042e178c2f085331106095429288750a1e181442f873f176a159c1a4806314320b244a682f505e61a1434089290d36172418f816106bd0d2612a83b714ae00fc0d2859f0cda19ac33786df0dd21c0427484fd0692172223dc3cd164111e65d381f9177d00ee14781cb0c0a217c02681ad0b1220cc2158a31013a2bac0e0849b093e036435e88c50076188414d862510162ea40ea412b8256004a1fec2ef0565089e42b883d09421264043804d0359079e245867b08f22ac444c859c819b122c33d847903fa033205fc299017e09fa0f2c1e5044e079a0d6c3fd0359012e010804b02ca15e40e18207148d0a062ec8086835b021c0d68280827704ec49a41ad810e) (q (ReplayFast.packedGroup 6 0x246a135c5230365095e07d81a2833711b412b415b82c2056c0cd41fd8406175c1f6814282d70bdc0b587170be614fc29e82b307ae112a0b5c6610cc6035c159410b89c201b40e2402580da009403481c48193024c143406980ca01a42d68676804b01b401a80e701c215640e2801187da180403980250b5616d42fb81a10216032c13e829304d60724095801502ea155414d805102d600440aa4025814217ec56680770e461abc2a8802503fa0e2c02a8b410b3500d601a80e1019217fc0a9820100ee16bc188830f0ab62ad406340c981c200d406485ff038b054c100855b018d032607380c9052a042c5ba827d15a22ad2064c0e101ce15640648601055e04c420b8341065e166c22f80d3023e09fc0a6c0830207101435a891a819303245038a8115c200da01ac0e70ab2169403682a900b20c2401a8671029901662d28553020601b4039814d052e0cb41558077038a0a6c02c8b4e855716942a9810307a62b641c586391516166c0b2804f0fdd0aa630080e083771abc0dd830b12c50a261378289034505de0e18176848f295412381c6854f014c1d4403594a200d2152c44709210046223801081d3111c07442a3888e2492150c44707350a6e22383968333111c1ce418388e6066208dc3f5033100a6144811a8037006c014401980320e3a026c58f0305004e0268012852f03241a4428b852a0ae200fc01f06650a1e00f83b8849314a4204420784920dba09cc529027101161038044821f043c0b2423d80da080a0f2c03d0a5206f41d081e5047a2572005c00b16b10a06005868e84ff002c18640418016010213cc00b16990916005853881df002c077422f801612aa113c00b166508860058b1a843f002c593421380162c92105c00b158507a60058b1883bf002c53641db80161d420e0c00b11ed06fe00582a8835b002c15541a380161f5a0c7c00b0e7505ce005860e82d3002c2224153801621ea0a6c00b0c21050e00588428263002c446411f801620c2073c00b0fe1034e00587c0818f002c43440998016223a043c35300ee0a0a041c00b10b901ee05085f912d501b6005887880c7002c4394061801608bc404405f864e13da025c8d716ba28a201dc1db03be295a01ac553008a1542010c00b0e76207443d80f701e607fa005c04b01ce017c030802100c600d401d806d086623740258087001608042ea87eb10c61f4c5b282c9051a082a036c2b5006b2e3429289df00da0664026803b006a131c0a9807a80db111c041818f013216240d6806c8133020c0c789df1612111c292809900be034c0108063018e20bc41188250f660b240b185d709ae080c36d83cb037d031e4ef803b031e111c03080d30bfa021c42485d7023d026601d85fd00c204c2041cac50096020c2d1407b8042018404380d300f6018a041c04b010e0184069802100c6277c054807b88ea1f8c3da87cf018e20ea030c16900c101ce026819880c301cc207806080e7017c01f80610076053418e406180f601cc069802100c6026443187bd0106018440181430fa6017c43783cd10e20e545d8414385422314257408380e601ec04c886f0f7a218c39880d3031e00840318297010624f44628a531056089c0cc803b08c2246c30386cf079a21c42ad8114810701cc431803b00e61f4c03d886f01a6181c1e6887101062eca04cc04b08c9020e497817280f7050c039803b04fe05a40d18073052e00ec01088c5043e17f404c80cb00f6020a0d1c03b07da01cc13f415582aa16d20b4c04b02d106560b083fa82d301cc1228021010e063c03987490ed5053e05382ec80e701cc01d8607031e053c28d88e30381053e1ec8073807601cc221410d8a86116c2a0407382d201cc3e780d30076181c420818f0042018c2f882f7032a0a5c51e87b5029e043455e819910921a8436b8165104601b448d41958be2255a039c03b00420a842fe8087032a01ca069c18f01a620e40b4c04b08e9034e01d80d3031e084a069c16903d2034c0d1818f0fce1f4402f885b0042018c110808713b61a7434183ed104d0886110816903d2034c0d182a704bb03241ad83290bf5068e0d18221052e01ca110c18f0096021c31a821f031e012c043825d031e215401080630096021c17b81e902d21f4414882210fce0b240c28ac904aa2e82110c1e901a60b5a0b4c1690096063c23a883883d3063c01d81e9042711c442b41e9831e1ee401d81e90285082e12a87e883d30b8441c81ad8bfa11d20b9c02100c62af417b81a281a305cc06841a38096080a0b4c3c50075050e030804b0501038e07182bc8043008401d4131862e021a073c073010d00862fe8087004201ce2ec806080bf181c01d402180e60fbc010804b8bfa00ea010c07302ca00ec03981b700420fb40548168804301cc01d80210096039c30385250e52253c18288e700be050a010c073158a039c039803b036e008404382ad0262119443181ad0fa504c60988bad1662068a0d6c03b0c0e21c41e6818310dd039e03981c30cf101ce01d807304fe0b64039818f004206642fe80871092277c2eb83471072084c41140738bfa002c0c780210c0e0a1c16c8199056a01cc11085fd010e082c19d407388660ad40c780210c0e0a1c16c80730c0e06ec3578a5108a6039c2fe85ba80e715e40f481a30d5e0fdc103813112c6114c44d827906a6) (ReplayFast.packedGroup 6 0xc60fd859d00b603a2016c119005a00c416d85eb07da07f4300805903d100c60278119005a033c01882af021e010a008c0690021010e06383f10bfe080403982e501a6020c0b1818f0bde088c2ac85790aee02b4136826907da05e41498a0b04fe068c1408a3f08ee02cc12a802707be03fc0a68abd0d3a1a7c370892909ce2444197858b0826155c1b4829b07a20912018c02d02e615bc066402d8062013c08c802d0156042c172402d8106011c0a9818f01a6058c0918201005a0b1c16d80ff01220fb4101814304fe076c03982af018e057c02181a30502059c4c380b30d3e1a640b5821d06be03d405c8140805b048c100808301a6058c02381530232063c067817300e60abc2f780c707da050c13f81db025a03fc0af804303460a040b3802d011e02cc0b58abd0d3a1a7c324821d01aa02e41af416b85ea0f541af8987043a1a7a059c4db0e0624d2016c16704aa0a042f783ed02c609c4153826d0b0a067c0bc8a3f073e05b40a68abd0d3a1a7c3378929043a02cc1e1802c829b0bbc5a785fb0b162cf41ea832a8087010c08c412d804e226c1848969048225b2021c2930085048e2ff81fc8217042c002411984de0fb42ef814282170cfc1f940cf8216033c0d1829101a60d9405582e5087a08ac002867b0999033e142810b00870fb40b28043036a033a085c06100860a22046c08d047d03f624f82e2817b0be407e40b78a76011c0c78541044a150a048c4d1025900f601e85310f49013e30081fc808f011c0278212808f03843008046809f02440e28559016e011c0278091038a038405e835309660f9c2178399018a1abc08d803f002a0ddc1be83410a3a18041508b10817b038402380bd0c020d5c10f40bd808e02440708601038a219c048804701c21804249804701c2180404881c51396087a05bc53112821aba057c18305a90246070860b008d013e02380e10c02089a023c04f0092011a03ec5dd00c501261f681e8808f042c023820300e6054c0278063015e08042af855d03d2020c08f84610b1a063c07785dd0122045c0698279016e058c24f849b017a01f420386b30d721af445d86e90c3a193434486210da2012426e407d80e6126c24f80d3023e11840c7809b023203ac0a5869b0c9e075435386ed00fa0ce41c3844e817b01cc08f84610d8a1b2c35b86210232101a05bc083023e11840c780b704fa1b4433180be8123013c0778047040602bc0f48091017a045e07180c501422eac35740bd810601cc08f846101a609e40a640b79236020a048c04f00c61774077810b008e080c0398153015e08042af855d03d2020c08f8461031e125c24f849b01c6034c13c8163080a1acc35c86bd1176187432686890c421b4426e81190dd201262e085bf00920aac04882d312010246069816300c617740778203018e039c15c81a30522261c55e80d5058e0b34177805d016e03fc141823100960722024c27901a6105407081530b1a031c041864103aa012404880e70572068c1268291157a06ac07f81d305de0b5c0bc812a8093075435586410232034c0b1841500e6047c230811700920a3c48b80bd01b2000402b81cd069613f208bc0d3031e0ae408b81a28233034c08f818f013a026c15c80eb0346075408bc24d0246261a071c0c50d5e02d45d585b700ee17ea065c515034501f6224854900f902fe225844d070e0ce408b8450815f011c11e405380e6118424b80a1089a112c4e8823101ea0c02027c0bf0216031c02382030ab20384057851d006613cc039804f02e21a8c0bb8507036206b42fb8b0c809f06740b28053009e0a9449c40338a3e250408c81bd112213c42d78323036201dc0198282815f011c10180e1017e039c08580c700e6020c2ac80cb0a3e25040cb84f309e202bc0bc832f0016038c07f82c90152047c017825f08c2289a071c51f09e20d0455880e2819709bc023820301c202fc073810b018e01cc04185590152147420b811f005e13cc197846102f2101435e868914ba0b1c16485ef019603fa05fc0470406096401a810b018e02fc357820a817f15640b540478216031c2ac82b7008e039c05f816b8326147427940bf8d5e02fa017c02f026104b62f88172808f17c40238172819713cc27886d9077a17b4152812d0585011e08580c70be2011c07f82b70a3202fc477822708020b740658350817f17c41094047817e042c06382b7056a047c2f8808302a6063c109822703b205ac1d6804682d717c4109816b0235076612c820f042a086410d855f01c208042bd851908020674065817712a60a141778ac882d7063c0a98083093a05aa05fc5f1017e05ca0b5c2c902d502fe15b810b018e147c05f85d10a0e07642bd80e0817f156408580c7056a0adc08480e70a3e047c04181e1057e2504278822f037a22441918033017e0a0c06982ef11ea26c407f41e18a3e174c278836103c10ade2f8821e832f147c0cb42b58216031c2f882b685530e7c15a899a808f11b4154804685af0abc16d82bd84d2099c5ae82428573031c07380b1852602c215bc55915ee05ca017c51d0d5e272c1ab802e856b07ac55882bc8557157c2ae80ea808f011c37c856a855316f40b942438586090c068406580ca034402d429785b628043388b5d04d209b414984768217042c10f84e102160714135c21304d6089a13ec4610e7a)))) (q (q (ReplayFast.packedGroup 6 0x68c12e80630bfe0804039811f0c02020c230818f008e054c025858d078603fc38086ff00b21adc376849b093e101c2a1854100d607dc0fa8387012a010200ec0ef002a00c400e8571014d00760188015003e09bc039800f023e18040418461001a028c35986bd1176007437586210da20a2401180ff05e202bc0a98047031e0db4086401d801e047c01880150c02020c03988bb0da2008c35e862104de007c07f82f108c2063c084801d0bfe1c6c06980610402044c0b1831b1752029200fc26f002a003403d807c802b00340188073001e047c0c78259018e02240418461002a17fc12e80250172080404c806301fe009c00882290bd6044c40b801f01a6068c01a86d30da21b8435b8a4f0d9a1394203817b016d00d6148825502c6118401184dd006a244459e870707aa2c5a01ac3e30b320c541af83e50d9a2c1c4c3402780e6020c0318201031e054c2c6820d004e0584166803501a6091c05080e2804f118401386d10d9e1bb408a849f0219009e23080230562009a01ac46101e6066c04d80298d6e18c2013c10d071a2c0a00fc29304d203345a8401581de09bc0188073001e047c044808308c2031c006818f003e01b401b85a5040203fc17880270512068c140825506ae01e408881a503f20e0454a855300a2156400a8695092e028422582310d8a1b1c365866f12521884128813a802b049c57980150535009e2d283571205007e01885ff02a6011c137803100e6003c08f808901061184063800d031e080400980ff05e200ac0d1828102ce083400b82cb07ca007c05586d50d9e1b6c49481150c421644014401f893603f200bc25501fe0bc40a98a390e161a6c0fb81f1003e26fa009c3570062003c16d802b0026005c05085b10ee21aba00bc43505b60d5c0398a930d5e10840618ad10a1a07e40dc82c3149604a40744013837e0af2006c00f006201cc1058089006a015401f808f0ae2003415181c90026009c00b408f80c6003c08f827f006201cc041846100aa068c0c7804b008e054c07f80590bfe080202cc58d087e0f0a01fc0c90062082c007811f011201cc0418461006a047c13f80550106147430a847d00a2072c0698169007e040c1978a34806b07a410580b901fe00c40078089010609fc02c8153049217fc0d18259006a031c039811f08c2063c100828102ce083404980d3052a0a8c38a808f080e1ae445d821d0da202aa049c46102060cd4230827d02be246c049800713f21b4a066c08f02f2101c37184e4800b01bc1a08005020102263008030804f009c2768341000a1042013c42513320cb4104808b0aa617dc141401385b6004c013404b8062180400782db0612004c44d88d700960b5c09580d11526090422c80890505029e2d281090aa607e421c401d8212160400e40a3880a101c197808f0d5e28a44148a9e80f700c400782db00f61abc14f85e9026a2a7c1de87ee80f70b6c16a86af0e36160414f8193119e029c21881be80b300c400680b900e6003c2d28059054617ac2bc82290412155c196808b0146232c1dd403785b6019c03d8a93006e033411481ba819b0b6c36486af02e2064420640c98bfe00c205cc031001e0b6c1848013052d02de0cd80c8815f0584166831a815b11ac1d24031840600c413582b6806300c40b940a98e6603ac23589d28063182c018406588d22752018c0310426089c032821e810b072c145858106822a7a038cab105be0d041a280e9163d019628e81b280ab14c408340318062084c113821f00aa01942d4807080f30d5c286406580aa04bc3df405586ae242c357404d830a0b3a024c28f04420a34069805b034500c60188213018e080c07f82f70402054c10f802b0346021408d40318406084c018821f055a00ac1008153018e01340d14031801e084c10f82db0062254402a8a4b04ce012406e82770732041435740558062254416d8243045a019402a83e9077e046c4b980e90a52067a018c2db015e1abc2f78487091200c2024c69716ba2852007c00f01520122007c00f009101ae0c7804702a61634086402d81ea2d1a007c02d03fa039c007804f80160a3414781a301a617fc02d400f83fa17fc027802d03fa039c03580ff015a1a6c368866d018e080405b83ed01721a1433f865f001e033403c81a31306167c17781a50d2a08e421340cd830a01e40d1400f8de2031c10081530e26003c0d140b981fe0b2410080c107da02e2060c2f313fd02e606382c904be061c4a681a304c209fc1008083023a063c02d80d303b6058c07240b7805a039c03580ff015a1a6c164826f1472068c059c02b041502b601681fd01ce01ac07f80c7009e1a0433186ed129a068c08c83ed0bfe003c03cc5a5026d00860f583fc801f01cc0a1808304fe27440c7804702a6016c09c80db01a60b9c007847f12ce043200fc0ff01e603dc07a86ed031e011c0a9802103ea02dc1af859105c6007c0a38463075d01ae0fe83ed02ca01ac0f485a5076e082a035c3ed03d20fb402781fd057601cc0a985ff0402031c0b281b7002a00b407380ad06aa0c2c0cc80370416070c4a98a5702a203040a48afb159a009c0d6864b00f201ac27f85eb06ce078a056c20b12161a8c2c58529083e068a055c4d709aa0ac41f1815a8123039c142800b051a077c52b4069870e0e14020405b85320792021c3b31561) (ReplayFast.packedGroup 6 0x11c00f854302fe1bbc0d18683134d006e18480e701220a3c27d801f01a50006000816d001e00c4039800501ce047c10080030112020c00380110dfe1184270800b061226b404e80d3003e097400d82bb064e023200fc153008e018c0f483c31542068a00dc0310612001c002817f0a3a0b02000c00f006201cc00280e7023e0804001808901060ab400380110dfe1b44011846105621384005801f0612054c0c7801b0002025c4dd89ad0d661af404886eb0d1216341548264803f01cc0a98047010611840b08065013e1ccc35986bd04fe1bac092825d08921d9c031401b82a6011c230818f00690046270811f00e622ec57580d300221a0418489a7034605fc55081e8802301cc23088bb080e101403286ed0cc60c241568153008e063c00d8011093e0d7405f401180e600440f581f3058a0c041c9400b80e6054c0238461031e0b1c16982d111ae226c07881eb00161b4401180110dde1bcc37a86b70cba26ec2028407004a113c00f825b04ba0c0431e81af00c5007e0ff844f113a151a008c54308ba151a005c0730cc61bb42268497105a150a001c00301de004c1054003806200140738073001e047c137800b003e1184008820109a2063c0a9800301fe0b2417889ad012e009c34d86d1023a28e406083190562068c0ea8253015209fc01580ee804f0b2423088bb0cc2198c01682b303e207dc0fa80d709360ed2001c153008e00c400280e700e6003c08f826f0016007c23080110402063c00382ad01de082c01c89ad012e009c345869b0da21bfc01182b1006e094c18c82f904e602f413d865100660e1c001817d03de18fc32b4033827e1b1436386830de229741088546804f0014073826f001e047c00388bb0d0200cc0134039801e00c4039800501ce001c08f800b003e082c23082d1004e1a2c34d86d10dfe008c100807308c20ac4168826f055a082c0778037842e054c02384610022063c01b803583fe00d401c83e3066226a435b865a8073051c0e882e30caa164c07c8541113a113a01bc153008e1184008818f09c226ec35986bd0dd6197c344824b006e0e0c1b68540806f051c0c581d1071a081405e82e30cce19542c981e70312171c0e784d300fe09d201ac153008e063c00180410296093c2c983e30b8d009e1568153006200140738073001e047c0058011031e085c00dc8bb080e10144dd8663004e26a400d4033880a29744d3832f02f222f40d140279176198c4dd8407000607fc329813e804b118420384d1031e09fc05680be803f00c430080828033001c5c189c70ae200c4184805f0032258c02189428033022c14181dd0289005e0038005006215c42d2803313ad004e00380310b4a272a003c031000a003c04480070bfe020c08f813104f2108c06380e70402005c0318099003219b437f80ef01f603140d1828d030a09540e98013034a021c00ec0750a9a108200cc063023e04c413c80e70dbe03bc07d804d0345005e100842b018e0974024802b06ae09bc0d18281030a095400b866d0d361bfc0e981d7120a06940d4803914e2189402381d507c224d200bc1850dbe1a04131840309d1001e01885ff000d0026146828f034600540694007800a039c004828f01a60a340d1800701de005607d81e88013003c0188073000a039c06380890106001c04c80ef023e1184004866d0d361b440f480110106080403984610562008c0318019031e0e3400b80150296034c314803901f6068c0c281d68033159419b89330539005e099818705a224ea00ac46102c602740ac80d9120e061402b4013808e08d40a940098062003c039800501ce031c0448083000e0264077811f08c222ec3408065137610141e480090ab2011c12f82c7059203fc006c8d71136019c02285b50aa1001e018800501ce013c0188089001e001407385ff00e6020c08f8461018e001c336869b0da21bfc006825d028609fc3a28a330026034c02d82808027020c10084610562008c0c7814304fe28cc38e84d701a60f8c0ca805b034606140eb801903a600e40ea82330c4e0b440a3400d840201cc041811f08c20044006850f0502082c0e0823a8023027c16989ac801b09bc041820100e6047c23082b10046031c105800d0b4a01e401581a50242068a006c18f008e054c10681e7071a08140ea8163003200ac0d14007840213ec039808308c2031c0c788bb0d02019414e8aeb137610140698009066a001c138805b03460a0412a83790c4e190c356825d0072050c13f81d70cd619cc35f86d700460ac405d834d0831001e06380090d021b7c1378007050e003427280b3050100362ac80470b4a154c0f5816f034a069c28385290345001e0c382d114b90016018800d001e001c300827902620014076808501dd001e006800f0062001c0448279026203140e3824700ee028405a400781de00340078031000e1804098827900da108c01b85a506ae00ac03c811100ea07e41d882e9152a0ddc06f814e800f03bc137800d001e047c0188011011204c4041835700560a242ff81a301fe0bc40a98047018e063c03982010502005c12a8167059a0b2c003869b0dfe04ea003c42300e61b7c33184e309ca05740298403066a05ec0038421027a0202008c00d001e00c4300801302610036018800d002a007412e801f0ae2004200fc00f0062003400a801d0162)) (q (ReplayFast.packedGroup 4 0x4403182010012020c23080150592063c4d680c1013a0d7c05580d3031a095c13f4011859211840b08065013e03cc014400d8062001407380030112020c000800b01fe0b2403980070ae2003c08f846111761a04331840515d60cbc0698425138e0e041d881790896097c13f828d007a068a005c0070ae200c4184896f001a0b7c23e8031000e15c4006830912de005c00c800500e6003c01d837300e20d8c0d082a2800300c4039800f023e000c044808308c208040c78007000a039c0238153000203fc16480150016094c0f8801b0d361b4437f8011063e0ac44d680c10632058c171809705de034c00f833d02fa2bb412f401f80e6054c02383870a8e1bbc34189a7003e05fc0d1401b83e2094c16488bb0cc21bb432c89bb056605f417980690a8d0056011802d0c461b3a005c031000a039c00080ff0592054c0238073001e047c001808901061184100818f000e002c34d86d1002226b4060809d0156034c24b827f04ba038a008c0e7051a0a3c0d180d302fe0052005c073010611840c788bb0cc61bb403289bb004e0bcc18087670896018c12e827e800300c40398153001e047c0018089010611841388201000e138400280e70be20ab4184800b00221a6c36886ff00460ac400d800104a60c7c18c816300ba08dc06981ed02a6) (q (ReplayFast.packedGroup 3 0x45a002c01d069e021c1a9814502ea05c42aa89c707660a6a001c001000e00c4007826f011204c4001801300f9000e077813104f2108c017835700de1abc28e89cb0a1213bc3ba85af040e1f1a000c0310bfe08040078031000a001c2708003011200042b880170106002c006869b0da21bfc0088073023e19b407380ff00c600241298461059226b418c809d05de034c12985db0286031455082830346032c0d2818103a5004603980e7023e020c07f8011059214ec2308201031e005422083e307560e8c1d3871d09aa10140ab81630286125c35980d3018a188c32f844f01e205542a980210bf5005608f808301fe) (ReplayFast.packedGroup 1 0x38401885ff0002108c003803100e6003c001808904f204c412e80c501f600242b8800480130004007808904f204c4001803104ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h32 h59 h60 h62 h100 h105 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4070,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1041,Z2117,(R u128 Z3293 128)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z4162 u60 60),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1373 u123 123),Z2366,Z3564⟩,⟨Z616,(R u32 Z1544 32),Z2627,Z3828⟩,⟨Z856,Z1852,Z2796,Z3981⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4089,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R Z2221 u123 123),Z3339⟩,⟨Z450,Z1416,Z2388,Z3618⟩,⟨(R u6 Z651 6),(R u1 Z1647 1),Z2678,Z3910⟩,⟨Z896,(R u6 Z1912 6),Z2839,(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4128,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1148 71),(R u100 Z2266 100),Z3422⟩,⟨Z506,(R Z1478 u125 125),Z2425,Z3733⟩,⟨Z709,(R u100 Z1731 100),(R (R Z2721 u49 49) u61 61),(R Z3936 u62 62)⟩,⟨Z937,(R u70 Z1951 70),Z2875,(R Z4029 u60 60)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4146,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1292 u25 25) u58 58),Z2330,Z3481⟩,⟨Z564,Z1525,Z2541,Z3778⟩,⟨(R u32 Z755 32),(R u100 Z1826 100),Z2759,Z3962⟩,⟨Z998,Z2019,(R u128 Z3095 128),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4074 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1051 u69 69),(R (R Z2141 u41 41) u58 58),(R u128 Z3302 128)⟩,⟨⟨(R u65 Z405 65),(R Z4166 u60 60),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1380 32),Z2371,Z3570⟩,⟨Z625,Z1573,(R (R Z2644 u113 113) u123 123),Z3854⟩,⟨Z868,Z1880,Z2805,Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),Z2230,Z3353⟩,⟨Z460,(R Z1426 u96 96),Z2398,Z3641⟩,⟨(R u70 Z664 70),(R u65 Z1679 65),(R u100 Z2683 100),Z3922⟩,⟨Z903,(R u6 Z1923 6),Z2845,Z4014⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4132,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1155 71),Z2291,Z3434⟩,⟨Z516,(R u32 Z1482 32),Z2431,Z3739⟩,⟨(R u71 Z723 71),Z1746,(R (R Z2726 u49 49) u61 61),Z3944⟩,⟨Z947,(R u71 Z1988 71),(R Z2884 u64 64),Z4033⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4150 u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1318 u89 89) u122 122),Z2336,Z3501⟩,⟨Z576,(R Z1530 u96 96),(R (R Z2565 u49 49) u58 58),Z3784⟩,⟨(R Z790 u96 96),(R u100 Z1833 100),(R Z2778 u62 62),Z3967⟩,⟨Z1003,(R u100 Z2048 100),(R u128 Z3198 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),Z2161,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z424,(R u32 Z1392 32),Z2377,Z3595⟩,⟨(R Z632 u69 69),Z1579,Z2648,Z3875⟩,⟨Z878,Z1890,Z2809,Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4120 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1110,Z2255,Z3376⟩,⟨Z469,Z1431,Z2412,Z3674⟩,⟨(R u70 Z673 70),Z1698,(R u100 Z2689 100),Z3927⟩,⟨Z924,(R u70 Z1935 70),Z2850,Z4018⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4138 u62 62),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1174 32),(R u105 Z2307 105),Z3443⟩,⟨Z524,(R u32 Z1492 32),Z2435,Z3759⟩,⟨(R u71 Z730 71),(R u100 Z1775 100),(R (R Z2747 u113 113) u125 125),Z3948⟩,⟨Z972,(R u71 Z1997 71),(R u128 Z2894 128),Z4040⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4154,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1322,Z2357,Z3512⟩,⟨Z580,(R u32 Z1535 32),(R (R Z2588 u113 113) u122 122),Z3806⟩,⟨(R u65 Z821 65),(R u100 Z1839 100),Z2784,Z3972⟩,⟨Z1013,(R u121 (R u105 Z2098 105) 121),Z3211,(R Z4060 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4084,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1076 6),(R Z2192 u41 41),Z3320⟩,⟨Z433,Z1409,Z2383,Z3614⟩,⟨(R u6 Z644 6),(R (R u32 Z1609 32) u64 64),Z2674,Z3904⟩,⟨Z886,(R Z1901 u69 69),Z2813,Z4004⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4124,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u71 Z1139 71),Z2261,Z3384⟩,⟨Z481,Z1457,Z2420,Z3712⟩,⟨Z682,(R Z1716 u36 36),Z2695,Z3932⟩,⟨Z929,(R u70 Z1944 70),Z2856,Z4024⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4142,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1269,(R u105 Z2315 105),Z3458⟩,⟨Z553,Z1513,(R Z2459 u64 64),Z3763⟩,⟨(R u32 Z745 32),Z1784,Z2753,Z3958⟩,⟨Z978,(R u71 Z2003 71),(R u59 (R u57 Z3012 57) 59),(R Z4046 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4158,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1365,Z2361,Z3528⟩,⟨(R Z601 u5 5),(R u32 Z1539 32),(R Z2593 u122 122),Z3817⟩,⟨Z845,(R u100 Z1848 100),Z2788,(R Z3976 u62 62)⟩,⟨(R Z1025 u5 5),(R u121 (R u105 Z2106 105) 121),(R u128 Z3247 128),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4071,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1043,Z2132,(R u128 Z3295 128)⟩,⟨⟨(R u65 Z396 65),(R Z4163 u62 62),(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1374 u89 89) u123 123),Z2367,Z3566⟩,⟨Z618,Z1560,Z2630,Z3829⟩,⟨Z858,Z1860,Z2797,Z3983⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4113,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),Z2223,Z3341⟩,⟨Z453,Z1417,Z2392,Z3619⟩,⟨(R u6 Z653 6),(R u65 Z1670 65),(R u100 Z2679 100),Z3918⟩,⟨Z897,(R u6 Z1915 6),Z2840,(R Z4011 u62 62)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4129 u60 60),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1150 71),(R u100 Z2269 100),Z3424⟩,⟨Z507,(R (R Z1479 u89 89) u125 125),Z2427,Z3735⟩,⟨(R u71 Z714 71),(R u100 Z1733 100),(R (R Z2722 u49 49) u61 61),Z3937⟩,⟨Z939,Z1952,(R Z2881 u64 64),(R Z4030 u62 62)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4147,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1293 u25 25) u58 58),Z2331,Z3486⟩,⟨Z565,Z1526,(R (R Z2562 u49 49) u58 58),Z3780⟩,⟨(R u32 Z758 32),(R u100 Z1828 100),Z2760,Z3963⟩,⟨Z1000,Z2025,(R u128 Z3096 128),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4075 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1053 u69 69),(R u105 Z2147 105),(R u128 Z3304 128)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R Z4167 u62 62),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u32 Z1381 32),Z2372,Z3574⟩,⟨(R Z627 u69 69),Z1575,(R Z2645 u123 123),Z3861⟩,⟨Z873,Z1881,Z2806,Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4117,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),Z2236,Z3372⟩,⟨Z463,(R Z1427 u96 96),Z2409,Z3642⟩,⟨(R u70 Z667 70),(R u105 (R u65 Z1681 65) 105),(R u100 Z2685 100),Z3924⟩,⟨Z905,(R u6 Z1924 6),Z2846,Z4015⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4134,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1156 71),(R (R Z2297 u41 41) u61 61),Z3437⟩,⟨Z519,(R u32 Z1483 32),Z2432,Z3741⟩,⟨(R u71 Z726 71),(R Z1768 u36 36),Z2729,Z3945⟩,⟨Z951,(R u71 Z1991 71),(R Z2885 u64 64),Z4034⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4151 u62 62),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1319 u89 89) u122 122),Z2340,Z3508⟩,⟨Z577,(R Z1531 u96 96),Z2580,Z3801⟩,⟨(R Z791 u96 96),(R u100 Z1834 100),(R Z2779 u62 62),Z3968⟩,⟨Z1004,Z2061,(R u128 Z3199 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4081,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),(R Z2169 u122 122),Z3317⟩,⟨Z425,Z1403,Z2378,Z3602⟩,⟨Z633,(R Z1581 u96 96),Z2651,Z3880⟩,⟨Z880,Z1892,Z2810,Z3999⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4121 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),(R u100 Z2257 100),Z3378⟩,⟨Z471,(R (R Z1450 u25 25) u61 61),Z2413,Z3707⟩,⟨(R u70 Z676 70),Z1699,(R u100 Z2690 100),Z3928⟩,⟨Z925,(R u70 Z1938 70),Z2853,Z4021⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4139,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1178 32),(R u105 Z2309 105),Z3445⟩,⟨Z527,(R u32 Z1493 32),Z2444,Z3760⟩,⟨(R u71 Z732 71),(R u100 Z1777 100),(R (R Z2748 u113 113) u125 125),Z3949⟩,⟨Z973,(R u71 Z1999 71),Z2908,Z4042⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4155 u60 60),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u59 Z1340 59),Z2358,Z3514⟩,⟨Z590,(R u32 Z1536 32),(R (R Z2589 u113 113) u122 122),Z3808⟩,⟨(R u65 Z824 65),(R u100 Z1841 100),Z2785,(R Z3973 u60 60)⟩,⟨Z1017,(R u121 (R u105 Z2100 105) 121),(R (R Z3235 u61 61) u64 64),(R Z4061 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4086,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),(R u105 Z2200 105),Z3321⟩,⟨Z434,Z1410,Z2384,Z3615⟩,⟨(R u6 Z647 6),(R (R u32 Z1610 32) u64 64),Z2675,Z3906⟩,⟨Z889,(R Z1903 u69 69),Z2817,Z4005⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4125,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1142 71),(R u100 Z2263 100),Z3385⟩,⟨Z495,Z1462,Z2421,Z3713⟩,⟨Z686,(R u100 Z1721 100),Z2700,(R Z3933 u60 60)⟩,⟨Z931,(R u70 Z1947 70),Z2857,Z4025⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4143,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1286,(R u105 Z2320 105),Z3460⟩,⟨Z555,Z1514,(R Z2460 u64 64),Z3764⟩,⟨(R u32 Z749 32),Z1786,Z2754,Z3959⟩,⟨Z981,(R u71 Z2004 71),(R u59 (R u57 Z3013 57) 59),Z4047⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4159 u60 60),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1370 u89 89) u123 123),Z2362,Z3530⟩,⟨Z609,(R u32 Z1540 32),Z2594,Z3823⟩,⟨Z849,(R u100 Z1849 100),Z2790,Z3977⟩,⟨Z1035,(R u121 (R u105 Z2107 105) 121),(R (R Z3263 u123 123) u125 125),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1045,(R (R Z2138 u41 41) u58 58),(R u128 Z3296 128)⟩,⟨⟨(R u65 Z399 65),Z4164,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1375,Z2368,Z3568⟩,⟨Z619,Z1571,(R (R Z2641 u113 113) u123 123),Z3830⟩,⟨Z860,Z1866,Z2802,Z3985⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4114,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),Z2224,Z3351⟩,⟨Z457,Z1421,Z2394,Z3620⟩,⟨Z656,(R u65 Z1673 65),(R u100 Z2681 100),Z3920⟩,⟨Z898,(R u6 Z1918 6),Z2843,(R Z4012 u62 62)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4130 u62 62),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),Z2272,Z3432⟩,⟨Z510,(R (R Z1480 u89 89) u125 125),Z2429,Z3737⟩,⟨(R u71 Z717 71),Z1736,(R Z2724 u61 61),Z3938⟩,⟨Z942,Z1958,Z2882,Z4031⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4148,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1294 u25 25) u58 58),Z2333,Z3491⟩,⟨Z567,(R Z1528 u96 96),(R (R Z2563 u49 49) u58 58),Z3782⟩,⟨Z769,(R u100 Z1829 100),Z2765,Z3965⟩,⟨Z1001,(R u100 Z2038 100),(R u128 Z3097 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4076,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1054 u69 69),(R u105 Z2150 105),(R u128 (R Z3314 u96 96) 128)⟩,⟨(R u105 (R u65 Z412 65) 105),(R u32 Z1386 32),Z2374,Z3589⟩,⟨(R Z628 u69 69),Z1576,(R (R Z2646 u113 113) u123 123),Z3866⟩,⟨Z875,Z1884,Z2807,Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4118,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),Z2252,Z3373⟩,⟨Z466,Z1428,Z2410,Z3644⟩,⟨(R u70 Z668 70),(R u105 (R u65 Z1684 65) 105),(R u100 Z2687 100),Z3925⟩,⟨Z907,(R u6 Z1925 6),Z2847,Z4016⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4136,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u32 Z1168 32),(R (R Z2299 u41 41) u61 61),Z3439⟩,⟨Z521,(R u32 Z1484 32),Z2433,Z3756⟩,⟨(R u71 Z727 71),(R Z1769 u36 36),Z2730,Z3946⟩,⟨Z954,(R u71 Z1993 71),(R u128 Z2887 128),Z4037⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4152,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1320 u89 89) u122 122),Z2342,Z3509⟩,⟨Z578,(R Z1533 u96 96),Z2583,Z3803⟩,⟨Z792,(R u100 Z1835 100),Z2780,Z3969⟩,⟨Z1008,(R u121 (R u105 Z2093 105) 121),(R u128 Z3200 128),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4082,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1073 6),Z2170,Z3318⟩,⟨Z428,Z1404,Z2381,Z3611⟩,⟨(R u6 Z635 6),(R Z1584 u96 96),Z2654,Z3881⟩,⟨Z882,Z1895,Z2811,Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4122,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1127 7),(R u100 Z2258 100),Z3380⟩,⟨Z472,(R (R Z1451 u25 25) u61 61),Z2415,Z3708⟩,⟨(R u70 Z677 70),Z1701,(R u100 Z2692 100),Z3929⟩,⟨Z926,(R u70 Z1940 70),Z2854,Z4022⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4140,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1181 32),Z2311,Z3446⟩,⟨Z550,(R Z1506 u62 62),(R Z2456 u64 64),Z3761⟩,⟨Z735,(R u100 Z1778 100),(R (R Z2751 u113 113) u125 125),Z3950⟩,⟨Z976,(R u71 Z2000 71),(R u59 (R u57 Z3010 57) 59),Z4044⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4156 u62 62),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1343 u25 25),Z2359,Z3515⟩,⟨Z596,(R u32 Z1537 32),(R (R Z2591 u113 113) u122 122),Z3809⟩,⟨(R u65 Z830 65),(R u100 Z1846 100),Z2786,(R Z3974 u60 60)⟩,⟨Z1019,(R u121 (R u105 Z2102 105) 121),(R u128 Z3245 128),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4087 u60 60),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1079,(R u105 Z2209 105),Z3335⟩,⟨Z437,Z1411,Z2385,Z3616⟩,⟨(R u6 Z648 6),(R (R u32 Z1612 32) u64 64),(R u100 Z2676 100),Z3908⟩,⟨Z892,(R Z1904 u69 69),Z2833,Z4007⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4126,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1144 71),(R u100 Z2264 100),Z3388⟩,⟨Z500,(R (R Z1476 u89 89) u125 125),Z2422,Z3715⟩,⟨(R u7 Z691 7),(R u100 Z1722 100),Z2703,(R Z3934 u60 60)⟩,⟨Z933,(R u70 Z1949 70),Z2859,Z4026⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4144 u60 60),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1290 u25 25),(R Z2326 u125 125),Z3462⟩,⟨Z556,Z1516,(R Z2461 u64 64),Z3775⟩,⟨(R u32 Z751 32),Z1789,Z2756,Z3960⟩,⟨Z986,Z2005,(R u59 (R u57 Z3014 57) 59),Z4048⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z4160 u62 62),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1371 u89 89) u123 123),Z2363,Z3531⟩,⟨Z610,(R u32 Z1541 32),(R Z2617 u49 49),Z3826⟩,⟨Z850,(R u100 Z1850 100),Z2791,Z3978⟩,⟨Z1037,(R u121 (R u105 Z2109 105) 121),(R u128 Z3291 128),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4073,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1048,(R (R Z2140 u41 41) u58 58),(R u128 Z3301 128)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R (R Z4165 u60 60) u62 62),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u32 Z1376 32),Z2369,Z3569⟩,⟨Z622,Z1572,(R (R Z2642 u113 113) u123 123),Z3832⟩,⟨Z863,Z1869,Z2803,Z3986⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4115,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),Z2227,Z3352⟩,⟨Z459,(R Z1422 u96 96),Z2395,Z3635⟩,⟨(R u70 Z661 70),(R u105 (R u65 Z1675 65) 105),Z2682,Z3921⟩,⟨Z900,(R u6 Z1921 6),Z2844,Z4013⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4131,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),Z2276,Z3433⟩,⟨Z512,Z1481,Z2430,Z3738⟩,⟨(R u71 Z720 71),Z1744,(R (R Z2725 u49 49) u61 61),Z3943⟩,⟨Z945,(R u7 Z1973 7),(R Z2883 u64 64),Z4032⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4149,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1317 u89 89) u122 122),Z2334,Z3495⟩,⟨Z575,(R Z1529 u96 96),(R Z2564 u49 49),Z3783⟩,⟨(R Z789 u96 96),(R u100 Z1832 100),Z2766,Z3966⟩,⟨Z1002,(R u100 Z2042 100),(R (R Z3102 u122 122) u123 123),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4079,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,Z2154,(R u128 (R Z3315 u96 96) 128)⟩,⟨Z421,(R u32 Z1387 32),Z2376,Z3591⟩,⟨(R Z631 u69 69),Z1578,Z2647,Z3868⟩,⟨Z876,Z1886,Z2808,Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4119,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),(R u100 Z2254 100),Z3375⟩,⟨Z468,Z1430,Z2411,Z3672⟩,⟨(R u70 Z670 70),Z1693,Z2688,Z3926⟩,⟨Z911,Z1926,Z2849,Z4017⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4137 u60 60),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1172 32),(R (R Z2301 u41 41) u61 61),Z3441⟩,⟨Z522,Z1486,Z2434,Z3758⟩,⟨(R u71 Z729 71),(R u100 Z1774 100),Z2736,Z3947⟩,⟨Z955,(R u71 Z1994 71),Z2888,Z4038⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4153,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1321 u122 122),Z2356,Z3510⟩,⟨Z579,Z1534,Z2586,Z3805⟩,⟨(R (R Z814 u25 25) u49 49),(R u100 Z1837 100),Z2781,Z3970⟩,⟨Z1011,(R u121 (R u105 Z2096 105) 121),(R (R Z3209 u122 122) u125 125),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1074 6),(R u59 Z2189 59),Z3319⟩,⟨Z431,Z1405,Z2382,Z3613⟩,⟨(R u6 Z638 6),(R Z1585 u96 96),Z2660,Z3882⟩,⟨Z884,(R Z1900 u69 69),Z2812,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4123,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1130 7),Z2259,Z3382⟩,⟨Z474,Z1456,Z2419,Z3710⟩,⟨(R u70 Z679 70),Z1710,(R u100 Z2693 100),Z3930⟩,⟨Z928,(R u70 Z1941 70),Z2855,Z4023⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4141,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1213 u96 96),(R u105 Z2313 105),Z3454⟩,⟨Z552,Z1512,(R Z2458 u64 64),Z3762⟩,⟨Z739,(R u100 Z1780 100),(R (R Z2752 u113 113) u125 125),Z3957⟩,⟨Z977,(R u71 Z2002 71),(R u59 (R u57 Z3011 57) 59),(R Z4045 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4157,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1353,Z2360,Z3519⟩,⟨Z599,(R u32 Z1538 32),(R (R Z2592 u113 113) u122 122),Z3816⟩,⟨(R (R Z840 u89 89) u113 113),(R u100 Z1847 100),Z2787,(R Z3975 u62 62)⟩,⟨Z1022,(R u121 (R u105 Z2104 105) 121),(R u128 Z3246 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4088 u62 62),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),Z2214,Z3337⟩,⟨Z440,Z1415,Z2386,Z3617⟩,⟨(R u6 Z650 6),(R (R u32 Z1613 32) u64 64),Z2677,Z3909⟩,⟨Z894,Z1905,Z2838,(R Z4009 u60 60)⟩⟩,⟨⟨⟨Z188,Z4127,Z188,Z188⟩,(R u71 Z1146 71),Z2265,Z3403⟩,⟨Z503,(R (R Z1477 u89 89) u125 125),Z2424,Z3716⟩,⟨(R u7 Z701 7),(R u100 Z1730 100),Z2704,(R Z3935 u62 62)⟩,⟨Z935,(R u70 Z1950 70),Z2871,Z4028⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4145 u62 62),(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1291 u25 25) u58 58),Z2329,Z3479⟩,⟨Z561,Z1517,Z2483,Z3776⟩,⟨Z752,Z1798,Z2757,Z3961⟩,⟨Z992,Z2011,(R u59 (R u57 Z3015 57) 59),Z4049⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4161,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1372 u89 89) u123 123),Z2365,Z3563⟩,⟨Z612,(R u32 Z1543 32),Z2626,Z3827⟩,⟨Z854,(R u100 Z1851 100),Z2792,Z3979⟩,⟨Z1039,(R u105 Z2112 105),(R u128 Z3292 128),Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
